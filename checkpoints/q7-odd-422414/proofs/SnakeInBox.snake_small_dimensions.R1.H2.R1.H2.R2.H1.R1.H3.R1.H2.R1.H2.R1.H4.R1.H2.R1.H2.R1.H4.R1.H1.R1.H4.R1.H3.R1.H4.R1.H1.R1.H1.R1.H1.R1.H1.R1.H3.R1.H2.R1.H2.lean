import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2498663 : Store4 := (node (node (node (node (node (lf 2113546) (lf 129207314784459) (lf 3277107) (lf 2113546)) (node (lf 990878240020267148) (lf 14564368533) (lf 1687630) (lf 990878240020267148)) (node (lf 26941189349391) (lf 876643) (lf 26941189349391) (lf 26941189349391)) (node (lf 1414163272303001642) (lf 203417436438578) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 2885902347) (lf 13758980237) (lf 3260753) (lf 2885902347)) (node (lf 1482921) (lf 51133398278219) (lf 119859250413626) (lf 1482921)) (node (lf 35737416622125) (lf 15638003880) (lf 35737416622125) (lf 35737416622125)) (node (lf 35738221977629) (lf 1693423835615526968) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 113811198697607) (lf 114363102445710) (lf 3391851) (lf 113811198697607)) (node (lf 15637815465) (lf 68725718605853) (lf 123159932829786) (lf 15637815465)) (node (lf 1080969475564863656) (lf 68727060930637) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 178126521466952) (lf 8658067521) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 6107127819) (lf 132506252353737) (lf 3449251) (lf 6107127819)) (node (lf 129204361715851) (lf 123709890928797) (lf 129204361715851) (lf 129204361715851)) (node (lf 1466535) (lf 62129722695729) (lf 1466535) (lf 1466535)) (node (lf 14027399367) (lf 3547567) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 9799024774) (lf 129207314768011) (lf 3522875) (lf 9799024774)) (node (lf 157232310468622) (lf 680007) (lf 1966192) (lf 157232310468622)) (node (lf 1360113478899417102) (lf 196819561496614) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 102816351084699) (lf 958549) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403045515) (lf 15906480269) (lf 3391835) (lf 10403045515)) (node (lf 3154452519) (lf 1558295504352788506) (lf 138550948364346) (lf 3154452519)) (node (lf 62126769446953) (lf 1630362445917470762) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723839311901) (lf 14020102025498824900668) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013756563) (lf 62127843434573) (lf 3309933) (lf 12013756563)) (node (lf 58827026571307) (lf 53332555702301) (lf 128657893703776) (lf 58827026571307)) (node (lf 12550824083) (lf 13429788193594314162220) (lf 12550824083) (lf 12550824083)) (node (lf 14228750536) (lf 8657969249) (lf 14228750536) (lf 14228750536))) (node (node (lf 102814874558603) (lf 6107603027) (lf 3416479) (lf 102814874558603)) (node (lf 1053944578930204810) (lf 139103053717661) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 4362543145) (lf 13577380161132188991536) (lf 4362543145) (lf 4362543145)) (node (lf 15638077641) (lf 3408159) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 13355835527) (lf 6241755211) (lf 3178821) (lf 13355835527)) (node (lf 6510092321) (lf 6510288969) (lf 113260167282716) (lf 6510092321)) (node (lf 97318524510351) (lf 925801) (lf 97318524510351) (lf 97318524510351)) (node (lf 102816283967642) (lf 16913440948) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13624369291) (lf 1504246261309063238) (lf 3318163) (lf 13624369291)) (node (lf 11745419399) (lf 120960977617050) (lf 128655746220096) (lf 11745419399)) (node (lf 132503030849705) (lf 15839617226) (lf 132503030849705) (lf 132503030849705)) (node (lf 11806492703664571351072) (lf 16980541676) (lf 11806492703664571351072) (lf 11806492703664571351072))) (node (node (lf 12147925139) (lf 62128917192777) (lf 3457393) (lf 12147925139)) (node (lf 58827831861259) (lf 123709890977997) (lf 138554169589866) (lf 58827831861259)) (node (lf 4094107701) (lf 139104127639757) (lf 4094107701) (lf 4094107701)) (node (lf 647239) (lf 3187075) (lf 647239) (lf 647239))) (node (node (lf 120409073868939) (lf 6241820755) (lf 3441023) (lf 120409073868939)) (node (lf 4094042157) (lf 12987084341976316444704) (lf 4094042157) (lf 4094042157)) (node (lf 1581241) (lf 132507057660081) (lf 1581241) (lf 1581241)) (node (lf 50033081294923) (lf 3227941) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 1138699) (lf 7315628109) (lf 3244363) (lf 1138699)) (node (lf 15101075617) (lf 6510288969) (lf 131951865233436) (lf 15101075617)) (node (lf 96768768688270) (lf 7584161833) (lf 96768768688270) (lf 96768768688270)) (node (lf 35738222026781) (lf 7047159865) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 3154239499) (lf 114912858300559) (lf 3490145) (lf 3154239499)) (node (lf 7046897705) (lf 53332555817045) (lf 123159127523406) (lf 7046897705)) (node (lf 864788446912544936) (lf 68727060930667) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12953518256) (lf 3129472) (lf 12953518256) (lf 12953518256))) (node (node (lf 1269787) (lf 123709085573321) (lf 3424627) (lf 1269787)) (node (lf 129204361732267) (lf 139103053766861) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443187381) (lf 1080994218401956012) (lf 16443187381) (lf 16443187381)) (node (lf 5436416071) (lf 3326211) (lf 5436416071) (lf 5436416071))) (node (node (lf 981886983818403978) (lf 14832804051) (lf 1277980) (lf 981886983818403978)) (node (lf 15906218155) (lf 123709823844512) (lf 15906218155) (lf 15906218155)) (node (lf 1531963) (lf 132506990543024) (lf 1531963) (lf 1531963)) (node (lf 58829979607051) (lf 3309867) (lf 58829979607051) (lf 58829979607051))))) (node (node (node (node (lf 1138823) (lf 129207314800843) (lf 3309875) (lf 1138823)) (node (lf 990879889489035404) (lf 16443482325) (lf 1785946) (lf 990879889489035404)) (node (lf 26941189316623) (lf 7047241799) (lf 26941189316623) (lf 26941189316623)) (node (lf 1414163272303001626) (lf 203416228479026) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 5033385995) (lf 14832771277) (lf 3424599) (lf 5033385995)) (node (lf 1482925) (lf 1558296054712647754) (lf 123157785346106) (lf 1482925)) (node (lf 35737416622121) (lf 1925227) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723839311925) (lf 2072701) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 95667109314694) (lf 113813011087502) (lf 3457387) (lf 95667109314694)) (node (lf 15637881001) (lf 68725987057749) (lf 128657491050586) (lf 15637881001)) (node (lf 1466419) (lf 68727060930605) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 1056881) (lf 1679561) (lf 1679561))) (node (node (lf 6107389979) (lf 1080978823360118984) (lf 3187075) (lf 6107389979)) (node (lf 129205167022219) (lf 139103322218701) (lf 129205167022219) (lf 129205167022219)) (node (lf 12349489318) (lf 62129722499121) (lf 12349489318) (lf 12349489318)) (node (lf 14564270279) (lf 3383707) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 9597689991) (lf 981897982156300426) (lf 3350935) (lf 9597689991)) (node (lf 1318945) (lf 188022394601542) (lf 2064508) (lf 1318945)) (node (lf 1360113478899384334) (lf 196819561267238) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 12550815914) (lf 958517) (lf 12550815914) (lf 12550815914))) (node (node (lf 11476787339) (lf 1695823) (lf 3490139) (lf 11476787339)) (node (lf 11745435815) (lf 121510733373595) (lf 113262583201856) (lf 11745435815)) (node (lf 106114751783085) (lf 1630362445917274154) (lf 106114751783085) (lf 106114751783085)) (node (lf 1581121) (lf 14020102025498824769596) (lf 1581121) (lf 1581121))) (node (node (lf 14161240211) (lf 53331750412361) (lf 3342701) (lf 14161240211)) (node (lf 58827831877675) (lf 68725987057693) (lf 131956428636256) (lf 58827831877675)) (node (lf 102266662445202) (lf 139104396091627) (lf 102266662445202) (lf 102266662445202)) (node (lf 1630279) (lf 8657969217) (lf 1630279) (lf 1630279))) (node (node (lf 120407060603019) (lf 745555) (lf 3359103) (lf 120407060603019)) (node (lf 3288703019) (lf 139103053652125) (lf 3288703019) (lf 3288703019)) (node (lf 12953526453) (lf 13577380161132188794928) (lf 12953526453) (lf 12953526453)) (node (lf 15638143177) (lf 3490079) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 13356032135) (lf 7315497035) (lf 3227973) (lf 13356032135)) (node (lf 53330676293661) (lf 794713) (lf 119857237147676) (lf 53330676293661)) (node (lf 96218744414351) (lf 860233) (lf 96218744414351) (lf 96218744414351)) (node (lf 102816283967642) (lf 16443408564) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13624500363) (lf 1504246261309063182) (lf 3375457) (lf 13624500363)) (node (lf 95668787273862) (lf 120960977551514) (lf 131954281152576) (lf 95668787273862)) (node (lf 132504104607919) (lf 15839617194) (lf 132504104607919) (lf 132504104607919)) (node (lf 11806492703664571285536) (lf 16980541660) (lf 11806492703664571285536) (lf 11806492703664571285536))) (node (node (lf 101165808386184) (lf 12396716465226540220488) (lf 3482023) (lf 101165808386184)) (node (lf 10994520702001000833034) (lf 139103322218715) (lf 138554572243056) (lf 10994520702001000833034)) (node (lf 12416622771) (lf 139104127639725) (lf 12416622771) (lf 12416622771)) (node (lf 113812943986823) (lf 3227907) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 837755303000948874) (lf 6241853525) (lf 3473791) (lf 837755303000948874)) (node (lf 7315267629) (lf 12987084341976316379168) (lf 7315267629) (lf 7315267629)) (node (lf 1515689) (lf 132506990739664) (lf 1515689) (lf 1515689)) (node (lf 58829979639883) (lf 3309861) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1812062219) (lf 14027432139) (lf 3342667) (lf 1812062219)) (node (lf 123158188531868) (lf 15101272277) (lf 138548935098396) (lf 123158188531868)) (node (lf 96768768655502) (lf 132506789159081) (lf 96768768655502) (lf 96768768655502)) (node (lf 68723839311931) (lf 1693423836420964440) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 5301723147) (lf 114363102478534) (lf 3514795) (lf 5301723147)) (node (lf 11879653543) (lf 53332555817037) (lf 128656685744206) (lf 11879653543)) (node (lf 1080961229026328744) (lf 62129722712109) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12953518240) (lf 1056893) (lf 12953518240) (lf 12953518240))) (node (node (lf 3959660571) (lf 132505178595529) (lf 3252619) (lf 3959660571)) (node (lf 129205167038635) (lf 121510733389981) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098979476296319124) (lf 1135037413930401964) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973286983) (lf 3350935) (lf 5973286983) (lf 5973286983))) (node (node (lf 981886983751221386) (lf 16443416787) (lf 1425454) (lf 981886983751221386)) (node (lf 15906250925) (lf 123709823778976) (lf 15906250925) (lf 15906250925)) (node (lf 33539064487979) (lf 132506722107568) (lf 33539064487979) (lf 33539064487979)) (node (lf 12175256455500821782538) (lf 3506479) (lf 12175256455500821782538) (lf 12175256455500821782538))))) (node (node (node (node (lf 1204359) (lf 120410416439435) (lf 3326259) (lf 1204359)) (node (lf 270351) (lf 729171) (lf 1835104) (lf 270351)) (node (lf 25841409253391) (lf 7047241767) (lf 25841409253391) (lf 25841409253391)) (node (lf 1414163272302936090) (lf 2007157) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 10403029131) (lf 15906513101) (lf 3490135) (lf 10403029131)) (node (lf 12081004712) (lf 1558296054712647706) (lf 128655343566906) (lf 12081004712)) (node (lf 62126769446959) (lf 58830516477995) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738221912093) (lf 68727329366077) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 10403094675) (lf 1712209) (lf 3178861) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 53332555767837) (lf 131956025983066) (lf 8560118009301034123400)) (node (lf 168229171789875) (lf 13429734148749316948012) (lf 168229171789875) (lf 168229171789875)) (node (lf 1745097) (lf 1056865) (lf 1745097) (lf 1745097))) (node (node (lf 102814874558611) (lf 1728595) (lf 3375485) (lf 102814874558611)) (node (lf 837765199746654346) (lf 123709890863261) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1515577) (lf 62129454063665) (lf 1515577) (lf 1515577)) (node (lf 15638012103) (lf 3244303) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 13355786375) (lf 1053955576194228362) (lf 3375425) (lf 13355786375)) (node (lf 4362346525) (lf 1777753) (lf 102265050841116) (lf 4362346525)) (node (lf 1360112928808026126) (lf 196819158614054) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12550815898) (lf 7852433461) (lf 12550815898) (lf 12550815898))) (node (node (lf 13624270987) (lf 44535523106831) (lf 3539291) (lf 13624270987)) (node (lf 96218610196615) (lf 120410684874907) (lf 119859653066816) (lf 96218610196615)) (node (lf 132503030849709) (lf 1630361895557480490) (lf 132503030849709) (lf 132503030849709)) (node (lf 35738222010417) (lf 139104664527069) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 14161436819) (lf 62128917192783) (lf 3285391) (lf 14161436819)) (node (lf 58827831894059) (lf 105181121517887267174711324) (lf 138553498501216) (lf 58827831894059)) (node (lf 4094074931) (lf 132507057873101) (lf 4094074931) (lf 4094074931)) (node (lf 5302198343) (lf 8657838145) (lf 5302198343) (lf 5302198343))) (node (node (lf 120409073885339) (lf 120410819158163) (lf 3383707) (lf 120409073885339)) (node (lf 4094009387) (lf 8265136760400524181660) (lf 4094009387) (lf 4094009387)) (node (lf 1515701) (lf 13577380161131920359472) (lf 1515701) (lf 1515701)) (node (lf 14564270217) (lf 3522847) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 13490004103) (lf 6241787981) (lf 3293509) (lf 13490004103)) (node (lf 12953329821) (lf 729161) (lf 123155772080156) (lf 12953329821)) (node (lf 792729753094504590) (lf 860201) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 35738222026805) (lf 7852597305) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 112161729912970) (lf 1504246261309030414) (lf 3408225) (lf 112161729912970)) (node (lf 3825541159) (lf 120410617757850) (lf 138551351017536) (lf 3825541159)) (node (lf 132504104607917) (lf 15772237994) (lf 132504104607917) (lf 132504104607917)) (node (lf 11806492703664302850080) (lf 16980476124) (lf 11806492703664302850080) (lf 11806492703664302850080))) (node (node (lf 118759605141652) (lf 123709085573325) (lf 3506545) (lf 118759605141652)) (node (lf 10994736881380184383498) (lf 123709890977949) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12148170901) (lf 139104396091597) (lf 12148170901) (lf 12148170901)) (node (lf 13423403142) (lf 3260675) (lf 13423403142) (lf 13423403142))) (node (node (lf 981870491076804746) (lf 7852499029) (lf 3506559) (lf 981870491076804746)) (node (lf 7315365933) (lf 12987084341976047943712) (lf 7315365933) (lf 7315365933)) (node (lf 12953526453) (lf 132506990739632) (lf 12953526453) (lf 12953526453)) (node (lf 50033081278475) (lf 3326245) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 2885804043) (lf 14832738507) (lf 3457359) (lf 2885804043)) (node (lf 160532187676712) (lf 15101272265) (lf 105565599039546) (lf 160532187676712)) (node (lf 96218677297294) (lf 16108036296) (lf 96218677297294) (lf 96218677297294)) (node (lf 68723570860077) (lf 1693423836420964408) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 5301985295) (lf 936862535504150670) (lf 3424615) (lf 5301985295)) (node (lf 15637749927) (lf 68725987057755) (lf 131955220676686) (lf 15637749927)) (node (lf 1080969475564880044) (lf 68726792478797) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12953452704) (lf 8658067569) (lf 12953452704) (lf 12953452704))) (node (node (lf 6107144219) (lf 132506252353743) (lf 3375481) (lf 6107144219)) (node (lf 102816082649227) (lf 139103053766813) (lf 102816082649227) (lf 102816082649227)) (node (lf 1515699) (lf 1135039063399170220) (lf 1515699) (lf 1515699)) (node (lf 5973352521) (lf 3482023) (lf 5973352521) (lf 5973352521))) (node (node (lf 1286173) (lf 14295916693) (lf 1523770) (lf 1286173)) (node (lf 1433647) (lf 123709555343520) (lf 1433647) (lf 1433647)) (node (lf 33539064422427) (lf 203417436569682) (lf 33539064422427) (lf 33539064422427)) (node (lf 12175328513094859710474) (lf 3522863) (lf 12175328513094859710474) (lf 12175328513094859710474))))) (node (node (node (node (lf 1204363) (lf 129206509461643) (lf 3391803) (lf 1204363)) (node (lf 221199) (lf 729159) (lf 1917034) (lf 221199)) (node (lf 1360113478899417126) (lf 196819561496646) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1414162721943142426) (lf 1024117) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 13624254603) (lf 15906611405) (lf 3359067) (lf 13624254603)) (node (lf 1368103) (lf 1558296054712582170) (lf 131953878499386) (lf 1368103)) (node (lf 62126769446957) (lf 1630362445917470794) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723839311917) (lf 14020102025498824900700) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 14161191059) (lf 53331750412365) (lf 3244397) (lf 14161191059)) (node (lf 1400875) (lf 68725987057741) (lf 138553095848026) (lf 1400875)) (node (lf 12550840499) (lf 13429788191944845393964) (lf 12550840499) (lf 12550840499)) (node (lf 1745101) (lf 1056833) (lf 1745101) (lf 1745101))) (node (node (lf 120407060603027) (lf 696403) (lf 3391869) (lf 120407060603027)) (node (lf 1053937981860438154) (lf 139103322218653) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4362543157) (lf 13577380161132188991568) (lf 4362543157) (lf 4362543157)) (node (lf 14564335817) (lf 3359007) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 11208351879) (lf 1053962173263995018) (lf 3522881) (lf 11208351879)) (node (lf 6509830173) (lf 729173) (lf 105563585773596) (lf 6509830173)) (node (lf 97318524510375) (lf 1908841) (lf 97318524510375) (lf 97318524510375)) (node (lf 12550750362) (lf 139104664330421) (lf 12550750362) (lf 12550750362))) (node (node (lf 11476885643) (lf 43435743043599) (lf 3244381) (lf 11476885643)) (node (lf 11342766215) (lf 120960977617098) (lf 123158187999296) (lf 11342766215)) (node (lf 106114751783081) (lf 130307900137643) (lf 106114751783081) (lf 106114751783081)) (node (lf 11806492703664571351088) (lf 139104597410012) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 10537312403) (lf 62128917192781) (lf 3375473) (lf 10537312403)) (node (lf 58827026554891) (lf 123709890978005) (lf 131957099724906) (lf 58827026554891)) (node (lf 7852171315) (lf 132507057873069) (lf 7852171315) (lf 7852171315)) (node (lf 598087) (lf 3162371) (lf 598087) (lf 598087))) (node (node (lf 120409073868947) (lf 14228807826) (lf 3408255) (lf 120409073868947)) (node (lf 7315234859) (lf 1843297) (lf 7315234859) (lf 7315234859)) (node (lf 12953526441) (lf 132507057856721) (lf 12953526441) (lf 12953526441)) (node (lf 1663051) (lf 3178789) (lf 1663051) (lf 1663051)))) (node (node (node (lf 109962438189190) (lf 7315529805) (lf 3342661) (lf 109962438189190)) (node (lf 15100813469) (lf 6510288981) (lf 128653330300956) (lf 15100813469)) (node (lf 96768768688294) (lf 7584161865) (lf 96768768688294) (lf 96768768688294)) (node (lf 35738222026797) (lf 7852466233) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 1171471) (lf 1504245711217672206) (lf 3440993) (lf 1171471)) (node (lf 3825606697) (lf 1810525) (lf 119860592590926) (lf 3825606697)) (node (lf 132504104607913) (lf 1941613) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115288670369) (lf 139104597410012) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 118759605043336) (lf 132505178595533) (lf 3391859) (lf 118759605043336)) (node (lf 102816082665643) (lf 139103053766869) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443154611) (lf 139104396091565) (lf 16443154611) (lf 16443154611)) (node (lf 1646665) (lf 3293443) (lf 1646665) (lf 1646665))) (node (node (lf 981886983818403986) (lf 14564368595) (lf 3539327) (lf 981886983818403986)) (node (lf 11879686315) (lf 123709823844560) (lf 11879686315) (lf 11879686315)) (node (lf 12953526441) (lf 1085497268139327664) (lf 12953526441) (lf 12953526441)) (node (lf 58829174300683) (lf 3162411) (lf 58829174300683) (lf 58829174300683)))) (node (node (node (lf 5033287691) (lf 15906480331) (lf 3490127) (lf 5033287691)) (node (lf 1417385) (lf 1794139) (lf 113262180548666) (lf 1417385)) (node (lf 1450033) (lf 16108036264) (lf 1450033) (lf 1450033)) (node (lf 68723570860061) (lf 1693423836420833336) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1216014783430647818) (lf 114363102478478) (lf 3457383) (lf 1216014783430647818)) (node (lf 12416589993) (lf 53332555816989) (lf 138552290541646) (lf 12416589993)) (node (lf 1080969475564880040) (lf 68726792478765) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 106115221553312) (lf 8658067553) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 3959644171) (lf 132506252353741) (lf 3424633) (lf 3959644171)) (node (lf 129205167055019) (lf 139103322218709) (lf 129205167055019) (lf 129205167055019)) (node (lf 1515687) (lf 1974385) (lf 1515687) (lf 1515687)) (node (lf 7047094345) (lf 3514795) (lf 7047094345) (lf 7047094345))) (node (node (lf 990879889489084564) (lf 16443449557) (lf 1572928) (lf 990879889489084564)) (node (lf 26941189349415) (lf 1013430876934635680) (lf 26941189349415) (lf 26941189349415)) (node (lf 32439015923739) (lf 203417436569650) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410416455883) (lf 3162419) (lf 120410416455883) (lf 120410416455883))))))
set_option maxRecDepth 65536 in
private def p2498663 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135623d812508fd 0x8fa26bc1e70391 0xf9a26cc24303c2 0x11b420643e788da) (w 0x103e1f0840e89b7 0x128a26ec46108bd 0x118421b44df80c6 0x24417a443788be)) (q (w 0x1386188839a88bf 0xf8e1f1846b0771 0x11b423544e388ba 0xbd4272c3b90866) (w 0x10fe1ee843e89cf 0x138c27044e9861a 0x13b610182ae89d7 0x113a26bc21b09ad))) (q (q (w 0xfb2277c46b08da 0x116c22343ed87c2 0x13c60e083470826 0x1262279c0df0239) (w 0xe7a27ac4c5057e 0x11d41dc439f89c6 0x13de1f583df09c7 0x121227cc0630111)) (q (w 0x118c1ff44fb8122 0x13f61a5837287ff 0xbe417d827709ad 0xcc226bc2b30562) (w 0x11a421a44ff8696 0x10ec21c443588ce 0x1076229841c8a03 0x107a281c26105f9)))) (q (q (q (w 0x14161fd841f8876 0x141e033806b0011 0x142603280690011 0x109e219846d084d) (w 0x1282203c469080d 0x105a236c5090a0e 0x141e1fa81c107b6 0xb8c16f82590391)) (q (w 0xee2284c2f905fa 0x95417d447188e2 0xa7414d81c905c6 0xb7c0e4450b8a12) (w 0x1c03b450d85c6 0x9540e4407780f2 0x108e230842280f3 0x6f21fec3e107f9))) (q (q (w 0xb640e4450f8256 0x144e23484668a23 0xbca1f5c3df07d5 0x2921efc3df0872) (w 0x10440e044398256 0x2741ed83f48a2b 0xfd6097843887b7 0x45a21cc0dd0011)) (q (w 0x11a4214451781be 0x8ec01680428a33 0x66424d451b8482 0x136c235451d8336) (w 0xc2a235c3b90366 0xc04264430b8622 0x125402e84c089b7 0xdd40f483208a3f))))) (q (q (q (q (w 0x10ec23a452186f2 0x148e0a3818a88eb 0x14960f381eb06f5 0x13021eec3dd08a1) (w 0xb0624a84cd0582 0x83a228c46108b1 0x116612082430436 0xdec1ba822506b5)) (q (w 0xdea294c0c30a4f 0xd6c0e182250642 0x14a6294852b8a42 0xac415a821d0419) (w 0x14be0a4818c8a5b 0xe82298c0bf0271 0x54c0c6453388ba 0x14de05f80a48a6b))) (q (q (w 0x14e608d811d01ae 0xfbc29dc463079d 0x33c29ec09d0002 0x11a422b40c98192) (w 0x115e066810c819f 0x58a00bc1ed002d 0xf3c00041ed8286 0x7840ea43cf87a2)) (q (w 0xf461c3838083c3 0x78612181e1047d 0x47408d80f701d1 0xf861f084088a7f) (w 0xcd2204c3870755 0xcd22a0c02f0062 0xcca2a1c02b005a 0xe141d745458696)))) (q (q (q (w 0x15261c283b28a8f 0x2ca1d7c34b075d 0xb5c288454b8176 0x9fe13f839285af) (w 0x14461be83370a8d 0x462221c4530885 0x462229c0f901f6 0x11a422045478176)) (q (w 0x153613d826e8883 0x9022a7c16f0371 0xc04196455184b6 0x155614183b48aa7) (w 0xbda2abc387097d 0x494244455984ba 0x157626a84888ab7 0x72221ec4610879))) (q (q (w 0x67c247446185a2 0x157e0518140833f 0xdcc1bc80c10641 0xb3e16784608ac3) (w 0x4f609f809f0279 0xc9a09fc3010961 0x96403c44618a22 0x429d841080f3)) (q (w 0x9840e442598382 0x1046283809c84c3 0x141e17d81e705f1 0x1446014800f0011) (w 0xfd229dc2d30765 0x11a41f443f582d6 0x158e1c3839e87d3 0x11ba2b2c4e505e1)))))) (q (q (q (q (q (w 0xee415185678a32 0x7c40fa82588ad3 0xabc018820c83e3 0x55c1c941f58562) (w 0x15b613182f68ad7 0x5fe196817f0705 0x15be18783850735 0x10a22b8c0950375)) (q (w 0xa6c0e443e987d2 0x97c130429d853a 0x9862a3811c84bf 0x10a6120800f0a35) (w 0x146e0188029047d 0x7f41ec840b0835 0xd4419841fd8002 0x106e12582f486a3))) (q (q (w 0x11d61dc84750849 0x3922a3c46f0771 0xb2c2b2457381f2 0x15de15e85648aeb) (w 0xee4233846908dd 0x702234c3a708cf 0x3e419a4417882e 0x10ec212446f86ba)) (q (w 0x8fc008823a884b 0x7522bcc25d0023 0xbda2bdc23b0022 0xee22bec227044a) (w 0xc4418344ef89de 0x104e20981c08aff 0xaba2c0c00f0481 0x7022c1c20105a2)))) (q (q (q (w 0x3cc27841c1882a 0x10de21b839a882b 0x98a215c43b0855 0xcc105443b838e) (w 0x292278c3330662 0x159c1524585826a 0xc3c1ba42a58772 0x15b613c856c8acf)) (q (w 0x13822aec1ab0ab9 0xf3422f44e18786 0xf5e1eb800088bf 0x21ecc3d90001) (w 0xf5400043d387a6 0xf561f7809c8003 0x2721f7c3f10139 0x11dc1dc409d87e6))) (q (q (w 0xee623983b887e3 0xf4a1f9c46307ed 0x116c1f743d388b6 0xfde22d841287df) (w 0x2209c44d0841 0x10c41eb4001889a 0x70621881c087af 0xf62202c40b0809)) (q (w 0x9ec2b543d98816 0x10861df85768817 0x10c614a828f0381 0xda41d481ad0739) (w 0xf8c1ee851308ba 0x1042226c3b90a8e 0xc5420841dd83ba 0xbc07343158626))))) (q (q (q (q (w 0x118e025818c88b7 0x15ea239c3e30819 0xd542b041ff83fe 0x8ec016820e88ef) (w 0x3ec1ad402d8482 0xf6a1adc37306f6 0x14642a3456b834e 0x15de01580e68a33)) (q (w 0x16122bdc4730369 0x6ec0de817702ea 0x5de1aa83b482eb 0xeca1aac4730361) (w 0x3e41ae447384f6 0x11be23783308b0b 0x11222c3c34b09e1 0x3d42c4c3450382))) (q (q (w 0x163600880088b17 0x1042156c2ad0a36 0x11ba28dc3430682 0x5c42b8458f8406) (w 0x164e10e83308b23 0x165619380ef0691 0x7222b4c1f30ad1 0x112a174c2e905d6)) (q (w 0x111c1a242eb87b6 0xde40f48374868b 0x854108823086eb 0x112e10f820c888f) (w 0xb361fb842f0599 0xd361a682010661 0xd9c1b682190829 0x84419343f78622)))) (q (q (q (w 0x10d417844158432 0x10d6036818c885f 0x7ae0f381eb09f9 0x165e159804b04dd) (w 0x71c16882010b06 0x160e12f82fa85a3 0xa2a2ccc19b08d5 0xe5c1d5459b83a2)) (q (w 0x118e0268462872f 0x12c2cec20d0565 0x167e0fa826f000e 0x16122a4c549073d) (w 0x16161988335044e 0x11821efc3df09c5 0xac4159826503de 0x165e2cb82ae88c3))) (q (q (w 0xd422d0c19b0361 0xd4c1da43518402 0x169603780088b47 0x169e238845106f9) (w 0x222d4c52f0011 0x51c05245ab8292 0x16be135859a8b5b 0xcdc1d8447588ea)) (q (w 0x16ce1ab83b08b63 0x163c2c281c70b2d 0xa0c13d84ec8b6b 0x16d610185b484f7) (w 0x81c19a802b047d 0xede20583b68b6f 0x13b4159804b0559 0x4a41ed42ad8406))))))) (q (q (q (q (q (q (w 0x1c40044127824e 0x87c1b9407180de 0xdde19b83768817 0x512205c40b06b5) (w 0xf9401f44ed8802 0x34419645b987a6 0x10de21b82f48b77 0x6d22dec1c706b1)) (q (w 0x103417a83a106ca 0x11c41f1850109ba 0x9ac145436589c6 0x78c0f5802c8743) (w 0x101420b41eb8386 0x6122dfc14f028a 0x28c09d45c187c2 0x88401a45c38142))) (q (q (w 0x171606e818e8443 0x146a2e3c0df0325 0x6c218bc3170632 0xf5218cc1670346) (w 0x7222e4c1210246 0x2722e5c2e505c2 0x63a2e6c1210246 0x37c0c745cf80da)) (q (w 0x7f600f81fc8ba3 0x174e159804b055d 0x109e17884270545 0xcd4199821f0415) (w 0x17561e684e28417 0x175e0c780490315 0x8fa2ecc05d0111 0x96c11d45db8086)))) (q (q (q (w 0x177e1f784188bbb 0x27e04f812d0a41 0xea22f0c0f90149 0x3b429e433f867e) (w 0xcd42b9833081db 0x178e054853c8ae7 0x41a2f2c0cf0701 0x4d40dc45e787fa)) (q (w 0x17a628e847c826b 0x15422f5c27904dd 0xb8403c455183a6 0x752170c2f905fa) (w 0x78c0ea41e583ca 0xbf6180837e83c7 0x17b6199821f0669 0x8d22f7c03d0901))) (q (q (w 0x16c248423583a2 0x16c24c45f1893e 0x16c24a45f3894e 0xd3e1a783328beb) (w 0xfe227dc4fb08fd 0x45a069c0d307ae 0x175c288c1190a22 0xe4a2fbc0d7031e)) (q (w 0xad22fcc3b10506 0x5740c545fb809a 0xd4c2fc85a28bfb 0x15562aa839286a7) (w 0x17e608e80d90a7d 0xd22ffc357013d 0x54c0c542298452 0xe462aa839082a7))))) (q (q (q (q (w 0x155615e82bf0935 0xdea300c0d708f5 0xafc246460384be 0xb2c26346058946) (w 0xd622aac5550926 0x37c1054607844e 0xb062aa82c08c13 0x15561d886070765)) (q (w 0x4c4303c12d0149 0x143416b82ec8c17 0xb5e14182e90446 0x772174c0fb0bed) (w 0x3c405b8151042a 0xda41d483a706ce 0x93417940f1877a 0x46c01580e883bb))) (q (q (w 0xef618883688057 0xd2c1da460d824a 0xec416b83b48c1f 0x1846018807285af) (w 0xa9a12fc25f05ed 0x33419442a783e6 0x1856101823e8c27 0x13a618084e90771)) (q (w 0x6fe097816f037d 0x134221dc1c50875 0x4ac0dc461783e6 0xed401282288c33) (w 0x140a012c07f0106 0x1362114c1c3053a 0x135a26cc1c3041e 0x442ed44d785aa)))) (q (q (q (w 0x176e01c83d88a07 0x1022013c0270441 0x79c0f542218776 0x7ae1dd831883cf) (w 0xd4a0eec3c903b9 0xf0c30643198146 0x10261e184ea86a7 0x7fa275c3bb0ac5)) (q (w 0xf1421b41ff8386 0x11361dd844c886f 0xfda2b1c3c10b31 0x66423543f78786) (w 0xc00280728b33 0x1836180830880e7 0x29430dc16b0371 0x187e0e884be8c3b))) (q (q (w 0x752310c0ab0a41 0xcc0f044d989b2 0x189615f84828c47 0x7160e281c70ad9) (w 0xccc198803301c9 0xccc2f6835c81cb 0x15b62a0800886bb 0x17b6001820703c1)) (q (w 0xcb2313c1f30551 0x8e4198462983e6 0x632315c3790473 0x18b6051852308b6) (w 0x18be00280b302c5 0xd2c318c2d30769 0x153e09b854e8c67 0x16ce1ab83910b65)))))) (q (q (q (q (q (w 0x6e231ac5230149 0x1d2291c523021e 0x18de2eb818f0062 0x17ee03785fb0319) (w 0x105a31cc06d0565 0xe441d8463b824e 0xe442de83928723 0x18f60ac85bd8aaa)) (q (w 0x18fe2de80fb0721 0x19061ae80fb0665 0x8861dd84670441 0xe6a233c06f0a21) (w 0xeec28d8317052a 0x138c20f8236862f 0x13e402d84928c87 0x7cc26046458112))) (q (q (w 0xf1427346478972 0x42428282328c93 0x179e2f383f08a0b 0x12ca325c03d0971) (w 0xa7226ac55b09aa 0x2b408d42e585ca 0x193607983a8815b 0x15aa327c2c30381)) (q (w 0x7406a41a38346 0xb1c16184168ad7 0x82610483348ca3 0x15ae083856b0215) (w 0x193a20dc2990835 0x1940c6464f858e 0xe741d283688ca7 0x185601b8614874b)))) (q (q (q (w 0x146a32ac4430651 0x4232bc2970532 0x3cc2c446598406 0x196e02f83ce8b13) (w 0xfc21a2c3ef0689 0x2441aa43ef8b82 0x95612a829c8b83 0xa7231dc24f0c75)) (q (w 0x196c1ea465d844a 0x198615e83aa8cbf 0xde2331c03907ad 0x19741da46658696) (w 0x197616982fb05f2 0xec2333c25d06f5 0xc041c1466982b2 0xde41ba82d68cd7))) (q (q (w 0xbae17583488cdb 0x7bc11e466f82d2 0x151c220832c847b 0xd12339c3010ce3) (w 0x19de10c867581e6 0xf4233cc31b0391 0x37c23d467b84d6 0x19fe08d847a8cfb)) (q (w 0x47c01b80a70206 0xda61b484888d03 0x11ea341c2bd0905 0x10408e4685822e) (w 0x1a2614982f08d0f 0x1a2423c82cb0915 0x120412684888d17 0x10e621c847a8d1b))))) (q (q (q (q (w 0xb32347c12508d5 0x13bc1b6469184e2 0x1a4e34684e689df 0x112a18dc31b06f5) (w 0x122a225c033065e 0xf3c22246838d06 0x7060e085cc8d2b 0xb2616482c5082d)) (q (w 0xbc20d4c1a90441 0xfac2ec46838d06 0xeac10b858a8d2f 0x18c23e4217874e) (w 0x162e1ac83b4874f 0x1a3a329c1490ca5 0xce425e43cb8796 0x92c273468f8976))) (q (q (w 0x24c2cc46998522 0xaf42614093879a 0x99c12c469b89a2 0x1a76047848e84cf) (w 0xaa234fc2bf091d 0x1a8603081f983f2 0x2222d7c5af0975 0xf404786a380b6)) (q (w 0x1a9625284bb092e 0x124c01e808f0c89 0x11e2353c4a1096e 0x15d423c408f811e) (w 0x176435346a98916 0x12222ecc645091a 0x189423c46a786d6 0x1a3e34784be8c4b)))) (q (q (q (w 0x1aae2db82030ae5 0x3922d9c0a30b65 0x17b2072c5b30696 0x93427345438a86) (w 0xe9e1d384828bdb 0x1342272c4e50d05 0x222341c4a9019a 0x51c31646ad8bde)) (q (w 0xc441f185328c5b 0x1abe0ab814a8a67 0x176209dc0fb0275 0x17425045d98bde) (w 0x4c059405d891a 0xf8c219868a8d63 0x15c4047868a8d67 0x13ba345c3e30866))) (q (q (w 0x5c434546b58622 0x1a4e14986928d17 0x94401c827504b1 0x80c27a864509c2) (w 0x91410a85b70ae6 0x1174149856509ce 0x3f427183eb07c6 0x91435584a089eb)) (q (w 0x13d42b284e70c0a 0x3f417786930526 0x164434580fd01ca 0x1186180846089eb) (w 0x17bc2ec808900b2 0x118424b45738d4a 0x154a2dbc05900b6 0x8fc24381ef019a)))))))) (q (q (q (q (q (q (q (w 0x16dc0444553806e 0x15cc23e85530c8a 0x15942738245056e 0xfac22080cf0526) (w 0x1a2c27a84e30a8e 0x23e2c8808f0b22 0x165a27ac5d30b19 0x8060e382010b0a)) (q (w 0x1d41a582ab0661 0x18bc017862d0c1e 0x16b40c5818d014a 0x4ec1c8402f826a) (w 0x6e407e802f0b86 0xbe047868b0ae2 0x16431b82030d59 0xbd209ac18f066a))) (q (q (w 0x1a34219813b8526 0x4d431b820307ce 0x4d60dd808b066a 0xfec09dc5010275) (w 0xf9e34685ef0212 0x4ee1b5813b08a9 0x122409d82450a05 0x31c19780e307ce)) (q (w 0xe4431f8337026a 0x15c401780a1026e 0x22c0dc811f01fa 0x5c4047868b0376) (w 0x23e07e84d4805f 0x712071c3c30779 0x124317413584ee 0x4ee1e685c0826f)))) (q (q (q (w 0x19820e2c3c50835 0x5ac29143bd877e 0x8061a6820087cf 0x9bc13c81c70b39) (w 0x38c26242798a5a 0xfee3128564869b 0xbb40e182230ac1 0x88e1da83b10506)) (q (w 0x6ea141c0a702c5 0xbc242416b82d6 0xbdc13d843a805f 0xb4c29d827f0726) (w 0xbe04c802e84f7 0xbe01781710375 0xa6e17c829b0b05 0x145a176c2d305f5))) (q (q (w 0x37c31a43938156 0x106e14984a28763 0x121404580950d65 0x600084ec8877) (w 0x11ea21dc0990875 0xfd40dd4455805e 0x6f421d802f08f6 0x15d4246402f8876)) (q (w 0x3c20ddc4a90946 0x1a8c24d40f18a36 0xf9c0b143f58952 0x4ac097863f0b5a) (w 0x4ae0178455036e 0x5bc1c885e10bf9 0xbc09581b90c36 0xec409783928257))))) (q (q (q (q (w 0x5ac31f412f8632 0x1154097812b037a 0x17fc30e412b805e 0x4ac097c54f0266) (w 0x38a095c02f08aa 0x45a099c11f0b62 0x7fc2c5402b8056 0xfec122868d056e)) (q (w 0x138c28084e705e2 0x11540178619090a 0xc04143830682df 0xa4c26584c90622) (w 0x10f4045809502de 0x5be0b8809908e2 0x10241c281330371 0xbc1dc83dd02e2))) (q (q (w 0x91430a868c8267 0x17cc27383fb0112 0x138c1f581330996 0x4ac045816f012a) (w 0x4ae1498484812b 0x29204ac099012a 0x5ac22a850f037e 0x4bc22a4095812a)) (q (w 0x11aa017c02f012a 0x194432781a30b9a 0x10bc1de40958aca 0x3d4071412f857a) (w 0x105c09383db08d6 0x10240b4816704ea 0x49e1f1844f0a66 0x49a099c0e10411)))) (q (q (q (w 0x19242b2824f04a2 0x49e017847f0526 0x5ae06f81490325 0x5be2b2869f0959) (w 0x12aa0b8c0910d39 0xb7415840918122 0x6e617784fa836f 0x5e02a801700a5)) (q (w 0x49c029c02f0371 0x1a6401f40558912 0xf641e9841707ca 0xe840e78258807f) (w 0x124c16081a8824f 0x7642df41a9898e 0x9ac14585a70706 0xaec34d83010373))) (q (q (w 0x10942b286490572 0xa4c238845109c6 0x6fe135866a837b 0x2520b5c16b0011) (w 0x7ac1cd81690626 0x11c426e838709d6 0x122a04ac3e3081a 0x11dc0e441cf8842)) (q (w 0xebc2b784fc83ff 0x192426e82b7048a 0x6e2104c4710aca 0x11c422884e3084a) (w 0x16bc35081268373 0xdc27c424f84d6 0xa1e127827583c2 0x12940dcc3010371)))))) (q (q (q (q (q (w 0x70c10f85608583 0xf3a1c9c02d0476 0x14541c985af0d42 0x9ac1d081cb03b2) (w 0x10ac15c82bb048a 0x138c2b284e7084a 0x73a1d7c29300aa 0x18ac08d43b18526)) (q (w 0xec21dec1310156 0x15414983af0412 0x71c12b81fe875f 0x8ec0e884b684af) (w 0xdcc18781e5060e 0x19cc19481ef066e 0x110412280cd0602 0x151c27384c3087a))) (q (q (w 0x254263820908e2 0xc5204ac2930942 0x7ac1cd83a901e6 0xb0c1c3819b0ac6) (w 0xf8c232845d081a 0x8ee2738565042a 0xc5609880ab022d 0x16a21d7c3af0905)) (q (w 0x187c14543b18b8a 0x24019818e87cb 0xadc15882b308c6 0xc3c1bb40338aca) (w 0xeba1bbc39b0752 0x80c1f240338066 0x109415882b304ca 0xf962b284e3056e)))) (q (q (q (w 0xa2a019c2930065 0xac413285a70606 0xe1c2b2839b056e 0x138c21283e308ba) (w 0x11aa181c4b50526 0x19440d183db0c9a 0x59c0b4839b03be 0x139c275845d08ca)) (q (w 0x68e1c383e30aca 0x5ec065866f0361 0xe0c19683270716 0xacc13281ef0b4e) (w 0x110415b82150562 0x139c180840d08a2 0xf8c23885470aca 0xd7c0d184a909a2))) (q (q (w 0xf940d1830282f7 0xebc019830302f6 0x5ee149802f00aa 0xadc0d1c54d0765) (w 0x2cc2a5831a83bf 0x134136816303fe 0xeca026c24503be 0x594026415782ae)) (q (w 0x139c15b82b10a92 0x1540bd83af0aca 0x2042db404d8526 0xdc0238089004e) (w 0x12ec10282410012 0xac40e88461094a 0x99414581cb0566 0x110415b82450562))))) (q (q (q (q (w 0x139c1f5842508a2 0x11c42a382090aca 0x5ec14985ff09c6 0xcc1d78055009a) (w 0xce0e884aa804f 0x6f4256846d0351 0x9c017817905de 0x131c11d84a0809b)) (q (w 0x13401781cf095a 0xb2c247404d8526 0x15d424b417b896a 0x14741f780cd0d06) (w 0xbbc0dd856502f6 0x1ae03586a88353 0xdc1fa838706ed 0xfbc08f80c70232))) (q (q (w 0x5ec122851d08d6 0x139c22e846507d6 0xf8c27181bb0aca 0x19c0d4847b05de) (w 0x1c402c806b0012 0x154017804d0526 0x254256404d804e 0x25614984e480d7)) (q (w 0x150400480670d51 0x9c02680950526 0x25615c8126809b 0xf420c81fb0659) (w 0xb1401f83d30192 0x130c24983010112 0x138c21283eb012a 0x139c10a85470882)))) (q (q (q (w 0x15240b481670aca 0x1a40b78565056e 0xbc00480590032 0x9c2b6804d004e) (w 0xafc0dc849680d3 0x12da0b7c2150572 0x13a40e581d1005a 0x58c053816f0986)) (q (w 0x9140bb854902ca 0x5e42b284e7056e 0x5bc1a5822282df 0xbbc034804900ca) (w 0xa4c026802700aa 0x120a034c02700e2 0x9c03d8019012a 0x139c10a84e3084a))) (q (q (w 0x1ee14980690aca 0x83c16682870581 0xa2c0e181d704e2 0x10941f581cb03aa) (w 0x25610a84e30856 0x10ac21282b9049d 0x2541c9821509c6 0x1c03b807d0aca)) (q (w 0x139c122804d0746 0x1a4013807b0526 0x15423d806b00aa 0x9d2035c069005e) (w 0xe4c0ea81c3041e 0x16bc0fc812680ef 0xae4160807704d6 0x138c215842507d6))))))) (q (q (q (q (q (q (w 0x15942738215048a 0xc3414485a680ef 0x4740ad80a7070a 0x224180803702da) (w 0xc5403b84c3014a 0x10f403585ff01d2 0x164271847107d6 0xa4c0228007009a)) (q (w 0x154013807b0092 0x19a40b1406b80d2 0xef4290810f014a 0x124307821d09e2) (w 0x1504198809f0012 0x1ac1a5854501ca 0x1a402a804d004e 0xc40d182ae80d7))) (q (q (w 0x9c2b282b70012 0xdea03bc04d00d6 0x4dc0b180bd0a96 0x1262a481650092) (w 0x22416280d1007d 0x1274258848f0ce6 0x139c10a84e307d6 0x7401f407b8aca)) (q (w 0x123433982c50112 0x85427183eb094a 0x1a4201fc56509ce 0x47c14581d70b32) (w 0x90408c81cb03aa 0x25601b808880fb 0x3a403d803f00fa 0x7bc02480fd0bfe)))) (q (q (q (w 0x8542e9817703ea 0xadc1f58425048a 0x19c2b284e309ce 0x16403b80070096) (w 0xa7c02a83a3004e 0x1a4017804d00d6 0xc401481e0807f 0xfe149803e8063)) (q (w 0xd2c19882ab0769 0x134035803f0093 0x9e029802700aa 0x50201fc1650505) (w 0x10429f404b817e 0x87c2cb404d8162 0x37c09c4053838e 0xccc1b980c101ee))) (q (q (w 0x894198406986f2 0x1de1ee86a680d7 0x12e203dc08d08f1 0x4b423d407d8122) (w 0x4ec28983968123 0x131205fc5470aca 0x125207bc4b7049a 0x4660b884af011a)) (q (w 0x1222093c34b06e9 0x4c4056412d8786 0x4ee1e3847e826f 0x5be1a582d70ac1) (w 0xbca0b8c69709c5 0x2020bdc2470576 0x9c412c4047808e 0x8405a80ec8103))))) (q (q (q (q (w 0xff4044810b0212 0x6d40d9815107da 0x2c427940ed881e 0x68e1c384b48217) (w 0xe820d4c26b0549 0x9ac15441b9884a 0x6f6098847a8377 0xd220e3c3e90551)) (q (w 0xc31141cf8d2a 0xac2073c0e70aee 0x11ea023c067008e 0x47423d40678a22) (w 0x77e169859e83af 0x11ea0fcc2e302ed 0xd5c1da41ff8c16 0x18c0e384f88413))) (q (q (w 0xbdc1228232838f 0x88e1a582d6843b 0x86e198821b09e1 0x15ea11dc0c1063d) (w 0x4ec0d4424f824a 0x9d62f2854684db 0x8a611485cb0535 0x8a2141c0a10abd)) (q (w 0x107c2714229812e 0x63422d818a850f 0x74065853c8513 0x138c1f58089030a) (w 0x11a20c2c547080e 0x1844158429b870e 0x5840c942a5855e 0xaae09d85468327)))) (q (q (q (w 0xafe2628063094d 0x41a160c38706fd 0x38419a4107824a 0x118c29640e1840e) (w 0x15a103c00700de 0x30427e4015802a 0x25c17d40578cca 0x1a3424240c185ce)) (q (w 0xc543038116858b 0x6fc25d42cb828e 0xbf426142d7896e 0xbbe09d84e285c7) (w 0xb8e1c0826b05c5 0xcca17ec38b0191 0x9f4137430381be 0xdd627b84f88637))) (q (q (w 0xc21bbc01308b1 0x1ac42c040318006 0xf1424240b38166 0x79c2864381805e) (w 0x97428482ed05f6 0xa2e132828a83cf 0xbb625881bf0959 0x97a1c1c6790c05)) (q (w 0xa2a0e4c1c90a4a 0x5cc0b1425f83a2 0x2c423d428b815e 0xebe03d847e872f) (w 0x5da06dc0db069d 0xf042d0417785b2 0x9e1e2802685b3 0x14a097c3bf025d)))))) (q (q (q (q (q (w 0xba41814053844e 0x8061a88200844f 0xd92174c3c30d69 0xf0c1d2434f879a) (w 0x2fe1e680be86a3 0x6ca1b2c3c70a91 0x14ca0d5c1ab0276 0xeec14d41b38786)) (q (w 0xe961e485ec8537 0xcfa056c0410159 0x2641c0419d833a 0xbe017812d02ea) (w 0x121204cc0ab08f5 0x33c17140ab89ce 0x5d60ab80a4825b 0x222171c0630c4d))) (q (q (w 0x22202ec64500ba 0x185c263433f89ee 0xacc2f582b48703 0xcc42f08334856b) (w 0xef60e884bc8777 0x19421e0c55d08d5 0xbc617882f50496 0xeba17ac06d09ad)) (q (w 0xf1617383c3805e 0x15fa153c519054d 0x12aa1e3c1d10602 0xfba1e4c4910332) (w 0xa1c11a43cd819a 0xf40468170850f 0x4ec26284b30932 0x157403b83b8811b)))) (q (q (q (w 0xbc09d846708fe 0x63c1ab80fb066e 0xbdc12283b501f2 0x1de05183b304fe) (w 0x5c626281bf099d 0x5c41e9c12506d5 0x11c41dc845107ba 0x4ec2fb847b08fe)) (q (w 0x50c07d8337005e 0xd5c2d180f90316 0x9fc17b8245076a 0x1de03b80a30766) (w 0x63c0b8c03100e9 0xb9c16980f90bae 0xd5e051839100ee 0x1d21edc0a30721))) (q (q (w 0xd3203ac18f0bae 0x234176812504da 0xee423d80cf07ba 0xadc09d84530556) (w 0xa402c818b0286 0xcdc07c8075031e 0xb9c169831907b6 0x130a014c02f00ee)) (q (w 0x6a425b4075878e 0x3e40c780590052 0xadc017813b07b6 0x16cc1ab807705a6) (w 0x1de0ac83b28053 0xbcc22f82910591 0x2e405a8308811b 0x22c17d84fa8173))))) (q (q (q (q (w 0x56618084a481f3 0x11ea136c29309cd 0x15c09c41118222 0x164c2c342918cca) (w 0x8e414842c98696 0x188408d42398696 0xc66017847e85db 0xd5e13580630551)) (q (w 0x15ea085c0410215 0x14e429a806d00f6 0x47c017813b02ca 0x6240b143db8236) (w 0xf760588687056a 0xbc09d8673090d 0x2c40858687018e 0x2c41ed83dd03de))) (q (q (w 0x177c0fd43db8082 0xca207ac21301ea 0x7c05a80f50602 0xfc41fe81090bce) (w 0x2d60a883b90886 0xc9405cc0b90191 0x5441dc843f016a 0x2d603d846b0af6)) (q (w 0x10fc18080b90ce5 0x11ac2bd81510772 0x1b403d80b50173 0x2e423d40b5853e) (w 0x1fa05cc02f0276 0xebc16a82b10636 0x7bc05c808b09f6 0x11ec09d80b5056a)))) (q (q (q (w 0x8ac017831907b6 0x2342ed8088816b 0x1214122807b08f2 0x15e4008805900da) (w 0x159c184408d856a 0x19cc19380ff066e 0x156c180808d03de 0x14041f580b5023e)) (q (w 0xee4221843f05de 0x4ec18c83db08f6 0x15aa05ac487005e 0x6941fc81a10bc6) (w 0x11e41eb83c1011e 0xff40448039011a 0xbbc1f883eb0a02 0xc8c23d81790276))) (q (q (w 0xad4036807b00b2 0xbc1ed80b50406 0x54a03dc0050632 0x36c03480a5065e) (w 0x74c12d85dd041e 0xbc19080030386 0x30c18f80c300f6 0xccc19b836880d3)) (q (w 0xff42278109018e 0xb41f883e3006e 0x7a423d855d0482 0x8ec05681c303a6) (w 0xbc09d831f063a 0x53c000402d861e 0x6fc18086a106fa 0x10ac241848704d6))))))))) (q (q (q (q (q (q (q (q (w 0x4ec2a380cf09c6 0x23603d8179005e 0x2b6241867b0915 0x88a05ac547019e) (w 0xbc11c82910aa2 0x7a414583208173 0x30c21481628187 0x4ec05c80b50286)) (q (w 0x1a401680db005e 0xc64046810b00f6 0x50c0b780b48173 0x2e40e9801302c6) (w 0xbc09d802d011a 0x4e034807b0632 0xd42016c02f09f5 0x1e2034c48b0622))) (q (q (w 0x3e417c80250502 0xebc03483c50052 0x22c01681af0912 0x15ec207844f08ba) (w 0x4ec04783f107c6 0x960b28319005e 0x1a1c08d80d70095 0x9423d80410162)) (q (w 0x4b42a34025805e 0xbc09d80b48097 0x58c0a1863f00d3 0x46c06b81410142) (w 0x10405886870216 0x1e6012807b005e 0x33c24181bf090d 0x1ec017813b0a8e)))) (q (q (q (w 0x58c0078376811b 0x1ec001808d0286 0xf4c244400f804a 0x9140638333066e) (w 0x29c05780b30bce 0x113c2ae847b02c6 0x236017813b07c6 0x63c0f780590375)) (q (w 0x34062408f866a 0x2b2006c3bb0486 0xdc006832f0722 0xfc41fe80c70212) (w 0xd32006c547019e 0x341998337011e 0x157423d80250026 0x113c271842b027a))) (q (q (w 0x50c017813b07c6 0x1e40078161028e 0x3c046831900f6 0x3618c802500f2) (w 0x97401682450155 0x4ac017813b001a 0x1a2007c00d04ba 0x15c012c1630286)) (q (w 0x14c409c820f0176 0xdec1b980fb043e 0xc017800f0022 0x3e006801300f6) (w 0x15e412e81e70815 0x58a016c08b005a 0x4ec2bd81650b5a 0x1a1c06b8319005e))))) (q (q (q (q (w 0x2c408d8131023e 0x3c085802d0082 0x58a006c013001a 0xc026400f8296) (w 0x5a41cc80f08027 0x89c1ae402d82ce 0xbec12a82f8809b 0x132415384b880d3)) (q (w 0xefc15e83de80f3 0xd8c32b843680f7 0x37c026408d86c2 0x23e16e8638809b) (w 0x88a055c5b30521 0x55c0b140af824e 0x2ce00280b1001e 0x199205ac0b1004d))) (q (q (w 0x7bc0bf40af815e 0x6dc16e82650566 0x3cc1b081ce8173 0x183408685e7003e) (w 0xee421f83f107fa 0x2ee18086710426 0x1452061c53f08f5 0x1552067c2b90576)) (q (w 0xbc09d40d78c7a 0x3e616982b081e3 0x11ea085c25d047d 0xf419f41278b8e) (w 0x3c4277412b81e2 0x9ac1c385a6825b 0x15fc259413181e2 0x4ee07881b48273)))) (q (q (q (w 0xe7209ec0f10735 0x3c41b5414181e2 0x53e07883668297 0xbca0a8c0f10751) (w 0x3c41d5415381e2 0x5fe07881b082af 0x15920d2c0f106d9 0x3c41f141af81e2)) (q (w 0x6d6078839e8363 0x11c20dfc0f107e1 0x3c42a341d381e2 0x7a607884e283cf) (w 0x15a20fdc0f10771 0x3c423a421f81e2 0x89e07884e88447 0x166211cc0f10b4d))) (q (q (w 0x3c41ef423b81e2 0x90e07886428483 0x19ca12ac0f108d5 0x3c410b425b81e2) (w 0xa0607883ee842f 0x109a02ac0f100a9 0x3c40bd428b81e2 0x3b607880ec82f7)) (q (w 0x15ea0d4c0f10351 0x3c40c2429181e2 0xa9e0788670830b 0x9d2158c0f10d11) (w 0x3c40ce427581e2 0xa1e0788286833b 0xdd215cc0f106a9 0x3c417842bb81e2)))))) (q (q (q (q (q (w 0xbce07883cc85e3 0x93a03cc0f100f1 0x3c4025424f81e2 0x9b6078826c8097) (w 0x18a205dc0f10175 0xc0432a40f18602 0xc3e25d830983f6 0x18ea18dc3110c19)) (q (w 0x7c0dd431d84a2 0x33c1e780610112 0xfac32481af03b2 0xed200fc1e90856) (w 0x12d2112c0c1044a 0xc220cfc5e9033e 0x17a424e431f8672 0x3bc069419f833e))) (q (q (w 0x16940b540d3864e 0x9ba077c0b10266 0x8a41314133826a 0x141c285822505f6) (w 0x5ae1d682f6826b 0x18601d80610111 0x1962112c2d505fd 0x1ae2c7820300d6)) (q (w 0x3cc092812305d5 0xc1c0ed813c84c7 0xb2430741db8626 0x6c22382588593) (w 0x7c412182a30552 0x6e1358295051e 0x133a023c2dd008d 0xa842cd41f18602)))) (q (q (q (w 0x7a420f84250462 0x1a2118c4bd077a 0x96604b82e105ca 0xa3e0f985950c51) (w 0x42214ac1650275 0xff404481ab02fa 0xbbc0df83eb081e 0x1c01882b48213)) (q (w 0x8a41d74007840a 0x11fa0d5c4fb02fb 0x16c140420584aa 0xa8611d84788503) (w 0x34e0f980d30c51 0xa440d3816907a9 0x6c420681eb04aa 0x1040018608834f))) (q (q (w 0xb9c1e1805c83e7 0x1760df83ed02ea 0x17602e816d02c5 0x29402e816d0049) (w 0xc10580d9006e 0x960f980b10082 0x940508173001d 0x960f980050162)) (q (w 0x29202ec641022d 0x17406c816d02e6 0x1dc13d405d8162 0x176012805d05a6) (w 0x1415280970105 0x67c0c0847c8107 0xd4063808305aa 0x28c0aa853b06ba))))) (q (q (q (q (w 0x58c00781430d5e 0x804001802f00ba 0x4cc0df83e1004a 0x17600280410162) (w 0x1242041c1d1046d 0x20e041849f0d46 0xebc03982b503de 0x7a41f6841f0452)) (q (w 0x7b2039c005037e 0x28e0bf818302ca 0x10402e80730049 0x62a02ec02f006e) (w 0x132039c0b10596 0x45c039828304f6 0xbc012805d01be 0x14dc00740258162))) (q (q (w 0xbc141400f8236 0xc2fc800f0236 0x14058802509e6 0x9741b8821a809b) (w 0x1544197856080bb 0x67c10240738216 0x47c0178229075e 0x2c402684f30236)) (q (w 0x17403982c9004a 0x94026811b023a 0x68c13a405d8162 0x58c132814304aa) (w 0x5b41d7819f054a 0x46c08f802f0452 0x17e4007805d0c66 0x9427980050006)))) (q (q (q (w 0x52026c04d0162 0x5b414e816302aa 0xb4402682cf0162 0x17e4002800f00ba) (w 0x2c4012800309e6 0x560fb85ba801f 0x66c0ca82630611 0x184c0ab8348804b)) (q (w 0x5040da830504e6 0x111428a8167071a 0x6c423283cf0bc6 0x6a2026c1fb0886) (w 0x2ec184405d856e 0x2ee0e8824280e7 0xadc15e860f0951 0x37e15b836481b3))) (q (q (w 0x91c11982110481 0x33a085c1e9083e 0xb140a54117879e 0x47607681be8237) (w 0x8c1534133824a 0x37c0d7414b8042 0x5562e8847a81bf 0x7e2ea801f0371)) (q (w 0x2ea068c0d1079d 0x99c01d80890046 0x1074223824b0b36 0x6bc32483ed0846) (w 0x7440df81d303f6 0x5b626f84c08047 0x7a0b9c2930045 0x106c01141818526))))))) (q (q (q (q (q (q (w 0x7c2624183893e 0x26c00b419f8966 0x91c1638152802f 0x54e16e84788137) (w 0x5a401c81970a79 0x93c09983cb02ce 0x6d632581328347 0xbc20dcc2c30b11)) (q (w 0x26c0e28417052e 0x1e603c84c083db 0x7ce09583c905e5 0x7de26086470375) (w 0x5ec0308695051d 0x127c25184a502b2 0xfac0d884330942 0x76408b420183d2))) (q (q (w 0x109415d83a10072 0x45e32481af03d2 0x11ec08b8023096d 0x5d403b81628047) (w 0x8c0588315014a 0x824013800301d2 0xb2414981af056e 0x5b40fb84c88047)) (q (w 0xb240f4842b0046 0xb2415584410402 0xa82011c35f0746 0x20c01b82ed023e) (w 0x7bc0f483eb083e 0x1de072834b0662 0x1de03b82dd0c1d 0x11f2041c1990501)))) (q (q (q (w 0x128a03bc02300ee 0x9402640b18306 0x4840668457038a 0x17c0858109092e) (w 0x10cc095803d00b6 0x6fc1fe81b108ba 0x12ec2f881f2804b 0x4ac01285f4809b)) (q (w 0x2d40514025809a 0x10340b983c90be2 0x1360df83e10362 0x8ec35186810619) (w 0x136c25c849503a2 0xd7c012847b009a 0x74c21e81e907d6 0x167a012c0770162))) (q (q (w 0x9416e81f508e6 0x8e011817700ee 0x106c13580d90515 0x13fc10184a103de) (w 0x58a012c0230946 0x50c08f810f052a 0xf8401b818705da 0x9ac21681c7081e)) (q (w 0x136063806306ae 0x9c020855102dd 0x3942a2804d0982 0x13fc10181ef0696) (w 0x9b2012c023004a 0x83c11f8041848a 0x136001855104ae 0x13401b84f90905))))) (q (q (q (q (w 0x8c01382ef07d6 0x136242847d004a 0x96a02fc0c70229 0x18e32d83d50196) (w 0xbac1ea80d10655 0x5a40318185032e 0xac410a80df02ce 0xd7c1d1826d0526)) (q (w 0x18e24381b10866 0xac412282b709e9 0x1c03181ef04da 0xaac22081b10866) (w 0x8c012847d009a 0x16c05c849480c7 0x11c00b407780b2 0x2940af803500a2))) (q (q (w 0x3a4004853f04c2 0x4e00385ff0026 0x65c10984490691 0xbcc3098663054e) (w 0xe8c009847b019a 0xaac22084c906be 0x7a41f58089006e 0xaac228844100ee)) (q (w 0x18c26d84c903a6 0x9423e804d02ee 0x7c07b40138046 0x5e009826d0526) (w 0x166c00dc1d10035 0x5c26084b904d6 0x7a42158425083e 0xd5c04982cc802f)))) (q (q (q (w 0x59c1c481ef063a 0xd3c270801104a2 0xac41228215033e 0x10cc013826d0526) (w 0x7a421581b108ba 0xd5c10881fc8023 0x13040b682bb0352 0x10ac00b822b0022)) (q (w 0xc8c00983a303d2 0x5cc25e401188fa 0xadc0b280b2802f 0x9c14982b10366) (w 0x71414b83f6803f 0x8e12683a503ba 0x5c0d1801f08f5 0x11f40d884330026))) (q (q (w 0x9c0208658803f 0x9140a982ac804b 0x20c2448311029e 0xcc419a8337018e) (w 0x6c4227801f0406 0x7e009801108fa 0xacc0f780870175 0x16402d849505ba)) (q (w 0x11141248346806b 0xf3c09680e3032e 0x22401d86810146 0x74418580a7006a) (w 0x103418883230746 0xfac25181b1089e 0xf840e9843d03d2 0x132c00884b9037e)))))) (q (q (q (q (q (w 0xab201ac01f0026 0x20c122849505ba 0xcd419b80c7029e 0x113c01a82030662) (w 0x128c26581b10622 0x460088013003e 0x16e200fc01300a9 0x8ac07e84590032)) (q (w 0x9a428a4019806e 0xb8c0e68415079e 0x10ac25c8079002a 0x5626484c103d2) (w 0xe419d81950bc5 0x11ea01ac3530796 0x72c00a80350032 0x132c2bf82bb0636))) (q (q (w 0x13040b684c90946 0x6c4227801f09b6 0xaac22081d3087a 0x3d200ac0130022) (w 0x2a415381950072 0xcb408f805e8033 0x8b4117847b034a 0x6c422784b9036a)) (q (w 0x641e54035806e 0x6c42278353019a 0xd411580070186 0xc4404480a7006e) (w 0x132c03b857f0636 0x7c26d84c90946 0x11442208015053e 0x74c15583eb087a)))) (q (q (q (w 0x46009801103d2 0x158c0ab81b902a1 0x122c1c3809b0336 0x10cc1af8323038a) (w 0x19d2009c1b108ca 0x55c0a88169058e 0x66c16c856303d6 0x4c25f8557002b)) (q (w 0x1194206835f0646 0x5a433a40138362 0x4c0c1401982a2 0x5a433b40138022) (w 0x158c0f5815702a2 0x13341c3819b05b2 0x1194009801f8946 0xc8c00881b1081a))) (q (q (w 0xa6410b401386be 0xaf403d8421052e 0x128201ac1b108ca 0x12a41c38035004a) (w 0x60426340358646 0xec1c380148077 0x940d88465081a 0x119400f8323006a)) (q (w 0xc8c00881b1081a 0x122a009c01306be 0xb40a040158022 0x117423282970532) (w 0xe1c0d88409089e 0x7e25384a90622 0x8c25f85b50075 0x134c0d88433089e))))) (q (q (q (q (w 0x102426240238646 0xe1c0cd8293025e 0x5441b1826c804b 0x5c0d8856308ca) (w 0xe1c0cd802700d6 0x4c00f8023004a 0x59c18b40178022 0xae422e812904e6)) (q (w 0x11340d885630442 0xe1c20483110336 0x5c25184cb099a 0x94a009c0110026) (w 0x7b414d8241067a 0x100c20284130c9e 0x76c1bf81450802 0x117421e845103d6))) (q (q (w 0x74c1af840f0a02 0x6fc1c381e90362 0x12942548159003e 0xb1c0b38018802f) (w 0x158c05f82b908ca 0xaa00cc19b0362 0xbca00fc0b5013e 0x6400f847b0cbe)) (q (w 0x5a40a8833701e6 0xae4232811f02ce 0x66c1af81b10ac6 0x4c00b8015070e) (w 0x23426740158022 0x104418081da8033 0xb1c16180f30032 0xe1c0f580bf02a2)))) (q (q (q (w 0x66c2b182d9016e 0x1174232843d0916 0x540d881d3081a 0x560098011002e) (w 0x105400bc2710821 0x7ac0ed819d016e 0x10f422082b90442 0x8e4206845d08ca)) (q (w 0x74c155819b0ac6 0x128c26683870362 0x4c00a84db0992 0x8a423c40118022) (w 0x4e23e81990022 0x1a8c075801d0a79 0x7a41f584790106 0xae40b4816704aa))) (q (q (w 0x11f40098229002b 0x8c40d440138022 0x6615f84c504b2 0xa3400c83110349) (w 0x30432e82f9048a 0x6b423c82e7012e 0x760cc81b1089e 0x91414681b30031)) (q (w 0x25c060865d05f2 0x66400e847905ce 0xb9c04b81348033 0x4423e8019002a) (w 0x272008c48b0026 0x5a41a083430862 0x11740a0844d03d6 0x10240d88311081a)))))))) (q (q (q (q (q (q (q (w 0xc5a00ac387094e 0x11741a284e104e6 0x86415c8167016e 0x11940a880f30442) (w 0x158c1c3819b0362 0x8e40ed80168033 0x86407980190602 0x10f405b816702a2)) (q (w 0xae4110845d08ca 0xe1c0d881d30ac6 0x4400980150336 0x17340d3401188fe) (w 0x7ac01c8663079e 0x88a009c1b1081a 0x7a4215841f0036 0x5e27d8010802b))) (q (q (w 0x120400cc0150905 0xadc04580688037 0x6c1d384830352 0x97a00dc0170022) (w 0x7bc11282af051a 0x21411a80bb048a 0x7a4212841f0116 0x5c1d7848105aa)) (q (w 0xebc12c801b0022 0x4e2008c011002e 0x3f40214017827e 0x7606e847a8037) (w 0x11ea00fc11308f5 0x171423d4023821e 0xae304847a804b 0x11ea016c46708f5)))) (q (q (q (w 0xec423d4035862a 0xee07e80e68073 0x11ea020c0fd0511 0x38423d40438606) (w 0x13609b847a808f 0x2aa028c2cb08f5 0x2d423d405b81fa 0x18e077847a80bf)) (q (w 0x42007c00f08f5 0x97402d4011805e 0x9f4027826e80b7 0x13e16e81b700fe) (w 0x41a034c4d908b1 0x121201fc24f007e 0x9fc0b5406b804e 0x134430f822680ef))) (q (q (w 0x1ee0bc801080f3 0x12240d8844f0235 0xcdc3428203023e 0x19f40218063066a) (w 0x112c1db40438022 0x23c21a82dd036e 0x4203fc01100da 0x63c00840838b9e)) (q (w 0x21e0a38010810b 0x42046c67d0021 0x1b4008406f80de 0x23e0c4801080db) (w 0x42032c0650021 0x64400840938316 0x26e0c68010812f 0x51204ec07b01a9))))) (q (q (q (q (w 0x1804008409f80f6 0x7600e80108147 0x42053c1490021 0x175c00840a98a6a) (w 0x9601280108157 0x42015c02b0021 0x17ec00840b18b5a 0xb601680108167)) (q (w 0x42038c0710021 0x55400840398072 0x2de0938010816b 0x4205cc52f0021) (w 0x81c00840418082 0x3060c98010817f 0x42028c0510021 0xa400840c381b6))) (q (q (w 0x32e17a80108053 0x42000c07b0001 0x10e4008400d801a 0x18e0318010819b) (w 0x42068c5ab0021 0x194c00840d58c6a 0x1ee03d80d28023 0x334068806f0135)) (q (w 0x58a069c01d001a 0xf1c26440d781ae 0x15425c81fb087e 0x122402180d301b3) (w 0x24037809681a7 0x36e003800d01a2 0x75c0df83ed0129 0x36c06c848881bb)))) (q (q (q (w 0x22021c04301a6 0x18c02840d380de 0x352028c08d016e 0xd4028802d0122) (w 0x34035402d811a 0x8340598278806b 0x1a12028c177003a 0x14601680510182)) (q (w 0x14ac294809902c5 0x7413c80a700c7 0x1ae028802d0146 0x50c26d82c10999) (w 0x1ac04b868500be 0xb40e9845100a2 0x146058809a805b 0xd40168091037a))) (q (q (w 0x25433f402d8086 0x16403380cd072e 0xfb4017806d0232 0x17e016806f037e) (w 0x11fc148816502c5 0xbc03681190046 0x244058811f005a 0x354021805f037a)) (q (w 0x10c02f81bd0122 0x10e2a0802a805b 0x17e25b80750989 0xaa035c26b0086) (w 0xc3a012c043004a 0xc0403d402b8d1e 0x11c068809280eb 0x94023c08d001a)))))) (q (q (q (q (q (w 0x6042554025805a 0x33c134821e80f7 0x7141ec83cf082e 0x120c03d817b00c2) (w 0x10cc0df83ed090e 0xb427d802f0362 0x9601a8025005e 0x9426080150971)) (q (w 0x130a012c02d006a 0x19fa016c4c7063e 0x1ee293852b017a 0x5a016c02d0989) (w 0x1b41d740178066 0x23606380848067 0x2d4012800f00e1 0x3e05a80470086))) (q (q (w 0xdea021c00d0071 0x7403481e50222 0x9412e8393001a 0xe40028278808f) (w 0x2140078043003a 0xe604385bc800b 0x1c6051800f0136 0xae01680150055)) (q (w 0x114404d81430159 0x214002807103a6 0xecc1b78076800b 0x13400582df018a) (w 0x5740b0866d0706 0x21c0ff80b101a2 0x9400281f90136 0x58a005c01d0146)))) (q (q (q (w 0x8c0de80a50152 0x28c13c80a700c6 0x8c295402d803a 0x130a026c0a30132) (w 0xde419b8309002a 0xdc16b8287048a 0x50c04381ff00f6 0x28c005802d0136)) (q (w 0x140e98451018e 0x1d2002c00f0086 0x12c425584ad00c2 0x7ec22181e907d6) (w 0x1600280848017 0x3c318805306b1 0x35a00ac0250146 0x3c0068069003e))) (q (q (w 0x14047801d0146 0xa34204401f802a 0xed2016c3590afa 0x7c02f802d00ba) (w 0x122402c81fb087e 0x28c0078555070a 0x5600a8025000a 0x19fc08f813b002d)) (q (w 0x22401b816302ca 0x3341cb800d0066 0x23c02c802f00de 0x103c0f483eb000a) (w 0x3c0fd843f037e 0x1941d78088802f 0x3403480cd006e 0x1402c800f005e))))) (q (q (q (q (w 0x47c14a401d803a 0xaa00fc67f02c6 0x7a41f58017003a 0x5600a800f018e) (w 0x3342a6800d03e9 0x9403782d30a76 0x72200bc005001e 0x1140ad838f075a)) (q (w 0x57c05280cd0cda 0x7c04c83970046 0xfac2078089006e 0x11c00581e9037e) (w 0x16400781f9002e 0xbc0be808f0146 0x2e0028025002a 0x22401b801f08fd))) (q (q (w 0x103c0f483eb005e 0x5f40478059037e 0x2c0268005005e 0x2e0078015004a) (w 0xe404940158126 0x94014800f0016 0x3401880d0802f 0x37200ec015000a)) (q (w 0x14005805902c2 0xf441c0401f802a 0x17c16b806b0376 0x50c00e801f0066) (w 0x10ac21f8451002a 0xbc0f481fb03a6 0x5c007800500b2 0x29c0ff8066801f)))) (q (q (q (w 0x2c0078015010e 0xcdc1c84005800a 0x3fc076400b8612 0x84c0e7400f820a) (w 0x20200ac309054e 0x53411081510432 0xfac044814b0002 0x11441bf846503d2)) (q (w 0x7ec21f81db03a6 0xa9a000c1b108ba 0x4140e58245047a 0x10fc18d857f05d2) (w 0xb2200bc03703f6 0x1fc041401d8092 0x4942f7811c803f 0x8e18c8489000a))) (q (q (w 0x960b381a102fd 0x432000c0010471 0x15c028402b813a 0x31c08f8505048a) (w 0x151400e80af03de 0xb6061800509fe 0xc61c583890381 0x1401e802d0915)) (q (w 0x1440508390805b 0xb425f801d0696 0x9e200ec0230186 0x16405c80270006) (w 0x32400a40038256 0x52c01281210246 0x132426d849501da 0xf4207801f0006))))))) (q (q (q (q (q (w 0x12a001c12b037e 0x26c0a180ed0062 0x7a4280810b038a 0x4ac02c81bf007a) (w 0x130404680f0803f 0x1104001801f0992 0xe095805903ce 0xad413b81ef0439)) (q (w 0x7e407c82d303be 0x107c05c80030032 0x4ac02c803d03d2 0x1e2001c00506be) (w 0x4840a5801501fe 0xc26880ed0602 0x6fc1af803d0256 0xbf41bf4003800a))) (q (q (w 0x5406380970286 0x1640a581210246 0xfac0df808901da 0xc040e9845103d2) (w 0x4040818072802b 0xe54007860c803f 0x50c043837f0016 0x7c14885b30082)) (q (w 0x12fc25d8301002a 0x74c21e84510006 0x8c1af801d037e 0xaa001c319000a) (w 0x4842e485e307e6 0x4f2005c3fd01da 0xf441bf8285060a 0x841ff810d013e)))) (q (q (q (w 0x224076800b0b92 0x11741fe81e907d6 0x7ac0e984510362 0x2005c1bf081e) (w 0x4c1c3800b0602 0x1418c80030003 0x1c068809a8007 0xfa003c00701a6)) (q (w 0x3440028093018e 0x6fc1fe83190912 0x5a005c00d0a86 0x132426d8133024a) (w 0xe4020400f8996 0xc0400b40158052 0x4cc092801309a2 0x2c02a800f002a))) (q (q (w 0x4c42694013800a 0x5400984c503e2 0x1540038319001e 0x34001800b000a) (w 0x6c0f0400b8006 0x150c00680050406 0x130428f81ba801f 0x24008802700b6)) (q (w 0xbc00284ff03de 0x122a004c00d0a86 0x3c18c80090002 0x7a4215800b000a) (w 0x5c404240018006 0xd6c173803b0156 0xdcc0e1855901f6 0x7940ea81e30cce))))) (q (q (w 0x1c01a825d0726 0x140058001001a 0x1b402740018006 0x4045865c8007) (w 0x1c0018118800f 0x2fa001c0010116 0xacc15a82db08de 0x1b401e80bb03de)) (q (w 0x1e017811900fa 0x1c06583c30001 0xbc000808b0006 0xebc0004003800a) (w 0x12040018018800b 0xe01780010356 0x12000c4fb0001 0xbc000800304b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2498663 : (runProg 5 (evenMask 217) (s2498663,get4 s2498663 0) p2498663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h8 h11 h31 h43 h55 h59 h61 h72 h79 h94 h95 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u76 := (R (R (R Z3895 u8 8) u12 12) u72 72)
  have u91 := (R (R (R Z3901 u8 8) u27 27) u72 72)
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u51 := (R (R (R Z3912 u8 8) u72 72) u115 115)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2498663 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z1886,Z3559,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z722 u94 94),(R u98 Z2158 98),(R (R Z3906 u8 8) u72 72),(R Z722 u94 94)⟩,⟨Z1132,(R u57 (R u51 Z2499 51) 57),Z1132,Z1132⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1938 98),Z3692,(R u1 Z211 1)⟩,⟨(R u82 Z907 82),Z2281,Z4055,(R u82 Z907 82)⟩,⟨Z1184,(R (R (R Z2697 u114 114) u115 115) u124 124),Z1184,Z1184⟩,⟨Z1512,(R u60 (R Z3096 u59 59) 60),Z1512,Z1512⟩⟩,⟨⟨Z345,(R (R Z2009 u111 111) u119 119),Z3803,Z345⟩,⟨(R u82 Z1009 82),Z2339,Z4124,(R u82 Z1009 82)⟩,⟨(R Z1234 u72 72),Z2767,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3268 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u15 Z633 15),Z2054,Z3861,(R u15 Z633 15)⟩,⟨Z1065,Z2368,Z1065,Z1065⟩,⟨(R u123 (R u91 Z1382 91) 123),Z2872,(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩,⟨(R u98 Z1826 98),Z3339,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1898,Z3596,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u43 (R u11 Z2185 11) 43),(R (R Z3914 u8 8) u72 72),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R u51 Z2616 51) u55 55) u59 59),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1490,(R u60 (R u57 Z2968 57) 60),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1950 98),Z3735,(R u65 Z231 65)⟩,⟨(R u51 Z924 51),(R (R Z2302 u47 47) u61 61),Z4064,(R u51 Z924 51)⟩,⟨Z1200,(R (R Z2722 u55 55) u61 61),Z1200,Z1200⟩,⟨Z1516,(R Z3199 u61 61),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z449 65),Z2014,Z3816,(R u65 Z449 65)⟩,⟨Z1027,Z2344,Z4136,Z1027⟩,⟨(R u91 Z1273 91),(R Z2779 u50 50),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3272 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z652,(R u57 Z2070 57),Z3875,Z652⟩,⟨(R Z1074 u81 81),Z2374,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u60 Z1412 60),(R Z2881 u55 55),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R u98 Z1837 98),Z3462,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1910 34),Z3632,(R u65 Z127 65)⟩,⟨(R u15 Z787 15),(R u43 Z2228 43),Z3949,(R u15 Z787 15)⟩,⟨Z1158,(R u60 (R u51 Z2652 51) 60),Z1158,Z1158⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z3013 u114 114) u121 121) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1979 u47 47) u55 55),Z3756,(R u65 Z238 65)⟩,⟨(R u91 Z960 91),(R (R Z2325 u111 111) u125 125),Z4074,(R u91 Z960 91)⟩,⟨Z1215,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1215,Z1215⟩,⟨(R Z1629 u31 31),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z1629 u31 31),(R Z1629 u31 31)⟩⟩,⟨⟨(R u76 Z488 76),Z2028,Z3829,(R u76 Z488 76)⟩,⟨Z1043,Z2357,Z4161,Z1043⟩,⟨(R u18 Z1299 18),Z2787,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u51 (R u43 Z1763 43) 51),Z3318,(R u51 (R u43 Z1763 43) 51),(R u51 (R u43 Z1763 43) 51)⟩⟩,⟨⟨Z664,(R u34 Z2122 34),Z3883,Z664⟩,⟨(R u18 Z1087 18),(R Z2458 u47 47),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z2901,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z1854,Z3491,Z1854,Z1854⟩⟩⟩,⟨⟨⟨Z194,(R u34 Z1922 34),Z3665,Z194⟩,⟨(R u76 Z822 76),(R u60 Z2240 60),Z3957,(R u76 Z822 76)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 Z2665 60),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1503,(R u60 Z3091 60),Z1503,Z1503⟩⟩,⟨⟨(R u15 Z314 15),Z1988,Z3762,(R u15 Z314 15)⟩,⟨(R u18 Z985 18),Z2330,Z4105,(R u18 Z985 18)⟩,⟨(R Z1229 u72 72),Z2755,(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z618,Z2042,Z3837,Z618⟩,⟨Z1053,Z2363,Z1053,Z1053⟩,⟨(R u82 Z1329 82),(R Z2802 u114 114),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1800 34),Z3327,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R Z668 u79 79),(R u98 Z2148 98),(R (R Z3896 u8 8) u72 72),(R Z668 u79 79)⟩,⟨(R u82 Z1109 82),(R (R Z2484 u111 111) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1447,(R (R Z2909 u119 119) u128 128),Z1447,Z1447⟩,⟨Z1872,Z3524,Z1872,Z1872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1892,Z3560,(R u65 Z24 65)⟩,⟨(R Z723 u94 94),(R u98 Z2160 98),(R (R Z3908 u8 8) u72 72),(R Z723 u94 94)⟩,⟨Z1135,(R u51 Z2597 51),Z1135,Z1135⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1942 98),Z3719,(R u1 Z212 1)⟩,⟨(R u82 Z910 82),(R (R Z2297 u47 47) u61 61),Z4056,(R u82 Z910 82)⟩,⟨Z1187,Z2700,Z1187,Z1187⟩,⟨Z1513,Z3177,Z1513,Z1513⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z2010 u111 111) u119 119),Z3806,(R (R Z347 u72 72) u79 79)⟩,⟨(R u82 Z1011 82),Z2341,Z4128,(R u82 Z1011 82)⟩,⟨Z1235,Z2768,Z1235,Z1235⟩,⟨(R u98 Z1735 98),(R u63 (R u60 Z3269 60) 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u15 Z634 15),(R Z2060 u72 72),Z3866,(R u15 Z634 15)⟩,⟨Z1069,Z2369,Z1069,Z1069⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),Z2875,(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨(R u98 Z1827 98),Z3341,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1900 u97 97),Z3613,(R u65 Z115 65)⟩,⟨Z777,(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R Z3917 u8 8) u72 72),Z777⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R u51 Z2619 51) u55 55) u59 59),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R u60 (R u57 Z2969 57) 60),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z1958,Z3739,(R u65 Z232 65)⟩,⟨(R u91 Z948 91),Z2311,Z4067,(R u91 Z948 91)⟩,⟨Z1210,(R (R Z2724 u55 55) u61 61),Z1210,Z1210⟩,⟨Z1606,(R Z3200 u61 61),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z450 65),Z2016,Z3817,(R u65 Z450 65)⟩,⟨Z1032,Z2345,Z4137,Z1032⟩,⟨(R (R Z1286 u81 81) u121 121),Z2781,(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,⟨Z1746,(R u63 Z3273 63),Z1746,Z1746⟩⟩,⟨⟨Z653,(R u57 (R u43 Z2076 43) 57),Z3880,Z653⟩,⟨(R u18 Z1077 18),Z2375,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u91 Z1421 91),(R Z2883 u55 55),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u98 Z1839 98),Z3465,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z1911 34),Z3635,(R u65 Z130 65)⟩,⟨Z793,(R u60 (R u43 Z2229 43) 60),Z3951,Z793⟩,⟨Z1167,(R u60 (R u51 Z2655 51) 60),Z1167,Z1167⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z3015 u114 114) u121 121) u124 124),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1982 u47 47) u55 55),Z3758,(R u65 Z239 65)⟩,⟨(R (R Z966 u81 81) u115 115),(R (R Z2326 u111 111) u125 125),Z4075,(R (R Z966 u81 81) u115 115)⟩,⟨Z1217,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1217,Z1217⟩,⟨(R Z1630 u31 31),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z1630 u31 31),(R Z1630 u31 31)⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),(R Z2034 u8 8),Z3830,(R u76 (R Z612 u75 75) 76)⟩,⟨(R Z1044 u17 17),Z2358,Z4164,(R Z1044 u17 17)⟩,⟨(R u82 Z1316 82),Z2788,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1779,Z3321,Z1779,Z1779⟩⟩,⟨⟨(R Z665 u79 79),(R u34 Z2128 34),Z3884,(R Z665 u79 79)⟩,⟨(R u18 Z1089 18),(R Z2459 u47 47),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u91 (R u76 Z1428 76) 91),(R (R Z2906 u119 119) u128 128),(R u91 (R u76 Z1428 76) 91),(R u91 (R u76 Z1428 76) 91)⟩,⟨Z1866,Z3495,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z1932 98),Z3670,(R u1 Z205 1)⟩,⟨(R (R Z827 u72 72) u79 79),(R u76 Z2262 76),Z3960,(R (R Z827 u72 72) u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2692,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1504,(R u60 (R Z3092 u59 59) 60),Z1504,Z1504⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z2005 u111 111) u119 119),Z3763,(R u15 Z315 15)⟩,⟨(R u82 Z997 82),Z2331,Z4109,(R u82 Z997 82)⟩,⟨(R Z1231 u72 72),Z2757,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 (R u60 Z3265 60) 63),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z621 15),Z2043,Z3854,(R u15 Z621 15)⟩,⟨Z1058,Z2364,Z1058,Z1058⟩,⟨(R Z1337 u94 94),(R Z2804 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u34 Z1801 34),Z3328,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R Z670 u79 79),(R u98 Z2151 98),(R (R Z3900 u8 8) u72 72),(R Z670 u79 79)⟩,⟨(R u82 Z1115 82),(R (R Z2485 u111 111) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1452,(R (R Z2910 u119 119) u128 128),Z1452,Z1452⟩,⟨(R Z1874 u33 33),Z3542,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1893,Z3561,(R u65 Z25 65)⟩,⟨(R u15 (R u11 Z729 11) 15),(R u43 (R u11 Z2174 11) 43),(R (R Z3909 u8 8) u72 72),(R u15 (R u11 Z729 11) 15)⟩,⟨Z1141,(R u51 Z2598 51),Z1141,Z1141⟩,⟨(R (R Z1471 u31 31) u61 61),Z2965,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1943 98),Z3722,(R u65 Z225 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2299 u47 47) u61 61),Z4060,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1191,Z2719,Z1191,Z1191⟩,⟨Z1514,Z3195,Z1514,Z1514⟩⟩,⟨⟨(R u65 Z437 65),Z2011,Z3810,(R u65 Z437 65)⟩,⟨Z1021,Z2342,Z4129,Z1021⟩,⟨(R (R (R Z1256 u9 9) u17 17) u27 27),(R Z2776 u50 50),(R (R (R Z1256 u9 9) u17 17) u27 27),(R (R (R Z1256 u9 9) u17 17) u27 27)⟩,⟨(R u98 Z1736 98),(R u63 (R u60 Z3270 60) 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z650,Z2064,Z3873,Z650⟩,⟨(R Z1070 u81 81),Z2370,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1394,Z2878,Z1394,Z1394⟩,⟨(R u98 Z1828 98),Z3385,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1901 u97 97),Z3614,(R u65 Z118 65)⟩,⟨(R u15 Z780 15),Z2223,Z3945,(R u15 Z780 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R u51 Z2620 51) u55 55) u59 59),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R u60 Z2981 60),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z1965,Z3741,(R u65 Z233 65)⟩,⟨Z949,Z2320,Z4069,Z949⟩,⟨Z1212,(R (R Z2726 u55 55) u61 61),Z1212,Z1212⟩,⟨Z1617,Z3220,Z1617,Z1617⟩⟩,⟨⟨(R u65 Z452 65),Z2019,Z3823,(R u65 Z452 65)⟩,⟨Z1038,Z2354,Z4140,Z1038⟩,⟨(R u18 Z1293 18),Z2782,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u51 Z1752 51),(R u63 Z3274 63),(R u51 Z1752 51),(R u51 Z1752 51)⟩⟩,⟨⟨Z654,Z2097,Z3881,Z654⟩,⟨(R u18 Z1081 18),Z2377,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u91 (R u76 Z1423 76) 91),(R Z2884 u55 55),(R u91 (R u76 Z1423 76) 91),(R u91 (R u76 Z1423 76) 91)⟩,⟨(R u98 Z1840 98),Z3467,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R u34 Z1916 34),Z3639,(R u76 Z176 76)⟩,⟨(R u76 Z815 76),(R u60 (R u43 Z2231 43) 60),Z3952,(R u76 Z815 76)⟩,⟨(R Z1176 u95 95),(R u60 (R u51 Z2656 51) 60),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1501,(R u60 Z3086 60),Z1501,Z1501⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1983 u47 47) u55 55),Z3759,(R (R Z296 u66 66) u72 72)⟩,⟨(R u18 Z972 18),(R (R Z2328 u111 111) u125 125),Z4078,(R u18 Z972 18)⟩,⟨Z1223,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1223,Z1223⟩,⟨(R Z1631 u31 31),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z1631 u31 31),(R Z1631 u31 31)⟩⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z2039,Z3831,(R u76 (R Z614 u75 75) 76)⟩,⟨(R Z1048 u17 17),Z2359,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u82 Z1322 82),Z2793,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R (R Z1796 u97 97) u107 107) u115 115),Z3323,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R (R Z1796 u97 97) u107 107) u115 115)⟩⟩,⟨⟨(R Z666 u79 79),(R u34 Z2134 34),Z3885,(R Z666 u79 79)⟩,⟨(R u18 Z1094 18),(R Z2460 u47 47),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u76 Z1432 76),(R (R Z2907 u119 119) u128 128),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z1867,Z3496,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1936 98),Z3684,(R u1 Z206 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u76 Z2267 76),Z4050,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2694 u114 114) u115 115) u124 124),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1509,(R u60 (R Z3093 u59 59) 60),Z1509,Z1509⟩⟩,⟨⟨(R u15 Z320 15),(R Z2006 u111 111),Z3787,(R u15 Z320 15)⟩,⟨(R u82 Z1000 82),Z2332,Z4110,(R u82 Z1000 82)⟩,⟨(R Z1232 u72 72),Z2761,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 Z3266 63),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),Z2045,Z3858,(R u15 Z622 15)⟩,⟨Z1063,Z2365,Z1063,Z1063⟩,⟨(R u123 (R u91 Z1371 91) 123),(R Z2805 u114 114),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩,⟨(R u34 Z1810 34),Z3335,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z671,(R u98 Z2152 98),(R (R Z3902 u8 8) u72 72),Z671⟩,⟨Z1129,(R (R Z2486 u111 111) u128 128),Z1129,Z1129⟩,⟨Z1455,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1455,Z1455⟩,⟨(R Z1875 u33 33),Z3543,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1894,Z3591,(R u65 Z28 65)⟩,⟨(R u15 (R u11 Z735 11) 15),(R u43 (R u11 Z2179 11) 43),(R (R Z3913 u8 8) u72 72),(R u15 (R u11 Z735 11) 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u51 Z2615 51) u55 55) u59 59),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u60 (R u57 Z2966 57) 60),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1948 98),Z3733,(R u65 Z227 65)⟩,⟨Z917,(R (R Z2300 u47 47) u61 61),Z4061,Z917⟩,⟨Z1197,(R (R Z2721 u55 55) u61 61),Z1197,Z1197⟩,⟨Z1515,(R Z3198 u61 61),Z1515,Z1515⟩⟩,⟨⟨(R u65 Z441 65),Z2013,Z3813,(R u65 Z441 65)⟩,⟨Z1023,Z2343,Z4132,Z1023⟩,⟨(R u91 Z1262 91),(R Z2778 u50 50),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u98 Z1739 98),(R u63 (R u60 Z3271 60) 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z651,(R u57 (R u43 Z2067 43) 57),Z3874,Z651⟩,⟨(R Z1072 u81 81),Z2371,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u60 Z1407 60),(R Z2880 u55 55),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R u98 Z1836 98),Z3460,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1903 u97 97),Z3619,(R u65 Z126 65)⟩,⟨(R u15 Z781 15),(R u60 (R u43 Z2226 43) 60),Z3946,(R u15 Z781 15)⟩,⟨Z1156,Z2647,Z1156,Z1156⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3010,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),Z1971,Z3745,(R u65 Z237 65)⟩,⟨(R u91 Z951 91),(R (R Z2323 u111 111) u125 125),Z4070,(R u91 Z951 91)⟩,⟨Z1213,Z2736,Z1213,Z1213⟩,⟨(R Z1628 u31 31),(R (R Z3224 u125 125) u128 128),(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩,⟨⟨(R u76 Z486 76),Z2025,Z3826,(R u76 Z486 76)⟩,⟨Z1039,Z2356,Z4158,Z1039⟩,⟨(R u18 Z1297 18),Z2783,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u51 (R u43 Z1754 43) 51),Z3317,(R u51 (R u43 Z1754 43) 51),(R u51 (R u43 Z1754 43) 51)⟩⟩,⟨⟨Z663,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3882,Z663⟩,⟨(R u18 Z1083 18),Z2435,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u91 Z1425 91),Z2897,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z1852,Z3488,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R u34 Z1917 34),Z3641,(R (R Z190 u66 66) u72 72)⟩,⟨(R u76 Z816 76),(R u60 Z2235 60),Z3956,(R u76 Z816 76)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2664 60),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1502,(R u60 Z3087 60),Z1502,Z1502⟩⟩,⟨⟨Z300,(R (R Z1984 u47 47) u55 55),Z3760,Z300⟩,⟨(R u18 Z981 18),Z2329,Z4104,(R u18 Z981 18)⟩,⟨Z1226,Z2753,Z1226,Z1226⟩,⟨Z1649,(R (R Z3228 u94 94) u125 125),Z1649,Z1649⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z2040,Z3835,(R u76 (R Z615 u75 75) 76)⟩,⟨Z1051,Z2361,Z1051,Z1051⟩,⟨(R u82 Z1323 82),Z2794,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1799,Z3325,Z1799,Z1799⟩⟩,⟨⟨(R Z667 u79 79),(R u98 Z2145 98),Z3886,(R Z667 u79 79)⟩,⟨(R u82 Z1103 82),(R (R Z2482 u111 111) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u76 Z1437 76),(R Z2908 u119 119),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z1868,Z3517,Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u98 Z1937 98),Z3686,(R u1 Z207 1)⟩,⟨(R u82 Z906 82),Z2276,Z4053,(R u82 Z906 82)⟩,⟨Z1182,(R (R (R Z2695 u114 114) u115 115) u124 124),Z1182,Z1182⟩,⟨Z1510,(R u60 (R Z3094 u59 59) 60),Z1510,Z1510⟩⟩,⟨⟨(R (R Z323 u3 3) u8 8),(R (R Z2008 u111 111) u119 119),Z3789,(R (R Z323 u3 3) u8 8)⟩,⟨(R u82 Z1007 82),Z2333,Z4113,(R u82 Z1007 82)⟩,⟨(R Z1233 u72 72),Z2762,(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨(R (R Z1657 u95 95) u128 128),(R u63 Z3267 63),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z632 15),Z2051,Z3860,(R u15 Z632 15)⟩,⟨Z1064,Z2367,Z1064,Z1064⟩,⟨(R u123 (R u91 Z1376 91) 123),Z2859,(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩,⟨(R u34 Z1811 34),Z3337,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R Z720 u94 94),(R u98 Z2157 98),(R (R Z3903 u8 8) u72 72),(R Z720 u94 94)⟩,⟨Z1130,(R Z2487 u128 128),Z1130,Z1130⟩,⟨Z1464,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1464,Z1464⟩,⟨Z1880,Z3553,Z1880,Z1880⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2498663 ok2498663)
