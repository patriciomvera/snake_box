import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 1138823) (lf 15638143177) (lf 974943) (lf 1138823)) (node (lf 414364153013288972) (lf 119311441649815) (lf 11678277678) (lf 414364153013288972)) (node (lf 131403519221903) (lf 1126030764565676202) (lf 16107724912) (lf 131403519221903)) (node (lf 1531963) (lf 9150688575524852891828) (lf 1531963) (lf 1531963))) (node (node (lf 13356032135) (lf 4058707078566841499718) (lf 3342667) (lf 13356032135)) (node (lf 1876137) (lf 1117012018962530504) (lf 13087653934) (lf 1876137)) (node (lf 97318457409704) (lf 7584211047) (lf 133055269191766) (lf 97318457409704)) (node (lf 68723839311931) (lf 4722911483303528431672) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 13892706443) (lf 62127843434513) (lf 16912449552) (lf 13892706443)) (node (lf 12416589993) (lf 1777873) (lf 15369420854) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 4722875450107657584688) (lf 16643981414) (lf 8929061900174174208146)) (node (lf 576496490592567344) (lf 8255135803) (lf 576496490592567344) (lf 576496490592567344))) (node (node (lf 14228553877) (lf 1089988771729391762) (lf 16912449560) (lf 14228553877)) (node (lf 6862972516324592599178) (lf 132506789159081) (lf 138550948364346) (lf 6862972516324592599178)) (node (lf 101717107859607) (lf 138005018468531) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876181) (lf 139104664395965) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1204363) (lf 12175202411205714526218) (lf 778303) (lf 1204363)) (node (lf 10403111055) (lf 118761685926038) (lf 1597603) (lf 10403111055)) (node (lf 792729753094504590) (lf 16980517101) (lf 117661569302606) (lf 792729753094504590)) (node (lf 103916399648923) (lf 8121147495) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 2885787659) (lf 114912858300615) (lf 11677319184) (lf 2885787659)) (node (lf 1026919682631073954) (lf 4501428942383386017818) (lf 15369355310) (lf 1026919682631073954)) (node (lf 1466419) (lf 7449927727) (lf 835674) (lf 1466419)) (node (lf 139100906021037) (lf 136905641107641) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 113811198697607) (lf 132505178595529) (lf 12214255640) (lf 113811198697607)) (node (lf 1400875) (lf 1876195) (lf 136351656640566) (lf 1400875)) (node (lf 12685090997) (lf 132506789224625) (lf 138554572243056) (lf 12685090997)) (node (lf 1630403) (lf 2056435) (lf 1630403) (lf 1630403))) (node (node (lf 14429642899) (lf 14832836821) (lf 12482723868) (lf 14429642899)) (node (lf 15906218155) (lf 16040960227) (lf 737344) (lf 15906218155)) (node (lf 101167352135830) (lf 1126034063570387122) (lf 101167352135830) (lf 101167352135830)) (node (lf 118211393167559) (lf 1139548160517701820) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1597587) (lf 927853687049044106) (lf 8658067577) (lf 1597587)) (node (lf 1400995) (lf 66526426882073) (lf 1335398) (lf 1400995)) (node (lf 1071952929991475342) (lf 16980484269) (lf 131955220676686) (lf 1071952929991475342)) (node (lf 846779546229620890) (lf 7986896983) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13624270987) (lf 113813078204559) (lf 13825064976) (lf 13624270987)) (node (lf 100616656707719) (lf 16980353229) (lf 136351119769646) (lf 100616656707719)) (node (lf 102816485367955) (lf 16175194287) (lf 16912449626) (lf 102816485367955)) (node (lf 4362592311) (lf 136905573990584) (lf 4362592311) (lf 4362592311))) (node (node (lf 10403111059) (lf 1080978823360118984) (lf 13825064984) (lf 10403111059)) (node (lf 11745468587) (lf 65427989127207) (lf 113262180548666) (lf 11745468587)) (node (lf 1499191) (lf 1085498367650955440) (lf 1499191) (lf 1499191)) (node (lf 1646787) (lf 4722929499901061333084) (lf 1646787) (lf 1646787))) (node (node (lf 14429905047) (lf 9003002018649834406036) (lf 14362001436) (lf 14429905047)) (node (lf 8707709976289488486540) (lf 16846266571) (lf 16241279040) (lf 8707709976289488486540)) (node (lf 35737953558553) (lf 139104933028083) (lf 35737953558553) (lf 35737953558553)) (node (lf 927851487757353094) (lf 1056879) (lf 927851487757353094) (lf 927851487757353094)))) (node (node (node (lf 11208351879) (lf 14832771277) (lf 8658034753) (lf 11208351879)) (node (lf 1417379) (lf 16711885015) (lf 16912769148) (lf 1417379)) (node (lf 62125695688721) (lf 132507057627309) (lf 14362034262) (lf 62125695688721)) (node (lf 9224218816401005428890) (lf 7986667575) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 42333143965709) (lf 1071971074416656526) (lf 835600) (lf 42333143965709)) (node (lf 819750800901554310) (lf 6376054863) (lf 13087719478) (lf 819750800901554310)) (node (lf 133602945163411) (lf 1974385) (lf 16644874360) (lf 133602945163411)) (node (lf 4228309039) (lf 8389615707) (lf 4228309039) (lf 4228309039))) (node (node (lf 14161240211) (lf 118211795902611) (lf 835608) (lf 14161240211)) (node (lf 102816082649227) (lf 1908841) (lf 12483084346) (lf 102816082649227)) (node (lf 4353710855362368028694) (lf 138005152948403) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 1745097) (lf 139105067245805) (lf 1745097) (lf 1745097))) (node (node (lf 50031738724379) (lf 4353854988144777674774) (lf 16107044892) (lf 50031738724379)) (node (lf 4058562945234340462606) (lf 16845988011) (lf 14362894422) (lf 4058562945234340462606)) (node (lf 136901614297269) (lf 139104933028053) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564270279) (lf 1007727) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1204359) (lf 14564270217) (lf 974911) (lf 1204359)) (node (lf 1269911) (lf 118211661586583) (lf 12215148598) (lf 1269911)) (node (lf 96218744414351) (lf 1126029664382959786) (lf 16241942642) (lf 96218744414351)) (node (lf 4501284810151336230938) (lf 9298262528114529304756) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 7305658333200028598407) (lf 4058707078566841499662) (lf 196624) (lf 7305658333200028598407)) (node (lf 1482925) (lf 4501428942933745877066) (lf 113261375242286) (lf 1482925)) (node (lf 131953275027628) (lf 7584211023) (lf 136353804124246) (lf 131953275027628)) (node (lf 68723570860061) (lf 4722911483302723125304) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 113811198697611) (lf 14027448525) (lf 229400) (lf 113811198697611)) (node (lf 15637815465) (lf 14765719760) (lf 12214648886) (lf 15637815465)) (node (lf 12416622771) (lf 132507192074449) (lf 16912449638) (lf 12416622771)) (node (lf 576496490592534576) (lf 16980599027) (lf 576496490592534576) (lf 576496490592534576))) (node (node (lf 1237015) (lf 14564368595) (lf 1335324) (lf 1237015)) (node (lf 3020251149) (lf 136904835670185) (lf 1597504) (lf 3020251149)) (node (lf 100617327796375) (lf 133605898215603) (lf 100617327796375) (lf 100617327796375)) (node (lf 1026937276964864194) (lf 1139548161054703836) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 1335435) (lf 13893214411) (lf 4722915986902753198142) (lf 1335435)) (node (lf 10335993998) (lf 118761685827734) (lf 13825761358) (lf 10335993998)) (node (lf 1071953480082866342) (lf 16175177933) (lf 13825163342) (lf 1071953480082866342)) (node (lf 102816351084699) (lf 8121147479) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624254603) (lf 114912858300559) (lf 12482723856) (lf 13624254603)) (node (lf 1368103) (lf 1810525) (lf 11677777966) (lf 1368103)) (node (lf 63225878470707) (lf 7449731119) (lf 16107044954) (lf 63225878470707)) (node (lf 103916332548268) (lf 136904835801273) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 13892968591) (lf 16174948559) (lf 12482723864) (lf 13892968591)) (node (lf 10994466657705893576714) (lf 1908965) (lf 138550679928886) (lf 10994466657705893576714)) (node (lf 16443187381) (lf 1085498367919587536) (lf 136355683172466) (lf 16443187381)) (node (lf 1663171) (lf 16846315707) (lf 1663171) (lf 1663171))) (node (node (lf 118209782145171) (lf 16443449557) (lf 524316) (lf 118209782145171)) (node (lf 12685025453) (lf 16040960171) (lf 1876032) (lf 12685025453)) (node (lf 101167352037526) (lf 1126033512673722546) (lf 101167352037526) (lf 101167352037526)) (node (lf 113812943986823) (lf 1139544861982818492) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 873787397950750854) (lf 14027432139) (lf 8658067569) (lf 873787397950750854)) (node (lf 1466531) (lf 14564384981) (lf 16107462768) (lf 1466531)) (node (lf 1450033) (lf 15906480301) (lf 133054732320846) (lf 1450033)) (node (lf 1126003273486450858) (lf 7986896951) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 11476885643) (lf 131405532684431) (lf 14362001424) (lf 11476885643)) (node (lf 100617059360903) (lf 138553297895628) (lf 138550143057966) (lf 100617059360903)) (node (lf 133603213615283) (lf 1958095) (lf 1876070) (lf 133603213615283)) (node (lf 4362592303) (lf 136904768684216) (lf 4362592303) (lf 4362592303))) (node (node (lf 12013723795) (lf 1728595) (lf 14362001432) (lf 12013723795)) (node (lf 102815948431499) (lf 4353927054535982596166) (lf 117660227125306) (lf 102815948431499)) (node (lf 65424767508519) (lf 1085497268139327664) (lf 65424767508519) (lf 65424767508519)) (node (lf 1679555) (lf 4722929499901061333052) (lf 1679555) (lf 1679555))) (node (node (lf 118209782145159) (lf 1761367) (lf 737308) (lf 118209782145159)) (node (lf 1433647) (lf 16846266539) (lf 16643981376) (lf 1433647)) (node (lf 66524816023607) (lf 136905641320661) (lf 66524816023607) (lf 66524816023607)) (node (lf 963880284776317062) (lf 1056863) (lf 963880284776317062) (lf 963880284776317062)))) (node (node (node (lf 13355835527) (lf 15906513101) (lf 8657969217) (lf 13355835527)) (node (lf 1482915) (lf 136903762043081) (lf 100067235512366) (lf 1482915)) (node (lf 62126769446929) (lf 139104127393965) (lf 15369683030) (lf 62126769446929)) (node (lf 1126002723126591642) (lf 2039929) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 1171471) (lf 1071971074416623758) (lf 16107044880) (lf 1171471)) (node (lf 11879653543) (lf 14832836817) (lf 113261912113206) (lf 11879653543)) (node (lf 133603213598867) (lf 4722875450107926216784) (lf 16913309820) (lf 133603213598867)) (node (lf 292768064666533936) (lf 8389615675) (lf 292768064666533936) (lf 292768064666533936))) (node (node (lf 14161436819) (lf 133605092909203) (lf 16107044888) (lf 14161436819)) (node (lf 12550791339) (lf 66528037642343) (lf 131953878499386) (lf 12550791339)) (node (lf 4353710854812276670486) (lf 134706483716307) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 1876169) (lf 139105067245789) (lf 1876169) (lf 1876169))) (node (node (lf 12550627475) (lf 4353854987594686316566) (lf 16241279004) (lf 12550627475)) (node (lf 97318524510351) (lf 1126030764565872842) (lf 1597530) (lf 97318524510351)) (node (lf 136901614297257) (lf 139104933028021) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638012103) (lf 1007711) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 1335431) (lf 8560262142083443769480) (lf 909407) (lf 1335431)) (node (lf 1269903) (lf 118761685926086) (lf 12483584058) (lf 1269903)) (node (lf 131403384971407) (lf 1126030763894587562) (lf 16644595832) (lf 131403384971407)) (node (lf 4501284810151336165402) (lf 9298276040562678857908) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 11275411590) (lf 4058707078566841466894) (lf 229392) (lf 11275411590)) (node (lf 1876141) (lf 4501428942933745877018) (lf 117659421818926) (lf 1876141)) (node (lf 131953275027624) (lf 7584210991) (lf 138552827412566) (lf 131953275027624)) (node (lf 68723839311901) (lf 136905641238745) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 11745222791) (lf 132505178595533) (lf 1335320) (lf 11745222791)) (node (lf 12416524425) (lf 1859683) (lf 131953610063926) (lf 12416524425)) (node (lf 12685058227) (lf 132507057856721) (lf 133057014022256) (lf 12685058227)) (node (lf 576496490458316848) (lf 2072827) (lf 576496490458316848) (lf 576496490458316848))) (node (node (lf 47832447000599) (lf 14832804051) (lf 11677319196) (lf 47832447000599)) (node (lf 11879686315) (lf 1080992018976014504) (lf 13825065024) (lf 11879686315)) (node (lf 828762948696850582) (lf 1126034063570518226) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1630279) (lf 1139548161054703804) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1597579) (lf 113813212455051) (lf 2056431) (lf 1597579)) (node (lf 352291) (lf 118211594469526) (lf 14362632278) (lf 352291)) (node (lf 1071953480082866318) (lf 16175177901) (lf 15369617486) (lf 1071953480082866318)) (node (lf 138001260109979) (lf 8121147447) (lf 138001260109979) (lf 138001260109979))) (node (node (lf 10403045515) (lf 131405666967751) (lf 524304) (lf 10403045515)) (node (lf 56628540203047) (lf 68725718605853) (lf 131953073193006) (lf 56628540203047)) (node (lf 102816619602099) (lf 1974511) (lf 16241279066) (lf 102816619602099)) (node (lf 138551150149804) (lf 136905574121688) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 927837190347636870) (lf 16174948557) (lf 524312) (lf 927837190347636870)) (node (lf 102816082665643) (lf 1941733) (lf 12482773050) (lf 102816082665643)) (node (lf 12685058197) (lf 1085498367919587504) (lf 138554706460786) (lf 12685058197)) (node (lf 1728707) (lf 2056379) (lf 1728707) (lf 1728707))) (node (node (lf 12282159239) (lf 14564368533) (lf 1597468) (lf 12282159239)) (node (lf 15906250925) (lf 15906660555) (lf 835648) (lf 15906250925)) (node (lf 100617260679318) (lf 2007157) (lf 100617260679318) (lf 100617260679318)) (node (lf 118210990497927) (lf 1056891) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 9597689991) (lf 14832738507) (lf 8658067521) (lf 9597689991)) (node (lf 1859747) (lf 136903762043093) (lf 16241680498) (lf 1859747)) (node (lf 35737416622097) (lf 139104396091597) (lf 136353267253326) (lf 35737416622097)) (node (lf 1126003273486450842) (lf 7986798679) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 13624369291) (lf 1071971074416656582) (lf 737296) (lf 13624369291)) (node (lf 783718705347707014) (lf 6376087639) (lf 102266795671606) (lf 783718705347707014)) (node (lf 102816619585683) (lf 1958063) (lf 16108003440) (lf 102816619585683)) (node (lf 4228341815) (lf 2056315) (lf 4228341815) (lf 4228341815))) (node (node (lf 14161207443) (lf 63228026216531) (lf 737304) (lf 14161207443)) (node (lf 12550774955) (lf 4353927054535982366758) (lf 12482986042) (lf 12550774955)) (node (lf 4353710855362368127014) (lf 1990771) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 1745091) (lf 4722929499901061201980) (lf 1745091) (lf 1745091))) (node (node (lf 963870385950048390) (lf 4353854988144777773126) (lf 1875996) (lf 963870385950048390)) (node (lf 4058562945784431853582) (lf 15906463915) (lf 16912449600) (lf 4058562945784431853582)) (node (lf 66524279136281) (lf 136905641320629) (lf 66524279136281) (lf 66524279136281)) (node (lf 963883583311200390) (lf 1056831) (lf 963883583311200390) (lf 963883583311200390)))) (node (node (node (lf 11208417415) (lf 15906611405) (lf 3326251) (lf 11208417415)) (node (lf 1417385) (lf 16711885013) (lf 102266258800686) (lf 1417385)) (node (lf 132503030849709) (lf 9298240007367613317292) (lf 14362132566) (lf 132503030849709)) (node (lf 1548349) (lf 4722911483303528562776) (lf 1548349) (lf 1548349))) (node (node (lf 43433863553039) (lf 1071970524325265550) (lf 16241278992) (lf 43433863553039)) (node (lf 12416524455) (lf 1810649) (lf 117659958689846) (lf 12416524455)) (node (lf 6863008549520194945170) (lf 4722875450107926216752) (lf 16107044966) (lf 6863008549520194945170)) (node (lf 4722659250934311747632) (lf 8255332443) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 7748434236364146507923) (lf 963886882651390098) (lf 16241279000) (lf 7748434236364146507923)) (node (lf 11745452171) (lf 136905372803273) (lf 133053390143546) (lf 11745452171)) (node (lf 101717107957927) (lf 134706483716275) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745101) (lf 139105067180253) (lf 1745101) (lf 1745101))) (node (node (lf 12550627467) (lf 119311441748167) (lf 16643981340) (lf 12550627467)) (node (lf 97318524477583) (lf 1126030764565872810) (lf 1876163) (lf 97318524477583)) (node (lf 101717040857256) (lf 136905641074869) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564335817) (lf 1007679) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1597575) (lf 1663051) (lf 909375) (lf 1597575)) (node (lf 1237135) (lf 972895731106496662) (lf 1335360) (lf 1237135)) (node (lf 131403384938639) (lf 1941613) (lf 16913031292) (lf 131403384938639)) (node (lf 103916399648939) (lf 8121147507) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13423149193) (lf 4058707078016750108686) (lf 1335312) (lf 13423149193)) (node (lf 1876149) (lf 4501428942933745811482) (lf 11677679662) (lf 1876149)) (node (lf 131953275011240) (lf 7449927759) (lf 1876058) (lf 131953275011240)) (node (lf 139100906021045) (lf 136905641238713) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 13892706439) (lf 14027448521) (lf 11677319192) (lf 13892706439)) (node (lf 15637881001) (lf 1089996469384528034) (lf 133053121708086) (lf 15637881001)) (node (lf 16443154611) (lf 132507057660081) (lf 136355548954736) (lf 16443154611)) (node (lf 614467) (lf 16980598971) (lf 614467) (lf 614467))) (node (node (lf 12282159251) (lf 16443416787) (lf 12214255644) (lf 12282159251)) (node (lf 12684992683) (lf 1117020815994978472) (lf 14362001472) (lf 12684992683)) (node (lf 101167352135846) (lf 1126034063570518194) (lf 101167352135846) (lf 101167352135846)) (node (lf 56630687948871) (lf 1139548161054572732) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1335443) (lf 13893197963) (lf 2048238) (lf 1335443)) (node (lf 1368227) (lf 1777753) (lf 1335386) (lf 1368227)) (node (lf 1071953480082833550) (lf 16980484301) (lf 13825261646) (lf 1071953480082833550)) (node (lf 138001260044443) (lf 7986896999) (lf 138001260044443) (lf 138001260044443))) (node (node (lf 11476787339) (lf 114912858267791) (lf 1597456) (lf 11476787339)) (node (lf 100617059377319) (lf 16980353237) (lf 133052584837166) (lf 100617059377319)) (node (lf 100617462112403) (lf 16175194319) (lf 16643981402) (lf 100617462112403)) (node (lf 4362592315) (lf 136905574121656) (lf 4362592315) (lf 4362592315))) (node (node (lf 10403094675) (lf 16174948553) (lf 1597464) (lf 10403094675)) (node (lf 96218878664843) (lf 2007269) (lf 13087752250) (lf 96218878664843)) (node (lf 16443220149) (lf 1085498367919390896) (lf 138555109113976) (lf 16443220149)) (node (lf 1859779) (lf 2072701) (lf 1859779) (lf 1859779))) (node (node (lf 14429642887) (lf 16443482325) (lf 13825064988) (lf 14429642887)) (node (lf 15906349229) (lf 15906660523) (lf 16107044928) (lf 15906349229)) (node (lf 1515577) (lf 68727597867123) (lf 1515577) (lf 1515577)) (node (lf 118211393151111) (lf 1056887) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 10134610055) (lf 15906480331) (lf 8658034801) (lf 10134610055)) (node (lf 1384611) (lf 14564384969) (lf 16644333688) (lf 1384611)) (node (lf 62126769446959) (lf 139104396091565) (lf 138552290541646) (lf 62126769446959)) (node (lf 1126003273486385306) (lf 7986798647) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 13624500363) (lf 936862535504150670) (lf 1875984) (lf 13624500363)) (node (lf 819747502366670982) (lf 6376087631) (lf 12214337590) (lf 819747502366670982)) (node (lf 133603213631667) (lf 16040714415) (lf 16242221170) (lf 133603213631667)) (node (lf 4228341807) (lf 8389615731) (lf 4228341807) (lf 4228341807))) (node (node (lf 12013756563) (lf 133605092925651) (lf 1875992) (lf 12013756563)) (node (lf 11611234443) (lf 4353927053985891008550) (lf 15369453626) (lf 11611234443)) (node (lf 4353710855362368126998) (lf 4501537042520552914994) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 1679561) (lf 4722929499900524331068) (lf 1679561) (lf 1679561))) (node (node (lf 1269787) (lf 4353854988144777773078) (lf 835612) (lf 1269787)) (node (lf 4058562945784431820814) (lf 16040878251) (lf 13826023502) (lf 4058562945784431820814)) (node (lf 66524816023577) (lf 139104664576213) (lf 66524816023577) (lf 66524816023577)) (node (lf 14027399367) (lf 1007735) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355901063) (lf 1695823) (lf 3350935) (lf 13355901063)) (node (lf 1482921) (lf 16711885001) (lf 11677466670) (lf 1482921)) (node (lf 132503030849705) (lf 1957999) (lf 131955757547606) (lf 132503030849705)) (node (lf 35738222026781) (lf 4722911483303528562744) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11745222795) (lf 1712209) (lf 16643981328) (lf 11745222795)) (node (lf 15637749927) (lf 1810641) (lf 12214550582) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 4722875450107926020144) (lf 16241279078) (lf 8929043885775664726162)) (node (lf 576496490592567352) (lf 8255332411) (lf 576496490592567352) (lf 576496490592567352))) (node (node (lf 12080816274) (lf 1089987672217763986) (lf 16643981336) (lf 12080816274)) (node (lf 12550758539) (lf 136905372803241) (lf 136351925076026) (lf 12550758539)) (node (lf 101717107957911) (lf 134706483585203) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876173) (lf 139104664527069) (lf 1876173) (lf 1876173))) (node (node (lf 102264984453258) (lf 119311441748119) (lf 16912449564) (lf 102264984453258)) (node (lf 131403519221927) (lf 1071986468854513834) (lf 1597542) (lf 131403519221927)) (node (lf 136351858458792) (lf 9298276040563618513076) (lf 136351858458792) (lf 136351858458792)) (node (lf 15638077641) (lf 974959) (lf 15638077641) (lf 15638077641))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154608c811b093d 0x154421481170859 0xc84191850e8aa3 0x15560fe81e28aa7) (w 0x155e11e81f70471 0xd022acc38905a5 0xc94255455b8aa2 0xca4256455d8a7a)) (q (w 0x70a2aec55d0642 0x46c0e1455f822a 0xb6c1c4839c8ac3 0x6cc0d8849a8ac7) (w 0x159e0bb81c28acb 0x5a22b4c11b0681 0xc84205456b817a 0x6c40b981548adb))) (q (q (w 0x72c0e782fa8adf 0x15ce0b781688ae3 0x15522bac0170475 0x15de11d85558426) (w 0x7bc0f1820d0025 0x36c088457983d2 0x15f6059816a8af7 0x70a2bfc23f0681)) (q (w 0x67c23c4581822e 0x16160db849e8b07 0x161e0d781b10969 0x16261c4838b0a39) (w 0x16242a083950a45 0x15de2bb823c8b13 0x162e1c4838d0985 0x163626483970a81)))) (q (q (q (w 0xb6c2ad458b8b16 0x6cc0d7849c8ab7 0x24c09d80128b1f 0x164e038808a8b23) (w 0xd322cac14b0709 0x165e20683510436 0x16660fb81fd0515 0x10442cdc2db0745)) (q (w 0x9140f1459d8712 0x4f22cfc1f703e2 0x3a41f245a18286 0x6840df45a381ce) (w 0x169e184834a8b4b 0x15522d4c24b0695 0x123400945ab84c6 0xfc00945ad89f2))) (q (q (w 0x126c25c84830b5f 0x141c2d784b28b63 0x6bc0e045af8932 0x13541dc84e08b67) (w 0x13ec24780128b6b 0x14c415a8524891f 0x126428380128b6f 0x138c24380128b73)) (q (w 0x133c24280128b77 0xac415781e2890b 0x129c025850a8b7b 0xadc15c85188b7f) (w 0xb3c0d583e48b83 0x170e05280a7059a 0x127a2e2c337081d 0x78a2e3c4e5066e))))) (q (q (q (q (w 0x13ac27285c98486 0x12f415a84be8b97 0x146c15a85268b9b 0xb3416783e28b9f) (w 0x12e424180128ba3 0x12f40b985228907 0x2fc05445d389ce 0x175e025810c8bab)) (q (w 0x2a22ecc3b707a9 0x2a2246c51b091a 0xec224cc53b0932 0xdd42ea45db86e2) (w 0x23c1d883b3059e 0x177616783668bab 0x16ea2efc02f0335 0xfc25145e18082))) (q (q (w 0x24c0b645e38082 0x1ec24745e5811e 0xfc04545e780fa 0x178427245e980fa) (w 0x7240e6828c8bc3 0x17b60dc849e8bd7 0x17be03e807b0025 0x17c61e680db0601)) (q (w 0x13c22f9c04b0115 0x103a2fac4e70722 0xdc41b345f7863e 0x105420884f28bf3) (w 0x78c12682c28bf7 0xecc1bc82dd0b7a 0xdc41d645fd8762 0x105c20d84f28bff)))) (q (q (q (w 0x180e0e481f28c03 0x181627f83210a01 0x10c10682430471 0x181e19b801303c6) (w 0x10c19b81f30475 0x6840cf847e8c13 0x18361db840a8c17 0x183e26c819f08ed)) (q (w 0x1846274825509e1 0x184e23281a50965 0x4a308c3c90c21 0x13a230ac4810942) (w 0x4a30bc4e7056a 0x14722f2c5eb0bca 0x4a30cc509064e 0xd92245c4f70916))) (q (q (w 0x43230dc2c9059e 0x964144461d81b2 0x188604780b48c3f 0xd3c1a681ff05cd) (w 0x51c1ac81408c47 0xe541c7852086b3 0x189e09681928c4b 0x18a616582cf075d)) (q (w 0xc72315c13502d1 0xe82316c2cd0436 0x6940df462f86de 0x10241f9855e8c63) (w 0x18d609581828c67 0x48231bc00300fd 0x1a400946398182 0x5240ca463b80de)))))) (q (q (q (q (q (w 0x45407a463d8286 0x19060d185d88c7f 0x56a321c1f70c05 0x7c11d46458252) (w 0x19260ba81588c8f 0x190e11e86430471 0x1692325c1130381 0x6fa2d2c40907e6)) (q (w 0x44c0e1464d833a 0x117a328c10f0c9f 0x78a329c17102e6 0x2b407c46558492) (w 0x25416482c681f3 0x195e18482fc858f 0x55232cc19f037d 0xc241f1465b8256))) (q (q (w 0xcfe183833e8cbb 0x3da32fc26b0701 0x3ac0864661815a 0x2ec086466381ce) (w 0xf8c0a783808ccb 0x5442e9466787d2 0x19a6124823a8ba7 0xfa2335c19d0381)) (q (w 0x92c161466d84de 0x10241f985608cdf 0x12b408a843a8ac3 0x19ce07981170ce3) (w 0x166a338c5510ce1 0xeb233ac40107e6 0x156c1a084f305b2 0x19e62a880f68cef)))) (q (q (q (w 0x2e233dc17509e5 0x19e4277467d866e 0x11c00e808a8cf3 0x1a0610581e28cff) (w 0x1a161498683852e 0x78a343c22b0586 0xa3414481e90526 0x7a414986808d13)) (q (w 0x4c02c828d0512 0x1a1c345c08b006a 0x1c424384eb09c6 0xadc27446878c2e) (w 0x22a347c4e50d1b 0x1a1c3474691806a 0xa5c0f4828a8d0f 0xb0c114828a8d27))) (q (q (w 0x1a240f1826304ca 0x85434346958d26 0x1c427584e30d2a 0x1a0a343c6170d1e) (w 0x84145828d04c6 0x138c343801d0c2e 0x1a0e34684e509d6 0x87c11b85990b95)) (q (w 0x98c00c868309c6 0x185c010828b051a 0xa22343c68f003a 0x165c33c4697857a) (w 0x188420780bb017e 0xec0258233093e 0x2ac20484050116 0x138c27586890d0e))))) (q (q (q (q (w 0x1c434684e5051a 0x15ac31045978c2e 0x178402580570ad7 0x8e233cc07109ca) (w 0x165c33c86998666 0x13ac27186890486 0x1a3427286870d06 0x1a622cbc61700e2)) (q (w 0x5a40a082570b96 0x1a0c310809f017a 0x121c2f784e50d26 0x165c02c85e109c6) (w 0x185c038868d0d0e 0x5fc0a081688cf3 0xb9409383ad0146 0xa4c12b82670496))) (q (q (w 0xcdc303810d0472 0x1a0c2758679015e 0x121c2f784e50d26 0x17842dd803309c6) (w 0x1a34343859700b2 0x2d22f7c61700e2 0x16c0b480b5817a 0x17bc04585e10096)) (q (w 0x185c24380710b2e 0x165e34684e50d0e 0x139427182470b95 0x17be0d1846a8b97) (w 0xdb40ba82db073d 0x17c1d9827109e6 0x2dc04f80bd017e 0x1a24034844d09da)))) (q (q (q (w 0x13ac271840107e6 0xa4c2cb84b7090e 0xcc332405f8c2e 0x13bc15f805e8c0f) (w 0x90c10f85cb0496 0x74010828680bf 0x185c2e5829300be 0x84146405f843e)) (q (w 0x9a40f14679803a 0x12c19b82388d07 0x121c34dc0b90d0f 0x8da34ec05f0b2e) (w 0x1a7434fc0190042 0x8d202fc68f00be 0x11c05c469d83d2 0x13942e582390d0e))) (q (q (w 0x165c24384e9056e 0x11c2f046a1881a 0x181c04545e189ca 0xa0c2dd80b9016e) (w 0x13942f0823d0042 0x1a8412c84e9056e 0x165c30b8487081a 0x19f4207405f80be)) (q (w 0x181e010828a8507 0xadc2728283003a 0x185c243829309d2 0x1a6a02fc05f0b2e) (w 0x121c27285cb0d3e 0x17e346805f0b2e 0x43401b863b0d15 0x185c24384eb09c6))))))) (q (q (q (q (q (q (w 0x2e405b80bb00be 0xa0e0108597090e 0xdb41b783ad09e5 0xa0e141868e8d17) (w 0x121c14183350171 0x1a3a05cc0210b2e 0x2e602f80b90462 0x18ec14682590d01)) (q (w 0x13ac27482b709ca 0x17c01880130172 0x8c630b84e3090e 0x138c108863b0d25) (w 0x75c02f8617090e 0x8c602f80310462 0x172c12c8293050d 0xadc272867d0476))) (q (q (w 0x165c30b863b09d2 0x121c00982310172 0x139402f820f09c6 0x16ac14542318d1a) (w 0x185c27584e30cf2 0x8c400e80b900be 0x13cc0ba867480bf 0xa3c14c8283889a)) (q (w 0xcbc14584ed09de 0x12dc30b805f0476 0x7400c80b90b2e 0xb9a02fc68f0462) (w 0x2e61a5834f0186 0x8c6149829703c5 0x5bc0ba816b096d 0x165e0f7828c850f)))) (q (q (q (w 0x19222d5c67509dd 0x78a324c4090802 0x82c34a467d853e 0x138c27482b509ce) (w 0x2740bf469b89d6 0x1a8631784f48d3f 0x1a3a1e8c30707a1 0x8c4145468f8d36)) (q (w 0x12da34dc2370486 0x13bc14782990506 0x13b419782c302da 0x16c12c85cb046a) (w 0x139c34d85e100be 0x138c275868f056a 0xa3427482b709ca 0xa0e27482b509ce))) (q (q (w 0x166434dc26503c5 0x13ac2718219051a 0xa1c2ce46a38506 0xac422684f309ea) (w 0x13bc14782310532 0x8d4276832f0516 0x13ac27184e50d46 0x1a34141868f00be)) (q (w 0x52c1c142838c2e 0xe822cec3ad0766 0xe86279840107e6 0xe841b783c909e1) (w 0xf1427a43a189e6 0xa0c119840f0742 0x13cc14382b709ca 0x16aa1d0c05f089a))))) (q (q (q (q (w 0xa1c1d08239065e 0xa3c14c844d09e6 0x1394276805f0586 0x13a415a84e7056e) (w 0xd3c27742878d1e 0x87407b81130232 0xaf4144826503c6 0x1a1c24f8409080a)) (q (w 0x1a4c27184eb0d1e 0x139c143842d0076 0xadc2728233056a 0x1a5a1d0c28309d2) (w 0x2b425b816d00b6 0x127c02f85e10742 0xadc27284ed0d0e 0x1a3c27482b509ce))) (q (q (w 0xadc2728699050e 0x48a143c68f09d2 0x19da091c125013a 0x8fc2a8840507e6) (w 0xcc08884ed09de 0x8bc27184870026 0x92c02f8283045a 0x964133808b050e)) (q (w 0x138c0f782930d12 0xa0c11785cb09d6 0x185c14384e50486 0x18c32441258d1a) (w 0xb52117c0ad024a 0x8bc27983ad05b2 0x444137849f015a 0x100411c80370af2)))) (q (q (q (w 0x1c425b805f080a 0x18ec03485e1089a 0x13b40f28125090e 0x138c27582b709ca) (w 0xeca117c4e90586 0x56416a816f05b2 0x56620484050802 0x8ba141c2db0679)) (q (w 0x13a415b84e50666 0xa1e0568648845f 0x8da19ec14302f9 0x18ec272822f041e) (w 0xadc2f0848709c6 0x8be09284e900d2 0xa04118820d046d 0x18ec27284eb045e))) (q (q (w 0xadc2f0848709c6 0x8be09284e900d2 0xeb41d880c705c9 0x13b414384f30503) (w 0x99c107823d0b8e 0x18ec03184eb050a 0x1a42f0848709c6 0x4942268071096e)) (q (w 0x92c2e58293048e 0x13a415b84e5045e 0x49403181588743 0x30406183b282b3) (w 0x43c08880cf024e 0x127c05681588af3 0xd020acc05f0af2 0xa1c24f810f0226)))))) (q (q (q (q (q (w 0xfcc0ac84f305b6 0x494031805f080a 0x13bc11f844d0bc2 0x17e15b84e50496) (w 0x13b20acc0dd0221 0xe840f2822d00be 0x12dc11785cb0526 0x1394038863b00d2)) (q (w 0x121c27184e9056e 0x172202fc617024a 0x12c11e4125848e 0x92c11a422d866e) (w 0xf3417d422f865e 0x5d433a84fe850f 0xa6425c844f0a0a 0x17ac1428071051e))) (q (q (w 0x13e411785010392 0xe860e484fb056a 0x121e24782b50b59 0x4a2bcc56b02d9) (w 0xe82222c44f088a 0x149a1d0c1cb039a 0xe122d5c50d056e 0x14ba2e4c3e1029e)) (q (w 0x4a2e5c515056e 0xadc2454097812e 0x93c0f14617891e 0xeb4167859c8c93) (w 0x12fc15b84ba8cef 0x114415b84548d1b 0x1a5e09b816c8d1f 0x170428582b50a11)))) (q (q (q (w 0x1a8e16d83408d33 0x66a352c2d9075d 0x1aa620686a7826e 0xf8a355c36d07a9) (w 0xae425246ad84d6 0xad426a46af8946 0xfcc0e146b189a6 0x45425146b38812)) (q (w 0x1ad6338832f0862 0x1ade28e82b50a51 0x1ae625282b5094d 0x1aee22982b508a9) (w 0x14aa35ec2ad07ad 0x6b235fc51f056a 0x16ca360c3e1029e 0xfb40df46c3833e))) (q (q (w 0xa6c1d646c587fa 0x31c1d846c785c6 0xf0429546c9875a 0x1ac03980128d97) (w 0xf2c09b836a8d9b 0x1b4609781688d9f 0xa92369c3870815 0xa6414446d584aa)) (q (w 0x18c620a86308daf 0x102a36cc419037d 0x103433346db8836 0x19f614e867c8ccf) (w 0x97a324c24d0c91 0x53c0c946dd8792 0xf2c20746df828e 0x1b8e1e183e28dc3))))) (q (q (q (q (w 0xcdc332c6650221 0xd401682388dcb 0x1ba6195840a8dcf 0x1bae105830f05f5) (w 0x129a376c13706cd 0x19413c46ef8772 0x1bce03182788de3 0x104425683090965)) (q (w 0x37c35346f5882e 0x79c13c46a78792 0x1be6193840a8def 0x158c25646fb8956) (w 0x1bfe1e4840e8dfb 0xccc20747018666 0x1c1616d85588e07 0x1c1e25584ad0aba))) (q (q (w 0x103a1a2c3450759 0x1c2e1b2870985d2 0x1642386c3b90815 0x944161470f81be) (w 0x1c4e207832d0e23 0x7741e4826b04de 0x1c5638083c90e16 0x12aa38bc2c50e0d)) (q (w 0x18c423246fd8dfa 0x68c03c81828e33 0xa1400f82888e37 0x1c7e384836a8e3b) (w 0x1c1c390c1e70945 0x8e400d82348e47 0x1c9e2ad84b08e4b 0x1562382c7050961)))) (q (q (q (w 0x8fc19d472983ca 0x1cae0ba83a28677 0xa12396c291088d 0x7ca397c71d03e2) (w 0x102a0f9c2350e4a 0x1c3c0704731872a 0xa64140470f805e 0xb141ae87050e67)) (q (w 0x12a4240870f060a 0x12ac25683c90942 0xb0a1aec3330aba 0xb14382870f8532) (w 0x7cc0f2835d06d6 0xccc11a82390e4a 0x12ac25683c90942 0x1bc424d435d8aba))) (q (q (w 0x1c162c7849e8de3 0x1cde09b87358816 0xe540f384470de2 0x1c3c16184a5051e) (w 0x104c2548147070a 0x1c2c15b84b30772 0x157425584ad0792 0x86c189835d0946)) (q (w 0x85c187830b043a 0x1c5425484a103c6 0x5a400e86208627 0xc4c38f435d82ce) (w 0xa02189c4a70792 0x79c13a46f184ce 0x1c5619981f28e17 0x1c7e10e821b0585)))))))) (q (q (q (q (q (q (q (w 0x1ce612b829903c6 0x86c161828f04e9 0x1abc2528253043a 0x19f4378473b8666) (w 0x1c8439d473d83c6 0x1c8625283950666 0x7cc25186af0e15 0x86c161828f0e42)) (q (w 0x94c39e8217043a 0xc4c39c84a5072a 0x1c8625584a90942 0x99c13283450585) (w 0x1c8418581e30cfa 0x1c8618984a10952 0x12c42b1c36d0ac5 0x1cae395849a8e73))) (q (q (w 0xadc39c83670e6e 0xe2437784a7088e 0xa3c25984b105b6 0xccc16184a30e6f) (w 0x12c437a83c905d2 0x103c10d821d061e 0x1c84256855d0792 0xa4413a47398956)) (q (w 0xccc251844703ce 0x994161473b8712 0x12a425081e304c6 0xb6c19d83130e72) (w 0x1bd418384ad0aba 0xc4e25587210962 0xc4c19dc32d081d 0x3040b543138792)))) (q (q (q (w 0x1c8602a81688deb 0xa9239cc2670759 0xdc4371473f80ee 0xa64381872e8e83) (w 0x59a3a1c4a10792 0x1756054817b0baa 0x104c25985bd0e81 0x7ca3a2c4a10952)) (q (w 0x78c19981250416 0x1d26309849e8e8f 0xe543a5c55d0815 0x127a3a6c3b90956) (w 0x1abc252874d0aca 0x1d0c25484a10e8e 0x129c18984ad0e8a 0x12cc15887408e9b))) (q (q (w 0x12840f1874d0e9f 0xb923a6c3130952 0x1d4e1d98751817e 0xc4c25687450e95) (w 0x1d2e1dc84ab072a 0x4dc1b487490d55 0xc4c25687450e0a 0x11923a4c3c9079e)) (q (w 0x1d343a58749055a 0x12a425087470d5e 0x129c1dc8743094a 0x12a425081e30e9e) (w 0xb1439447438626 0x82c12182fb046a 0xb6c2ae83c90666 0xe12394c4ab095a))))) (q (q (q (q (w 0xe161b2836b028e 0xe1416287070961 0x1c1e25483c9079e 0x79414680710e55) (w 0xb6c1c484170e0e 0x111c25584ad0962 0xc4c394872f051e 0x12c425484a103c6)) (q (w 0x79c2ac47078e86 0x12843a384a30ab3 0x12b425882db0aba 0xf3c1c282c50956) (w 0x129425483c90e86 0x5dc0df47078e0e 0x1cbc147839c8e53 0x16f4371836d0e06))) (q (q (w 0x12a425083130792 0x12c416d8389082e 0x12cc25584ad0e86 0x105c1ce472b8e0e) (w 0x12c43a4c2db0712 0xdb425284b10e5a 0x12cc39585bd0dc6 0x128425583130e0e)) (q (w 0x1c1e25687430952 0x1cba395c7310949 0xcb437f472d8532 0xa02383c7070e63) (w 0x1284254867d0676 0xf24383837303ba 0x1d2e0f382d28e87 0xbea3a6c32d0171)))) (q (q (q (w 0x8a4199866f0e2e 0x1284142872f03ca 0xa441ce42298586 0xcb4256844705b6) (w 0x8a4252840f0712 0x1d0c25883130792 0x9bc135836d0956 0xa4c38342298e0e)) (q (w 0xccc19687228e2f 0xf241b282c50956 0x12c438b84a5081e 0x1c5e1e482290e86) (w 0x12b425282db0ab1 0xccc19684a30e5e 0x12c425584a1063e 0x8a41b282c50e86))) (q (q (w 0xf2420787170792 0x1566149872e8453 0x1c5e2c781370ac9 0xbf417d80370421) (w 0x1d3e03885648e47 0xdde1bb82af0dc5 0x12c411484110966 0x8a618987070e86)) (q (w 0x1cfa383c5bd0dc5 0x1cfe25184a7056e 0xee40cd8465055a 0x12b42098735094e) (w 0x128c15b84ab0712 0x94c1e484a70772 0x1c1c2598333063e 0x12a4250831306b6)))))) (q (q (q (q (q (w 0x8a41b182f7065a 0x1abc1ca870a86c7 0xa04399828f094a 0x12a41ad83630962) (w 0x128c255822904a6 0x12c21b1c32d0666 0x12a40ee873d0e76 0xcb411482530942)) (q (w 0x12ac19984a3056e 0x35436081948d5f 0x5b2360c3c90e0a 0x22a05ac169016a) (w 0x15402c8735809a 0x1abc12e80030012 0x129425382290942 0xf3c39b46af8666))) (q (q (w 0x1b6239bc4ab095a 0x158c383473b82ee 0x12c414787370966 0x854109870f0586) (w 0x12ac18983c90606 0xd8c19684ad063e 0x95c0f183330946 0x12a425082290d5e)) (q (w 0x102c38b849e8ac7 0x12cc1dc831f0e6f 0x1ccc25883890562 0x95c0f184ab06be) (w 0x1cf625384a90942 0xaac129873f0d81 0xd9c15884b30772 0x129c15b85630e7a)))) (q (q (q (w 0xf2419683330946 0x1abc12b81e306c6 0x1b0625484a10452 0xa2c0b680210169) (w 0xe5c24d8071016b 0x12ac24086c10816 0xac425983b9063e 0x12a4250825703c6)) (q (w 0x129c15b86af0e7a 0x8a419683330946 0xa6437e84b08d83 0xdb4360873f851e) (w 0xcb41e4873d06ce 0x128c25382b706c6 0x1b0611486af0666 0xee41c482b70e6d))) (q (q (w 0x1c1c39984b30962 0x129c18f84ab06be 0x5b239bc4a90942 0x127c14585650042) (w 0x1c1406f80130c76 0x89231dc4a10902 0x35c2ea473d83ca 0x126c1ba80b50d9a)) (q (w 0x12041c483970962 0x2d625584a10952 0x102a06bc1710385 0x1d043934481863e) (w 0x2d424083b90966 0x12ac161823f0c76 0xadc19684ad063e 0x1cfc19984a3094e))))) (q (q (q (q (w 0x1b0439b836706da 0xf24357825b0ac6 0x128c19682290626 0x12c205ac3630666) (w 0x12b405a8745082e 0x2d637f8313065a 0xb1a114c23f0ab5 0x7241634313839e)) (q (w 0x5060498140858f 0xe0212ec1cd04b9 0xb3c1c14363859e 0x7d60e481f48703) (w 0x97a09fc093027d 0x244070425f839a 0x8460e5821081c3 0x2da130c1cd04c1))) (q (q (w 0x7240f840b7811e 0xdfe167837e83e3 0x165209ec0930279 0x72c2aa4383859e) (w 0xb9616582e48903 0xb9a18ec2cd0639 0x24c2d042e78596 0xd6604983588aab)) (q (w 0x17222b1c2cf0cbd 0x73436e459584de 0x23604680ca8b43 0x562065c1c70411) (w 0x7242cf4159807e 0x826190855a838f 0x1a222adc00d0c11 0x18a42fe459f8bd6)))) (q (q (q (w 0x175620a860c8b93 0x10722fec5eb0d29 0x23c009441d883e 0x26e04d8012811f) (w 0x4a04ac0950025 0x24c00940918122 0x26604c80128127 0x4a20fc4910025)) (q (w 0x124c0094491892a 0x118e23180128927 0x4a24ac4970025 0x140544013884e) (w 0x2e00580a8800b 0x2a2007c00f0151 0xb3c2ca40a98912 0x2560e78094884f))) (q (q (w 0x562054c4fd0151 0x13fc20f4159866a 0x12262818490883f 0x118a248c5010925) (w 0x141424a446388da 0x4e21780128927 0x822217c38d0add 0x42ad4209882e)) (q (w 0x125e0f28234892b 0x155227ec3430759 0xf0c207455b82be 0x165600c816c8adf) (w 0x182600580050125 0x15e2306c21d069d 0x16ca31dc00300aa 0xc5405c465f8342))))))) (q (q (q (q (q (q (w 0xd9c133836a8d13 0x128c15b84a68d2b 0x1b0630981c08d5f 0x25235ec1a30d79) (w 0x102a366c06d00ce 0x15442b346dd876a 0x1cde02a825c8e4f 0x70239fc05b04b9)) (q (w 0x193c1a74743834a 0x1d160d081c08c9f 0x2c00780050c29 0x1d5e12983688eab) (w 0x5a232cc6590939 0x15ca3acc13900ce 0x67436c475b8252 0x105424f475d87d2))) (q (q (w 0x127c30983d48ebf 0xdbc25383bd0556 0xabc25980b5095e 0x1d8625084a903c6) (w 0x12c23b1c32f081d 0x9a414047618ec2 0x128425481e304de 0x12723b2c33b0ec2)) (q (w 0x1e41524767879a 0x1dae301823a8ed3 0xd3a3b6c3bd0815 0x6fc24f476f861a) (w 0xf3424e87050346 0x119415784b302de 0x1d9413787610762 0x128425481e304d2)))) (q (q (q (w 0x1d9610782388ec3 0xf523b8c12906ad 0xdbc1de82ad034a 0x1b403386148ee7) (w 0x1dde191840a8eeb 0x8fc25682090955 0x1de6038828a8413 0x12c43b082090585)) (q (w 0x12ac1c3870a8413 0x1dee12a828f0946 0x1dea37ec36f0df9 0x2d4257840f0666) (w 0x12a40f18293094a 0x64047477b8942 0x18be1c3862e8efb 0x12c2369c3bd0da5))) (q (q (w 0xf9a104c2090ef6 0x5dc2cd464d8c9a 0x82619d82088ef7 0x1c2a38cc1770e31) (w 0x5bc0e1470b84aa 0x1e061df840a8eff 0xb0a104c209094d 0x19bc25684050452)) (q (w 0x129c25582b70946 0x8a414986b88453 0x128425481e30412 0x1c12104c4b10ec2) (w 0xf1c32c4229879a 0x5dc11487190966 0x82424f8465088e 0xf1425942098962))))) (q (q (q (q (w 0x190615686408cb3 0x1c4a38cc7770959 0x78c14e87610e06 0x1c4e10484a10952) (w 0x12aa3c1c3430e71 0x8a436e4785864e 0x12ac1c783270e26 0x1b7625180b5095e)) (q (w 0x12b424f85510e89 0x19bc32c82290ece 0xa743b087130dba 0x82425084a903c6) (w 0x12740cf81c08453 0x154438186c1078e 0x12b42048465093e 0x8a4357829d0cde))) (q (q (w 0x12a40f187610412 0x16c31d42098942 0x1dda31dc25f0453 0xfa232cc387077a) (w 0x53c1b146c1829e 0x1c4e00d828c8dbb 0x1b761f186dd07d1 0x85417d4745878a)) (q (w 0x1d5625487548ec3 0x12aa356c2690d59 0x15412f47678712 0xd2a3bbc28b050a) (w 0xd323c3c1fb03ee 0x1bea3c4c34f03fe 0xcb42d346fb8ece 0x1aa635486e08b4f)))) (q (q (q (w 0x4fa3b3c16f037d 0x1e360cb878b828a 0x7b40f1478f8336 0x1e4e3c382848f23) (w 0x1e560fe82010b4d 0x1e4e19683090f26 0x1e5e391835b07c9 0x1ca23ccc05702d1)) (q (w 0x35418e47298c26 0x65a3cdc305050e 0x934104479d81aa 0x1dda3cfc2c3049e) (w 0x1bea3d0c1d903ee 0x12cc25884a70772 0x1bec18a87448df7 0x1964256474583ba))) (q (q (w 0x82425387450cb3 0x1e7a3a2c4b1095e 0x1c643cfc6fb0f2a 0x12bc1c384a7077a) (w 0x1c8a38cc7450962 0xf14184832d0626 0xac425386590e47 0x1bec10f84a10e32)) (q (w 0x59a32cc4b1095e 0x5bc1d14719826e 0x1d160d487548747 0x196632c879f0169) (w 0x19642568727093d 0x193a32cc4470962 0x70a393c309065a 0xafc393879f8ce2)))))) (q (q (q (q (q (w 0x127c0bb86fb0cb2 0xa2a32cc4470962 0x7b414546fb80de 0x12ac1c786f88e4f) (w 0x5ac0a181408df3 0xec39e47a382da 0x120239ec08b0516 0xb740f1448184c6)) (q (w 0xa6c14a81e28f4b 0x1e9e137859c852b 0x1ea60ec82dd0b39 0x1d523d5c69b0e5d) (w 0x5e41d747ad8182 0x6a41f447af86f6 0x15c09f47b18622 0x5b23d9c193032e))) (q (q (w 0x5e41d847b5826a 0x1ee60bd83b28f6f 0xb7c1a680c10765 0x1be23ddc309065a) (w 0x1be625784a7077a 0x8223dec0e50241 0x1c3a3dfc1d903ba 0xe023e0c213042a)) (q (w 0x1d523e1c2e5013e 0xc3c188820905c6 0x1f1e32485a68f8b 0x103a3e4c3cd081d) (w 0xe3c38547cb878a 0x1ede1ba87b68e17 0xda23e6c1370329 0x1eb23e7c3750266)))) (q (q (q (w 0xcb41a58351061a 0x1f4618b83e48f5b 0x126a3a2c1490e89 0xe541cb84a50ef2) (w 0x1f56159870e8fa7 0x1cfe1b2873f06cd 0x2d4255829f0fa5 0x1f4c0fb87d48fa7)) (q (w 0x1be405a81d70f7e 0xe5425547d38cb2 0xc8c20587d3094a 0x102a377c4b30dde) (w 0x126e24d87d3872e 0xeb41d983750f59 0x1bbc256864905ba 0xa7c3df84a90942))) (q (q (w 0x1bbe32c86f9016a 0x1de61d681fb0ef1 0x2d414f86ef06e2 0x1e1424d86590df2) (w 0x12ac3c2872b0956 0x50c38483668937 0x12743a283e50f8a 0xec41e1849b0782)) (q (w 0xdc41d684a70d92 0x196437c80b5053e 0x81c24b449b8dde 0x39401780e0892f) (w 0xc2c1a7828705fe 0xccc11c83130aba 0x125c15146598416 0x95413a449784ea))))) (q (q (q (q (w 0x1be61b685d88ddf 0x382395c0690c3d 0xdf41d8478581d2 0x7bc2ba828a8f5b) (w 0x7641bc82808aeb 0x1f5618f87ca8f8b 0x6523ebc26703c5 0xc3c36e47d980a6)) (q (w 0x1dda3edc3c503c6 0x8e23eec1d903d2 0xdbc2ec47df805e 0x1f8e10a86828fc3) (w 0xa223f2c1fb0469 0x19523f3c25b00d6 0x92434e4655848a 0x1fa612d82888d3b))) (q (q (w 0x1c560eb820b0e29 0xc243ca86ad03c5 0x1a6e10a869a8d5b 0x1b723f5c26304bd) (w 0x9da36ec1dd062a 0x96c14247ed84aa 0x2e437e47ef83d2 0x1efc09282990962)) (q (w 0x1284254849b0946 0xe4424b46fd851e 0x1bf224bc4a504aa 0xa5c258836f07a2) (w 0x129c15683b70532 0xa3c24b84650966 0x126c25187bf024a 0xab41db84a10952)))) (q (q (q (w 0xf4623284b3094e 0xe3c1aa86590ed9 0x12a43df81250956 0x129c24d84a30942) (w 0x4941e882c30566 0x128c25084a90f7e 0x1ca424f43d18936 0xb0c14f84b1088e)) (q (w 0x128c3df81250566 0x75c25084a90936 0xccc1e884af016a 0x1f6a1e8c49b0946) (w 0x1f2c1e844978b7a 0xf4624d84a30666 0xf4224dc37b0761 0x127a254c4b30ebe))) (q (q (w 0x1f2c25446598836 0x1bf61ef83ac8953 0x12b2356c3c50d59 0x19641e84729865a) (w 0xe021e8c4a90e52 0x53c1d744a984d6 0x5ac03381408cb3 0x154047472982ce)) (q (w 0x7bc145475f803a 0x1f6e06c81968edb 0x13223f8c0c901e9 0x36c0cd47f382ee) (w 0x1fde01980908feb 0x7bc14582630aed 0x37c0cd45778b2e 0x192e325810c8ff3))))))))) (q (q (q (q (q (q (q (q (w 0x1e023fdc1170381 0x5140cd4781871e 0xd1c11d47fd832e 0x1ffe19384c2868f) (w 0x2006135826306c9 0x197a401c0db032d 0x4740864805822a 0x1b9405b8110900f)) (q (w 0x202e01081109013 0xfa2163c355058d 0x1ffc25d480d878e 0x203e1e2865c8fff) (w 0x8ea179c2f3081d 0x98c39b48118096 0x1f403d84828e6f 0xbf410b82109027))) (q (q (w 0x4ec0ca4815860a 0x206605f80b6902f 0x206e0cb80570325 0x2e240ec0eb069d) (w 0xe443f6481f843a 0x9e06280268fdb 0xa02062c7a70759 0x4fa3d3c59d0f86)) (q (w 0x5dc2c047c3828e 0xa143af828a9043 0x208e0b886328ebf 0xfcc412c171037d) (w 0x5140d648278812 0x209a415c0eb1053 0x1fac1454827833e 0x20be0f78597105b)))) (q (q (q (w 0x4f2418c0530125 0x20ce1b58365028e 0x8b411d84810515 0x7c2240c1ef0b2e) (w 0xa34144883583f2 0x20e606c878e906f 0x56a41dc3310219 0x23c088415b8156)) (q (w 0x72c116483d8122 0x1bc240483f8392 0x2022240c3370096 0x210619b8239006e) (w 0x210e20483f301ad 0x71c05c82170471 0x211608a86c2838f 0x7bc2cb82630515))) (q (q (w 0xc143c282fa908f 0x114c03484448f0b 0x2f40a081689093 0x212e3d18621013e) (w 0xb5a426c82d0519 0xccc3e542d7858a 0xc380825e909f 0x1f222cbc597108e)) (q (w 0x18a429c48478666 0x214e08b80d690a3 0xa2a42ac0ad05a9 0x215e1a587870402) (w 0x216610081fb0515 0x5f242dc03d01ed 0x21761d886c90292 0xa34144801b1069))))) (q (q (q (q (w 0x212c00c87a2906b 0x218608b80f490bf 0x218e03680670b59 0x1d6000800900e9) (w 0x20c2432c8630115 0x219e0b5816700da 0x19a2434c1a50db1 0x180a0f5c32f03d6)) (q (w 0x208c35d46698492 0x1a62411c05f086a 0xad4411486b8e02 0x21b608a81c09047) (w 0x10d4239805f033e 0x19c0b481350d62 0xfa2437c40907e6 0x634381431b8636))) (q (q (w 0x7433f816900fe 0x12fc433886f091e 0xad427d86991046 0x208e2b3852e8cff) (w 0x121a437c55f0869 0x17a243c06d00ce 0xfcc33f816f10de 0x8da33fc2b50812)) (q (w 0x19f414f820d0c06 0x1a6402080010b9e 0x10241f9877e90df 0x17c15a8435022a) (w 0x92c16e876a90e3 0x18cc21a476b865e 0x180a439c05f056a 0x3c4005487583f6)))) (q (q (q (w 0xb8c1ef83e106f6 0xdc01581e30566 0xec41378237041a 0x1042e7886f0586) (w 0x15fc00088750d32 0xfcc3b586bf0246 0x10400084fb080a 0x5dc29782d90d32)) (q (w 0x1aec33f80f310e6 0x17c15a8435022a 0xb04437402b90e2 0x19fc15a84fb0766) (w 0x454411802b10e2 0xfcc02f84350d76 0x180a015c2b50812 0x102431840f183f2))) (q (q (w 0x121c2e68171046f 0xad4239805f0d76 0xf1c41386b08aff 0x1aec02f82b508e6) (w 0x17342bf85b7081e 0x1a6435c8337090e 0x8432844878056 0x5c441386b10bce)) (q (w 0x17c239840907e6 0x1a6419b823b0d76 0xad42df84870116 0x15fe01586b90b82) (w 0x444328c18b02d9 0x8ec2f380210cff 0x6fa3b5c08b066e 0x67c20483f30ae6)))))) (q (q (q (q (q (w 0x15c239805f0d62 0x15fc25f876b00fe 0x16fc243808b0d32 0xac35c85c1056a) (w 0xa443bd86be890f 0xacc1ee852f0f0e 0x7e4161840f0766 0x125435b887503b2)) (q (w 0x22c088807502c2 0x401a820d006e 0xfcc11c823b090e 0xcdc2e085bf0802) (w 0xad434c802b0d72 0x159a03ac6bb00be 0xeca106c40907e6 0xb94106852f0efe))) (q (q (w 0xfcc42184bf015e 0x1aec01586b90812 0x1afc08d82c1048e 0x10d434c80750496) (w 0xeca123c05f056a 0x49c06180c10582 0x1d4125811101ca 0x1ae419b8247021e)) (q (w 0xad401585bf0d32 0x1afc08d88230b82 0x10d435d80750496 0x10241f982b500be) (w 0xdc4376402b8d32 0xb741a54075878e 0x4f2200c32f048f 0x8540a28303030e)))) (q (q (q (w 0x4f618786e307ca 0x4f40e682950e7d 0xdc41b3836500b6 0x5f4428413d9002) (w 0xe6c09e80a70142 0xc440d483e4827b 0x15540a182cb0c12 0x4f41d886c9075a)) (q (w 0xd9c1b281cd00b6 0x85c182413d86e2 0x9042b4421785fa 0x1556191841b090f) (w 0xd022b4c1e70449 0x17b425b45738482 0x28c07045658aca 0xcb418682fc8aff))) (q (q (w 0x170620d85488b7f 0xec22f6c2b30585 0xcf61b386c9067a 0x14dc00580050911) (w 0x2c00284848d63 0x1424746b789ae 0x2dc08446b98016 0x10241fe82a68d7f)) (q (w 0x244047810a8dc7 0x1dae054800b000a 0x434085802d0ef9 0x1ade00786b68efb) (w 0x1df2400c07d032d 0x3c3b548239036 0x208e41181968ed7 0x16ea421c26504bd))))) (q (q (q (q (w 0x13ac002800b001e 0xd9c34a838290a3 0x21be02285ba8707 0x22a438c3310215) (w 0x11404d487380f6 0x15c0b64877807e 0x21be01f886e90f3 0xff434b835709e1)) (q (w 0x12c31043578806 0x1f42dd487b8032 0x39c0ca487d80f6 0x1614266487f8336) (w 0x13b40f384e68b0b 0x220e0a481929103 0x221606080bd0215 0xd8a443c1a90f65))) (q (q (w 0x34408843638cda 0x222618882fc8cdb 0x198c0cb488b81a2 0x50c441488d819a) (w 0x30405e81089107 0xd8e1b1837e911f 0xdfe052830d0c45 0x121e26d82db090d)) (q (w 0x224603d84d7001d 0x71a449c29902fd 0x136c0e3c59f0526 0x22440bc84df0ef6) (w 0x6bc26b844b09b2 0xa3c05e840307ea 0x15c0b681f1066e 0x164146828903f2)))) (q (q (q (w 0xcdc0e3489180e2 0xa3414481f903e2 0x22562cd84ee838f 0x21440bc84f3038e) (w 0xfd444884ed09d6 0xa3c05e816f0806 0x15c0b680590512 0x28c44941c780e2)) (q (w 0x15c0b680bd038e 0x1c42f280590512 0x1c42f280570af2 0x1c42bc41c7810a) (w 0x225e0bc88509123 0x226638785ff0565 0x97c19a856f0bd9 0x7c40eb81d903ee))) (q (q (w 0x224441b80090516 0x226e0e3807102ba 0x98c19a85a1081d 0x71c00488371136) (w 0x16860ae889100e2 0x2940bf86f10249 0x92c14481270146 0x1b9c2ab877d0582)) (q (w 0x17ac44885a1066e 0xb401a80330012 0x57405e8071038e 0x10241fe82a48b43) (w 0x16162c785848de3 0x71e0e385a102b2 0xb0c1d683db0b39 0xa2c0f887a110b2))))))) (q (q (q (q (q (q (w 0x135c2d0c17f1126 0x103c05e825904b6 0x20d402d816d020e 0x1c401f85e50096) (w 0xb9a448c1c70b26 0x19241a842e790b2 0x137c17384871137 0xfd44488179099a)) (q (w 0x134426b85eb080e 0x2f412c84d90856 0x16c0b680fd020e 0xfc2f2804b106a) (w 0x121e0e3859300e2 0x2252448c2410449 0x41c07e82e71136 0x13b402d816d017a))) (q (q (w 0xa4c14c84f3106a 0x5bc20183f5051e 0x164c02584eb0bd6 0xa92173c1af00e2) (w 0x10241fe82c30556 0x13a40f887a100f2 0xa2414587e704a6 0x121c0d7846b05ce)) (q (w 0x164c025803f0bca 0x71e2c28071038e 0x2cc173c14302d9 0x22a243c58502fe) (w 0xcd4336489580fe 0x16140228894913b 0x1c40e380010006 0x13340da84b6838f)))) (q (q (q (w 0xcdc41b489f8b0e 0x228e184834c9143 0x42c02280bd016d 0x96c41b48a5821a) (w 0x22a60e3889e914f 0x5f40a181490321 0x8441648ab911e 0xf2c08888ad8cf2)) (q (w 0x1682457c883081a 0x66c12c825b0292 0x2f408188350322 0x1686001813502da) (w 0x1792458c0db1151 0x6c440948b380e2 0x204e03d85e50b76 0x9a45ac0b302d9))) (q (q (w 0x8e14580230406 0x11443781b10b61 0xf3440a402781e6 0xf344544203866a) (w 0xfc2c988aa8b63 0x22bc409481580fa 0x50c0a481910106 0x2054013888f02fa)) (q (w 0x97a409c8a91162 0x7b414482e50e72 0x8c449817f0662 0x22bc44781370222) (w 0x179402288b50166 0x22c440a881300e2 0x12c41a47399152 0x22a403d88138116))))) (q (q (q (q (w 0x6b240ac73900d2 0x22140be85a1014a 0x64420683c70292 0x12c40a805b0336) (w 0x1ce403d80690116 0x78a2d0c8a91162 0x6cc3aa473984b2 0xa64145475590a2)) (q (w 0x1f403d85e50042 0x16c4441819b02fe 0x1c445480bd02ba 0x7c22d8c5a10aca) (w 0x205600d85e50082 0x97c0ec82630516 0x62404587b50d2e 0x1594038816d1152))) (q (q (w 0x7e440a488f8b42 0x22c4478289051a 0x5b445487b50312 0x6262d0856500e2) (w 0x62404283cd032d 0x103a40ac8a90b62 0xd0c345488f831a 0xb0c27a825106ae)) (q (w 0x6cc278888f07ce 0x9f40ee82670f7e 0xfd4129884304be 0x7bc0b6818d0252) (w 0x1ed403e85e503da 0x9f62b280710d2e 0xfd427886a109e5 0x18bc25743578806)))) (q (q (q (w 0xfd40d984b10966 0xaf42b183e706ae 0x9f4144872d051e 0x179401181ef03da) (w 0x20542c9807d031a 0x1ed434b85eb02de 0x1c40b681431152 0x16c40c485a10aca)) (q (w 0xbc00d85e48047 0x179433c816c8313 0x6242c9807d0316 0x20d213ec071051a) (w 0x1ed404580bd10f6 0x9f6038827d00f6 0x4d443f863d0ea9 0x1ed405e83cd0aca))) (q (q (w 0x16842b2807100f6 0x1a5c12f43579152 0x1794145801904c6 0x1c4045802f0312) (w 0x16842b2802304fa 0x1b820c4c3571152 0x5fc0a5836705ee 0x5e406a87548ac7)) (q (w 0xa2c131825f0ac6 0x17940b680bd0042 0x62403e818f0316 0x1c4011827d06ae) (w 0x8e2d088a90aca 0x6520c4c01b0115 0x20c439a427d827e 0x626037818886af)))))) (q (q (q (q (q (w 0x205a13ec63d04f9 0xdbc21e45638796 0xf2c42645a18882 0x19e61e6863c8b63) (w 0xf92345c2550de1 0xc241f246a186e2 0x103c0c781108de3 0x1cd60d38192831f)) (q (w 0x130a101c0db0405 0x15ea3dfc4ed0362 0x205600e857b866a 0x1d5a40bc0db0609) (w 0x764159475786da 0xcd4403483583ae 0xbfc1e48312900f 0x3442df43018602))) (q (q (w 0xec41008750909b 0x7643a9487b875e 0x1d4e43d838104d6 0xa0a43fc3250681) (w 0x1972141c329022e 0xfa232ec3090d82 0xf043b446c18b7a 0x223e32482c28ed3)) (q (w 0x1ddc449c00303e1 0xf52455c25f1153 0xf0c2fc48af8556 0x22c619a840e8bf3) (w 0x6d60da81af096d 0x22de22282910925 0x50245cc08f10cd 0xd7e0a3835f00b6)))) (q (q (q (w 0xd660c083591161 0x22ee27281e705a9 0xd6402b808b0096 0x5a40b580ab09da) (w 0xd660d784070806 0x19c2dd816302b1 0x1d4245ec1af00da 0x1d46161888f03fe)) (q (w 0xdcc27a81a3115e 0x13ac1fe83f506e2 0x6bc1b6846b09c6 0xe041ed88b086e7) (w 0x20ea457c3b104de 0x20ee0ff82e50692 0xdcc41d88af0585 0x214406788bd02ce))) (q (q (w 0x1b403385bb010e 0xec41d982d906b2 0x17621acc1af09ce 0x59c0d187510556) (w 0x51c1be84f109ea 0xfd41ac87b706f6 0x6bc23584e309d6 0xd661d983b106da)) (q (w 0xd64057815910cd 0x1b8a1acc1af09c6 0xab403c8301040e 0x42c27a84e901da) (w 0xcd420780d1078a 0x6bc0bc885108d6 0x13a21b9c35902f6 0x103c1e284f50c82))))) (q (q (q (q (w 0x17660d783f5066a 0x9460ec81dd04a1 0x1676062859d0586 0x103c1e485d909e1) (w 0x13922ecc1af06da 0x92c1724641845a 0x22ec025823b03fe 0x17641d682d910ea)) (q (w 0x13cc27384070806 0x6bc27680ab08d6 0xdcc05983350bb3 0xa44279835902f6) (w 0x11340da828f09ce 0x19bc0f84359835e 0x97c05181d9024e 0x1df41b088430282))) (q (q (w 0x164c0198335081e 0x2bc059886f0bca 0xa240b4816b00b6 0xd6403881c70516) (w 0x6bc0c0828f09c6 0x51c0b341c7836a 0xd662f285ac828f 0x1f2a1b0c02f0215)) (q (w 0x71c2c24373866a 0x10c42041c78302 0xd861b0810e8dc7 0x164c03e807b06b1) (w 0x20ec11d475180e2 0x1a4045484190ea 0x1a861e186a090eb 0x1872315c0670c55)))) (q (q (q (w 0x1f4045461d807e 0x25441f8202915f 0x21cc45788bb811e 0x1f403d88ba90e7) (w 0x23c41f848a915f 0x65c06c88309177 0x107421048bd832a 0xae139802a883b)) (q (w 0x210a13fc27f0e6d 0xcd42f8442180b2 0x1cde03888628be3 0x1a6a3f1c1cb0fc5) (w 0x105432f469b839a 0x1ec61e287b08cbf 0x1822421c32d0f95 0xf0c09e4609801e))) (q (q (w 0x9261248400827b 0x1fb2200c4110fc1 0x9c2b247e1856a 0x1fb60688806804f) (w 0x1972403c32d1145 0x1cc45a465d878a 0x1c6e1dc871a90c7 0x1c2a0fec1fd0f41)) (q (w 0x76c3d4470b856e 0x1ea61c886ee8f43 0x15ca432c59310c9 0x105c14145738646) (w 0xe1630d83848507 0x1af230dc4110c5d 0x7843e2462f8776 0x1f1619b88088d7b)))))))) (q (q (q (q (q (q (q (w 0x1e6a371c0010dc5 0x6c4429479b879a 0x214e314887a9013 0x1dca1bfc09d06fd) (w 0x10541ea47738822 0xd06209834090f7 0xaa2391c1d10e45 0x6cc07a48a3856a)) (q (w 0x35e0d880d6916b 0x103a2bbc0070aed 0x10643bd48bf8662 0x230615c82748ef7) (w 0x2102461c1b30b01 0x10643274841866e 0x1e5e1e287968c9f 0xbec17e80370421))) (q (q (w 0x1a76197869c918b 0x1ea2304c0a90c11 0xa6c3ee47a9856a 0x201620a8804918f) (w 0x202241cc0091071 0xcb41bf48098836 0x1c8e0eb872286ff 0x1dea15ac2b50ddd)) (q (w 0x106c46146ef8712 0x226614c88988ef7 0x1e5a420c6e51081 0x135c35b4797839a) (w 0x1c4e00b87128d6f 0x21ea3d1c0b30f45 0x232627088c3834a 0x22c31bc0010c6d)))) (q (q (q (w 0x206601088189197 0x233600680110b75 0x1822368c0670da1 0x219c0b480af0ede) (w 0x2400883310da2 0xb7c44b876f80ce 0xd3c186835109d6 0xe8c3b748978662)) (q (w 0x13ac0e3840307ea 0x13cc198835105b2 0x6d40c08585112e 0xbcc1a643a3835e) (w 0x3440a18851018e 0x6bc085886702da 0x440c085850662 0xbce0da80670012))) (q (q (w 0x71c204840304e9 0x1dbe0d7802309ce 0x12c11e82f90219 0x1dbc0f281e709ca) (w 0x8c273840f0c22 0x6042c284ed0662 0x84c108476f835e 0x34408683010096)) (q (w 0x1dbc3688851061a 0xcc40d782f3015e 0x6d400481810b0a 0x1bcc04542f38746) (w 0x71c204840303ce 0xcc2c984e709da 0x43408780b30b76 0xbcc43781b50662))))) (q (q (q (q (w 0xe8e0d781810b0a 0x19a634386690459 0x164c33483a309c9 0x2cc2dd8033006e) (w 0xbcc437810f021a 0x6bc0c085850662 0x100c13c42f3836a 0xb3446243a38812)) (q (w 0x1dbe16481df0da3 0x5a42f2805b106d 0xc31048978046 0xb341a648cf8282) (w 0x79c2a1434d8596 0x7c414548d18a2e 0x235600b816a91a7 0x13b42b4c56909cd))) (q (q (w 0x33c42848d78046 0x2cc42985bb06ea 0x21bc087810d015e 0x79c44840cf8eb2) (w 0xec02584e5085a 0x16140d78409080e 0x34408647598302 0x5ec27388510eb2)) (q (w 0x13bc067802302f2 0x6042c284ed05e6 0x5a2067c1af036a 0xec204840711ae) (w 0x9040da886f00ce 0x161402584e5085a 0x1d4a3acc1af0302 0x4bc275815d0f96)))) (q (q (q (w 0x21bc2778759036a 0x22460d781810b0a 0x5ec46bc0d110a1 0x6d4097810b0e52) (w 0xbcc27780cf0eb2 0x6bc0c0858510de 0x33e06782f31122 0x15c0b4817911ad)) (q (w 0x2bc04580330b76 0x6042c281b50166 0x79c3798759835e 0x4340e384090806) (w 0x1614067810f09da 0x225a379c1af0302 0x139c03885930066 0x4340d7821f0de6))) (q (q (w 0x6d4067810f0166 0x190a379c1810b0a 0x19c03885bb006e 0x6bc37984e50eb2) (w 0x33c08780b3021a 0x33e0c08585036a 0x1bce0c083350b09 0x1bdc27340cf819e)) (q (w 0x24a3acc06300e2 0x4340598033119a 0x224602b886f021e 0x5a40b7859b09d9) (w 0x13cc0e3840307ea 0xbcc27786f31122 0x6d40c08585019e 0x81c45140cf835e)))))) (q (q (q (q (q (w 0x235e019877c9123 0x1b403388cd0b76 0x6042c281b5019e 0x1902067c1af0de6) (w 0x13b41d181e503ce 0x21bc2dd810d006e 0x1b4038806709ce 0x16140da81c700c6)) (q (w 0x19060d786f30302 0x15a2379c0cf0116 0x102420384ed112e 0x17cc2728241036a) (w 0x10b40d781810b0a 0x1bcc01d8045007e 0x13bc2c280cf0c82 0x33e17981af0302))) (q (q (w 0x166a179c0670121 0x1bda2b4c40307ea 0x180a2cdc4090806 0xcc11e85570b26) (w 0x20b441b4641806e 0x97a379c0b300e2 0x1bce37981f103b2 0x7640ee82650e21)) (q (w 0xbec01b80e08e23 0xf141f248d985fa 0x6dc0d7849e91b7 0x7ae02381ea91bb) (w 0x237e43380b3011d 0x6d40c0806d090d 0x19c036883c890f 0x5fc1cd85d891c3)))) (q (q (q (w 0x49c30180a303f2 0x5a40b680bd0046 0x17cc03f800300ae 0x12c41f881111c2) (w 0x10b412085c709ca 0x6d40d781b70302 0x8fc19c88dd019e 0x18c1d184e68bb3)) (q (w 0x1b9c0f285f30b26 0x9042e384e51022 0x6bc0e381b7085a 0x237401f823f036a) (w 0x85c18e45d98bb2 0x3c41e431d85fa 0x2c007849291c7 0x2272472c539000a))) (q (q (w 0x21bc0da85bb0166 0xc0244ec1af11ba 0x21bc44e80ed0d22 0x5e442888dd01ca) (w 0x6bc06780c1036a 0x562348c8dd066a 0x237444e869102c2 0x3040da817910a2)) (q (w 0x22a348c0cf035e 0x19c08080ff10f2 0x40630888c081ff 0x13b418981e705fa) (w 0x8c27381c70806 0x5b409c80ed01ca 0x19b402584e500ce 0x3fc060817910a2))))) (q (q (q (q (w 0x23740da80cf0d22 0x18444484879835e 0x103c0d783fd0602 0x3f4045807709d2) (w 0x1a4403380ff10f2 0x5e442880e501da 0x8c06084f309ce 0x237406781b5035e)) (q (w 0x1a46033879881ff 0x1e66000820f0c85 0x237c47086910be5 0x182243cc83f0096) (w 0x3b4316883b0f5e 0xc04343807102d2 0x1904372820f0f32 0x139443c804b0002))) (q (q (w 0x33c0da81b70b8e 0x6bc275833911ba 0x20dc1af8852836f 0x1c40b4816b0166) (w 0xce446e81b50302 0xcd4080840e8673 0x87c19c84e703ce 0x23740e38403036e)) (q (w 0x13cc0d784ed035e 0x17aa07fc0ff035e 0x40600385ad0e6e 0x13b20dbc3c906d1) (w 0x6bc20383f50d46 0x3fc2ec80cf0226 0x121c033809a81ff 0x219c0a1817902da)))) (q (q (q (w 0x47c08e8851036a 0x33c46e80ff09de 0x71c1d14339835e 0x6d42c984e703ce) (w 0x22a1afc1af09da 0x19a4272835f00c6 0x164c07f84ef11ba 0x13921afc1af036a)) (q (w 0x1024201820f0dee 0x6d42c984e7038e 0x6bc276808b00c6 0x6d41af808b11c2) (w 0xd7e0d788cd11ba 0x6bc07f824b09dd 0x121e01181688747 0x139c45186110e05))) (q (q (w 0x81c09784e9090e 0x1b9c343883d11c2 0x6d41fe84e50746 0x13bc08f811d10a2) (w 0x233406788dd01fe 0xe8e1af8077035e 0xad60e384030569 0x79c15a86ff09e1)) (q (w 0x6d444b84e709d2 0xe8c10f81af09da 0x6d437982608b8f 0x79c15a426191ba) (w 0xad441b84e6856b 0x13a437f84f104c2 0x171c00480330222 0xd7c0d784ed11ba))))))) (q (q (q (q (q (q (w 0xe8c3ac83a3043e 0x6d40e384090806 0x5b20e3c1af09da 0x21bc07e8067025e) (w 0x47442881b5038e 0x237407f84ef023e 0xce2067c1af019e 0x33c00080070166)) (q (w 0x13ba067c8dd036a 0x33c19880ff035e 0xab420040cf91ba 0x3fe1e5819281fb) (w 0x1f420d7c1370705 0x166a0dac31706c6 0x3c04a41c78522 0x98616480050016))) (q (q (w 0x144a15ac12d0c11 0x14b219cc43d0482 0x1e9a1afc47b055a 0x7fc3f2438384de) (w 0xcd441143a385ca 0x1e6a2cdc3cd01b6 0x171e0e781cb03a6 0x3fa2ecc3130605)) (q (w 0x740b440ff826e 0x5a2308c1370e32 0x190600e80b1056a 0xbf2334c3c707c9) (w 0xd8c33446a3879a 0x17ac0fc868286c7 0x23522f5c289051a 0x2cc08840198032)))) (q (q (q (w 0x64402881688d07 0x3b417e46f3826a 0x1ac0b446f7863a 0xa943ab83d48eb3) (w 0xebc25483b28eaf 0x5e40bd82608f37 0xe04133871c8fcb 0x69c0ca44a98952)) (q (w 0x1fc4180483b878e 0xec22d84230232 0x102422b82390172 0xccc3438447080a) (w 0xa5c11887e3043a 0x113c22b868f0d76 0x17aa08cc39b0576 0x85434d820f1092))) (q (q (w 0x201422342bb88ae 0x211c22582bb0d0e 0x108c22683330aea 0x1aec0158299106a) (w 0x1dcc221439b879e 0xa2412d845d089a 0x8e40208849088a 0x1aec2ba84550056)) (q (w 0x1dce1cd845f0232 0x83c15d88490d25 0x1aec01585750ee6 0xccc1cd845f0232) (w 0x5bc2ed86528233 0x1a4c03884490d66 0x87c19b86b50fba 0xaee35d8297089a))))) (q (q (q (q (w 0xaec11d80870515 0x11842de81e9052e 0x113c22b86bb0232 0x212208cc68f057e) (w 0x111215dc27300de 0x2421cdc06700da 0x122a3b9c00f000a 0x1434007800b000a)) (q (w 0x61606781848fc7 0x195a382c70507a1 0xeba32bc32d078a 0xefc31a47f186e2) (w 0xe5c056865a8c6b 0xf4289465b8372 0x21261cb853e900b 0x21be056839705a9))) (q (q (w 0x55e095839302ad 0x60a358c00f0d61 0x3544444183819e 0x225e06a80fe9113) (w 0xeb244ec06711bd 0x13ba451c2cf0596 0x151a339c6730aa2 0xe12460c41b0832)) (q (w 0xe160e781cd03aa 0x8921b4c13706d1 0x1a7a466c1e7064e 0x1054273469f8146) (w 0x11c40d183d711ab 0xaac3c383070776 0x8bc0f181f9111e 0x208a1ebc51b09f2)))) (q (q (q (w 0x1864205451b81b6 0x237632f85248c33 0x432473c3970a39 0x44c32f48e98086) (w 0x23ae06781be8cbf 0x102a476c1a1082a 0x23c61dd88ef819e 0x13e40f981d907ad)) (q (w 0x1a5412e43d78496 0x5cc476469586d6 0x23d61e488b091e7 0x23b447bc17108a5) (w 0x23e626984bd09ce 0x18d244dc2dd1135 0xdc41f34635819e 0x4ac0c148fb8786))) (q (q (w 0x186634c861891fb 0x23e647c83730a49 0x12f247fc1150865 0x2b442d48e791ce) (w 0x240e1bc86549203 0x2416184832d069d 0x11c2483c19d0305 0x33c0dd4909833e)) (q (w 0x23dc48484a511fe 0x23e425e84d309ce 0x1c1e18787068377 0xd3c1a883190f49) (w 0xd4606787808633 0x1e060a5814907c9 0x16923d2c3870a41 0x23fc0e045a582ee)))))) (q (q (q (w 0x134c0d080cf082a 0xf5a47bc52509ce 0x92c38a834f05e2 0x33c19d861909f2) (w 0x189429284150776 0x1bfc46e81130a3a 0x15b21ebc4d309ce 0x10541dd80cf0c4a)) (q (w 0x1bfc1eb851f0a3a 0xf5e27384d30a4a 0x33c3cc876710f1 0x139c29281a1082a) (w 0x6ec1eb86990096 0x23dc25243d789a6 0x78a1ebc7cb07ae 0x2bc394461985c2))) (q (q (w 0x1f2e19683d68ecf 0x147c20d89090b65 0x134e27384d30f96 0x134c19a88ff0949) (w 0x22d21ebc3d709ce 0xedc29644d3807a 0xe2c1c8854a8b67 0x66c07381ac8f97)) (q (w 0xee43ab4879832a 0x16ce1dc85b28eaf 0x23762a683bd0a61 0x237247bc0490221) (w 0xca428745b38b66 0x14ca47cc32b11bb 0x130a47fc50d064e 0x484c399072a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,80273610948624),(12,101167351849095),(17,14429921343),(19,100065357193279),(21,778327),(47,778304),(58,9335174031210079281335),(70,1342097980676988938),(71,873790146729820294),(72,873792345753075846),(73,873796743799586950),(74,124804368777350),(75,873791246241448070),(76,873793445264703622),(77,873797843311214726),(84,107214464712872),(90,133604085973038),(91,100066833784966),(92,74962293218737005824442568),(98,76171514204269013838307544),(101,1486230763086635018),(103,516155),(107,576496490122706969),(112,837765199746654346),(120,119311374540934),(124,33249260347934903093248014),(126,4612231017210325729309),(127,1094478076094898346),(128,878302542450212950),(140,14831837208),(145,16107577518),(146,1026937277300465858),(158,1139547611231699126),(159,1089971177462849682),(160,1089973376486105234),(163,1103483076057931942),(171,4243030392569445408790),(172,11745411211),(173,6161743979463571816470),(193,549472143847866394),(194,549472143847800858),(196,118210855911559),(199,8781492448434473623694),(215,623997346814237132399331188919),(218,626473226892803397595906343085),(219,134156727763122),(221,117660227911766),(227,36573806464478319221088278),(245,132505044328583),(248,113263121064070),(249,71938982410396519087276226),(250,117661570228358),(254,133055337078985),(257,1017926778034184330),(260,918844286824349742),(262,544987786076618777),(264,113263389532298),(267,1126030763894612138),(276,116010759078035),(278,113813011087535),(279,132505044336838),(280,1026940026482163906),(283,563002184586166301),(291,9187564047075276095689),(292,1121528814205788361),(296,131955691233486),(302,117661972979858),(303,133055135768722),(304,124806650757288),(318,619043166591594869076782170258),(319,14564352151),(320,9187577558973133029576),(321,4464621031976145002543),(323,1071986468854513851),(330,9187505488733838868674),(346,8412557571359201657000),(349,118207634554904),(355,15235342451),(363,8375353294700218466342),(370,131957033337000),(371,833266548525547670),(377,7158160953349493571718),(384,130857723052202),(393,1982691),(396,5050916750347700426100897631043757),(397,9335178522163913654445),(398,76171551088753260402933930),(412,1089984367172657233),(413,2048241),(414,75567051303474945685389494),(415,8744333213820420489264),(416,4612194985665400274992),(418,9187577559523492823249),(419,72846562349427417951903886),(422,132507124932784),(424,4722884457306845331515),(427,62266837853094002950226054),(428,6752183951195412414550),(430,828762948696916136),(431,133049296502877),(432,1071953480082833547),(433,626473226892803394847127330996),(436,9224471048768611377335),(441,2072751),(443,139104530301141),(447,136355616522413),(448,1135041812513849524),(449,5111783788315420822728589188989128),(450,1135044561695826115),(461,100615448510488),(464,13893132383),(465,8855509140198896779432),(488,95663820357678),(491,14362820694),(512,563016481593065532),(526,2711851),(527,80273610948710),(528,133055739748507),(531,136355885326525),(535,544971292731129894),(546,80273610948632),(561,80273610948636),(576,1026938926433427591),(577,819735405792378934),(578,837749804301860922),(579,968374537145204799),(580,1089951383434608754),(581,927821796849270862),(582,963869287847886934),(583,80273610948698),(584,1080944184179867760),(585,1116972981198831736),(586,7896143326083057836171),(587,76473708765682323615711426),(588,1135006073687965820),(589,1139547609419415733),(596,9298262528113656627335),(617,33248374917726315626184721),(638,9187577559523627040977),(653,75566645249895103519391919),(680,11677868081),(681,13825351791),(682,508963937799643153),(683,1071970524325290126),(684,7933059333878284091586),(685,837771247530205330),(686,16107552879),(687,4722659250934043238417),(688,508958989057720337),(689,1094478076094660755),(690,12215238719),(691,4722911454162846089241),(692,4464621029226359283768),(693,6752310067380087865478),(694,38690127764709004070862910),(695,16980533486),(696,137454927315139),(697,4722875446807444717585),(698,8781623074816718921863),(699,71939498950755776856178823),(700,824256600021844102),(701,102816082608270),(702,828762948495392903),(703,837769048171569290),(704,4722875425365827190831),(705,1080925487582650427),(706,12483674175),(707,102266795728959),(708,16644751479),(709,16644489335),(710,136351656640631),(711,102266258858047),(712,8965991420966902775942),(713,118209782169742),(714,824256598411174023),(715,118211392749703),(716,118211527385238),(717,873801694353686703),(718,623997044361407792359927382222),(719,8412683686994054316182),(720,1135040155125456912),(721,1139548161054187691),(722,4612231006213464612889),(723,139104396050640),(724,1085498367919587535),(725,15369617503),(726,963850593868234838),(727,9297816617319285096494),(728,9261233907786281304210),(729,16913416315),(730,138550948356154),(731,138552827412575),(732,1134987379708313724),(733,80273610948672),(734,1139536064882999490),(735,1126032413161791658),(736,1135039056150757441),(737,139105000005818),(738,16778911919),(739,1135039063466205371),(740,9335174030109896622264),(741,136353267253343),(742,117659958763574),(743,15369683039),(744,139105000005852),(745,1117010361103884343),(746,37783285812532993759649854),(747,1071970522580246698),(748,1126032963588931754),(749,1139547611231617208),(750,1126033512875180210),(751,9224214307851964899467),(752,80273946034240),(753,78624410157102),(754,7932924192900087103622),(755,102814740168794),(756,102816082477195),(757,8412710711340798935190),(758,1135025867581948108),(759,68723772203067),(760,129755929600175),(761,113811198787734),(762,133055269232704),(763,2048111),(764,1139547611231699122),(765,16644055165),(766,8412683685344585539734),(767,1139547611231748312),(768,16644055153),(769,117661167575174),(770,16107724911),(771,972895728220422279),(772,1026919683100868776),(773,138542827675707),(774,8892402621749313249456),(775,102261427019837),(776,1094477526137757831),(777,1135002767971557422),(778,783706608773414958),(779,927821796849270879),(780,72846377841457033391915177),(781,563016481593032760),(782,1071959527463968907),(783,972895731307430035),(784,95668787273862),(785,74962293218737005824180392),(786,133055269232743),(787,9224218816401341063338),(788,16711983288),(789,102816686727315),(790,1135039063399211180),(791,4722929492202801815581),(792,562985691710423069),(793,427877702486581265),(794,517946946456313882),(795,12483518599),(796,101716705263788),(797,1089987672217673902),(798,1126002723596443802),(799,33247858395380902785064974),(800,68915671629080378624761991),(801,8781614063219014484102),(802,6604465837232600956950),(803,8781587041617827709063),(804,1085492868750647490),(805,589312355476981717459817447484),(806,626473226745130303683765452856),(807,596759038729620380975490383928),(808,6899906536318566621334),(809,136343804387383),(810,8892357580805304344770),(811,139104396001450),(812,1121523863249158325),(813,4243215040154167599151),(814,139104395952309),(815,97315168198715),(816,33249260347934903160397838),(817,1071960626908471438),(818,1071952929991499918),(819,626472622208519147851827871956),(820,1139544861982556347),(821,851250702679785520),(822,1071952930192801934),(823,132505916866767),(824,131953072807985),(825,131953072676911),(826,4464621029226829250616),(827,9298280542513307254996),(828,102816753819802),(829,1116927895785627673),(830,1121521666105114818),(831,589315982734204546948254580878),(832,8412670174545636294850),(833,8781474434036232470663),(834,8412692696942088118466),(835,114363102478511),(836,626472622171621151705392586952),(837,4243165518152533008410),(838,113261912252470),(839,13825204248),(840,101167351947411),(841,118211393167510),(842,9224466535823403532434),(843,1094477526070509718),(844,14362984543),(845,1026942225236975816),(846,1085485721589465289),(847,16644513965),(848,1139547611231781052),(849,1071986468854390954),(850,136905573728361),(851,1094477526070411403),(852,1094477526070542490),(853,9039481125597648486460),(854,9335137994166119268546),(855,113261375381550),(856,8929251051358054056050),(857,52231164854320),(858,1076455973688188977),(859,837768498281513018),(860,8412526040113757700186),(861,14362075160),(862,1139547611030290645),(863,55012618834602977764950150),(864,76473782525637019884339388),(865,576496490391142429),(866,67624327675960),(867,1121530462063894697),(868,136905573990569),(869,131949650640955),(870,124806851911818),(871,1094498968359362743),(872,9224444019475339657420),(873,38690090857708407898202174),(874,36876480672772091640733722),(875,136903627784342),(876,544971293200973880),(877,36876591438814822623879230),(878,76473782579687914745856205),(879,1126034609567867050),(880,16309403835),(881,936862534161784971),(882,932341341543014542),(883,1071971074416271499),(884,38690127764698557099524143),(885,9335178532060927746253),(886,9224471048769685119159),(887,4464621029226359300121),(888,1139548161054744764),(889,6936818046012461760659),(890,824256049930616982),(891,76171551088753260402974890),(892,9039481125597178724412),(893,118761685827719),(894,9335174027911947329752),(895,1990894),(896,1990863),(897,2048207),(898,102266259095598),(899,76473561196233333096906946),(900,16779157731),(901,4243215057748501389391),(902,38690238445171796456726590),(903,136903963369680),(904,1080982672120635598),(905,118211594018951),(906,963884683359789250),(907,1094473127419191359),(908,1094477526137757862),(909,4612095880082298912797),(910,118761685926023),(911,15906570445),(912,950360688727310483),(913,1139543762806620361),(914,1071971074416656519),(915,972895730502123655),(916,8929061902373466046630),(917,118761685950611),(918,9187446938089788342466),(919,7969961829224957935810),(920,1990897),(921,9187577558973133021384),(922,9335178504020361101482),(923,100615448510550),(924,68916704768357243050016915),(925,544971293200973849),(926,534855082416361340200658010191),(927,9224471048769685340372),(928,1139547611231781084),(929,4722929468561355571229),(930,76471531802160004332847150),(931,8412679184493938540738),(932,544999334170386520),(933,35667370430758769427931215),(934,9150670557827808493768),(935,968369587530244159),(936,7932942225440269975638),(937,623997044361407790157951041703),(938,810743601982406719),(939,41543303934557652608089443189505097754),(940,968375087236792467),(941,100615380738099),(942,626473226449982394656121929784),(943,7969961822627082592394),(944,9224444023323630477517),(945,16779190479),(946,1071971074416165003),(947,73146875104243433854066857),(948,3468402267056396263453),(949,71939498793112749145948328),(950,972895730904776839),(951,137454927257806),(952,6604483882421530288210),(953,68915929865476964667949194),(954,824254399454986286),(955,1089989871509602502),(956,9187577545778120958135),(957,62126769504303),(958,71938244396500788295458962),(959,833236304170303536),(960,1139548160517415093),(961,75264524678133266622603473),(962,75566645394017988109516938),(963,1085498367919333575),(964,1085498367919333552),(965,1089975025887764626),(966,619043166554678859631886024850),(967,75566792792319196128297106),(968,68916704772860842610278535),(969,1139543211306008777),(970,139104395927753),(971,626471110903657152431429091516),(972,1071974372951048331),(973,9298280542513306992820),(974,1126003273486409882),(975,8855220852088854003768),(976,9298280542513911234761),(977,73146875099735434166681735),(978,1089988765688979542),(979,623997044361407790160098787528),(980,517963990832963654),(981,564567459035628940641703624898),(982,1121515068766748853),(983,1139547610493149365),(984,139102986395821),(985,75566792796825545340256426),(986,842273746773524627),(987,1121529912375042229),(988,1121523865061089449),(989,1139547611097399465),(990,97318457401512),(991,12214648895),(992,136903627743435),(993,1103514961828012178),(994,7637771797866612899974),(995,9335137996365880787138),(996,1949883),(997,136355683164247),(998,9224466514930870706330),(999,9224493566766748229813),(1000,9335178535360469106861),(1001,38690127728674708889518135),(1002,2072687),(1003,9039931532844889342146),(1004,9224218816399394660499),(1005,9224218816400803971211),(1006,1089989871509561545),(1007,8781587041621250498699),(1008,517963990832963606),(1009,927840490828922958),(1010,1121521114201645228),(1011,1094493471136735379),(1012,1094493471136465043),(1013,133055471313042),(1014,132502896615566),(1015,8966090515553747280019),(1016,1139547611231748280),(1017,9150404751430072582169),(1018,1126002723126632602),(1019,873792346357121158),(1020,1126002723126460555),(1021,4722875425365827223599),(1022,1126002723327918234),(1023,113261912383542),(1024,1126003273486385291),(1025,1126003273486426266),(1026,8929151935873978343439),(1027,139104396050608),(1028,508942495712141337),(1029,8781546491630270398599),(1030,1139540462862303419),(1031,139104597450972),(1032,1071971074416623791),(1033,968389380350886038),(1034,842269347720315015),(1035,9224444017824461447343),(1036,128106460790951),(1037,1126003273486385299),(1038,8892402629995650326701),(1039,614091106047857519068523897032),(1040,38690090848676467483992089),(1041,619041957887140688030858600618),(1042,4722659250934311739417),(1043,3505174140419878133785),(1044,138551150141612),(1045,138551150141617),(1046,8929192521607073153170),(1047,8929192519404828639367),(1048,873796744135131270),(1049,75566829861463123251609746),(1050,16913244361),(1051,968389382431228038),(1052,75566792792319196463841419),(1053,1139513522210095258),(1054,71938244391981243870298246),(1055,13893132463),(1056,70427825131357038657519750),(1057,2072817),(1058,4722659249284171669521),(1059,1695931),(1060,133048893849655),(1061,73146875099734884410867846),(1062,1126032413161808045),(1063,2072783),(1064,98967590600768),(1065,1121530463741477031),(1066,35667370430758767548620847),(1067,72846562344928217042329750),(1068,128107534688406),(1069,33248374904215516744040465),(1070,1121530462130905270),(1071,73146875099734884410867855),(1072,34156212980577554080808974),(1073,968374537145409671),(1074,824243403734728790),(1075,873799495061913738),(1076,4612230989720588845085),(1077,16309207135),(1078,4722659250934311673873),(1079,4058752127206894788655),(1080,1085464278964977830),(1081,6899870505321450553478),(1082,118207835955342),(1083,873797845257437327),(1084,9298285015872874889370),(1085,4612235521359776063548),(1086,102814740168768),(1087,4722875446807511826479),(1088,117653046353984),(1089,1126002723596443818),(1090,1071958427885191337),(1091,626473226671194738295756398762),(1092,9335178532060927582381),(1093,9335178532060927484077),(1094,75566645218362758362513550),(1095,8892357585203820658882),(1096,7489927583114235363354),(1097,113263121064083),(1098,837752003862053002),(1099,1094478076094898349),(1100,75264598433583814246269132),(1101,616566986126428274670049968304),(1102,7158165463547801428106),(1103,12483739711),(1104,8818512056613516525702),(1105,16711983320),(1106,8781483445084180832426),(1107,8966086007002491936902),(1108,73147982048515389539287187),(1109,73147982048515389874880712),(1110,8929192497414596083847),(1111,842269348794163334),(1112,2048175),(1113,968374534997622918),(1114,4058576456583313965070),(1115,9150242661980829327447),(1116,7158165463545855164550),(1117,6457112607209724887118),(1118,619028659481759488027248484486),(1119,16779190447),(1120,136355549028417),(1121,4612235521359776063517),(1122,9224444023323630354636),(1123,1121529362552316105),(1124,623977999351971760929585446941),(1125,102264648876167),(1126,3800452665383265624078),(1127,73146875086226835918618791),(1128,1135020364117237831),(1129,7969961827025531617414),(1130,117656402239574),(1131,71938244396500787288752267),(1132,75566645439067178522755244),(1133,139104597409980),(1134,113257147383855),(1135,7158165463547801387146),(1136,71938244428025984411877514),(1137,39549157744366023161490262293113553030),(1138,1116991675178483832),(1139,117659958960214),(1140,8781582520977380950155),(1141,576496490458341432),(1142,68723839295544),(1143,4722915986902753198139),(1144,4722929497701635309627),(1145,563016478237351991),(1146,1990831),(1147,8781582520427289559175),(1148,13825335343),(1149,1139547611231649980),(1150,4501523500931586908186),(1151,15369617519),(1152,272377941397503554241853513745),(1153,626472924550663518751311913154),(1154,139104395854000),(1155,851247403742150682),(1156,12214788183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba620586e911b9 0x112246ec1710d89 0x11323f9c6530fe6 0x111a329c6530cf6) (w 0x1dca33dc44d0366 0x1cfa3b9c0a90016 0x32431f490b86e2 0xa1c0e586808c7f)) (q (w 0x198619486608d03 0x1ac2486c1730b01 0x45426946b18a6e 0xcac192851089a7) (w 0x139401e842c921f 0x18540d985ba9223 0x12bc38584aa9227 0x152248ac4a70946))) (q (q (w 0x215248bc479034a 0xeec298485583ce 0x246e04a86949233 0x245a48ec2b506b9) (w 0x20ea48fc1bf0b02 0x2462490c00b056a 0x40f849198782 0x24960d488969247)) (q (w 0x2432493c19f0849 0x2b4217490d8832 0x1f2c3d28522885f 0x34008841e8f4b) (w 0x15241dc852a8f97 0x12ec0b985149253 0x239e48488e69257 0x189428e83910a7d)))) (q (q (q (w 0x24260d981c08c4b 0x1242496c07d011d 0x24be0058005001e 0x13a2498c21507d1) (w 0x3943b94933877a 0xe3c26149358186 0x212426349378726 0x162c2054849926e)) (q (w 0x24ee30486949273 0x15322dac9190b69 0x13721ddc3bf0776 0xeee1dd84e1076e) (w 0x246622083b90869 0x24f61de83c109b9 0x24f426a83bf0a59 0x13141c68546927b))) (q (q (w 0x11241cb8458927f 0x11541de845c9283 0x12fc1e084b49287 0x3c130893a928b) (w 0x1ae600786b89277 0x14f2497c535125d 0x149c35c494783ce 0x126e0bc849a8d73)) (q (w 0x17e24a4c38b0919 0xc2446c494b8c12 0xe2426f494d865a 0xe2429f494f89b2) (w 0xe3c2a54951870e 0x151a4a8c9510a82 0x25562a28953870e 0x255e287838f0a25))))) (q (q (q (q (w 0x256626883c10a15 0x1ca2365c6cb09b5 0x14921aec35d119e 0xe2429948cf876e) (w 0x2576000807e92b7 0xc00080471129 0x2016402843c912b 0x121a4afc32d0f91)) (q (w 0xf2c1b4448780e2 0x19ce079867286d3 0x40238dc0cf0e35 0x9cc3a84101801a) (w 0x1bb61e586ec8ea3 0x23323e7c3cb0f9d 0xcdc47b48cd8572 0x1c560e9871491ef))) (q (q (w 0x157a3ccc3330f31 0xf144a6455f8366 0xd361a68622929b 0x6d20d7c3cb035d) (w 0x98c38841b58146 0xd8e1e383628c47 0x1982388c1d91135 0xcac26946618372)) (q (w 0x2156193885489a7 0x6f244dc1b91219 0x29418c490d8366 0x1d4e31487528633) (w 0x2042080c0110201 0x33c0ab4811866e 0x7460e8871082af 0xa02388c39510a9)))) (q (q (q (w 0x1b417946ab8d56 0x2156020809285e7 0x1d424b0c07d0d4d 0x22b60388085115a) (w 0x1c4e389801b1059 0x10d2416c94911c9 0xd924a4c42b0782 0xccc1084963839a)) (q (w 0x3f24b2c5d905fa 0xab423449678346 0x79c294496989aa 0x23324b5c2790fc2) (w 0x3bc18e496d8482 0x11dc03c852892df 0x25ce09a809292e3 0x154c29e83270a21))) (q (q (w 0x208a4bac40b0aa7 0xcd41e680db0b8e 0x25de1b784608b8f 0x1e624bcc3270a2d) (w 0xedc2a4497b8086 0x2cc01f875092fb 0x8c09a816b11be 0x9cc0808071090e)) (q (w 0x25fe19a87c891bf 0xcd418080fb0471 0x1d9e04f876681f7 0x14a24bcc9790a85) (w 0x13624c0c4d90782 0x1d624c1c4db0642 0x3343b94985826a 0x151c1908540930f)))))) (q (q (q (q (q (w 0xc76048831c9313 0x1ed24c5c1770ef5 0x15ac34b498d80ce 0x1ac2bc498f826e) (w 0x3b43164991826a 0x10c08683010472 0x18b619a80dd041e 0x264e31585e90921)) (q (w 0x265627781b30959 0x15ae09a856b0f69 0xf1c0cb81a91241 0x266641f883c932f) (w 0x24864cb80d31241 0x65c0ca81350121 0x144c1de850a932f 0x1f403d84629337))) (q (q (w 0x12141e0848e933b 0x26861e084e8933f 0x66a4d1c3370479 0x13324d2c0db026a) (w 0xcd437049a19342 0x26a62cc81f0934f 0x164a4d5c6a912a1 0x19c2f949ad807e)) (q (w 0x137c1e0852e935f 0x1ec03e84929363 0x26d60f385129367 0x97c0ec826311a5) (w 0xde01b87de84c7 0x1f8413c89b50a7d 0x98e13188368fbf 0x78a469c5e10b25)))) (q (q (q (w 0x39c0da46898d12 0x26d61e2894d0cae 0xcc408f80af0215 0x26e642184f4936f) (w 0x25324ddc8430b69 0x265a4dec65701ce 0xc9c26847db8fb6 0x16c39049bf89b2)) (q (w 0x2706114884a8e43 0x8424e1c88109c9 0x16d4477422b8456 0x6fc3ad818291df) (w 0x1a6442383d68307 0x13f4399475b8056 0x6343878267081e 0x1a5c0b6842104be))) (q (q (w 0x228c01081ed0c6e 0x1cc14c82890516 0x219227ec0030eb6 0x13f40008699008e) (w 0x6c43249c58056 0x271403982990516 0x13f600084fd0056 0x112a422c3f31089)) (q (w 0x11f2432c4df041a 0x110a4e2c3f30d86 0x27141068423108a 0x834223484590ca) (w 0x211633888450962 0x261a0d7c1af0c21 0x219608781110182 0x1c19981250e49))))) (q (q (q (q (w 0x261e16d85548e4b 0x5b24e2c6710d65 0x95c3c8418d831a 0x1c118871d0516) (w 0x1d6c31b85928e3b 0x14a415b850e8f23 0x20be001882e938f 0x1c92389c0030e25)) (q (w 0x1c1a392c1dd0416 0xadc288470783ae 0x262c34749c98a56 0x2d402f84fd0b96) (w 0x1c7439289c903ae 0x1e4227ec75b00e6 0x13f405980450d2e 0x1e4227ec75b00e6))) (q (q (w 0x1bb419988d9008a 0xb3c05282cd0b56 0x13f61e484fd0592 0x80c43386710efd) (w 0x164c3c888ad00be 0x13f4189882f0e26 0xc000840907e6 0x13f63ad8073000e)) (q (w 0x13f238ec2b70869 0x1c4c3c847258e62 0x1cc27e895f0e4a 0x232423444fd8eb6) (w 0x12c4cc472587f6 0x3640cd475b866e 0x1c94305887a8eff 0x1e46018823a8e4b)))) (q (q (q (w 0xb0a417c07110d5 0x95c2cf487b8b7a 0xdaa464c243024a 0x10aa46cc13904b6) (w 0x249e0df8561124e 0x172c34781770ce9 0x27244e3828f0532 0x2666380805f10d6)) (q (w 0xa5c2e5898b0169 0x159c2e549c78532 0x7c40eb88591132 0x1a3c33889c70516) (w 0x272420483f311ea 0x20bc435883704ae 0x2266380805f09fa 0x16640f889990515))) (q (q (w 0x13f4417886b1132 0x1ce42cf482f8e02 0x8a239cc6930022 0x26a4145486b8b8a) (w 0x9601282049133 0x1c924ccc2991145 0xa5c3ee472587f6 0x1af4092887a9353)) (q (w 0x7340e48284938f 0x25c0bf88b89397 0x67448448b98136 0x1e660208798939b) (w 0xf5c03d89af0ad5 0x1e6439b84fd0b5a 0x15c2c949cf8056 0x171414685790466))))))) (q (q (q (q (q (q (w 0x1c427e886b081e 0x26bc4c888448467 0x21164e7805f09fa 0xb0408682f90471) (w 0x12c057869f024e 0x1a44144857902da 0x1034422805900ae 0x1c427e85e50466)) (q (w 0x99c3d34233939e 0x228c14489c70502 0x40403882330532 0x20bc4e789a90056) (w 0x49c07683008467 0x1b9419b877d0bcb 0x1d4401a80331096 0x8cc00480410b26))) (q (q (w 0x13f44e780710202 0x249a119c02b105e 0xf1c348c40907e6 0x167442c87a68efb) (w 0x644348459d8532 0x1df42ce817f0292 0x2bc081805f081e 0x5b40b78593020e)) (q (w 0x16c114872100b2 0x1c441b826304b2 0x8cc2d586991392 0x1c92083c4fd105e) (w 0xb341a5423386de 0xc2c05c459d8596 0x167414c86918462 0x1c4349824b065e)))) (q (q (q (w 0x41c4e782730202 0x15e411488548e43 0xa2434d86870472 0x1a4c2ce87210cde) (w 0x273c13980710202 0x41c27e824b065e 0x1352392c6990e43 0x41a3bec4d1056e)) (q (w 0xadc28b482f865a 0x20bc34848458a62 0x9cc080870f0b56 0x1c9408382c3052e) (w 0xf7442b46918e42 0x20d40f848558b7a 0x207c11848578516 0x215442b8299052e))) (q (q (w 0x16ac348882f081e 0x41c27e80710202 0x1a4639282730e42 0x40414585ab0461) (w 0x93c12681f100e2 0x1c8439282730d22 0x1d92083c4fd020e 0x1c7421844fd8082)) (q (w 0x4dc03e85de8863 0xadc23945df8ea2 0x72c34242b788de 0x1a4618582308d0b) (w 0x1a1411780b90392 0x1c76199866f052e 0xa5c29c850503c5 0x1ad40e147218532))))) (q (q (q (q (w 0x1c9614c89ca8d6b 0x3821c1c3830501 0x87414382ff006e 0xe040f180a3042a) (w 0x150a070c33304de 0x1b623b2c47710d2 0x19d402f8409122e 0x10244348844905f)) (q (w 0x34008861690ab 0x199c3274857800e 0x199e02f8409062a 0x199c434c5611391) (w 0x172c02f829310aa 0x1a343298431056e 0x16ac42b8231020e 0x102431888448ccf))) (q (q (w 0x21ae15b805f10ab 0x21ac1e183150eb9 0x199c434805f0812 0x10c432988570462) (w 0x17c34685ab0b96 0x1a443274667820e 0x1a46204832d0b3a 0x1024348882f0ec9)) (q (w 0x1a32348c05f051e 0x8dc15b475d820e 0x215c2de886a8ecb 0x4642e581750b56) (w 0x1fca333c6670eba 0x1d923aec05f020e 0x172c083868d02e6 0x215c43d884500be)))) (q (q (q (w 0x199e34c85ab0cce 0x41c20487f30c61 0x1314217853c8ecb 0x153c3b2847c905f) (w 0x1fa603487e890d7 0x10fe21f86330961 0x1ada48bc7010ccd 0x25c2318847104e)) (q (w 0xa2403484830136 0x13f41d081070aea 0xb0c08c805f0666 0x7bc17a87c4812f) (w 0x41c02588110d0e 0x1104461842485eb 0x8221fdc3fb0b42 0x207c3a682f50abe))) (q (q (w 0x21ec1fd833307e6 0x41c3f986670742 0x245c02f82c30556 0x171417c87c48413) (w 0xbd6083804b0d0e 0x25c14480690131 0xccc2ba84fd0742 0x15d417a879e812f)) (q (w 0x17c199840907e6 0x41c02f87f30412 0x17c43d886b0cce 0x24ba104c6670742) (w 0x2942ce84370ac2 0x1fcc10480a70142 0x199c199810700be 0xa4c24b86908413)))))) (q (q (q (q (q (w 0x1fcc33383a1122e 0x41c3f9843f020e 0x17c33386850d0e 0x5d433a853287f7) (w 0x13042ce8457125e 0x29c05080a50a72 0x41c104828f07f6 0x1ce20bac6670666)) (q (w 0x26418e420980d2 0x21ec3b28524863b 0xac2e7847109f2 0x186a1fdc05f02ea) (w 0xfec14785230ba6 0x245c29081070b9a 0x193221bc1750056 0x6ec1e382a104d6))) (q (q (w 0x16f42e9805f0812 0x13e42e784370b6e 0xac1f981070b9a 0x21a20bac3fb02ea) (w 0xf0c1ee87770f0e 0x10c434c829703b2 0xfee31986ae8543 0xb0c41a82a1081d)) (q (w 0x5d414b875d00be 0xcc41fd42a18d32 0xa8421883fb90d2 0x1a4a150c75d00be) (w 0xa840f4823b010e 0x211c0dd417582ea 0xac08381750477 0xfcc35a41758542)))) (q (q (q (w 0xa8419b821f0812 0x41c0ba805f0fe6 0xa8604a831c82eb 0x70a18ec82f0959) (w 0x69441244378fe6 0xadc34788450d1a 0x17c083840907e6 0x12f415c84ba887f)) (q (w 0xae42294561820e 0x1c0421f42b988a2 0x16de0f786fa8b43 0x29c050817d0c51) (w 0xcf438483e48b9f 0xdc408382bd10ba 0x67441245d38786 0x1c3c47d85610572))) (q (q (w 0x17c20483f30ba6 0x8d215cc5a102ea 0x16f40fd833305da 0x217419e83e5039e) (w 0x41c2e782bd075a 0x16841e1817506e2 0xac11d42358572 0xae411a870f020e)) (q (w 0x215415b423582ea 0x464083868d02e2 0xfec207423b80be 0x1ddc0fd83ad07b6) (w 0x5c411d82af0b7a 0x215c218868d0d32 0xaf402f81070b56 0x155426d41198232))))) (q (q (q (q (w 0x5d211dc42b09a2 0x1a6208cc2350232 0x4660ba81190e1e 0x5f4423857f05fd) (w 0x38415983b10e3e 0x25c17a869b04ca 0xcbc16f831309fa 0x231c43d80c50b6e)) (q (w 0x41c2e781190742 0xe0c15e823502ea 0x8d41d088c710f6 0x5d42e782bd0232) (w 0x211c08c4097820e 0x41c01580970376 0xac11b8470812f 0x1aec08385cd02e2))) (q (q (w 0x17c0ba80970e1e 0x17143b1879e81c3 0x17340b8840907e6 0x38429283c7020e) (w 0x41c01586bb0376 0x25c387811900be 0x209c3be409782ea 0x1a4037861681c3)) (q (w 0x217447d41198d32 0x1f4248417586e2 0x3643e2423580f6 0x7de0fb8284846f) (w 0xae629a850103c5 0x73c0e680111065 0x176406f811885eb 0x97c109821b0512)))) (q (q (q (w 0x215c2d583cd03c6 0x46604b869903fa 0x8ca10dc19d1219 0x124c2dc8463055a) (w 0x2712119c48f0912 0x25c21f824b0c5a 0x8cc083805f0fe6 0x115a119c05f0b42)) (q (w 0x14e429d84d70b4a 0x17c2db82330412 0x25c21f82430582 0x8ce083802b0376) (w 0x111219ec0470115 0x12142418463104e 0xd0426243a1820e 0x8fc08384050996))) (q (q (w 0xd0422d43f3812e 0xb641f9817108c2 0x19c4359816f0766 0x82402f83a10c5a) (w 0x8cc14c85b71146 0x41c202802b0376 0x10fc1258243047e 0x211c21f402b812e)) (q (w 0x8342e5402b8056 0xcb419a81750ce2 0x1a3c01581070ade 0x17c04b82c1057e) (w 0x17c07082b68413 0x46202fc1070d1a 0x210c0fe82511152 0x25c16086990056)))))))) (q (q (q (q (q (q (q (w 0x38618488c4812f 0x1a3c104809700bd 0x25e02d819a80bf 0xae02f884f0055) (w 0x194c25b405f8816 0x46640c875e820f 0x82600d80170515 0x83620884130a8d)) (q (w 0x8ce25b839709d9 0x164c145820903e1 0x1bc41842b780e2 0xe8616486d08683) (w 0x23ba1f9c65f069d 0x86430643fb8302 0x139419384ec880b 0x142c19385288813))) (q (q (w 0x86410e874c8817 0x10461cb84be8433 0x7c2218c2df0f71 0xa2c41a82b712ba) (w 0xe2427641f180e2 0x8341fd443f89e6 0x7c2106c02b0e62 0x154c106858b0fce)) (q (w 0x25d2106c7310302 0x1cc40c085b5019e 0xe5c25d43fb8056 0x20d435544718a1e) (w 0x1cc40c085b50556 0x8ca106c20d1146 0x1fa40f8820d0342 0x156a106c3fb0302)))) (q (q (q (w 0x46c21c423380a6 0xa06451828087f7 0x10e6209841509dd 0x1312106c731041a) (w 0x132a2adc53d072e 0x33c3f481f10fa6 0x145c19181810b6a 0x13d42a185490836)) (q (w 0xaf40158731041a 0x15861c4853c841b 0x1982009c03d0025 0x1044294457f807a) (w 0x16861c4847c8823 0x60c2d2c60f033e 0x16ae2c58181019e 0x1452152c02b0549))) (q (q (w 0x13a22e2c4e50832 0x13ba2e5c52f0832 0xa2a2e6c6011182 0xadc038807f1246) (w 0x15862b085468ba7 0xf2445886e90e09 0xac1e08181019e 0x180442185cc8c03)) (q (w 0xf042d54601841a 0x16844b845ab87de 0x10fc03885ab00f2 0x6042d245a18b16) (w 0x16862d086008b4b 0x16ae184832d0f11 0x14ac382882108a9 0x33c1e488431162))))) (q (q (q (q (w 0x1806015820d0302 0x1802306c19f11d5 0x168429784e90b96 0x172e19686888b43) (w 0x1c9a300c95b0a71 0xba43c0461780e6 0x1c409e817d0ade 0x228c2de861b90b2)) (q (w 0x176c1b886c9075a 0x168610685a10792 0xe843cb879303c5 0x16f2319c309065a) (w 0x170e2e1864d852e 0x8342d081810792 0x160e2c184ee841b 0xbd21c2c7250709))) (q (q (w 0x9cc0c0820d0202 0x106427a420d8792 0x24e22d0c5fb0a9e 0x8c43d545fb8aca) (w 0xf24196876f0432 0x1c1444d84b48cbf 0x8341e488b103e2 0xaf4397825b0056)) (q (w 0x199e10684cd106a 0x136a2acc2650ab1 0x197c10684df0cce 0x154c2fd4667906a) (w 0x181c4c745fb8056 0x17ec303c0710d2e 0x87410a85f10b42 0x118215ec2bd0566)))) (q (q (q (w 0x13d408b83fd0ace 0xaf41dc89290a9e 0x17c405a865f0b42 0xacc10e82150cce) (w 0x1fea15ec8350ab2 0x17c405a85678366 0x14ac159821d042a 0x13a40d2865f0ab2)) (q (w 0xaf429884d508e6 0xaf641a820d0b42 0x14c6298841509d1 0x1524265880908c1) (w 0x177c1ac45fb89ea 0x14422efc27300e2 0x154c27284710db6 0x15fc25b46678056))) (q (q (w 0x3e233ac42d09da 0x119c23b8425007a 0x154c33386750e86 0x7c2212c4390ce6) (w 0x1d0c27441f18c0e 0x10e421283b908e6 0x7c42b285fb0ce6 0xcd40648835016a)) (q (w 0xa041ad82fb0606 0x1a6c159821d0e62 0x228c396855904b6 0xf2441a82bd0532) (w 0x7c601582a2816b 0x13d20a9c1530385 0x24210ec4390b82 0x674411428181b2)))))) (q (q (q (q (q (w 0x1ba2151c1bf0226 0x160426d42bd8056 0x5cc45887051086 0x133425a84df0832) (w 0xeb21adc02b113e 0x10962ed86c70c36 0x19342de835b06e2 0xf2410680b509ae)) (q (w 0x1f1c170826086b7 0x23141d081a70352 0xc24196865f0c66 0x2d415782b10792) (w 0x24ac3bd851085c3 0x240421d43a189ca 0x194c3cf44398a7a 0xd6c17083730b9a))) (q (q (w 0x19cc42d4473816a 0x13b405685c1885a 0xf441d0855308e6 0x2d41ad82e106e6) (w 0x45c21b43a18056 0x17341d084b7098a 0xd6c170837307a2 0xdcc2b2802b016a)) (q (w 0xa8c0e142e1816a 0xd6e130894a8547 0xf2414c84250b79 0xb8409e82c906e2) (w 0xb7c1a542e1816a 0x185c3fb43a1865a 0x16f432687cd01fe 0x236437682cf084e)))) (q (q (q (w 0x1f3401980fe884b 0x136c16d823a884f 0x133405a84d91086 0x177a11dc20d09be) (w 0x16f432687e70c2e 0x2d41e484250592 0x16f211dc2e10476 0x135c1b885c30ef2)) (q (w 0x8ec170820d0792 0x9fc0b44425816a 0xda449287e50bb6 0x10941b88075026e) (w 0x2d605a82e10476 0x17c43e5842f0941 0x1b3c24181cb09c6 0x4a4003800d0022))) (q (q (w 0x14140e781cd06d6 0xe141b283df06e2 0x2d40e781cd099e 0x22aa05ac3c9041a) (w 0x83605a872f0ab2 0xa9a11dc02b04e9 0xac13c42758056 0x9ee015827a84f3)) (q (w 0xaa213bc02b04ed 0xac111427f8056 0x89601582248447 0x89a110c02b0441) (w 0xac2ea42278056 0xaa601586d2854f 0xd42170c02b0e79 0xac1e843518056))))) (q (q (q (q (w 0xf460158768870b 0x1c32212c02b0e09 0xac3ab442f8056 0x11ce01588f0886f) (w 0x1b522acc02b0ad9 0xac4b5456d8056 0xae01587de8b87 0x58c04980170221)) (q (w 0x5c34145d5826a 0x153420a84f08be3 0x14dc28185bd0bf7 0x1c3c14e87468c0f) (w 0x140c29b86070cde 0x1bf433746078496 0xa7c12382dd0f42 0x181e197824b0c0e))) (q (q (w 0xecc1bd80c10d61 0x91c16e80ed075a 0x186e29b829f03a2 0xec41f381490d61) (w 0xc5c0f183790d92 0x18ce2818537062a 0x193629b850310f5 0x18c0328169098d)) (q (w 0x3ac35881450056 0xb7c1d283ab07d6 0x11741a5834f0a5a 0x1934147867d062a) (w 0x186c2de870f0a42 0x181c281853707de 0x1e84106402b8bf6 0x140c29082990e1e)))) (q (q (q (w 0xde431983e2862b 0xde61bc880e8757 0x14dc324824f0b7a 0xcb42fd802b0a06) (w 0x76414e83aa8057 0xf8e0e789628757 0x12da290c8d50a49 0x1182303c4cb082a)) (q (w 0x13b230dc44d082a 0x8ea319c543082a 0xb24324423b87de 0x1054275464d839e) (w 0x1054271465f8a76 0x19413c46678a0e 0x145c01e84408ceb 0x24ea341c911082a))) (q (q (w 0xeb41d983750182 0x74412382dd01da 0x105427240ed9146 0x1cc401541d18a2e) (w 0x8bc34d82848057 0xdd60f3827a850b 0x1b4012c1f50049 0x5410241f580e2)) (q (w 0x19f407640158036 0xb24196864d0b7a 0xf8c15782b10e7e 0x16f2076c3c306e2) (w 0xa6445183ad05ba 0xf0c1b883e301da 0x81615683d081db 0xcbc202468584aa))))))) (q (q (q (q (q (q (w 0x272c44782b3041a 0x101600b87128567 0x159a344c3c7110d 0x544424468d833a) (w 0x16f412487228d1f 0x1ac418b85370e1e 0x10c428185c902f2 0x1a3c26386250532)) (q (w 0x9641e385d28d23 0x192415f872d0756 0x14dc348824b049e 0x131c31282990a06) (w 0x22b40c643ab8d1e 0x103c03882b70ba6 0x96413383ad0686 0x14dc12586490e5a))) (q (q (w 0x1e8434784c70a06 0x63631282990756 0x1a6c13286870c75 0x1c3c1a1c0710512) (w 0xeac3d0818d062a 0x14fc31283950532 0x63634784c70a6e 0x140c29b85bd0705)) (q (w 0x5e40a383b0862b 0xadc02c825e828f 0x16643998267024a 0xa240c685030a6e) (w 0xa6434784c700e2 0xb8428942b78c4a 0xc5421086930672 0x1c414482b70e1e)))) (q (q (q (w 0x15141ff86250532 0x254434784c7031a 0x4be0978758831b 0x1db215bc06b0c3d) (w 0xb743eb431580e6 0x5a21c1c3b30762 0xc5c40e43ab80e2 0xc114883687ff)) (q (w 0x1086192805e8453 0x1fe230fc18d00bd 0x235a31dc07d079a 0xdcc1c2468f8012) (w 0x1a4e0d984f08d23 0x11740ce81770379 0x45c14e83e70a96 0x9ac13486930836))) (q (q (w 0x6f44078544837b 0x8aa0dec26904d6 0x45421e422b8426 0x59c2ea816a84d3) (w 0xf9e19a80db015e 0xb0a2eac03b044d 0x13ba349c221047e 0x19cc2b9469992da)) (q (w 0xb6421684e509de 0x13cc1d9870312be 0xf341fa828f0522 0x56424f815f089a) (w 0x1c4273863b02c6 0x1f84033806d0b76 0x16ec35384f109d2 0x19c03684e710fa))))) (q (q (q (q (w 0x15e234dc06300e2 0x184445645958b2a 0x1aae059857a8d4f 0x13c409b82d70d29) (w 0x100c27389c30d16 0xb5e27684e9080e 0x1c0c16b80230d4d 0x1ec03b83cd0156)) (q (w 0x1a2c27346af90fa 0x4d4028819a8d17 0x1ad612a827a8d67 0x89235dc29104f1) (w 0xab421b46c78482 0x2cc09a808e886f 0x1332368c16b02d2 0x1332369c0cf079a))) (q (q (w 0x42236ac0cf0406 0xab423546db9056 0x1bee1e687f48dd3 0x1ec03380530aca) (w 0x7c2029c0cf099a 0x199400541f184aa 0x2a382c0d9111a 0x74047878b0266)) (q (w 0x200c37d888d0cca 0xf3406d83350af6 0x13ac2b280270106 0x14c06784cd09c6) (w 0x14e06784cd0d36 0x5a2047c207044d 0xa3c3d4422782f6 0x443981588d37)))) (q (q (q (w 0x33c26683130daa 0x1c2610f835500a6 0x1332386c18f0115 0x1b52389c0cf108e) (w 0xd541898709007e 0x33c266884709ca 0x1c2637484f48dab 0x1a2c37489b90d31)) (q (w 0x10b438984e51222 0x14c139808b00ee 0x13b436a849f09d2 0x13bc4b6842c8d17) (w 0x4d42f086d30676 0x13b4345803b0b2a 0x159402980cf099a 0x249438445e18daa))) (q (q (w 0x22c03b807b05ae 0x2ac1e584e904e6 0x14c06784cd0d2e 0x159409b859485af) (w 0x1d5416b80cf099a 0x4dc0b4822702f2 0x33c26680530aca 0xb5e0598872844f)) (q (w 0x13c41e588b1044d 0x87c06784cd0bc2 0xbbc1bb84f4844f 0xda41b386e904ba) (w 0x52c441807b0d5e 0x5a405e817f0c7a 0x13a413981370d2e 0x14c06784cd0796)))))) (q (q (q (q (q (w 0x194440827880a7 0x11341488053096e 0x89c27982730806 0x1c0a029c5e109e2) (w 0x13c402984e50796 0x14e06784cd0bc2 0x39c0a480bd10a1 0x1a5c35487cd02d2)) (q (w 0x33c26683cb026e 0x89e353816a82ff 0x21f403785b11161 0x133403d805309ce) (w 0x89a1b4c565019e 0xda4113c06f00f6 0x14c273802310fa 0x15ea1b4c0cf099a))) (q (q (w 0x159404283690042 0x139c011887d044e 0xda606784cd00a6 0x64038817f04c5) (w 0x8c4c288d3043e 0x14c27383690b26 0x1bea0bfc0cf099a 0x159406784cd06d2)) (q (w 0xda4409459582fe 0x5fc2b2805309ce 0x44433280b68bc3 0x21c037840d016f) (w 0x139c2ca834101b2 0x33c26684e300a6 0x1afa345c17f0aca 0x1a66414882b013a)))) (q (q (q (w 0x22f40a283350e09 0x1bc04383410d16 0xda427184eb0bc2 0x33c266805309ce) (w 0x17862ca817f0aca 0x36445e83730d31 0x22c03783410d16 0x16542f0805b004e)) (q (w 0x138c1b4817f0aca 0x33c266805309ce 0x14e1898202804f 0x172a0bfc3bd00bd) (w 0xd060eb81dd049a 0x19f21b4c6190f8d 0x168432f86670416 0x93414f829903e6))) (q (q (w 0x197c2d086670cfa 0x8ea2cac21d065e 0xa3c015853104aa 0x8742d082990a42) (w 0x165414c852111a2 0x1c2c0e8423b8b42 0xac29884ed0e8e 0x148414e829f051e)) (q (w 0x197c2d086670532 0x8ee11d8415043a 0xd5432f80c50cdd 0x87411d85a10056) (w 0x14c410381f08b2b 0xaac2ca82dd03e6 0xfb4125832f0cde 0x168410e802b0cce))))) (q (q (q (q (w 0x8420f8c5210476 0x19430d41f3842a 0x133420a84e08423 0x846108827a8b2b) (w 0xac12a83d108d5 0x11fa2f0c5a1043a 0x9542f0841507a2 0x168410e802b0a62)) (q (w 0x10543e48594882b 0x148411d82c30556 0x8461f78210882b 0x74429088cd0c65) (w 0x105401d823f03e2 0xd743f6876a88ff 0xecc1d8834906fa 0x238a1aec431079a))) (q (q (w 0x1fb41bec00b000a 0xe1434182248bc3 0x10c41ae81790bc2 0xfd41f882110c0e) (w 0x8fc0f881d106aa 0x105432f86670c92 0x14c412a823b08fe 0x8740158521081e)) (q (w 0x79c31942118b42 0x7c40e885210422 0xb0a0e8c21d065a 0x1cbc106888f0f06) (w 0x46408741f1865e 0x466452887701ba 0x5f408c865b0709 0x18cc1fa85d30c0e)))) (q (q (q (w 0x1b241c1816f04b2 0xf342ca83ad0692 0x1cb41338345118a 0x92c189824d0c92) (w 0xac1aa87a103e2 0x199c32f823b03a2 0xe1208cc21d0b42 0x5f4437809b0dc6)) (q (w 0xfc41a180690c0e 0xb7c16c863307ea 0x7940f88575018a 0x197c333820d050a) (w 0x87401583550f42 0x9bc1d882650512 0x16840e881190586 0x12c31c42118476))) (q (q (w 0x482126c17d0146 0xec41c080a30096 0x9641a1824c84b3 0xacc0f187c10472) (w 0x199c0f8820d0422 0x46416180c505be 0xd540e887a10cbe 0x8742d0823b0056)) (q (w 0x13c208cc84f018b 0x78a0e8c5450836 0x7c612486550e2a 0x2142108c3130cad) (w 0x173210ec92f0836 0x1064428423b853e 0x10642dd424d91ca 0xf0c1b242598926))))))))) (q (q (q (q (q (q (q (q (w 0x13ac27181e284cf 0x1332142c2b90836 0x11aa15cc4db0836 0x14aa1a2c4790836) (w 0x147a1a4c4e90836 0x3121aec4e70836 0x4412c4365878a 0x1ab212cc007001a)) (q (w 0x3140f081d503ba 0x41e3f9810683ab 0x9321c0c19f0c69 0x93605380a1014a) (w 0x93435682b10db9 0xd96062825906ca 0xb2c1d285bd101d 0xc242d3832d0ae2))) (q (q (w 0xd9414f82c1018a 0x172a1b2c0c5078a 0x3140ea82c10f2a 0xd54015824d04b2) (w 0x106c29e41d586ca 0x96612a8276849b 0x1442126c24d09d9 0x9de08c84e50836)) (q (w 0x7441a4870b0499 0xd74147830f0e82 0xa7414282b10532 0x9dc062823b0b9a) (w 0x270c34941d583aa 0xfb448383e88477 0x1e409583c5018a 0xd1427480c50572)))) (q (q (q (w 0x7f4142871f03a2 0x754161811904a2 0x24444588384853b 0x4641fa83f1044a) (w 0x32448880f486cb 0x22c42ec83850aa2 0xe0e08c83f507e2 0x79414e83c706c9)) (q (w 0x8fc0ba82510eee 0x75408c80c50586 0xd9214ec4b70b9a 0x7ec12083ad07b6) (w 0x2d43bb842d03ca 0x46406285bd055e 0x13bc27184eb03aa 0x224c12f43a58b9a))) (q (q (w 0xa24142871f0e82 0x1c4128828b0b32 0x3141d282c3053a 0xa762e681d50232) (w 0x13bc06283c50705 0x3141ec83648707 0xd921d2c42d0482 0xeb40ff82c307ba)) (q (w 0x1af44e18285074a 0x46406283830e3e 0x90414e85cd03aa 0xd921c1c4ef085a) (w 0x10b412081191386 0xd9606283c309de 0x88214ec29d0706 0x8821c1c3f103ce))))) (q (q (q (q (w 0xe0c1ae877703ca 0x10b412083f106aa 0xabc10384ef03aa 0xd92110c29d018a) (w 0x46411081d1016a 0x7f411d4221849a 0x7fc2ff820707e2 0x94414e8213050a)) (q (w 0x75411082c30232 0x9320fec0c50b9a 0xf434841ff83ce 0x7fc21d8221844a) (w 0x106c06283f507e2 0xb0c11f822583fa 0xfc4110423b83aa 0xb0c11f80c507ea))) (q (q (w 0x7f420d843b03aa 0x5ec077821c8443 0x1d0447d81750f6e 0x8840f287770bb6) (w 0x31411d851f04a2 0x7f420d85cd0232 0xd720bac1d50586 0xb4c12641e5844a)) (q (w 0x17fc48582d9058a 0x17341f883ef0786 0x3140ba81d5055e 0xfc404783028443) (w 0x3541d38728811f 0x874188808f0b46 0xf416a80ab028e 0xfc41f788b1070a)))) (q (q (q (w 0x9340ea843b07ea 0x173417182d90626 0x140406281750b7a 0x51e0fe841b0a6a) (w 0x51c1c2886f0989 0xfc416c83c51162 0x3140fe841b07ea 0x544654147849a)) (q (w 0x23c012821d01aa 0x7542e6817b03ea 0x14042de81e5047e 0x5d40fe841b0a6a) (w 0x23e1898119018a 0xf404784390989 0xfc445883850ce2 0xdec1d9843b07ea))) (q (q (w 0x51c1d683db07be 0x17340fe841b0442 0x7fc062817503aa 0x37c1ab408f86ba) (w 0xae40cb8373032a 0xfb415283d100ee 0x7b41a283490556 0x7ec1d683db07c2)) (q (w 0xabc08c80b50eee 0x5d42e6808f0b7a 0x7f420d85350a02 0xae20a3c0c503aa) (w 0x20c262827d02ae 0x17ac031807100d2 0xf6c0b7814704a6 0x7ec1d683b307c2)))))) (q (q (q (q (q (w 0x23c05a81d10eee 0x5d42de82af0562 0x7f420d85010a6a 0x75408c80c50b9a) (w 0x1cba047c0c51086 0x3143c981479396 0x223a0abc1d50232 0x1c8c2de417586f2)) (q (w 0xf14196857083a3 0xfb43b8819283cb 0x1bf41a941ed87de 0x15e402b808a83fb) (w 0x19c0048003009a 0x14340ba85c483ff 0x23c13b811909ee 0x91a0bac0c503aa))) (q (q (w 0xb7415f83310dfa 0x75427b81750b7a 0x4642e280c50a1a 0x1a2210ec08f04ee) (w 0x196c3f184d101ca 0xeb40b780c106f6 0x12ec10e83850b92 0xb7415f81fd07ea)) (q (w 0xac1aa81750b7a 0x14340ea84f70b8a 0x23c28780c504ee 0x7b4465421d8232) (w 0x14240128255002a 0x7d40ff825f02ae 0xf841ed80e5023a 0x1ebc1d687e306da)))) (q (q (q (w 0xac1aa821d0862 0xafc0fe850b055e 0x143427b85bd05ba 0x9dc08c85c502ea) (w 0x5606281d5011e 0x206a012c07d1241 0x5402f402b878e 0x3161678902811f)) (q (w 0x46618485710d81 0x1d8a0abc5650709 0x84c4624175878a 0x23ac26841d585f6) (w 0xf143e8819d0352 0x126c3f183b102de 0x213425141ed8862 0xefc02f41f591f2))) (q (q (w 0x35432b41fd819e 0x144c4ab81fd09a2 0x7b41b8831303ea 0x1394218849b0fc6) (w 0x7b61e28175002a 0x11c427281b100bd 0x540ba81ed0976 0xc4c076874083fb)) (q (w 0x7cc40741ff8612 0x201a109c30905f6 0xdec3f182df023e 0x7d432b80dd0426) (w 0xc7c47c84a303fe 0x47e0ba83c503fa 0x25620fac13d1335 0x1a843c082610352))))) (q (q (q (q (w 0x7d418987bb0bb6 0x5d40f683c50612 0x36c151411f823e 0x32c20e808c82eb) (w 0x32e0d4831a811b 0xe120f6c3cb0f99 0x541e6855f02ea 0x7d60a4865882eb)) (q (w 0x114a0fec05904b9 0x139c08b801501ae 0x4fa0ffc4a5097a 0xcd4151405b80b6) (w 0x25fc0ff421381b6 0x1b7c33441ff8376 0x6ea10ec3c7034e 0x6ee0ff851f12be))) (q (q (w 0x1e020ffc1730db1 0x7f2110c3c70612 0x24cc27841fd84ca 0x1bec00e8830844b) (w 0x46c361401d8af6 0x91e193805e8477 0xad4497814902d1 0x8d2126c0af0a6a)) (q (w 0xcd435142518166 0x944354831304bb 0x93612680ef01ce 0x3340c8815d1325) (w 0x22a128c24d0166 0x94415a81910206 0x8d412680af0a6a 0x3ac497424d8166)))) (q (q (q (w 0x9460a4810b110a 0x4d424880450af5 0x9340b6824d0bd2 0x124411a877e849b) (w 0x9de126806700da 0x9dc248840d0c39 0x304126806700da 0x9f6126815f125e)) (q (w 0x932142c12706c1 0xb40c8429d80ce 0x5c14e809b01b2 0x524126815f0a02) (w 0xa1420688828137 0x442142c09f01b2 0xbcc441829d881a 0x140413e809b050a))) (q (q (w 0x64204dc24d02c2 0x103443282510112 0x9340af81610a6a 0x9dc04d80cd0146) (w 0x14aa044c24d02be 0x116c28f829104b2 0x9342a3806300e2 0x9dc09b89550a8a)) (q (w 0x58c11a81908137 0xfc12685f10222 0x17c404486f30922 0x3f423c40cd849a) (w 0x151429580cd033a 0x10341e383cb0a92 0xbca04dc5470136 0x934280809b01b2))))))) (q (q (q (q (q (q (w 0x934280889c8137 0x53c42940cd8112 0x2bc0c889210ea6 0x224126853502c6) (w 0x411a86a90136 0x14aa07ec0cd01b2 0x30c1d9828f0fc2 0x10340cb80eb125e)) (q (w 0x59c0888109025a 0x147c354854501fa 0x18c0388235007e 0x404d8089049a) (w 0x1332044c0cd01b2 0x1e3204dc4df02e6 0x1562066c63b01be 0xa4433a40fd8826))) (q (q (w 0x47e356811e846b 0x7c2126c38f0319 0x140c0e841f18616 0x201411141d18a6e) (w 0x14602887d88447 0x30e48280c30b4d 0x94635883bd0d71 0x78c0ce830f1019)) (q (w 0xed413481bd0382 0x16cc49e83fd07da 0xb0c11285030a6e 0x16cc28185370b7a) (w 0xa7c4c5854a837b 0x16cc3ca85451286 0x96410984ae84b3 0xa7c2a5894302ee)))) (q (q (q (w 0x24f41fe83ed076a 0xfe411142138a06 0xdcc25742238672 0x1764103822304b3) (w 0xcfc4cd85b3076a 0x6f610981bc8447 0x3d61fc83fd01e9 0x3d607a80c90445)) (q (w 0x151411282690672 0xfe41f681d1100a 0x1f2449e41d18b66 0x1ef448242138666) (w 0x742111c2110186 0x8940de82c30426 0xfe41f680f4837b 0x151411f880504d2))) (q (q (w 0x3d611281bd0426 0xed4127866b0231 0x9a429b83fd07da 0x3d411185b3065a) (w 0x3d607985b3044a 0xcd408680bb0af5 0x3d412c41bd81b6 0x6a412840f58b66)) (q (w 0x7462d9893d034e 0x201c21a811b0a55 0x42c0e880bf044a 0x16cc1da81130a36) (w 0xcd407a83bd09f6 0xf9a05fc93d01b6 0x1ecc19a80db110a 0x7040ce8803005a))))) (q (q (q (q (w 0xfb41da809f037a 0x3d41de84fb07fa 0x2fe05f893d01b6 0xef40168045091d) (w 0x74440d880301ea 0x24f41da80db017e 0xad4189888a805b 0x5c40aa410b866a)) (q (w 0x15ec055810b097e 0x7440c98129005a 0xfdc1fe83b5017e 0x3d41de85270b66) (w 0x8944a1893d01b6 0x7443ce8250805b 0x14aa05fc93d076a 0x30406388070b02))) (q (q (w 0xfb409f8057017e 0xe1407a83bd0b66 0x50c0b7822507fa 0x7cc1f440bf805a) (w 0xc4404c85d9008e 0x744128802501aa 0x13ec29385b3076a 0x4d40a180f5077a)) (q (w 0x70a012c93d017e 0x89405fc11707da 0x42e1fe802d070a 0x42c09fc8070a55) (w 0x16cc01280c1018e 0x960b780f5077a 0x14aa085c77b0a55 0x6404841438ace)))) (q (q (q (w 0x55609a84fb01be 0x65c21a819d10d9 0x24f41f683b50bce 0xb41c280f5077a) (w 0x55400c822507fa 0x9407a83bd127a 0x1e2c0428196804b 0x67446e894282ab)) (q (w 0x12fc11283b51036 0x24f407a83bd004a 0x9449e83b502aa 0x1bc433988b482ab) (w 0x16cc1fc83b50f86 0xec1fe802d070a 0x61c0648025044a 0x2182012c93d02aa))) (q (q (w 0xec1fe838507f2 0xb40aa80c9044a 0xd8c06281d48427 0xc2418980c30de2) (w 0x3c109852b065a 0x16cc1da80250262 0x3d41de84fb0a4e 0x24f40aa818701aa)) (q (w 0x316018822a804b 0x30c062831305f5 0xc2419683b503a2 0x18fc21a41318b66) (w 0xfe41fe83b50326 0x4c40a141558076 0x8940128155033a 0x3d41de893d07da)))))) (q (q (q (q (q (w 0x961fe802d070a 0x4c61fe83ed0ff5 0xef409888430a55 0xff4016838501ea) (w 0x4c62d98225033a 0x24720a1c0df1001 0x149c49e80d5005a 0x179a0aac0f5077a)) (q (w 0x5960ca81650162 0x265c0e8c0b110cd 0xbcc0aa81650316 0x50c07a83bd09f6) (w 0x5561da893d0262 0xac24784fb03a1 0x3d41de85b302aa 0xed449e81310286))) (q (q (w 0x259410a87b08057 0x1ae418885d90626 0x5540c9812d0056 0x50c07a83bd0b66) (w 0xae1da893d0262 0x55629588090449 0x1a0205fc3fd017d 0xa1c13781f303d6)) (q (w 0xcb418483e90de2 0xc4c0aa81658286 0xb41c285270b66 0xac25f894307fa) (w 0x50c07a83bd091e 0xae1da893d0262 0xac03d80510115 0x4c449e8025076a)))) (q (q (q (w 0x201c05f852a804b 0x35400780c70182 0xed403d881b0c7a 0x592015c16f0a4e) (w 0x123c08585270626 0xef42d982250056 0xff4016838501ea 0xed449e81310286)) (q (w 0x4fa012c02502de 0x1822015c2d905b6 0x4b44db8871023a 0x14619a8816805b) (w 0xccc20f83750915 0x123c12a839100c6 0x4d439b81370912 0x9402f40bf8f92))) (q (q (w 0x3d62ae805e818f 0x42e23083b708b9 0x1ad2098c3910319 0xf1c065413f83ce) (w 0x1b405f40cb8562 0x5561e685be817f 0x17c0b2c1b3004d 0x1824069815483a3)) (q (w 0x4dc3cd82df0626 0x2fc0af8629025a 0x55406f821082ab 0x7420aac0bf026e) (w 0x1f8428541eb802a 0x74425641f38b86 0xdd425541d1802a 0x128c12a83850806))))) (q (q (q (q (w 0x12bc25284a70e06 0x1a340a14211879a 0x8461088015079a 0x17d424f832503d5) (w 0x742108c0250422 0x84428f81310aba 0x18c09b8159004a 0x2fc038815502c6)) (q (w 0x55614c83b0817f 0x972098c131018d 0x18f43b941d181b6 0x6c40134211817a) (w 0x33c423849c8427 0x88e1e38702842b 0x12ea10ac2150945 0x84c06784b5108e))) (q (q (w 0x8560b28214844b 0x125441a81f90585 0x20fc0fcc07111c2 0x8ae40883370096) (w 0x8ac2f9807704e9 0x1a1c10383cf07fa 0x2cc32888f68457 0x33c26a85f30bce)) (q (w 0x12c41f822b03f2 0x7e640883cf066e 0x2382115c2d70af5 0x12c41f807112f6) (w 0x1be4138423f866e 0x18b403f8059009e 0x135c47a812509ba 0x17cc11582c1057e)))) (q (q (q (w 0x20fc1fa80cf047e 0x7e412583cf0096 0x9c0d28215044a 0x8fc1158968809f) (w 0x12c11280cf009e 0x8fc112404f842a 0x2cc0c74125842a 0x11a42f4807b08c6)) (q (w 0x33c02781250be6 0x85411283370096 0x49631b85f2809f 0xf5c32182551121) (w 0x15c26a8487031f 0x15bc26e8125107a 0xff4067884709c2 0x1dc0258337107e))) (q (q (w 0x28c0a041258be6 0x180c093856f090e 0x8b42ab86650496 0x1a3c01986e709c2) (w 0x400485e9006a 0x20fc06785f3024a 0x13c11f83370096 0x19fa01ac215044a)) (q (w 0x13dc03d883d0166 0x85411280cf09a2 0x852027c08b006a 0xd406784d10df6) (w 0xd4268807b026a 0x1142458225019e 0xcd410a8035009e 0x134410a85e9042a)))))))) (q (q (q (q (q (q (q (w 0x7ca027c0cf006a 0x66c05f85150522 0x14242018111081a 0x144c228806311be) (w 0x134406c807d0d52 0x19c24585e3019e 0x3cc112804f00da 0x1452092c035042a)) (q (w 0x1f8414782910762 0x198c28587e3029e 0x5840cd8191081a 0x144c09280af02c6) (w 0x178c03e80d90d52 0x1b4033848b08a2 0x237c284804f00c6 0x3cc112803509a2))) (q (q (w 0x17c01ac0cf042a 0x7240e5823c809f 0x50605f816a824b 0x1a5a027c015009d) (w 0x177200fc021003e 0x1aa4073821104c2 0x52405e81370796 0x2540e686ce829f)) (q (w 0xbdc36741f38122 0x7e61e586b300aa 0x5a40b6814f03d9 0xcd44c7414f826e) (w 0x86a0f6c00303f2 0x144427280ff022e 0xcd41c2884705ee 0x1b844af8015006a)))) (q (q (q (w 0x7e609b816902de 0x6bc1d4828b0d29 0x1400f81ed0352 0xf2c1b3814b059e) (w 0x4dc0b68169017a 0x2f43708005112e 0xd9c0a582cf02da 0x24b409b81690796)) (q (w 0x5b40a786e103da 0x4dc0fc86cf039a 0x1aa44b081f28297 0x6bc03e891a835f) (w 0x4dc1e5806d00e2 0x52e370814b03da 0x59a0d7c1a90d61 0x2c40bd81418282))) (q (q (w 0x846149872083f3 0x200a10ac3cb084d 0xdc4133421b879a 0x8f619b85d6844b) (w 0x1420a1c3cd0285 0x1d142124051879a 0x966001899084a3 0x269212ec33309f9)) (q (w 0x106c2b34267879a 0x9c6006868e84d3 0x1b1a13bc3cd1111 0x77c383427d8646) (w 0xa1e001856a850b 0xd205cc59d0171 0x92c38e41c7838e 0x3e619480f8853f))))) (q (q (q (q (w 0x862151c3cb0bbd 0xf14070421983ae 0xa96050836881c3 0xd020bfc39102fd) (w 0x2a41be42ab83be 0xac6067808e8153 0x1782106c9cb0419 0x2406642b9865a)) (q (w 0x6ce0d9891e819b 0x1702160c8a30f4d 0x33c0c142d3804e 0xb5600a81c08307) (w 0x3e2142c1d30509 0x77c10c40f98372 0x38619680e08373 0x22b20e9c1d30555))) (q (q (w 0x1ac114421980f6 0x4661e281188453 0xb4a066c3cd0199 0x1f741a142ab8656) (w 0x17e417b840e85a7 0x6a40d3826085af 0x316062830085bb 0xd2a16fc33711d1)) (q (w 0xc2c0ea834f126a 0x5dc26f41d5842e 0x2ec37a42178896 0x26e04d84b48177) (w 0x13620eac1d501c1 0x1d02171c4b5072e 0x23a17dc8fb01de 0xc6e224845f071a)))) (q (q (q (w 0x182c23481a509c1 0x145419385408673 0xd0601d80f8867f 0xde197824b006d) (w 0xd0e05c82970585 0xd16277832109d9 0x15ec03d80211175 0x12c37285e48693)) (q (w 0x34405d812686a7 0x8404840bb86a6 0x12c11e810f04e2 0x12c1a4807e824f) (w 0x8f62a98059043e 0x25ec3e280710175 0x8f40008033041e 0x12c302831f024e))) (q (q (w 0x1fa019c0590aa6 0x164019822d041e 0x1532019c55d0aa6 0x251c28840bb86be) (w 0x149c1e084d6824f 0x27c17281f4845b 0xf8c11685bc847b 0x9c601283b506e2)) (q (w 0x2d44ac874b07ad 0xb1417482ed0746 0xfdc1fc8179027a 0x944c082d91376) (w 0x17fc2ed86c906b6 0xdc41f183110cfa 0x76c0eb8025076a 0x75e01286a104e2)))))) (q (q (q (q (q (w 0xfb40b781bf1341 0x75e0eb819d07fa 0x1fc4100c2010bb5 0x16d4012827103ae) (w 0x9c618583a083af 0xf8c2e8867d0d91 0x1d0418783b506e2 0xb160eb80250b6a)) (q (w 0x5240fa82010479 0x174418482c506b6 0x16d417d874111f6 0x75e1da802503ae) (w 0x5bc1d541f59362 0x19543c8869c8403 0x263a0f4c32f03d2 0xc841fd423d8c22))) (q (q (w 0xb961908532858b 0x16f2174c07904e9 0x1b22176c47508da 0xddc152434986e2) (w 0x50c4b242a58612 0xf1c18880d50626 0x1842065c1a90196 0x3a40f986a10d3e)) (q (w 0x1b8407f821503da 0x1622065c1a90196 0x229a074c951114e 0xd543d042158006) (w 0x7c60ee81f086a7 0xd24451814906b5 0x13ba0a4c8fb0bb6 0x30c09043578b4e)))) (q (q (q (w 0x10fc02f40c3920a 0xd6e2c886fa8243 0xb6616c82db06ad 0xca401380150241) (w 0xbec0a4412189da 0xc243b080e08293 0x99a070c32d078a 0x1efc0b284ab00f6)) (q (w 0x17a420f80cf09b2 0x33c26c81650956 0x8ae022822a86af 0x13640b284ab06ae) (w 0x4621abc7bf019e 0x87c027435d865a 0xd7e036833c809f 0x18921b0c0490d55))) (q (q (w 0x3d21b1c21f0296 0x9400a803506c2 0xd8610f814b06c6 0xd861b0832f0f91) (w 0xc521b1c0030f45 0x1fc1af43158532 0xc541b080030002 0xc5600b864680ff)) (q (w 0xd7e42788470b69 0x1a5402c8055029d 0x118202ac1370d9e 0x8da02cc4550772) (w 0x65a11bc0010086 0x20a410d4361939a 0x18f443c421b8df6 0xbf64b782fc86cb))))) (q (q (q (q (w 0x6321b3c1510b15 0x51a1b4c3930e62 0x81423b414783ee 0x1044387814704a6) (w 0x6ec05a81490a86 0x162c1c9818d0732 0x162c14c839702a2 0x1c040a883990376)) (q (w 0x24a0fbc393031a 0x99c0ac857b008a 0x1b404541598df6 0x5b405988ae840b) (w 0x99e366820284a7 0x1b6a1bac035043e 0x1f43ed819b02c6 0x1b4006803f01b2))) (q (q (w 0xdd61e683cf06ea 0xde610f814f00a5 0x254101437b806a 0xd410f837b00f6) (w 0x5bc0e2437b86ea 0x62c084811302d6 0x9c0d283f504a6 0xdd41bd80450166)) (q (w 0xdd41bd80450116 0xd42f483788317 0xde4115899c86f3 0x62e1ba85e90316) (w 0x269c01a821f00a5 0x1a6445e40538bd2 0x36405b840d0336 0x9c0d884b90002)))) (q (q (q (w 0x21c00e80870106 0x62c25c80530106 0x7601381b1079e 0x15cc0b786a5042d) (w 0xd4215811b038a 0xee41ea836d019e 0xf3c19c896907ea 0x14e067801d004e)) (q (w 0xec205bc02302a9 0x3141a7411b8d36 0xae4068811d061a 0x46c0bc817b0d6e) (w 0x137c05b83d703ce 0xd437f84dd06de 0x135c013858709b2 0x14c26d8335099e))) (q (q (w 0xf541b680cf003a 0x33c4b483f50772 0x9c1e7801d0672 0x2740d68142803b) (w 0x6409686210c2a 0x22c0b4816b050e 0x662c2816502ae 0x18c3a7813f0949)) (q (w 0x9c25580350806 0x12b2029c01d02ca 0x79c214895f04fa 0x6401d8023094a) (w 0x12ac01a80530116 0x740b283cf0b0a 0x53c06f82f28033 0x12840ab84af0d52))))))) (q (q (q (w 0x64029c58502ca 0xf2c21b4019803a 0x11941fa84af0e2e 0x6403b80270c26) (w 0x59400e83cf0b0a 0x12940118226816f 0x1f430a80b70ada 0xab400c807700f6)) (q (w 0x5940ab83b908ca 0x164a00cc01d0b0a 0x1c412c8263080a 0x55c01a821f094a) (w 0x14c1aa858502ca 0x2de0218492803b 0x14fa062c01900bd 0x171a068c18d048e))) (q (q (w 0x36c19a82fd0dee 0x642a6411b879a 0x5561e3812d8a5a 0x131c10285030fb6) (w 0x5b20c5c4f10362 0x131c06c80af05e6 0x13c40b281b1095e 0x39c096883b0ee6)) (q (w 0x140c29b81950336 0x39e06784dd02aa 0x131c3ed80450315 0x13c40b281b1095e) (w 0x61c06784dd0a06 0x39c06784dd02aa 0x2db 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,5387070839944347246607),(10,129),(12,8389353535),(14,95667847086143),(15,1094484123408851079),(17,14429921343),(18,1982587),(19,524351),(21,9334845201358951080026),(22,596756014607177867081553363110),(25,1080979921529167983),(26,639039),(27,132505044082827),(39,113807641722990),(40,124258371461295),(41,95667847315519),(42,9224466535823403606199),(44,16912441368),(45,1089987120515678387),(47,576527830432464958),(58,9335174031210079281335),(63,136903090692231),(68,1080966727188471920),(70,23576857725379736531984394),(71,67078129041470),(72,873792345753075846),(73,873796743799586950),(74,124804368777350),(75,9224322399191897948307),(76,873793445264703622),(77,1116994974383554617),(84,71939498793112199188775054),(90,133605495595214),(91,74961038556363733322481784),(92,9150670558927856992456),(93,138554706378845),(95,1121499123834839191),(97,1139543210835951788),(98,4722929499901195567195),(99,1089941486487584830),(101,139100771770541),(102,1089973926375932043),(103,516155),(104,8928800659505586757694),(107,576496490122706969),(112,1139543212044296398),(115,1089968976694231103),(116,9150512884556414107767),(118,1139547611231822045),(120,119311374540934),(122,8855220852092679667774),(124,463901001343385614),(125,8707800065326412341423),(126,4612235522460697288766),(127,1094478076094898346),(128,13087727702),(131,16644489273),(133,138554706452504),(140,9335137999664415572156),(141,1135039062660833455),(143,76473745654666870870523982),(144,136347629649967),(145,16107577518),(146,130855776837774),(147,1080977167783485511),(150,138554706378815),(151,968375087236817043),(152,1089941485950525502),(158,1139547611231699126),(159,35667554893689309088047126),(160,1121499123901980838),(161,12617998475),(163,972895731106586830),(164,1139547611231650008),(165,133603213631566),(167,1094477526070411414),(169,38690016845525740794806311),(170,1130536559927246911),(171,12215238702),(172,7158178974346683662490),(173,6161743979463571816470),(178,516143),(182,1089965128403533887),(186,71938244445979903808438289),(191,4722884457306039967806),(193,453131393819600686969470279706),(194,549472143847800858),(196,118210855911559),(198,16241320050),(199,39548873822819825230597365181484589082),(215,76473487166040116714340466),(217,9298239947433289646127),(218,76473782579687914745594029),(219,134156727763122),(220,136355616891085),(221,14362787926),(222,102816082632846),(227,4464575984432314523670),(232,129757540212911),(233,139104865886413),(234,626473226634530959021187907764),(235,16711630971),(242,139104396083395),(244,596756015640326154993389813899),(245,67078129041455),(246,1094506113641406611),(248,75264524628592570807197890),(249,73449143448125039587704966),(250,12483256440),(251,7986438199),(252,1121499123834757255),(254,121510397894811),(255,544971293200973879),(256,118209782366265),(257,1017926778034184330),(258,100615649869959),(260,118761685377159),(262,995414279334772936),(264,119311441690744),(265,516151),(266,1094492920776671379),(268,8929192508411927126171),(269,1135009922180022426),(270,1139540460647653546),(272,1139543209426755765),(273,16980238523),(274,1139547611231699154),(276,968387181864665235),(277,842273747377504391),(278,15369453691),(279,132505044336838),(280,1026940026482163906),(281,102266997989527),(282,4464643538427195088921),(283,932347939418136715),(285,4722875425365625643025),(286,8965959894120512471190),(287,113811735830679),(292,1121528814205788361),(294,16241320039),(296,9334903783343110029358),(297,6899906540167461298326),(300,968376736504201363),(302,13960339595),(303,133055135768722),(304,124806650757288),(305,8929192518855072825478),(307,7600900832115712778378),(308,62126769537071),(312,1121528812326723753),(314,549489738181591066),(315,1139541562776576173),(316,531473140380385302),(317,531472590289027094),(318,508950193299922958),(319,549489187821797402),(320,7158178969948368552070),(321,4464621031976145002543),(322,139104597467341),(323,842273747310395539),(330,9187505488733838868674),(334,1130499725147291790),(335,9150670553429225169103),(336,623997346519066691626903617670),(337,8966085996559346057350),(338,9335147008511327092905),(339,4612217506412718727230),(340,4722911481653858361406),(341,1080907345573568550),(344,67078129041467),(345,623994625993151633299730923696),(346,8412557571359201657000),(347,972895731307700371),(348,72846193220876314833387662),(349,118207634554904),(350,7600635086198767337519),(352,76171514204273411079438536),(354,62129856585777),(355,15235342451),(361,599231895940275863224728543415),(362,35738289143856),(363,9335178538109382312107),(364,9334989316547026935872),(366,1139535512979595432),(367,932341891634380939),(368,65289927052778483911098447),(369,102266796171322),(370,15368855663),(371,833266548525547670),(372,4501419935183594283037),(374,139103053611036),(378,1126033510593151158),(381,1139547611231649965),(384,130857723052202),(393,1982691),(394,1071971074416238727),(396,616566986126356214876518875309),(397,9150404782769710809112),(398,72542264575413443891830834),(412,138550947881021),(413,2048241),(414,113809789468807),(415,136353267253359),(416,644071375254183978),(417,74962293218737005287629008),(418,16107036736),(419,72846562349427417951903886),(420,1139547611231617193),(422,9150670558927856730280),(424,576523981604839483),(425,9298280541962477576307),(427,10067165247),(428,6752183951195412414550),(429,73449401720558669591036038),(430,1139543212178342076),(431,1695867),(432,619026543197343731140448878639),(433,8929061901823173116039),(434,9298285015873210433690),(435,16643973175),(436,16174211127),(441,2072751),(443,139104530301141),(447,136355616522413),(448,4243043903368260198426),(450,11677450286),(461,100615448510488),(477,138554706968699),(491,14362820694),(505,72846562344924363180482619),(511,9335137999663073304749),(512,563016481593065532),(516,13825335360),(517,13825335386),(527,80273610948710),(528,4722915986902954262575),(535,4722929497701635285054),(536,1121528812863414441),(543,16643973184),(546,80273610948632),(569,576529479699906619),(576,1026938926433427591),(577,819735405792378934),(578,837749804301860922),(580,1089951383434608754),(581,927821796849270862),(582,963869287847886934),(583,80273610948698),(584,1080944184179867760),(585,1116972981198831736),(587,76473708765682323615711426),(588,1135006073687965820),(596,9298262528113656627335),(617,355820107844632593),(681,16107815023),(682,508963937799643153),(684,4722915986902954598462),(685,131953610121328),(686,16107552879),(688,136355548946544),(689,1094478076094660755),(690,12215238719),(692,4464621029226359283768),(695,16980533486),(698,8781623074816718921863),(699,71939498950755776856178823),(700,824256600021844102),(702,828762948495392903),(703,3800385093794521276433),(705,131948912025659),(708,16644751479),(709,16644489335),(710,136351656640631),(711,102266258858047),(712,8965991420966902775942),(713,118209782169742),(715,118211392749703),(717,873801694353686703),(719,8412683686994054316182),(722,1116958132892311611),(723,139104396050640),(724,1085498367919587535),(725,139104395796656),(726,963850593868234838),(727,9297816617319285096494),(728,9261233907786281304210),(730,16912957563),(731,118761685901447),(732,1134987379708313724),(734,1139536064882999490),(743,16711983286),(744,139105000005852),(746,644075225155715142),(748,1126032963588931754),(749,1139547611231617208),(755,102814740168794),(756,102816082477195),(758,1135025867581948108),(759,68723772203067),(761,113811198787734),(763,2048111),(765,138554706501746),(766,8412683685344585539734),(768,16644874359),(769,117661167575174),(774,576496490391207965),(775,102261427019837),(776,1094477526137757831),(778,783706608773414958),(779,972895730502393991),(783,8928800659505587011646),(784,95668787273862),(785,131955691249870),(786,16242098295),(787,9224218816401341063338),(788,16711983288),(789,102816686727315),(790,1135039061385666699),(791,4722929492202801815581),(792,562985691710423069),(795,12483518599),(797,12550815883),(798,1126002723596443802),(800,68915671629080378624761991),(801,8781614063219014484102),(802,6604465837232600956950),(804,1085492868750647490),(805,589312355476981717459817447484),(806,132506386596049),(807,596759038729620380975490383928),(809,16643465271),(811,139104396001450),(814,139104395952309),(816,463901001410535438),(817,1071960626908471438),(822,1071952930192801934),(823,132505916866767),(824,131953072807985),(825,16106528815),(827,9298280542513307254996),(828,102816753819802),(829,11677458456),(830,1121521666105114818),(834,4612203982418153529373),(835,114363102478511),(843,1094477526070509718),(848,1139547611231781052),(852,1094477526070542490),(853,842273747377438855),(856,1089970077414260850),(861,4464643538427194843158),(865,576496490391142429),(866,67624327675960),(867,4169459600052776476686),(869,131953878589552),(870,124806851911818),(872,58639802162356030840946826),(875,136903627784342),(880,16309403835),(882,932341341543014542),(883,1071971074416271499),(885,9335178532060927746253),(886,1099011914909311159),(887,4464621029226359300121),(893,102816284008602),(895,1990894),(896,1990863),(897,2048207),(901,4243215057748501389391),(902,8781492448434473582734),(903,136903963369680),(904,3837386685927263756335),(908,1094477526137757862),(909,562999985160208413),(913,1139543762806620361),(917,118761685950611),(920,1990897),(921,9187577558973133021384),(922,9335178504020361101482),(923,100615448510550),(924,8412683685344585105555),(925,544971293200973849),(927,9224471048769685340372),(928,1139547611231781084),(932,544999334170386520),(934,9150670557827808493768),(936,968376736503939206),(938,810743601982406719),(941,932341339932147846),(947,8929061902373466005673),(954,824254399454986286),(957,62126769504303),(962,75566645394017988109516938),(963,1085498367919333575),(965,1089975025887764626),(967,75566792792319196128297106),(972,14362992779),(976,9298280542513911234761),(978,136355683942519),(982,1121515068766748853),(986,842273746773524627),(990,97318457401512),(992,136903627743435),(994,7637771797866612899974),(996,1949883),(999,1121529911972421813),(1002,2072687),(1006,1089989871509561545),(1008,517963990832963606),(1010,1121521114201645228),(1012,133605160050835),(1013,133055471313042),(1015,8966090515553747280019),(1022,1126002723327918234),(1023,113261912383542),(1028,508942495712141337),(1029,8781546491630270398599),(1030,1139540462862303419),(1032,114363102445743),(1034,842269347720315015),(1044,138551150141612),(1046,9150548929847785488503),(1048,873796744135131270),(1050,16913244361),(1052,75566792792319196463841419),(1055,13893132463),(1056,70427825131357038657519750),(1057,2072817),(1059,1695931),(1061,73146875099734884410867846),(1062,1126032413161808045),(1063,2072783),(1064,98967590600768),(1070,1121530462130905270),(1071,73146875099734884410867855),(1073,968374537145409671),(1075,873799495061913738),(1081,6899870505321450553478),(1082,118207835955342),(1087,4722875446807511826479),(1095,8892357585203820658882),(1098,113811936952455),(1100,7969961828675201712262),(1101,544997681681326127),(1104,8818512056613516525702),(1105,16711983320),(1112,2048175),(1113,968374534997622918),(1115,9150242661980829327447),(1116,9150458859502760444038),(1118,619028659481759488027248484486),(1119,16779190447),(1123,1121529362552316105),(1124,73450656225275166661820566),(1127,1135024762096869462),(1128,1135020364117237831),(1133,139104597409980),(1134,553978492321456153),(1135,968376736504209471),(1138,1116991675178483832),(1139,14362787959),(1142,68723839295544),(1145,563016478237351991),(1146,1990831),(1147,932341341542989959),(1148,13825335343),(1149,1139547611231649980),(1150,4501523500931586908186),(1151,15369617519),(1156,576496490458251311),(1159,131955220668463),(1160,113253993013263),(1161,783706608773414975),(1162,8929151968862079213614),(1164,16912441360),(1170,1139544308938367149),(1172,138554572234864),(1176,9335178530960006799548),(1179,12214788211),(1183,1117024661198004336),(1184,12214788120),(1186,102266796204086),(1188,12483256336),(1190,9335137993064527020204),(1191,136351925067834),(1192,16644980855),(1193,1117024656970113136),(1196,113262180917326),(1199,1974459),(1202,75566793013019769407094922),(1203,4612231017210325721117),(1208,6845587483),(1209,7158178974346951868550),(1211,1134973634403524632),(1212,138552290541679),(1214,1135039055748030576),(1215,1532079),(1216,12483256422),(1217,131953878491194),(1219,4464621029225755320337),(1220,136355548954735),(1221,544997681681260569),(1222,102816619479187),(1226,131953073193023),(1228,16711983319),(1231,837749804301860987),(1232,12483256384),(1233,932356186829086862),(1237,9150427334306979594359),(1238,968374536943911051),(1241,1116995522328051832),(1242,76473708765689471380701358),(1246,9335137993064728445102),(1247,113262180819002),(1248,73147797450454318183530630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62e022803f0911 0x12bc26380af02b1 0x13c40b286b10362 0x5b40cb81450352) (w 0x33c26e81550a06 0x1aaa057c12d01ce 0x12bc26384890316 0x13c40b281b100fa)) (q (w 0x2bc06784dd00ae 0x1224036825280af 0x1f403d84af098e 0x137427881650362) (w 0x15e02b80af019e 0x9421040af8c3e 0x4b6194853e81cf 0x2be0128015015d))) (q (q (w 0x6d2096c4af025a 0x2052061c0c307fe 0x7042784145808a 0x56603c852c82ab) (w 0x2320aac11302a9 0x9d407180290072 0x3cc2968081030a 0x2ec0968159043e)) (q (w 0x153423d81a3087a 0x342014c4dd0776 0x17ec014851300ae 0x2140de40298776) (w 0x4b404f809d0356 0x2060d381ae8073 0x46c0e883470405 0x43424480210626)))) (q (q (q (w 0x21403d807d0222 0x4b419a80db0102 0x15c0aa40398072 0x2162d581188103) (w 0x1512046c3730259 0x69423d409d8ab2 0x27e046854d09e2 0xa410d80390b35)) (q (w 0x140c040834f061a 0x4b4198808d002a 0x2bc19385130496 0x14fc04e809f0a7e) (w 0x9402b818d002a 0x125c4bb87488053 0x15e1c4842e8073 0x115402b884f08c1))) (q (q (w 0xa6422f841708b2 0xa7a02bc451006a 0xc8402b40818372 0x114422c808108b6) (w 0x115c22782310532 0x1641b6828480af 0x8c4147805f073a 0xe241938457089e)) (q (w 0xa6422f82db082e 0x22c433d405780ae 0x15e22c83c900ae 0x113c22b80390051) (w 0xa5c147805708be 0xe614c84590526 0x19240dc830b0685 0xa6401c845b065a))))) (q (q (q (q (w 0xa4c22b844f0462 0x118400c84548073 0x15e067844b078e 0x1132040c2ad05d1) (w 0x259c221408d8362 0xa204ec45f08aa 0xcb404e809f8dfe 0x2764af844b08c2)) (q (w 0xb0c4478257028d 0x7a422240af8cde 0x31422a40bb8fde 0x2bc00a824d0216) (w 0x118401c844f08ae 0x34622c8451064e 0x34410680b50f41 0x1e82068c09d0072))) (q (q (w 0x113c22b81d90176 0x1043f4844481c7 0x38c0f187c10472 0x92c01c832f0aea) (w 0x27422b80d1089e 0x9bc13281b68217 0xf2c42e8196821b 0x8cc0af86e7006e)) (q (w 0x1b5c1d8810d1062 0x113c085826504de 0x92c19785750cde 0xde04e803901a2) (w 0xec40b786310899 0x19bc10f803504de 0xb4c224410b8072 0xec34384470cc2)))) (q (q (q (w 0xacc3e081130472 0x110c01b810b03c6 0x92c197857501c6 0x116404e80d10cde) (w 0x118401c844f08ae 0xcbc2ba80ba806f 0x16f415782bf016a 0x113c22b8037015e)) (q (w 0x1f74391409d8072 0xe4447809d0b7a 0x2be01b844f08ae 0x17c02b88bf0cf5) (w 0x11441938015004a 0x93405782af0cde 0x27401c803708b2 0x112446f867a806f))) (q (q (w 0x15e067808d0896 0x45c0f7857f08a1 0x116c224828b089a 0x23601c8459006e) (w 0x234145801f01cd 0x15c01b845b0072 0x2364bf8447002a 0x9344a0801f0515)) (q (w 0x1ec2228459011a 0xd62046c2bb0072 0x276139820904b2 0x111c08b866108b1) (w 0xec01b845b089a 0x234045809d0892 0x108c01c897f0576 0x541da8360811b)))))) (q (q (q (q (q (w 0xc9417040af889a 0x21c02084510482 0x54c07b408780fa 0xc9400a80af00be) (w 0x2be224844d022e 0x250402f884f00b1 0x15c057803d08a2 0xdc22d8325002a)) (q (w 0x108c043875101be 0x111c046800100fa 0xdc22d803912fe 0x108c11d84428073) (w 0x113400a803708b6 0xa201bc0390896 0xf240144039827a 0x73c0e58050807b))) (q (q (w 0x1154148852e80a3 0x15e13c827b04aa 0x8e2043c3cb0051 0xa2046c32f0496) (w 0x8bc27b40af86d6 0xa205dc1c90396 0x1cc401440d18ade 0x39e29c848081c7)) (q (w 0x87c01a83370c95 0x12c00a84f3033a 0xf3431382b88217 0x141429c83210a8e) (w 0x87c01a805f0a82 0x43600a810b06be 0x124c03d81350321 0x42c08680430092)))) (q (q (q (w 0x12c0ad8110821b 0x132410f8035066e 0x42c0c88129021a 0xf3432281928233) (w 0x1324085821f006a 0x442085c0ab021a 0x1ec08588f7016e 0x1b9205bc3370232)) (q (w 0x18c05b410b8096 0x1ec085804b0116 0xb7c0248098821b 0x65c47280eb0cc6) (w 0x42c19b85050ffa 0x19422f4099821a 0x2cc29184c9016e 0x12c4d9811101ce))) (q (q (w 0xf3408583370132 0x1944d5858c80cb 0x26cc07385888133 0x3a2032c0650132) (w 0x4dc431849300d6 0x1f42c589510b12 0x1ae2c689ab00ca 0x2662a780190a5d)) (q (w 0x6c402f81070d89 0x67400a84c909e6 0x1ac1e586a9032e 0x81205bc065067e) (w 0x2dc3c580e7808a 0x31429740e98006 0x65c1da83c70a9e 0x19419f806b01d2))))) (q (q (q (q (w 0x1ac02f40c5802a 0x9400a8065067e 0x4d42648213016e 0x15a02fc0c50926) (w 0x17a4291806303ce 0x19428a8839135a 0x17c014854100d6 0xf1c04c4057816e)) (q (w 0x1ac063405780ae 0x2dc032833f00ae 0xa202bc6fb002a 0x64270405f842a) (w 0x4e009848a80cb 0xa2035c0150579 0x164401440998266 0x31600a81c2816f))) (q (q (w 0x97a074c0150389 0xdc4014410b86aa 0x46600a839e821b 0xf4a08dc25b0051) (w 0x4dc014412d802a 0x4de09d80288267 0x6fa09cc1390051 0xd54189413b802a)) (q (w 0x51e1aa8676827b 0xa20a9c6e10051 0x1a5c01441558e82 0x56e1bb802882b3) (w 0xaa20b6c0150c5d 0x1cfc0144185802a 0x63600a83508317 0xa20c8c355118d)))) (q (q (q (w 0xd5442541a38e02 0x1d603a8028834f 0xb0206bc01501ad 0x5436141ab86aa) (w 0x6be1aa885e835b 0xa20d8c01510fd 0x184401441b58ac6 0x6e63768028836f)) (q (w 0xa207fc0ff0051 0x1a8401441bd8e32 0x7061aa84a8837f 0x17620e1c7cf0051) (w 0x23ec01441c586aa 0x7a62ed80288393 0x2452102c01508e5 0xd543d2420d86aa))) (q (q (w 0x85e00a8908842b 0x254210dc3550c49 0x23d4014422786aa 0x8c61aa8964845f) (w 0x862119c3550ecd 0x540c1421986aa 0x8ee14280288307 0x26d2123c3551381)) (q (w 0x2324014424d86aa 0x9661aa826284af 0xa205ac0b50051 0xa8c014425b924a) (w 0x98e17a802884bf 0xa20bfc01502fd 0x89401442658d52 0x3b60768028844b))))))) (q (q (q (q (q (q (w 0x33213ac0150c19 0x52c01440cd86aa 0x961aa80248297 0xa20f9c1f30051) (w 0x53c014427b85ae 0xa161aa878e829f 0xa2147c3550fd5 0x540d941ed83da)) (q (w 0x7e00f80288367 0xa2149c2fb0051 0xd240144297854a 0x541aa8130853f) (w 0x8f611e80288263 0x30a07ac01501e9 0xd541b140c386aa 0x5260a480288547))) (q (q (w 0x16a152c35b0051 0x154014405b86aa 0x541aa80c68053 0x25140b981f4802b) (w 0x216196808480ab 0x23a063c58309b5 0x842d84173871e 0x1bc001840f0e1a)) (q (w 0x42e311810a8043 0x82154c31f011d 0x23a010c335008a 0x154c04740458426) (w 0x12fc00c84ca855f 0xaee1c9808e8567 0x1f404a875b0405 0xa9215ec02100f6)))) (q (q (q (w 0xf3406d8051050a 0xa960a882bd0042 0x17cc10182c70519 0x1ff40a8819b00b6) (w 0x36c1528069057a 0xa9403485f300be 0x534030405b857a 0x176144805d04da)) (q (w 0x228202dc3cd00b5 0x17e2078105012e 0x4dc0da811b00b9 0x22cc241405d80d2) (w 0x22c010805e80c3 0x1841e682bd00d2 0x312010c02100b6 0x64253405b8226))) (q (q (w 0x135202fc4b3070a 0x4b2030c0cf00ca 0x267c1584065860e 0x31617683ea812f) (w 0x11601283690089 0x41618f827709b1 0x4b6194884d02ad 0xf140a88045020a)) (q (w 0xe042764105827a 0x544096897108ee 0x114082813d078a 0x3b60768292808b) (w 0x23a082c04506fe 0x4b610983690faa 0x1540a6c32d0c9d 0x54409681f51342))))) (q (q (q (q (w 0x4b618b81810426 0x3ac096824f06b9 0x1332075c0a5020a 0xc5c26f809b029a) (w 0x13b416c81188137 0xf941b681ff020b 0x3ac1e2809b0352 0x56c32483690426)) (q (w 0x11407680a5062e 0x114076865302a2 0x13cc329813a8137 0x84c02280ed0136) (w 0x79204dc31703ca 0x41427940eb862e 0x3ac324836d06d2 0xf141f483e504de))) (q (q (w 0x26c0ce81bf014a 0xdfa075c045062e 0x6fc10980eb00b6 0x11418b809b033a) (w 0x67402281bf0ca6 0x2d2022c3170136 0x17bc27a405b909e 0x16a4286409b8672)) (q (w 0x1d540e884d681d7 0x28416682c9019e 0x1f22076c0a5014e 0xe4401280ed0552) (w 0x28405380a5091a 0x41616482cf0372 0x77c29c8211028d 0x69420082cb03c2)))) (q (q (q (w 0x12640828475055a 0x29405380a110a2 0xb2416781b90a4e 0x6e40c28526820b) (w 0x103c18f80ed0592 0x46608283c7059e 0x46429c82111145 0x5fc246411983be)) (q (w 0xf1c207831f0232 0xb3c16481b9020a 0x3b405280a70142 0x3b404741058a4e) (w 0x3b409d88508233 0x5bc05080a7014a 0x31429d412d8c52 0x76c0ce81a1033e))) (q (q (w 0x135c09682cd059e 0x29c0528851020a 0x3b415440c58142 0x4661728118825b) (w 0xd2c12588ff011d 0xb2c09681190a6a 0x20b408cc0ed059a 0x294082822d018a)) (q (w 0x1802050c0a1014e 0x8b405081191332 0x3ac29a40a1820a 0xb2c18f8321064e) (w 0x16c2e840a5859a 0xed401283b90a76 0x6141da818b0a4e 0x78416782c9011e)))))) (q (q (q (q (q (w 0x14e41c680ed0a4e 0x28605084c10b9e 0x28605080a50a65 0x13a039c0730545) (w 0x19c416a404f86be 0x26c19c84cc814b 0x14ac19085288137 0x3160fb82e2814f)) (q (w 0x167a075c0a103c5 0x2842fe40ed8142 0x4660508648820b 0x19f2096c0a10e65) (w 0x28400741478142 0x2e050800a801f 0xa52002c0a10009 0x284240414d8142))) (q (q (w 0x5fe050857682af 0x19020c2c0a10569 0x28412b418b8142 0x6d60508738833f) (w 0xae20dcc0a10e99 0x28405441bf8142 0x47e050811e8153 0x7c2016c0a10059)) (q (w 0x2840ea41d18142 0x216050808483ab 0x28c0bc818b0281 0x28e1e0808e8143) (w 0xcdc0a2804902fd 0x5160fc80048093 0x10ea0bfc08909b5 0x36c1c280c909a6)))) (q (q (q (w 0x88c1fe84ef0a22 0x3cc07a41db9252 0x33c0bf899483bf 0x9c1b9858e819f) (w 0x786031827882ff 0x182070c0e10cb9 0x86400e406182fe 0x1c44bf816b047a)) (q (w 0x10a200ec06104e6 0xd4203803b0d8e 0x195c067808b02ca 0x7425281e701be) (w 0x4f401a81650956 0x59402f806100fa 0x5fc0b1863a82ff 0x24c40e2417f80c2))) (q (q (w 0x6a406a83110462 0x244c0c5805f078e 0x4f40b2806102fe 0x18c35d867a82ff) (w 0x5fc0a0816b0962 0x12940f380610806 0xd40b284ab003a 0x185403e805282ff)) (q (w 0x5fc0308165036e 0x14c033828680a7 0x144368405380c2 0x5fe03080530bd2) (w 0x58c02986fb00c1 0x1f4133416382fe 0x14c01a821f02c6 0x107a0b1c17f00c2))))) (q (q (q (q (w 0x26cc39b839b038e 0x1b4031862b00fa 0x58c030814102fe 0x22dc3f084fa8317) (w 0x18c31588310e6e 0x6f40a0817f00da 0x6de0b1816700c2 0xb6c0e385550845)) (q (w 0x3a20dec027006a 0x9c0de845902ee 0x10ca074c19d0226 0x22f4074851d130e) (w 0xb402b840d019e 0x36401f81110212 0x59c0c581b7001a 0x9c01a81630282))) (q (q (w 0x18c029801d00c2 0xa200ec17f00da 0x642dc83c7027e 0x18c03686cd0bce) (w 0x7401180350806 0x14e030807b00fa 0x1f410f813d0405 0x94a02bc03500c2)) (q (w 0x18402980570266 0x33c14886ee80a7 0x9843f282210962 0x56401480bd04b6) (w 0x7433d8023004e 0x1840b2805f078e 0x15e0508144804f 0x59414880cb0962)))) (q (q (q (w 0x9c385867b00c2 0x1dd4489805f094e 0x1f40b2803500a6 0xd5a013c06100f6) (w 0x1f420f405380da 0x9c029806100f6 0x16b439b822a804f 0x1f403d8027094a)) (q (w 0x74011806102ca 0x16b2029c0e7004f 0x17a443980638f6a 0x594252805300c2) (w 0x66a06cc01d0046 0x5840af8281053a 0x9c03080d900ce 0x594252805309f2))) (q (q (w 0x18a06cc01d0046 0x36401f873700a6 0x1840118165094a 0x642924063803a) (w 0x9c0cd8519078e 0x13e406c803f12e6 0x594252805300c2 0x18a073c01d0046)) (q (w 0x129406c80e70206 0x8e00e802302ca 0x123a031c0db00c1 0x5bc2b440d98032) (w 0x36e0118291003a 0xd410f820d029d 0x594011802700c2 0x12ac0f381e101cf)))))))) (q (q (q (q (q (q (q (w 0x8c01a84030522 0x3a603181650cf6 0x12c40bd81790015 0x1840b280d301d2) (w 0x22a005c063003a 0x9c0b2800b0eea 0x87c106400b80c6 0x34e0b28023006a)) (q (w 0x1d54148817b0961 0x8c03080d501ce 0xbc3ba801d0cf6 0x19e403181650016) (w 0x2e013801d00c2 0x5ec258829101a5 0x59433d82650eaa 0x2c1e6863d0046))) (q (q (w 0xbe00e8061004e 0x71404582070ba9 0x65c0af802f01de 0x7420383cd0336) (w 0x9c030800b04ca 0x8c0b284ab03ce 0x5ec0c24023806a 0x16e406d81a90a0a)) (q (w 0x11142478019083e 0xb42f480cf12e6 0x66c0cb813502be 0x9c030800b003a) (w 0x16ba00cc02300a6 0xfc4c6816501b2 0x6420683c70222 0x184005802300a6)))) (q (q (q (w 0x2c0ae86fa8017 0x660138061003a 0x5941e382510329 0x57405e802700c2) (w 0x17c00c801d0016 0x1592005c1650032 0x2c15983c71162 0x23c005c0610426)) (q (w 0x7607081d48033 0x1600281850e69 0x2c449481db04b6 0x4cc04481590af2) (w 0x943658071076a 0x116c0b8813a8047 0xed40c9819d0016 0x76c2778023098a))) (q (q (w 0xb61118928804f 0x8c26288dd08b5 0x24c0a1819d09de 0x9401381370a02) (w 0x13bc3388216805f 0xd60058385033a 0x8c00080210639 0xd40e484ef0a8e)) (q (w 0x4a405a89290042 0x4012802d004e 0x1242a94001805e 0x3cc2bc40218aba) (w 0x9e19480188047 0x292016c00b055d 0x1c6c2a4402f8be6 0x136c36582b0806b))))) (q (q (q (q (w 0x12601e85f6807f 0xf34427836502d1 0x13ba029c1350aa6 0x31c2a9800b005e) (w 0x9d2017c06700a6 0x14e26284ef02e2 0x5c418f801102e9 0x11e402984db09de)) (q (w 0x116c21d802f098a 0x12c321402f8016 0x154c13f82070aba 0x147c12a802f00ee) (w 0xfe418f852b0006 0x82c11c402f8092 0x12c2ae4049863e 0x1a40da82430092))) (q (q (w 0x14aa017c553005e 0x60a029c00b0146 0x60403384ef018e 0x14ac23c80790782) (w 0x24fc08d86d680bf 0x14a030c4c50726 0xbc02f84c503ee 0x9ec39d854680a7)) (q (w 0x66c0ca819d08b6 0x14c26d807b078e 0x2c01780150016 0x17c494808e80bf) (w 0x17e277800b005e 0xc02f8015016d 0x136c01780090022 0x1312017c00b00a6)))) (q (q (q (w 0xe641c8815303da 0x17e02984db0a3e 0x22c4a982990139 0x1a44bf805d00c2) (w 0x136c03d800900be 0x7fa017c02f00a6 0x2c09840538016 0x17e00580f480bb)) (q (w 0x3da000c0010d95 0x2c16a40618016 0x1e6005813a80c7 0x18c2044c00b054d) (w 0x2c327408f8016 0x27600583848127 0x52051c00b01f9 0x2c18d40158016))) (q (q (w 0x1ae005806a814b 0xaea05bc00b02e5 0x2c0ef40bd8016 0x21c01782a08017) (w 0x8dc02f40c78a02 0x34e2ad802c819f 0x17a06ac31f0031 0x3662ad800112fe)) (q (w 0x31a02fc37300bd 0x15742a980210c5a 0x158402f8019063e 0x34a010c2990002) (w 0x7e000801f03de 0x31e000825f01a5 0x87c0a5855b019d 0x400f8491018e)))))) (q (q (q (q (q (w 0x6010828b005e 0x6000807101b1 0xa200fc1510189 0xe2c11a4021810e) (w 0x161e380048053 0x30a00ec3c50039 0x86c00c402f878a 0x30e1138018810f)) (q (w 0x62062c9370031 0x103418140c783ae 0xb4403040cf85fe 0x5bc03c40618362) (w 0x34e2c4801880f3 0x36647c8025010d 0x27c00b897f0545 0x3040544017866a))) (q (q (w 0x15f2054c10f02d6 0x5c33680a905ce 0x5e03683350166 0x2a624583230921) (w 0x123c1dc839701a9 0x30602880908167 0xb6c02d87110b59 0xbac2458491101a)) (q (w 0x30404e81a31086 0x2cc28382250a0a 0x7cc0578483030e 0x107c04881cd012a) (w 0xc7c00a405b881a 0x16e20f805b071e 0x25c20f83950201 0x12140c6848504c6)))) (q (q (q (w 0x244206831f00b6 0xca400a405b883e 0x5620f838f013a 0x32410f801301f1) (w 0xf43c281f30906 0x25404881cb00b6 0x4e04e841f002a 0x120c06483410249)) (q (w 0x16c01e878503e6 0x107c00a80950396 0x24400984f7013a 0x5604b84848027) (w 0x16e009883f0121 0x13da04ac1010971 0x267a02dc09100b6 0xe5c04a405180a2))) (q (q (w 0x6420f8095872a 0x14420f805b064e 0x44009c0910026 0x25e1c3801880b7) (w 0x2f2057c90f0031 0x9403540b38772 0xb6012802c817b 0x306145828f0519)) (q (w 0x62064c01f0031 0xc3c0aa40d59342 0x38608e809c81b7 0x6ea073c17111d9) (w 0x4c182405d80ba 0x130a009c0110396 0x62074c4c50642 0x9404b40f5868a))))) (q (q (q (q (w 0x68403283f2812f 0x8bc04e406586de 0x76196801c81ef 0x3e609e83730499) (w 0x41207ec3c50dd5 0xb1403141038416 0x43e0e982968213 0x2e2088c3310139)) (q (w 0x2e618485a703f6 0x11ba089c8bf0139 0x40c11c411b864e 0x12d2081c333033e) (w 0x2ce26a84e10166 0x52208ec179025d 0x31206dc0db029a 0x394042412983ae))) (q (q (w 0x2164de8657129a 0x8ca072c29b06a5 0xd423c412f82f6 0x268c40587c4806b) (w 0x340094131866e 0x1c6c23b4013800e 0x68a09ac52909b2 0x1a1c04e4137926e)) (q (w 0x46e08d84768277 0x27209fc97111f9 0x3cc02640dd81ba 0x506079855c809b) (w 0x272021c0430139 0xcdc04e404b8096 0x48e0798122828b 0x2720a5c0f30c41)))) (q (q (q (w 0x3cc0d3414f8f8a 0x5560ab809c82a7 0x2720abc0f3035d 0x17cc04e415d907e) (w 0x586408809c82bf 0x2720b1c8410139 0x25fc04e40fb81f6 0x59e079824682cb)) (q (w 0x2720b5c62d0139 0x3cc042417186e6 0x5ce458809c810b 0x2720bac0f30f79) (w 0x3cc1144177837e 0x5fe11f809c82f7 0xba0c0c0f30479 0x1d6c04e402f81e6))) (q (q (w 0x5e00b809c81e7 0x272028c0510139 0x4c404e412f825e 0x1ce039809c8263) (w 0x16e003800d00b5 0x812009c1cf0025 0x12d204ec4cb026e 0x1b2a09bc4c3031a)) (q (w 0x154c06a41859136 0xcb405c816081ab 0x14e19c80528173 0x32205cc24b0171) (w 0x14c1a241878faa 0xc1c3c381b88317 0x584274846b02da 0x133427a84090496))))))) (q (q (q (q (q (q (w 0x3240c58053063e 0x23cc2a14053830e 0x14c19484d909da 0x2682029c1870192) (w 0x5b60298171030a 0x1540ad81190125 0xc2400980251342 0xed40a8816d065a)) (q (w 0x14e02985b500a6 0x32202ac01f01e9 0x14c0fa80531312 0x2e419f80188193) (w 0x2e602980c9003e 0x81c297808108f9 0x6419f824b0276 0x137c00f80b90a9e))) (q (q (w 0x7c01380c900a6 0x14c0fa80530a82 0x9c0eb8054804f 0x15605a80da80a7) (w 0x7c01381d700bd 0x2060eb800a80bf 0x75c02f80a309c1 0x136c00f84d9004e)) (q (w 0x1a40ee81b48147 0x16dc0c880f30356 0x42401a40698532 0x7c00c80a70136) (w 0x14c013805f03ae 0x20407b80a30256 0x47a01ac027003e 0x4c10f832d01fa)))) (q (q (q (w 0x4c2029c32d078a 0x10e107804301ba 0x91410580fb069d 0x3aa02fc32d0616) (w 0x3940a680f30e56 0x2252040c15d02aa 0x20430140a3862a 0x10c0b088350146)) (q (w 0x47c125832d02a2 0x2ec02f81470cde 0x27c01a8027043e 0x222021c035065a) (w 0x136426684e10652 0xca409f4081803e 0x14c04d80810032 0x10c0eb801f027a))) (q (q (w 0xcb404f8027006a 0x26fc0594043806a 0xd409e801d02a2 0x39c22840538086) (w 0x20419381348103 0x4ac00c840912f2 0x75c00f801d00a6 0xd409e8043004e)) (q (w 0xf419d8034803f 0x92c017401f803e 0x72c02d80ce804f 0x38418c402f839e) (w 0x7c09b40358222 0x14e0eb80b68087 0x12d4074884f0139 0x260c05b405b803e))))) (q (q (q (q (w 0x30a040c35f09b2 0x90c024408986be 0x29c019818f01da 0x5c1af81450112) (w 0x5fc0af80770096 0x60c1a2403380b6 0x26c034821b0032 0xcc0b8808102d6)) (q (w 0x5fc0af807706be 0xce0a2809f00b6 0x23405182f9029d 0x51402581730496) (w 0x1eb407540498066 0x3aa02dc0e5029a 0x1a6072814d056e 0xebc1d9826b01d5))) (q (q (w 0xbe417881630492 0x5dc0bc805b0c86 0x5c403f8145024a 0xca02dc11300be) (w 0x7642f6405f81f2 0x82c08280f10c06 0x92c00b808d02c2 0x12c024803302fe)) (q (w 0x4bc02d401780be 0x124019804b002e 0x25140f540178346 0x5c0a0801f0b16) (w 0xd7c0a080c28067 0x1c40814049802e 0x12e199803d0026 0x22e403381390045)))) (q (q (q (w 0x5c02587990047 0x12401e80130066 0x165c069404b8666 0x5c0a0804b00da) (w 0x8a025c03306be 0x4c02580470082 0xccc00b8049007a 0x48400b40138066)) (q (w 0x89c04f402386be 0x1942a14033865e 0x1504125809f004e 0xcc027832909b2) (w 0xd7c009832f002e 0x8e09480138046 0x5c00f84c5064a 0xce0c684ec804f))) (q (q (w 0x8a020c1d70561 0x5c00f84c30652 0xd3c0ba83008047 0x82c185824504e2) (w 0x1c4080815300d2 0x213c03f801704e6 0x11e009832f013e 0x102019c0330999)) (q (w 0x4c04080170282 0x1c40b382888083 0x1fc020821b0532 0x68c0098017004e) (w 0x13b41948032804f 0x1e44334033802e 0x7440a384310296 0x21412e80470136)))))) (q (q (q (q (q (w 0x1fc09e824b002e 0x8c10f80bb0066 0x4e0d180270026 0x131423381170359) (w 0x5e00f84b7096a 0x1cc011c07104b1 0x1dc0c140278026 0x13644c3842a8067)) (q (w 0x10600984df09a2 0xb611380130059 0xb4009855300a5 0x25c43078182808f) (w 0x1364063821b00e2 0x7c02384c309da 0xb40eb80130aa6 0x2264387402d81ee))) (q (q (w 0x11e14c80b500e2 0x136a00bc0170059 0x4c06a40418082 0x252401585548093) (w 0x26041e081f50b6a 0x48c2a9801912b2 0xfc020802d0026 0x31c00985530092)) (q (w 0x9a2015c0130aa6 0x10fc2b0894f0b4a 0x9a201fc02b005a 0x90403040418c1e) (w 0x1394276842d1222 0x19cc009855309de 0x11c31b81888093 0xf5c14c80710516)))) (q (q (q (w 0x11e009838f072a 0xfc02380410091 0x14f401680170056 0x5c015803f008e) (w 0x4c00f87fe802f 0xb6009806a8057 0xac201fc21b03d5 0x9404b84df044e)) (q (w 0x744b389788083 0x4f44df840b0236 0xcfc02080170026 0x312020c0410026) (w 0xd2015c1d70056 0x47415b800f0232 0x4bc00b80270532 0x102007c0410056))) (q (q (w 0x9e007821b018e 0x5c44bc86850815 0x4c013811b137e 0x10a007c00f07ae) (w 0x9e009800f11f2 0x1040eb802d001d 0x55c01985928057 0x5ec27684d90c1e)) (q (w 0xac10d838f00e2 0x10400781d70026 0x38c00b400f804e 0xc9c00a400f801e) (w 0x4c27b84ff072a 0x3400888b307ae 0x7c00784b9000e 0x3a009c099001f))))) (q (q (q (q (w 0x37c0074015879a 0x7e03e800e802f 0x3a013c07b001d 0x66c007402b8332) (w 0xce099800e805b 0x3a01ac1a9001d 0x1d4007404182b2 0x11e423800e8087)) (q (w 0x3a024c0ff001d 0x257c007404b8386 0x14e0b2800e809f 0x3a02dc63b001d) (w 0x334007405f843a 0x1960a1800e80c3 0x3a034c2dd001d 0xa140074073817e))) (q (q (w 0x1de0f6800e80eb 0x3a03cc0cb001d 0x84007407b8302 0x1f612d800e8043) (w 0x3a03fc0a1001d 0x15c007408192e6 0x16002800e80af 0x12000c001001d)) (q (w 0x6940314005806a 0x3e25b84670996 0x195c184805f04c1 0x145c468827c806b) (w 0x4b202fc97d0882 0xa6403f86170382 0x21d4048807480c7 0x18400a8053009a)))) (q (q (q (w 0x1bc0c480c080c3 0x24dc05e406f8006 0x134004802280eb 0x8e02980610b26) (w 0x14c02e833b121d 0x186011805d802a 0x14c4218141010d 0x244016407f804a)) (q (w 0x854057402d8102 0xc40458073009e 0x19441480ef038a 0x1fc016801700b6) (w 0x54011802500a6 0x19c026808a802b 0x14c03080150012 0xa641044009808e))) (q (q (w 0x5e0378008802b 0x92c005402380ba 0xccc19e8025062a 0xe4400480530046) (w 0x233a005c0170376 0x23e400c83b700be 0x22c01d804f0436 0xcf402b801500f2)) (q (w 0x2f200ac06d0116 0xcf400180c1042a 0x54036808b0036 0xe02980090016) (w 0x122c19580b7083d 0x94013801f00a6 0x1b5c06c40098006 0x2e09e801d0216))))))))) (q (q (q (q (q (w 0x1d40278063007d 0x14c47c80830016 0xc0048025004e 0x14c113806a8007) (w 0x6ca001c003004a 0x11c001400982de 0xbbc0fe802a8007 0x5f446d80130096)) (q (w 0x7a414f814900d2 0x2e01c810d007a 0x38a009c23b028d 0x23c23340158006) (w 0x1dec00040178996 0x640480008037 0x14c27680ad0555 0xf419d84b709ca))) (q (q (w 0x1b3403d401f8006 0x14c03e80430fca 0x8e001803300b6 0x9e02080ab0555) (w 0x13c272805300e2 0x1b34013402b8006 0x13c02d802b0042 0xc01984e500a6)) (q (w 0xa42a3401f803e 0x401b4027824e 0xc02980e3003e 0x434009800a8003) (w 0x202402c400b8006 0x239c00580191252 0x23e4071801f0002 0x3a000c00300a6)))) (q (q (q (w 0x3a009c00300aa 0x131408b80130016 0xc02980e30002 0x6c0294001803e) (w 0xc01e833b0006 0x2e0008107003e 0x3e029877b004d 0x14c007877b08b5)) (q (w 0xd40ba834c801f 0x14c184810f008a 0x2462009c32d0006 0x6402980d7022a) (w 0x9c02c80a4804f 0x2c0dd800f0026 0x41c00f805311f2 0x14a005c00106ce))) (q (q (w 0x3e26484491316 0x740ad864d0125 0x131400b832d0612 0x41c00584c9001e) (w 0x600f80030002 0xcc02982010035 0x2c4002400b8006 0x1b417b80410092)) (q (w 0x8c00588b90042 0xc03b803300b6 0xc000801f01a2 0x1b340048168800b) (w 0xcc02d800b0042 0x7c002800300a6 0xc0d180150002 0x2001c1cf0003))))) (q (q (q (w 0x7340004005800e 0x260068000800f 0x2005c0110001 0xa0c271400d812a) (w 0x141c18382250a0a 0x124401283b9005e 0xc00084fb09fe 0x140058009000e)) (q (w 0x13fc00680a90032 0x400580050012 0xc02880188007 0x1405484ff001a) (w 0x13c004800b0002 0x3400c83b50e06 0x14c00084ff0652 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h112 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1839 98),(R u63 Z3242 63),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u142 142),Z2205,Z3982,(R (R Z695 u16 16) u142 142)⟩,⟨Z1165,(R u117 Z2750 117),Z4096,Z1165⟩,⟨Z1447,Z3015,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z130 65),(R Z1979 u167 167),Z3670,(R u65 Z130 65)⟩,⟨(R u82 Z909 82),(R Z2273 u76 76),Z4021,(R u82 Z909 82)⟩,⟨(R (R Z1229 u72 72) u96 96),(R u63 Z2811 63),Z4121,(R (R Z1229 u72 72) u96 96)⟩,⟨Z1504,(R Z3094 u188 188),Z1504,Z1504⟩⟩,⟨⟨(R u79 Z341 79),Z2021,(R Z3917 u72 72),(R u79 Z341 79)⟩,⟨(R u82 Z1007 82),(R u112 (R u80 Z2479 80) 112),Z4043,(R u82 Z1007 82)⟩,⟨Z1286,(R Z2884 u184 184),(R Z4156 u115 115),Z1286⟩,⟨(R (R Z1630 u16 16) u160 160),(R u63 Z3140 63),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z2116 u109 109),(R Z3939 u76 76),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z1070,Z2692,Z4064,Z1070⟩,⟨Z1375,Z2957,Z1375,Z1375⟩,⟨(R u98 Z1742 98),Z3222,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1875 u53 53),(R u63 Z3246 63),(R u65 Z28 65)⟩,⟨(R u79 Z761 79),(R (R Z2219 u111 111) u123 123),Z3992,(R u79 Z761 79)⟩,⟨(R Z1176 u95 95),(R u117 Z2781 117),Z4103,(R Z1176 u95 95)⟩,⟨Z1479,(R u63 Z3023 63),Z1479,Z1479⟩⟩,⟨⟨(R u1 Z200 1),Z1985,(R Z3900 u72 72),(R u1 Z200 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2302 u173 173),Z4027,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,(R u63 Z2824 63),(R (R Z4127 u109 109) u115 115),Z1235⟩,⟨Z1535,Z3113,Z1535,Z1535⟩⟩,⟨⟨Z345,Z2043,(R Z3923 u76 76),Z345⟩,⟨Z1023,(R u98 (R u82 Z2577 82) 98),Z4048,Z1023⟩,⟨(R u82 Z1325 82),Z2904,Z4164,(R u82 Z1325 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u127 (R u117 Z3161 117) 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u79 Z551 79),(R u98 Z2154 98),(R Z3945 u78 78),(R u79 Z551 79)⟩,⟨(R u82 Z1109 82),(R u117 Z2727 117),(R (R Z4069 u96 96) u109 109),(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2961 u123 123),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1777,(R Z3227 u128 128),Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1900 u109 109),(R u63 Z3265 63),(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2233,(R Z4006 u115 115),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1181 u95 95),(R u117 Z2788 117),Z4110,(R Z1181 u95 95)⟩,⟨(R Z1494 u95 95),(R u63 Z3030 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1997,(R Z3906 u72 72),(R u65 Z233 65)⟩,⟨Z951,(R u112 Z2369 112),Z4032,Z951⟩,⟨Z1267,(R u127 Z2841 127),(R Z4132 u109 109),Z1267⟩,⟨(R u63 Z1560 63),(R (R Z3120 u123 123) u128 128),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2060 u72 72),(R Z3928 u76 76),(R u65 Z443 65)⟩,⟨(R u117 Z1053 117),Z2603,Z4053,(R u117 Z1053 117)⟩,⟨Z1341,(R Z2910 u128 128),Z1341,Z1341⟩,⟨(R u98 Z1730 98),(R Z3198 u190 190),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u79 Z557 79),Z2166,(R Z3950 u78 78),(R u79 Z557 79)⟩,⟨Z1126,(R u117 Z2734 117),(R Z4076 u96 96),Z1126⟩,⟨Z1400,Z2992,Z1400,Z1400⟩,⟨(R Z1795 u115 115),(R u63 Z3234 63),(R Z1795 u115 115),(R Z1795 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1942 98),(R u63 Z3271 63),(R u65 Z126 65)⟩,⟨(R u82 Z902 82),(R u112 Z2255 112),Z4016,(R u82 Z902 82)⟩,⟨Z1192,Z2795,(R Z4114 u109 109),Z1192⟩,⟨Z1498,(R u63 Z3037 63),Z1498,Z1498⟩⟩,⟨⟨Z262,(R Z2008 u111 111),(R (R Z3912 u72 72) u115 115),Z262⟩,⟨(R Z969 u115 115),(R u63 Z2399 63),Z4037,(R Z969 u115 115)⟩,⟨Z1277,Z2859,Z4150,Z1277⟩,⟨(R u63 Z1571 63),(R u63 Z3127 63),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z450 65),Z2094,(R (R Z3934 u76 76) u115 115),(R u65 Z450 65)⟩,⟨Z1063,Z2647,(R Z4059 u115 115),Z1063⟩,⟨(R Z1366 u155 155),Z2945,(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R u98 Z1736 98),Z3208,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z628,(R Z2195 u171 171),(R Z3957 u78 78),Z628⟩,⟨(R Z1155 u151 151),(R u117 Z2746 117),Z4082,(R Z1155 u151 151)⟩,⟨Z1424,Z3003,Z1424,Z1424⟩,⟨(R u98 Z1827 98),(R u63 Z3238 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1840 98),(R u63 Z3243 63),(R u65 Z25 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2211,Z3984,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1167,(R u117 Z2751 117),Z4098,Z1167⟩,⟨(R Z1470 u157 157),Z3016,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z139,(R Z1982 u167 167),(R (R Z3895 u72 72) u76 76),Z139⟩,⟨(R u82 Z910 82),(R Z2297 u173 173),Z4022,(R u82 Z910 82)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u63 Z2814 63),Z4122,(R (R Z1232 u72 72) u96 96)⟩,⟨Z1510,(R Z3096 u188 188),Z1510,Z1510⟩⟩,⟨⟨Z342,(R u112 Z2039 112),(R (R Z3918 u76 76) u78 78),Z342⟩,⟨(R u82 Z1009 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z4044 u115 115),(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),Z2891,(R Z4157 u115 115),(R u82 Z1316 82)⟩,⟨(R (R Z1631 u16 16) u160 160),(R u127 Z3151 127),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩,⟨⟨Z512,(R u98 Z2145 98),(R Z3942 u78 78),Z512⟩,⟨(R u18 Z1082 18),Z2693,(R Z4066 u96 96),(R u18 Z1082 18)⟩,⟨Z1381,Z2958,Z1381,Z1381⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z3224 u128 128),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u117 Z1881 117),(R (R u63 Z3247 63) u191 191),(R u65 Z29 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z3994,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1177 u95 95),(R u117 Z2782 117),(R Z4104 u109 109),(R Z1177 u95 95)⟩,⟨Z1490,(R u63 Z3024 63),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z227 65),Z1988,(R Z3902 u72 72),(R u65 Z227 65)⟩,⟨Z917,Z2329,(R Z4028 u115 115),Z917⟩,⟨Z1248,(R u63 Z2826 63),(R Z4129 u109 109),Z1248⟩,⟨(R (R Z1547 u78 78) u96 96),Z3117,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z346 79),(R u112 Z2045 112),(R Z3924 u76 76),(R u79 Z346 79)⟩,⟨(R Z1046 u53 53),(R u98 (R u82 Z2583 82) 98),Z4049,(R Z1046 u53 53)⟩,⟨(R u82 Z1329 82),(R Z2906 u128 128),Z4165,(R u82 Z1329 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u127 Z3163 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z554,(R u98 Z2157 98),(R (R Z3946 u78 78) u96 96),Z554⟩,⟨(R u82 Z1113 82),(R u117 Z2730 117),(R Z4072 u96 96),(R u82 Z1113 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2964 u123 123),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1779,(R Z3229 u128 128),Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1932 98),(R u63 Z3266 63),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2250 112),Z4010,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R u117 Z2789 117),Z4111,Z1182⟩,⟨(R Z1495 u95 95),(R u63 Z3031 63),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z2003,(R Z3907 u72 72),(R u65 Z237 65)⟩,⟨Z960,(R (R Z2380 u78 78) u109 109),Z4033,Z960⟩,⟨Z1268,(R u127 (R u117 Z2846 117) 127),(R Z4142 u115 115),Z1268⟩,⟨(R u63 Z1562 63),(R (R Z3122 u123 123) u128 128),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z446 65),Z2064,(R Z3929 u76 76),(R u65 Z446 65)⟩,⟨Z1057,(R Z2615 u179 179),Z4054,Z1057⟩,⟨Z1350,(R Z2911 u128 128),Z1350,Z1350⟩,⟨(R u98 Z1731 98),(R Z3199 u190 190),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z558,Z2170,(R (R Z3951 u78 78) u109 109),Z558⟩,⟨Z1129,(R u117 Z2735 117),(R Z4077 u96 96),Z1129⟩,⟨Z1401,Z2994,Z1401,Z1401⟩,⟨(R Z1796 u115 115),(R u63 Z3235 63),(R Z1796 u115 115),(R Z1796 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1943 98),(R u63 Z3273 63),(R u65 Z127 65)⟩,⟨(R u82 Z903 82),Z2257,Z4017,(R u82 Z903 82)⟩,⟨Z1202,Z2799,Z4117,Z1202⟩,⟨(R Z1499 u95 95),Z3071,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨Z300,(R Z2009 u111 111),(R Z3914 u72 72),Z300⟩,⟨(R u82 Z997 82),(R u112 Z2472 112),Z4038,(R u82 Z997 82)⟩,⟨Z1280,(R Z2880 u184 184),Z4152,Z1280⟩,⟨(R (R Z1627 u16 16) u160 160),(R u63 Z3128 63),(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩⟩,⟨⟨(R u65 Z452 65),Z2106,(R Z3936 u76 76),(R u65 Z452 65)⟩,⟨(R u117 Z1064 117),Z2652,Z4061,(R u117 Z1064 117)⟩,⟨(R Z1367 u155 155),Z2946,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u98 Z1737 98),Z3209,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u79 Z656 79),(R Z2196 u171 171),(R Z3958 u78 78),(R u79 Z656 79)⟩,⟨Z1158,(R u117 Z2747 117),(R Z4084 u109 109),Z1158⟩,⟨Z1429,Z3004,Z1429,Z1429⟩,⟨(R u98 Z1828 98),(R u63 Z3239 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1850,(R u63 Z3244 63),(R u65 Z26 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2217 u111 111) u123 123),Z3986,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1171,(R u117 Z2752 117),Z4100,Z1171⟩,⟨(R Z1471 u157 157),Z3017,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z1983 u167 167),(R (R Z3896 u72 72) u78 78),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z912 82),(R Z2299 u173 173),Z4023,(R u82 Z912 82)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u63 Z2815 63),Z4123,(R (R Z1233 u72 72) u96 96)⟩,⟨Z1516,Z3111,Z1516,Z1516⟩⟩,⟨⟨(R u79 Z343 79),Z2040,(R Z3921 u76 76),(R u79 Z343 79)⟩,⟨(R u82 Z1010 82),Z2488,Z4046,(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z2897,Z4162,(R u82 Z1319 82)⟩,⟨(R (R Z1632 u16 16) u160 160),(R u127 (R u117 Z3152 117) 127),(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩⟩,⟨⟨Z522,(R u98 Z2148 98),(R Z3943 u78 78),Z522⟩,⟨(R u82 Z1103 82),(R Z2696 u115 115),(R Z4067 u96 96),(R u82 Z1103 82)⟩,⟨(R Z1388 u95 95),(R Z2959 u123 123),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1746,(R Z3225 u128 128),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1882,(R u127 Z3254 127),(R u65 Z30 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2222 u111 111) u123 123),Z3996,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1179 u95 95),(R u117 Z2783 117),Z4107,(R Z1179 u95 95)⟩,⟨Z1492,(R u63 Z3025 63),Z1492,Z1492⟩⟩,⟨⟨(R u65 Z231 65),Z1990,(R (R Z3903 u72 72) u96 96),(R u65 Z231 65)⟩,⟨Z935,Z2339,Z4030,Z935⟩,⟨Z1262,(R u127 (R u117 Z2834 117) 127),(R Z4130 u109 109),Z1262⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z3118 u123 123) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R Z349 u72 72),(R u112 Z2051 112),(R (R Z3925 u76 76) u96 96),(R Z349 u72 72)⟩,⟨Z1051,(R u98 (R u82 Z2586 82) 98),(R Z4050 u96 96),Z1051⟩,⟨(R u82 Z1331 82),(R Z2907 u128 128),Z4166,(R u82 Z1331 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u127 (R u117 Z3165 117) 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u79 Z555 79),(R u98 Z2158 98),(R Z3948 u78 78),(R u79 Z555 79)⟩,⟨(R u82 Z1115 82),(R u117 Z2732 117),(R (R Z4073 u96 96) u115 115),(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2965,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1781,(R u63 Z3232 63),Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1936 98),(R u63 Z3268 63),(R u65 Z115 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2252,Z4012,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1190,Z2793,Z4112,Z1190⟩,⟨(R Z1496 u95 95),(R u63 Z3035 63),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2005 u111 111),(R (R Z3908 u72 72) u109 109),(R u65 Z238 65)⟩,⟨(R Z966 u115 115),(R u63 Z2394 63),Z4034,(R Z966 u115 115)⟩,⟨Z1273,(R u127 (R u117 Z2847 117) 127),Z4146,Z1273⟩,⟨(R u63 Z1566 63),Z3124,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z447 65),Z2076,(R (R Z3930 u76 76) u109 109),(R u65 Z447 65)⟩,⟨(R u117 Z1058 117),(R Z2619 u179 179),(R Z4055 u109 109),(R u117 Z1058 117)⟩,⟨(R Z1363 u155 155),Z2912,(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨(R u98 Z1732 98),(R Z3200 u190 190),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R Z562 u76 76),(R Z2191 u171 171),(R Z3954 u78 78),(R Z562 u76 76)⟩,⟨(R Z1153 u151 151),(R u117 Z2736 117),(R Z4078 u96 96),(R Z1153 u151 151)⟩,⟨Z1404,Z2995,Z1404,Z1404⟩,⟨(R Z1798 u115 115),(R u63 Z3236 63),(R Z1798 u115 115),(R Z1798 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1948 98),Z3525,(R u65 Z128 65)⟩,⟨(R u82 Z906 82),(R u112 Z2261 112),Z4018,(R u82 Z906 82)⟩,⟨Z1212,Z2805,(R Z4118 u115 115),Z1212⟩,⟨Z1500,(R Z3092 u188 188),Z1500,Z1500⟩⟩,⟨⟨Z310,(R Z2010 u111 111),(R Z3915 u72 72),Z310⟩,⟨(R u82 Z998 82),(R u112 (R u80 Z2474 80) 112),Z4039,(R u82 Z998 82)⟩,⟨Z1282,(R Z2881 u184 184),(R Z4154 u115 115),Z1282⟩,⟨(R Z1628 u160 160),(R u63 Z3136 63),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨Z455,(R Z2112 u109 109),(R Z3937 u76 76),Z455⟩,⟨(R u117 Z1065 117),Z2690,Z4062,(R u117 Z1065 117)⟩,⟨Z1369,Z2947,Z1369,Z1369⟩,⟨(R u98 Z1739 98),Z3211,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z658 79),Z2198,(R Z3959 u78 78),(R u79 Z658 79)⟩,⟨Z1161,(R u117 Z2748 117),Z4090,Z1161⟩,⟨(R (R Z1441 u76 76) u96 96),Z3007,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u98 Z1836 98),(R u63 Z3240 63),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1852,(R u63 Z3245 63),(R u65 Z27 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2218 u111 111),(R Z3988 u96 96),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1174,Z2753,Z4102,Z1174⟩,⟨Z1478,(R u63 Z3019 63),Z1478,Z1478⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z1984 u167 167),(R Z3899 u72 72),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z914 82),(R Z2300 u173 173),(R Z4024 u109 109),(R u82 Z914 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R u63 Z2823 63),(R Z4126 u109 109),(R (R Z1234 u72 72) u96 96)⟩,⟨Z1533,Z3112,Z1533,Z1533⟩⟩,⟨⟨(R u79 Z344 79),(R u112 Z2042 112),(R Z3922 u76 76),(R u79 Z344 79)⟩,⟨(R u82 Z1011 82),(R Z2538 u115 115),Z4047,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z2901,Z4163,(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u127 Z3154 127),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z550 79),(R u98 Z2151 98),(R Z3944 u78 78),(R u79 Z550 79)⟩,⟨(R u82 Z1107 82),(R Z2697 u115 115),(R Z4068 u96 96),(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2960 u123 123),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1763,(R Z3226 u128 128),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u117 Z1894 117),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,(R Z3998 u109 109),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1180 u95 95),(R u117 Z2787 117),(R Z4108 u115 115),(R Z1180 u95 95)⟩,⟨Z1493,(R u63 Z3029 63),Z1493,Z1493⟩⟩,⟨⟨(R u65 Z232 65),Z1991,(R Z3905 u72 72),(R u65 Z232 65)⟩,⟨Z948,(R u112 Z2367 112),Z4031,Z948⟩,⟨Z1264,(R u127 Z2840 127),(R Z4131 u109 109),Z1264⟩,⟨(R u63 Z1557 63),(R (R Z3119 u123 123) u128 128),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z437 65),(R u112 Z2054 112),(R Z3927 u76 76),(R u65 Z437 65)⟩,⟨Z1052,(R u98 (R u82 Z2587 82) 98),Z4052,Z1052⟩,⟨(R u82 Z1332 82),(R Z2909 u128 128),Z4167,(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3177,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u79 Z556 79),(R u98 Z2160 98),(R Z3949 u78 78),(R u79 Z556 79)⟩,⟨(R u82 Z1120 82),(R u117 Z2733 117),(R Z4075 u96 96),(R u82 Z1120 82)⟩,⟨Z1394,Z2966,Z1394,Z1394⟩,⟨Z1790,(R u63 Z3233 63),Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1937 98),(R u63 Z3269 63),(R u65 Z125 65)⟩,⟨(R u82 Z901 82),(R u112 Z2254 112),Z4014,(R u82 Z901 82)⟩,⟨Z1191,Z2794,Z4113,Z1191⟩,⟨(R Z1497 u95 95),(R u63 Z3036 63),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2006 u111 111),(R Z3911 u72 72),(R u65 Z239 65)⟩,⟨(R Z967 u115 115),(R u63 Z2396 63),(R Z4035 u96 96),(R Z967 u115 115)⟩,⟨Z1274,(R u127 Z2852 127),Z4148,Z1274⟩,⟨(R u63 Z1568 63),(R u63 Z3125 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u65 Z449 65),Z2093,(R Z3933 u76 76),(R u65 Z449 65)⟩,⟨(R u117 Z1059 117),(R Z2620 u179 179),Z4058,(R u117 Z1059 117)⟩,⟨(R Z1364 u155 155),(R Z2935 u185 185),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R u98 Z1735 98),(R Z3201 u190 190),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z618,(R Z2193 u171 171),(R (R Z3955 u78 78) u115 115),Z618⟩,⟨(R Z1154 u151 151),(R u117 Z2739 117),Z4080,(R Z1154 u151 151)⟩,⟨Z1413,Z2997,Z1413,Z1413⟩,⟨(R u98 Z1826 98),(R u63 Z3237 63),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1958,Z3613,(R u65 Z129 65)⟩,⟨(R u82 Z907 82),(R u112 Z2266 112),(R Z4019 u96 96),(R u82 Z907 82)⟩,⟨Z1215,Z2806,Z4120,Z1215⟩,⟨Z1503,(R Z3093 u188 188),Z1503,Z1503⟩⟩,⟨⟨(R u79 Z340 79),Z2011,(R Z3916 u72 72),(R u79 Z340 79)⟩,⟨(R u82 Z1000 82),(R u112 (R u80 Z2476 80) 112),(R Z4040 u109 109),(R u82 Z1000 82)⟩,⟨Z1285,(R Z2883 u184 184),(R Z4155 u115 115),Z1285⟩,⟨(R (R Z1629 u16 16) u160 160),(R u63 Z3137 63),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R Z2115 u109 109),(R Z3938 u76 76),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u117 Z1069 117),Z2691,Z4063,(R u117 Z1069 117)⟩,⟨Z1370,Z2948,Z1370,Z1370⟩,⟨(R u98 Z1740 98),Z3220,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),Z2200,(R Z3960 u78 78),(R (R Z669 u78 78) u109 109)⟩,⟨Z1162,(R u117 Z2749 117),(R Z4092 u115 115),Z1162⟩,⟨(R (R Z1446 u76 76) u96 96),Z3013,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u98 Z1837 98),(R u63 Z3241 63),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
