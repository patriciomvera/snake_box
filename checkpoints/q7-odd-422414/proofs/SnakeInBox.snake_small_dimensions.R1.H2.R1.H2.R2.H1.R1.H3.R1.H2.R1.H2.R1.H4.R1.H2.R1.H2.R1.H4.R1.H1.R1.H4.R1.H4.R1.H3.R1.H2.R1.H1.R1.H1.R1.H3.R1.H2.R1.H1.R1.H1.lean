import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15033172032) (lf 155655) (lf 155655)) (lf 4094009357) (lf 62128917192721) (lf 136905641074869)) (node (node (lf 11745222791) (lf 16242221170) (lf 11745222791) (lf 11745222791)) (lf 133603213631667) (lf 66526963769431) (lf 3350935)) (node (lf 972878684850667656) (lf 103916399648939) (lf 6510338079) (lf 95667712540696)) (node (lf 1417379) (lf 14430052551) (lf 129207851638955) (lf 14631067738))) (node (node (node (lf 4765048839) (lf 1876035) (lf 4765048839) (lf 4765048839)) (lf 4058562945784431853582) (lf 132506252353681) (lf 576527280542253112)) (node (node (lf 3422740499) (lf 16107143280) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 136903762043033) (lf 3326259)) (node (lf 120409073868947) (lf 68723570860077) (lf 15101296856) (lf 10940022812)) (node (lf 96218610196615) (lf 14564335817) (lf 1080994218402152620) (lf 100067235512366))) (node (node (node (lf 110511187435657) (lf 14362124374) (lf 110511187435657) (lf 110511187435657)) (lf 26941189333009) (lf 8929206032956583854226) (lf 68727732084797)) (node (lf 117108257235091) (lf 12416639143) (lf 121510733439179) (lf 3342697)) (node (lf 990895282651824268) (lf 4228309039) (lf 1941733) (lf 286750)) (node (lf 15637815465) (lf 129207314768011) (lf 4722875450107657584688) (lf 102266795671606))) (node (node (node (lf 7453250302387237781643) (lf 14630748250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 52232775721031) (lf 909375)) (node (lf 118207768879239) (lf 66524816023593) (lf 68725718605853) (lf 102264245534736)) (node (lf 53328528777233) (lf 1663171) (lf 108807456308923179341512744) (lf 16241279006)) (node (lf 129205167038635) (lf 15906513101) (lf 549502933931802674) (lf 13087752250)))) (node (node (node (node (lf 1138823) (lf 15704342592) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 15101206729) (lf 2040023)) (node (node (lf 2951695242168969052168) (lf 1876092) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1482805) (lf 66526963769429) (lf 3227941)) (node (lf 50029859676187) (lf 846779546229620890) (lf 1843297) (lf 13087473688)) (node (lf 1876137) (lf 963880284776317062) (lf 129207784521898) (lf 835619))) (node (node (node (lf 10134610055) (lf 15704342595) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 63228026216531) (lf 1121530463204868280)) (node (lf 14161191059) (lf 16443220149) (lf 136904298930377) (lf 3227973)) (node (lf 981886983751221386) (lf 68723839311917) (lf 1859683) (lf 10469507100)) (node (lf 819747502366670982) (lf 15638012041) (lf 7584211047) (lf 13087653934))) (node (node (node (lf 2885787659) (lf 131955757547606) (lf 2885787659) (lf 2885787659)) (lf 35737416605713) (lf 6241853525) (lf 4722929499901061333084)) (node (lf 117108525703317) (lf 12282388631) (lf 120960977617098) (lf 3285391)) (node (lf 35736342749213) (lf 35738222010417) (lf 57731273252903) (lf 12482723870)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 132506789224625) (lf 117659958689846))) (node (node (node (lf 95118293082253) (lf 128657893703776) (lf 95118293082253) (lf 95118293082253)) (lf 63225610018867) (lf 423386199232135190) (lf 8658067569)) (node (lf 963870386017198226) (lf 101717107875993) (lf 123709890978005) (lf 117657408552976)) (node (lf 53330676293649) (lf 1646787) (lf 1117024664621449384) (lf 11678277678)) (node (lf 129205167022219) (lf 14027415695) (lf 16309313747) (lf 12483076154)))) (node (node (node (node (lf 1204363) (lf 1015872) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 15101206673) (lf 1761463)) (node (node (lf 114910844559503) (lf 16643981414) (lf 114910844559503) (lf 114910844559503)) (lf 7852171315) (lf 53332287234073) (lf 3162407)) (node (lf 32437673615371) (lf 846779546229620890) (lf 53332555800657) (lf 15369175064)) (node (lf 1026919682631073954) (lf 5973352521) (lf 68726792478765) (lf 16107044899))) (node (node (node (lf 13355901063) (lf 16241279043) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 133605361361107) (lf 8389615675)) (node (lf 12013756563) (lf 31339772698647) (lf 9150593986187843240136) (lf 3342663)) (node (lf 86322065875085) (lf 103916399599773) (lf 1053967672365564066) (lf 123155772080156)) (node (lf 7046832169) (lf 12175328511995280900106) (lf 7449927727) (lf 11677769774))) (node (node (node (lf 9597722763) (lf 123159932829786) (lf 9597722763) (lf 9597722763)) (lf 62126769446929) (lf 14832804051) (lf 1056891)) (node (lf 30238650343447) (lf 35737953558581) (lf 120410617757850) (lf 3187075)) (node (lf 53328528793625) (lf 4722659250934311682080) (lf 495453140528414758) (lf 14362001438)) (node (lf 58827831894059) (lf 7315628109) (lf 132506722107568) (lf 12214648886))) (node (node (node (lf 1171471) (lf 15033401440) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 14430134471) (lf 8658034785)) (node (lf 3246879176145877778452) (lf 1116994424494424216) (lf 121510733389981) (lf 128652524994576)) (node (lf 417827) (lf 1876169) (lf 61030211084331) (lf 524323)) (node (lf 1417261) (lf 13960298638) (lf 2007157) (lf 131953878499386)))) (node (node (node (node (lf 1597587) (lf 14631329882) (lf 1597587) (lf 1597587)) (lf 61026184060971) (lf 132505178579089) (lf 66528305946681)) (node (node (lf 936845489248256140) (lf 136355146301546) (lf 936845489248256140) (lf 936845489248256140)) (lf 7852236853) (lf 123709622509769) (lf 3326251)) (node (lf 120407060603027) (lf 35738222026797) (lf 4722803383716452892704) (lf 133051108442136)) (node (lf 30239724199943) (lf 14027399367) (lf 110016824881924623227781164) (lf 16643981347))) (node (node (node (lf 84122371432583) (lf 1015875) (lf 84122371432583) (lf 84122371432583)) (lf 96218677297294) (lf 133605361344659) (lf 8255266907)) (node (lf 1220629) (lf 279253966913847318) (lf 4501428942933745877066) (lf 3318163)) (node (lf 990878240020267148) (lf 4362592303) (lf 893029) (lf 131951865233436)) (node (lf 11342766217) (lf 129206375243915) (lf 62129722499121) (lf 131953073193006))) (node (node (node (lf 13624270987) (lf 128657491050586) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 16443449557) (lf 1007727)) (node (lf 47832447049751) (lf 66524816023607) (lf 68725987057755) (lf 9663922192)) (node (lf 18143888220177) (lf 614467) (lf 66528037642343) (lf 1875998)) (node (lf 90068884532266470469812234) (lf 14832738507) (lf 64329148424243) (lf 136351656640566))) (node (node (node (lf 96216999387271) (lf 15705350250) (lf 96216999387271) (lf 96216999387271)) (lf 102816485367955) (lf 1777753) (lf 8657838145)) (node (lf 828746454143238280) (lf 4501284810151336230954) (lf 995415378645057692) (lf 9664692240)) (node (lf 1466531) (lf 1026937276964864194) (lf 4501501009324950503466) (lf 1597603)) (node (lf 7315234859) (lf 62128917192781) (lf 68727597867061) (lf 548928))))) (node (node (node (node (node (lf 155659) (lf 827456) (lf 155659) (lf 155659)) (lf 7315365933) (lf 15101206733) (lf 1103514964915290292)) (node (node (lf 783705509597364358) (lf 16643981413) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213598867) (lf 53332287348761) (lf 3178773)) (node (lf 972878684850651272) (lf 103916399648923) (lf 6376087639) (lf 100065759117336)) (node (lf 1482915) (lf 13490512007) (lf 129758144512202) (lf 15033172003))) (node (node (node (lf 9597689991) (lf 1876163) (lf 9597689991) (lf 9597689991)) (lf 4058562945784431820814) (lf 8855446076609772716176) (lf 576527279736946744)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 136904298930389) (lf 3277117)) (node (lf 120409073868939) (lf 68723570860061) (lf 15101296848) (lf 95667980976156)) (node (lf 100616656707719) (lf 15638077641) (lf 1067481769849749676) (lf 102266258800686))) (node (node (node (lf 110512261177481) (lf 15369683030) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622097) (lf 8929206034056095482002) (lf 68727731888189)) (node (lf 99516339626131) (lf 12416639127) (lf 121510733439131) (lf 3244397)) (node (lf 18144022454295) (lf 4228309023) (lf 2007269) (lf 1335326)) (node (lf 12416524425) (lf 8634058123378647646346) (lf 132507057856721) (lf 12214337590))) (node (node (node (lf 15944059559947) (lf 15033213024) (lf 15944059559947) (lf 15944059559947)) (lf 797232803100295312) (lf 423386749323591750) (lf 778303)) (node (lf 118209782161559) (lf 66524816023577) (lf 68725987057749) (lf 9664200720)) (node (lf 53330676293661) (lf 1728707) (lf 136905372803273) (lf 16643981342)) (node (lf 102816082649227) (lf 15906611405) (lf 549502383035138098) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 16107044928) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 16174948553) (lf 2039991)) (node (node (lf 79724190736521) (lf 15704342630) (lf 79724190736521) (lf 79724190736521)) (lf 3825639475) (lf 53332287332377) (lf 3260709)) (node (lf 50031738724379) (lf 103366643826858) (lf 53332690051161) (lf 117657945423896)) (node (lf 1482925) (lf 1646665) (lf 1941613) (lf 1335398))) (node (node (node (lf 11208351879) (lf 15705071722) (lf 11208351879) (lf 11208351879)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 8389615731)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 123709622395033) (lf 3293509)) (node (lf 1286173) (lf 68723839311901) (lf 63229100089443) (lf 13087506460)) (node (lf 1384489) (lf 8560262142083443769480) (lf 7584210991) (lf 117659421818926))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 62126769446957) (lf 7852466261) (lf 4722929499901061333052)) (node (lf 117110136316053) (lf 12282290327) (lf 990912328639266970) (lf 3277173)) (node (lf 53328528793629) (lf 35738221944865) (lf 61029808365639) (lf 524318)) (node (lf 1400875) (lf 6241787981) (lf 132506990739664) (lf 119858981978166))) (node (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 63225878454323) (lf 14564384979) (lf 8658067553)) (node (lf 963870386017198214) (lf 136901614280857) (lf 123709890977997) (lf 123154966773776)) (node (lf 1335331) (lf 1679555) (lf 1117020815994978472) (lf 12215148598)) (node (lf 6862972516324592599178) (lf 13624729743) (lf 16309313715) (lf 15369453626)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 16174948497) (lf 136355683942582)) (node (node (lf 114910844559501) (lf 1015910) (lf 114910844559501) (lf 114910844559501)) (lf 4094107701) (lf 66526963769369) (lf 3211559)) (node (lf 50029859659787) (lf 102816283967642) (lf 4722803383716721393744) (lf 10201382936)) (node (lf 1368103) (lf 7047094345) (lf 68727060930637) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 16241942642) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 120410819158163) (lf 8255332459)) (node (lf 14161240211) (lf 30239992635415) (lf 9150562459341049888920) (lf 3162443)) (node (lf 121506572181645) (lf 103915929829532) (lf 1089996469384528034) (lf 15369207836)) (node (lf 3825541129) (lf 14698520779) (lf 1974385) (lf 15369355310))) (node (node (node (lf 13624254603) (lf 14630559834) (lf 13624254603) (lf 13624254603)) (lf 91882494582086001678942224) (lf 16443416787) (lf 1056879)) (node (lf 47830836387863) (lf 66524279136309) (lf 1810525) (lf 3219847)) (node (lf 35736342749201) (lf 4722659250934043246624) (lf 495453140528185382) (lf 14630469662)) (node (lf 58827026554891) (lf 6241755149) (lf 1085497268139327664) (lf 128655075131446))) (node (node (node (lf 25840603766799) (lf 835685) (lf 25840603766799) (lf 25840603766799)) (lf 92487031301390908245950482) (lf 118211661586583) (lf 8658034753)) (node (lf 3246879176145877778440) (lf 1531963) (lf 123709890928797) (lf 131951059927056)) (node (lf 811043) (lf 1745101) (lf 61030076801067) (lf 1335360)) (node (lf 3288703019) (lf 13960265870) (lf 68727597867123) (lf 133053390143546)))) (node (node (node (node (lf 873787397950750854) (lf 15033172035) (lf 873787397950750854) (lf 873787397950750854)) (lf 61026184060967) (lf 132506252353737) (lf 66527500640313)) (node (node (lf 936845489248256136) (lf 15704490090) (lf 936845489248256136) (lf 936845489248256136)) (lf 12416622771) (lf 136904298930391) (lf 3244337)) (node (lf 102814874558603) (lf 35738222026781) (lf 4722803382616941264928) (lf 136349643374616)) (node (lf 56628540203047) (lf 14564270279) (lf 132507057873101) (lf 16644333688))) (node (node (node (lf 92919001325703) (lf 1597564) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 8929206034056162730178) (lf 8255266875)) (node (lf 10182981059645553156114) (lf 279253416822489110) (lf 4501428942933745877018) (lf 3260771)) (node (lf 990895282651873428) (lf 4362592287) (lf 958565) (lf 133051376877596)) (node (lf 15637749927) (lf 15772377291) (lf 4722875450107926216784) (lf 133052584837166))) (node (node (node (lf 11476885643) (lf 131956025983066) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 16443482325) (lf 1007711)) (node (lf 100615582834835) (lf 66524279136297) (lf 53332555816989) (lf 10939924496)) (node (lf 35736342732825) (lf 680003) (lf 62129454243913) (lf 835614)) (node (lf 102816082665643) (lf 15906480331) (lf 67627683307571) (lf 12214829110))) (node (node (node (lf 9731956871) (lf 16107044965) (lf 9731956871) (lf 9731956871)) (lf 133603213615283) (lf 53332287348821) (lf 3162371)) (node (lf 972861642219094152) (lf 4501284810151336230938) (lf 1008927826794610844) (lf 85772107743256)) (node (lf 1859747) (lf 1630279) (lf 4501501008774590709802) (lf 14362001443)) (node (lf 4094042157) (lf 53331750395921) (lf 112434528969722038816768052) (lf 1597504))))) (node (node (node (node (node (lf 548875) (lf 1876032) (lf 548875) (lf 548875)) (lf 11879686315) (lf 16174948557) (lf 1117027413064843444)) (node (node (lf 1187857) (lf 16644874360) (lf 1187857) (lf 1187857)) (lf 8929043885775664726162) (lf 66526426882121) (lf 3178789)) (node (lf 1269787) (lf 103916399583387) (lf 6376087583) (lf 102264782405656)) (node (lf 1417385) (lf 118210990497927) (lf 129758144512170) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 835651) (lf 11208302727) (lf 11208302727)) (lf 4058562945234340462606) (lf 1728595) (lf 16712016089)) (node (node (lf 10403094675) (lf 16241361010) (lf 10403094675) (lf 10403094675)) (lf 12416622741) (lf 123709622493337) (lf 3350935)) (node (lf 837755303000948874) (lf 35738221977629) (lf 15101264080) (lf 100066027552796)) (node (lf 100617059360903) (lf 14027399305) (lf 1080994217999302828) (lf 11677466670))) (node (node (node (lf 900812294115631238) (lf 14362132566) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446959) (lf 7852433491) (lf 68727329366109)) (node (lf 117110136283283) (lf 100617327796375) (lf 121510733373595) (lf 3309933)) (node (lf 18144022470681) (lf 4228243487) (lf 61029942616163) (lf 11677319198)) (node (lf 15637881001) (lf 5436448843) (lf 132507057856689) (lf 12214362166))) (node (node (node (lf 42333143965709) (lf 15369764960) (lf 42333143965709) (lf 42333143965709)) (lf 1080961228892078224) (lf 423386749323591702) (lf 576527829895462974)) (node (lf 118209782145159) (lf 101717107974297) (lf 68725987057741) (lf 9664225296)) (node (lf 35736342700049) (lf 1859779) (lf 136905372803241) (lf 1015838)) (node (lf 129205167055019) (lf 14832738445) (lf 16443662547) (lf 119859250413626)))) (node (node (node (node (lf 1335431) (lf 16241279040) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 14027399313) (lf 1990871)) (node (node (lf 97316511015053) (lf 16107044966) (lf 97316511015053) (lf 97316511015053)) (lf 4094074931) (lf 66526426865689) (lf 3309861)) (node (lf 32437673615379) (lf 103366643826842) (lf 53332690051153) (lf 119856968712216)) (node (lf 1876141) (lf 5436416071) (lf 68727060930667) (lf 15704342563))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 96218744414351) (lf 120410953392339) (lf 8389615723)) (node (lf 12013723795) (lf 1499191) (lf 136904298930329) (lf 3342661)) (node (lf 3394471143134332141588) (lf 95509714816837451367415836) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 3288670247) (lf 1663051) (lf 7449960551) (lf 119858445107246))) (node (node (node (lf 2885902347) (lf 136353804124246) (lf 2885902347) (lf 2885902347)) (lf 35737416572945) (lf 5973385237) (lf 4722929499901061201980)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 120960977617050) (lf 3309941)) (node (lf 18144022437905) (lf 4722659250934311747632) (lf 61029808136231) (lf 548894)) (node (lf 58827026571307) (lf 7315529805) (lf 132506990739632) (lf 123157516910646))) (node (node (node (lf 918828891648401546) (lf 133055940280416) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 14564384967) (lf 8658067521)) (node (lf 963870385950048390) (lf 136901614182553) (lf 123709890977949) (lf 15369109520)) (node (lf 319523) (lf 1679561) (lf 1925227) (lf 12482723875)) (node (lf 8633859947400709554314) (lf 13960298694) (lf 16309182643) (lf 12483084346)))) (node (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 132506252353741) (lf 2039929)) (node (node (lf 792713258540826760) (lf 131957099724906) (lf 792713258540826760) (lf 792713258540826760)) (lf 3825639445) (lf 123709622509781) (lf 3162411)) (node (lf 50031738740763) (lf 1548349) (lf 4722803383716721393696) (lf 128653061865496)) (node (lf 30239724216359) (lf 7047159881) (lf 68727060930605) (lf 16241279011))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688270) (lf 133605361377491) (lf 8255332443)) (node (lf 14161436819) (lf 279253966913945638) (lf 1794139) (lf 3342667)) (node (lf 121508719730837) (lf 4362592315) (lf 827491) (lf 10469818396)) (node (lf 11879653543) (lf 15772262603) (lf 62129856946257) (lf 11677777966))) (node (node (node (lf 10403045515) (lf 15369715802) (lf 10403045515) (lf 10403045515)) (lf 97318524526737) (lf 14295916693) (lf 1056863)) (node (lf 47832447000599) (lf 35737953558569) (lf 53332555817045) (lf 83572547584016)) (node (lf 53328528793617) (lf 1597507) (lf 495452590436827174) (lf 15033171998)) (node (lf 90067113590792198824411146) (lf 7315496973) (lf 1990771) (lf 131953610063926))) (node (node (node (lf 96216999387275) (lf 1876070) (lf 96216999387275) (lf 96216999387275)) (lf 92487031319405306755432466) (lf 14430134423) (lf 8657969249)) (node (lf 84122774184073) (lf 33539064487979) (lf 123709890863261) (lf 133050571571216)) (node (lf 1368227) (lf 1876173) (lf 4501501009324950700106) (lf 1597475)) (node (lf 4094009387) (lf 13557612686) (lf 66528306159669) (lf 136351925076026)))) (node (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 2287612463763440320526) (lf 123709085524113) (lf 576527280542384216)) (node (node (lf 936845489248239752) (lf 133057014022256) (lf 936845489248239752) (lf 936845489248239752)) (lf 12685058227) (lf 123709622509721) (lf 3162419)) (node (lf 120407060603019) (lf 68723839311931) (lf 123709890961617) (lf 10201563160)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 132507057873069) (lf 1015843))) (node (node (node (lf 110511187370119) (lf 119861129461846) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622125) (lf 8043744303020015894674) (lf 8255135803)) (node (lf 86321931657363) (lf 101717107957927) (lf 4501428942933745811482) (lf 3342691)) (node (lf 990895282651873420) (lf 4228341807) (lf 1876195) (lf 136349911810076)) (node (lf 12416589993) (lf 14698504331) (lf 4722875450107926216752) (lf 136351119769646))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 132503030849681) (lf 14832803989) (lf 1007679)) (node (lf 118207768879251) (lf 66524279136281) (lf 68725718605909) (lf 95667175669776)) (node (lf 53328528777241) (lf 811075) (lf 66527500755017) (lf 15704342558)) (node (lf 129204361732267) (lf 13758980237) (lf 549502933931933778) (lf 12482773050))) (node (node (node (lf 11745239183) (lf 16108003440) (lf 11745239183) (lf 11745239183)) (lf 133602810945683) (lf 66526426882133) (lf 3187075)) (node (lf 972878684850667668) (lf 4501284810151336165402) (lf 6510338139) (lf 10200793112)) (node (lf 10773348927599370633250) (lf 56630687883271) (lf 130307900334283) (lf 14362632278)) (node (lf 3288702989) (lf 62128917192777) (lf 112434676543674628493180980) (lf 14362001472))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 835648) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 14027432081) (lf 2040051)) (node (node (lf 2951695242168969052172) (lf 1015909) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8929061900174174208146) (lf 66526426882073) (lf 3195173)) (node (lf 32437673631771) (lf 102816351084699) (lf 6376054815) (lf 10201071640)) (node (lf 1482921) (lf 14430036103) (lf 129758144315562) (lf 1876003))) (node (node (node (lf 13355786375) (lf 1597542) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 63227757764691) (lf 16712016057)) (node (node (lf 12013707411) (lf 16644014200) (lf 12013707411) (lf 12013707411)) (lf 12685058197) (lf 136903762026649) (lf 3178821)) (node (lf 981870491076804746) (lf 68723839311925) (lf 123709823844560) (lf 102265050841116)) (node (lf 783718705347707014) (lf 15638143177) (lf 7584211051) (lf 11677491246))) (node (node (node (lf 900812294652559497) (lf 128657222615126) (lf 900812294652559497) (lf 900812294652559497)) (lf 62125695688721) (lf 5704933397) (lf 68727329366077)) (node (lf 99516339658901) (lf 12282388647) (lf 120410684874907) (lf 3342701)) (node (lf 18144022470673) (lf 35738356260921) (lf 61029942616135) (lf 12214255646)) (node (lf 15637749897) (lf 6241755211) (lf 132507057660081) (lf 13087719478))) (node (node (node (lf 86321394720907) (lf 15033221216) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 423386749323493398) (lf 8658067577)) (node (lf 963853893275631750) (lf 136901614297269) (lf 68725987057693) (lf 13087408144)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 132506789159081) (lf 11677319203)) (node (lf 129204361715851) (lf 14027415751) (lf 16443662515) (lf 123157785346106)))) (node (node (node (node (lf 1597575) (lf 16643981376) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 16175079633) (lf 1990839)) (node (node (lf 114908697059469) (lf 16241279078) (lf 114908697059469) (lf 114908697059469)) (lf 3557187605) (lf 66526963769417) (lf 3326245)) (node (lf 50029859659795) (lf 103366643761306) (lf 53332690051105) (lf 123155503644696)) (node (lf 1876149) (lf 5973286983) (lf 68726792478797) (lf 15704809578))) (node (node (node (lf 11208417415) (lf 16107724912) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 118211795902611) (lf 8389615707)) (node (lf 14161207443) (lf 31339772796967) (lf 136903761928345) (lf 3162439)) (node (lf 3394471143134332141580) (lf 103916399665309) (lf 106994141370980030466244642) (lf 119857237147676)) (node (lf 3825606697) (lf 12175256454401242972170) (lf 7449960495) (lf 123156980039726))) (node (node (node (lf 5033517067) (lf 14362312790) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 14564368595) (lf 4722929499900524331068)) (node (lf 1237015) (lf 1515577) (lf 120960977551514) (lf 3252619)) (node (lf 35736342749209) (lf 4722659250934311747616) (lf 495453140528414790) (lf 1597470)) (node (lf 58827831877675) (lf 5436448781) (lf 132506990543024) (lf 15369420854))) (node (node (node (lf 918828892453707914) (lf 136354475212896) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610002451) (lf 14564384919) (lf 8658034801)) (node (lf 1253401) (lf 1116994424628740264) (lf 121510733455517) (lf 9664512016)) (node (lf 352291) (lf 1745097) (lf 61030211084363) (lf 12483584058)) (node (lf 8633913990596238000266) (lf 114362766901390) (lf 1099011914909499570) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 14630469699) (lf 1335443) (lf 1335443)) (lf 26941189349415) (lf 123709085556881) (lf 66528306077753)) (node (node (lf 936828446616682632) (lf 133056611369066) (lf 936828446616682632) (lf 936828446616682632)) (lf 7852204085) (lf 119311441764505) (lf 3244331)) (node (lf 102814874558611) (lf 35738222026805) (lf 4722803383716721328160) (lf 131951596797976)) (node (lf 56628540153895) (lf 5973286921) (lf 110016382146554406048989228) (lf 16241680498))) (node (node (node (lf 40133852274697) (lf 16644595832) (lf 40133852274697) (lf 40133852274697)) (lf 96768768655502) (lf 120410953375891) (lf 8255332411)) (node (lf 7748434236364146507923) (lf 279253966913945622) (lf 67626206978131) (lf 3162451)) (node (lf 846763051944411276) (lf 4362592311) (lf 860261) (lf 128653330300956)) (node (lf 12416524455) (lf 129207314784459) (lf 62129856716849) (lf 128654538260526))) (node (node (node (lf 11476787339) (lf 14630568026) (lf 11476787339) (lf 11476787339)) (lf 132503030849709) (lf 14832836821) (lf 1056831)) (node (lf 30238650327047) (lf 35737953558553) (lf 53332555817037) (lf 85771570872336)) (node (lf 53330676293663) (lf 581699) (lf 1908841) (lf 827422)) (node (lf 90068884478223274941366282) (lf 14027432139) (lf 67627817787443) (lf 133053121708086))) (node (node (node (lf 9731956875) (lf 15704342629) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 972895731106496662) (lf 8657969217)) (node (lf 101715094462613) (lf 67624059232307) (lf 1008927827197329612) (lf 136349106503696)) (node (lf 1400995) (lf 1876181) (lf 4501501009324950700074) (lf 1335363)) (node (lf 3020251149) (lf 1712209) (lf 68727597867093) (lf 12483264570)))) (node (node (node (node (lf 4764803079) (lf 827459) (lf 4764803079) (lf 4764803079)) (lf 4058562945784431853606) (lf 132505178546321) (lf 576527280542384184)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 119311441666201) (lf 3277107)) (node (lf 120409073885339) (lf 68723570860085) (lf 123709823844560) (lf 10469228572)) (node (lf 100617059377319) (lf 13490512009) (lf 130307900154029) (lf 1335420))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622121) (lf 8929188018558074372242) (lf 68727732084829)) (node (lf 99516071190675) (lf 12416639155) (lf 4501428942383386017818) (lf 3211625)) (node (lf 8117414155484147122316) (lf 4228341791) (lf 1908965) (lf 10469998620)) (node (lf 11879653513) (lf 15772246155) (lf 4722875450107926020144) (lf 11677958190))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 1761367) (lf 909407)) (node (lf 100615582834823) (lf 66524816023605) (lf 68725718605901) (lf 100065222246416)) (node (lf 35736342732817) (lf 1630403) (lf 66527500754985) (lf 16107044894)) (node (lf 102815948431499) (lf 14832771277) (lf 549502933931933746) (lf 12482797626))) (node (node (node (lf 11745222795) (lf 16241279077) (lf 11745222795) (lf 11745222795)) (lf 102816619585683) (lf 53332287348809) (lf 3285391)) (node (lf 7969822186296669536392) (lf 4501284809600976371738) (lf 6510338135) (lf 10939990040)) (node (lf 1384611) (lf 12027736542807803314182) (lf 130307900137643) (lf 14630469667)) (node (lf 7315267629) (lf 53331750363153) (lf 134706483601589) (lf 14630469696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22a612382510f49 0x22a436e82450dc5 0x22ae1d083789153 0x22b61fa839907e1) (w 0x1ed2457c8a90b81 0x1ee2458c88d0b56 0x22c645885a90b62 0xd4a459c0730441)) (q (w 0x66c2aa48b58486 0x219c2ac886e916f 0x22ee24987129173 0x227c43584930e2d) (w 0x22fe02b8082917b 0x22ee44888bb10cd 0x1f9a460c25106a5 0x127c1bc48c3822a))) (q (q (w 0x231e2ac861c918b 0x1462464c2e306a5 0x23360ab88cb8a02 0x233e44684010ddd) (w 0xad2468c5a90cc9 0x1542469c33705b2 0xeec26448d58326 0x23661eb88aa91af)) (q (w 0x10341bc48db87e6 0x79411c4407880e 0x237e140830a91bb 0x1ce2470c24506a5) (w 0x155c30e48e38636 0x1f0c1a1874a91cb 0x169c2d6888c91cf 0x236e46d83f491d3)))) (q (q (q (w 0x1d4a457c559115d 0x1d52475c4fd0a02 0x23ae47588510a0a 0x23b60ab81530dd5) (w 0x23be0bc82830035 0x1a72478c41107e5 0x9cc342869d8da2 0xe742b5427382fa)) (q (w 0xd3618e834c91e7 0x154a47ac245043d 0x156431148f78ab2 0xe64202837891f3) (w 0x8d402c858691f7 0x23fe18e834e91fb 0x2362480c40f0b95 0x13342908523089e))) (q (q (w 0xcec1a84903899e 0x241e2558524920b 0x6a484c40f0a49 0x3e2485c8150efa) (w 0xcd41a8490d85d2 0x244620d8524921f 0x1d4a489c5010a2d 0x47400d49158a06)) (q (w 0x18bc3fb49178232 0x19b443849198fca 0x1dbc48b87e49237 0x1e0400d491d8fc2) (w 0x45c08d87819032 0x6a48ec91d023e 0x6a48fc79f1076 0x6a3b9c7fb0ee6))))) (q (q (q (q (w 0x6a490c785103a 0x1ab23b7c7e10ede 0x248e34783670d02 0x2496275840906f1) (w 0x1ff2462c4971189 0xde2493c80109fe 0x24ae40289298806 0x24b63b28507109d)) (q (w 0x24be00a80190249 0x24c63a585070ff9 0x24ce1b083630991 0x24d619a833f0e95) (w 0x6a49bc0ab01d9 0x21323b5c7c70ed6 0x24e63fe87c905b2 0x1f343e484810fb1))) (q (q (w 0x200416c886e9277 0x13a41bc493d8f9a 0x2506315864c927f 0x1a2c13a867f0d3d) (w 0x210c3be81908cff 0x250e35383668efb 0x1e7e444879f0321 0x1a3a165c2cb0471)) (q (w 0x1ab4340c17d0d02 0x133a14ac367052a 0xcdc3a3468f877a 0x141c27f8754928b) (w 0x2526091830e928f 0x8c24a5c05b0615 0x7942c3494d83ca 0x19b4333880e929f)))) (q (q (q (w 0x254e21484ba92a3 0x21ba4aac40f1141 0x3324abc66f0cea 0x2566153845d026a) (w 0x256e3a285070f55 0x210a4aec35f0711 0xde24afc7590a0e 0x148c1f6836107b2)) (q (w 0x258e23387aa92c3 0x259641385a9105d 0x1e8a4b3c40312c1 0x1d223d1c745067e) (w 0xcf63d18345067a 0x20f248ac9150ea1 0x245648a85070a0a 0x25a63a785071029))) (q (q (w 0x223c4b5c42910ad 0xc7418d873e92db 0x25c6315866492df 0x25ce3a583390e89) (w 0x25cc19d83450f49 0x1d8c282885e92e7 0x1d8c283884c92eb 0x25e619d835292ef)) (q (w 0x1da63b487a90035 0x251c41f85010ea1 0x219c280875a928f 0x1d84295875c92f7) (w 0x25fe295886892fb 0x26064be850110da 0x1c7c3b284e70a35 0x140443249838eaa)))))) (q (q (q (q (q (w 0x14043a149858eb2 0x78c11a49878f0a 0xd14111498980fe 0x23ee47d85d09317) (w 0x15aa0d3c175034d 0x26362e785cd0746 0x263e2d685a91129 0x255c4358671113d)) (q (w 0xe841d385d092af 0x22542d787b89323 0x16ac2d387b69327 0x12043de49939326) (w 0x16bc43449958f56 0x138442849978f5e 0x16924ccc73110e2 0x18824cdc54107c2))) (q (q (w 0x35415c499d8be6 0x2686195834e933f 0x268e33186551169 0x26961d6842509a1) (w 0xc8c4d3c26d05f5 0x26ae32d85de9353 0x196c4d6c58d0aed 0xf842d149af8cbe)) (q (w 0x6240e285d10b9a 0x26ce1c383f29363 0x16344dac5590b75 0xfd24dcc75f136f) (w 0x26ee47584d108e2 0x26f63e5819b10ad 0xecc1f588c508ed 0x26fe21b80dd09a2)))) (q (q (q (w 0x11dc4e0c4250bb9 0x17cc32d838701c2 0x1d3c462860d0ec2 0x1bf424986209387) (w 0xfd41d989c3138b 0x1d842f98655070e 0x19224e3c5010c1a 0x102c3af89c98b1a)) (q (w 0x13bc1bc838107e6 0x6c21b84cd09a6 0x245c4dd83bd0766 0x23ac32d8655138e) (w 0x17cc3a78987130a 0x14044a3860d0ec2 0x6c4df89c49377 0x14043a78655077a))) (q (q (w 0xde420589b8938b 0x197c32a83df07ee 0x270426849b98e9e 0x1d3c32d8917138a) (w 0x140430687610be6 0xfb421689b8938f 0xde24dcc4d1099e 0x155c23b83ab085a)) (q (w 0xfa4310861f08f2 0x272e3a786550766 0x1d244e6c26d0bbd 0xa44e589b9023e) (w 0x26ec4e383870046 0x261c4c288eb0cb6 0x17cc4bd86110e8e 0x14044a3860d0ec2))))) (q (q (q (q (w 0x115c1ef84fa9377 0x177421284770992 0x20c1c3802907da 0x251c475865b00aa) (w 0x26e423884d0938f 0x272e32d89cc9373 0x6c040807b138d 0x4843a7898700aa)) (q (w 0x18343b089cb0e92 0x23ac4a386110e8e 0x6c1c383f4938f 0x26e409089c70246) (w 0x1d3c4c3898511d6 0x17cc4e5874912f6 0x18443a3860d0ec2 0x146a4dcc765128e))) (q (q (w 0x1bf41fb849302ba 0x19541c389c307e6 0x177a0aec4e70a02 0x4844e2451b84ce) (w 0x115c23b49c38016 0x271e0e283aa938b 0x168a4e7c3f707e5 0x173420289d18a82)) (q (w 0x183444749d38ba2 0x19544db49d5908a 0xa8c18649b78cbe 0xc8c32749d78536) (w 0x197c0e8822493b3 0x81c0f649db8cc6 0x2776186831303db 0xc34189805703d9)))) (q (q (q (w 0x1a14368867a83db 0x7340e9817d000e 0x20020e9c225039b 0x1ec37581471346) (w 0x47c09087311242 0x7b402a875511d6 0x1c43c289db0fce 0x6a4d1c267042a)) (q (w 0x1d3c36c812100f6 0xc4c02a88eb130e 0x7324efc5010e92 0x8543a68083003a) (w 0x99c0b8831300aa 0x14043a441cd8396 0x27843ab81cc93c3 0x72c4ef80850482))) (q (q (w 0x9bc13482250446 0x1c4331865f13b6 0x14043b0850104ce 0x14043ae41cd9346) (w 0x251a0e6c1cd10d2 0x17420e6c1cd0c1a 0x17cc3b1424187d2 0x198c0e682b48eaf)) (q (w 0x26e44e189e0839b 0x26ec2f9801b1396 0x1d8c3b0808100fe 0x1d943ae874f0e8a) (w 0x261c4c288eb0a02 0x268e4a3860d0c12 0x26fc38780d10571 0x26e640e86630242))))))) (q (q (q (q (q (q (w 0x26e44ddc9cd0fcd 0x17cc040807f1242 0x1ebc3aa886f10da 0x18344c089a310e2) (w 0x251c47589850c12 0x21aa0e6c1cd0cb6 0x81c4d785a30b9e 0xc3418981cb0452)) (q (w 0x26ac133826d0fce 0x261426883b307d2 0x182443785f310d2 0x248421b886d10e2) (w 0x268c3d7807f0102 0x251c475860d1302 0x1f9a4d5c1cd0336 0x245c09087311352))) (q (q (w 0x24844d581051353 0x1ebc436808100fe 0x26044d1881d10e2 0x251c47589870c1a) (w 0x198c32d81cd0336 0x18443a341cd92f6 0x251c28081cd1347 0x1f3430889469357)) (q (w 0x1c3a0e6c1cd1356 0x740e949ab85ba 0x9bc3f381210036 0x1c4331865f04da) (w 0x2074431881b0f06 0x196c2ef80550f0a 0x196c4d4892083a7 0x4143c2881d0cc6)))) (q (q (q (w 0x1ebc0cd81d284df 0x14ac02a826f0102 0x9b40f687e683a7 0x1e1432d85df04ce) (w 0x24820f6c8690a56 0x26fc0f6808100fe 0xb7438788eb03a6 0x21b42f982db05a6)) (q (w 0x18343e6886f10ce 0x21a44a386110c12 0x73440e886510e2 0x7b6280874a83a7) (w 0x7360e981cd05b2 0x2244137c6091089 0x251c304876285a7 0x7360e681d30a02))) (q (q (w 0x206e44c82d91011 0x274a3abc7570ec9 0x182442549a98aca 0x183442649af8c0e) (w 0x212a4d7c9af1146 0x1f5a4dcc7c90c1e 0x26e64dc86110c1a 0x251a4dfc2670599)) (q (w 0x74c28081cd1346 0x19f433d8006839b 0x74e1cc895c800f 0x193233dc2670575) (w 0x1634327467d8be6 0x270e01883f29347 0xfc24e6c26d05f1 0x267a0e9c3f503a6))))) (q (q (q (q (w 0x8140f749db85ae 0x13ea4efc239046e 0x195447f49e188a2 0xc541a748ff8cc6) (w 0x5dc11c49e3861a 0x1c6a4efc9df02ea 0x15ea4f2c2d705b2 0xb643d249e78a56)) (q (w 0xc5432649e98f42 0x146c32d8655061a 0x146e32d84cd09a6 0x21bc2f9865b1381) (w 0x27ae306886d0c12 0x11e446289ab0c41 0x66c15c49ab903a 0x1c3c11c82dd0f5e))) (q (q (w 0x11dc06780e1005e 0x19542bd81cb1356 0x1f34331865f0cb6 0x182443785f30c22) (w 0xfd41d6860d10da 0xe1c1fa83b3070e 0x146c09081231242 0x21b4304886f0be6)) (q (w 0x17cc4dd89eb0c1a 0x21a43e6886f10da 0x18440e6865b10e2 0x26044c288eb0c12) (w 0x26ae4a3897b0c1a 0x5724ddc2dd0c41 0x1c7c1c383f50766 0x48408f81230036)))) (q (q (q (w 0x177c13687490a36 0x261c4c288eb0cb6 0x17cc3a786110e8e 0x14043b086090ec6) (w 0x1d842f989c10c1a 0x26ac28087650ec6 0x1824306897b1302 0x57632d81cd128e)) (q (w 0x47c48b808103d5 0x143428584cf1306 0x195432484d30a1e 0x18243b185f30cb6) (w 0x8242c587610eca 0xeec2c480570b06 0x14043a7853311d6 0x251c3068985130e))) (q (q (w 0x102c1bc41cd82ba 0xf8c1f685a50a17 0x13442678471085a 0xa4055801a8a1b) (w 0x146e0cd82248a1f 0x132448bc4d30c91 0x7341fa897b88e2 0x1d842c185f30b16)) (q (w 0x18341dd85330ec6 0x261c3b2874f0c12 0x19544a388eb130a 0x736280815d0cb6) (w 0x26060bd853d0a65 0x16224c1c3bb0b11 0x192a4c2c05b00ba 0xeec1fa49878b16)))))) (q (q (q (q (q (w 0x21b24f5c0311357 0x1824306886f0be6 0x196c32a897a93db 0x160c2c5887113da) (w 0x18344c088eb0776 0x5744a381cd103a 0x10b44e284c892f7 0xf844cd840b06f2)) (q (w 0x25ec1fa83ed0a1e 0xeec2c485830412 0x251c3068981130a 0x21943c2881d02ba) (w 0x1432287c8eb039a 0xeec2c485830412 0x143c286c60d1302 0x57440e886511d6))) (q (q (w 0x1642c4415d839a 0x5744a341cd80ae 0x143e16c835282bb 0x8da3c2c5f10bbd) (w 0x79411a48eb8066 0x25ee16c874a928f 0x27163fd82d9106d 0x16fa4f7c26d0bc5)) (q (w 0x181c29949f18b16 0x27d6307853293e7 0x1342110c2470441 0x146a4fbc121086e) (w 0x88a331c6630cbe 0x34415b49f98336 0xada4fec2dd13f7 0x14043a249ff84da)))) (q (q (q (w 0x48426645018f5e 0x81c10582349403 0x28160da82349407 0x10fa503c4310991) (w 0x102c1f94a0988a6 0xb4c29589ae9417 0x283e4e084cc941b 0x172a508c31506a1)) (q (w 0xd8c2684a138b16 0x1b4435b4a1586c2 0x1a9c36886b28d6f 0x24921d7c367075e) (w 0x148429286a789d2 0x2496207851e8d67 0x188a50bc3bb09a1 0x61c1994a198aae))) (q (q (w 0x5dc4ee4a1b84ca 0xe740e449dd8626 0x90c3794a1d873e 0x287e10a82450f72) (w 0x203a510c39b0a49 0x10d42684a2385ba 0x289e2c685be944b 0x24ae3fd84091255)) (q (w 0x1322514c4eb06f1 0xc8c3944a2b89d6 0x28be2ac861e945b 0xfb2518c45706f1) (w 0x62c1324a338702 0x28de2288520946b 0xf9c1c0893f0a3d 0x24aa49fc3b308da))))) (q (q (q (q (w 0x24fc23b83f3092a 0x24fe0ae88050ff6 0x28e63ff85050e95 0x28dc495493f927e) (w 0x11ac238815d07e6 0x7042b54471927e 0x24c249fc5cb0b9e 0x12641bc447188e2)) (q (w 0x103c2e74a37892a 0x28f625483789477 0x204451fc5f30bb9 0xdb41b989669483) (w 0x290e23883eb100a 0x290c522ca370a49 0x1fec3ff85030ffa 0x290e23883e9100a))) (q (q (w 0x24c4523ca3708ed 0xfac40287fb0982 0x290e52183b308e2 0x148a524c9e7100d) (w 0x57423883e91486 0x290e0c282f088e3 0x291a525c3d90999 0x1482526c3d90982)) (q (w 0x24c423884c908d6 0x24ac1f64a4f82ba 0x293e5278a3894a3 0x1fec4958451148d) (w 0x293c0ae83df100a 0x2942523c47107da 0x249c28187ff09d2 0x11c45278a470ffa)))) (q (q (q (w 0x249e2748a2888e3 0x1ffa523c5f30c3d 0x24c42828381124e 0x11c440287fb0e96) (w 0x147c236893094a3 0x28e2528c47114a2 0x293c1ef837909d2 0x20143fd8a510732)) (q (w 0x7b4400447188e2 0x15642de41ed88e2 0x141435987fe88e3 0x1fec0ae846f0e96) (w 0x193a0f6c1ed100a 0x24c2237c65b0caa 0x16342dd41ed83da 0x24a620489289263))) (q (q (w 0x6a51cc40f07d9 0x181237fc7090dfe 0x5fc00d4a4f8552 0x106e20d837882ff) (w 0x1482528c3a306f1 0x12cc529c52507be 0xc4a52ac36d06e6 0x248c0be4a578502)) (q (w 0x148c1d085209247 0x1eac28187ac94b3 0x297650e838894b7 0x14c252fc19b0e25) (w 0x10c1bc45318a7a 0x19e440840438312 0x100428c4a618cd6 0x299630387bc94c7)))))))) (q (q (q (q (q (q (q (w 0xada533c3bb07d9 0x19fc0be49e993d2 0x29a614885d70cff 0x1452535c65b08c9) (w 0x292c2684a6d89a6 0xcfc18e82fa9497 0x29be20b8522867f 0x13f4538c66b0cc9)) (q (w 0x14ce306853294e7 0xd3a4d0c66d1341 0xf8c2d14a758ce6 0x29de33b86648b47) (w 0x15d22c0c5810625 0x29e631685a70b1a 0xde253dc1150979 0x174253ec4ab094a))) (q (q (w 0xd4c311823b0aae 0x128c51e4a7f85c6 0x106e20a841a947b 0x17442e5820f0b45) (w 0xa84154830a9503 0x1b540a386fa8543 0x9a613489229507 0x2a1631784d90979)) (q (w 0xfc2502ca050471 0x1992543c05d00aa 0xff42dd4a899162 0x199c3df455b8ab6) (w 0x2a3606c84669517 0x69a547c4d90a29 0x52c39141b5836a 0x2a4e26c86489523)))) (q (q (q (w 0x1efa54ac4e70a29 0x1ab41b34a9789b2 0x2a6631886648d5b 0x134c2778a910a29) (w 0x2a6e46387b89523 0x2a4a54ec5590a9d 0x1efc31785f10b16 0x27ee1a189fa953f)) (q (w 0x27a2550c167069d 0x1992551c7a10686 0x13642894aa58c5e 0x22c44da4aa78f7e) (w 0x55428a4aa98f72 0x2a9e1fb8aa69557 0x2a9a556c1550a31 0x1ea41c483ed132a))) (q (q (w 0xb743114aa78c0e 0x1ebc51c8aa8955f 0xfdc30387bd154e 0x183452d838907da) (w 0x1eb43da858b0f52 0x2aa61a18664954f 0x183430389951521 0x1d1427487af0a02)) (q (w 0x2a4655385018992 0x103c54dca9b0f69 0x1ef454f87af0a3e 0x11642f887ad0c0e) (w 0x14843d74aa788b6 0x116c55389951563 0x2a9e303860d08b2 0x1e843a280d91545))))) (q (q (q (q (w 0x1ef43d5860f04ce 0x2a9c2f7860d0c0e 0xbea551ca910afa 0x16ea553c3230216) (w 0xeec5514ab387ee 0xfdc1f64a919522 0x2ad608a833e9547 0x2ade1f8802d07d9)) (q (w 0x1eb255cc3f70a25 0x121c4dd4a9f953e 0x116454f8ab09577 0x2a7e22d88d708b6) (w 0x16ec558c3f7156d 0x162c3dc88b10ab2 0x55c3a24abd8f6a 0x2b0628a8abf8f4a))) (q (q (w 0x1834303899514b6 0x2b0e3d687af152e 0x2a443038abd0f79 0x2b162078ab6957b) (w 0x2a465618a91157a 0x183c3d08aa90e89 0x1e8406c89e89553 0x1eac30787450cc2)) (q (w 0x99c30387bd0c1a 0x1eb43df862f1552 0x15f42f7860d14b6 0x14044f4ca9f1522) (w 0x2992280c9e90776 0xe22280c5011516 0x14521c4c3ed156e 0x18341c449e988f2)))) (q (q (q (w 0x14041bc83e107b6 0x12ea280c7b30f52 0x13f425c4a65822a 0xf8c1f0851e9523) (w 0x2aa61d684b8953f 0x17f435586b90d99 0x25cc3324abd86ce 0x2b1e4ca85149587)) (q (w 0xbf2354c6a906cd 0xf841c44ac9822a 0x2a42565c7a907b6 0x1efc1d6862f09b2) (w 0x1ecc2d282090b12 0x1ebc559851e9523 0x113c22887ad1522 0x156456583790862))) (q (q (w 0x1ea43d987b91162 0x14042f484250b16 0x1ef4545860d0f6a 0x3643a24a918c0e) (w 0x26543d587a108ca 0x2acc49287ae9567 0x10c4227845114b6 0x181c548859b06f2)) (q (w 0x1404212860f0c1a 0xe22280c7a90f66 0xde44948a91876a 0x28ae1db8a2a9567) (w 0x19921b3c6ab06cd 0x1aae1a1862f0a0a 0xed455ccab90711 0x1564337861c9597)))))) (q (q (q (q (q (w 0x2b3e3388512959b 0x29ea568c12309a1 0x1b409f4a7b8c7a 0x2b56207893e95a7) (w 0x1eba56bc1cb05f1 0x296c27f88d709d2 0x2a5c56744ff8f56 0x22c435587a0959f)) (q (w 0x148c22b85248d57 0x183c355874495b3 0x13a446b46ab8f7e 0x1eb456a86aa95b7) (w 0x181c28087b315b6 0x26541fb8ace95ab 0x18343de8ad50f5e 0x1ecc2808607127e))) (q (q (w 0x134c55c45018d56 0x26543d488d70776 0x18343038ad50f5e 0x2aca280c5010f5a) (w 0x1ea428086ab8c1a 0x2a5c5654ab98f66 0xf7c1c44acb8f52 0x2b2c3d683b70992)) (q (w 0x2ae43d789950f52 0x1ea43d9850106f2 0x2aca280c6070c1a 0x1ea43d9815d09fe) (w 0x1ef4545860d0a02 0xb8c53a44ff8c0e 0x2ae608484ba8a03 0x22ba565c2d706a5)))) (q (q (q (w 0x2602457c3f70822 0x5ec298498186ca 0xa1e0bc82868a63 0x180a21ec3630879) (w 0x5e414246038a86 0x11061b18440850b 0x7ba0f5c17703d5 0xd8c21d41ef82ee)) (q (w 0x10fe1b1843e8877 0x6a2221c3630885 0x14fc47941a982ea 0x18162a1860491e7) (w 0x23621e1c3610785 0x14fc2b448d986c2 0x16962a085a48ad3 0x15aa2d0c5410b41))) (q (q (w 0xd8c504456b8a7e 0x27ce0bd89f29413 0x293a4fac17b13e9 0x5ec2994a4f88b6) (w 0x75e0b781d68a67 0x17f22b0c5370ac1 0x19e446645fd8a76 0xec61ac83b0919b)) (q (w 0x17ea0ecc16f03b1 0x5c413a45fb8a76 0x9c60b8827084eb 0x165a2ccc5390b31) (w 0xd6c21545978a72 0x7560b781d48857 0xdfa0b6c16d0339 0x5cc296419d86ae))))) (q (q (q (q (w 0x14b60b9852e86ff 0xd32297c4fd1509 0x19d4531434d866a 0x9ce0b8827294c7) (w 0x2972286ca150a19 0x18bc5394a5d86be 0x29a629d8a6894e7 0xada542c34313f9)) (q (w 0x18bc25c4acf8686 0x2b7633c851495ab 0x293219fc631067d 0x13f45474a4d86c2) (w 0x2b8627e84ba95bf 0x23ea4b3c36d12cd 0x19b44b848fb86be 0x258e4ad896292e3))) (q (q (w 0x5f2342c68502f9 0x1a240be46878d0e 0x1a2e345817c8d13 0x1aba0bec68d02f9) (w 0x1b44348468d8da2 0x1a5636886948d23 0x1a22343c6d30d0d 0x1b3c35446898d9e)) (q (w 0x1abe36486ba8d53 0xd9a345c6c90d15 0x1a9434c43678d72 0x1a8635286a08d33) (w 0x6a0bac1750035 0x5ec00d41838306 0x5ae0b5801a82f7 0x6a0bbc1770035)))) (q (q (q (w 0x60400d417982f2 0x1a963bb801a8303 0x6a35cc7430035 0x1e5c00d46bb8f16) (w 0x1b3e3c9801a8d93 0x6a368c7210035 0x1e3c00d46d38f36 0x6e36d801a8e43)) (q (w 0x642006c00d0321 0x5c0c840138026 0x6463bc8190802f 0x14b21bfc35d06fd) (w 0x14d41bf452d86ba 0x14b629a852c86ff 0x23ca36dc3650a61 0xd944f947438376))) (q (q (w 0x1de61b289f48eef 0x14ca2a1c543149d 0xd940bd453386ca 0x5ae3ba816a82f7) (w 0x642352c3550d49 0x1d3c35c41919046 0x1aee41386ba8d73 0x1b3a364c8330d91)) (q (w 0x1cac36846cf905e 0x1b4e41b86d28da3 0x6a390c82b0e41 0x19b41a6401b8dce) (w 0x1dd60b88a68869b 0x2b7a3c5c50514f5 0x141c546478f8cd6 0x1e5e1ba89668f27))))))) (q (q (q (q (q (q (w 0xde4228844f0a41 0x13fe27f87b30f52 0x11f6242847d06cd 0x1ea427f83730d55) (w 0x16343df44ff8f66 0x1edc2d685590b76 0x103c3dc44ff89fe 0x174227fc3f709fe)) (q (w 0x274410781850ad6 0x187a3cdc93f0d57 0x23ce2de864b0692 0x259e009800d02f1) (w 0x173a4f9c5ad0cc9 0xe4449149f587c6 0x15742af8922949f 0x4405989dc94d3))) (q (q (w 0x2a3618e890e94f7 0xe22571c11505f5 0x13fc3da4ae58766 0xde456c86070f7a) (w 0x1ef454587a90f66 0xf641c444ff8c0e 0x18343d484ff07be 0x2a2c20185229517)) (q (w 0x36456744ff89fe 0x2b9e4c986649517 0xfcc1f680590785 0x174410789d095d3) (w 0xb8c1a74aeb8b96 0x1edc53c87b895db 0x2bc6194868095df 0xd42537c4f514dd)))) (q (q (q (w 0x343b44af3863a 0x2b9a57ac013002e 0x14ac2ee4af78c5a 0x22c445787b895f3) (w 0x22be3de840f0f6a 0xde257dc2dd0c3d 0x22bc3d487b315b2 0x18d455c8744915f)) (q (w 0x1eb430487ab0852 0x13cc26987230f76 0x1ea43d9837909d2 0x12ea55cc8af09fe) (w 0x182452d4afd8bb2 0x1ecc1bc84e91572 0xfca52dc8af0f52 0x2ae602c800912ba))) (q (q (w 0x2bf45534aff8786 0x42c19186350c9a 0x2bf62c585ba954f 0x2c0624380d308c9) (w 0x18d4270832b0c99 0x8242d24b038be6 0x2c1e2c18589160b 0x2a6a52dca5b0a41)) (q (w 0xac0ba4b098be6 0x2c3631a86649617 0x23e2587cb090f7d 0xd9c3624b1185c6) (w 0x2c4e10186c58b2e 0x1afe34386bf0ac1 0x2b3258ac3bb099d 0x1c41fa4b178be6))))) (q (q (q (q (w 0x2c6e16783529633 0x131c5438ab70ed1 0x2c7e02280fe963b 0x192a590c6370cc9) (w 0x164c4914b238b1a 0x128c52d4b258b2a 0x1ea43d98379115e 0x296e31587be915f)) (q (w 0x2a9a583c3bb160d 0x138425d4aa789c2 0x18d425c4b278212 0x2bd63d98af49653) (w 0x1b1a595c16315b9 0x80c2cb4b2d8d02 0x165a597c6491282 0x1b0c5974b318d86))) (q (q (w 0xe642e546a98d52 0xe8c2e646c3873a 0xedc2c14b2f8b9e 0xf7404b4b338b36) (w 0xf441e38574966b 0x2cde0ab834e878f 0x272259ccabf0a2d 0xf042674b3b8be6)) (q (w 0xa741424b3d8246 0xc3a59fc313061e 0x2d0e0f48b418236 0x2d1626780b3087d) (w 0xdcc27583b71456 0x2d1e20d85229457 0x174a5a4c3a715d5 0x2d453d4b4b8b16)))) (q (q (q (w 0x160c0f085a494f7 0x12542904b4d8b12 0x13bc1bc4b4f968e 0xf8c58244f189e2) (w 0x75a582c5830b12 0x160a34bc6890d2e 0x16c0f54b518b36 0x167e2c185890b3e)) (q (w 0x129e25784a706f1 0x12be22b83df1155 0x2bd2455c59b0b95 0x2d142644af5837a) (w 0xc3c0588284968b 0x1a540ea4b538616 0x5a428b41d58d0a 0xfc0804b558f4a))) (q (q (w 0x98e102826296af 0x2d661b78373115d 0x29e2455c41b1155 0xf7c1bc4b5b875a) (w 0x19241fb8a1296bb 0x284e26c862f0a26 0x2bd25afc0690129 0x2bd62e585d10b3a)) (q (w 0x2c1c58283731689 0xebe02783ae96c3 0x2b025b1c42908c5 0xe6c1c44b6588f2) (w 0x113c46b4b6787da 0x2d965b287ae96d3 0x7aa5b5c3b31689 0x114c46b4b6d8412)))))) (q (q (q (q (q (w 0xeec5b0445388b6 0x2d864588b0c88b7 0xb3c5b7c5f10c51 0x8ec3d283530c92) (w 0xdbc2b1858b11f6 0x1ea41c4858307da 0x9c07f4b718f66 0x2dc25b9c95d0062)) (q (w 0x18d43d987771552 0x18243d58b610852 0x1b72554cabf0f7e 0xfdc5b0841316aa) (w 0x16b458646dd9552 0x1b763da86dd0f6e 0xcbc57a86030c51 0x2d41868b0709f6))) (q (q (w 0x2d140f5812109a2 0xdbc1ce80570ed2 0xfb41f88ab706da 0x160c10487a90712) (w 0x2ce2301c3bb0b12 0x13c42674aa987ee 0x1824554860295eb 0x1b743d687b30eee)) (q (w 0x180e3d787bb16ca 0x18cc36ec9f30f69 0x180e30187bb0f6e 0x23962f988e51425) (w 0xefc2c4805707e1 0x2aa622b8b689427 0x1da25a8c3b516a1 0x284c55b81eb13ee)))) (q (q (q (w 0xeec2c185890412 0x133c0598b1c9427 0x2da58ec3bb11ae 0x17cc4a040c18182) (w 0x1eb447287be96ab 0x2c3c28983f71426 0x180c3de87b30a66 0x2c92472c7af0f76)) (q (w 0x192430f829305b6 0x1ec43df85f30c9a 0x18443d087670f4e 0x1ee42ac8489091e) (w 0xfdc57e4b0f8f6a 0x1eb41dd8a130b06 0x22c42ac8b0f0c6a 0x1ed43d985330f72))) (q (q (w 0x1aa41e68b389427 0x16cc3d387b10c92 0x15b43de87bf0be6 0x23945098489091e) (w 0x1ebc3dd86030f7a 0x1542354c7bb14b6 0x9a22afc55f032e 0x19242ef85910b1e)) (q (w 0x157c3df86330be6 0x16b4560848f0912 0x18443d087b50a56 0x1edc3d887a70ece) (w 0x180c3de87af0d52 0x16d432442698f76 0x2b022afc5f30a26 0x1ebc3018269132a))))) (q (q (q (q (w 0xd9c36685fa84d3 0x17ee1ec8a308b6b 0x16d2301caf70f6d 0xfc214cc2990896) (w 0xa6432445b5877e 0x48426842998c9e 0xf6c2e546a98872 0x1d9e4f987b68d9b)) (q (w 0x142a472c3b507d9 0x158c575450b880a 0x28ca509c3790816 0xdb45484a318816) (w 0x1edc31689f294b7 0x1aae1ed86aa9523 0x24fa560c6cd15d5 0xa0c18946ab8d56))) (q (q (w 0x18343038ac695ef 0x1ebc55f87af04d2 0x50e0a184ba84d3 0xeba563c2670bc5) (w 0x14ac57785770ab6 0x264c31587a70f62 0xebe3db87b90b1a 0x1ed22adc37b139d)) (q (w 0x167c58343af875e 0xeec267811f1302 0x139427184d3075e 0x13643d684e70e46) (w 0x1eec3d782690f7e 0x167e4c0845a875f 0x2c741fb85190f5d 0x7aa3d8c26909a6)))) (q (q (q (w 0x26042c185890b3a 0xeec267811f023a 0x1eb4273872309a6 0x1c8e3d7826909b2) (w 0x1b724e7c5f30c39 0x1efc39187b70c56 0x18341d7c7bb075e 0x1ed43d88a908dbb)) (q (w 0x1ebc3df84d90f5a 0x181c4ca426984d2 0x1ebc1d786dd04d2 0xebe1f0837884d3) (w 0x9a236ec38307e5 0x1192134c7af157e 0x2d8c3d547238852 0x1e842a38aae8f63))) (q (q (w 0x10a43dd860f0f6a 0x1ef433289630972 0x1d1406987bf0c5e 0x34c39145478f56) (w 0x2d6449485228f6f 0x258e3d487b304d2 0x11e43d684d30a8d 0x28f451b8a7d0e02)) (q (w 0xe6c1f683ad09da 0x258c27a88af0a4a 0x1ecc1348b591252 0x24fc58445478f52) (w 0x2d64494849b0f7a 0x11e43d487b304d2 0x1e5c1f1837b0f62 0x148c23c84f906da))))))))) (q (q (q (q (q (q (q (q (w 0x9a45ac89290a4a 0x1efc3d687a90f66 0x2a6c3de47018a8e 0x260459987668f2f) (w 0x1ef42f987970f6a 0x1ecc134849b146e 0x11e431585d50f52 0xfb41dd8ae68ecf)) (q (w 0x24a427588af0736 0x1ea43d9826916b2 0x148c3df87010c56 0x1ecc1348b591252) (w 0x299c57547978f52 0x24a445783a70736 0x1ec63d487b316b2 0x1e5c3d884eb16d5))) (q (q (w 0x1efc1348b590ece 0x24a429287010baa 0x1ea43d9826916b2 0x24a427c85228e03) (w 0x151c3d487b316b2 0x1c043dd84ff06da 0xeec301454784d2 0x24a41cd87b107da)) (q (w 0x1efc3d487b316b2 0x1c043dd84ff06da 0x24a4292854704d2 0x9a43d487b316b2) (w 0x13fe1cd8ae884d3 0x9c613886a10d59 0x27ea2a3c66b0f7d 0x10a4594460384da)))) (q (q (q (w 0x151e2a382688d43 0x126c29183d916cd 0x1ef43d987a9147a 0x19a43dc840f0cce) (w 0x14942a387af04d2 0x1efc33487b9081e 0x9a62a387af04d2 0x19322a3c4031479)) (q (w 0xf74036470189ce 0x1d9e49e861e87bb 0x2b723cbc4d90fb5 0x78c18747a989b2) (w 0xf3c22682948f63 0x4bc09681af03fa 0x7f62738adc825b 0x145a14ac2e30fb1))) (q (q (w 0x79418943cf89b6 0x1ece2d38a26889b 0x268a3dac6310f81 0x9141a847b98c5a) (w 0xb7c193834e915f 0xd3c14b864c92c7 0x13cc1bc4297864e 0x289e28f89a389ea)) (q (w 0xd42548c4db1655 0xa741894a9b8292 0x171c1f94aaf861e 0x5c009876a957f) (w 0x2bac3ea4ae78f9e 0xfb41dd87d30b4e 0xe9c1b684d90f96 0x2bbe3ed83a10736))))) (q (q (q (q (w 0x1f43a38aab0dbd 0x11e43e787c711b6 0xe6c1b7865f0ca6 0x1f442d887a115de) (w 0x54c17189789557 0x1f43a386df0f86 0x8ec3e885b10f42 0x1f42577c6530ba2)) (q (w 0x2bbc57ec7d50b52 0x1f4c2d687d095df 0x1c0c57788da9613 0x1f3451e84ab0fb2) (w 0xe9c1cd83a11556 0x1f3c3e3836d06de 0x2bbe0068ae69557 0x172a587c1570f85))) (q (q (w 0x5443a34b1d8c4a 0x1c0c26c85151653 0x166c51e84a70f9a 0x1f3c3e387db163a) (w 0x2c2432f865308f2 0x19643298a92963b 0x148c3e64a938be6 0xde43ed84571526)) (q (w 0x1f3c3e3858b0b36 0x2a4e3eb8b091556 0x1f5c3298479139d 0x1f6454985cb0aae) (w 0x1f2a4e7c7db163a 0x273e58489cf14ce 0x96c2e881bb0461 0x15fc2f7827d15ce)))) (q (q (q (w 0x181c49f859d0afa 0xde43b58459089e 0xfcc1da83bf0102 0x2aac3e787c707da) (w 0x16c43d08b09139e 0x1c0213ecafd0fa2 0x1e411b445992de 0x273e12e82348e03)) (q (w 0x2bf2549c1e5061d 0x144a573c27d081e 0xfdc3cb865f0ca6 0x11e413e8ae70f9a) (w 0x2042d587a08a27 0x2cc202876b0faa 0x133c46d837900aa 0x2aac55483bb11ae))) (q (q (w 0x1f1c3e7827d095e 0x1e5c28987ca8f2f 0x1e5e12b82348a27 0x104c36f8aad0e8d) (w 0x103c3e684790cbe 0x169c3ea83f70ca6 0x9f613e85130fa6 0x10f2289c07f07e9)) (q (w 0x6a411c48db889e 0x1ddc49f4aad940a 0x1f545a884050b36 0x2aac3e787d10b52) (w 0x2c762bf823895cf 0x197c3298b0f0a29 0xcc11c4b0f89b2 0x1f6c23c8b0e9657)))))) (q (q (q (q (q (w 0x2aac1bc8aa90f96 0x2c3e57387c70f9e 0x25741f580331639 0x28dc2078389127e) (w 0x16a43ea827d147a 0x2b9c3e885b10f42 0x9f63e387cf1556 0x9f43e68b0f0e8d)) (q (w 0x1e8622b8a2884fb 0x28a626780b30991 0x28f213ec27d1611 0x8da555c4a31156) (w 0x113c2664ae784ba 0x17bc3094b0f88ae 0xf5c1e145318a62 0x2ce652c84b2963b))) (q (q (w 0x148a577c7cf15dd 0xa0c1864b598822 0x2d965378a7c96c3 0xe741c486090ad5) (w 0x2dae0dd81a896d3 0x2dc603d80770ed5 0x2dd618780b10615 0x15da0b0c1610e3d)) (q (w 0x1ec1f941d183a2 0x102c1f64b77870e 0x154410b857696f3 0x196c32f86550b7a) (w 0x2dee14e8332842f 0x2b40bc4b7d8416 0x133c2288b5c96ff 0x2e061cc8b5d89a2)))) (q (q (q (w 0x155258ecb1d07e5 0x9445464b838a56 0x5dc0ba8238970b 0x2e2620986ea970f) (w 0xfd45c5c3ad0af5 0x16245b68582971b 0x2e3e49c835296db 0xfc25c8c39f01f5)) (q (w 0x1a125c0c3f51702 0x155c2a84b938d2a 0x2e5e1ef8422972b 0x2a325ccc19b0aa5) (w 0x26942f14b9b8476 0x8442d249a58af6 0x2bce1218af2973b 0x2b4421f8451099d))) (q (q (w 0x2e86228843e973f 0x282a5d1c19b10cd 0xe741f94a0b8706 0x24a25d2c40b15d6) (w 0x2ea62928ba789e6 0x90c1a84bab8a42 0x2ebe2958576975b 0x177a5d8c39d12b9)) (q (w 0xf6c2c44bb38a56 0x1e3c3ff4bb58b0a 0x2e8e5d187cc976f 0x1b8a5dcc0d908c9) (w 0x2eee400874b02aa 0x22825dec59d0b09 0x19a42dd4bbf8cee 0x16145ce830e9783))))) (q (q (q (q (w 0x343644b9d976a 0x1dba5e1c8810026 0x2f163f58013001a 0x340bb81750461) (w 0x1ae25e3c1910026 0x8c4015805516ea 0x2f260ed830f046a 0x8d411880551615)) (q (w 0x2f2e2148ae09617 0x2c2a5e2c0171789 0x5c5e34bcd96ea 0x2f365e6830e978f) (w 0x239e473833b1289 0x1ae22f0c4290bc1 0x5c3ac800d0026 0xafc18549458eb2))) (q (q (w 0x1d24102820b179f 0xb041184bd1928a 0x25140ed8bd117a7 0xb944b989350e92) (w 0x1dca5e8c8e705d2 0x78c0068bd5802e 0x2f3c5ebc80503b6 0x1f744b982e505d2)) (q (w 0x2f4419d88e7126a 0x340098bd497b3 0x82c5e94bd5900a 0x1f745eb8bd517b2) (w 0xb941748bd10676 0x2f4649a897311ce 0x1772523c559148d 0x12043fe4bd38852)))) (q (q (q (w 0x2f6605a84d097af 0x8c25edc2a30615 0x2f2a5eec1bd036e 0x114421e4bcb8cba) (w 0xf601e80fa97bf 0x2f8611c81dd13bd 0x2f8e0ed8a03061d 0x8ba14dc29b17b5)) (q (w 0x1cfa117c1bd036e 0x8e25edc4d909b6 0x136c5e54be5834a 0x2fa647c880a97cf) (w 0x136e3f384db0e4d 0x2b825f5c4e716a9 0xa141864bed89b2 0x2fc60ef830e97df))) (q (q (w 0x21825f9c9d717dd 0x2f6e5ed872f09ce 0x17cc37a4bf58a2a 0x195c3104bf78df2) (w 0x2fee02b830e97f3 0x2ff63e483410f55 0x1f425ffc6070509 0x7942c44c018a56)) (q (w 0xdb41b784f89807 0x26665ed8998980b 0x2fe252ccc0514b1 0x7944e94bdb8eae) (w 0x130c5ef4c078462 0x1542261c5ef0c1a 0x6843804c098ab2 0x105c20e83788e03))))))) (q (q (q (q (q (q (w 0xa401782369817 0x96c12b8944981b 0x8441078bc8981f 0x30463ac87789793) (w 0x293a609c1dd1779 0x7ec0d782930796 0x16f432586490b76 0x47426745bb8cd2)) (q (w 0x16ac2e04a4f8782 0x1dc03d86b88b83 0x18bc4938752982b 0x305e3ac874f0eca) (w 0x306612f82611289 0x147a60dc04101f5 0x19e45504c1d8836 0x307e4be85de9543))) (q (q (w 0xde2610c6791595 0x47c2664c23883e 0x24c63348930984b 0x1ea6284815d0f51) (w 0x1992613c4d90ea5 0xeec1f84c298b56 0x104403e83f09857 0x1d243188764985b)) (q (w 0x298448d8800985f 0x29860b38c209237 0x1c123d7c9950f5d 0x1c2a4cac7f5090e) (w 0x1c3a610c7030c22 0x21ba618c481090e 0x30c6618871b0906 0x213441f84930e15)))) (q (q (q (w 0x18444854c319862 0x21a424187149867 0x1c64241886c986b 0x235633088d4986f) (w 0x182c3088bd7101d 0x1161d2804497af 0x18443b184810ea1 0x79c47e4c398c16)) (q (w 0xdb453e891091fb 0x7040dd82369877 0x2e961b68ba4987b 0x30fe1b683c31159) (w 0x1552620c2790619 0xcdc3fe4c438cc2 0x1a6435a4c458f92 0x1b640b487548d6b))) (q (q (w 0x794150416991da 0x311e0e5858691db 0x240a624c6750b81 0x1254494490389da) (w 0x41c17d4c4b8a46 0x31c0814c4d8646 0x31462f882aa989f 0x314e25382eb189d)) (q (w 0x1de23bbc53d0eed 0x14f429947798a7a 0x14e02983dc8a67 0x2eea1eec5410b45) (w 0xd842fd45a382d2 0x2eee3368a8c8bf7 0x259a3d9c6690f65 0x199c5aa4967802e))))) (q (q (q (q (w 0x1ee633487b896ab 0x1c8a5dcc5071771 0x14145934c558a06 0x258e3338962964f) (w 0x7425b4c35f16d1 0x199c4ce41d18c76 0x2cee3198b3a933b 0x2d725c2c6771709)) (q (w 0x58c0fe4b5d942a 0x26a60c289a883fb 0x1992629c18f18a5 0xdb45724c578cce) (w 0x2c0e3338b0295cb 0x1932580c5071601 0x14e45924c598cda 0x2bb63388aec964b))) (q (q (w 0x145a62dc503097d 0x19b414b4c5d89fa 0x1ede28287b6852f 0x2a62565c3371595) (w 0x14dc5344335866a 0x2c463398b1094d3 0x2e0a62fc5a71261 0x19c428c4b838b5a)) (q (w 0x298619b8a6098c3 0x157a631c33911c1 0x199c479455f8cbe 0x29fe3398a7e91e7) (w 0x3a6074800b01d5 0x2c9a075c19112cd 0x140c5b149678c5e 0x7462d781d0964f)))) (q (q (q (w 0x2a4259dc66f1675 0x18ac62b4a9189fa 0x2a3633c8a8c96c7 0xcd2576c16715d9) (w 0x140c35043358cda 0x315e33b8c628d43 0x26022afc6530abd 0x1fac5e24c638bd6)) (q (w 0x240058124978b 0x319619d8664824b 0x3162633c3bb1859 0x16a454e4c598656) (w 0x31a62708b54953b 0x2daa635c3bb1701 0x8240f74c6d8066 0x2742637c57f00be))) (q (q (w 0xc8c5aa4c7186da 0x31d60c9823698e7 0x17325e5c4d91795 0x69a63bc53f0a82) (w 0x67c4c64c79830e 0x31c6638856a98f7 0x74a63ecc3f12b9 0xeb462d4c7f80be)) (q (w 0x15644534c8187e2 0x17c0f54c839126 0x2d52642c5850b06 0x182c4074c8789a6) (w 0x316e2148c5a9913 0x322e040807f0d71 0x270a646cb170ec9 0xeec4564c8f8102)))))) (q (q (q (q (q (w 0x16145da85a49923 0x223c2ac88a28b4b 0x2e1e00b8b869927 0x3400980170da5) (w 0xefc0e94c95910a 0x315441f4c978012 0x17cc4274c9990a2 0x183c4064c9b9096)) (q (w 0x327e30887fc993b 0x160a650c4d91021 0x2ac0934ca38b8e 0x329e0ee8230994b) (w 0x2f2e3648bcb123d 0x32a62e783e90b05 0x1742655c0ab0619 0x1d5c3104a199432))) (q (q (w 0x32be27a8a36995b 0x221444085f31111 0x247c2f98bc29963 0x3400980170da6) (w 0x9dc0754cb39962 0x22842f9889c996b 0x1cf4270885e996f 0x32ee32e8bb29973)) (q (w 0xfd2351c68b0d45 0x1f62475c08111d6 0x1d5c3b04cbd8be6 0xc2c5ba8bfe997f) (w 0x2d9c1af83ec97ff 0x4845ec830c96cf 0x33060f28bcc97b3 0xd941b0836b1699)))) (q (q (q (w 0x331608f84ce9987 0x32fa663c3bf0b11 0x2b4265fc60f0c16 0xcc41874cc98782) (w 0xc22665c313196a 0x8e2666c32f04ee 0x30c428a4ccf80f2 0x334e0d286b899a3)) (q (w 0x7945e48c110b09 0x25ca5e4c9350e92 0x15435c4c0f981e 0x335601480ab1823) (w 0x16840f287790b49 0x239c0c289350e92 0x15da2d0c97304b6 0x1634330865d12fa))) (q (q (w 0x2f6a2bbc7650eba 0x183c3b08763059e 0x1bf43058763090e 0x239c308875117a2) (w 0x335e2438c5497b7 0x336600780150d71 0x336e18980551405 0xc2a666c11b1999)) (q (w 0x2ac1894cdb99b6 0x337e30588e699bb 0x183c3b08c690ec9 0x45c090871f0ea6) (w 0x1d8c5ba8313062a 0x1d24473827f19be 0x9fc1854ce1926a 0x334e669897299c7))))) (q (q (q (q (w 0x239c49a87490236 0x1d4c0918cd299cb 0x337c3b1876518d2 0x239c3078761062a) (w 0x1d241898ce50e3e 0x3042669cce1126a 0x8e44b94c118052 0x2f6c66982cd1822)) (q (w 0x1d241898ce111ce 0x2d543b24c11926a 0x33960e688dc99a7 0x1d72673cce11915) (w 0x339c46e875b1976 0xa043b0875704ce 0x24d43a488e71822 0x2f2460f4cbb99be))) (q (q (w 0x32ec0cf8cb50eb6 0x337c32e87590eae 0x3044140876104ce 0x25cc49a874911ce) (w 0x24d43a4830b0503 0x169410785849823 0x339e12386d89977 0x32d42c285a11615)) (q (w 0x336447387591792 0x24d43a4830f19c2 0x99c60f89730502 0x1d8432e89811822) (w 0x1d24473828111be 0x1d843ab875b126a 0x239c1408cdf11be 0x1d7a140c9350e92)))) (q (q (q (w 0x1d240f281cb0aee 0x16863ad8281126a 0x303c11b80230391 0x32d416386b90b42) (w 0x2f6c3ac827704fe 0xa040f181db11ce 0xb3246fc9350e92 0x67c11b8bc999aa)) (q (w 0x239c5ed8945181e 0x24d43a4828103b6 0x2f6c1168bc8981f 0x31425e4c28111ce) (w 0x59407886210172 0x1bf436c82e3090e 0x8dc06780df04ba 0x2f6c32b81a5059a))) (q (q (w 0x2e64b9874b11ce 0x2ac166822713a5 0x2f6c60780b90d72 0x7940f181db11ce) (w 0x1d241868bc90502 0x237c2d08973126a 0x18443a8860b0ec6 0xb322d0c97311ce)) (q (w 0x2e435c80ab11aa 0x2f2461e8569128a 0x76c4738bdb061a 0x1d24140897303c6) (w 0x155c3b1875b126a 0x1ae40408c3c8173 0x168405c827f196a 0x18443ad875112fa)))))))) (q (q (q (q (q (q (q (w 0x76c47387590c16 0x1d244b981e503c6 0x32b205cc281126a 0x1d8c37e82e3090e) (w 0xb343a8860b01be 0x2f6c32b81a50c22 0x1d844b9874b11ce 0x1d2414080b90602)) (q (w 0x32fc5fc45a1926a 0x36c37e82e3090e 0x78c2d086b90e96 0xa0449a874912e6) (w 0x1686473860b0ec6 0x31ec46acc7113a5 0x67c11385770ebe 0x7940ed81cb0eb2))) (q (q (w 0x182c14089350e92 0x1684166457791ce 0xc044738bdb0aee 0x24d43a489730172) (w 0x121c4ce40b98502 0x1d4405c875a8503 0x239c30788e70c22 0x15c02f83f08173)) (q (w 0x16864c385848aef 0x1d6a46fcb170ebd 0x48458549878b52 0x299c1af83889793) (w 0x18bc3264bdb8776 0x19a42f9864a981f 0xb744cf4c118b1a 0x1c3428286fc933f)))) (q (q (q (w 0x1c2c28386fc983f 0x31c61958bac98a3 0x1c14186831516a9 0x182438d85f31396) (w 0xef40148b7f1842 0xfb41f98a4d098a 0x14ac22f871d09a6 0x1c54389860d0e32)) (q (w 0xde4628838114ce 0x13ac384871109d2 0x307a4e5cc1f02ba 0x1c2438889cb0d4e) (w 0x17cc62c49cb82ba 0x4c00b86fe949b 0x3146388800d0e22 0x5da0d9c1b31245))) (q (q (w 0xbf2491c017001a 0x16bc4454cad926a 0x1e8c1344cd58b62 0x3366083872e8f47) (w 0x33624d3c637134d 0x18cc3f74cd9822a 0x3443854cdf8c6e 0x19c43324ce181b2)) (q (w 0x5c006892099d3 0x45438f4ceb8026 0x34c3e44ced8216 0x33aa677cce10e06) (w 0x3435d4ceb90ca 0x33c643a8013002e 0x262a5e1c0171785 0x121c3db4cf38336))))) (q (q (q (q (w 0x1f640cd889099eb 0x33e620985d099ef 0xbea67dc0d90571 0x66c4cf42fb926a) (w 0xb5c0a7834e99fb 0x374070817699ff 0x340e2d886649a03 0x2e2682c24312f1)) (q (w 0xd1405c4d078676 0x287c454880a9a13 0x1c4c0a7875a9153 0x290e0c58a42943f) (w 0x8da00fc01f01e5 0x28841bc4d0b8342 0x210c40a841b1472 0x343603987509443))) (q (q (w 0x2bc2687c4e306cd 0x116c48a4af1864e 0x344e1088bcc9a23 0x188c1e2839106cd) (w 0x18b447985f70af2 0x12c0ec45f78b1a 0x139427186ac8097 0x345e1e085889a2b)) (q (w 0x12e10f804b0445 0xd3a10fc4e51a1d 0xe4c30e4d0f9272 0x336a68cc48f0a32) (w 0x45c4854cdb83c6 0x347608f8b149a37 0x2c9268fc07d1855 0x7a44a44d2185c2)))) (q (q (q (w 0x348e03f82349293 0x2c92692c3bb1451 0x277a693c489091e 0x69411b4d298102) (w 0xeec55b4d2b8102 0x1dc1de83f09a5b 0x2f7414d82f09a5f 0x34c64e08c2485e3)) (q (w 0x2b22699cc9b0c95 0x181c6874ac9926a 0x44608880069a6b 0x2b1269bc23b1775) (w 0x24d454c4d398776 0x34ee2d483349533 0x29d24e6c9cd1095 0xc7449a884d1272))) (q (q (w 0xd3a69ec7fd02ae 0x34fe18e866d126a 0x1c2a598c6891661 0x23444244d4199fe) (w 0x350e53e852491a3 0x296c6a088151086 0x1f2449a8815081e 0x1ff418e866d0ffa)) (q (w 0x1ff469d8849108e 0x1ba40a988fe9a83 0x350448a83bb185a 0x1d443fe8d3d107e) (w 0x24e42ea89d5108e 0x1f2449a89cd0c0e 0x72c3fe831d0c62 0x96c12b877c91ff)))))) (q (q (q (q (q (w 0x351649a86649a83 0x2bac1d384c11249 0x10c457283791442 0x210c6a28915081e) (w 0x1d4459b883f102a 0x24d4318866d063a 0x92c2fb817c9443 0x17e41a68c5f049e)) (q (w 0x21242ac866d0c3e 0x1dec42088131442 0x7ba2fbc5ad0ada 0x2e9430280570316) (w 0x103c572879b06de 0x20544218d45122a 0xc743a88b37107e 0x1f8c49a86310cda))) (q (q (w 0x15c517884880af 0x16b42fb85ef0be2 0x27544d786db1272 0x1ff433685d50c0e) (w 0x1f8c47f856d0396 0x1f2449a81cb139a 0x1f8c3fe831d0c62 0x166c1da858680af)) (q (w 0x2dac21085d083df 0x8d40a9802b0dd2 0xd3411d834f0462 0xc743a88b37107e) (w 0xd322fbc9350cda 0xeec61686e904a2 0x17dc4248d3b122a 0x275449c8b37107e)))) (q (q (q (w 0xc7433689350c0e 0x175442387510ffa 0xeec571883c869b 0x18c449a89810b12) (w 0x17de425826d063a 0x14922fcc3bb1229 0x23fe25686058822 0x211c3fe85f70f91)) (q (w 0xd363a8834d0bef 0x302a4e6cb650c09 0x1494510c52109e6 0x1ba44e6872c95c7) (w 0x1c2c0a9814916cb 0x2cdc41f8cff069e 0x19b449a88151086 0x181c49c4c5f863a))) (q (q (w 0x1ba40a98b849a77 0x13a45094b858822 0x210c207892515ca 0x134c3dc4d47902a) (w 0x351c4248b850a3e 0xcd40ae8915095a 0x317c49c82d70e16 0x1ff418e88450b5a)) (q (w 0x2e163e4856d0ea2 0x15e3f18057069a 0x54c0a48b65107d 0x1c2c40a884302ae) (w 0xb6469f434d829e 0x317e2018ae496cb 0x34d26a4c1cb1959 0x1ff418e866d126a))))) (q (q (q (q (w 0xd343fe4d358fc6 0x17da69ac7511a6a 0x24d469a8b8515ae 0xc7402b82670c62) (w 0x15e3a887e30ffa 0x29f219ac3350ff9 0x24d462645f78806 0x2f40764ad78c62)) (q (w 0x27562ea89d4970b 0x3512626c02b16d5 0x16b44224d358c7a 0x2d1c25185209a97) (w 0x269e49a89a69a9b 0x148429184a51815 0x353e13682fa9817 0x211a6a8cd0f0ff9))) (q (q (w 0x2e5c1f849f393e6 0x19bc5174b97915a 0x3556303884a9aa7 0x340a02bc057109d) (w 0x9145dd4d57926a 0x356e2d882d29ab3 0x20fc69e8d5704dd 0x19b431887ab02ba)) (q (w 0x34f63a8884f0ffa 0x24d449c834d069d 0x1d443fe831d0cda 0x18546ad87aa9aaf) (w 0x1f8c4278d57066a 0xd345dd433580ae 0x2b9451e8d469ab7 0x108467c856317b6)))) (q (q (q (w 0x91412188490dd2 0xcd448a8d5b0476 0x210c3a88d3d1aae 0x15c3d587e3102a) (w 0xde202bc7fd109e 0x173c4c8833587c6 0xbe649a82f89a7b 0x4340884d4784da)) (q (w 0x163451d8848821b 0x340c42241118b16 0x355e51e89109477 0x24a46adca3d0a49) (w 0x28f26aec4f309ea 0x357e291852509ea 0x1d426b0c3f70f65 0x10842914d6382ae))) (q (q (w 0x359e67787509acb 0x147a69ec4571a79 0x2cc2614d6988f2 0x103c2e844c38bde) (w 0x88603982209ad7 0x2cda6b6c60f00ad 0x13645aa4b378cf2 0x24d459b87509adf)) (q (w 0x1f8c427831d107e 0x73402d8b80966f 0xc746b74d718b12 0x35ce18e8b549adf) (w 0x7fc3408d191a29 0x19e45aa8bbb0c96 0x204c0ab831d0c62 0x20fc0ae877b1082))))))) (q (q (q (q (q (q (w 0x1d44425884d0fc6 0xb8416f8d6d1936 0x19e6427884d166e 0x2cde102820f0b0d) (w 0x1df2611c4191845 0x19e268cc26104be 0x19e63fe80570c16 0x187c311844b0bf9)) (q (w 0x166659685988897 0x24222fec5590b81 0xb8c3858b2d94fa 0x210c2078a5b14ea) (w 0xc7433c8935102a 0x234442787fd0fc6 0x213c3368631126a 0x27cc42287fd0fc6))) (q (q (w 0x19b43188935108a 0x21343fe87e3109e 0x24545158b2c91a3 0x210c1a782e30e16) (w 0x19b433c8935102a 0x21343fe87e3063a 0x260468880570c1e 0x234402b884f0c1e)) (q (w 0x2494269846e93e7 0x210c62f811114fa 0xb8c3858915102a 0x24d45dd834f0476) (w 0x213c18e866d0cf2 0x234442687fd0fc6 0x34ca088c9f3108e 0x444424858d0c1e)))) (q (q (q (w 0x19b431889f3108e 0x1ff43f1884f063a 0x1cb2088c057109a 0x29f428f446f9606) (w 0x15c30581108cf3 0x234651e85208223 0x357a4f9c4171479 0x1d4220dc4f30836)) (q (w 0x1ff40888b2d869a 0x23a44c7888a8223 0x344616c834e931f 0x34ce316862f10b1) (w 0x21725dbcbb71021 0x136442f4d6d8c56 0x76c4e94d75914e 0x35e62a585e29aef))) (q (q (w 0xcca5a0c1e31681 0x35ee1868313040e 0x11a26bec081046d 0x24126bfc35706b6) (w 0xf343244d818486 0xb5412683529b07 0x261e4c3875e9b0b 0x29aa196c6a30659)) (q (w 0x2ee225bc515096e 0x1fc50246a388f2 0x303e26c8c0e94d7 0x35b26c3cd031125) (w 0x18ac44b4d6d8c5e 0xfc07f4d898c5a 0xc3c5bd83129b17 0x7946674b7b83ca))))) (q (q (q (q (w 0x36360408238999f 0x22926c7c5a710b5 0x35b66b688610c6a 0x21a26c8c62b0d91) (w 0x18b43ed4d938c5a 0x159413085d09b2b 0x95411a4d978826 0x1ac1bc4d9983b6)) (q (w 0x279414a87029b37 0x27945118706852b 0x33bc06a86fc93cb 0x7845de4a2388be) (w 0x1c743c7870c977b 0x367e53f88a09b3b 0x248e0c880131245 0x368600b8013024d))) (q (q (w 0x368e31a8639112d 0x19926d2c0d918a9 0x16c44fc4da799aa 0x36a616c8a8a93f3) (w 0x23826d5c37b164d 0x22045e14dad85b2 0x27a626989e89787 0x36be37b82d90dbd)) (q (w 0x1dca6d8c3f71199 0x31723b4c7690672 0x309c3b24c5d89b2 0x1ce419588a0984f) (w 0x1ce4084885a9b67 0x36de315884a9b6b 0x36864918da10625 0x34463a38d110ec5)))) (q (q (q (w 0x243a6dcc32b16a9 0x45432c82fd0432 0xbf605187748433 0x1d922f0c6590bc1) (w 0x18c44304dbb9776 0x199418e82189b7b 0xf3458942198c7a 0x672589c6490c9a)) (q (w 0x190c53a4dbf871e 0x2164319885c8c87 0x46c68d4da39b46 0x37061fb80969a37) (w 0x36ca6e1c4810f1d 0x36826e2c34f11c2 0x2bc468a4da181d6 0x37266d8809c9b8f))) (q (q (w 0x372e37c862b0de9 0x3736004800b0251 0x373e45086310fe1 0x13be27780c90271) (w 0x36f26e8c0c701f1 0xba45ab4dbd8c7a 0x374e23c8c5496af 0x24826d6c6731b59)) (q (w 0x8626eac11b022e 0x25a10cc33b0cda 0x16741094dd780ce 0x234a109c06903c2) (w 0x2252469c75b0336 0x226a6ecc8a10c5a 0x34ce69988610c72 0x376e44a863910b5)))))) (q (q (q (q (q (w 0x377600a80190d75 0x377e450862f10b5 0x3786198832f1289 0x1df26f1c4af0271) (w 0x2c843b04de5865e 0x3400b86ce9643 0x52c3944de78026 0x10a40a18c549bd3)) (q (w 0x37ae31b87dc8287 0x248a6f6c11b0ee5 0x18cc4234205840a 0x18cc44d4def9096) (w 0x1fc451787f49be3 0x18ec44c4a2f8fda 0x55436b4df38fea 0x339c3af4df58296))) (q (q (w 0x37de31887ee99cf 0x37e631d862d0fed 0x37ee3e0863b0fa5 0x37f63ae862d0ec9) (w 0x5866fa81610db1 0x24626fac6370ec1 0x18f43a949199b7a 0x18c44524dbd8e92)) (q (w 0x18ac3f94dff8c6e 0x215a6ffcdff0fee 0x51c3984e018c5e 0x1c5c0b3880a9c07) (w 0x55c0a887069c0b 0x55c0b386fc9c0f 0x199424184b69c13 0x21f46f344b781a6)))) (q (q (q (w 0x1c7424988a69bcf 0x3836273873c9c17 0x383e38e8483109d 0x1c4a706ce0d114d) (w 0x37e46fb4e118906 0x384e1dd8b6c9bef 0x325a70ac5b10eb5 0xeec5b681cd839a)) (q (w 0x36246f888a49c2f 0x224a6f8c6651b13 0x386e42b8e1995be 0x226a70ec6650b62) (w 0x21826fbcdf91bee 0x20f26fcc7f7022a 0x14244278c310f1e 0x22845b1889c9c3f))) (q (q (w 0x2b32711c89f1c43 0x1bdc46786f317ee 0x2fde6148716919f 0x227444a8cb71765) (w 0x222c2f98b229853 0x2c8e4468893111e 0x3322590cb210e91 0x35b46c48b3d1742)) (q (w 0x389e0bb85889c4b 0x2f0c714c62b0f3d 0x133c4f084d09c57 0x38b6315884e93c3) (w 0xdcc1db8b051689 0x35b422d8d88876f 0x1c1424187e2968b 0x1be453188a09c5f))))) (q (q (q (q (w 0x38c62738b5494c7 0x288a454c2151151 0x24d417f4a23855a 0x2b961b58ae485ff) (w 0x296a455c3751155 0x2b46554a5b86d6 0xda61b48c3a815b 0x238261dc33719fd)) (q (w 0x19bc23848e18cee 0x317e1b58c5e88e3 0x361245ac3391169 0x97c1094cab866e) (w 0x97e0088e248427 0x26324ecc63113b1 0x5bc0ea498d98ee 0x1b1629c86c483ab))) (q (q (w 0x27e2598c5391661 0x54c6c049f98682 0x34160a98d0499ff 0x16626c0c3411b59) (w 0x285457a45998a72 0x23ee63b88fa95eb 0x143a6c2c6710c41 0x19ac6074dad866e)) (q (w 0x1c8e27e8722981f 0x2a9a1e7c4fd079d 0x140c0a144fd926a 0x140e6c48b228287) (w 0x3442553c5ad13cd 0xdac4554b238172 0xda61b8836886d7 0x27fa455c34319f5)))) (q (q (q (w 0x16a423849ff926a 0x84e198821288e3 0x157a12fc25f1bfd 0x19cc6d6455f8cb2) (w 0x344663b8d3c99f7 0x30421e7c14b079d 0x18d40a14c118c5a 0x30a66ec8c288287)) (q (w 0x2a9a1dbcb33076d 0x1645cf4aa78c66 0x227c614888c9a7b 0x100620088ce9853) (w 0x29a2104c2091245 0x163c2c8842704d6 0x14ac0e885dd0bbe 0x223a0e8c62b0be6))) (q (q (w 0x109e332826b8b62 0x163e03982471315 0x12ca238c58d08e1 0x31a2259c52515b2) (w 0x31e416648cf8646 0x2d8c6414c79853a 0x53436b4c838c46 0x2a0e54186fc9b5b)) (q (w 0x37663b281450e7d 0x38963af81450e71 0x36b654181451b59 0x129629084a5168d) (w 0x295429284ff0965 0x2d1e6bf881289ff 0x215a6bfc2110b49 0x2eba719c7350216)))))))))) (q (q (q (q (q (q (w 0x9fc0bc4baf8b1a 0x38de2d48e1a9c6b 0x38e63f184810fcd 0x38ee0f28cc31799) (w 0x38f66c4898f0cc9 0x320e3118c831925 0x38fe44b85ad111d 0x390644d85ad1125)) (q (w 0x26326a5cd4b108d 0x15fc0e948d591aa 0x28a4364498d846a 0x1bac70187549c87) (w 0x134c59d416182c2 0x2cee03f8c968dd7 0x320c7114e03931e 0x21c4240884e9907))) (q (q (w 0x1fbc2d687ec9c8b 0x1cd42d687369c8f 0x215c2d688589c93 0x389671287169c97) (w 0x2274726c62b1141 0x394631588a69c9f 0x35841f84e539146 0x161c11483f09ac3)) (q (w 0x16ee59285ba9cab 0x9a272bc4350991 0x56436c4e599b4e 0x5666d68a830e3e) (w 0x2a0e3f885a90fd9 0x36b643585a910cd 0x33aa72dc1cb05f1 0x39763be8c950902)))) (q (q (q (w 0x1fc26facdf50e91 0x12044354e5f8c6e 0x1fd2730c89f1092 0x1fd2731c8a30c6e) (w 0x76c4914e399c72 0x227c2d488909ccb 0x100620085189ccf 0x1fc43f68b170fe5)) (q (w 0x303c42d4e698fee 0x22f452387189cd7 0x320c24988bb1c16 0x291e0bb85a4917b) (w 0x1bfc705c2e318ad 0x1bfa736c7730d9e 0x5e237fc77305c6 0x199412f8d891986))) (q (q (w 0x6d445880e7059a 0x1bfc6414cc392e6 0x381c704874a8dff 0x35b45368a009c13) (w 0xb340578e091586 0x30c40da8cc304fe 0x3642561c8b10a12 0x30c4531866504be)) (q (w 0x6e40d34a638a12 0x204458b880c9987 0xc5453b85031b23 0x26045ce830f1852) (w 0xb341338c7f150e 0xfdc03b809b1986 0x39b412f8c6101ce 0x9a456188b114c6))))) (q (q (q (q (w 0x38242848c3112e6 0xb8c25b87fe94c7 0x145470f8bf7184e 0x29ea561c5091862) (w 0x48450084cf0776 0x320c28a84d31586 0x30c44b982691162 0x26045a28a630a12)) (q (w 0x36444054a639c12 0x2c5c38c4ac3900e 0x1c5c38e8713168b 0x320c5618bf785c6) (w 0x22f263fc8b1067a 0x31fc53182cf12e6 0x298e2848c311162 0x2b0a63fc3310611))) (q (q (w 0x30c4661c0b90676 0x7945ce4d918a12 0xb8c6ce4e1f931e 0x14246188ac3117a) (w 0x30a45a2871c9b3b 0x99c18a82e30a06 0xc3c56188bd0782 0x30c40f18b9f0626)) (q (w 0x1bfc4c08e1f0a12 0x14246188e1f1b3a 0x32ec58545039302 0x2d164c7896503ca) (w 0x2d146ce81230dfd 0x26042848c310a06 0xc4c0f28df08a07 0x2dd237fc9811c3e)))) (q (q (q (w 0x16142d28b458422 0x4846ce898f03ca 0x3644281827f0dfe 0x140e53189811c12) (w 0x14246188bf71179 0x22f618e8c0e8dff 0x38dc4508cb710b6 0x2b0c37f898f08b6)) (q (w 0x14246188d911cd2 0x1c12531c5031302 0x1c4a5fbc7dd02ce 0x2b0c0b386ff0b52) (w 0x298c7028bf7126a 0x183c2848c310a06 0x1bfe08d8bf48a07 0x266a281c6110a05))) (q (q (w 0x8d42c383f1041e 0x83e0f383bf00fe 0x266e36785a90d75 0x18445eb83390f5d) (w 0x341c5eb47af8a12 0x2c5c48f4a639986 0x1d825fbc6c90d76 0x29da646c75b191a)) (q (w 0x2844186425f84be 0x9fc5448d6d0242 0x1844458825f17ee 0x298c1348ac3048a) (w 0x1d6c65f8acc84bf 0x3884561825f02ae 0x2e7212fca631162 0x78c71e8a77930a)))))) (q (w 0x2fc07f4b9d9302 0x23dc1cd839f19e2 0x36641f9837b12ba 0xb3403e8193033e) (w 0x318420082cf07ee 0x184406d827f1906 0x298c12f8b9d17ee 0xbf8a06))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14351864145614343323654),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,26598987721399481596559367),(30,7969898747490334834823),(33,7822338328240803946633),(34,941344690761965702),(37,6044430440735662447284741625708582),(41,111611974123661),(43,117660227911766),(86,103366643605651),(92,516126),(95,185597739790337344291409118423098532480364622184644640),(96,64383048328715367900954771),(116,117659959230615),(117,1026919683100868776),(134,117570471193471488694116358),(136,14362820694),(146,102265051635847),(150,9135411188751258165245873797788206449078548275226),(161,34760011924706101771378719),(172,85772108693537),(174,1835103),(176,123155772473377),(180,123154966519841),(181,80273610948643),(182,10847144907794660253702),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(190,14905419600110310195234),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(206,1468229558448218118),(211,95668787273862),(212,100066833784966),(217,16617053857906804222971016431100248073),(218,97318457368710),(230,129207784620171),(232,170161290366647533910717329943088584843298),(233,117661301325958),(234,247605539200129040543652315146),(235,10994736874783114616842),(236,10994736881380184383498),(245,837765199746654346),(246,778304),(247,132506923409578),(254,4612122919274195460125),(258,1026919682966642856),(260,1067478468093370536),(263,131957167349899),(265,8892389092256384262289),(267,279807093823697199881435996207),(268,309513422935706200340051525663),(271,122408351372412926619615298),(272,34156212967058508525854737),(279,833262149740863630),(288,1085495067169652879),(303,329433211812605714639192009839911635763288),(305,797232803033186448),(308,95663820357678),(309,133048558280751),(311,16710942806),(312,16617053857906804222975521130776256530),(313,282280554095039643588122443794),(314,11289920815357093109778),(318,119309226336310),(320,4612231017210057261081),(322,1089971177462849682),(323,1089973376486105234),(330,1116992773347090489),(331,37783433282878050847334432),(332,1427417854162581457445396562946634865632149570),(333,102816753819818),(336,134702725243050),(357,824254950485975182),(361,8053899350),(376,9150427335406826897560),(380,549472143847866410),(381,549472143847866394),(382,37178785865093753489162280),(383,549471593488007194),(406,2515266397298923014271456770277404),(410,8744783633163631526082),(414,12483674175),(415,4611978784842115702810),(422,963817603619627039),(435,14942313105852063088706),(436,132506252288153),(437,8892389116998885998797),(447,194620672491619),(452,963884683024203970),(471,8744783628215627874498),(472,1486246156249423882),(475,8929282601847367581901),(481,1053962173263995018),(483,4501501008774590865485),(487,4722803382066648178717),(494,130307833176236),(515,1026937277300359313),(525,75264524628598619060584605),(531,73144735002669767725662255),(533,12470404365078758055954),(541,1089990970954121427),(542,981902380739747986),(543,1089988771796639890),(544,1089990970819895442),(545,1089990970954113170),(549,921066079429888121172562214964),(550,1058448728716075162),(553,134705946779861),(556,3164372848603151034468179668066333),(557,8929305124793776562390),(567,529885489533338745404964651073),(568,4612231016111888195632),(574,122408203798455938494070850),(594,8892357587952868016281),(595,9187505488733100589209),(599,1026942225639678146),(601,9150598488137800417432),(603,21269879237803836386031532947890495513),(609,9003105606939358675099),(621,8264979100320718872634),(631,8080633257327412322444),(632,8412710713539151020189),(638,38690238431652201280004125),(639,74962034905763282190729368),(640,4464404833902377828377),(645,1085492868750647490),(646,1058471271456235674),(647,38690090632502035633012768),(649,111063963394187),(653,33249260347934903093248014),(662,194621209395299),(663,563003285842771994),(664,614092012594585221007691661490),(665,1859799),(673,136355885326525),(675,9187505493132019638466),(685,9530122311),(687,309521584070648515997811310680),(688,13282160193960348811304),(692,136355549880488),(693,136355079848104),(699,13960044683),(704,8670992143371883397274),(711,4169459582458443063313),(715,13429734148749316948012),(716,307042983687456028022492430370),(719,1090003066991370454),(720,581900129045406470292175224892),(721,15033565217),(722,1080993118353195178),(730,129206576070795),(733,766339072268365679193342763348224099478623042353416699938),(736,4722875446807511826479),(752,4280162600086766542898),(763,8412728726838752854169),(764,129206979223647),(765,1026942225639629000),(766,38690090848697359412887599),(769,4243016880121228550169),(770,15101264017),(801,309522188754829154913249329184),(817,3800457151388492054542),(828,68917073743773313179074713),(829,806178421851078678),(830,38690238463192243689455676),(831,2312442300355490579888528234397714),(832,15089887040847405711394),(834,14315123789751604543522),(835,14499591230488700059682),(836,14647165183078376472610),(837,14794739135668052885538),(838,3187015),(839,120960977158283),(840,3186983),(842,3186987),(843,2150183021712667094620374800023562),(844,3350827),(846,3186995),(848,517964540790104138),(849,977328953398583327),(850,80273610948675),(851,8412728729038447321282),(852,1094495119531794579),(853,74962293200718207926231240),(854,15052993570294320398402),(855,3285347),(857,1026944424797208770),(858,2711851),(859,3187027),(860,80273610948638),(861,80273610948710),(863,2271889873848535090615370251567138),(865,132506990485703),(866,277331515939597768003812868140),(868,1089951383434608754),(870,1085495067505434827),(871,1080944184179867760),(872,702641815480746012),(873,1116972981198831736),(877,1917155),(878,114362699333767),(885,8154023897061215051883),(895,4422028330021761166076769754349600),(896,792729753027223687),(912,1053922586415644778),(913,4243188036150737166358),(929,136355079839911),(939,136347294523422),(947,614085966046638405694568333408),(948,783706608773414975),(949,819735405792378934),(951,837749804301860922),(953,80273610948672),(954,37178785752499914044407826),(955,2040035),(956,1859767),(958,963869287847886934),(960,981864992377716826),(962,1103448986633388082),(965,414381198463688735),(967,563003285842886688),(969,396364600662482975),(971,1085463729074946190),(973,74962293200718207926239432),(975,98967590600828),(976,68917073748282960992862402),(977,102266259095598),(980,4612122917624928018464),(983,9150409314955768307775),(984,846779546028163211),(985,563012083009585200),(986,837769594638655542),(987,4243161012903637934105),(988,563012083009683516),(1037,1117021357562339383),(1108,131951059410991),(1109,391843957598109727),(1110,13557637262),(1111,38689795484596856615723040),(1112,16107552879),(1113,33247747651866065744683025),(1114,4722659247634904252433),(1115,4058747620858488348719),(1116,1117015860474355808),(1117,1117015863091576921),(1118,4612208489316584267835),(1119,783720353071489158),(1120,38689795484596856347164689),(1121,8264979067335235330075),(1122,8412692696941886718105),(1123,4722911482203815600216),(1124,38690090632502035163119641),(1125,4722803380417380745247),(1126,436897547735801887),(1127,4612231017210325721117),(1128,9187505493132220924098),(1129,4464404830053416165406),(1130,9150670556724806910120),(1131,129207382008018),(1132,1026940026280878283),(1133,981904030141407378),(1134,1058448728514674830),(1135,72540161407894961613635614),(1136,4169256928722756689952),(1137,8855139778499468304443),(1138,129206576586950),(1139,1491007),(1140,16107036779),(1141,111062486999175),(1142,1103511113872875695),(1143,8965991420966902775942),(1144,123708346867854),(1145,2535603294400330632715353228902465),(1146,34156212980577554080808998),(1148,4722911480553876947000),(1149,1085495067773821104),(1150,1062978716488294539),(1151,136904298406033),(1152,132506990739681),(1153,8412728727937257545882),(1154,4722659249833994616863),(1155,123709018415257),(1156,16175079640),(1157,963850593868234838),(1158,6752269523437428572296),(1159,4722659249834732945440),(1160,132506252411081),(1161,4722803382616404000799),(1162,14631485535),(1163,8154037410059590205548),(1164,14631256187),(1165,1835137),(1166,707150362641645626),(1167,80273610948732),(1168,1008886590141939808),(1169,1026919682631098536),(1170,132506252443864),(1171,8412728729038447247554),(1172,1026944424327389378),(1173,123709286916160),(1174,14362312799),(1175,107214867234971),(1176,4612194985665601798224),(1177,14765744323),(1178,516155),(1179,963870386218524806),(1180,1117010367546572857),(1181,9150593984536427307062),(1182,1117015865104793657),(1183,9150670557827808493768),(1184,4722929496602459209788),(1185,14315123807345938333762),(1186,98967590600734),(1187,1058448728581857422),(1188,1058466321573306507),(1189,846779546229497995),(1190,1058448728581857446),(1191,1062978718233223343),(1192,16644055165),(1193,36876480672772091640733722),(1194,123709084893296),(1195,136355549806721),(1196,121508719665298),(1197,117659421892654),(1198,117661167575174),(1199,15369683039),(1200,8412728724089906725062),(1201,4612230989720588820512),(1202,16107724911),(1203,562999986703556637),(1204,14362894431),(1205,981847947531182163),(1206,1089990963436904531),(1207,85766269542459),(1208,4612203992863983804478),(1209,1425471),(1210,136354072559711),(1211,136353804124255),(1212,4722659247634971361311),(1213,66524279136286),(1214,1089999759597133854),(1215,8634085096041432768608),(1216,1982691),(1217,129207784661162),(1218,129207784136843),(1219,16107036702),(1220,102816149790859),(1221,4058499894839288782862),(1222,71637525745748511116345478),(1223,16108044399),(1224,132505715417264),(1225,131957100232815),(1226,9150422813659485626426),(1227,1053965469784858720),(1228,123159933321309),(1229,1080944184179867759),(1230,563016481593032760),(1231,4464503913093844484121),(1232,4611978786491785805853),(1233,8412728729037172129949),(1234,4442229025608296464807049447227434),(1235,517946946456313882),(1236,1121528814071316649),(1237,129207314727054),(1238,37783433377478385054007338),(1239,8053997654),(1240,8892384587557446713513),(1241,118211459793031),(1242,38690090848701209583083600),(1243,37783396483988588099002448),(1244,7651115062),(1245,4722911482202137485337),(1246,981884780365078567),(1247,828762947891413043),(1248,950326599370039394),(1249,114359343890567),(1250,136352528539703),(1251,65289669010057027776749704),(1252,38690238463189494776291420),(1253,121506236194840),(1254,8412728714190879137937),(1255,1085463728873414798),(1256,130307833036972),(1257,1085496168627437740),(1258,16308289622),(1259,102816753819802),(1260,4722929492202868924445),(1261,3210026236889792823321),(1262,8633918497494601515146),(1263,8633913992245169733770),(1264,8265127745504016564378),(1265,463043377573878745003681316896),(1266,136349642858551),(1267,36876480744837932821069866),(1268,8154438232074015719456),(1269,1058466319089909895),(1270,1008924522420543584),(1271,4501523521823851372599),(1272,8744333213820420489264),(1273,75264044999737504878313617),(1274,1085489020191482032),(1275,986406529451647123),(1276,463901001410535438),(1277,252231819058208793),(1278,4464391319254533922841),(1279,517946396499173398),(1280,990912328639144083),(1281,103915594293390),(1282,96218677321870),(1283,1094495670428672202),(1284,1103514963975757970),(1285,132504641192071),(1286,65977879126102),(1287,66499000446330310002368610),(1288,6973445756352802979872),(1289,75264524655621865488351426),(1290,14698438810),(1291,129207314825370),(1292,72845455270019982231797816),(1293,8855288433028480860304),(1294,7416487435123968778406),(1295,83569729347617),(1296,68917073725759463754014865),(1297,83568722632727),(1298,1094495120404332698),(1299,68917073725758914401157277),(1300,120960977551507),(1301,8929282601297611768013),(1302,702630265642000443),(1303,74962256091002296636751928),(1304,132505581207753),(1305,118211460284617),(1306,1080963428250878096),(1307,8412728726839155589314),(1308,132506252296390),(1309,64682254265356367849570351),(1310,9187505493132019597506),(1311,4612235524110098907218),(1312,4501550552768538361920),(1313,136351858401432),(1314,8412728725739174199490),(1315,594282251587687005627819835526),(1316,36876480744837930874830890),(1317,120410617782426),(1318,37783433413509929845137437),(1319,1058466873409249419),(1320,8597209675625951494338),(1321,15101264077),(1322,1117016417008984216),(1323,1094477526070542490),(1324,123709689503900),(1325,129206979264717),(1326,64684873982283097050497158),(1327,684577383084515352),(1328,436884901674221593),(1329,8929305096199426809919),(1330,36875705900513246224801823),(1331,129207314809030),(1332,2454431560583041301546289728946210),(1333,96218677321867),(1334,8154037394664548139040),(1335,123708816728209),(1336,4612235518061576962110),(1337,563010433071145022),(1338,4464404833902378024992),(1339,8855495625550381531275),(1340,563012083009732682),(1341,1053958323832209555),(1342,8412728726838417309849),(1343,596749967542681671561671606297),(1344,8892384613399460028624),(1345,131953878491194),(1346,544965794837291033),(1347,13959913611),(1348,8855220852092679471166),(1349,391843957598208031),(1350,4612122903329330561056),(1351,38690238350587407987572768),(1352,436899197540114461),(1353,1058449279075868826),(1354,38690238350587407785787421),(1355,783679667718283310),(1356,576529479162904635),(1357,38688024583653881299591197),(1358,544997684231815238),(1359,130307229155533),(1360,3578961118364319547417),(1361,13557612625),(1362,4722929493302515032126),(1363,517972787932512298),(1364,129207314882773),(1365,616566986015765833424005963970),(1366,819751350858530950),(1367,102816485294234),(1368,13557096529),(1369,71032804631084653700776130),(1370,37783433278374451018612767),(1371,13960298631),(1372,963884683091312779),(1373,4722911482202070376473),(1374,2515308503280075497729613917339700),(1375,1085497815613186190),(1376,1085496168627699915),(1377,1090003059339886656),(1378,132506252296327),(1379,806211411226935378),(1380,4501415414540529909791),(1381,4722659247085215547417),(1382,544999334170386520),(1383,252231819058208790),(1384,986403780672577675),(1385,4462635249165255837419295248351370),(1386,4612109407376003186762),(1387,562982392370028573),(1388,15101239504),(1389,1058469622188777682),(1390,3579091739248066830368),(1391,4722929486155488100384),(1392,4501442453732627988506),(1393,8412728726287990104209),(1394,120410886242509),(1395,1085463728604979342),(1396,1053962173532438726),(1397,1085496168627699916),(1398,4464548950739855573017),(1399,819754099772031030),(1400,123617277192009961460531234),(1401,316950431387276292733771448337),(1402,8412701696994047139994),(1403,1094477525197996179),(1404,4501528034771005661266),(1405,4722911482203211227161),(1406,131953610055734),(1407,70730204191756627243262152),(1408,544983389170819097),(1409,4612231017210325770269),(1410,1080993118353596618),(1411,1080993118353580236),(1412,128655075172406),(1413,7158129430352400441490),(1414,4722884457306241327166),(1415,120411087610010),(1416,4464621029226359300121),(1417,1427417854162500322854617336213607913999630402),(1418,129207382007962),(1419,4612231017211802476632),(1420,13557612559),(1421,6825871803763126566944),(1422,8634058122828555862154),(1423,4381495706021261461097490666356870),(1424,73146874852001716774617118),(1425,74960116007446329566691358),(1426,2535581007851665260734022372622370),(1427,517963990832963654),(1428,819708462119526425),(1429,896312544523829383),(1430,117653516066849),(1431,132506990485680),(1432,277331515939561726010775109666),(1433,1085496717980950733),(1434,7674768884196946591880),(1435,129206173704365),(1436,74961702841851407526166680),(1437,129206978994315),(1438,1058466873409495179),(1439,8929066404872709161106),(1440,846779546028187787),(1441,1058449279075721355),(1442,1067455927635230867),(1443,117654052954134),(1444,8892384605151780503753),(1445,1085495067505197165),(1446,8855495625551522644155),(1447,8892357587952868188354),(1448,132506923581645),(1449,8929070911221921120426),(1450,563016481593065532),(1451,7969817691493336531089),(1452,15101296785),(1453,914299451417124962),(1454,8412701700842472407194),(1455,6494033123002691993736),(1456,1094478076094660755),(1457,4612231017211601076286),(1458,4612230989720387510304),(1459,119311374614730),(1460,1049453075944235176),(1461,128105319817350),(1462,8670987639222433071242),(1463,1121523865061097589),(1464,819735406262214710),(1465,65289890366482862352572564),(1466,103366643761299),(1467,118211459817607),(1468,132504708784326),(1469,8670811983992618975386),(1470,103915862761628),(1471,873796744135131270),(1472,8412701696993644462222),(1473,517972787932479526),(1474,64684246671374755394920582),(1475,4624869764775942602002249773301894),(1476,1085490669525139472),(1477,7489927593560938135594),(1478,59847067495740712520794154),(1479,5030567475053275954190378481352736),(1480,7969898772779303616660),(1481,11031603344631304355874),(1482,1049399193229869094),(1483,8855446083206707806350),(1484,4058752127206894788655),(1485,6530723931569323991072),(1487,599229175598864247485581377675),(1488,1089992620221554834),(1489,1008906378531954727),(1490,132506856267918),(1491,8412728729037776109725),(1492,8412728729038245871773),(1493,1026944424595701917),(1494,38688024583653881232490513),(1495,309521886302103419106020352042),(1496,128107467563142),(1497,4501528034771005661234),(1498,129207784546474),(1499,981838050986819616),(1500,396364601467789343),(1501,562985691509030944),(1502,1085496717980688557),(1503,131950053392449),(1504,4612194985665668907088),(1505,1089970077414260850),(1506,837768498281513018),(1507,8412526042313250930856),(1508,66195846802871445708161179),(1509,4908704644288060514651163515674650),(1510,7158183480145401471146),(1511,846779546699489450),(1512,12416393279),(1513,4501528034770401583191),(1514,98967590600768),(1515,100611824230464),(1516,986399381686542483),(1517,1058466323318309064),(1518,101716571013289),(1519,995415378779332754),(1520,6862977020473640075402),(1521,842269349196808334),(1522,824254950485901447),(1523,34760196392146287500435482),(1524,72540272088352805794349112),(1525,38690238458685344318980125),(1526,4612235510914348630042),(1527,73146948904729977818398866),(1528,846779545893945483),(1529,73146948904731627220058258),(1530,65892213129662372327915552),(1531,73145399157525012236083288),(1532,544999332492337208),(1533,846779544618786955),(1534,963870387493060671),(1535,9187325328253854843050),(1536,819718361281486902),(1537,1058470170803527855),(1538,121510666248348),(1539,72846340763301508094984358),(1540,4464621033075656900646),(1541,8412728728487013326993),(1542,96768768532615),(1543,563013731606028348),(1544,4612231017211802509372),(1545,1085496717980590253),(1546,80274080784414),(1547,1013431425616011294),(1548,1085466478122246174),(1549,7969898747490334834833),(1550,72846193360509896266252482),(1551,119856968753176),(1552,83568655515672),(1553,8892357580805304238225),(1554,990912328639144093),(1555,119853277749278),(1556,9150675063626860986418),(1557,129207314808974),(1558,123708615549073),(1559,12483256350),(1560,1117015867252736089),(1561,824239005419749462),(1562,8634085116382599127127),(1563,8929233021562488823895),(1564,100611824230430),(1565,4722659249834464370713),(1566,128104850071694),(1567,1053962173062168714),(1568,846779546430816403),(1569,463924642387058726),(1570,117659958689855),(1571,129758144315435),(1572,4169432588351288246319),(1573,8412728728488557338818),(1574,128105319817359),(1575,7969822201690302128264),(1576,810742502202212376),(1577,75263159416390583672053896),(1578,517963990832963606),(1579,508942495779250208),(1580,4612235521359776063517),(1581,4501523517975896342554),(1582,4722929486155488034848),(1583,123709756719309),(1584,4464548966684519170080),(1585,1859763),(1586,4722915982503632707615),(1587,1058469622188466321),(1588,4612231017210325729309),(1589,8670996655768073355406),(1590,128106460790951),(1591,130305752514731),(1592,316950431387276286135695024145),(1593,4612231017210392829981),(1594,96768768458791),(1595,16175112368),(1596,57128534202868602909147270),(1597,614091105974070521880817033383),(1598,70730204191751675279655046),(1599,6899884019420209848474),(1600,62869382044766838754787354),(1602,8707921672960638042284),(1603,995364245246730300),(1604,12281905216),(1605,96217066496030),(1606,1089937637861163038),(1607,114360954577031),(1608,129207314751630),(1609,1117025756146180201),(1610,1116991675178483832),(1611,129206978723979),(1612,67707889642668919767105558),(1613,1089988765688963158),(1614,12281856064),(1615,12281626688),(1616,53332555817024),(1617,8892389113699277291697),(1618,981870491076845706),(1619,1058442681200779430),(1620,8892393622247847624847),(1621,4722659247084745785361),(1622,549472143847800858),(1623,68917073748281861346967709),(1624,136355684065397),(1625,9150675030637351862389),(1626,8412557571359201657000),(1627,1090003059340124272),(1628,9150566931049000927325),(1629,1080993118353236138),(1630,9150404784419448447030),(1631,12281880606),(1632,8670843516337842946223),(1634,990912328102273181),(1635,129207784259723),(1636,1058466323049701515),(1637,68915671624569631903293594),(1638,6899906541816393212043),(1639,8670811983992216232071),(1640,5030592243526353851597226603413536),(1641,544998783004934174),(1642,15704383535),(1643,4464630029828476837910),(1644,981870484633411611),(1645,842270998598623371),(1646,842270998262898835),(1647,128655343706227),(1648,963853886832238615),(1649,846779546565165203),(1650,8670987630975357599883),(1651,1080943078694838302),(1652,4501550550019692281918),(1653,1008905284121591904),(1654,85768014356507),(1655,963870386016215063),(1656,98967590600806),(1657,33249260316405857410867214),(1658,4464630029828476887065),(1659,1116992771199459367),(1660,132506721845393),(1661,544971292731113504),(1662,36573806464468972835561497),(1663,4722659249833927499793),(1664,7932973744041330139274),(1665,4722915978655341985839),(1666,4722659247634904244241),(1667,532543),(1668,516143),(1669,792729753027199111),(1670,963817602411536399),(1671,5030567475053275954190378481451040),(1672,8892326058356624605360),(1673,71636012991137276994363562),(1674,123315045737123898500644930),(1675,1058470171944239243),(1676,8892294512816187121750),(1677,7896048723000072126550),(1678,1058466873409495197),(1679,1058466322915385489),(1680,170161290326087660115566784930778454589474),(1681,96768768688267),(1682,129207382007955),(1683,20771641885508748052392930660361502754),(1684,8633913992245169700999),(1685,100617126535303),(1686,129207314808967),(1687,120410483073163),(1688,544759812873980637689794158690),(1689,15705260155),(1690,576521231751929915),(1691,797205857883873312),(1692,1085496717913841799),(1693,1094492369409720377),(1694,599229175598796675348692066443),(1695,562985691509096480),(1696,8892294512816187367510),(1697,8412728721890614984857),(1698,576527829895462971),(1699,4501523500931586908202),(1700,770182610516664346),(1701,128657222656086),(1702,9187564041576979857602),(1703,4501523500931586908186),(1704,614082943732089349876553842720),(1705,544999334170386488),(1706,136903559888982),(1707,75264524628598617919791298),(1708,4612194960923368480800),(1709,9187505493131415617730),(1710,9187505493132287951005),(1711,9187505493131415535773),(1712,7453124185652806377520),(1713,963823652343128097),(1714,132506252443793),(1715,963870386016665623),(1716,123709823778905),(1717,132506722246832),(1718,16242131067),(1719,37783396492990288990052411),(1720,71032804635591001436078219),(1721,4612231017210392879163),(1722,1117012562409168989),(1723,72846414752945833545949355),(1724,36876480749339332015874098),(1725,842272098311438490),(1726,96768768655495),(1727,8855504637700055998634),(1728,4464621008333423632416),(1729,38690238463189493366792269),(1730,544999333096521784),(1731,4722924996299957190703),(1732,16242262139),(1733,65288783422201560281809041),(1734,96218677297287),(1735,1080983764786307162),(1737,1053965466496622688),(1738,100063813394486),(1739,136905372278929),(1740,842269349196734606),(1741,68916594038347704447410317),(1743,4219048243263428732856752222240793),(1744,68916815340722098231640220),(1745,133056612221051),(1746,4243161012903638130719),(1747,8633652754324891615279),(1748,4464503914743112024095),(1749,896279553872953431),(1750,131956428628064),(1751,9150404794861318774800),(1752,941305654340493343),(1753,1080949679992610877),(1754,8855419025868774957083),(1755,1089988765957447766),(1756,4612231017210392879133),(1757,292766414593589278),(1758,119859250683934),(1759,1468229559589068806),(1760,653100020690649169),(1761,4612231007314721300512),(1762,594258371686606753423436406816),(1763,20771215915288153484462613428554760226),(1764,435798722555115770592291725343),(1765,133050571644944),(1766,119859250946183),(1767,131953878589552),(1768,6789217056979600720008),(1769,977344347165614102),(1770,8264983604474263158880),(1771,7674552679528794251400),(1772,85770228736025),(1773,1080992568060108912),(1774,13087326310),(1775,131956026073200),(1776,851283145185796126),(1777,564566249851460306447029665932),(1778,64684505060910222651138134),(1779,1080962878159519856),(1780,702614872478982175),(1781,102262836715584),(1782,6899789433930819616832),(1783,1089999767046414422),(1785,1117021362931589240),(1786,133053390217246),(1787,15704998011),(1788,981886981669904411),(1789,1053944579600900150),(1790,15704481822),(1791,16241868923),(1792,119855157043302),(1793,1080981570058281071),(1795,83569393541151),(1796,10201341985),(1797,4464621008332886638617),(1798,1116978477548707933),(1799,963853891463290969),(1800,684603224963620951),(1801,8670987648568281907338),(1802,7449468958),(1803,8670987648570161053870),(1804,4722825903364058578976),(1805,8043356932971271225376),(1806,4421882243121937799754112083288096),(1808,73148867068837580600229950),(1809,74962330121164174857584702),(1810,1080949682677350433),(1811,71032730740514567887077510),(1812,810742502201974899),(1813,1089970077414260859),(1814,117655999504470),(1815,7896044216647773003834),(1816,4612231017210728382493),(1817,981870487519322139),(1818,7158178974346951868550),(1820,9150593984536695742522),(1821,8855495604659660652719),(1823,133056611369071),(1824,15704490095),(1825,73148129640476875603099762),(1826,1008923972597653593),(1827,128655343607866),(1828,128653330341916),(1829,128657491091546),(1830,131949650665584),(1831,133057014095984),(1832,136347697217651),(1833,136355683197048),(1834,8707921663066107158703),(1835,1094495670428688586),(1836,8633859923208164851774),(1837,770182610516664370),(1838,74961665921321318558793817),(1839,1080966173405634672),(1840,9150666047630171045977),(1841,1117025760978100344),(1842,8412557569709665771688),(1843,136355548954735),(1844,8929305097848694177850),(1845,72543592520307620459585596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7942c483bb1c35 0x2fc4c0898f0b52 0x55c64640bf84be 0x29da05fcac3017e) (w 0x2d14367440183c6 0x10040f285850b4a 0x10044c78e208803 0x298c4c0825f017e)) (q (w 0x26e43158e44817f 0x398212fc2ad0c22 0x348430f44018c22 0x326c4b1855911e6) (w 0x39143bd8813108a 0x1204284861117ae 0x2112281c48f0912 0x30e247bc5a90c22))) (q (q (w 0x140c3088bd7069a 0x1424240825f11ee 0x142453180bf0802 0x97e31f8adc817f) (w 0x2a2205fc60f017d 0xd3605f8dff067a 0x100649a8d070fb9 0x134c26c8d2510ad)) (q (w 0x224c4478bf70abe 0x19944c785a9041e 0x2fc1a684011bfe 0xeec5828a288a07) (w 0x83c3678e6b0abf 0x32dc18e8665131e 0x39a456185031142 0xd342008dff1302)))) (q (q (q (w 0x1844088434d817e 0xd3431fc4810a07 0x1dc64b40bf817e 0x2fe30780be869b) (w 0x362a47bc481193d 0x45c6f642e985d2 0x298e3a5814b0e52 0xc3c186827f02ed)) (q (w 0x16d603b85b494ef 0x327207cc0bd01f1 0x37a43a54a898c6e 0x2b7617188b49587) (w 0x1f725a2ccc7131d 0x79c68b4a899512 0x2fde13f8312973b 0x16dc1a94c3983ca))) (q (q (w 0x183c36445b78a32 0xc4a641c7810c6a 0x320c50a817902ee 0x2024319880c9907) (w 0x1f7431e87fe991b 0x16de2db86649987 0x2b0c0b181570e3d 0x201c0ab875a82c7)) (q (w 0x331e0ab86b89587 0x298e0b18a63022e 0x330a663ccc70ee5 0x18f442d4d2182ae) (w 0x29b446b4d8b8fe2 0x367630788a29b23 0x1994407833b0ec5 0x2fc44f88910b52))))) (q (q (q (q (w 0x18d631a8d9c9bd3 0x2e7c31983c11131 0x217c008860f1146 0x18c44534ded8c6a) (w 0x217a6f6cded0fea 0x22bc3de46358c6a 0x22643198d9c8f7b 0x29dc18a87bd1872)) (q (w 0x37b4369865d106e 0x2fc44f880f1bd2 0x367621c8a168f7b 0x18d43de8df31cc6) (w 0x37a405f8ded0da6 0x18d46f447bd8c22 0x48c3694635817e 0x1ef405f86350242))) (q (q (w 0x18d43078e628c6b 0x1d8a31ac0bf1bd2 0x203c31a87bd82ae 0x322c64b40bf817e) (w 0x16c42d687450eba 0x2e4332875b0022 0x4245f346358c22 0xcec40687fd0e52)) (q (w 0x5c40b985e28e8b 0x10a42958a4097cf 0x201c40687fd1012 0x145426c8e409483) (w 0x31946a584811917 0x18d40e6860f1482 0x1992520c60f1302 0x1ffc0e6833b1c96)))) (q (q (q (w 0x18d430789811482 0x201c2d688088c6b 0x18d630886349483 0x218439789991b71) (w 0x23de47b851498cb 0x204263cc9d718f1 0x2d543df4db9951e 0x36e419c87bb152e)) (q (w 0x643d78a77062a 0x18d433287698ed2 0x21142408e1a8f7f 0x9a430887bf0b62) (w 0x23da3b4c6350ed2 0x1efe683881109b2 0x5e247bc22711a9 0x794189858906c2))) (q (q (w 0x322c3324a979872 0x12046a586649917 0x16b43904c8b9916 0x1efc6454db98d76) (w 0x18d44c08769152e 0x1efe5b188108ed3 0x1da630786110ed1 0x21846f4c5b116c5)) (q (w 0x1ffc42b8d070f5a 0x9c23d6c76910ba 0x138c30e85df0aba 0xf1c43085f312c6) (w 0x205c17982ad0a2a 0x215c295809f10a6 0x1204308883c84e3 0x2a5c42c8e4b04e2)))))) (q (q (q (q (q (w 0x341c4c0885d0f5a 0x1da43ff86350f02 0x120470e42718c1e 0xd1e1a38bf8878f) (w 0x1fcc3fb85f3181e 0x24fa31ac9350fba 0xfb41b6837507b6 0x35bc48f476995d2)) (q (w 0x1eb63b9876f0d92 0x2fe62408a8f0fed 0x12fc28c83ad1545 0xdec28a8c27022a) (w 0x1204551cb270852 0x35be138811117f2 0x12046b78a8f1149 0x183c30882710222))) (q (q (w 0x192c0ff8a68951f 0xc745dd89630c3a 0x14541e584e30be6 0x8c26b7c9350a32) (w 0x21826f6c25b033e 0x1dfc40b87ff1ade 0x205e42e87e510ae 0x9c454781110902)) (q (w 0xe342a942718c22 0x9c630782708aa7 0x9c6138860f1ad9 0x2a3e02f8011173d) (w 0x34c23d8c7b114ed 0x2a5428a872909a6 0x203440388090a56 0x37c61e08b9e9a63)))) (q (q (q (w 0x340a61ccc39152e 0x184461c87a512e6 0x201c4c082711a62 0x20445eb880d0be6) (w 0x247a681cd070f4b 0x34c635d86c91bd2 0x17c18982c70471 0x17e0088b9f00b2)) (q (w 0x187432585571695 0xb340cf88f69697 0x29d418982cf03b6 0x19946dc827f015e) (w 0xc5405f87a5099a 0x29b41388a150f62 0x9c46818e5900be 0x23de2698b1480bf))) (q (q (w 0x285453b8a8f061d 0x2c560088df0951f 0x340e35d8de90d91 0x69c0dd81b50b99) (w 0x133c057857f059a 0x193416784d3099a 0x9fc18985f314ea 0x361c1348d03084e)) (q (w 0x9a45478315162a 0x2fc02f8c3912e6 0x18443d282711302 0x17c3d78e5880bf) (w 0x6ee2698a0e834f 0x326c4238b550a56 0x184472288451096 0x14240d387b1062a))))) (q (q (q (q (w 0x17c2408271142a 0x18442408a3a834f 0x1e9402f8d0704d2 0x2a5c0f28d1680bf) (w 0x26040d3805f084f 0x162c48b405f84e2 0x1aaa0d3c583099e 0x1e8a326c37706de)) (q (w 0x1e9602f833d1b4e 0x34c23d7c9811c2d 0x133426784370782 0x1e8c3d287af14da) (w 0x18fc138805f067a 0xeec0d3433d80be 0x1f7449a86651482 0x260440688110be6))) (q (q (w 0x17cc1a3867c834f 0x1fbc2f9852b0376 0x24d43f687f30fee 0xea41d380fe8377) (w 0x2a41bc850b15d6 0x1c84054c0af0866 0x21e438a83b3077a 0x2a46dc43478b5a)) (q (w 0x21d438983b3077a 0xb8c26684cf068e 0x145453a84d3059e 0x28545b18e47063a) (w 0x154c10f40a98376 0x73c118817d0326 0x185c1d685790396 0x2d2c26782e10c8a)))) (q (q (q (w 0x134c1fb8963069e 0x2eec28a85190476 0x1e5471f8897063a 0x1fcc447887f1062) (w 0x1662054c1bb0152 0xbd40e7834f05c2 0x178c2bd85750bea 0x133c21283ad0bba)) (q (w 0x14ac26983cb099a 0x390444d85150a32 0x224c3ce88a50fee 0x2a62d981bb0152) (w 0x69c05488f70a29 0x2fc138805f067a 0x3fa02fc05f0c7e 0x17a054c39b073e))) (q (q (w 0x6f4166405f8c1e 0x6241bc8b2f036a 0x31e4103857f1c56 0x9fc05784330626) (w 0x133c59e8a771906 0x2ccc6ff8a15099a 0xcca0d3c9811b12 0x81c05b8c79026a)) (q (w 0x334209ac27f0626 0x1844641813501b6 0x362450a8cc914ee 0x17c0d384d31bfe) (w 0x4d628480bf04e2 0x6d6231837b16f1 0x6d20ddcdb7109d 0x2bd430881bb0902))))))) (q (q (q (q (q (q (w 0x11442c184fb0a82 0x69c09a84250982 0x17c6c48b330a12 0x109c4c08271017e) (w 0x17c1388dff1b12 0x96c2e8405f9302 0x159c02183aa826b 0x17e307805e8087)) (q (w 0x2fd20d3c50b07d9 0x1d143ff41b5822e 0x17a0e7cd070172 0x2f2c48542718dfe) (w 0x45c0e742f58f02 0x319217ac10505ea 0x322c3ff885d123a 0xbcc6c4850905ea))) (q (q (w 0x17c13882f58c22 0x212c0e7897084e3 0x142472287fd1a96 0x17c08d86110902) (w 0x73e02f82f504e2 0x1f92138cb031c91 0x1e0217ac9350c6a 0x3624645433d8f5a)) (q (w 0x205a1a3c1cf05ea 0x18441a3439f9b12 0x73c31f81cf073e 0x1dcc1958e30839f) (w 0x48c36886c9123e 0x2a1a1a3c11f0242 0x35ba1cfc51907ee 0x1dcc35286bb02d6)))) (q (q (q (w 0x5ae3b786c9123e 0x17cc22c43a99b12 0x39047238a411c92 0xea408c86651c7e) (w 0xd1c6c4839f0802 0x17c0e783470c7e 0xd1e2148bec839f 0x1e04364891f1216)) (q (w 0x261408281b51ada 0x11bc42541b59302 0x120441e8d1b0ffa 0x142430881b51c8a) (w 0x2faa0dac05f039e 0x1b2448f87730656 0x6d408f81210da2 0x73c4c0805f130a))) (q (q (w 0x26044c2805e836b 0x37fc1e3439f839e 0xd1c40843a98222 0x7cc1394347901a) (w 0x1ea455188a484e7 0x37fc0828bf9068e 0x263463d43478222 0xb342d0822d044e)) (q (w 0x17cc18e8a75059e 0x215442e88610fca 0xea43d183470ffe 0x37fc05f81cf1302) (w 0xcf405580b105ea 0x184402f81b5073e 0x389a058c1b50c7e 0x37fc0b542279266))))) (q (q (q (q (w 0x5ac0598d9082d7 0x2c431f8981130a 0x17e02f81cf036a 0x2c63ad85ad0eb9) (w 0x5ae02e805503a5 0x17a054c0a912b9 0x358c3fe405f8c1e 0x1840208ab8836b)) (q (w 0x104c2bb8077012e 0x38242d1816300ce 0x10a457c41cf8a12 0x30cc35d891f0be6) (w 0x73c3c087210d92 0x73e02f8da3017e 0xbd613f8a7b016d 0x1ffc40884d90285))) (q (q (w 0x2e420a1c157101a 0x104c3b4895d0736 0x168c0b180db017a 0x2fc28481cf1c12) (w 0x2d5c49141cf80be 0xcbc21d8377089e 0x9fc53b8313016e 0x2f406d80190426)) (q (w 0x1d243ab88bc867b 0x1d4c3b0874b0eca 0x331c19e81438286 0x73c0da8481069a) (w 0x14242d18e09017e 0x2f520dac05f02c6 0x18440da41cf82ae 0x58c08d8a62836b)))) (q (q (q (w 0x4442408142867b 0x17c0da8611067a 0x6d66908dbc8287 0x50a1a3c4130b69) (w 0x321c40841438c1e 0x10fc5478c25062a 0x19c277880d0c22 0xc542698cd2869b)) (q (w 0x1d8421f8a8f184a 0x13bc1a681570c22 0x14242d18cc700ce 0x20321a6c1631c12) (w 0x9a456185b10f7e 0x2c821cfc05f12e6 0x16c41a6839f02ae 0x50c4b982691586))) (q (q (w 0x26445ab434d80be 0x2f541bc82610753 0xf0606d8019100a 0x378460c83a906f1) (w 0x10cc1e081570eb2 0x2dc10983b7065e 0x9fc30882f514ee 0x644c085090b46)) (q (w 0x382405e80db0022 0x7c464242f582c6 0x138c272858b0d8a 0x7445aa864b0eba) (w 0x1d9430e831d0aba 0x1d043a685b30eae 0x140c240874904d2 0xe7c0ab87611bea)))))) (q (q (q (q (q (w 0x2fc4c0834d05ea 0x17c0a189731586 0x46466341d18c1e 0x50c0b181d1023a) (w 0x1044ae414380be 0x104c1f9809b03a3 0x168c12e8e0900fa 0x1f44e741f18a12)) (q (w 0x17c30881f085eb 0x201202fc0bf0286 0x279a05fc75902ae 0x104c6974143875a) (w 0x1fc51281d283e3 0x10c4494434d877a 0x1d742838846873f 0xede1d98a3c8753))) (q (q (w 0xf061dd8b5d14cd 0x153a1e3cb8b1701 0x85a1e5c65f08c2 0x25f410bc92d0b1a) (w 0x1d6c2ac895b0752 0x1006283875f12ee 0x141c3af84710eb5 0x183c3058400884f)) (q (w 0x14ac2ac82168803 0x10044dc88451092 0xea43058977055a 0xf2c30e421792b6) (w 0x25f465f8ac10aae 0x25dc32a85070eb6 0x103c562860f0c16 0x31640f6440182ba)))) (q (q (q (w 0x307426984ed0e5a 0x2b0464d864d074e 0x103c200892d0f36 0x3c32d8217158a) (w 0x183c305897712be 0x212210bc15d18be 0x109c4dc8845175e 0xab432d865f125a)) (q (w 0x72c1d4860b12ee 0x69411b823b1b1a 0x1e6a1d3c2170102 0x2041d3840f1416) (w 0x182c0ae8c5f042e 0x1de4583421792be 0xeec5628ab70806 0x2b3210bc15d042e))) (q (q (w 0x221443a887d1962 0xe9e23c815d146e 0x3992200c1a51a51 0x109e11b8239037a) (w 0x3c0ae8929156d 0x2454308821688b3 0x215c282875a842f 0x2184282876488c3)) (q (w 0x1d64282885488c7 0x85e308821688df 0xc4a1a6c16b0699 0x14143c0447183c6) (w 0x14143af44e38d72 0x237c3b044ef90b6 0x141c35c44fb8eb6 0x141c3ad454f9216))))) (q (q (q (q (w 0x141c3af4553908a 0xf2c566455d9092 0x1564283897d197e 0x2d6c3758a288797) (w 0x24b41e5884b0a56 0x183c1d4860b12ee 0x153c2ae8553122a 0x183c4c0845b042e)) (q (w 0x48c5cf43cb922a 0x13a421f45798022 0x5ac0ae84d1099e 0x183c48a8011077a) (w 0x217210bc2170796 0x118458b84fb0a0a 0x14143ae43cb89de 0x14143b044fb90b2))) (q (q (w 0x184410b459990ba 0xd7c1b083ec842f 0x195465888c68b43 0x5400c86ce8beb) (w 0x5400c84e28c2f 0x1e842fc8b4889c7 0x25a4484852316ce 0x5742078ae512be)) (q (w 0x85e10b8635922a 0x18fe355853f1581 0x1916575853f0f35 0x1da41c0893f07c6) (w 0x85e30882168c9b 0x172a33ec52302b9 0x133a355c53f0a82 0xeda368c3bd150e)))) (q (q (q (w 0x10dc50043b786c2 0x1f8c28387488dff 0xd841d98a368e83 0x21d42fa887c8e8b) (w 0xe9e1d983a68beb 0x85c3a385070f91 0x28dc2fa88848f03 0x14840ae84790936)) (q (w 0x24cc33e840f0806 0xef42bc45f582ba 0x1ba428386d88af3 0x1ecc12881ec8f37) (w 0x103c2ae83f70752 0x19f449684110f36 0x103c2cf815d0bea 0x7b60ae867d0bea))) (q (q (w 0x85c3a385050f95 0x12744dd8c1e8a0b 0x57432a892508f2 0x25d42f98505122a) (w 0xf2a2cfc1ed0b32 0x25d40ae859f1ad2 0x11822cfc1ed0797 0x103c277858d136a)) (q (w 0x195427d859f07ee 0x7b44ba815d0cbe 0xd841da8a368b3f 0x7b41e584628beb) (w 0x28dc22c84e28797 0x24540ae84950bea 0x167c201852108de 0x7b40ae83cb08c6)))))))) (q (q (q (q (q (q (q (w 0x7b60f689150c12 0x7b21e5c00f09c5 0x2adc2a744598c1a 0x154a271c6d11452) (w 0xfdc207855d136e 0x25dc1d4815d0cfa 0x359a2cfc459125a 0x181c2cf45f59446)) (q (w 0xe7c271459f83da 0x11644af85f911ae 0x7b40ae89330b3e 0xe7c3068914873f) (w 0xd7c4b041ed83da 0x13a42758499146e 0xe9c1f6439f8d56 0x126c1cf846d0b42))) (q (q (w 0x57429281ed02ba 0x2bec4e5439f8c1a 0x156449843a79a02 0x221443a887908b3) (w 0x138e32f887d1112 0x20dc6ee84591055 0x1a9c007883b0c2e 0x14cc3048b0709c6)) (q (w 0x574275865f081e 0xe7e1cf83f703da 0x13b439685070e3d 0x11661cf81ed02ba) (w 0x85e1cf82170c25 0x13ac10b8a3d0d65 0xe7c4af896903da 0x2e644ad421782ba)))) (q (q (q (w 0xdec1c1854f069a 0x257c1bc87810cbe 0x5740f684e909d6 0x154c2ac821712d2) (w 0x1d021a6c39f0aba 0x19541a689d90d52 0x7b41cf892d09a6 0x18d2271c21708b2)) (q (w 0x2d843a04507873e 0x138c4ec8315098a 0x134c32a834d0f72 0x16344bb821708b2) (w 0x24b41d485070aba 0x256a1a6c1ed073e 0x23bc0e580810cc6 0x17c43a085ef061e))) (q (q (w 0x1ee432489d9062a 0x130426283bd00e2 0x16341a683ed07e6 0xea436d85070aba) (w 0x1e04269865b0caa 0x7b44af86a7125a 0x154c22c815d12d2 0x1aca1a6c39f042e)) (q (w 0x1a9c1a683bb16ce 0xe7c4af896903da 0x85e10b860702ba 0x7b40ae840f0c99) (w 0xd3610b846f122a 0x13ec23186eb03d9 0x25d41a684ef042e 0x24221a6c2170b32))))) (q (q (q (q (w 0x5741e5846f146e 0x14cc5a88217122a 0x14921cfc217122a 0x57458283a98bf6) (w 0x116610b846f03da 0x57448a84990a49 0xe7c2998459042e 0x116610b8915069a)) (q (w 0x162c23b83a70b09 0x17cc5e083bf07ce 0x24a42288463160a 0x156422c83f70a3a) (w 0x11841a6839f09de 0x197c32a85990a66 0x11bc48a81ed02ba 0x85c4ba83cb0a0a))) (q (q (w 0x182410b89150c1a 0x148a0aec217122a 0x60452341ed924e 0xd361c28476842f) (w 0x1ba10bc17b042d 0x1be04b809b041a 0xd4a106c4c10a3d 0xb5c45a439f852a)) (q (w 0xf2e0f18aac874f 0x116643e882f06f1 0x3ec08082a50199 0x118e1f0858288c3) (w 0x1f0a237c15d0cc9 0x199c450449993ca 0x19a444f44e38cde 0x52436b44ef8cce)))) (q (q (q (w 0x57453244fb82a6 0x141e0b286fc8a0b 0x153e43481571011 0x145a2a9c1570ffd) (w 0x154c3a9451782ba 0x15762a7875c8aa7 0x16663a981490e5d 0x1ca438381450e95)) (q (w 0x17e60a786fa8b3f 0x27a228ac15d0a29 0x53c3fd461782ba 0xdb41b784f68c6b) (w 0x195669b85ce89ef 0x35122a9c55310a1 0xf7c4fa465b82ba 0xf7c1f1893e8cbf))) (q (q (w 0xf8e0ae8a7087bf 0x1bba331c41d0a49 0x19b4405466584a2 0x138c453467d8cd2) (w 0x17e60a485f889c7 0x1d5225dc15d0975 0x58c40087310292 0x2f406e80fa82c7)) (q (w 0x1b460ae8d348d67 0x202a36bc63d0a09 0x19cc40846eb91c6 0x1c7a398c951114e) (w 0x167c2fc86fd02b6 0x1cfc0a4881082b7 0x17e619c88ae8b3f 0x1922271c4ef09c5)))))) (q (q (q (q (q (w 0x1b7a277c58d0cd2 0x3aa3a0c6ef0336 0xc3c186827b03b6 0x1e6e11d89788f03) (w 0x149225cc15d0971 0x45c0bd47a3893a 0x2efc40847a58236 0x78c0bb467d8cfa)) (q (w 0x8ec18a8bcc8f53 0x66c3ea47ad869e 0x1dd430f47af911a 0x1ee60ae8ce88eeb) (w 0x1efe2e883f7079d 0x1f8e38f815f0db1 0x21ba3d6c7ad06a5 0x55c3a347bd8f7a))) (q (q (w 0x13ec3f147ef8f9a 0x14660ae851889f7 0x119a25ec15d0979 0x574234446782ba) (w 0x11960ae846488d3 0x25c225fc15d097d 0x57456a47e382ba 0x22be0ae8b62902f)) (q (w 0x2c3227ec15d09f9 0x57413448bd82ba 0x7f60ae81fc84d3 0x2a92463c15d18c1) (w 0x57454c48df82ba 0x8660ae821891c7 0x388a25bc15d096d 0x5744a948f782ba)))) (q (q (q (w 0x245e0ae8a94922b 0x97a496c15d168d 0x57402f425f82ba 0x5760ae85b680bf) (w 0xb140bc80290471 0xa45f245b784fe 0x254e2d6846e92a3 0x2bfa4adc66b1149)) (q (w 0x103c2e7838907b6 0x103c254852492bf 0x103c44083a892c3 0x28f431286cc8753) (w 0xea449246cd881e 0x18244b083890d9a 0xea620788331102 0x17d667785f50e8d))) (q (q (w 0x103c5b386ab076d 0x19b440243b78936 0x19b43fd49619112 0x354233466d9076) (w 0x25a60cd89da81ab 0x173a4b8c42508d1 0xea24bac59d166e 0xac0d443a98c0e)) (q (w 0x25f620786aa92ef 0x18a24c6c9270a3d 0x313411a49b59556 0x343437449b78462) (w 0x8d44bb82309373 0x272e4e6873a92ef 0x4e24e7c4d30a2d 0x124435649db80ce))))) (q (q (q (q (w 0x315c3dd448b8916 0x27960b288b48923 0x332a40bc3ad102d 0xfdc28c49e7823e) (w 0x27d62738c5893d3 0x283e40681570ec1 0x288e07d84af0139 0x50251dc66f08dd)) (q (w 0x37fc23740938126 0x291e68885228283 0x241a531cd6d08dd 0x57c39d89a30812) (w 0x283c43688331102 0x375a0afc6f5101a 0x5244e5490780ee 0x57c419880d0ec2))) (q (q (w 0x57e507886d1102 0x272e6c48a2b1ad9 0x17de29185f70a41 0x283c43688331102) (w 0x53c3b0415f82be 0x57e406815f0e32 0x17e2507ce3f08dd 0x124c4d74a2b8656)) (q (w 0xe841cd8a6694cb 0x27a623c89e894db 0x88668485ab0441 0x2fa2538c1a511b9) (w 0xd253dc2cf0cae 0x11c233837b0586 0x275c09087731416 0x78c12e87b70ffe)))) (q (q (q (w 0x203453d8239046e 0x61c173880f0c1e 0x1f744b9880711ce 0x2f4438380d3126a) (w 0x1f7440284270e96 0x109a023c973126a 0x11c243880f05ce 0x25cc49a87dd100a)) (q (w 0x11e5e8870711ce 0xb0e2f98acd1015 0xb9e6c6807f02f1 0x1c1a53dc27f19b9) (w 0x2c741fa4a87829a 0x203c66b8706951f 0x9fc166860b01b6 0x78c54780810ee6))) (q (q (w 0x183c3fe84b5101a 0x1f744738973033e 0x29ec1664a95926a 0x3634535877304fe) (w 0x1f744738973033e 0x33c54a4a99926a 0x2043b9827f059a 0x12d4473819f151e)) (q (w 0x24d43ee8a9903c6 0x11a254ac37b12e6 0x1dcc13f82cd019e 0x183c40684290102) (w 0x1f744b981e311ce 0x2b1c1664aa3926a 0x257440380310a56 0x2a545518c3f151e))))))) (q (q (q (q (q (q (w 0x2a640f181e51012 0x203432e84b50852 0x239c4b9819f0c1e 0x25763fe89350fba) (w 0xc1c0bc8081078d 0x1fec40282cd04fe 0x239c0cf86610cba 0x24d43ee81e30396)) (q (w 0xb0c40843c792e6 0x2974407825b090e 0x36c383860b100e 0x183c40680310ee6) (w 0x1ff44738973033e 0xf1c29588068587 0x239c307880d0586 0x1f740f1895d0ffe))) (q (q (w 0x2e32161c973126a 0x25cc330865d0102 0x13342768d7a878f 0x17c09080af1002) (w 0x195c16483c70ee6 0x1f740f181cb030e 0x182c4078973126a 0x6fc01a42c991ce)) (q (w 0x9fc0bc80811a16 0x201c29582c9059a 0x1ffc40687fb0586 0x67c307880912ba) (w 0x24d43ee81e311ce 0x2a620dfca9912e6 0x24d43ee81bf03ca 0x6fe473861112e6)))) (q (q (q (w 0x333408d8c7f17a9 0x1ffa161c9350fba 0x203c18a812318d2 0x1ca4408830b0626) (w 0x24d43ee82c30c16 0x178c2148c9e8587 0x1ffc2c488090a56 0x201c32e812300ba)) (q (w 0x203416182671302 0x25cc49a87dd03c6 0x3222164c8e7037e 0x202429585df0be6) (w 0x20445be821111fa 0x1fec1648ccb0f62 0x99c40380090cba 0x78c40682c3196a))) (q (q (w 0x6fc40288e712e6 0x239c30789350fba 0xfd41d68a488587 0x363404080310396) (w 0x2034330865d034a 0x25cc473860f1012 0x201c0a181d28593 0x72c330865d0452)) (q (w 0x185446a414392e6 0x1f740ed81bf1912 0xf1e4738973126a 0x14ac1e389ad1015) (w 0x19740e58143100e 0x2044404880d0cc2 0x183c164877314f6 0x239c30889350fba))))) (q (q (q (q (w 0x29ec4a887728287 0x24d43ee814303ca 0x203a0a1c8e712e6 0x1fc16542c980be) (w 0x24d43ee814303c6 0x36320a1c8e712e6 0xb2e13f8179058e 0xc543ff8c690e51)) (q (w 0x5d44088121022e 0xb34189830b034a 0x2034305880f0596 0x25cc0a182c30c1e) (w 0x239c3fd89350fba 0x24ac2198a008597 0xdec54783f30d4e 0x5d402f88011886))) (q (q (w 0xb340c981a5045a 0x76c4048cb50a56 0x203c40682cb03ca 0x201c161860b0c1e) (w 0x1fec40281bf0286 0x25cc49a87dd0cae 0x35ac5f4414391ce 0x4844eb8bd5038a)) (q (w 0xb3c32b87b70ffe 0x203c243874b1486 0x8a45e887070c16 0xb0430887fd008e) (w 0x24d43ee89730286 0x239c307880d100e 0x6fc02f8800837f 0xbc440786570016)))) (q (q (q (w 0x50c5e888e70c16 0x6fe49a87dd12e6 0x11c0df80810ee5 0x25cc30882c10ffa) (w 0x2042023c14311ce 0xafc18941bf8be6 0x25cc02381e300aa 0x24d43ee88e70286)) (q (w 0xc2402e8d60857f 0x8ec3cb8a031016 0x8e415e8811046a 0x78c0a182bf11ce) (w 0x25cc49a87dd008e 0xb0414d80128583 0x50c15f822f100a 0x24d43ee804703c6))) (q (q (w 0x336c5ea42c192e6 0x202446e829b057a 0x78c15f822f0582 0x25cc49a87dd008e) (w 0x12e2023c14311ce 0x181c40641438852 0xaf630687fc845f 0x245215fc9cf099d)) (q (w 0x19b436642c189c2 0x246c398867d12c2 0x1054254849b0712 0x2584398866d147a) (w 0x19f4484867d1236 0xeb435042c39236 0x50e1d681428597 0xbc6009800d170d)))))) (q (q (q (q (q (w 0x316a184c7770b09 0xbac31443c7875a 0x195e1ce8ae8882b 0x14c62f787790a61) (w 0x19b610181f91959 0xbfa14ac2950931 0x33407d449984da 0x1b362b185d08cfb)) (q (w 0x40c080802f1709 0xbb401f86090392 0x1cc62b2860b04c2 0x11ba3cbc115097d) (w 0x23f613487b799aa 0x11ba48dcd07008d 0xb0c28b495d8586 0x21a24b9c3f712c3))) (q (q (w 0xb0c3db49ad8b5a 0x29260a78aca9487 0x1eb252ece011125 0xb644554a9583ca) (w 0x2a8e0e085689533 0xec61d886b503ad 0xb0c35ac91b08dd 0x2aae20985ce954b)) (q (w 0x2ae642588af109d 0x34ea563c66708dd 0xe404d4ad58c1e 0x346c6204ae980f2) (w 0x2cb43fe4af99216 0xda44d184a495f7 0x2c5626c884e961b 0xee01d80df1219)))) (q (q (q (w 0x2302486c4a7171d 0x12b437488491272 0x2b7c41f89cd161a 0x2bec421881508f2) (w 0x23063fe82c311ce 0x213a58ec4d30a29 0x47c41e88c19182 0xa407d4b218222)) (q (w 0xe404e809b0262 0xa46e08912965b 0x2cbc58d8100965f 0x2bec098884f09b2) (w 0x346c01c811f107a 0x4c458d81028263 0x230468d803915f6 0x239c08f883d0ea2))) (q (q (w 0x20544e6883f0222 0x4c63fe82c31086 0x2cb41fb8b151225 0xb0c098823b1642) (w 0x47c41e875115f6 0x273441f81111a36 0x2122098c843102a 0x2e3c3fe48c19b02)) (q (w 0x2c6e1988de4962b 0x2c8642188151399 0x1ab2047c08f1bc5 0x122431585f31b06) (w 0x145428b8275091e 0x1a1434084d30d3a 0xa340fd813b065a 0x3b404f834f062a))))) (q (q (q (q (w 0xa44268acf12f2 0x3ec16782ed019e 0x204c3bd88410206 0x4ac17987c915f6) (w 0x1ff416181ab11ce 0x2302146c75100ae 0x1eac426832d9846 0x1d417681bd013a)) (q (w 0x3b40bf810100ce 0x1f2457d8843102a 0xa3405e80c90ffa 0x2c8441f803f0262) (w 0x2741d58d9a9183 0x6f40e2884d065a 0xb43d5810105da 0x32446080790052))) (q (q (w 0x2bec4218815051a 0xfc590883f0f92 0x2720e2c1310ffa 0x308a146c06b0832) (w 0x24e450c808f0192 0x205414684a7109a 0x4c4161803f1086 0x213a047c1c508f2)) (q (w 0x2bec0ae862104be 0x1ac253884d1272 0x20fc4738843102a 0x11e43fe82c31642) (w 0x37240478849038a 0x1ff401f8b21107e 0x23e3a881c508f2 0x134c0bf80bd0271)))) (q (q (q (w 0x2340488515120e 0x71423c807b011e 0x2c8441f8afb102a 0x23609882c3007e) (w 0xfdc04b806b1219 0x2bec42188150a32 0xfc590883f11ce 0x8ec04687fd0586)) (q (w 0x24e43038bee811f 0x2bec2fc8c57062a 0x2463fe82c300ae 0x1eac0478103017a) (w 0xfc0c38259037a 0x36c404d408f8262 0x2c8441f808f02bb 0x2343a887fd007e))) (q (q (w 0x212468c815c811f 0x61c590883f011e 0x2343a887fd007e 0xc544e7813a811f) (w 0x6f404d83f7069e 0x239c57d8103059e 0xb0c01f8b21107e 0x11e404681310ffa)) (q (w 0xe6401a415d811e 0x19c035817f06f2 0x3dc0de81b7012a 0x3de05e80c9007e) (w 0x2540e4806b14a1 0x96404887aa812b 0x404076802f012a 0x2054611884901ee))))))))) (q (q (q (q (q (q (q (q (w 0x4c401f81871086 0x3240478479011a 0xeaa048c15d017a 0x4040bf83790062) (w 0x6f40e0806700d6 0x2f4048809b012e 0x23c23c815d0192 0xfc4218815011a)) (q (w 0x23e30b8c4e811b 0x104048c407012d 0x77c03083d906f2 0x4f406480bd1216) (w 0x210c40a8069026e 0x4c402b808d1636 0x4dc0338af880c3 0x2c6c098877d018e))) (q (q (w 0x1860308057011a 0x145c1fb879b0135 0x1d4457d82cf0ffa 0x314c426867109a6) (w 0xe440a80690efa 0x4dc09d83e500c2 0x15c0468b1b0262 0x19c40478b21107e)) (q (w 0x1a43be8c53109a 0x205409d813707ca 0x23458d883f15f6 0xe4590813100ae) (w 0x1a4048408f80c2 0x23c06480c70efa 0xe40468843102a 0x86c55c406180c2)))) (q (q (q (w 0xfe413a82530baa 0x1a241b3869d0d36 0x7ec0d6817d0d0a 0xd4c1a782b70572) (w 0x145428b848f0912 0xb0c3fe884d1272 0x22c3be828918a6 0x4dc26983e500d2)) (q (w 0x3b404f80bd0276 0x205406780291a36 0x2bec409877b1082 0x239c17987c9010a) (w 0x23458d8b21107e 0x1452047c06100ae 0x3ec23c80918586 0x4ec09b84d30116))) (q (q (w 0x2c6c590883f15f6 0x23c0308057011a 0x1ec5fd890a811f 0x184098808f017a) (w 0x18602b808d1636 0x19f2046c45d0199 0x1c2a047c36f0742 0x914524409580c2)) (q (w 0x3de49c8c56819b 0x91433a8afb06a5 0x16ac3f1884e8263 0x1ff409889391aaa) (w 0x11ba098c7ab17fa 0x12b407b413b8376 0x33438584110a4a 0xb0c3fe89b90ea2))))) (q (q (q (q (w 0x1f2457d8131107e 0x9144fc40f78f56 0x3dc3d587c90ffa 0x4c6334884e81ef) (w 0x21120aec62b08dd 0xb5c04a40f781ee 0x2d414240958e5a 0x7162558662836f)) (q (w 0xd4c127824b0ee9 0x284303884d0ab2 0xae4422884b15f6 0x21142d4846f056a) (w 0x1f244258ad505e6 0x1ff462282c300ae 0x77e3bb85a48393 0x2d4c125c20b12ed))) (q (q (w 0x7940ef818b030a 0x24e402b80f70b66 0xb4c5068b948317 0x357c41f41df8c52) (w 0x5f41fb8393043e 0xca42df85bd0e5a 0x272432583490656 0x169c2c681df0be2)) (q (w 0x1dec420818b108e 0xb0c4218813102a 0xb5416c8939059e 0x213c3fe87c905a2) (w 0x62e0e485d50376 0x1cb426983b31989 0x2b7c48b8515107a 0x11e425684a7107e)))) (q (q (q (w 0x205402b884f0316 0x24e4161884315f6 0x1ff43e482d70e16 0x77e2d3846e8317) (w 0x77a10fc5a908dd 0x205454a88471bde 0x7242ea818b15f6 0x3dc1618c450ffa)) (q (w 0x18b4427418b80ae 0x4c4473846e8393 0x32ea098c1c90b4e 0x79411885b30eee) (w 0x62c09888470326 0x2a520c5c05701ee 0x4c4423818b1272 0x3dc1618c450ffa))) (q (q (w 0x3de57d881500ae 0x274a098c1b10d7d 0x184a0c5c5cd1a26 0x298438541c98c2a) (w 0x26d4314883f094e 0x161414d82a10b8a 0x8ec4218815176a 0x352c23741df9a82)) (q (w 0x94c0f281de84a7 0x16220efc84d1092 0x8d44d485d107d2 0x3dc4248977136e) (w 0x97c0f2825284bf 0xb0c62287fd03be 0x6ec07b80570f92 0x6ee4c081c9109a)))))) (q (q (q (q (q (w 0x2520e4c2d914e9 0x2bec1a883530656 0x2bc455040958f92 0x18438582d70916) (w 0x210427284e70e5a 0x1863e488130ef6 0x11ba0efc4f11a39 0x16c409d425f8b5e)) (q (w 0x6ec3d58bfd108a 0x1594687413b8586 0x3dc42482c315f6 0x1abc34f41bb8ffa) (w 0x154405082750a5a 0x2860cd82b50572 0x1ff44278afb1341 0x6ec56a8b1b0e5a))) (q (q (w 0x6ee18a80570276 0x18b42b682c304a5 0x15bc25e4253909e 0x239c0dd42b58c9e) (w 0xb0c57d8d508377 0x7941298846865b 0x6ec02b8815179a 0x16c42374253988a)) (q (w 0x1eac62282c30727 0x282129c84504a6 0x33043d5832d064e 0x94c32c862d108e) (w 0x205442287fd1272 0x4ec2ea82f30f92 0x6ec2ab8057109e 0x181c09d40a1988a)))) (q (q (q (w 0x2c52050c0a10377 0x3114050823b0376 0x2132050c2c315f6 0x2bec3fe860719f6) (w 0x6ee11d813b0f92 0xb0c4fc80951371 0x2563e48341109e 0x2bec46680610a2d)) (q (w 0x1d4441f884f0586 0x1ba42e883f70842 0x212404a8243047e 0xd040dd80a101ee) (w 0x4ec4ea87fd0f92 0x2566bb818a80c3 0x45c41e83cf0e59 0x1d4441f86a90626))) (q (q (w 0x35ac1f488ef1216 0x17441fb82c31312 0x79411882350056 0x205409d80a1012a) (w 0x1eac0dd80f71092 0x2f1a02bc05700c2 0x195a030c331065e 0x11b43b4409586da)) (q (w 0xe241ec8afe8143 0x3dc304864c81ef 0x311a09dca81012a 0xc8c4ec8cad0b16) (w 0x24fc2be83888317 0x1ddc29e83650db6 0x11fc35641bb8a66 0xc74656425388f6))))) (q (q (q (q (w 0xe861b788fa865b 0x17ea1d5c62b0fb5 0xf961f883f30736 0x1b3c29589c1016d) (w 0xc4c22681e3112a 0x263c23743f9911a 0xfe418285a50833 0x227465b8e4f1236)) (q (w 0x182c3078779113e 0x32d46f382a70586 0xfe60d2819f10fa 0x216c22ec98f1179) (w 0x1de45e4889d0b0a 0x844105882f0c1e 0xfe448d82c3040e 0x246c727841888f7))) (q (q (w 0x11ec52b89810b0a 0xfe410882070586 0x69441787b0840f 0x46c36743f9840e) (w 0xb1c185447b822e 0x2272163c20703b6 0x183c0f284e308ba 0x48442d8ce30c16)) (q (w 0xb1c65a894b0d9e 0xfe4103819f10fa 0x2a92103c91b034a 0x2d1402a8d3d1bb6) (w 0x2604308823919ca 0x78c00882070c1e 0x2f741058de6858f 0xb32151c2a30462)))) (q (q (q (w 0x20446e43f9979e 0x183c30582671852 0xb1c13f86cf040e 0xb3415183f8858f) (w 0x23da103c207058e 0x182c10381e5131e 0x1b3a103c60f1236 0x81c11c895100aa)) (q (w 0x202c48d8a9a8547 0x20bc585823b09c6 0x11ec39c875f062a 0x29ec18982a3034a) (w 0x54c48242a3840e 0x1bcc161880b0ebe 0x8c42db80750476 0xc5415182c50472))) (q (q (w 0x16da03ac207105e 0xc3c162823900aa 0x81c41780750616 0x81e4c78aa480eb) (w 0x2254307889d0c66 0x1d6305807503ca 0x1812151c5990ffd 0x148c208807d07ca)) (q (w 0xb643ee42c58822 0xd4c3a542c78fea 0x1e821fcc91b0586 0x11763028c0b038a) (w 0x29f424e841114b5 0x52439e447b8c0a 0x34cc552448b901e 0x138c09d899289c7))))))) (q (q (q (q (q (q (w 0x302c22e841108f6 0x4543f8413b858a 0x381c40042c590b6 0xc342a184cc88f7) (w 0x14b630385e70bca 0x87a2a1ca8b0ea9 0x121c06a457d8cd2 0x1636240851481ab)) (q (w 0x79e1df81e70b11 0x228a2ccc0d908d1 0x19a4333889d0752 0x16964f885828753) (w 0x2cd22dbc3bb1ae1 0x182c45145bd87ae 0x179e17185e58fae 0x4da30bc2d713f5))) (q (q (w 0x12bc6884633822e 0x195e12b80ea8c9b 0x198e13b8ded0462 0x11ea333c8b108dd) (w 0x38243878755029e 0x19a64bf886688f7 0x19d638e862b0e31 0x19f64d18a6f11a1)) (q (w 0x1cd4377832b19fd 0x1a2616188071126 0x1a6e1618d0908dd 0x1a764058db306a1) (w 0x276a1dcc3b90b0d 0x1ab60b185a30236 0x1bba05fc0bf10c9 0xb0c403875b19fe)))) (q (q (q (w 0x1afe0f285848d5f 0x6ea374c63d10a1 0x6ee1b68b51080a 0x1c2e49486dd1565) (w 0xfca0b5c00902d5 0x22921ebc3f507ae 0x176460743a98752 0x136408a82fb0a0a)) (q (w 0x1cb603e83f28a0b 0x2eca3a8c4810a31 0x2024403880d191a 0x1dee09186c88eeb) (w 0x1dea3cdc6110af1 0x143c44c477b8242 0x1e862b285d08a1f 0x8223d5c07b1415))) (q (q (w 0x12046c242098a82 0x1f7431d88088f93 0x20f63078d88902b 0x1b8a421c6071b11) (w 0x13ec394874b028e 0x213e0a48764908f 0x21c438e89cd0df1 0x37f40ab814f02a6)) (q (w 0x2224408884f0e7e 0x240c2a7484f9076 0x34cc6fb811f1bfa 0x213c316882b10f2) (w 0x1cdc0a48dfc9113 0x213c31688091112 0x1c84316891e909f 0x20440ab88708e43))))) (q (q (q (q (w 0x153e2a7862d1113 0x17e21b5c37306d5 0xe8c04a45f98cee 0x17e338805e812b) (w 0x1e5a1d1c6771455 0xce447a46718c7a 0x23363058bfe9183 0x2a02326cc770c99)) (q (w 0x1aac49f48d18d56 0xe262d0838891eb 0xbea112c3450449 0x16c428d48f78c6e) (w 0xd0e1a182b88a37 0x22ca1efc36d07bd 0xb0c1644345868a 0x6460c882f08593))) (q (q (w 0x4c20b7c16f0d2d 0x19dc06641318a6e 0x23e1d2808e819b 0x12da050c6090141) (w 0x19bc2fe42f182a2 0x10e1b78042896f 0x371229bc2c30d39 0x18dc28243398672)) (q (w 0x17f6007870a8a0b 0xd42339c67308dd 0xcee19d86778586 0x230202fc61500bd) (w 0x19bc47c46978b56 0xd061a0851a8cdf 0x16da1efc37507bd 0x107c02145b7802a)))) (q (q (q (w 0xb6430388988087 0x1f4c195841f869e 0x1944404889b0e6e 0x213c41e8d890cba) (w 0x1a766998df7023e 0x1524098824502d9 0x28c5dc8469090a 0x1b2c34982750896)) (q (w 0x6b434586870d3e 0x15c06c88ab1516 0xd3c0fd83250c1a 0x210c45382d906a6) (w 0x1cfc3ed879d110e 0x194434e862d1022 0x36242ea883d0cba 0x7408f82f3109e))) (q (q (w 0x37dc09181210e42 0xbf4310401d9a66 0x1f4a098c65108ca 0xb644f141ad9b2a) (w 0x229c32e86511022 0x6b400e8df7109e 0x7ee6c48607107a 0xcea13ac2430689)) (q (w 0x8444e842fd862a 0x1974328841e864b 0xc3418a88091b12 0x20f40d68df7003a) (w 0x760fd862d109e 0x342a0fdc52d0bdd 0x19444dd43458102 0x112e6c98870883f)))))) (q (q (q (q (q (w 0x229a00ec01d1bf9 0x1f7a242c8990c5a 0x17ba296c8290c76 0x20aa298c53106ca) (w 0x11c22a4c8190c72 0x25ec3a344718246 0x18ee21285988c73 0xfc2328c40716ed)) (q (w 0x31421d7c8ad075e 0xf8c707468799ea 0x18c43f343e38a32 0x2474393468b90e2) (w 0x12d426984e7099e 0x21b43348550896b 0x1645ae469390ce 0x18bc3ed469d80aa))) (q (q (w 0x1fd2365c7cb0d3f 0x2042385c70505c6 0xd0a39bc7ff0c5e 0x210e0cd883d81a2) (w 0x1d9a427c4d909dd 0x255c435886f1172 0x22ce3de880e8ecf 0x1f0231cc6390ec5)) (q (w 0xb6444f42c7858e 0x11ba460c7d51016 0x27e43ad48f99986 0x24365dd8870920b) (w 0x245e3af82510db1 0x1aca07cc0dd01f1 0xb0c47c4939918a 0x252e0d4823691f3)))) (q (q (q (w 0x25bc393832b0fed 0x66c34f89bc92a3 0x18bc3b2469f94ba 0x367c38e49578ea6) (w 0x195e12d865692df 0x1342173c2e70471 0x8ca4bdc4cf1742 0x15ac49f81c10afe)) (q (w 0x2cc20e0c743073a 0x1a9c50342038406 0x8ce53383bb1252 0x9a40e580710681) (w 0x160c6018589075e 0x16221d7c3b506e6 0x196a104c5830412 0x1aac586497f8b5e))) (q (q (w 0x202c2d488069313 0x22842d488929373 0x26f630684409377 0xbfc18e826d1149) (w 0xf9c65149c1995a 0x1f4406c875a9393 0x1ed63da87da939f 0x1c124eac6311021)) (q (w 0x1f824ecc71d0c62 0x1e824edc83b0c62 0x18c437c47a184b6 0x181c6ff46e18dc2) (w 0x1340f9816e93c7 0x4b2026c2fb05f2 0x9644a2412d8722 0x47c481439184aa))))) (q (q (q (q (w 0x27c605c846e9207 0x10766af841d0cf9 0x17ea33ecd8908dd 0x30b43028c0b038a) (w 0x7160e281ec940f 0x7b66fe82c313e1 0x2882319c0bd0c65 0x27c65378a45146e)) (q (w 0x2632506c5b10d35 0x31643a5498d876e 0x1c7c3b28c1709a6 0x1d643a787571346) (w 0x17ec5b3471f8ec2 0x1d643a7849b095e 0x15f43af45fb8e3e 0x1d6c3b28c170172))) (q (q (w 0x1c7c2fd89088e3f 0xcd447a45fb8c0e 0x1d3c3ac840f15b2 0x17ee38f83358bf6) (w 0x21d2332c5a90cc9 0x3354134471f8b52 0x202428787d28eaf 0x42e08584bc8a1f)) (q (w 0xa9608082a501f5 0x6240c686ab04c9 0x42467687269433 0x72510ccd90fca) (w 0x29f2515ca8b04ce 0x1fea4e2c27d138a 0x29fa395c72b0292 0xb5c3ff4a51890e)))) (q (q (q (w 0x52439c4a618e1a 0x1a343414a6f8ebe 0xa3c01b80bb033a 0x28c07880f3088e) (w 0x27ec00f84871602 0x7e16e848701a2 0x145201bc36b146d 0x243c1a78517025a)) (q (w 0x1622051c31b126a 0x2ee0f2836506c2 0x12a455940f1952a 0x11b447240f38946) (w 0x9ec00e412d946e 0x29f436a419d9b12 0x1b9c37685a3029e 0x1b32147c6d90dc6))) (q (q (w 0x192218dc3790a16 0x30043e9436b8cd6 0x11b62a187cc888f 0x128e5548a6d06f1) (w 0x9a2254c5330b11 0x15fc1a08ca90452 0x22da2a1c0710396 0x1204232466b8b62)) (q (w 0x1a364ea87dc8d07 0x762472c60f0f85 0x1a1433f86950006 0x88c14581af03e6) (w 0x66c28d82bb0572 0x18f430787c301b2 0x11c2b685d500e2 0x1ffc3a587711006)))))))) (q (q (q (q (q (q (q (w 0x11bc40385b10ffa 0x11c16182690b62 0x9a2001c081100e 0x201c02385b10102) (w 0xe306800283b3 0xafa145c9e914cd 0x200453383f70776 0xb0c40287fb0466)) (q (w 0x235c2188460857f 0x145c4f184d3198a 0x120c34d880f0e0e 0x18343fe85190902) (w 0x200413483f70516 0xeec119808114ce 0x1fec40280470586 0x76401180290016))) (q (q (w 0x2392011c003005a 0x2014119428b8b32 0x18ec3e142338ff6 0x8cc03d85a288c3) (w 0xe011802d0006 0x8e02a81190ee5 0xa2a016c003142e 0x168c119c2bf06f6)) (q (w 0x1dcc52784ed00ee 0x8c01684250872 0x8ca011c74b0006 0x8c3a58077108e) (w 0xb602c84d1084a 0xc0168d9d0ee5 0xb0c4ea846e805b 0x2042119c7dd008e)))) (q (q (q (w 0x134c34682c30316 0x4843ee83bb11ae 0x41402a87730872 0xc0118729005a) (w 0x18ac4084003857a 0xb6306880d0047 0x11ba0c5c393100d 0x16c402382c3005a)) (q (w 0x54c3af402d900e 0x2a1a145c80b0de6 0x20143fd86e3161a 0x1b9c3768b0c857b) (w 0xaf40a781530daa 0x17cc13685e0857b 0x146e520846e857f 0x201c2958a791021))) (q (q (w 0x298a2f0c80b075a 0x246c2f088090776 0x104c4dc880d0586 0x1dcc03d83f507e6) (w 0x16c457382688bc3 0x298a31dc8071372 0x18f6161891b1856 0x104c161891b0cfa)) (q (w 0x19fe48d807b0c76 0x2c9a31ec07b0c79 0x200422d87ff17ae 0x20343fe863d0822) (w 0x246c03d863b1302 0x19f41bd80330cfe 0x246c2f080330c76 0x17863b9807b0586))))) (q (q (q (q (w 0x18ee404881512fd 0x178231ec4f111ad 0xb0c31d45e18c1e 0x18f4092463b8fba) (w 0x4961b78c6b0862 0x1e5a31ec41115b1 0x1204463467f8852 0x18ec20082688d1b)) (q (w 0x1d2a31dc7731236 0x10a464e4695822a 0x1ffc6618695097e 0x18ec3ee83ad0776) (w 0x10a4117880e897f 0x168c65086d70b1a 0xb0c1328ac51002 0x8bc12d89b8845f))) (q (q (w 0x1f74161891b08de 0x36340ee8081046e 0x12fc31d8773034a 0x27220eec7ff0e96) (w 0x26ac23789b90ef2 0xb0c48d81dd1856 0x1dcc04081a5046e 0x384a0eeca890c76)) (q (w 0xb0c0c5422f8ef2 0x8bc661891b04d2 0x29c20c5c63b03ba 0x8c23741dd8102) (w 0x203416188070b62 0x246c0ee82690c1e 0x1ff42f0818b0ee6 0x183c6c4851a8047)))) (q (q (q (w 0x8e161891b0046 0x275c08f84fb06a5 0x8ec16182cf084e 0x2324448418b846e) (w 0x232438a422f8e26 0x5a41178aa71132 0x323c1fa840f075a 0x99416680df0062)) (q (w 0xb0c48d818704ee 0x8ec6c681db0396 0x182c0ee8081046e 0xc4166422f834a) (w 0x183c4bd83f5060e 0x9960d28d8d0102 0x8bc0c8825b0831 0x36340ed82c31236))) (q (q (w 0x7746c48081046e 0x62c50781a50c1e 0x2040d282c31236 0x62e30781dd1b12) (w 0xeb41a982cf04c9 0x21e43ac8aa702a6 0x246c376888110ea 0x8ec6c681cb0586)) (q (w 0x77404081a5046e 0x1eda0c5c18b0c1e 0x9a430782c31b12 0x8be48d80230316) (w 0x99648d869b04d1 0x16240e582751b95 0x246c13282691302 0xcac44942658776)))))) (q (q (q (q (q (w 0x16c43778735175a 0x246c13482c304ca 0xeec4bd811f09f6 0x16c43f1876484cb) (w 0x8bc13287610eb6 0x8c48d818b04d2 0x104c22d418b8c1e 0x1ec3078c2b1302)) (q (w 0x183c6c48418845f 0x9d648d82c304cb 0x227c4358e61118d 0x8bc209827488b7) (w 0x13ee22780fa897f 0x146e3078d891549 0xcc28d8ae70ead 0x1ec48d827507e6))) (q (q (w 0x240c584bf045e 0xd14333418b8016 0x246c30585691546 0x8be3078d6d0586) (w 0x214c43f8bd31081 0x12fe6b6853b0a6a 0x23f229acd6d1485 0x246c61f856b187a)) (q (w 0x182c3078d6d0586 0x9a22b4c18b0012 0x246c2b480810a6a 0x211229ac18b0c1e) (w 0x2c3439a45698726 0x17865808b030e26 0x223c448896d1126 0x298c2d8875b10ae)))) (q (q (q (w 0x35b400782c30ad2 0x62c117860b0a7e 0x183c004800b0046 0x246c29a81dd04d2) (w 0x219c2408e18845f 0xe4c31dc8571122 0x182c6b683938586 0x774134860f0316)) (q (w 0x8c0b4891b0a6a 0x15a411780090016 0x62c3078d6d0586 0x246c29a81dd04d2) (w 0x1cd44c4871282d3 0x246c333422f881e 0x35b44ae45358586 0x246c0ee84188ad3))) (q (q (w 0x62c3078d6d0586 0x1bcc039875e8833 0x246c20c86668d2b 0x183c0c58d6d0586) (w 0x16c431d88448833 0x1d44433463b8586 0x11ba333c8451122 0x35b4161891b0c76)) (q (w 0x103c2d1818b0c1e 0x1d6a373c60b0832 0x22444b688930bc2 0x18ec42b8845111e) (w 0x183c48d85690b62 0xaf4283828e8ad3 0x168c4238909161a 0x172c1ed860b0ad2))))) (q (q (q (q (w 0x1b9c55b85d11432 0x8c007891b04d2 0x5a40c580090016 0x103c560428f8832) (w 0x2ada283c5a3158a 0x231c67545698c7e 0xb3413b8c951cba 0x103c1618353059e)) (q (w 0x141c505856907ee 0x774547803102d2 0x20411b823b04b6 0x6946c681db0832) (w 0x2c011818b051e 0x5a6305891b0012 0x116c4378e0b0e1d 0x104423d8c310a32))) (q (q (w 0x8c16183f70826 0x9a40b480090016 0xbc43b141dd9236 0x1c6c0a78762851f) (w 0x116e458869a85e3 0x62c3078d6d0a69 0x35b450687128a0f 0x30c453f45358316)) (q (w 0x8c29a891b08f6 0x12ca2b4c0090016 0x17860b4807b1416 0x217c43785b1051d) (w 0x17842b4884d1122 0xb0c0ee85070a6a 0x183c0c5891b04d2 0xa3e6b6869a83bb)))) (q (q (q (w 0x16c44338ac30c75 0x246c134818b051e 0x16f4037418b8c1e 0x104c0c58ac51312) (w 0xe403d800f0012 0x1be283816903ba 0x170425b8ac31171 0x62e3de82c3048a)) (q (w 0x62c3af815710d5 0x333c57382648317 0xb0c48d806f034a 0x182c037c16900f6) (w 0x77648687e682d3 0x270a069c0d31ba5 0x16c436842658052 0x215a147c89310c2))) (q (q (w 0x374210cc75b0432 0x115c04942e585ca 0x25c20380c901f6 0x24e5af80690416) (w 0x12c2143c60f050d 0x2d5c01a80c90706 0x24c00681a30076 0x18440b180bf05ca)) (q (w 0x3c2d1807b0072 0x1da201ac0df0c16 0x115427d403b8a16 0x68e14382cc8127) (w 0x3122143c0090801 0x1ba43f342e5848a 0xd601a847a8707 0x1006305861100dd))))))) (q (q (q (w 0x1006200860f1bfd 0x115e386862f0e39 0x12c62c48a7b02f5 0x285426880af02ed) (w 0x10043cd84b1060a 0x183c6c48d6d0776 0x12c6315891e860b 0x2b430784010d92)) (q (w 0x36241828949060a 0x2fda056c60f1ada 0xc162c4817b0242 0x17c438862b10d9) (w 0x182c1998e5309da 0x28542678a7718f2 0x1e6c18281e503c2 0x10046b683bb015a))) (w 0x56c60f1b12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1094503916765306944),(3,14351864145614343323654),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,15704932475),(15,20106642457449452346293632247106052113),(17,963870935370252352),(22,14428930095),(26,123157584338977),(27,596758131887771846591286796482),(29,614091105900283564829848420546),(30,7969898747490334834823),(33,596752388456989396940082192529),(34,941344690761965702),(35,524351),(37,6044430440735662447284741625708582),(38,20272877118744098060168285864786772008),(41,111611974123661),(43,14362787926),(47,100614307520609),(48,68915745429563624255717533),(55,1117010367882911879),(58,1080966727188471920),(70,995394484165582994),(71,63173790476715710720688274),(72,53332488683552),(73,959382729375531144),(74,128658498601161),(80,8892384605702140387536),(81,174241189181089337212774003788819126788122),(84,64684873982270451391561862),(86,102816619380859),(88,15704383518),(92,516126),(93,129205704024239),(95,15369764897),(96,64383048328715367900954771),(102,4169256924873861881881),(105,8006404891980710797337),(106,544983388365709337),(116,117659959230615),(117,1026919683100868776),(120,581888342203132635405441499168),(121,75264303267669734277693634),(123,70730314890238766813348034),(124,7932928700348475007112),(133,4501419935183594283037),(134,117570471193471488694116358),(136,14362820694),(146,4929207434422672393059918133969031),(150,71032804631086303169609922),(152,20439334824658866588895419905951989782),(154,1085495067505189033),(157,1026944423118971025),(160,1089973372995878974),(161,7489927596308710514775),(172,85772108693537),(173,10470228001),(174,576529479498580030),(175,16241279009),(176,123155772473377),(177,15033663521),(180,117660295028871),(181,14362566795),(182,10847144907794660253702),(183,262473513392659557448776220682),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(190,14905419600110310195234),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(197,74962256262112690775121953),(200,8412526041763293757582),(206,128655411290235),(209,56221839838157080735432850),(211,8892357580804834508994),(212,100066833784966),(214,128655075270710),(217,16617053857906804222971016431100248073),(218,981886981603336225),(219,1089987120515678387),(221,16175161549),(223,66528306159680),(224,41210956511949118918363629456100548750),(226,68917073739269712880279697),(228,4464404833902378016800),(230,129207784620171),(231,6641602578036832870431),(232,7896102763995906252934),(233,117661301325958),(234,247605539200129040543652315146),(235,10994736874783114616842),(236,78624141992000),(238,8264979067333490638880),(239,71032804604055358147092637),(243,129207784300683),(245,837765199746654346),(246,15704375326),(247,132506923409578),(248,132505849176203),(253,73450582456313818746601626),(254,563003285641371677),(257,277331515939561730959114305570),(258,1026919682966642856),(259,16108044410),(260,1058470170803470504),(262,8302021240249109840075),(263,131957167349899),(265,8892389092256384262289),(267,8855495607955443761286),(268,65891069314418617488891936),(271,576527830096863294),(272,508932599234945041),(274,4058495388490882342926),(275,581900130890490747562029564038),(279,8892344060103635468312),(281,12483149888),(288,1085495067169652879),(293,6973689011213270597800),(297,123314123386405015691821122),(303,576527829693874223),(305,797232803033186448),(306,13959880839),(308,11677450286),(309,133048558280751),(311,16710942806),(312,579403091104753956402271838273),(313,2312442299146564760276648040136722),(314,16108044471),(318,119309226336310),(320,4612231017210057261081),(322,1089971177462849682),(323,1053944579668435079),(325,131951059927073),(326,8892253978219175354504),(327,981855095832928303),(330,136351656902713),(331,37783433282878050847334432),(332,1427417854162581457445396562946634865632149570),(333,102816753819818),(336,134702725243050),(337,119857237147681),(338,972877035583225992),(346,2596457951153568316700270065582106),(350,8892344039765488967711),(351,309521584070639497802768932919),(352,37783433386475137605541914),(353,129),(354,8855419042361449373723),(355,1116994974383554617),(356,1116993321895206976),(357,914293952449568855),(361,8053899350),(370,4169432588351288385583),(371,7158142941151282643090),(372,65288746528713412862705809),(376,1116976278525190177),(378,132502896590993),(380,549472143847866410),(381,549472143847866394),(382,851216066922414111),(383,549471593488007194),(388,136905037275306),(397,75264524628591471094153392),(402,130307833036989),(406,4612235493320014774298),(410,1085491220087111710),(412,72541305137525238052282400),(413,292766964349403167),(414,842258351462817825),(415,4611978784842115702810),(416,463901001343385614),(417,252231818252902422),(418,96768768680071),(419,132506922918027),(422,7969961829224621981831),(435,14942313105852063088706),(436,132506252288153),(437,4612235521360850067548),(447,194620672491619),(449,1008926175781675104),(452,117661704470728),(456,810745251450986526),(457,614085967374776938708569808928),(463,614073271218727776875710906400),(464,1085495067035623600),(465,4612194960922563051549),(467,38688024552121536008626193),(468,133056007512178),(469,100063813460022),(471,4766930825827929530130866299715639),(472,32039338462682140754927626),(475,1121528813467689177),(476,1062978718434410635),(480,8670996655768476369050),(481,1053962173263995018),(483,7489927596308643373082),(485,6899902034916351762566),(487,4722803382066648178717),(491,13758939278),(494,130307833176236),(495,136355616891085),(497,4340812027643527954999690524082208),(498,1026942225639669902),(508,30789547065374),(512,12282028155),(515,1026937277300359313),(522,9187577554574280925337),(524,1080981570863947911),(525,75264524628598619060584605),(526,9187505493130475708561),(527,4538444041465041969177),(531,68915671633582329186009230),(533,12470404365078758055954),(541,1089990970954121427),(542,981902380739747986),(543,1089988771796639890),(544,1089990970819895442),(545,1089990970954113170),(547,1053942376081154102),(549,128657893843040),(550,1058448728716075162),(553,134705946779861),(555,119856968982552),(556,1080980472493310064),(557,131953073274927),(558,8412728727937257513105),(560,7785345702071066165279),(561,1058470171273437386),(562,48384350765078),(563,48384350666774),(564,47834259308566),(566,8264961052936457617458),(567,70376932360254),(568,986391134678147211),(573,15033630753),(574,122408203798455938494070850),(578,136355146326136),(581,1116978477548183583),(584,73146432067095200283426848),(588,4501523500381562552346),(593,8670996655769617268930),(594,8892357587952868016281),(595,9187505488733100589209),(596,129207046324394),(599,1026942225639678146),(600,657601420892004467),(601,9150598488137800417432),(602,542278794823679445675146977338),(604,549489738181656650),(605,549489738181656602),(606,549489738181591066),(607,133055538446437),(609,9003105606939358675099),(621,8264979100320718872634),(625,15705260142),(631,4612235521361185693788),(632,8412710713539151020189),(635,123160135155913),(638,4722929496051092512797),(639,74962034905763282190729368),(640,4464404833902377828377),(641,12483747926),(642,37783175050993310567456799),(645,1085492868750647490),(646,1058471271456235674),(647,614088988361187434017543553056),(649,111063963394187),(650,576514084792107040),(651,576514084792041504),(652,576514084523606048),(653,15704973422),(662,128655343706179),(663,563003285842771994),(664,74962403921718345767469234),(665,1859799),(667,8855139778499266871328),(673,4888642614610315657415122871631927),(675,9187505493132019638466),(676,128657491779707),(679,1053965466361667615),(681,123159932780577),(685,9530122311),(686,128657893703713),(687,1080993118353580179),(688,13282160193960348811304),(693,136355079848104),(699,13960044683),(700,1089991520709730443),(702,563017031214751806),(704,8670992143371883397274),(710,4722911471757045719072),(711,4169459582458443063313),(715,13429734148749316948012),(716,391858252256043039),(719,85770228736031),(720,1704131),(721,15033565217),(722,581900130225998084411711160368),(730,129206576095371),(731,1058471271926030475),(733,766339072268365679193342763348224099478623042353416699938),(754,133048960958518),(755,8928737577770896769049),(762,117659959230487),(763,1026944424864137369),(764,508942496047685664),(765,123709890822174),(766,71032804631084653700300935),(769,4243016880121228550169),(770,15101264017),(779,292764215704543257),(793,6936818031167041331340),(794,107204598554649),(796,136351656124446),(798,15101239441),(799,9150670556726954647752),(801,309522188754829154913249329184),(802,9150670556726954655944),(806,1085489020795371696),(808,8412683688092693045383),(810,72846488431801645016768544),(811,8892357563211104788655),(813,70376932360251),(815,132505983885488),(817,596756014607177867081553363110),(818,648580476197937201),(819,74961665921292726558130208),(820,1053965465825337440),(821,463924642386993199),(822,549499081882705946),(823,544997684231733304),(824,409872651033993247),(825,549505682375188542),(826,133051108515864),(827,292768064666468384),(828,68917073743773313179074713),(829,806178421851078678),(830,1089999761274945598),(831,36876480659258542838472735),(832,15089887040847405711394),(833,544988887064920086),(834,14315123789751604543522),(835,3651259630811307626136686509613087),(836,702640713552486431),(837,123157785567328),(838,544988887064903712),(839,120960977158283),(840,3186983),(841,73148646171778357790507046),(842,1080943082922696719),(843,508942495175229478),(844,3350827),(845,8188182575),(846,8412701700842337722507),(847,981884782579671079),(848,517964540790104138),(849,977328953398583327),(850,80273610948675),(851,8412728729038447321282),(852,1094495119531794579),(853,16175112400),(854,8265132239754171080737),(855,79171682795567),(857,7969961800084342595720),(858,8590934126),(859,3187027),(860,80273610948638),(861,80273610948710),(863,1062978719843836079),(865,132506990485703),(866,277331515939597768003812868140),(868,1089951383434608754),(869,119858982248502),(870,1121528812326690992),(871,1080944184179867760),(872,70376126898235),(873,1116972981198831736),(875,414381199000559647),(877,1917155),(878,114362699333767),(880,102264246067216),(885,1080949679992578107),(895,990912328974688403),(896,792729753027223687),(901,9150422813657874776121),(911,15368855663),(912,1053922586415644795),(913,4243188036150737166358),(917,107212852961311),(918,114362498277521),(920,75264524574524632911257745),(923,14630740032),(928,819734300173066256),(929,136355079839911),(930,8412728727938801524939),(947,9150666047628023595104),(948,9150670556727625777350),(949,819735405792378934),(951,837749804301860922),(953,80273610948672),(954,1089999760469262386),(955,2040035),(956,1859767),(957,8929210522808557289586),(958,963869287847886934),(960,73450656103665879947215002),(962,1103448986633388082),(965,414381198463688735),(967,563003285842886688),(969,396364600662482975),(973,1089991518897758347),(975,98967590600828),(976,1121528812326477993),(977,123709488234649),(978,1022419930287661190),(980,7158178969948368552070),(981,132504641216647),(982,3935250505579893872090157255426080),(983,1080963973643624487),(984,58639839069354977142194310),(985,563012083009585200),(986,102266796204086),(988,549505682375450686),(991,596757223126921369023997534237),(996,544999333096513592),(1009,563013182722416702),(1015,1008906376451637281),(1034,128655343706176),(1035,914299450007707730),(1037,1117021357562339383),(1054,252231818252902425),(1057,3800281511003024515097),(1059,10470162465),(1063,37783433390990833203552347),(1092,123153624080415),(1108,131951059410991),(1109,391843957598109727),(1110,13557637262),(1111,563016481593212990),(1112,16107552879),(1113,136354475212833),(1114,4722659247634904252433),(1115,4058747620858488348719),(1117,1117015863091576921),(1118,576523981604741182),(1119,783720353071489158),(1120,1117024661197946937),(1121,8264979067335235330075),(1122,8412692696941886718105),(1123,544988887132012576),(1125,4722803380417380745247),(1126,1121499673859096746),(1127,4612231017210325721117),(1128,1085496168627806416),(1129,4464404830053416165406),(1130,9150670556724806910120),(1131,129207382008018),(1132,1026940026280878283),(1133,981904030141407378),(1134,1058448728514674830),(1135,576529479162880062),(1136,4169256928722756689952),(1137,70377133686843),(1139,1491007),(1140,16107036779),(1141,111062486999175),(1142,1103511113872875695),(1143,8965991420966902775942),(1144,123708346867854),(1145,2535603294400330632715353228902465),(1146,1117025214578426056),(1147,517946946456272922),(1148,981886980730650686),(1149,1085495067773821104),(1151,136904298406033),(1152,132506990739681),(1153,8412728727937257791645),(1154,247724370938806286),(1155,936835043887767688),(1156,16175079640),(1157,963850593868234838),(1159,4722659249834732945440),(1160,132506252411081),(1161,4722803382616404000799),(1162,4501523518525920698394),(1163,1080943079768596510),(1164,14631256187),(1165,63),(1166,707150362641645626),(1167,80273610948732),(1168,1008886590141939808),(1169,1026919682631098536),(1170,132506252443864),(1171,8412728729038447247554),(1172,1026944424327389378),(1173,123709286916160),(1174,14361845782),(1175,107214867234971),(1176,4612194985665601798224),(1177,14765744323),(1179,963870386218524806),(1180,564565645204083058395279679624),(1181,9150593984536427307062),(1182,1117015865104793657),(1183,9150670557827808493768),(1184,4722929496602459209788),(1185,14315123807345938333762),(1186,98967590600734),(1187,1058448728581857422),(1189,6715407572583236878470),(1190,1058448728581857446),(1191,1062978718233223343),(1192,102265050898493),(1193,576527829694210110),(1194,123709084893296),(1195,14630739998),(1196,121508719665298),(1197,133049564938337),(1198,8188182590),(1199,596757829398017483857330716848),(1200,53332488618016),(1201,4612230989720588820512),(1202,16107724911),(1203,562999986703556637),(1204,31133049881313591041581081),(1205,981847947531182163),(1207,4219117568812655228355480868339744),(1208,116004315774998),(1209,114905475416096),(1210,1085496716772851885),(1211,819751900950118568),(1212,4722659247634971361311),(1213,8929210537655118545042),(1214,16175112417),(1216,1982691),(1217,129207784661162),(1218,129207784136843),(1219,16107036702),(1221,4058499894839288782862),(1222,616566985757479886245737332930),(1223,16108044399),(1224,132505715417264),(1225,131957100232815),(1226,9150422813659485626426),(1227,1053965469784858720),(1228,123159933321309),(1229,1080944184179867759),(1230,563016481593032760),(1231,4464503913093844484121),(1232,4611978786491785805853),(1233,8412728729037172129949),(1234,4442229025608296464807049447227434),(1235,517946946456313882),(1236,1121528814071316649),(1237,129207314727054),(1238,1053965465556934752),(1239,8053997654),(1240,8892384587557446713513),(1241,118211459793031),(1242,5050924178894888847593540584751288),(1243,1049438780548047018),(1244,16107036736),(1245,16107143279),(1246,981902930495561874),(1247,828762947891413043),(1248,73144513385005465263751194),(1250,5030602150373612557629543152476217),(1251,65289669010057027776749704),(1253,1089994819244761211),(1254,8412728714190879137937),(1255,100062403944471),(1256,130307833036972),(1257,1085496168627437740),(1259,102816753819802),(1260,102264782938136),(1261,13087752315),(1262,8633918497494601515146),(1263,8633913992245169733770),(1264,8265127745504016564378),(1265,16711630971),(1266,4722659247634904195089),(1267,68916852234211894783967389),(1269,1058466319089909895),(1270,1008924522420543584),(1271,4501523521823851372599),(1272,8412728725738234290321),(1273,75264044999737504878313617),(1274,4612235521360111607837),(1275,986406529451647123),(1276,463901001410535438),(1278,4464391319254533922841),(1279,517946396499173398),(1280,990912328639144083),(1281,103915594293390),(1282,96218677321870),(1283,8412728714192087097489),(1284,1103514963975757970),(1285,132504641192071),(1286,8188125231),(1288,6973445756352802979872),(1289,75264524655621865488351426),(1290,14698438810),(1291,129207314825370),(1293,8855288433028480860304),(1294,7416487435123968778406),(1295,83569729347617),(1296,981886983817388059),(1297,37887480772766443021092091777892057224),(1298,1094495120404332698),(1299,68917073725758914401157277),(1300,120960977551507),(1301,8633630217082751082527),(1302,702630265642000443),(1303,74962256091002296636751928),(1304,132505581207753),(1305,118211460284617),(1306,1080963428250878096),(1307,8412728726839155589314),(1308,132506252296390),(1309,549505682576883774),(1310,9187505493132019597506),(1311,4612235524110098907218),(1312,15704383552),(1313,128651048239151),(1314,8412728725739174199490),(1315,8892344072755134087344),(1316,4722659247085215539225),(1317,120410617782426),(1318,37783433413509929845137437),(1319,1058466873409249419),(1320,596749967542677167962044235801),(1321,15101264077),(1322,1117016417008984216),(1323,1094477526070542490),(1324,123709689503900),(1325,129206979264717),(1326,14630740070),(1327,684577383084515352),(1328,981868287690743863),(1329,1089990965181923390),(1330,513463689807577113),(1331,129207314809030),(1332,2454431560583041301546289728946210),(1333,96218677321867),(1335,1080949679992610849),(1337,563010433071145022),(1338,4464404833902378024992),(1339,58639839069354975732777094),(1342,8412728726838417309849),(1345,131953878491194),(1346,544965794837291033),(1349,391843957598208031),(1350,4612122903329330561056),(1351,1053962172860842122),(1352,436899197540114461),(1353,1058449279075868826),(1354,4766846634117124281080467765526560),(1355,581900129672843494267743715462),(1356,4464503914743111925791),(1358,544997684231815238),(1359,130307229155533),(1362,999534),(1363,517972787932512298),(1365,132506990280849),(1366,819751350858530950),(1367,102816485294234),(1368,13557096529),(1370,37783433278374451018612767),(1371,13960298631),(1373,4722911482202070376473),(1374,2515308503280075497729613917339700),(1375,1085497815613186190),(1376,1085496168627699915),(1377,6845898785),(1379,563017031751680062),(1380,4501415414540529909791),(1381,4722659247085215547417),(1382,544999334170386520),(1384,986403780672577675),(1385,4462635249165255837419295248351370),(1387,562982392370028573),(1388,15101239504),(1389,1058469622188777682),(1390,38690090632493787752112145),(1392,4501442453732627988506),(1393,8412728726287990104209),(1394,120410886242509),(1395,1085463728604979342),(1396,7674638264415126954119),(1397,1085496168627699916),(1398,4464548950739855573017),(1399,819754099772031030),(1400,123617277192009961460531234),(1401,316950431387276292733771448337),(1402,8412701696994047139994),(1403,1094477525197996179),(1405,14362001441),(1406,131953610055734),(1409,4612231017210325770269),(1410,1080993118353596618),(1411,1080993118353580236),(1412,128655075172406),(1413,7158129430352400441490),(1414,8892357587951122882713),(1415,120411087610010),(1416,4464621029226359300121),(1417,1427417854162500322854617336213607913999630402),(1419,4612231017211802476632),(1420,13557612559),(1421,7896057746692873887830),(1422,995365892903338016),(1423,4381495706021261461097490666356870),(1425,74960116007446329566691358),(1426,2535581007851665260734022372622370),(1428,819708462119526425),(1429,896312544523829383),(1432,277331515939561726010775109666),(1436,74961702841851407526166680),(1437,129206978994315),(1438,1058466873409495179),(1439,8929066404872709161106),(1440,846779546028187787),(1441,1058449279075721355),(1446,8855495625551522644155),(1447,8892357587952868188354),(1448,132506923581645),(1449,8929070911221921120426),(1450,563016481593065532),(1451,7969817691493336531089),(1452,15101296785),(1454,8412701700842472407194),(1458,4612230989720387510304),(1459,119311374614730),(1460,1049453075944235176),(1461,128105319817350),(1462,8670987639222433071242),(1463,1121523865061097589),(1464,819735406262214710),(1465,65289890366482862352572564),(1466,103366643761299),(1467,118211459817607),(1468,132504708784326),(1469,8670811983992618975386),(1471,873796744135131270),(1472,8412701696993644462222),(1473,517972787932479526),(1476,1085490669525139472),(1481,11031603344631304355874),(1483,8855446083206707806350),(1485,6530723931569323991072),(1486,1058470171944280203),(1489,1008906378531954727),(1490,132506856267918),(1491,8412728729037776109725),(1492,8412728729038245871773),(1493,1026944424595701917),(1494,38688024583653881232490513),(1496,128107467563142),(1498,129207784546474),(1499,981838050986819616),(1501,562985691509030944),(1502,1085496717980688557),(1505,1089970077414260850),(1506,837768498281513018),(1507,8412526042313250930856),(1508,66195846802871445708161179),(1514,98967590600768),(1516,986399381686542483),(1517,1058466323318309064),(1518,101716571013289),(1519,995415378779332754),(1520,6862977020473640075402),(1521,842269349196808334),(1523,67077927485475),(1528,846779545893945483),(1529,73146948904731627220058258),(1537,1058470170803527855),(1538,121510666248348),(1539,72846340763301508094984358),(1540,4464621033075656900646),(1541,8412728728487013326993),(1542,96768768532615),(1543,563013731606028348),(1544,4612231017211802509372),(1545,1085496717980590253),(1546,80274080784414),(1549,7969898747490334834833),(1552,83568655515672),(1553,8892357580805304238225),(1554,990912328639144093),(1555,119853277749278),(1557,129207314808974),(1559,12483256350),(1560,1117015867252736089),(1562,8634085116382599127127),(1563,8929233021562488823895),(1565,4722659249834464370713),(1566,128104850071694),(1568,846779546430816403),(1573,8412728728488557338818),(1578,517963990832963606),(1579,508942495779250208),(1581,4501523517975896342554),(1582,4722929486155488034848),(1583,123709756719309),(1585,1859763),(1587,1058469622188466321),(1589,8670996655768073355406),(1590,128106460790951),(1591,130305752514731),(1592,316950431387276286135695024145),(1593,4612231017210392829981),(1594,96768768458791),(1595,16175112368),(1596,467997858884264306003884032134),(1598,70730204191751675279655046),(1600,62869382044766838754787354),(1607,114360954577031),(1608,129207314751630),(1609,1117025756146180201),(1610,1116991675178483832),(1611,129206978723979),(1612,67707889642668919767105558),(1618,981870491076845706),(1619,1058442681200779430),(1621,4722659247084745785361),(1622,549472143847800858),(1623,68917073748281861346967709),(1625,9150675030637351862389),(1626,8412557571359201657000),(1627,1090003059340124272),(1628,9150566931049000927325),(1629,1080993118353236138),(1630,9150404784419448447030),(1632,8670843516337842946223),(1633,119859250683968),(1635,657601420891791393),(1642,15704383535),(1647,128655343706227),(1648,963853886832238615),(1651,1080943078694838302),(1653,1008905284121591904),(1656,98967590600806),(1657,33249260316405857410867214),(1658,4464630029828476887065),(1659,1116992771199459367),(1660,132506721845393),(1661,544971292731113504),(1662,36573806464468972835561497),(1664,7932973744041330139274),(1666,4722659247634904244241),(1674,123315045737123898500644930),(1679,1058466322915385489),(1681,96768768688267),(1682,129207382007955),(1683,20771641885508748052392930660361502754),(1685,100617126535303),(1686,129207314808967),(1689,15705260155),(1691,797205857883873312),(1692,1085496717913841799),(1695,562985691509096480),(1697,8412728721890614984857),(1699,4501523500931586908202),(1700,770182610516664346),(1701,128657222656086),(1702,9187564041576979857602),(1703,4501523500931586908186),(1705,544999334170386488),(1707,75264524628598617919791298),(1708,4612194960923368480800),(1709,9187505493131415617730),(1710,9187505493132287951005),(1711,9187505493131415535773),(1714,132506252443793),(1717,132506722246832),(1718,16242131067),(1721,4612231017210392879163),(1722,1117012562409168989),(1724,36876480749339332015874098),(1725,842272098311438490),(1726,96768768655495),(1727,8855504637700055998634),(1728,4464621008333423632416),(1730,544999333096521784),(1732,16242262139),(1733,1080983769819603056),(1734,96218677297287),(1735,1080983764786307162),(1739,136905372278929),(1740,842269349196734606),(1744,68916815340722098231640220),(1746,4243161012903638130719),(1748,4464503914743112024095),(1749,896279553872953431),(1750,131956428628064),(1751,9150404794861318774800),(1753,1080949679992610877),(1754,8855419025868774957083),(1756,1053922586415644783),(1757,292766414593589278),(1759,1468229559589068806),(1761,4612231007314721300512),(1763,20771215915288153484462613428554760226),(1766,119859250946183),(1767,131953878589552),(1770,8264983604474263158880),(1772,85770228736025),(1773,1080992568060108912),(1775,131956026073200),(1776,851283145185796126),(1781,102262836715584),(1782,1085468127255675049),(1785,1117021362931589240),(1787,15704998011),(1788,981886981669904411),(1789,1053944579600900150),(1790,15704481822),(1791,16241868923),(1793,1080981570058281071),(1796,10201341985),(1797,4464621008332886638617),(1798,1116978477548707933),(1800,684603224963620951),(1801,8670987648568281907338),(1802,7449468958),(1810,1080949682677350433),(1812,810742502201974899),(1814,117655999504470),(1815,7896044216647773003834),(1817,981870487519322139),(1818,7158178974346951868550),(1820,9150593984536695742522),(1821,8855495604659660652719),(1823,133056611369071),(1824,15704490095),(1825,73148129640476875603099762),(1826,1008923972597653593),(1827,128655343607866),(1828,128653330341916),(1829,128657491091546),(1830,131949650665584),(1832,136347697217651),(1834,8707921663066107158703),(1835,1094495670428688586),(1837,770182610516664370),(1838,74961665921321318558793817),(1839,1080966173405634672),(1840,9150666047630171045977),(1843,136355548954735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b409084b10ef5 0x10043078d6d0f36 0x161a056c60f1bfe 0x285a0f0c3bf0aee) (w 0xf2a055c0af0156 0x1cca182c00900fe 0xefe40287590292 0x15f21e5c00f0275)) (q (w 0x61c51a44018c5e 0x12de1bd85988963 0x940dc805f0351 0x141e240866e89f7) (w 0x16ea29ac41304c9 0x15a616f82e10c36 0xbfa2bbcd7f0b09 0x39540f545bb8396))) (q (q (w 0xed42cd89750b9e 0x219a0f5c40503de 0x182402b45bd9c22 0x16e469388c68b83) (w 0x178616e883c8b73 0x2dec2268c631779 0x35b46ff81e51792 0x15dc65d8e3a8c37)) (q (w 0x285c6b6457783ca 0xfdc696463b9b12 0x12744e58a7c8dcf 0x1bb626c88a48dd3) (w 0x3624399c25f112d 0xea443647359236 0x256c0a0475192b6 0x249c25241419236)))) (q (q (q (w 0x355c493436986d2 0x384a252cd4d09d6 0x256c35a47578b6e 0xb8c0b384908eb3) (w 0x2c745144491901a 0x36241dd8d2d0d92 0xeec6968e428ee3 0x145426987330f2f)) (q (w 0x246c20981f10ee2 0x20340b382c30f76 0x1c64248889d0926 0x1eec161873483e3) (w 0x1f5c4b4888e8923 0x1eec48d860b135e 0x1c640f888a3101a 0x1c6461b8a6483e3))) (q (q (w 0xb0c37685150a12 0x2174406871902ce 0x182c3eb41f183e2 0x1cce0b38adc8ddb) (w 0xb0c4068167074d 0x1ccc45186ed0f76 0x1eec161880d0dea 0x179a0b3c71903e2)) (q (w 0x22d440681f185ae 0x1bd40b287bb0586 0xd4a1d3c80d0e32 0x57c2f3c2c31236) (w 0x291c48446ed901a 0x59c43688330e67 0x21b421086ed0476 0x22720b3c3a702ce))))) (q (q (q (q (w 0x57c3dd816718ae 0x203438c81f1101a 0x7c613587ba82cf 0x59c440883306d1) (w 0xda60f88aa51ada 0x57c27683a30e75 0x20341b4889d1ada 0x7c455288a50f76)) (q (w 0x7c455286e90a42 0xda6440883302ce 0xe403d89eb0125 0x28a43cb86c9080e) (w 0x20cc4408b3d11ae 0x36246b683bb02ce 0x57c4b9886c874f 0x212a374c4d306d2))) (q (q (w 0x18ec21b84250b32 0x16d43bd86c906f6 0xe9c3748d2d14ce 0x2b43eb8d6d1b12) (w 0x22044c08756874f 0x11bc1d38d6d1b12 0xb0c3dd891b0b56 0x22c2788138874f)) (q (w 0x278405e80fb1836 0x2db45a8877b0946 0x34b436480ab1302 0x22041a38c2b0776) (w 0x35b40b383691066 0x22740f88aa51b12 0xe9c44e8413074e 0x77c638873a8117)))) (q (q (q (w 0x20cc44088a50816 0x57c16187bb1236 0x59e04586f5101a 0x59c3f98af31149) (w 0x20340af82c31236 0x59e3dd808b0dea 0x16ac1dd89810b49 0xb0c1fb8167113a)) (q (w 0x22c37a880d0486 0x16220b3c4910f76 0xeec69688bf1302 0x59c248808b1856) (w 0x35b4135846e8117 0x1eec48d82c30116 0xd44406408b8ec2 0xbc01488dc82cf))) (q (q (w 0x9ae6c486b483e3 0x1b1a1a3c7510d69 0x15c40eb85970d32 0x193c0fb804900ca) (w 0x8ec0b341d7825e 0x12403283b086d3 0x4bc65684bd03ee 0x1961f285248093)) (q (w 0x7de318832d1019 0x2292196c91b06d1 0x7dc3f9436983ee 0x7de04581cb03ca) (w 0x20cc54a8d3f0fe5 0xb640af808b1236 0xb5417085e4874f 0x12460d2805e8763)))))) (q (q (q (q (q (w 0x15c611b8c6d07e5 0x362405681b7142d 0x2f24189829d1ada 0x20cc0a08cc103ca) (w 0x22c3ac8d891ada 0x57c48d81668283 0xc540a0823b12b6 0x195c20c8b5282cf)) (q (w 0x1dec18581411102 0x36240f281671526 0x5063ac8d6d0116 0x36415d819305cd) (w 0x117c0a082770fae 0x99c5ba891b1066 0x59c0f287610616 0x5063ac808b1b12))) (q (q (w 0xeec1c3808107e9 0x1dec0a0884b036f 0x362404581671526 0x1d646ff87591ada) (w 0x59e2b885d08283 0x50213bc033151d 0x4541b444199c7e 0x8d463581cb10ba)) (q (w 0x1d8404588331102 0x2dac12045718832 0x25344a38c030056 0xfa44db85d08057) (w 0xc6c30942418a86 0x217457a850d06de 0xda408381150e76 0x15c412085890396)))) (q (q (q (w 0x22043eb802b0fe6 0x26043b0808b1236 0x223c2d4889d0376 0x106641984190282) (w 0x182c695805f1145 0x106604584190a87 0x16222a1c5430115 0xda40e582350482)) (q (w 0x150c3eb802b0fe6 0x1064082808b1236 0x16a444e8e3f1302 0x6ca120c141111e) (w 0x11241e98201072e 0x146404380890a2e 0x22941d88dc6810f 0xd4c43f88310f2a))) (q (q (w 0xcb411d891b101a 0x1bd41ff815f12b6 0x226120808b04ba 0x57c40683b106a5) (w 0x256c120823b1236 0xa6430c86488367 0x19644ad887f1062 0x6cc10188a50282)) (q (w 0xffc1fd80890a2a 0x1e541968353010e 0x57c48d887f1062 0x16cc2b6823b12b6) (w 0xa2412e86f5101a 0x22c12b825b1786 0xcc55f40878482 0x237436489810b0a))))) (q (q (q (q (w 0x7945498b41022e 0x2eec19587f30e76 0x57c1968315114a 0x22c406823b12b6) (w 0x21e04380710482 0x21c44e85a9111d 0x156c28c40878282 0x21c71f408988ce)) (q (w 0xe9c45140878282 0xda408387608283 0x30ea0d9c7f30396 0xea413542018586) (w 0x1bd2101c08710da 0x24c41288c9313e6 0x21b441988810f66 0x1c62120c3f7010e))) (q (q (w 0x33ec16b88a3095a 0x21b40af891b06a6 0x2292135c2c3010e 0x21b214cc91b0afa) (w 0x20321a9c0870812 0x24444c8823b04d6 0x37fa135c08710da 0xb7433743698aee)) (q (w 0x350c292871908f2 0x9ac44e8d5b1146 0x20cc440836d06a6 0x9ae447808710da) (w 0xb764c083690115 0x249c16e8b4f0c25 0x220430a83471ada 0xab4043886d1066)))) (q (q (q (w 0x260a135c26b0406 0x35b44f182dd83ca 0x228c04582031302 0x2172101c34704d6) (w 0x35ac08a8bb10a1a 0xfc455b82290ec2 0x22c440857f07da 0x223c2d4889d081e)) (q (w 0x21c43681f7020a 0x289a0fbc8a51c7e 0x1cec36181c10c4a 0x395411481b307e6) (w 0x22040fb85cf0b96 0x103c71f808b1066 0x16a444e808710da 0x173a0d9c7f3111e))) (q (q (w 0x103c329815f065a 0x16a444e808710da 0x26da0e0c88f0406 0x2e6c2e841f78b8a) (w 0x103c04582ad03ee 0x16a444e808710da 0x6cc0e08653111e 0x80c40688a5063a)) (q (w 0x5020d9c15f0fe6 0x2f0c476829b136a 0x2ef40fb802b04b6 0x22940d981e50d7e) (w 0x260404588331102 0x227471f8653055a 0x21b444782030b52 0x1c620a0c80d010e))))))) (q (q (q (q (q (q (w 0x28f453e88a31622 0x21c43688331102 0x6ce23c880d111e 0x148a0e0c21f1139) (w 0x113430d84c50b8e 0x16746f68cb513ce 0x1afc60181e50aee 0x22046c48d6d1bfe)) (q (w 0x21c436808b1066 0x5060a087d71302 0x21b2101ca5b1c7d 0x1d82135c0870a46) (w 0x29f438c82e312f2 0xb0c0af888107be 0x8ec043886d101a 0x228c419826b0c9a))) (q (q (w 0x126c101846e84d7 0x20cc440826b1ab6 0x21b40a082c31236 0xa6444e4203810e) (w 0x80e0a0888f0406 0x225c5dd85770fe5 0x105c37a824104a2 0x22c44e85a90366)) (q (w 0x223c043886d02be 0x80c452880d1302 0x21c4368203081e 0x704043886d1212) (w 0x50448d82c3111e 0x1c44384812c810f 0x1c743168ac68117 0x1c4c38a85ad1236)))) (q (q (q (w 0x21a096c49b0e36 0x22c09641418c1a 0x125438887091252 0x42e270810a8117) (w 0x117c61083370e0d 0x22e0458908825b 0x183404387e30e39 0x22c38b87130b52)) (q (w 0x32b2045c12d0e0e 0x135c4a1412d82de 0x181c043415f89aa 0x22ac0d782228367) (w 0x91c67941c1832a 0x80e03988a11126 0x1cca111c0d10115 0x103c1f84241881e))) (q (q (w 0xd7c1b08a38848f 0x9ae295808684a3 0x15ac1b7839d0075 0xa662ea86128077) (w 0x22b2111c22319c1 0xcb64c183bb0452 0xfb21a3c0a1153d 0x9ac2bd435396d2)) (q (w 0x226400e85ad0c1a 0x22440e581e5060e 0xe1c04083f5075a 0x11dc462839e84d7) (w 0x47c26387630916 0x2448d8837151e 0x22141c383f507ae 0xda6161880f0102))))) (q (q (q (q (w 0x171c44f85a90b7d 0x14cc1b486bf0b16 0x3634585802f0476 0x2c448883704d6) (w 0xe1c04083f307ee 0x191c453426b8586 0x14ac4d385750bbe 0x18343ec808704da)) (q (w 0x22646f982870b5a 0xfd41d681051122 0xda63fa83870102 0x241b489ab0251) (w 0x4a61c380810016 0x4a6094861104d5 0x2dd2135c9531131 0x8c411d880f1422))) (q (q (w 0x12f21b4c2c31236 0x300c45383ad1972 0x1efc437439790be 0x26043078b6b1ad6) (w 0x1cf43b1822b072e 0x203a115c2c310be 0x8ac11a823b06a2 0x227a115c2c31236)) (q (w 0x2dd418a822b043e 0xb0c1b4800b1236 0x45c48d810504d6 0x1bda10fc2c30242) (w 0x51c38d886f140e 0x20dc44281450296 0x18bc453422b8e7a 0x87c1a8c85f04d7)))) (q (q (q (w 0x45c3b1822b0242 0x35d4437421f9122 0x12f444f840f0457 0xfcc23783ad0b52) (w 0x2046c6803307ea 0x41422f816b0da6 0xb0c42f88911236 0x2e0c601889886d3)) (q (w 0x64c1bd80871302 0xc1411c85130c1e 0x176448807f00ba 0x364237867b0039) (w 0x246c44c85ad0ec6 0x9ac1b443978586 0x1f641cb89ab10be 0x4a4426819300de))) (q (q (w 0x363401980811122 0x2dd202ec05d0da6 0x54c11d833b062a 0x2043698231101e) (w 0x1f437b876314d6 0x16b445e406f940a 0x292c1d7885f1132 0x213438d80ff118a)) (q (w 0x20dc44280d901a2 0xb0c05380b51236 0xc4c1338b7f0576 0x1d8c5ee891b106e) (w 0x22440dc8193010e 0x1b4c10f8af71302 0x1f645358a050102 0x3252037c06f033e)))))) (q (q (q (q (q (w 0xc4c557827f0496 0x29e037821f16ea 0x280c69180810301 0x2abc1878c950416) (w 0x1be053806f106e 0x17603780a700b9 0x2c00e88ef1b11 0x2bdc043406f8022)) (q (w 0x1d2c48b83f8814f 0x181442341298c72 0x17ec605418182c6 0x12ac42383bf0e9e) (w 0x6060ad81630302 0x4ea0cfc2db1649 0x56c1df81810e56 0x237a0c0c84702c6))) (q (q (w 0xb0c15a41b98586 0x1c54316871c843f 0x9640e783908497 0x54c40341cf84aa) (w 0x53c36a426b8dde 0x54c37e427f8db2 0x269a0b2c27f02ca 0x10a451f427f863a)) (q (w 0x9b4168804c856b 0x95c653404d835e 0xda618e85048677 0x5721c8c2c30cb5) (w 0x10d4043415d8586 0xe9e3078086872f 0x21a13dc27b010d 0x17bc04343a98bfe)))) (q (q (q (w 0xec64778086875f 0x21a1dfc5e9010d 0x175414243d38bd6 0xfe62ea8440850b) (w 0x18821fdc2c30a31 0xb0c31143ff8586 0x1066161861c882f 0x21a21ac2c30c3d)) (q (w 0x175421d44318862 0x10fe2ea843e8877 0x21a220c5d50885 0x17b404344398872) (w 0x112616186488887 0x192a22fc2c30c9d 0xa0c043446f8586 0xd3e161834e8507))) (q (q (w 0x244a245c2c3121d 0xb0c4a044958586 0x12b616189788937 0x2822263ca25010d) (w 0x17544c045158baa 0x146616188ca8a2f 0x13f2295c2c31575 0xb0c45e44fd8586)) (q (w 0x156e35480868a87 0x21a2b8c2c31595 0x17545f944c38986 0x16762ea8cb68b2f) (w 0x238a2d2c5d51965 0xb0c36845ab8586 0x17161618b228b7f 0x32aa2e5c2c31625))))) (q (q (q (q (w 0xb0c68245e58586 0x17ae1618a2e8bd3 0x37fa1e7c2c3079d 0x17542bc45ed8baa) (w 0xe7e161839e8af3 0x1eb22f7ce57010d 0x1e0404345ff8586 0x183652b80868c0f)) (q (w 0x21a307c2c31491 0xb0c4f245318a62 0x18661618a948c27 0x1dd22c6c2c30b19) (w 0xb0c1f1461b8baa 0x18762ea8b3e87c7 0x35b230fc5d50d25 0x17546c446218baa))) (q (q (w 0x18c62ea86748c47 0x2eb20fdc1fb010d 0xb0c19c46478586 0x19262ea897a8673) (w 0x2702078c2c301e1 0x1754531464b8baa 0xb0c051464f8586 0x143e161850e8147)) (q (w 0x3172147c2c3051d 0xc04346538586 0x196e16186668007 0x75a25fc5d5097d) (w 0x175431d41d78586 0x21e09280868c77 0x97a044c2c30111 0xb0c33e41258586)))) (q (q (q (w 0x36bc371425f8baa 0x175637587f08587 0xed422c871f06f1 0x11a104c98f0412) (w 0x6144d84047866e 0x96412a8012866f 0x30e061813e84ab 0x9a212cc31d08dd)) (q (w 0x9a222cc6610b5e 0x363c42c45af9236 0x199e4c7895c8cc3 0x239c337c27d12b9) (w 0x19ee4c9895c8ceb 0x31ca33ec58b08dd 0x52c3a3469389ce 0x239c0ae87da8d33))) (q (q (w 0x239c4ae415d84fa 0x1ad626989608d53 0x6e43ed46c387ee 0x1a643e646c791ce) (w 0x104436f46998e4a 0x1a6429286c9828e 0x18bc33787470e4a 0x1f3c36481c50f96)) (q (w 0x51438181470dbe 0x1a643e387250e8e 0x1f0a0a2c8e70fb6 0x1f1c3e789cd0fde) (w 0x17dc3e641c5828a 0x1f1c3e7874702aa 0x1d1a337c1c50dbe 0x1b7c34cc7cd02aa)))))))) (q (q (q (q (q (q (q (w 0x5143e387cf174e 0x350a364c66f038a 0x19bc364869909ea 0x71436f87cf0f8e) (w 0x240c3e541c5828a 0x1f3c33a87b50c5e 0x19be0a287db0f8e 0x5143e387cf1755)) (q (w 0x2ca43e641458cde 0x5160e28703028a 0x1b320e2c7b50d51 0x240c0e2466f84ba) (w 0x1f1c3e786c70f96 0x19d66258520838b 0x268c27a84091489 0x1f3c5d444098cea))) (q (q (w 0x148227ac27d0f8e 0x7160e284f504fa 0x9f66af85471755 0x1fd43f382c70f91) (w 0x19d608289a689eb 0x6160c281db12ed 0x3c00a8cc71039 0x1aa600c89388d33)) (q (w 0x1882364c3f707f5 0x10ea366c6230946 0x17cc295443b889e 0x1b46240899c8a57) (w 0x10d236ac5a712b9 0x28b440846d98aae 0x240410446e992a2 0x14fc1bb83710a7a)))) (q (q (q (w 0x63c0c488230a82 0x215458388788a7f 0x14f44ae862f0c5a 0x6340c4879f06ea) (w 0xdd629f85b3031e 0x246c1ba897d10f9 0x1afc54687ea86eb 0x21e463b82690476)) (q (w 0x14f42d682090b62 0x208c2a0837706e2 0x33c43cf837510ca 0x8260c78189031a) (w 0x6340d98e2912ba 0xe221bbc18f0312 0xddc402453d875a 0xdac149819e86ef))) (q (q (w 0x14442448d5316aa 0x1e1c71485a5159a 0x6340c4879f1042 0x21f41fe8885031e) (w 0xdd443283f70d56 0x21e43168a3a833f 0x39743c7885517b6 0xdc4678819f0282)) (q (w 0x63c0c681890f3e 0x1aac43e8377110a 0x67e1ba886507ee 0x1ee2149c68d0ef9) (w 0x50414943719c52 0xddc442837510ca 0xdc40c6818f0312 0xddc442837510ca))))) (q (q (q (q (w 0xa4e0c6818f0312 0x1e7a0cfc19f0f9d 0x6340c78885115e 0xe9c0cf43718312) (w 0x67e1bb829306e2 0x6240c7820917a9 0x2fa0c4c19f031a 0x2fe48d818906ea)) (q (w 0x17a0c4c3151821 0x13b4499418d850e 0x350c0ac418f925e 0x331c490419f817e) (w 0xa4e2d180770413 0xdc61d385790881 0x11ea1bac9ad10cd 0x290c13443778a4a))) (q (q (w 0x5a401489ab050e 0x2b4057891b01ce 0x2b450640e788ea 0x25744c18db8850f) (w 0x5ec0bb80ad1236 0x2bc1b180e701be 0xff622083a681cf 0x39e23a80af01ce)) (q (w 0x144605f84ed0bed 0xff6057847507f9 0x22644928683132d 0x182c55284591326) (w 0xe9c21f844f08a2 0x144c0568425019e 0xff41b88111077a 0x113e23a80af01ce)))) (q (q (q (w 0x1a7420588b112b9 0x144c22789ab14ce 0x246c07383fd077a 0x25c2073c0bf015a) (w 0x33c1b8811106f6 0xdc60738473015e 0x11921fec4110a4d 0x11a4485440b9cc2)) (q (w 0xc41b8837b084a 0x33c05780e708e6 0x263c207826481cf 0xdc601480311356) (w 0x246c494825f0861 0x19e212fc0bf06c6 0x97c1f784c10766 0xc44d580e906c6))) (q (q (w 0x2bc07683710052 0x277a12fc0bf01ce 0x2fc3148415084e 0x109e3118aa486e3) (w 0x3b401880291356 0x35f2227c0e7015e 0x335413483710b92 0x2448d8423089e)) (q (w 0x99412f89ab005e 0xf5c1b180e9094e 0x39c07680310052 0x2bc21f836f0a2a) (w 0x104c333425f817e 0x26ac48d862304be 0x3b4018802904ca 0x1be212fc0e7015e)))))) (q (q (q (q (q (w 0x80e0d6862d0406 0x6ca1b8c62d12b9 0x3914453425f84be 0x110c00e895c889f) (w 0x10c4285898f1236 0xc44d5826506c6 0x39c05780ed0052 0x25443ee4459817e)) (q (w 0xa6422c44738dd2 0x163a12fc25f01ce 0x1f4c378888b0336 0x66c4554459912a) (w 0x144e05f85f68983 0x97c0578bdf06c6 0x215a074c0e701d2 0x99228ac85b0b52))) (q (q (w 0x39c07680e90846 0x97c21e837306de 0x6cc49f40e9815e 0xc401483ef18de) (w 0x12046ba453f817e 0x20022a0c46512c2 0xfdc0d9854103ba 0x363411d85a30a7e)) (q (w 0x7c401780cf181a 0x97c22081b283bb 0x370c449453f815e 0x15e642b889110ce) (w 0x9a429f85a30725 0x15c212891b03ba 0x3a446d892506de 0x97c2208bdf087a)))) (q (q (q (w 0x77607380af01da 0x1504227862f10a1 0xfdc2d184650366 0x109406781dd04ca) (w 0x110407380ed00ae 0x236c5ef80e9124a 0xfd2074c0af04be 0xa401880090786)) (q (w 0xdcc07380ed01d2 0xa6057825f087a 0x2142074c6831121 0x21c20eec85f0d06) (w 0x2144433886b0802 0x3a62d480e884cb 0x3a4539844f08c9 0x102c02b80cf03ba))) (q (q (w 0x6cc02b80cf04ca 0x14d422084251236 0xa446d8bdf07fa 0x39c05780ed04be) (w 0x339c4fc402988ea 0x1c403f8c1504d2 0x8341f740af9236 0x2fc1b1842d1252)) (q (w 0x1d2c31c88e0819f 0x2b455240e78ebe 0x3b6310820681d3 0x27c20eec0bf144d) (w 0x17b44ae420d817e 0x99626c836a84bf 0xde20cec19d1bed 0x2fc46c436b817e))))) (q (q (q (q (w 0xe4e05f88c486f3 0x24a21f7c0bf0a19 0x2fc51b43fd817e 0x102e05f8a7c8803) (w 0x4a00bc0bf002d 0x2fc0064013817e 0x10f605f8a12801b 0x13c2220c0bf095d)) (q (w 0x2fc2534475817e 0x12be05f8546894f 0x2e02278c0bf16b9 0x2fc075450d817e) (w 0x14d605f86a681d7 0x2f1a285c0bf0a15 0x2fc65a453f817e 0x151e05f8d5c8a83))) (q (q (w 0x36822c7c0bf1399 0x2fc49145a5817e 0x19e605f8af48bef 0xf020d3c0bf034d) (w 0x2fc3a243c1817e 0x181e05f86068d07 0x32ba34ec0bf124d 0x2fc4d146a7817e)) (q (w 0x1ba605f8c228d57 0x642375c0bf1445 0x2fc5714191817e 0x1bc605f89e68ddb) (w 0x2c32030c0bf00c1 0x2fc0ef46f5817e 0xf9605f83e483bf 0x4ea388c0bf1489)))) (q (q (q (w 0x2fc102413b817e 0x101e05f8406840b 0x19422dbc0bf0b6d 0x2fc3314651817e) (w 0x17f605f85fc8cc7 0xc6a38cc0bf1319 0x2fc079431b817e 0xde05f803681e7)) (q (w 0x271220ec0bf0839 0x2fc32b471f817e 0x1cd605f8a068caf 0x19239dc0bf18d5) (w 0x2fc1e54065817e 0x1d1605f87568797 0x1292043c0bf010d 0x2fc25144a5817e))) (q (q (w 0x1d4605f8d4c8947 0xea22ec0bf08b9 0x2fc6ad403b817e 0x106e05f841a8eaf) (w 0x9523acc0bf1a85 0x2fc2044255817e 0x1d8605f8baa8813 0x1aa213ec0bf04f9)) (q (w 0x2fc36646a9817e 0xcde19b88d4817f 0x2e605c8e1504d1 0x1b3640980d91259) (w 0x1dc61ad835d147d 0x1dc2366c6cd0e99 0x136436b47718c56 0xd7431b89ee8daf))))))) (q (q (q (q (q (q (w 0x1dc441c463786b6 0x28c423a4771906a 0xe5e1cb83bb11ae 0x1b321b8c5ad06e1) (w 0x1dee31b87758282 0x1d341aa81530bfd 0x174412e86e50ff2 0x1dd428b86bf03ee)) (q (w 0xab43bd87df03ca 0x17fe31b87de86ab 0x145c35f85c70055 0x162408285ba8057) (w 0x17fa31bc3bb09e2 0xab43ba83550056 0xac33587a68057 0xae412835d06ae))) (q (q (w 0x20941ae83570cd5 0x20d430486cc86ab 0xae01587f905b2 0x24b2335c8b70f4d) (w 0x11c01546cd8c12 0x20a431688388057 0xa2400b40478056 0x754352825704b6)) (q (w 0x65c0fc8d8d0462 0x72c2aa85750326 0xbcc18280470af6 0x207c1ae835906ae) (w 0x20a42d682ad000a 0x1610a88250056 0x16b4002852d1549 0x19ac412802b1052)))) (q (q (q (w 0x209401588290b5a 0x1e9a002c35d06ae 0x16a4552402b86aa 0x188c16e8620808f) (w 0x20d415986cc83ab 0x75454e85550bc6 0xac1ad835d06ae 0x17fc002882d0b52)) (q (w 0x1641287750a2e 0xae00283a70f89 0x29da144c62f0d35 0x182c3b842b39686) (w 0x1600287c50056 0x2ec54b812102e9 0x3102015c1a5173a 0x5040884175865e))) (q (q (w 0x2474317891e85bb 0xd5608d811705e6 0xd5e09181e90c39 0xd6631183ef0c41) (w 0x2c1c1dd84631a59 0x1884311851706b7 0x18841ac8121123e 0x39421acc62b0bda)) (q (w 0x18c40cd85e10c12 0x19740f880e104d2 0x17b43b288930c46 0x10b40d3435d8c56) (w 0xe1c1dd83ef88ee 0x1f6c23c883b06ba 0x247c31086230c56 0x18ea1acc3590c56))))) (q (q (q (q (w 0x18841ac8121086e 0x441ab43598bda 0x17b4311862106b2 0xeec31043578c22) (w 0x175c20f43598c46 0x18ac32e876513fa 0x188c1ac84a886bb 0x3841c383ee86b3)) (q (w 0xd5c1ae871d0726 0x27dc0bb86110fb6 0xd640f4883b0c42 0x17b42998b4d0c56) (w 0xd5e3048e510c46 0x1be472682210ec9 0xdcc1c38651034e 0x18844fb817706ae))) (q (q (w 0x7a40e5862b1076 0x17b41ac81e504d2 0x18841dd865d0c46 0xeec26342218c46) (w 0x30621780c086af 0x1d2a1acc41316ed 0x59438386e3029a 0x1d3c31a870886bb)) (q (w 0x107e00c869887df 0x204440485f3109d 0x10be699880f0ffe 0x13bc28781570eb9) (w 0xc9c2dc44638be6 0x93c60784490696 0x13bc42c878d08c6 0x17cc48d842f1a66)))) (q (q (q (w 0x19844574327800a 0x246c2d9832709b2 0xc9c36a8898864f 0x226a193c91b1a66) (w 0x246c1938d330daa 0x135c26a8abc864f 0x83437c434b800a 0x37640a8814d10e2)) (q (w 0x20420a8c83b0eca 0x116a217c765029e 0xa043fa445b842a 0x118e4f18aa48503) (w 0x193a0dcc91b0371 0x246c15b44ef9236 0x143e20385b4856f 0x127435981c301f9))) (q (q (w 0x36cc22f41c3817a 0xf54598452d9142 0x1e44296812f052e 0x22844d081af1b66) (w 0x7fc48d85370e72 0x6be48d85370a5a 0xa5e40585d50401 0xf5648d8e5f12b9)) (q (w 0x145c1ea855f131d 0x16221eac121074e 0x4144c783bb0b76 0x4843f8826d1cbe) (w 0x257428b83d50faa 0xf5648d81211cbe 0x246c0908dcf12b9 0x21ac22e86f28a5b)))))) (q (q (q (q (q (w 0x1d7c712814b028e 0x75c656414b8e72 0x319c45086f30646 0x1ce409087f1020a) (w 0x22342d888b10cb2 0x263c05988d709a6 0x6408c814b0a5a 0x6cc0a08e6083af)) (q (w 0x134c0eb886b0122 0x52c296898f11ae 0x464059801907aa 0x75e00e8aa48297) (w 0x263a03ac07513b9 0x373c191c95d142e 0xc7445043d59236 0x10e40a583d48a5b))) (q (q (w 0x1334269858c87ab 0xec42c081fa8a6f 0x13441ea80190016 0x1556008814b0872) (w 0xec42aa86db03f5 0x10e41ea80190016 0x15821eac0110296 0x152c44645558d82)) (q (w 0x10941ea85990bc6 0x19643af84371092 0x23a44ae454b92ba 0x157c44a45619236) (w 0xf5405685170ac2 0x113403786668ac3 0x15d648d814b0032 0x1fc472f826d0a95)))) (q (q (q (w 0x246c2b087d507aa 0x19ea2a5c0b50aea 0x20c39d8561803a 0x52c00880190016) (w 0x20e48d854b016a 0x158425bc4b714cd 0x158648d80b5084a 0xeec69287791609)) (q (w 0x2d40a5801100ea 0x101c2b0875e80eb 0x10dc42484330032 0x20c03a87d50a96) (w 0x397c2a5867a80eb 0x20e48d83d500ea 0x1d404185171c25 0x1d61ea80110a96))) (q (q (w 0xf5431d891b0645 0x180a03ac14b00ea 0x182444f408385ae 0xc8e25586aa8297) (w 0x33f21eac2d70c25 0x377c552454b9236 0x15d66ef895c8ac3 0x7222b0c0750ac1)) (q (w 0xf945ac41c99236 0x53437986ed0822 0xd0c11d8c7487cb 0xf9440582d7095a) (w 0x22c400c87170446 0x1921f2c75f0ac2 0xf9428987610882 0xc8c28940658032))))) (q (q (q (q (w 0x267c2a6801e8647 0x7e44f884901aa 0x53409585470d4e 0x100400f43e59236) (w 0xf942918403095e 0x1d841918717029a 0x22c4032807d0de6 0x4ac3af80190ac2)) (q (w 0xe9c3ea401f9236 0xc8c3b0401f803e 0x4ae23c879280cb 0x227c67a80650e2d) (w 0x212400f80190c16 0x1d442d875f0c22 0x1f54351875e829b 0x216c00f8429029a))) (q (q (w 0xc8e24e884900ea 0xc8e19180190ec1 0x227a1f2c0190811 0x64450852b0a8e) (w 0xc8c38b814d0faa 0x53600f83e51092 0x21240a680d30a41 0x7c03a885b07ca)) (q (w 0x7e3af83230e2e 0x1ce442d82c11141 0x1d400f8db50c42 0x253c44a40d38ebe) (w 0x5361d6858b0ade 0x534224859d0295 0x138427e84bd0fe2 0x257439c885b1142)))) (q (q (q (w 0x1d400f8db50c42 0x246c06988490ebe 0x1d4310895d1162 0x15b40d740d39236) (w 0x53606983a68297 0x22520d7c0190a25 0x36cc4508659043e 0x36d442d814b1016)) (q (w 0x19640c0880b0ebe 0x6bc03a857509a6 0x18620a5c91b003e 0xe9c3ea829705ae) (w 0x246c40588b1131e 0x3c43d78268835f 0x2b43ea82d70686 0x246c4ae8ddb1b16))) (q (q (w 0x5343ea8223035e 0x52c712880b0e2e 0x34c00c80750ebe 0xa441a5401f803e) (w 0xe341ff80910f1e 0x52e3c985191516 0x21ec40588c102ae 0x6cc730889f0faa)) (q (w 0x1d7c03a885b1092 0x5041d3801f10d6 0x1d648d821c803f 0xae20a6c91b0ced) (w 0x246c1a741af9236 0x87e48d82ba843b 0x29d2111c91b0fc5 0x246c45742699236))))))))) (q (q (q (q (q (q (q (q (w 0xa5e002847c8523 0x250a15cc00506cd 0x1400342bb800a 0xb0648d8542800f) (w 0x258a191c91b15d9 0x14534434b9236 0xd9e48d899e869f 0x1b12025c91b0095)) (q (w 0x1468a43e5800a 0x100e48d87b88803 0x172a086c0050219 0x246c3394409800a) (w 0xe7e48d839e88fb 0x1862129c00504a5 0x246c2be44af9236 0xf8e48d83e289c3))) (q (q (w 0x3c228cc91b0c8d 0x246c4b740f19236 0x28e00280a28a57 0x14022a1c0050ad1) (w 0x246c32145019236 0x49648d81248ac3 0x371a2b4c91b11f1 0x140af456f800a)) (q (w 0x57e48d81c0800b 0x39a0e0c91b14a1 0x246c12f40e79236 0xdc648d837084bf) (w 0x1d7a2bac267056d 0x21ac2bec80b02ae 0x167658d81108b03 0x3ca2dac9bd17bd)))) (q (q (q (w 0x106c3a840f38c12 0x16e670188b08837 0xaf62d182bd108d 0x19222ddccd51549) (w 0xe9c30883bd0022 0x172c308816a8b97 0x211c39a815a8b97 0x16c55645d582c6)) (q (w 0x14342e5807f0012 0x175e03f83bd002a 0x178600a83bd0a19 0x178400480110525) (w 0x9f422a8b388bff 0x13b426581390a42 0x1441de80150a22 0x1d62028c5ff0bc2))) (q (q (w 0x564289853509d6 0x1dc00a85ff00a2 0x13ac0cf40518bc2 0xff20acc4ed0a6a) (w 0x5642658523085a 0xef400a80510bfe 0x2a92028c5e100ee 0x16bc0acc4590406)) (q (w 0x2bc3ad419f9326 0x28e4533819f0e8e 0x175c2e583bd0022 0x1a3c00a853500ee) (w 0x339c48240af8bc2 0xefc2db42038e8e 0x1dc101819f077f 0x1c400884e9087e))))) (q (q (q (q (w 0x172c2eb85af0bc2 0xefc575419f8d1e 0x10fc057839d033e 0x13a400a85350d3a) (w 0x2be008868f09d6 0x2b4450b8df70b75 0x175c2d783bd015e 0x1a3c34e85351466)) (q (w 0x109a057c3bd002a 0x145c2db819f99aa 0x175c2d783bd098e 0x56666a81588407) (w 0x10f42cc893b0121 0x142c0d38ae506f6 0x178403b801502b2 0x80c02b80af00a2))) (q (q (w 0x133c22884d3084a 0x16bc2e583bd09a2 0x112c55240518bae 0x175c2d78cd500a2) (w 0x2e40f64051815e 0x13441df85d700a2 0xef410180110c92 0x1de4b984b680a3)) (q (w 0x16c1de84a9192d 0x2a9202dc05100aa 0x5040b540af99be 0x33540288123015e) (w 0x1462eb85af00b6 0x16e2d7874519a9 0x5ec0288d25044d 0xaea057ca2900a2)))) (q (q (q (w 0x127452940b9800e 0x20420acc1510e3a 0x564444416b82ae 0x1bb443841598eca) (w 0x1d94408859f02ae 0x5640a8871d0726 0xfe423b41a79076 0x13cc1d283990d66)) (q (w 0x14843ac84ed0d56 0x51c0aa873f10e2 0x1c741c981a70df2 0x20ec0a0815902a2) (w 0x102c30241478eca 0x166c0f081ea82a3 0x14d42924155880a 0x176415b41598a42))) (q (q (w 0xe220d3c2d907fe 0x390455241e196f2 0x7b611d85e683d7 0x2a92101c07915cd) (w 0xb3c4df42279bd6 0x64215dc21d05f6 0xbee11b81a3037a 0xbec258863d0bf9)) (q (w 0x8dc005800917c2 0x69404088dd0c22 0x282c2bf88f485f7 0xbec305840f048e) (w 0x8e604081a50472 0x1fdc305870b0501 0x8da140c1110e0a 0xbee0d2808103da)))))) (q (q (q (q (q (w 0x2eec38e82e3114d 0x37c14082fb0c16 0x8dc11d823901ca 0x8c0d2808111ba) (w 0x8e4072800b0012 0x394478835c81cb 0x20411c80df0062 0x163c38b40e5874e)) (q (w 0xa2c0ab814f10d6 0x202c3af882f14de 0xb144d387f08473 0x117a140c7f10a5a) (w 0x2ba162c3210cda 0xe7669682fb8776 0x2da1dec5090b45 0x55c3a440b78876))) (q (q (w 0x5ac3b243bf8fba 0xbb4253810282d7 0xfc209809a8207 0x96c70485090b46) (w 0x142403e85a285db 0x36410f42ed85da 0x10ee128882e87f3 0x18ac552443f8b4e)) (q (w 0x1dac58c834088a3 0x16bc35d835f0396 0x16c4074817706c2 0x2a921a0c6bb0b5e) (w 0x134222ac17713b6 0x2a9400e8549060e 0xd841b184550176 0x24ca05dc34102ee)))) (q (q (q (w 0xfdc32988190d6a 0xfd403e83bd0b42 0x266c48f8a391242 0xd040bb836106be) (w 0x63c50a40bb8176 0x63e1368a8482ef 0x1f72134c31d04d1 0xa921a0c7ff022a)) (q (w 0x22ca1afc0e10072 0x46450b436396aa 0x115c5524119886e 0x115624e8604877b) (w 0xf222bc5a90721 0x271a01ec49f01c2 0x1a41b5800d070a 0xbba1c2c00f00d6))) (q (q (w 0x27430481bd0c22 0x38401c835f0202 0x116429285a288b3 0x4cc01e445986ee) (w 0xf600785270d56 0x40407d80c90709 0xf42d1803906be 0xf622c837701c2)) (q (w 0xf601e852502c5 0x1f9a099cac310cd 0x27e40a24377877e 0x8ec2d786110266) (w 0x25c04e807100f2 0x58c2d1803900d6 0xf4007849d0726 0x56c106835c807b))))) (q (q (q (q (w 0x3c01e847b00f3 0x12743558520807b 0x3c1ae85a3108e 0x56a1c2c03d074a) (w 0xe423d820d841a 0x1e21c2c00f070a 0x16d41a643a5801e 0x32429084ed0d56)) (q (w 0x38407d800f0016 0xd361c283a5093a 0x3ec1a6808d0a41 0xe94070849d054a) (w 0xb2046c3850016 0x6f438085af0316 0xfdc308860905de 0x324374810106be))) (q (q (w 0x11ec1c280e101f6 0x3c04685a302c6 0x27b4566402d807a 0x4cc2c18147064e) (w 0x18440a085330992 0x22cc220847901c2 0xe4c1f083790942 0xb424b86e90472)) (q (w 0x3c04685a308f6 0xb6016846b007a 0x4f201ec1b50705 0x293c08e855d0312) (w 0x2362d1816300ce 0x211a070c16b10e1 0x16ba07dc15b08ba 0x167c3b2411d941a)))) (q (q (q (w 0x1acc0e18044827b 0x11624e802d01ba 0x1ae400d81530ee5 0x4cc023857c8037) (w 0x51c22b886a828f 0x168c1bb84130266 0x6c00a8064828f 0x10441ae8847008a)) (q (w 0x168a0a3c02d028e 0x14920b5c35d0f46 0xbd42d74189828e 0x6d6308893c8317) (w 0x15aa0e1c07d0b5d 0x97403e85d1187a 0x16a42d882390b5e 0x4cc0a3816b154a))) (q (q (w 0x1aa410442a58312 0xa941b68041120e 0x5ac016818902c6 0x4740994041828e) (w 0x8e208ec041093a 0x9740a080e1162e 0x11e408e807d0132 0xdac03588b30266)) (q (w 0x5ac20f849f092e 0x10424e8163028e 0x11ec1f7820c8083 0x1060a3816b0082) (w 0x1e204cc2f1101d 0x27e42d7411d87de 0x25c11d825500e2 0x19c06380f5013a))))))) (q (q (q (q (q (q (w 0x1063048040812f 0x16ba07ac1cf0b5d 0x6f4080414784ba 0x50204ec03f013a) (w 0x4da020c0410bda 0x2fc20b5c0c7065e 0xcc431982090236 0x11ec020802d00d2)) (q (w 0x102034c5a302c6 0x9841464189861e 0x3044287855c839f 0xe4c45981cf0b02) (w 0x50420f84970942 0x11ec0348013007e 0x58c07083150b46 0x157433e83b8841b))) (q (q (w 0x22ca11cc5f31822 0x50411c82558c12 0x11ec01f81cf0b02 0x58c2d180690026) (w 0x38e0718b56839f 0x50411081cf01c1 0x40c2698362839f 0x11ec01f841f0d5a)) (q (w 0x25c09941038b46 0xdac0a28399013a 0x38407181030192 0x62418a820d039e) (w 0x168c0a080690026 0x11ec0b1811b02d6 0x1d9a04bc41f0082 0x2345aa855309b2)))) (q (q (q (w 0x16040a086150be6 0xdac04b804304aa 0x73c08180c912b2 0xc54070820d01c6) (w 0x50420f85a30312 0x46c0b580130022 0x1a4020847b02c6 0x157431181248023)) (q (w 0x440f181e90b5e 0x1baa008c1410082 0x5c01f80f9037a 0x37405e816b0272) (w 0xb40088209022e 0x168c0b1847b0082 0x302008c069083e 0xfc1b5801704f2))) (q (q (w 0x45c06e80bd1836 0x1ac10483930d52 0x107c034801100ce 0xb423d81630b46) (w 0x4e22a80118082 0x149201fc72b0e9d 0x4c423801b008a 0x474008802d093a)) (q (w 0x3bc03c40138022 0x6e00980150022 0x4400d87a30115 0x211a016c0110822) (w 0x22c24e802d0ec2 0x4c00a80110036 0x119c1c683fa8023 0x4e272840104a6))))) (q (q (q (q (w 0x16ba00dc2570b5d 0x6e4438402d83b6 0x10e5f185ae8083 0x2a92022cd790b31) (w 0x15341b3406792ae 0x1ae25785ae80d3 0x119203cc4af0e91 0x1584048408b834e)) (q (w 0x25e07885ae811b 0x1b5a04ec7230fc9 0x86414740c18852 0x27604e87e681bb) (w 0x16ba071c7a10b5d 0x230c42840ef9806 0x1361a4804c81e3 0x5d2045c0d90115))) (q (q (w 0x2ec2c440f9822e 0x1d7a081c01906c2 0x2a9208dc75b008e 0x16b444c411d86ea) (w 0x95c0c241399122 0x2eec0268d3e82d7 0x71439241759ab2 0x61618e88cf134e)) (q (w 0x1e63a78b6500f1 0x62651084db0975 0x69e433804710d5 0x1f4a0a5c2d90295) (w 0x6f62bd85e71036 0x7163a5831d0b89 0x1c320e7c2350b5d 0x2064151814f0dea)))) (q (q (q (w 0x11cc10e41db8ffe 0x217c280870c841b 0x76e0ed8552846b 0x8e618e81c90f95) (w 0xeb41fb8dab07d9 0x956214867107f6 0x120413682d908d9 0x9543e642579276)) (q (w 0x1e3a12ac2571b4a 0x9863f382579c72 0x6143ed826d1b51 0x20420c2c11504aa) (w 0x4440c287c3057e 0x9560e08704830b 0x113c438814b0fb5 0x1c720a5c8a7110e))) (q (q (w 0xb640e0820d0dea 0x1952146c8a70fb6 0xa3e2f9831d0cfa 0xe72129c68104a5) (w 0x7243ed42a38d92 0x120426982a2854b 0xafe2c681108547 0x24a177c4730391)) (q (w 0x359415e40398072 0xf342c882528127 0x1f6a129c96108be 0x22e24082690116) (w 0xd72178c8151549 0x109a17ac06516b2 0x263c213430f9c8e 0xc74282885e864f)))))) (q (q (q (q (q (w 0x117a198c7f5114e 0x8ec69580af09a6 0xd261dd831d1776 0x2eec1a4804d0fb1) (w 0xeec2c1858b1a7e 0x229c2d885af0662 0x145c44188910fea 0x2582198c56d0bda)) (q (w 0x123c24485b30812 0x184416384d91b0a 0x95e2f987e904ae 0x17c69685c71a55) (w 0x4640db876e869b 0x13d4088435f80a2 0x12d4526872686c3 0xd341b081b706be))) (q (q (w 0x95c3f283bb0b06 0x1fb42f985b10b5e 0x15b42f685170fee 0x2b4a12bc25f0662) (w 0x31c2698405062a 0x320438e873f0916 0x33d4548819115c2 0xcec11d825b0852)) (q (w 0x204088844f0406 0x12440048dcd1a56 0x21842f6805f0c22 0x72c325435f9bf2) (w 0xd863c583ad0b12 0x1be403e83591295 0xae40be81ab049a 0x13541a78417091e)))) (q (q (q (w 0x33ec11d836109ae 0xb644d383170632 0x16bc1af81850fb6 0x37e4443879d0b62) (w 0x17b428b88611126 0x61612b825f0662 0x80c063829d15a5 0x6ec19d81a3059a)) (q (w 0x16c406f85af0922 0x8d4167872f09a6 0x9a43498b5510ae 0x373430881111b86) (w 0xc7402f80090016 0x241b482388013 0x95c12f8331030a 0x285c23986748013))) (q (q (w 0x6dc05d84370232 0x14416c808b0222 0x1f6c65e82588117 0x16242c5834d0116) (w 0x2402d83bb0b06 0x17b428b833104ae 0x8b415d400984be 0x19fc1d6858907ea)) (q (w 0x248406d80bd0152 0x2cec5dd823b1a56 0xb8c38781b50222 0x266418e8517059e) (w 0x16bc13f87cd1ae6 0x219c2d8885101e2 0x1f9c437887104be 0x21c469f85ed0012))))) (q (q (q (q (w 0x24f2045c0090fce 0x160c2c58d3f0692 0x16c42d7808b0776 0x243f3886710e2) (w 0x262f6851704be 0x122424785430869 0x2a0c2ac85f3159a 0x1fd43f887f70fda)) (q (w 0x22e2f687e90eda 0x224c45085a904bd 0x37e7338aa48153 0x303c42b8acd10b5) (w 0x216c0ba87ca81e3 0x444308836910a6 0x17cc18e80f10902 0x1444cd40df81be))) (q (q (w 0x37c552855f06b6 0x17b428b808b0152 0x240d380090ada 0x390421340098bda) (w 0x4e4213408b8012 0x6342d740a98012 0x2a94078ccd501bf 0x5d65b28b088233)) (q (w 0x22c0548119154a 0x474004830f0bda 0x25da004c5ed0012 0x28c42b38c6f0c22) (w 0x8ec0ee8d6b0b9e 0x14ac2f3811108f2 0x1bd438e82e30382 0x22e207883b0b66)))) (q (q (q (w 0x41c09780630259 0x166c205892509a6 0x53411d82490b9e 0xb8438e813b0df2) (w 0x221c2b682df05c6 0x1fdc39f840f1076 0x16bc0458473043a 0x229c4498aa50b62)) (q (w 0x2a92031c1eb0012 0x18e2f680631376 0x8ec120408b88a2 0xbea054c8371776) (w 0x2a4031411989da 0x35aa054c0090fea 0x1c2c2f3823b0db2 0x28745b4412d8be6))) (q (q (w 0x13a434e88fb0e86 0xe7453385890452 0x4be20783bb1856 0xb3c0978b030fc9) (w 0x1f8437a87270a2e 0x4b437a8473043a 0x1f843f685b10b5e 0x18c054808b0012)) (q (w 0x4be315828e825b 0x2cc40b881730bbd 0x11bc24d83d103fe 0x15b42d9862b1776) (w 0x18c096831d0be6 0x5c605482e105be 0x9a20b9c2510de9 0x18c054812d02e2)))))))) (q (q (q (q (q (q (q (w 0x18ac7238aa4825b 0x5c4207812e82e3 0x18c004812d0152 0x2244270889e8153) (w 0xa5c281412d8c56 0xb842c9859502fa 0x10d4479834b058e 0x2a0c3f88acd0ab2)) (q (w 0x18ac3f4876d0fda 0x4ec33241718be6 0x34c2d487131776 0x2bf4072820f1336) (w 0x22c409682d905c6 0x22c134898f12ca 0x18c054812d02e2 0x18e11380098012))) (q (q (w 0x2a92045c0091021 0x166408840a99372 0x2de451887c306f6 0x10940ec86790592) (w 0x285c39d83bb0e52 0x1fec0828341020e 0x18c52089b90fba 0xb6c0b7412d8012)) (q (w 0xbfc2978435009e 0xc7c19085df0a8a 0x18443e1826d11ee 0x1f744018dc30222) (w 0x16c42d685f31bd6 0x12643e1404f900e 0x16242c181cb069a 0x4b402787ff0776)))) (q (q (q (w 0x22c6f587dd0a2e 0x16bc52089b9101e 0x2440380630b62 0x34e408c8728809f) (w 0x41e3ee8341020e 0x37ac2ee84290a05 0x24045880f0be6 0xb141e483e4825b)) (q (w 0xe2c24684490f16 0x24940ee870709a6 0x106439484790dea 0x103c2f987fb09fa) (w 0x37ac3ee812d0a8a 0x16a42d6880f0116 0x13c4008107100e 0x2403189b91482))) (q (q (w 0x1c1c0b98728825b 0x4b43e1818f119e 0x2004045880f0fba 0x2403189b9009e) (w 0x16242398d488117 0x1ffc69c83bb0232 0x13c40081070116 0x37ac03189b91482)) (q (w 0x2628b80090fba 0xafa027c22f10cd 0x240a040638282 0x41e00483a68117) (w 0x4b610e82f7056d 0xb720b7c2a30b19 0x1f6c16c812d01b2 0x2a9408387f7114e))))) (q (q (q (q (w 0x103c12a412d8012 0x34ac2d741718dea 0x2e9431f824682fb 0x14e42374185881e) (w 0x19040e4418d8a76 0x1f9c71c8aa51b0a 0x1bd44ca418f8fea 0x19040cb81310bd6)) (q (w 0x8741a184730652 0x63c06c8a8b154a 0x1f04163808b0222 0x4b43f087f50fda) (w 0x41e09685ab020e 0x504088817104c1 0xe9c16387e1041a 0x41c3fb87f51506))) (q (q (w 0x5bc088412d8012 0x46417741718282 0x1f940b887e71a72 0x391c1d387c1025a) (w 0x41c00487f51506 0x5040a58110825b 0xb720b8c3a710c2 0xe9c0b88955051a)) (q (w 0x224c41d85a91142 0x21c20b8c009020e 0x414269869d0146 0xd5c2f78a310e7e) (w 0x20ec3ce8887072e 0x11cc152418f8776 0x21c469c8119074e 0x22840c7811102de)))) (q (q (q (w 0x5c44498e410b52 0x4b40838009114e 0xf14598845e82e3 0xb541688bbb03e6) (w 0x34fc56484950f16 0x21bc11583a70fb2 0x1964004879910be 0x4b40b8831d020e)) (q (w 0x8620c7c56d0b66 0x24f469f41978b62 0xdd407881748347 0x12043c7823882eb) (w 0x240c783a70346 0x22c088812d02e2 0x63e0e48b088117 0x22c09c837501e2))) (q (q (w 0x4b40b8831d020e 0x32e402486f68117 0x1c6c0b9813b0e7a 0x217c3ec81150402) (w 0x9440cb831d0cb2 0x301429e810a8093 0xb640b989250e4a 0x103c32c82950e3e)) (q (w 0x1240a082391a7e 0x242b683a702aa 0x22c083812d02e2 0x6341398bba8093) (w 0xb7c04f8ab5195a 0x34fc6dc82e105b2 0x61408a807f0102 0x22c02481391c96)))))) (q (q (q (q (q (w 0x16bc18e86590012 0x41c0968171032e 0xe9c5b28afc8093 0x399c03fc12d02e2) (w 0x12600481070092 0x1cec21c80810da5 0x22e0288837142e 0xe5c39e8e0d0145)) (q (w 0x41441b87991106 0x117c3408012813f 0x161c5dd858b03e6 0x32b416a82d10396) (w 0x27c08880d9043a 0x22c08283a70fb2 0x21bc2d883bb0b5e 0x220c3cc88910272))) (q (q (w 0x24f2045c31d0cb2 0x5040888d3f02de 0x5c4024808b074e 0x5d40048107025a) (w 0x4b40b881070116 0x35aa045c0090092 0x28e40a08bb11a6e 0x5c409683bb1a72)) (q (w 0x12604580090092 0x12409c83a7031d 0x5c418e81070012 0x2403f4049825a) (w 0x12608380491cce 0x124408407f8ad2 0x1ffc26c80628117 0x13e40b9870680c7)))) (q (q (q (w 0xdec1b7892501aa 0x103c0f0838916ce 0x1e4c0348706813f 0x134c49284790816) (w 0x1f0c04f83ad097a 0x1fc0a083a70222 0x22c031880102aa 0x1ffc403880f0ff6)) (q (w 0x240248cc30682 0x18e0248cc30152 0x1ffc0318a410b7d 0x74a031c0490fba) (w 0x1fec1dd80870282 0x8c23040698006 0x17bc69288d70222 0x1a42858407172e))) (q (q (w 0xeec4d58c2b06f6 0x2400187fb00a2 0x24aa011c0630092 0x8c0018c2b00d2) (w 0x2603180490012 0x1240048a4105e1 0x2ba40e8872c8013 0x974209807d0136)) (q (w 0x8e2d88dad0b5e 0x4cc23d85a304be 0x12600481570022 0x9ac413813b143d) (w 0x104412e873280c7 0x1a621d835d0e2e 0x1b3a03fc13b0579 0x34c14580878796))))) (q (q (q (q (w 0x16bc034807f0b72 0x18c2d485b10876 0x53c008804904be 0xf455240498012) (w 0x11ec2d180230012 0x240ab80110266 0xa2c00f80868047 0x16bc03481730b72)) (q (w 0x2a9403185a90b62 0x1240c080231232 0x7e004814f0022 0x3ea011c0390411) (w 0x55c3454039807e 0x276201ec009154a 0x5dc0c086e10b1e 0x53c552801f007a))) (q (q (w 0x16ba01ec00902a6 0xdd42d884131a3e 0xfe09985a31b5a 0x22c44c78c670515) (w 0x13b403180930b52 0x7c01e803f0072 0x8cc00fc00902ae 0x26c27d88008073)) (q (w 0x1f412e8ae70e66 0x16c415e84130b5e 0x203c40380391372 0x26004801f0ff6) (w 0x7e16a824f0bcd 0x1f6a01cc4e70929 0xf63e687cb0182 0x2ab201fc4a302b1)))) (q (q (q (w 0x10aa024c3f51656 0x18e2f185df088a 0x59a034cb091549 0x1da03ec41300fa) (w 0x285c267842509a6 0x28343e840778776 0x22e0b787d8810f 0xfe0a08c5f007d)) (q (w 0xd9400780150205 0x26e6fb82068127 0x27e61784e10ec9 0x1d6a051ce331a9d) (w 0x29642fd4047808e 0x34e20d8751094a 0x1c6428f856311a1 0x16ba06ac40f076e))) (q (q (w 0x6942d740f183ca 0x20604085ae81f7 0x16ba081c1a10b5d 0x8dc2d741078462) (w 0x45612d85ae8217 0x22c2096c1e30b5d 0x8b42d74153842a 0x56611485ae82ab)) (q (w 0x16ba0b8ca050b5d 0x304c2d74173980e 0x5de46e85ae82eb 0x16ba0c6c53f0b5d) (w 0x23ac2d7418f981a 0x68664785ae832f 0x16ba0d1cbc90b5d 0x36642d741a59b1a))))))) (q (q (q (q (w 0x6d672a85ae834f 0x16ba0dbc2150e89 0x1ec42d741bb9bda 0x76610a8c7883a3) (w 0x16ba0eecb3b0b5d 0x181c2d741e1952e 0x79610a89dc83c7 0x16ba0f5c21504c5)) (q (w 0x6442d741f3936e 0x7fe22685ae8323 0x16ba030c0610b5d 0x1afc2d7420195d2) (w 0x79e0f385ae8407 0x16ba104c4710b5d 0xd142d7420d8cc6 0x86617385ae841f))) (q (q (w 0x16ba113c6570b5d 0xc142d7422995ce 0x8b62bb85ae8457 0x16ba117cd7d0b5d) (w 0x7dc2d741f183e2 0x17602e85ae83ef 0x16ba0b3c1670b5d 0x1ea42d74231865a)) (q (w 0x5ae0b585ae8467 0x16ba11ac66f0b5d 0xac2d741d583aa 0x4d609a85ae8057) (w 0x16a11bc5d50b5d 0x1e42d7405b842a 0x39607285ae80f3 0x16ba10ac2ed0b5d)))) (q (q (w 0x1242d7407d80fa 0x8e60088afa8093 0x6a2034cdfb00d1 0x70c0a382290402) (w 0x104c55285b1042a 0xc8c37e81c50b46 0x30bc3ad87630eaa 0x1d2c3a48765063a)) (q (w 0x1d6c04f80090ebe 0x1d9204fc009055a 0x243a5874916ca 0x1bd40a38164838b) (w 0x11c3af82370482 0x714617874b0e9e 0x23c009013e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1058466318552809536),(2,14315123814493904920648),(3,1751918947952836614),(4,16644522015),(6,98967590600839),(8,1761313),(9,1010196854678518976518289621014),(11,98967590600851),(13,132503030833198),(14,15704932475),(15,508942495712092192),(17,4543787177451192110939753589850145),(20,1728663),(21,71032730817071915744944174),(22,102815948431406),(26,123157584338977),(27,72846451646454874437771458),(28,4612122911573855690781),(29,74962293200720957376315560),(30,554663030772152165064969207839),(31,1058469622188621938),(32,123152685072475),(33,842268248410013742),(34,2474738731406031344628186470563871),(35,1116994970289889326),(36,909827191696637998),(37,737845512785097024938428432422),(38,20273059675297900876215268911184486446),(39,8892204397937249452056),(40,1794187),(41,111611974123661),(43,14362787926),(45,1017933924792131631),(46,1116995523334570030),(47,100614307520609),(48,6973711529760827613230),(49,836884343037607851222110715922),(50,123708078530713),(51,14630633502),(52,128655344189494),(53,71031550081268931524673568),(55,1053948977983152251),(58,216198623455920142),(59,581898012834786701848747442207),(60,4766675778440368267000262399623198),(62,1085467577566765102),(63,8892344060107058061343),(64,9597673518),(65,4243043903368260214809),(67,100063745851439),(68,5239312214481717952534),(69,614089291957944588563097501728),(70,309522188754847181956343857184),(71,63173790476715710720688274),(72,53332488683552),(73,1925315),(74,128658498601161),(75,8670811923511693918240),(76,136349643374625),(77,16108044474),(78,554663030919726118206280515606),(80,8892384605702140387536),(81,539789009736914294415229935671),(83,842266599142613106),(84,16107126848),(85,129207314342035),(86,1499259),(87,1058466873409618054),(88,15704383518),(91,4422102624257213091369524367876211),(92,247613398103517339262421909510),(93,94018043199622),(95,977393282345558131),(96,37783175050993312379396127),(97,66497856869814173953056908),(102,4169256924873861881881),(103,68010158000122907034435726),(105,1121528813467484190),(106,9187564044875514732738),(110,8043239819037444005920),(111,8633913996640195977262),(112,15033401377),(113,1121528812326428718),(114,1058469619772219438),(115,9150666024529219026974),(116,1499246),(117,98968060395688),(118,131957100593267),(119,1058470170803527726),(120,129205167022126),(121,1121525514932789442),(122,6641625083390586109985),(123,70730314890238766813348034),(124,102816485187731),(125,100616522227758),(129,92919940833326),(131,96768433111086),(133,96768164479022),(134,14351832620417824284678),(136,14362820694),(138,132503030800430),(140,1058469622188318854),(141,16107126814),(142,128657893834848),(146,8188157999),(148,9150666024535728586782),(149,977328952593276959),(150,102815813951534),(151,596749967690404270427043487776),(152,20439334824658866588895419905951989782),(153,15033221153),(154,1085495067505139758),(156,136355146301551),(157,123708078497937),(158,10469998625),(160,1761394),(161,7489927596308710514775),(162,12214255649),(163,132503030603822),(165,337597330710339236236772941892486374359071),(166,35738154827808),(168,1013422079364767889),(169,16107036719),(170,94019452526638),(172,97318255845422),(173,10470228001),(174,119309226369078),(175,33248670020594948546748430),(176,123155772473377),(177,15033663521),(178,83572547919905),(179,8892267492317867393070),(180,117660295028871),(181,1085470326748717102),(182,10847144907794660253702),(183,8670956069488847151136),(184,93469830922286),(185,72846340763301507893608494),(186,1085496717980573742),(187,1058448727910498350),(188,873796743799586950),(189,124804368777350),(190,100617126207534),(191,873791246241448070),(192,1277985),(193,873797843311214726),(194,1117025214444347534),(196,4543799549295909146484482131836959),(197,132502560841774),(198,810744701494034478),(199,96767157788718),(200,810742502202130478),(203,111062486671406),(206,15704957051),(207,15704416303),(208,114359343833134),(209,66195846802871445372493870),(210,93469629538350),(211,842268247806033966),(212,100066833784966),(214,128655075270710),(215,30790016876566),(217,2039922),(218,8707921663066107158574),(219,1058470171944370223),(220,8389509211),(221,1085468126920122414),(222,337598991596148303028215631417161537634336),(223,66528306159680),(224,72845455022299458979495961),(225,9731956782),(228,544971293066715168),(230,129207784620171),(231,96768432914478),(232,58639839069354975732744238),(233,117661301325958),(234,1017916328378261550),(235,15704932462),(236,467997858884264295008499187759),(237,1085487363003785247),(238,129206978699310),(239,8670956112926066827421),(240,581900129672843482721797849134),(241,6936818037214422122542),(242,8633918497493259206703),(243,129207784005678),(245,797231153564221487),(246,97311141593120),(247,132506923409578),(248,1058448726903808046),(249,1049438780548005934),(251,8892398124745010528302),(253,68312389427989571186147442),(254,563003285641371677),(255,1058448728715903022),(257,1062978719843835950),(258,98967926169768),(259,16108044410),(260,986391134677852206),(262,72844680538322124657705006),(263,96768365748270),(265,8892389092256384262289),(267,8855495607955443761286),(268,7158142938402234974254),(270,35738154893344),(271,30239925518358),(272,14429413491),(273,68727195156545),(274,4058495388490882342926),(275,1085466478256726062),(277,102816552149038),(278,1080993118353317934),(279,96768164421678),(280,8670987648569288564782),(281,7158178967747667476526),(282,9187564030580252352558),(284,704545),(291,132506252296334),(293,128653062004760),(296,16175079619),(297,11419342032762259776208434668396253442521178587168),(306,4612235521360850067547),(311,16710942806),(312,579403091104753956402271838273),(314,16108044471),(315,8634058103033588433031),(317,102816485367922),(318,136904298741917),(320,594277112176858300195715604511),(321,102816350888050),(322,819754100241612915),(323,12281765935),(324,68726859456559),(328,68727597850734),(329,1008886590477484065),(330,136351656902713),(332,136353804632179),(333,102816753819818),(336,134702725243050),(345,581890458303198084178522620038),(346,37783433413509930248003671),(347,30790016974870),(350,132500815093791),(352,7718420571),(353,1116992772810154000),(357,914293952449568855),(361,8053899350),(370,4169432588351288385583),(372,65288746528713412862705809),(378,1013430875457822753),(380,549472143847866410),(382,851216066922414111),(388,136905037275306),(397,9187564032779477336240),(402,130307833036989),(403,16108044403),(410,1085491220087111710),(411,9150670556725410922668),(412,8855139752660340957216),(414,842258351462817825),(415,4611978784842115702810),(417,252231818252902422),(419,596758736424455115553405272269),(424,136354072584312),(425,128107064934568),(426,842259452384034939),(429,1080993118353580167),(430,10201727009),(437,116561924391106),(440,8389484647),(442,128657893744736),(447,194620672491619),(452,117661704470728),(456,8188182587),(463,9150404799259365212192),(464,1085495067035623600),(465,4612194960922563051549),(467,1499250),(468,134704470073458),(469,100063813460022),(471,1099002567986659442),(472,7158178972145177116786),(478,119856968876056),(480,1058466322378703002),(481,1053962173263995018),(483,7489927596308643373082),(487,436899197002965021),(489,15235178610),(490,292764215503167505),(491,13758939278),(494,130307833176236),(495,136355616891085),(497,64683139709080702739415072),(508,391843407506751519),(510,123709286916290),(511,66528238829624),(513,67078330368097),(517,1013429226861772953),(522,9187577554574280925337),(526,1121520015293784209),(531,15704416366),(535,8321769497),(536,120410819158130),(538,66528238960696),(540,120410684416114),(542,9187564044874642194626),(543,123708145262699),(545,14161436786),(547,1053942376081154102),(549,128657893843040),(553,134705946779861),(557,16107126831),(559,563017030879117372),(561,16711630958),(563,48384350666774),(564,47834259308566),(567,563017031416119356),(569,12483526717),(570,995415927595483293),(573,15033630753),(574,67078330368065),(578,136355146326136),(593,1058466323519602882),(595,1121515617918664857),(598,292764765326147615),(601,9150598488137800417432),(602,542278794823679445675146977338),(604,549489738181656650),(605,549489738181656602),(607,119861129666661),(608,3800421123141765816351),(609,9003029042994028437618),(624,68727664943207),(625,15705260142),(631,14630674542),(632,986403230916870298),(635,123160135155913),(639,74962034905763282190729368),(642,37783175050993310567456799),(643,4464621029226963460152),(645,132505379938498),(646,986399382088925326),(650,131956025974874),(651,1859699),(652,292766964282294289),(653,15704973422),(663,563003285842771994),(664,74962403881174953736159346),(666,1013431426891784386),(667,66196436950032774905651232),(672,842273747646120104),(675,1121520017106026653),(677,4464575984431777832985),(679,1053965466361667615),(681,123159932780577),(682,15053047625036465766440),(685,986399381619105906),(686,128657893703713),(693,136355079848104),(695,2535548817784198423395765091368994),(696,292764215570333721),(698,98410049232918),(700,9150593986730081837088),(702,131948912320545),(710,544988887400505376),(715,56826413437437135541125235),(716,391858252256043039),(718,963874235381686358),(721,15033565217),(722,8043622688235273388188),(733,15704473647),(734,1008889886260535383),(736,16711598166),(754,292764215100571665),(755,35737886392352),(756,292764765259030545),(762,117659959230487),(763,98967590625448),(764,508942496047685664),(766,8670983142221620035719),(774,842273747041992818),(775,292764215570325529),(779,292764215704543257),(781,1053906092197150770),(782,6899902032168378056819),(783,70730425106775265866678310),(784,14630740083),(785,15704481907),(792,83571139043352),(795,581900130853552222317213868082),(796,136351656124446),(802,9150670556726954655944),(804,8080637785666051260531),(806,1085489020795371696),(813,9150593984531058524192),(815,132505983885488),(820,1053965465825337440),(832,15089887040847405711394),(833,1013430327245988043),(834,14315123789751604543522),(835,3651259630811307626136686509613087),(836,702640713552486431),(838,544988887064903712),(840,3186983),(842,1080943082922696719),(843,508942495175229478),(845,8188182575),(846,1013431426891710658),(847,981884782579671079),(848,517964540790104138),(855,79171682795567),(859,3187027),(860,80273610948638),(861,80273610948710),(865,121510061416480),(867,100062940848182),(869,119858982248502),(872,4612231017210728603704),(873,1116972981198831736),(877,1917155),(878,114362699333767),(883,129207314210897),(888,8080516178031825715357),(890,1085491218274820249),(895,990912328974688403),(904,1013428127618662594),(912,1053922586415644795),(920,75264524574524632911257745),(921,1085491219214647472),(923,14630740032),(925,1058466321975689358),(928,819734300173066256),(936,1121528813467697346),(939,1121520016233693378),(944,123709555228829),(948,9150670556727625777350),(949,819735405792378934),(955,2040035),(962,1103448986633388082),(967,563003285842886688),(975,98967590600828),(978,1022419930287661190),(981,132504641216647),(996,544999333096513592),(1035,914299450007707730),(1037,1117021357562339383),(1057,3800281511003024515097),(1059,10470162465),(1108,131951059410991),(1109,391843957598109727),(1113,136354475212833),(1117,1117015863091576921),(1126,1121499673859096746),(1128,1085496168627806416),(1129,4464404830053416165406),(1130,9150670556724806910120),(1133,981904030141407378),(1144,123708346867854),(1151,136904298406033),(1156,16175079640),(1162,4501523518525920698394),(1166,707150362641645626),(1168,1008886590141939808),(1170,132506252443864),(1179,963870386218524806),(1182,1117015865104793657),(1186,98967590600734),(1195,14630739998),(1199,596757829398017483857330716848),(1200,53332488618016),(1203,562999986703556637),(1205,981847947531182163),(1209,114905475416096),(1217,129207784661162),(1218,129207784136843),(1219,16107036702),(1221,4058499894839288782862),(1223,16108044399),(1228,123159933321309),(1234,4442229025608296464807049447227434),(1236,1121528814071316649),(1237,129207314727054),(1241,118211459793031),(1244,16107036736),(1255,100062403944471),(1256,130307833036972),(1257,1085496168627437740),(1259,102816753819802),(1265,16711630971),(1274,4612235521360111607837),(1279,517946396499173398),(1280,990912328639144083),(1285,132504641192071),(1286,8188125231),(1293,8855288433028480860304),(1295,83569729347617),(1301,8633630217082751082527),(1308,132506252296390),(1312,15704383552),(1318,37783433413509929845137437),(1322,1117016417008984216),(1325,129206979264717),(1326,14630740070),(1327,684577383084515352),(1328,981868287690743863),(1331,129207314809030),(1349,391843957598208031),(1351,1053962172860842122),(1356,4464503914743111925791),(1362,999534),(1363,517972787932512298),(1365,132506990280849),(1367,102816485294234),(1368,13557096529),(1370,37783433278374451018612767),(1371,13960298631),(1376,1085496168627699915),(1377,6845898785),(1384,986403780672577675),(1387,562982392370028573),(1388,15101239504),(1389,1058469622188777682),(1394,120410886242509),(1399,819754099772031030),(1400,123617277192009961460531234),(1406,131953610055734),(1410,1080993118353596618),(1412,128655075172406),(1415,120411087610010),(1423,4381495706021261461097490666356870),(1448,132506923581645),(1458,4612230989720387510304),(1459,119311374614730),(1460,1049453075944235176),(1463,1121523865061097589),(1464,819735406262214710),(1465,65289890366482862352572564),(1466,103366643761299),(1471,873796744135131270),(1476,1085490669525139472),(1481,11031603344631304355874),(1489,1008906378531954727),(1496,128107467563142),(1498,129207784546474),(1499,981838050986819616),(1501,562985691509030944),(1502,1085496717980688557),(1506,837768498281513018),(1514,98967590600768),(1516,986399381686542483),(1517,1058466323318309064),(1523,67077927485475),(1538,121510666248348),(1540,4464621033075656900646),(1549,7969898747490334834833),(1554,990912328639144093),(1555,119853277749278),(1557,129207314808974),(1559,12483256350),(1560,1117015867252736089),(1562,8634085116382599127127),(1578,517963990832963606),(1581,4501523517975896342554),(1583,123709756719309),(1598,70730204191751675279655046),(1608,129207314751630),(1612,67707889642668919767105558),(1618,981870491076845706),(1642,15704383535),(1653,1008905284121591904),(1656,98967590600806),(1659,1116992771199459367),(1660,132506721845393),(1661,544971292731113504),(1664,7932973744041330139274),(1686,129207314808967),(1689,15705260155),(1695,562985691509096480),(1699,4501523500931586908202),(1701,128657222656086),(1717,132506722246832),(1725,842272098311438490),(1728,4464621008333423632416),(1730,544999333096521784),(1739,136905372278929),(1746,4243161012903638130719),(1750,131956428628064),(1756,1053922586415644783),(1757,292766414593589278),(1759,1468229559589068806),(1770,8264983604474263158880),(1775,131956026073200),(1776,851283145185796126),(1787,15704998011),(1790,15704481822),(1797,4464621008332886638617),(1798,1116978477548707933),(1802,7449468958),(1814,117655999504470),(1815,7896044216647773003834),(1818,7158178974346951868550),(1824,15704490095),(1827,128655343607866),(1828,128653330341916),(1829,128657491091546),(1837,770182610516664370)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d6c0238c2f1419 0x128c27c40478012 0x24242918ad907be 0x243b1409f881e) (w 0x278c0544047808e 0x118c02340a9808e 0x8060d98046838b 0x11c4f184e10fed)) (q (w 0x2ba10ac7f10fda 0x2be1dd835b160a 0x224a114c2c10aa5 0x278c14085a9156a) (w 0x8de28a826d008e 0x261a120c0d90b81 0x278c0578aa5046e 0x85405480470a2e))) (q (q (w 0x8562a382f48153 0x173a054c0a90401 0x166c20283b5036a 0x8de3048046836b) (w 0x171c4b081970969 0x5641d0424d87ee 0x299c6158bdb16d2 0x260c2c1824d01c6)) (q (w 0x11c05487f70776 0xfdc1658388849b 0x1b4154813e849f 0x158c11a84f7082a) (w 0x38c5e2824f018e 0x12ec082896107ee 0x10a423c8e2f0312 0x9343f2809d09b2)))) (q (q (q (w 0x1fdc3f389e302ea 0x11c05481b50a2e 0x7143f685b103ba 0x8dc156805701b2) (w 0x18dc5ed409d8e92 0x31e02389e306de 0x31c1b582310635 0x6d404e826d0a2e)) (q (w 0x2a40498237008e 0x21842148044818f 0x11613687651126 0x30640080c10ffd) (w 0xc242e7815907e5 0x117c4b0858b07ee 0x11bc0fb8b6e82eb 0x351c0e581f90b0a))) (q (q (w 0x2dcc0ba80130d02 0x1cbc38680c9094e 0x145c3bf885310a2 0x2b5c1b78093036a) (w 0xb3c041831d04da 0x3644ff82d105aa 0x30455a82ad00ae 0x20e156805704da)) (q (w 0x396c064c8170b11 0x309c3a9831d0852 0x145c041874b0eaa 0x20e156805704da) (w 0x8ec5dd80c10e95 0x31c02280830636 0x2740e289e30126 0x15c02380a9036a))))) (q (q (q (q (w 0x201a022c2ad046e 0x1142d8805b01ba 0x11628b81c5013a 0x16e2c185c7032d) (w 0x11602380450365 0x168c03ec14700f9 0x4cc2d882288107 0x2a40418517036e)) (q (w 0x11c0d98045055a 0x9440da8756808b 0x2a4022809d881e 0x16c411140c1808e) (w 0x31e3f687dd0fee 0x31c55285b10145 0x145c0db827d08e6 0x114060825113c6))) (q (q (w 0x11c0d980470152 0x11e0268bba808b 0x141a026c3bb0c91 0x1d543ad88b30c72) (w 0x26a051c75f0472 0x10fc415409b808a 0x203c0df861a8153 0x39045b281388183)) (q (w 0x31e0228e471482 0x391c5208d3f1c81 0x21dc02340dd808a 0x15cc17c404799aa) (w 0x94c233417584da 0x8428280630026 0x1a4435b816d0002 0x2eea000c6850d02)))) (q (q (q (w 0xac400040138492 0x43419f400184da 0x1a14000821f01ae 0x21cc37781750026) (w 0x335402385ad0f12 0xb54168826d063a 0x391c03e80dd0162 0x39041ba8a4119aa)) (q (w 0x37dc04d82ad038a 0x16b45614001808a 0x42ae81c506ea 0x1d3c0694001808a) (w 0x392c55a80b08027 0x39046fb80c701aa 0x391c1368a410152 0x26c0008045038a))) (q (q (w 0x415e80b08003 0xab40e28cd500fa 0x10f2000c09b008a 0x1cca010c50b15ca) (w 0x802022c421028e 0x2bc42aa40018002 0x18e21884cc808f 0x1d1c3b180df0ea9)) (q (w 0xe4204dc0090002 0x2bf43e0800913c6 0x2a600087470002 0x2a405680090235) (w 0x2a3a054c0a90c16 0x182400440c798fa 0x74a069c0010e8e 0x145c1dd8c2b00b6)))))) (q (q (q (q (q (w 0x1d1c0698111007a 0xf600087c10152 0xb3c5ed85c30c51 0xc6c69f836f08a6) (w 0xeec4c1858302b2 0xf428287cb0c12 0x240da87db063a 0x1f043e380a90e8e)) (q (w 0x57428b87cd0f86 0x1d1c00481b30002 0x274004403d8002 0x401e80a90e8e) (w 0xf40008068807b 0x5f411d8dba807b 0x1d2c3b1803d00be 0x1d9202dc0090e92))) (q (q (w 0x16c3aa840f025e 0x243b1874b0e92 0x182c01e405b8152 0xe4724405b80b6) (w 0x16c1d340399c82 0x17c3aa403d807a 0x102c0b2405b806a 0x103c022890914b6)) (q (w 0x1d8c3a5874f00b6 0x12ac19a405b8022 0x114484852302ca 0x26c3a5874f081e) (w 0xf40a280a900b6 0x51430580090002 0x1d6a01ec001007a 0xf40008747050e)))) (q (q (q (w 0x4943ae40098012 0x278c043803c808b 0x2430580090002 0x2602f89208003) (w 0x201ec6c70f95 0x145c116405b85e6 0x2040bd40698002 0xeec024855b01de)) (q (w 0xe9c00080f10456 0x41dd80ef0a2e 0x2a9c2c688988093 0x2d450083ad09a6) (w 0xc9a04dc00117b2 0x9e4000409d8092 0x34e13d80008153 0x206bc32f0001))) (q (q (w 0x3c400040dd83d2 0x3be1d8800081bf 0x2078c1230001 0x47c000410d8242) (w 0x46e18380008223 0x208fc3030001 0xc2c0004117822e 0x48e18880008243)) (q (w 0x2092c30d0001 0xb4000412f8626 0x4b60968000805b 0x20a3c2830001) (w 0x16c48e41658602 0x5d6150800082db 0x20bdc55b0001 0x29c000417d9402))))) (q (q (q (q (w 0x6265ba8000814f 0x20cbcad10001 0x165c000417382e6 0x5de0bb8000836b) (w 0x2021c0430001 0x275c00041b7984a 0x71614d8000837f 0x20e9c5410001)) (q (w 0x16c02541dd97b2 0x68e0d180008097 0x20d3c1a70001 0x375400041e98426) (w 0x8066f0800083f3 0x20e8c1d10001 0x78400041d983b2 0x84e19e800083c3))) (q (q (w 0x2111c7a50001 0x35ec00041e383c6 0x7960f280008453 0x2118c60d0001) (w 0x7fc00042358b4a 0x8de378800083ff 0x2030c0610001 0x80c00041df83be)) (q (w 0x1ae03580008407 0x4c2124c8cd0001 0x1bfc000405b80b6 0x82610480008263) (w 0x2106c20d0001 0x2ef4000424d8c3a 0x7ee0fd8000849f 0x204bc0970001)))) (q (q (q (w 0x8b4000422b8456 0x5a60b48000845b 0x20f8c1f10001 0x174000406f80de) (w 0x946557800080bb 0x2119c2330001 0x754000416b82d6 0xae015800083ab)) (q (w 0x2129ce350001 0xd5400040f981f2 0x6159800084ab 0x10c0b8c1710321) (w 0x95e02482068323 0x8cc077843903f5 0x18b416c881083f7 0x15c221853684b3))) (q (q (w 0x74242811b0282 0x27402482570896 0x22212dc09d0366 0x23c06c824b0906) (w 0x108c088814100ae 0xf5c1f98043034e 0x204019802f02e2 0x37f400e87210432)) (q (w 0x1bc0ce81ad0896 0x274024805104ae 0x153c6fe404384b6 0x10e021804904ae) (w 0x10a037c61102d1 0x75a021c04904ea 0x72409c408981be 0x37c0448b091482))))))) (q (q (q (q (q (q (w 0x1332044c125062a 0xe1c21683f30d86 0x27608a820e811f 0x392452085f313e9) (w 0x67655281391c82 0x22406f8111023a 0xdaa0d3c0df003a 0x2042858a0b15ca)) (q (w 0x10c41d483ae841f 0x50404e820f001a 0x22408680bb001b 0x4b4021816b034e) (w 0x59a044c0df0db6 0x193423b83eb07ce 0x120404d889082cf 0x2d40be84d30122))) (q (q (w 0x89c0b3811d00ae 0x2d405481dd02fa 0x72c021823316fe 0x188c0448165025a) (w 0x23c1b5409181be 0x2262047c50d0766 0x26e346865b154e 0x3fc31c812b088d)) (q (w 0x9c1cf85e7037a 0x174c1f9823b06f6 0x72c04d83f70342 0x15c04080df0c46) (w 0x390416c86d08137 0x15c04d8b090272 0x15ac14f81b5011e 0x99c06083ad030e)))) (q (q (q (w 0xa140b28a0b13a2 0x14341d980df0016 0x22408d80910102 0x2692005c04302d6) (w 0x188c434866906ea 0x37c0e5800b011f 0x2e044811b04ce 0x2c077809d03c5)) (q (w 0x4b4044811b02ca 0x25c400400b8086 0xfa409a4089927a 0x5c0b884d103e6) (w 0x94409780b5044e 0x2bba00bc16b049a 0x45411d8bd519f6 0x5c088819c8123))) (q (q (w 0x188c08e80430016 0x346dc409b8092 0x82400e810d154a 0x27636d816b025e) (w 0x5fc02c8443032d 0x3ac08381cf0206 0x2740698147044e 0x5ac00580490136)) (q (w 0x4414c400b8086 0x10c041800a80b3 0x188c1f1861e8017 0x2c401c83748107) (w 0xa9c07e80398106 0x87c584408381ae 0x23c07f85f507c6 0x20c0928267053e))))) (q (q (q (q (w 0x64c0d4802f004a 0x155c31383e90216 0x17342fb83f709e2 0x18240b589a90b9e) (w 0x6cc00b81cb0c46 0x30d455385bc805f 0x29047248e4103fa 0x3fc21383750107)) (q (w 0x2a9204dc0d7054e 0x23c07f81370106 0x26c0928267053e 0xfcc5d88031004e) (w 0x18041d686290b92 0x564102850d037e 0x2744036802f022a 0x841b78373161e))) (q (q (w 0x15c0b580170396 0x6cc02486230c12 0x10c005807d00a2 0x9408080388043) (w 0x155c31286270326 0x17340c7822f07ee 0x532012c1b30b9e 0x29047248e410656)) (q (w 0x94013c23b154a 0x2ec107837313a2 0x124311860902d6 0x14400580430366) (w 0x96010810d0222 0x44401280270345 0x6cc02486230042 0x10c03e85a30016)))) (q (q (q (w 0x83428b802a8017 0x8606f81ff0462 0x60c0f880fb0599 0x74c0908333038a) (w 0x3c408681a30036 0x37c0dd82370042 0x4e402f83748043 0x9603783a7084e)) (q (w 0x10c00580210c16 0x20413b822e8017 0x8b400580ec8043 0x8b410340278a2e) (w 0x37c69982068057 0x2040c8402f8016 0x29c128812f02f2 0x9c115802f0063))) (q (q (w 0x46c4c781d6805f 0x10e01780df0073 0x26e4036c2d9012d 0xc9a041caa515fa) (w 0x20c02e408f80d2 0x20413b40838086 0x4840c480ef0432 0x20e04182068137)) (q (w 0x2edc10e82d90d95 0x15c0908481062a 0x174116814107a6 0x2c04186210086) (w 0x26c08f801c814f 0x2c0418621014e 0x20e021822b005e 0x8e42a98da50145)))))) (q (q (q (q (q (w 0x17411c8481028a 0x70c11181608147 0x16a460440a78102 0x5dc099857d0326) (w 0x29e1168529014e 0x84c06b80f50041 0x2c04d81630b46 0x17404180a3014e)) (q (w 0xbc005822b0086 0x21446d68040805f 0xaa017c00b005e 0x6ca015c6210a2e) (w 0x1ffa013c02f004e 0x2042017c7cb00da 0x17cc132404180da 0x10602087da8087))) (q (q (w 0x16142c5802f0086 0x10e06f805d0a2e 0x12043c7814b1021 0x10c017814100ae) (w 0x10e00580df00ba 0x10c017862f0081 0xbe06f805d0016 0x1d9431c80790e95)) (q (w 0x37c02e802f0e8e 0x11bc18a8248805f 0x129c31485f102ea 0x1ffc04b82cf14c2) (w 0x37c184858b10c2 0x224c1be80068083 0x44c23f84d9000a 0x2f9c23484b9021e)))) (q (q (q (w 0x1042148c5b18aa 0x188430480d9097e 0x37c3bb8589075a 0x10a426c80c8800b) (w 0x15c0d987cb0fb6 0x1e06f87770c12 0x309c3b284290191 0x7dc00380050ea6)) (q (w 0x1ddc304830900ae 0x37c0f7802f0366 0x2e2002c00b004e 0x137c26e838f06fa) (w 0x3264234810f0226 0x3642148c5b0972 0x18242c48057075a 0x18bc04481b30eee))) (q (q (w 0x218c3c1885110e2 0x143e6875510ce 0x168a002c00b01be 0x37c01380050316) (w 0x1c542d688ba800b 0x71c05e80fe800f 0x274c46a83370466 0xe1c6dc402f8042)) (q (w 0x17dc54780f90083 0x3404017811502b2 0x5ac0f989d2805f 0x1c01781ed0087) (w 0x39246a584790926 0xb6452687c91b0a 0x39042f984d91482 0x8ac0b581391c96))))) (q (q (q (q (w 0x34cc0138aa51a66 0x6e2003c00b000a 0x1c3e587db1612 0x138a003c00b000a) (w 0x352a017c00b000a 0x1b609c84810282 0x3904036878f1c95 0x1c002800b005e)) (q (w 0x27441ed8352800f 0x38c0b589d30b9e 0x390426c897300db 0x30c02040799c96) (w 0x10a47248d4b01ae 0x12e41ec81050212 0xeb41e180530a5e 0x17dc0ac8a8f07e2))) (q (q (w 0x1e2020ce4b09b2 0x392203cca4103da 0x31415583cf00c2 0x2a41fb850b0c02) (w 0x840c6806d1b72 0x392c115816b1352 0x18a40ba82488043 0x106115804080c3)) (q (w 0x48c09f829f044d 0x14c25d83d9020a 0x15c1c484290786 0x18472485630c12) (w 0x1040a683150656 0x8ec08a896107ee 0x11e403c82cf0042 0x6cc699807d0456)))) (q (q (q (w 0x390426c816b1482 0x392c720878f1c96 0x9c003802f0162 0x34cc08e800b000a) (w 0x1f42d180050016 0x17c02e4005804e 0x20fa003c0df00de 0x266430880c90852)) (q (w 0x79c0f081f910e2 0x145c06f800500de 0x14003800b10a2 0x140128005074e) (w 0x1aa002c0050c16 0x173c103400785b2 0xf741c083f302b2 0x1409885350d3a))) (q (q (w 0xb428b81d50092 0x81a005c2330532 0x754024800b002e 0x14d4266400b8a2e) (w 0x1a0c1c383f3019e 0x2c04082990a1a 0x1b741b5400b800a 0x13a4031401787fa)) (q (w 0x317c04080168043 0xc436d814103f6 0x1401080510092 0x35aa005c00b002f) (w 0x8b4113802183e6 0x145c06f81ff04a2 0x18840028207004b 0xd1c4e840278016)))))))) (q (q (q (q (q (q (q (w 0x5640b985cf1762 0x6143b4808102aa 0x2c0128027081e 0x2042017c02d000a) (w 0x2902020c29119f6 0xa5402080b1095a 0x24940ae8b67093a 0x103c01d88d11582)) (q (w 0x106021823b022a 0x94017805d004e 0x81a012c00b000a 0x37c0058d3301be) (w 0x35ac2b3895e804f 0x612017c00511aa 0x504017c02f02b2 0x1406f802d004e))) (q (q (w 0xc2005c0250016 0x9400580278456 0x9606f83268017 0x1912018c0811365) (w 0xe0449281590cbe 0x4343b480a1030a 0x103c14c80310466 0x2c06f8005004a)) (q (w 0xa6401b851e804b 0x131411681f70b8e 0x142c482030346 0x2040c140318a2e) (w 0xc9c0b581850122 0x3c4002805d0346 0x2c0128031021a 0x103c38882988063)))) (q (q (q (w 0x145c0028bb500d2 0xdc02080ec806f 0xc4012800500ba 0x2bf400389b8804b) (w 0x95450d4007954a 0x41c0d281c30416 0x15642a8819302ee 0x1c32c8a5d1bbe)) (q (w 0x37c02e80490016 0x482003c22d0a52 0x37c012800707a6 0x35c04f4007845a) (w 0x8404880d30242 0x37c02e800702d6 0x2a003c025000a 0x8ca018c0070072))) (q (q (w 0x46c016810d001a 0xb40188141005e 0x1b6c012800b000a 0x47c0eb400d800e) (w 0x2a941fc81ac805b 0x64c01988f10252 0x99c07782190102 0x50402b802d0242)) (q (w 0x940058005021a 0x1c4c7800d0456 0xb6003898f09c6 0x130c05988db1249) (w 0x34c0ba809d0a62 0x5ac01081410122 0x1b6c006805d005a 0x940058005000e))))) (q (q (q (q (w 0x2e12c881a800f 0x9a006c0df006d 0xd72006c00d01be 0x1c03e809f00ca) (w 0x13cc17a4021800a 0x60411180810bfa 0x440028021045a 0x1a006c00d000e)) (q (w 0x147427f402180b2 0x4417a876100ca 0x3400b8181004b 0x5e0108005000e) (w 0x5c0c081110049 0x1e0068007000a 0x14003804901a9 0x5e015800d811e))) (q (q (w 0x2342010c609000d 0x103c3a880f7012a 0x5c0028007001a 0x3cc292400d8042) (w 0x14003840f001a 0x1e00381b3002e 0x360ad841d06b9 0x2940e28c05163d)) (q (w 0x329409382350a3e 0x103c032840b0276 0x804343859c802f 0x5c04f80d702da) (w 0x84411681bb0c22 0x17412981e10242 0x182c1018bb503ce 0x39402483a70a2e)))) (q (q (q (w 0x5e06f8007000a 0x5c4c7851b000d 0xc940ac85ce8043 0x18440978c5f030a) (w 0x1bc02881d104a6 0x96002840f000e 0x1742013c611000d 0x9c0638bb102b2)) (q (w 0x1da4003806f025a 0x4ba013c005081e 0xec2e8801b03a6 0x1c01280270376) (w 0x1a00dc005081e 0x8400d80258c16 0x5c28d401b802e 0x9c47254027800e))) (q (q (w 0x1546dc810d022e 0x2904720806f030a 0x6c00b80270272 0x1c0028021074e) (w 0x3c435d4005804a 0x116c0024007821a 0x145c05784ee802f 0x109a00dc00502a6)) (q (w 0x6e002801b02a6 0x860fa8b930095 0x11a012c5bb0009 0x72421a83ff072a) (w 0x17cc0d5802785b2 0x2244449880719e2 0x2a942d8878910e6 0x145c12785b3000a)))))) (q (q (q (q (q (w 0x28343ad402b8036 0x140158086805b 0xbe11f80268057 0xae002802b0b75) (w 0xc63cf8d970df1 0x1bba019ca0d0009 0x18a201bc0731b2e 0x1af4253837f0f0a)) (q (w 0x1abc30b8af10e26 0x1e2415b82cf100e 0x142b281ab10e6 0xabc25688068073) (w 0x365c10d82410072 0x48a01cc005154a 0x90c18a80750396 0x87c13388070d5e))) (q (q (w 0x365c37780390482 0xcc4498cf1006e 0x2d44127856d000a 0xb428b801b0056) (w 0x140438025000a 0x5240a7804e804b 0xcc015c8071586 0xe6012801b006f)) (q (w 0x58c23d84a70e61 0x1645a880130b46 0x11428b824f128a 0x6c00280250072) (w 0x8940e589828027 0x1cc01840258336 0x19641108299004a 0x145c127862b0c42)))) (q (q (q (w 0x4a018c0050c46 0xc444940398756 0x18ac01c87650c56 0x18c2009c01b0026) (w 0x10bc070813d0dea 0x1ac46df40318c56 0x25ac5788c550b32 0x3641e086af10ae)) (q (w 0x32c30482d316e6 0x61c0f5831b06de 0x201c3ad88730f12 0x2d4425382eb0c2a) (w 0xfca01cc517000a 0x18243d5807b16e6 0xbac054829f02f2 0x129c01c81250826))) (q (q (w 0x6640ca860f0e26 0x2d4444988070eb6 0xe606e8517000a 0x219c1d684d90d41) (w 0x215c209813b07e2 0x1c4039873b0dde 0x183c389826f00ea 0x94201dc893000a)) (q (w 0x4c01d82fd0072 0xe600b88070eb6 0x94201dc18706a5 0x33e4555803b0afe) (w 0x90c377823b0826 0x5c0098039000a 0x72c1284039900e 0xe600980390077))))) (q (q (q (q (w 0x201c01c8cfb1121 0x1444985f3005e 0x21cc3c480170b66 0x283401c8891100e) (w 0x16ec0028087000a 0xec1124017800a 0x1cea017c659000a 0x188c310802f00e2)) (q (w 0x5c31588930336 0x18ac3b280050026 0x5c31587db002e 0x1401b802c8027) (w 0x4e00980310026 0x15bc48a40178036 0x13c42b878f08fe 0x1464344832b0222))) (q (q (w 0x1404283d50bca 0x224c4398789020a 0x86c0d7402f900e 0xde16b860f0063) (w 0x1aec49b80a501f9 0xf1c42b403980f6 0xbac01c8c2b07e2 0x104c01b8713094e)) (q (w 0x15c4e7802f0dde 0x145c5a88807130a 0x1400b81050d36 0x2a640ca8026806f) (w 0x15c01b88910be6 0x21cc3c485b3000a 0x179a01bc8071126 0xb6421a80270362)))) (q (q (q (w 0xdc30488910be6 0x224c43987890b66 0x17cc0134037900e 0x15c01786ee804f) (w 0x9c44886091b2e 0x224c43987890b66 0xdc67881ab100e 0x283400b8517049e)) (q (w 0x21c002802d000a 0x5e002845b000a 0xdec4d580710049 0x66c10f85db08d2) (w 0x224c3b287db01b2 0x188431582211c5a 0x145c00280170cb2 0x1a5c01085f8802f))) (q (q (w 0x7e1688245003e 0x67a010c08b0f99 0x12b200bc005002e 0x1b9c4b040258062) (w 0x1440b78e0d0da6 0xbe3088016804f 0x1d92018c60b002d 0x3a400b40378c56)) (q (w 0x14412981e48073 0x54c01c403b800a 0x7641144041800a 0x1c055811903ba) (w 0x13a003c0050776 0x25ac44989670382 0x219c207800710ae 0x211402f82530d76))))))) (q (q (q (q (q (q (w 0x145c4488807039a 0x1401c85b10062 0x5c01781690082 0x1e002803919aa) (w 0x2b4017c02d0009 0x8a003c017000e 0xdac0db84330052 0x58c2d1805108ea)) (q (w 0x23fc423401788f6 0x13ba011c21502b6 0x16c40b180130222 0x1400d80070056) (w 0x36c05e8c1a8027 0xec02680170946 0x7e4209801115ca 0x11ec30588b300be))) (q (q (w 0xd40b1801b057a 0xba200bc0070026 0x36c05e8ceb016e 0x4004825301ae) (w 0x7e428b81cd03d2 0xad4070400180be 0x5c0ed80010cd2 0x2b430588b300be)) (q (w 0x58c23d8013006a 0x6c15e82390022 0x50c51c4001800e 0x134c276839b03b6) (w 0x56c52a84b3017e 0x1fc48480230a46 0x4415e84130002 0x600d80070472)))) (q (q (q (w 0x40164007806e 0x1bea000c007000a 0xb5c38e87170746 0x40d940078672) (w 0x4600083a68013 0x201a009c0010281 0x1c1c3a587c31086 0x6bc0a085f4802f)) (q (w 0x6e3a3875b0336 0x1400b81b30529 0x6b455240178002 0x140ef80068047) (w 0x262c3078a5e800f 0x324420680711152 0x34b40028153000e 0x41dd817b042e))) (q (q (w 0x3341de400780a2 0x116a014c03d000a 0x15c43a3402b9bbe 0xac12280290dfa) (w 0x5a014c00502a6 0x9200bc001074e 0x121c02d402581a2 0x12b40af8cf7047a)) (q (w 0x119a015ca8b1156 0x26ac123837b1862 0xeec00083a700ae 0x22ac0158a5e805b) (w 0x1a6c003802d00e2 0xe9c02b8295000a 0x91c3ea40078002 0x5bc7058b710f9a))))) (q (q (q (q (w 0x1c38187d90dbe 0x17a402b83bb02f6 0x1400083a7052a 0x1a6c34f8342800f) (w 0xae0028001074e 0x1f6436f84130381 0x1c014802b0e06 0x4c2fa85e900ae)) (q (w 0x41d38009052a 0x1a6a003c005002e 0x1c01180051456 0x2414a801300ae) (w 0x1c4a003c001074e 0x1c2d887d1004a 0x2400b8295000a 0xa5400d8001074e))) (q (q (w 0x41d380050012 0x142608a1e800f 0x3414a81450472 0x41d3800708f6) (w 0x152c50f401b802e 0x26400b801b0dfa 0x8e423d8145001a 0x41d38005000e)) (q (w 0x33dc0b78ba2800f 0x1dc0888026801b 0x5e00083bb02f6 0x1e6444f801f0685) (w 0x140b7880f1106 0x22aa00dc0d90ada 0x3400d801f927a 0x4c02b800502a6)))) (q (q (q (w 0x156455882e4801b 0x1f643ea87d10ed6 0x39c00687c30f9a 0x141dd805102f6) (w 0x2ada006c0090002 0x24f449085e91712 0x14400280171002 0x15c00083bb02f6)) (q (w 0x23401740178026 0x1d543b187650902 0x15c00b874b0c72 0x84004800d0026) (w 0xe9c004801300ae 0x18bc019400d8002 0x5e40388110ffe 0x1b2a00dc2890fb5))) (q (q (w 0x1434f83511532 0x8401985788043 0x340098057002e 0x255c01740218012) (w 0x36008800d0042 0xfa010c43115b5 0x5c011c00d0002 0x262c16c8cf6802f)) (q (w 0xb0c1a14025895a 0x360437b40278e82 0x104452d81508053 0xa434a402b800e) (w 0xac454802500e6 0x2400b800502a6 0x92014c013001a 0x1a2403982430b62)))))) (q (q (q (q (w 0xa437a813b004e 0x14009805701b2 0x5c0068009000e 0x1f442d8801a8027) (w 0x1401180130f96 0x1ae41fe8ab68027 0xeec028802102f6 0x19c009800d0002)) (q (w 0xe9c00280131c2a 0x44439d400d8002 0x100c39b80010006 0x342d888010302) (w 0x4cc00488b3000a 0x1ec1494003801a 0x4441dd873b02f6 0x342d180010302))) (q (q (w 0x2e8c004801e8027 0x514002800302ae 0x19a001c00d0472 0x140018e150026) (w 0x340c0801100ca 0x2c2424003800e 0x1a6c06c801d0aea 0x1f42003c00519aa)) (q (w 0x1c3e987db06e2 0xc000814100ae 0x99c46940078012 0x11f43a38005003a) (w 0x1d2c0028e150006 0xe9c00480070ec6 0xe00780018002 0x2002c0150001)))) (q (w 0x24c00040078032 0x1c00187210003 0x146dc8aa5000a 0x380010006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h79 h80 h95 h96 h103 h115 h123 h125 h126 h128 h143
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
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
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4070 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1093 18),Z2031,Z3007⟩,⟨⟨(R u103 Z345 103),Z4148,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1274,Z2229,Z3328⟩,⟨(R Z616 u80 80),Z1478,(R u63 Z2392 63),Z3922⟩,⟨(R u82 Z902 82),(R u103 Z1777 103),Z2745,Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1153 u151 151),Z2057,(R (R Z3094 u59 59) u188 188)⟩,⟨⟨(R u1 Z420 1),(R Z4164 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),Z2259,Z3561⟩,⟨Z663,Z1509,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3942⟩,⟨Z949,(R u98 Z1836 98),(R Z2801 u126 126),Z4017⟩⟩,⟨⟨⟨Z185,Z4116,Z185,Z185⟩,Z1188,Z2115,Z3184⟩,⟨Z489,(R u123 Z1376 123),Z2307,Z3800⟩,⟨(R Z723 u80 80),(R u63 Z1571 63),(R u98 (R u82 Z2586 82) 98),(R Z3961 u79 79)⟩,⟨(R u82 Z1009 82),Z1898,(R Z2884 u184 184),Z4034⟩⟩,⟨⟨⟨Z244,(R Z4132 u126 126),Z244,Z244⟩,Z1227,Z2175,(R u63 Z3245 63)⟩,⟨Z547,Z1412,Z2339,Z3902⟩,⟨Z792,(R u98 (R u65 Z1692 65) 98),Z2670,(R Z3978 u79 79)⟩,⟨Z1058,(R u98 Z1943 98),(R (R Z2935 u59 59) u185 185),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4074 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R u103 Z2042 103),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z378 u136 136),(R Z4152 u126 126),(R Z378 u136 136),(R Z378 u136 136)⟩,Z1288,Z2235,Z3491⟩,⟨Z622,(R Z1494 u95 95),Z2435,Z3927⟩,⟨(R u82 Z909 82),(R Z1796 u115 115),(R (R Z2752 u119 119) u125 125),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4093,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z2076,(R Z3123 u128 128)⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2266,Z3635⟩,⟨(R Z670 u79 79),Z1515,Z2488,(R Z3946 u96 96)⟩,⟨(R Z967 u115 115),(R u98 Z1841 98),(R u63 Z2811 63),Z4021⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4120,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1196,(R u34 Z2128 34),(R Z3198 u190 190)⟩,⟨Z498,(R u123 Z1383 123),(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z780,Z1617,Z2604,(R Z3965 u79 79)⟩,⟨Z1021,(R u34 Z1911 34),Z2904,Z4039⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,Z1239,(R (R Z2196 u59 59) u171 171),(R u63 Z3266 63)⟩,⟨(R Z561 u79 79),Z1428,Z2356,Z3907⟩,⟨Z797,(R u98 Z1730 98),(R Z2695 u115 115),Z3982⟩,⟨Z1069,(R u103 Z1988 103),(R u123 Z2952 123),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4078 u96 96) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R u103 Z2046 103),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z389,(R Z4156 u115 115),Z389,Z389⟩,(R u18 Z1297 18),Z2241,Z3498⟩,⟨Z632,(R Z1498 u125 125),Z2446,Z3933⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),Z2762,Z4009⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),Z2096,(R u63 Z3128 63)⟩,⟨(R u65 Z449 65),Z1349,Z2270,Z3651⟩,⟨Z702,Z1534,(R Z2537 u115 115),Z3952⟩,⟨(R u18 Z983 18),(R Z1875 u39 39),(R u63 Z2824 63),Z4026⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1202,(R u98 Z2148 98),(R u63 Z3232 63)⟩,⟨Z518,Z1395,(R (R Z2328 u111 111) u125 125),Z3866⟩,⟨Z784,(R Z1630 u160 160),(R (R Z2616 u59 59) u179 179),(R Z3970 u79 79)⟩,⟨Z1038,(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),(R Z4044 u115 115)⟩⟩,⟨⟨⟨Z300,(R Z4140 u126 126),Z300,Z300⟩,Z1256,(R u123 Z2210 123),(R u63 Z3270 63)⟩,⟨(R Z588 u140 140),(R Z1446 u96 96),Z2364,Z3913⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2704,(R Z3987 u96 96)⟩,⟨Z1076,(R (R (R u103 Z2008 103) u111 111) u119 119),Z2965,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1133,Z2053,Z3087⟩,⟨⟨(R Z403 u80 80),Z4160,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u18 Z1306 18),Z2254,Z3525⟩,⟨Z651,Z1502,(R Z2460 u176 176),Z3937⟩,⟨Z934,(R u98 Z1826 98),Z2779,Z4013⟩⟩,⟨⟨⟨Z172,(R Z4101 u126 126),Z172,Z172⟩,(R (R Z1181 u95 95) u119 119),Z2109,(R u63 Z3138 63)⟩,⟨Z459,(R (R Z1366 u59 59) u155 155),(R Z2297 u173 173),Z3756⟩,⟨(R Z719 u80 80),(R u63 Z1562 63),(R u34 (R u18 Z2560 18) 34),Z3957⟩,⟨(R u82 Z999 82),Z1888,Z2875,Z4030⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4128,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,(R u98 Z2157 98),(R u63 Z3238 63)⟩,⟨Z531,Z1401,Z2332,(R Z3897 u79 79)⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),Z2652,(R Z3974 u79 79)⟩,⟨Z1048,(R u98 Z1936 98),Z2922,Z4048⟩⟩,⟨⟨⟨Z332,Z4144,Z332,Z332⟩,Z1267,Z2223,(R u63 Z3274 63)⟩,⟨(R Z612 u80 80),(R Z1469 u157 157),(R Z2380 u126 126),(R Z3917 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),(R Z2724 u181 181),Z3992⟩,⟨(R u18 Z1083 18),Z2025,Z2978,(R Z4065 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4071 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1094 18),(R u103 Z2039 103),(R Z3016 u126 126)⟩,⟨⟨(R Z347 u79 79),Z4149,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1280,Z2230,Z3412⟩,⟨(R Z617 u80 80),Z1479,(R u63 Z2394 63),Z3923⟩,⟨(R u82 Z903 82),(R u103 Z1779 103),(R (R Z2747 u119 119) u125 125),Z3999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u151 151),Z2063,(R (R Z3096 u59 59) u188 188)⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),Z2261,Z3602⟩,⟨Z664,Z1510,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3943⟩,⟨Z951,(R u98 Z1837 98),(R Z2804 u126 126),Z4018⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,Z1190,Z2116,Z3187⟩,⟨Z491,(R u123 Z1377 123),Z2309,Z3813⟩,⟨Z725,(R u63 Z1572 63),(R u98 (R u82 Z2587 82) 98),(R Z3962 u79 79)⟩,⟨(R u82 Z1010 82),Z1903,Z2897,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z249,Z4133,Z249,Z249⟩,(R Z1229 u96 96),(R (R Z2191 u59 59) u171 171),(R u63 Z3246 63)⟩,⟨Z548,Z1413,Z2341,(R Z3903 u96 96)⟩,⟨Z793,(R u98 (R u65 Z1694 65) 98),Z2690,(R Z3979 u79 79)⟩,⟨Z1063,(R u98 Z1948 98),(R (R Z2938 u59 59) u185 185),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4075 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),(R u103 Z2043 103),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z380,(R Z4153 u115 115),Z380,Z380⟩,(R u18 Z1290 18),Z2236,Z3493⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),Z2436,Z3929⟩,⟨(R u82 Z910 82),Z1799,Z2753,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1161,Z2086,(R u63 Z3125 63)⟩,⟨(R u65 Z443 65),Z1337,Z2267,Z3639⟩,⟨Z671,Z1516,Z2499,Z3948⟩,⟨Z970,Z1850,(R u63 Z2815 63),Z4023⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1197,(R u34 Z2131 34),(R Z3199 u190 190)⟩,⟨Z501,(R u123 Z1387 123),(R Z2324 u111 111),Z3847⟩,⟨Z781,Z1620,Z2606,(R (R Z3966 u79 79) u96 96)⟩,⟨Z1023,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),Z4040⟩⟩,⟨⟨⟨Z288,Z4137,Z288,Z288⟩,Z1242,(R u123 Z2199 123),(R u63 Z3267 63)⟩,⟨(R Z563 u79 79),Z1436,Z2357,Z3909⟩,⟨Z830,(R u98 Z1731 98),(R Z2697 u115 115),Z3984⟩,⟨Z1070,(R u103 Z1997 103),(R u123 Z2953 123),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1126,(R u103 Z2047 103),(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨Z395,(R (R Z4157 u115 115) u126 126),Z395,Z395⟩,(R u18 Z1299 18),Z2242,Z3500⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),(R Z2456 u176 176),(R Z3934 u115 115)⟩,⟨Z917,(R u34 Z1811 34),Z2767,Z4010⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1178 u119 119),Z2097,(R u63 Z3135 63)⟩,⟨(R u65 Z450 65),Z1355,Z2273,Z3661⟩,⟨Z715,(R (R Z1552 u96 96) u126 126),(R Z2538 u115 115),Z3954⟩,⟨(R u18 Z984 18),(R u103 Z1880 103),Z2859,Z4027⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4125,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1205,(R u98 Z2151 98),(R u63 Z3234 63)⟩,⟨Z519,Z1398,Z2329,Z3868⟩,⟨Z785,(R Z1631 u160 160),(R (R Z2619 u59 59) u179 179),(R Z3971 u79 79)⟩,⟨Z1039,(R u34 Z1923 34),(R Z2911 u128 128),Z4045⟩⟩,⟨⟨⟨Z308,(R Z4141 u115 115),Z308,Z308⟩,Z1259,Z2211,(R u63 Z3271 63)⟩,⟨(R Z590 u140 140),Z1447,Z2368,Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2713,(R Z3988 u96 96)⟩,⟨(R u18 Z1077 18),(R (R (R u103 Z2009 103) u111 111) u119 119),Z2966,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4085,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1136,Z2054,Z3091⟩,⟨⟨(R Z404 u80 80),(R Z4161 u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1316 82),Z2255,Z3547⟩,⟨Z652,Z1503,(R Z2461 u176 176),Z3938⟩,⟨Z935,(R u98 Z1827 98),Z2782,Z4014⟩⟩,⟨⟨⟨Z175,(R Z4102 u126 126),Z175,Z175⟩,Z1182,Z2111,(R u63 Z3139 63)⟩,⟨(R Z484 u2 2),(R (R Z1367 u59 59) u155 155),(R Z2299 u173 173),Z3771⟩,⟨(R Z720 u80 80),(R u63 Z1563 63),(R u34 (R u18 Z2561 18) 34),Z3958⟩,⟨(R u82 Z1000 82),(R u103 Z1892 103),(R Z2880 u184 184),Z4031⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4129,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R u98 Z2160 98),(R u63 Z3239 63)⟩,⟨Z541,Z1403,Z2333,Z3899⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2653,(R (R Z3975 u79 79) u115 115)⟩,⟨Z1051,(R u98 Z1937 98),Z2931,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4145,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1268,Z2224,Z3317⟩,⟨(R Z613 u80 80),(R Z1470 u157 157),(R Z2381 u126 126),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R Z2726 u181 181),Z3995⟩,⟨(R u18 Z1087 18),Z2026,Z2989,(R Z4066 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4072 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1103 82),(R u103 Z2040 103),(R Z3017 u126 126)⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,Z1285,Z2231,Z3488⟩,⟨Z618,Z1481,(R u63 Z2398 63),Z3924⟩,⟨(R u82 Z906 82),Z1781,(R (R Z2748 u119 119) u125 125),Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4091 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1155 u151 151),Z2064,(R u123 Z3105 123)⟩,⟨⟨(R u65 Z437 65),(R Z4166 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1328 82),Z2262,Z3613⟩,⟨(R Z665 u79 79),Z1512,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3944⟩,⟨Z960,(R u98 Z1838 98),(R Z2805 u126 126),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4118 u115 115),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1191,(R u34 Z2125 34),Z3194⟩,⟨Z495,Z1381,Z2311,Z3816⟩,⟨Z778,(R u63 Z1573 63),Z2595,(R Z3963 u79 79)⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),Z2898,Z4036⟩⟩,⟨⟨⟨Z262,Z4134,Z262,Z262⟩,(R Z1234 u96 96),(R (R Z2193 u59 59) u171 171),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z558,Z1423,Z2343,Z3904⟩,⟨Z794,(R u98 (R u65 Z1695 65) 98),Z2691,(R (R Z3980 u79 79) u126 126)⟩,⟨Z1064,(R u98 Z1949 98),(R u123 Z2941 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4076 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),(R u103 Z2044 103),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z382,(R Z4154 u115 115),Z382,Z382⟩,(R u18 Z1293 18),Z2239,Z3495⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2437,Z3930⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),Z2755,Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,Z2091,(R u63 Z3126 63)⟩,⟨(R u65 Z446 65),Z1341,Z2268,Z3641⟩,⟨(R Z694 u142 142),Z1525,Z2511,Z3950⟩,⟨(R u18 Z971 18),Z1852,(R u63 Z2817 63),Z4024⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4122,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1199,(R u34 Z2132 34),(R Z3200 u190 190)⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),(R (R Z2325 u111 111) u125 125),Z3848⟩,⟨Z782,(R Z1628 u160 160),Z2613,(R Z3967 u79 79)⟩,⟨Z1027,(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128),Z4041⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4138,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,(R u123 Z2204 123),(R u63 Z3268 63)⟩,⟨(R Z564 u79 79),Z1440,Z2359,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2700,Z3985⟩,⟨Z1072,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u123 Z2954 123),(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,Z2051,Z3071⟩,⟨⟨(R Z400 u80 80),Z4158,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1302 18),Z2250,Z3517⟩,⟨Z634,Z1500,(R Z2458 u176 176),Z3935⟩,⟨Z922,(R u34 Z1813 34),Z2768,Z4011⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,(R (R Z1179 u95 95) u119 119),Z2102,(R u63 Z3136 63)⟩,⟨(R u65 Z452 65),(R (R Z1363 u59 59) u155 155),Z2276,Z3670⟩,⟨Z716,(R u63 Z1557 63),(R u34 (R u18 Z2551 18) 34),(R Z3955 u115 115)⟩,⟨(R u82 Z997 82),(R u103 Z1881 103),Z2862,(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4126,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1211,(R u98 Z2152 98),(R u63 Z3235 63)⟩,⟨Z522,Z1399,Z2330,Z3895⟩,⟨Z786,Z1659,(R (R Z2620 u59 59) u179 179),(R Z3972 u79 79)⟩,⟨Z1044,(R u34 Z1924 34),Z2912,Z4046⟩⟩,⟨⟨⟨Z329,(R Z4142 u115 115),Z329,Z329⟩,Z1260,(R u123 Z2212 123),(R u63 Z3272 63)⟩,⟨Z593,Z1452,Z2370,Z3915⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R Z2721 u181 181),Z3990⟩,⟨(R u18 Z1081 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z2969,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R Z1150 u151 151),Z2055,(R (R Z3092 u59 59) u188 188)⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1319 82),Z2256,Z3553⟩,⟨Z653,Z1504,Z2472,(R Z3939 u126 126)⟩,⟨Z940,(R u98 Z1828 98),Z2783,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z176,Z4114,Z176,Z176⟩,Z1184,Z2112,(R u63 Z3140 63)⟩,⟨Z486,Z1369,(R Z2300 u173 173),Z3774⟩,⟨(R Z721 u80 80),(R u63 Z1568 63),(R u98 (R u82 Z2577 82) 98),Z3959⟩,⟨(R u82 Z1007 82),(R u103 Z1893 103),(R Z2881 u184 184),Z4032⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1218,(R u98 Z2161 98),(R u63 Z3240 63)⟩,⟨Z542,Z1404,Z2335,Z3900⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),Z2655,(R Z3976 u79 79)⟩,⟨Z1053,(R u98 Z1938 98),(R (R Z2933 u59 59) u185 185),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4146,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1271,Z2226,Z3318⟩,⟨(R Z614 u80 80),(R Z1471 u157 157),(R u63 Z2385 63),(R Z3919 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1766,Z2732,Z3996⟩,⟨(R u18 Z1088 18),Z2028,Z2990,(R Z4068 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4073 u96 96) u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R u103 Z2041 103),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z377 u136 136),(R Z4151 u126 126),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1286,Z2233,Z3489⟩,⟨Z621,Z1490,(R u63 Z2401 63),(R Z3925 u96 96)⟩,⟨(R u82 Z907 82),(R u103 Z1790 103),(R (R Z2750 u119 119) u125 125),Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4092 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1156,Z2067,(R u123 Z3106 123)⟩,⟨⟨(R u65 Z440 65),(R Z4167 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1331 82),Z2265,Z3632⟩,⟨(R Z666 u79 79),Z1513,(R (R Z2487 u80 80) u128 128),Z3945⟩,⟨(R Z966 u115 115),(R u98 Z1839 98),(R u63 Z2808 63),Z4020⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4119,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1192,(R u34 Z2126 34),Z3195⟩,⟨Z497,(R u123 Z1382 123),Z2320,Z3817⟩,⟨Z779,Z1607,Z2600,(R Z3964 u79 79)⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z2901,Z4037⟩⟩,⟨⟨⟨Z275,(R Z4135 u115 115),Z275,Z275⟩,Z1235,(R (R Z2195 u59 59) u171 171),(R u63 Z3265 63)⟩,⟨(R Z560 u79 79),Z1424,Z2345,Z3905⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),Z2692,Z3981⟩,⟨Z1065,(R u103 Z1985 103),(R u123 Z2942 123),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4077 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),(R u103 Z2045 103),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z383,(R Z4155 u115 115),Z383,Z383⟩,(R u18 Z1296 18),Z2240,Z3496⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2439,Z3931⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),Z2761,Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4096,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),Z2094,(R u63 Z3127 63)⟩,⟨(R u65 Z447 65),Z1343,Z2269,Z3642⟩,⟨(R Z695 u142 142),Z1532,Z2513,Z3951⟩,⟨(R u18 Z981 18),(R Z1874 u39 39),(R u63 Z2821 63),Z4025⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4123 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,(R u98 Z2145 98),(R Z3201 u190 190)⟩,⟨Z512,Z1394,(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨Z783,(R Z1629 u160 160),(R (R Z2615 u59 59) u179 179),(R Z3968 u79 79)⟩,⟨Z1032,(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128),Z4043⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4139,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1251,(R u123 Z2206 123),(R u63 Z3269 63)⟩,⟨Z565,(R Z1442 u96 96),Z2362,(R Z3912 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2703,Z3986⟩,⟨Z1074,(R (R u103 Z2006 103) u111 111),(R Z2963 u125 125),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1130,Z2052,Z3086⟩,⟨⟨(R Z401 u80 80),Z4159,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1303 18),Z2253,Z3521⟩,⟨Z650,Z1501,(R Z2459 u176 176),Z3936⟩,⟨Z926,(R u34 Z1814 34),Z2776,Z4012⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,(R (R Z1180 u95 95) u119 119),Z2103,(R u63 Z3137 63)⟩,⟨Z455,(R (R Z1364 u59 59) u155 155),Z2282,Z3697⟩,⟨(R Z718 u80 80),(R u63 Z1560 63),(R u34 (R u18 Z2557 18) 34),Z3956⟩,⟨(R u82 Z998 82),Z1886,Z2869,Z4029⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4127 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1212,(R u98 Z2154 98),(R u63 Z3236 63)⟩,⟨Z529,Z1400,Z2331,Z3896⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),Z2647,(R Z3973 u79 79)⟩,⟨Z1046,(R u98 Z1932 98),Z2919,Z4047⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4143,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1262,(R Z2218 u111 111),(R u63 Z3273 63)⟩,⟨Z594,Z1454,(R Z2376 u126 126),Z3916⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R Z2722 u181 181),Z3991⟩,⟨(R u18 Z1082 18),Z2011,Z2977,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1151 u151 151),Z2056,(R (R Z3093 u59 59) u188 188)⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,(R u82 Z1322 82),Z2258,Z3559⟩,⟨Z654,Z1507,(R (R Z2482 u111 111) u128 128),(R Z3940 u79 79)⟩,⟨Z948,(R u98 Z1829 98),Z2789,(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z184,Z4115,Z184,Z184⟩,Z1187,Z2114,Z3183⟩,⟨Z488,(R u123 Z1371 123),(R Z2302 u173 173),Z3794⟩,⟨Z722,(R u63 Z1569 63),(R u98 (R u82 Z2583 82) 98),(R Z3960 u126 126)⟩,⟨(R u82 Z1008 82),(R u103 Z1894 103),(R Z2883 u184 184),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,Z2170,(R u63 Z3244 63)⟩,⟨Z546,Z1407,Z2337,Z3901⟩,⟨Z791,(R u98 (R u65 Z1689 65) 98),Z2656,(R Z3977 u79 79)⟩,⟨Z1057,(R u98 Z1942 98),(R (R Z2934 u59 59) u185 185),Z4051⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4147,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1273,Z2228,Z3324⟩,⟨Z615,(R Z1473 u157 157),(R u63 Z2388 63),Z3921⟩,⟨(R u82 Z901 82),(R Z1769 u39 39),Z2736,Z3997⟩,⟨(R u18 Z1089 18),Z2029,Z3001,(R Z4069 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
