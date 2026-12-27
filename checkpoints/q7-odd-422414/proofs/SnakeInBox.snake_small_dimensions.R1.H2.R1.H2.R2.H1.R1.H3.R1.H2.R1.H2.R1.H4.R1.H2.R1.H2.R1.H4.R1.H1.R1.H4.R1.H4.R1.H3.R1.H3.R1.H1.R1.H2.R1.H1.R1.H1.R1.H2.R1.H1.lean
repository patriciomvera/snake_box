import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2573160 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115557187757) (lf 1056891) (lf 141838208024582)) (node (lf 117108257235091) (lf 13893214411) (lf 117659421818926) (lf 117108257235091)) (node (lf 1482925) (lf 1777753) (lf 1482925) (lf 1482925)) (node (lf 102816619602099) (lf 1695919) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 92919001391241) (lf 9298023808194401697964) (lf 8657969217) (lf 92919001391241)) (node (lf 118209782145159) (lf 423382350740144142) (lf 113262180548666) (lf 118209782145159)) (node (lf 1908905) (lf 14765670554) (lf 1908905) (lf 1908905)) (node (lf 1548469) (lf 68727597867123) (lf 1548469) (lf 1548469))) (node (node (lf 95118293082253) (lf 12953559217) (lf 102264245534736) (lf 95118293082253)) (node (lf 12550627475) (lf 1522279351851835410) (lf 1687630) (lf 12550627475)) (node (lf 15906349229) (lf 1982691) (lf 15906349229) (lf 15906349229)) (node (lf 12953510057) (lf 8121147447) (lf 12953510057) (lf 12953510057))) (node (node (lf 6493974569610265067656) (lf 118211393151111) (lf 131951596797976) (lf 6493974569610265067656)) (node (lf 2214830105) (lf 16443482325) (lf 133056342933606) (lf 2214830105)) (node (lf 97318524526737) (lf 67077457854538) (lf 97318524526737) (lf 97318524526737)) (node (lf 4501284810151336230938) (lf 1024123) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 9799024774) (lf 139100906021045) (lf 1007735) (lf 9799024774)) (node (lf 1237015) (lf 1679437) (lf 136351119769646) (lf 1237015)) (node (lf 56628540203047) (lf 136903762043081) (lf 56628540203047) (lf 56628540203047)) (node (lf 102816619585683) (lf 1085497268139327664) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 9597722763) (lf 4362592303) (lf 3326245) (lf 9597722763)) (node (lf 963870386017198214) (lf 13893198023) (lf 131953878499386) (lf 963870386017198214)) (node (lf 3154468875) (lf 16980353237) (lf 3154468875) (lf 3154468875)) (node (lf 1499191) (lf 136905641320629) (lf 1499191) (lf 1499191))) (node (node (lf 918828892453707914) (lf 178126521466952) (lf 1179664) (lf 918828892453707914)) (node (lf 6936696433977169445004) (lf 16309199059) (lf 1753174) (lf 6936696433977169445004)) (node (lf 279249568330498062) (lf 15504007367) (lf 279249568330498062) (lf 279249568330498062)) (node (lf 16711606441) (lf 7986798679) (lf 16711606441) (lf 16711606441))) (node (node (lf 7674638256168252850312) (lf 1035945575462789254) (lf 102265050841116) (lf 7674638256168252850312)) (node (lf 4362346521) (lf 4353854988144777773078) (lf 136355548954736) (lf 4362346521)) (node (lf 132504104607919) (lf 8389533805) (lf 132504104607919) (lf 132504104607919)) (node (lf 103916399583387) (lf 1007675) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 10134610055) (lf 106115557138589) (lf 974911) (lf 10134610055)) (node (lf 5838659603) (lf 13758980237) (lf 117659958689846) (lf 5838659603)) (node (lf 100617059360903) (lf 136903761928345) (lf 100617059360903) (lf 100617059360903)) (node (lf 837769598330101906) (lf 4501537041969656250418) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10403045515) (lf 4228309039) (lf 3342663) (lf 10403045515)) (node (lf 7969714099905612644488) (lf 132505178595529) (lf 113262583201856) (lf 7969714099905612644488)) (node (lf 95669055742090) (lf 16980353181) (lf 95669055742090) (lf 95669055742090)) (node (lf 4353710854812276670486) (lf 139104933028021) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 43433863553039) (lf 14228750536) (lf 85772107743256) (lf 43433863553039)) (node (lf 8117414157133615890572) (lf 16309182611) (lf 136353804124246) (lf 8117414157133615890572)) (node (lf 11745452175) (lf 66528037642343) (lf 11745452175) (lf 11745452175)) (node (lf 12953395353) (lf 576527280676700264) (lf 12953395353) (lf 12953395353))) (node (node (lf 10403111059) (lf 15638012103) (lf 1277980) (lf 10403111059)) (node (lf 106113677893785) (lf 119311441748119) (lf 138555109113976) (lf 106113677893785)) (node (lf 106114751733905) (lf 132507057627309) (lf 106114751733905) (lf 106114751733905)) (node (lf 103366643761306) (lf 4722929499900524331068) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13356032135) (lf 139101174472861) (lf 8658067569) (lf 13356032135)) (node (lf 100615582834823) (lf 15906611405) (lf 133053121708086) (lf 100615582834823)) (node (lf 11879653543) (lf 14832722075) (lf 11879653543) (lf 11879653543)) (node (lf 7852171315) (lf 134156727894194) (lf 7852171315) (lf 7852171315))) (node (node (lf 13624369291) (lf 576496490592567344) (lf 83572547584016) (lf 13624369291)) (node (lf 10537361555) (lf 941365585509941392) (lf 131954281152576) (lf 10537361555)) (node (lf 12685025453) (lf 778319) (lf 12685025453) (lf 12685025453)) (node (lf 100617260679318) (lf 1135043461982617780) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 96216999387271) (lf 118211393167559) (lf 105563317338136) (lf 96216999387271)) (node (lf 423372451980984342) (lf 14832804051) (lf 1982578) (lf 423372451980984342)) (node (lf 62126769446959) (lf 136904835915977) (lf 62126769446959) (lf 62126769446959)) (node (lf 864791196094234776) (lf 16712114409) (lf 864791196094234776) (lf 864791196094234776))) (node (node (lf 14161240211) (lf 15638143177) (lf 138548935098396) (lf 14161240211)) (node (lf 105563922071704) (lf 972895731106496662) (lf 105563922071704) (lf 105563922071704)) (node (lf 8855301943827497287824) (lf 1974479) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68723839311931) (lf 139104597410012) (lf 68723839311931) (lf 68723839311931))))) (node (node (node (node (lf 1138823) (lf 106115557187741) (lf 1056887) (lf 1138823)) (node (lf 99516339658901) (lf 13758980235) (lf 1425454) (lf 99516339658901)) (node (lf 12081004712) (lf 66526426882073) (lf 12081004712) (lf 12081004712)) (node (lf 133602945179827) (lf 131956832059566) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 110511187435657) (lf 9298023808193998979228) (lf 3195139) (lf 110511187435657)) (node (lf 819738705199775878) (lf 423381800648753166) (lf 117660227125306) (lf 819738705199775878)) (node (lf 1400875) (lf 14765605018) (lf 1400875) (lf 1400875)) (node (lf 1482901) (lf 68727329415253) (lf 1482901) (lf 1482901))) (node (node (lf 112710479126669) (lf 12953559201) (lf 105562780467216) (lf 112710479126669)) (node (lf 12550627467) (lf 14430150867) (lf 126457662455886) (lf 12550627467)) (node (lf 15906218125) (lf 531481937547378758) (lf 15906218125) (lf 15906218125)) (node (lf 12953510041) (lf 7986896999) (lf 12953510041) (lf 12953510041))) (node (node (lf 7674566190327676371080) (lf 127008023044231) (lf 136349643374616) (lf 7674566190327676371080)) (node (lf 2214830097) (lf 14832803989) (lf 136354877866086) (lf 2214830097)) (node (lf 106114751783081) (lf 67077457854506) (lf 106114751783081) (lf 106114751783081)) (node (lf 4501284810151336165402) (lf 8389615675) (lf 4501284810151336165402) (lf 4501284810151336165402)))) (node (node (node (lf 1543626759) (lf 103916399599773) (lf 1007711) (lf 1543626759)) (node (lf 3691192343) (lf 14027432139) (lf 102266795671606) (lf 3691192343)) (node (lf 56628003266567) (lf 119311441666201) (lf 56628003266567) (lf 56628003266567)) (node (lf 133603213631667) (lf 1990771) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10403029131) (lf 532543) (lf 3350935) (lf 10403029131)) (node (lf 119307817394327) (lf 936862535504150670) (lf 133053390143546) (lf 119307817394327)) (node (lf 102816082665643) (lf 14832803997) (lf 102816082665643) (lf 102816082665643)) (node (lf 531458844581576742) (lf 139104664576213) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 1171471) (lf 1679561) (lf 131951059927056) (lf 1171471)) (node (lf 8117288054694580748428) (lf 16309215443) (lf 126458199326806) (lf 8117288054694580748428)) (node (lf 279249568330465294) (lf 15504007335) (lf 279249568330465294) (lf 279249568330465294)) (node (lf 16711606425) (lf 7986798647) (lf 16711606425) (lf 16711606425))) (node (node (lf 7674638256168252833928) (lf 1646665) (lf 105563585773596) (lf 7674638256168252833928)) (node (lf 4362346513) (lf 4353854988144777674774) (lf 138554572243056) (lf 4362346513)) (node (lf 106114751766673) (lf 7584194637) (lf 106114751766673) (lf 106114751766673)) (node (lf 102816351084699) (lf 2072701) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 11208351879) (lf 139101174472885) (lf 778303) (lf 11208351879)) (node (lf 5838921751) (lf 14832771277) (lf 1490998) (lf 5838921751)) (node (lf 127005875298439) (lf 1117012018828214424) (lf 127005875298439) (lf 127005875298439)) (node (lf 1089973376620331187) (lf 134706483716307) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 11476787339) (lf 516151) (lf 3342667) (lf 11476787339)) (node (lf 1269787) (lf 114912858284177) (lf 117660629778496) (lf 1269787)) (node (lf 11879686315) (lf 1135028616360984732) (lf 11879686315) (lf 11879686315)) (node (lf 12282388647) (lf 1135043461982863540) (lf 12282388647) (lf 12282388647))) (node (node (lf 5301723143) (lf 1630279) (lf 95667712540696) (lf 5301723143)) (node (lf 1812127759) (lf 1089988771796639890) (lf 138552827412566) (lf 1812127759)) (node (lf 792729753094504590) (lf 62129454243913) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16711688361) (lf 576527280676700248) (lf 16711688361) (lf 16711688361))) (node (node (lf 12013723795) (lf 13490512009) (lf 126454307012636) (lf 12013723795)) (node (lf 106113677893777) (lf 119311441649815) (lf 106113677893777) (lf 106113677893777)) (node (lf 132504104607913) (lf 139104127393965) (lf 132504104607913) (lf 132504104607913)) (node (lf 102816283967642) (lf 139104664527069) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 7305658333200028598407) (lf 139100905971869) (lf 8658067521) (lf 7305658333200028598407)) (node (lf 118207768879239) (lf 15906480269) (lf 136351656640566) (lf 118207768879239)) (node (lf 1384615) (lf 14161633435) (lf 1384615) (lf 1384615)) (node (lf 1482931) (lf 134156727763122) (lf 1482931) (lf 1482931))) (node (node (lf 13624500363) (lf 576496490592567328) (lf 85771570872336) (lf 13624500363)) (node (lf 102814874558603) (lf 1080978823360118928) (lf 136352327729216) (lf 102814874558603)) (node (lf 11879686285) (lf 1859683) (lf 11879686285) (lf 11879686285)) (node (lf 12953510069) (lf 8121147507) (lf 12953510069) (lf 12953510069))) (node (node (lf 113809185431687) (lf 113812943986823) (lf 113259898847256) (lf 113809185431687)) (node (lf 423372451980984334) (lf 16443416787) (lf 2031736) (lf 423372451980984334)) (node (lf 62125695688721) (lf 136905372803273) (lf 62125695688721) (lf 62125695688721)) (node (lf 1116992775226982552) (lf 16712114393) (lf 1116992775226982552) (lf 1116992775226982552))) (node (node (lf 14161436819) (lf 8560262142083443769480) (lf 100067235512366) (lf 14161436819)) (node (lf 160532187676712) (lf 118761685926038) (lf 160532187676712) (lf 160532187676712)) (node (lf 1466419) (lf 1974447) (lf 1466419) (lf 1466419)) (node (lf 68723570860061) (lf 139104597409980) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1204359) (lf 139101174472891) (lf 1056863) (lf 1204359)) (node (lf 117108525703317) (lf 13893197963) (lf 126455514972206) (lf 117108525703317)) (node (lf 1368103) (lf 136903762043093) (lf 1368103) (lf 1368103)) (node (lf 102816485367955) (lf 1974385) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 1138699) (lf 4362592315) (lf 3326211) (lf 1138699)) (node (lf 963853893275631750) (lf 14027448523) (lf 1523770) (lf 963853893275631750)) (node (lf 3154485291) (lf 14094516378) (lf 3154485291) (lf 3154485291)) (node (lf 2007221) (lf 139104933028083) (lf 2007221) (lf 2007221))) (node (node (lf 112711552966797) (lf 12953460897) (lf 113259361976336) (lf 112711552966797)) (node (lf 837755303000948874) (lf 133605092925651) (lf 131955220676686) (lf 837755303000948874)) (node (lf 8707709976289488486540) (lf 531481937547378726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711688375) (lf 7986896983) (lf 16711688375) (lf 16711688375))) (node (node (lf 7674638247921714299016) (lf 1035945575865450695) (lf 138548666662936) (lf 7674638247921714299016)) (node (lf 4362346525) (lf 1761367) (lf 138553901154406) (lf 4362346525)) (node (lf 97318524493969) (lf 67076786569258) (lf 97318524493969) (lf 97318524493969)) (node (lf 103916399648939) (lf 1007731) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 10134560903) (lf 139100906021037) (lf 1007679) (lf 10134560903)) (node (lf 5838675991) (lf 14832738507) (lf 105565330604086) (lf 5838675991)) (node (lf 100617059377319) (lf 136903762043033) (lf 100617059377319) (lf 100617059377319)) (node (lf 133602945163411) (lf 4501537042520553046098) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 11476770955) (lf 4228341807) (lf 3342661) (lf 11476770955)) (node (lf 10805780617) (lf 62127843434513) (lf 136351925076026) (lf 10805780617)) (node (lf 102815948431499) (lf 16980353229) (lf 102815948431499) (lf 102815948431499)) (node (lf 531458844581576726) (lf 139104664576181) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 3154255887) (lf 1745097) (lf 136349106503696) (lf 3154255887)) (node (lf 8117414157133615939732) (lf 14430134419) (lf 131955757547606) (lf 8117414157133615939732)) (node (lf 279249018239107086) (lf 1044962122311188646) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 12953493657) (lf 7986667575) (lf 12953493657) (lf 12953493657))) (node (node (lf 5570256915) (lf 14027399367) (lf 113260167282716) (lf 5570256915)) (node (lf 35736342700049) (lf 4353854987594686316566) (lf 136355683172466) (lf 35736342700049)) (node (lf 132504104607917) (lf 139104396091597) (lf 132504104607917) (lf 132504104607917)) (node (lf 103366643826858) (lf 4722929499901061333084) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 13355835527) (lf 106115557073053) (lf 576527830432333886) (lf 13355835527)) (node (lf 100615582834835) (lf 15906513101) (lf 126456051843126) (lf 100615582834835)) (node (lf 1035927981531660455) (lf 14832787659) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1089971177462849682) (lf 134706483585203) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13624270987) (lf 516143) (lf 3342675) (lf 13624270987)) (node (lf 3959660571) (lf 132505178579089) (lf 1572928) (lf 3959660571)) (node (lf 12684992683) (lf 6376054863) (lf 12684992683) (lf 12684992683)) (node (lf 12282388631) (lf 1117027414004367540) (lf 12282388631) (lf 12282388631))) (node (node (lf 5301985295) (lf 56630687948871) (lf 100065759117336) (lf 5301985295)) (node (lf 279240770828025870) (lf 5973385299) (lf 1884262) (lf 279240770828025870)) (node (lf 1450033) (lf 62129454243881) (lf 1450033) (lf 1450033)) (node (lf 16711688345) (lf 576527280676601944) (lf 16711688345) (lf 16711688345))) (node (node (lf 14161207443) (lf 14564335817) (lf 131951865233436) (lf 14161207443)) (node (lf 106113677861009) (lf 118211661586583) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030800529) (lf 131957301805228) (lf 132503030800529) (lf 132503030800529)) (node (lf 1548349) (lf 139104664395965) (lf 1548349) (lf 1548349)))) (node (node (node (lf 84122371432583) (lf 139100905906333) (lf 8658034801) (lf 84122371432583)) (node (lf 118209782161559) (lf 8707854109071898132620) (lf 138550679928886) (lf 118209782161559)) (node (lf 1450153) (lf 14765670602) (lf 1450153) (lf 1450153)) (node (lf 12685058227) (lf 133605831098546) (lf 12685058227) (lf 12685058227))) (node (node (lf 7453250302387237781643) (lf 4722659250934311682080) (lf 95667175669776) (lf 7453250302387237781643)) (node (lf 10537361547) (lf 1080978823360086160) (lf 138551351017536) (lf 10537361547)) (node (lf 15906250925) (lf 7718363235) (lf 15906250925) (lf 15906250925)) (node (lf 12282405017) (lf 8121147495) (lf 12282405017) (lf 12282405017))) (node (node (lf 113811198697611) (lf 127008023060679) (lf 117657945423896) (lf 113811198697611)) (node (lf 423372451980951566) (lf 14832836821) (lf 2064508) (lf 423372451980951566)) (node (lf 62126769446929) (lf 136905372803241) (lf 62126769446929) (lf 62126769446929)) (node (lf 1116998272785121432) (lf 136905574121688) (lf 1116998272785121432) (lf 1116998272785121432))) (node (node (lf 7748434236364146507923) (lf 1663051) (lf 102266258800686) (lf 7748434236364146507923)) (node (lf 1417385) (lf 118761685827734) (lf 1417385) (lf 1417385)) (node (lf 63225475784723) (lf 1892559) (lf 63225475784723) (lf 63225475784723)) (node (lf 68723839311901) (lf 139104597278908) (lf 68723839311901) (lf 68723839311901))))) (node (node (node (node (lf 1204363) (lf 103916399665309) (lf 1056831) (lf 1204363)) (node (lf 954862087519248530) (lf 113263389532298) (lf 131953073193006) (lf 954862087519248530)) (node (lf 56628003282983) (lf 119311441764505) (lf 56628003282983) (lf 56628003282983)) (node (lf 133603213615283) (lf 16175177905) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1812062219) (lf 4362592311) (lf 3350935) (lf 1812062219)) (node (lf 963870386017198226) (lf 14027448519) (lf 126456320278586) (lf 963870386017198226)) (node (lf 3959808043) (lf 1810525) (lf 3959808043) (lf 3959808043)) (node (lf 16443220149) (lf 136905641320661) (lf 16443220149) (lf 16443220149))) (node (node (lf 918820095555379338) (lf 106115489988768) (lf 117657408552976) (lf 918820095555379338)) (node (lf 121506572230805) (lf 118211795902611) (lf 136353267253326) (lf 121506572230805)) (node (lf 1433647) (lf 15638257891) (lf 1433647) (lf 1433647)) (node (lf 12282306713) (lf 7986896951) (lf 12282306713) (lf 12282306713))) (node (node (lf 7674638256168252850316) (lf 1035941177416278150) (lf 100066027552796) (lf 7674638256168252850316)) (node (lf 2214797329) (lf 4353854988144777773126) (lf 133057014022256) (lf 2214797329)) (node (lf 106114751783057) (lf 1941613) (lf 106114751783057) (lf 106114751783057)) (node (lf 103916399648923) (lf 8255332411) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 13355786375) (lf 139100906021021) (lf 974943) (lf 13355786375)) (node (lf 47832447000599) (lf 15906480331) (lf 113261912113206) (lf 47832447000599)) (node (lf 96218610196615) (lf 136903762026649) (lf 96218610196615) (lf 96218610196615)) (node (lf 133603213598867) (lf 4501537042520552914994) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624254603) (lf 516155) (lf 3211591) (lf 13624254603)) (node (lf 14563942553) (lf 114912858316945) (lf 138550948364346) (lf 14563942553)) (node (lf 102816082649227) (lf 14832738461) (lf 102816082649227) (lf 102816082649227)) (node (lf 531458844581478422) (lf 139104933028053) (lf 531458844581478422) (lf 531458844581478422))) (node (node (lf 5301739535) (lf 1745101) (lf 138548129792016) (lf 5301739535)) (node (lf 8117414157133615939724) (lf 133605092909203) (lf 133055269191766) (lf 8117414157133615939724)) (node (lf 11879702699) (lf 1908841) (lf 11879702699) (lf 11879702699)) (node (lf 16711688373) (lf 4722911483303528562776) (lf 16711688373) (lf 16711688373))) (node (node (lf 10403094675) (lf 14564270279) (lf 117658213859356) (lf 10403094675)) (node (lf 88521223381137) (lf 119311441748167) (lf 138554706460786) (lf 88521223381137)) (node (lf 132503030833297) (lf 139104396091565) (lf 132503030833297) (lf 132503030833297)) (node (lf 103366643826842) (lf 4722929499901061333052) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 13355901063) (lf 139101174472877) (lf 8658067577) (lf 13355901063)) (node (lf 118207768879251) (lf 14027432077) (lf 131953610063926) (lf 118207768879251)) (node (lf 1035923583082487942) (lf 14832787611) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1089973376486105234) (lf 134156727894226) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 11476885643) (lf 1581121) (lf 3219847) (lf 11476885643)) (node (lf 102814874558611) (lf 132505178546321) (lf 126456722931776) (lf 102814874558611)) (node (lf 15906218155) (lf 778327) (lf 15906218155) (lf 15906218155)) (node (lf 12282290327) (lf 1135041812513849524) (lf 12282290327) (lf 12282290327))) (node (node (lf 113809185431691) (lf 12027664488512367419398) (lf 102264782405656) (lf 113809185431691)) (node (lf 423355958903881742) (lf 14564368595) (lf 1966192) (lf 423355958903881742)) (node (lf 35737416622097) (lf 136905372803303) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711491737) (lf 136905641238745) (lf 16711491737) (lf 16711491737))) (node (node (lf 12013756563) (lf 15638077641) (lf 136349911810076) (lf 12013756563)) (node (lf 88521156264080) (lf 118761685926086) (lf 88521156264080) (lf 88521156264080)) (node (lf 7084346957107568115856) (lf 1974503) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 35738222026781) (lf 139104127525053) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 110511187370119) (lf 7084401006900703232156) (lf 8658034753) (lf 110511187370119)) (node (lf 118209782145171) (lf 1695823) (lf 105565599039546) (lf 118209782145171)) (node (lf 1384585) (lf 120960373571738) (lf 1384585) (lf 1384585)) (node (lf 16443154611) (lf 2007157) (lf 16443154611) (lf 16443154611))) (node (node (lf 86321394720907) (lf 576496490592469024) (lf 100065222246416) (lf 86321394720907)) (node (lf 12550643867) (lf 1728595) (lf 117661569302606) (lf 12550643867)) (node (lf 12684992653) (lf 1884387) (lf 12684992653) (lf 12684992653)) (node (lf 16711606453) (lf 8121147479) (lf 16711606453) (lf 16711606453))) (node (node (lf 783705509597364358) (lf 118210990497927) (lf 1245208) (lf 783705509597364358)) (node (lf 1318945) (lf 16443449557) (lf 131956831289446) (lf 1318945)) (node (lf 106114751783085) (lf 1080992019110232232) (lf 106114751783085) (lf 106114751783085)) (node (lf 67624059232283) (lf 8389615731) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 86321931657363) (lf 1486230763086635018) (lf 105564793733166) (lf 86321931657363)) (node (lf 1482921) (lf 118211594469526) (lf 1482921) (lf 1482921)) (node (lf 63225878470707) (lf 1892527) (lf 63225878470707) (lf 63225878470707)) (node (lf 106115557187765) (lf 139104060407996) (lf 106115557187765) (lf 106115557187765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a279c2cb05ed 0x11fa27ac44902b6 0x110a27bc15b02ba 0x10f627b843d02b2) (w 0xd0a27bc27504a1 0x1340a444f9877a 0x13541a884da89f7 0x5760ae823e89fb)) (q (w 0x37227fc30b04a1 0xa2c27b45018456 0xabc15982508a07 0x141e0ac823e8a0b) (w 0x132a284c09b05f9 0x1342285c3bd077e 0x143628584e30792 0x143e1df83cd0935))) (q (q (w 0x143c26883c10921 0xa40bc81448a1f 0x40c019805d00ae 0xef41e084948053) (w 0x126c1e584e282f3 0x49c0a4417982f2 0x3ae07584488a23 0xee2289c18f0011)) (q (w 0x9d417e4515834a 0xd441ea451784da 0x146e1de84170a33 0xfea28ec19b0321) (w 0x12d228fc135026e 0xe941cd452181e2 0x14960e681028a47 0x8f2293c35b07b9)))) (q (q (q (w 0x2f40044225844a 0x106c26e45298172 0xffc09e82468a57 0x744292452d842e) (w 0xcb414083228a5f 0x13fe18384fe8a63 0x11fe258838108fd 0x85c299c15f048d)) (q (w 0x14de19682508a6b 0x14e626483bf09b5 0x40a29dc15f0205 0x85c123453d83a2) (w 0x128c1df84ac8a7f 0x3ec21384288a83 0x109e0b1853a81f7 0x136a214c20503dd))) (q (q (w 0xe6229dc4930782 0xe941ee4543874a 0x151e20b84da8a8b 0x136a2a4c41d09b5) (w 0x14fa2a5c4b5083e 0x13742418103084e 0x15360b682468a7f 0x8bc23e454f842e)) (q (w 0xa1418e447d846a 0x7e40fb84788aa3 0x15561ef84148aa7 0x1bc17180c7010d) (w 0x21e19b84c880df 0x52a063c33d09b1 0xf0c26742e3846a 0x2d423945578792))))) (q (q (q (q (w 0x152426b4559894e 0x7fc0c081ec8a93 0x15760fe823a8ab7 0x157e0fd812703c5) (w 0x158607e810103b5 0xd8a2b1c1ef0949 0xb0c17c456586d2 0x5de08e817685f3)) (q (w 0xfb208ac11b0229 0x48413d43ed86d2 0x146620285188acf 0x15a60cd81a103dd) (w 0x7bc0f981350261 0xfc61b483f08ad7 0x8ea2b6c17b0359 0x4240a6456f83ea))) (q (q (w 0x15ce0f984a48ae3 0x52a2bac3390981 0x4240d545778212 0x15ee1cf83f88af3) (w 0x13ea0d5c17f0355 0x13d40a444fb89ea 0x15fe19485368afb 0x15f42414581863a)) (q (w 0x104c2b8457d8826 0x160e16f83b48ae3 0x15ea2c2c08b0359 0x11222bdc38d06ce) (w 0x3041904587809a 0x15c602585708b13 0x7ba2c5c2e107fd 0x8141fe456f8ade)))) (q (q (q (w 0x121c0ab844a8b1b 0xf5618183d48897 0x163e0a381590895 0x1462225c43d0895) (w 0x96417e4519881e 0x164e16583248b23 0xf422cac1fb08d5 0xb74128459786a2)) (q (w 0x4c00c82aa8b33 0x167613082fe8b37 0x7722cfc17b0371 0xa3419041dd81fa) (w 0xf740d283b68b43 0x169608483448b47 0xd7a2bdc57b06c1 0x14422d3c3dd0242))) (q (q (w 0x46c08b45a98826 0xf4a2d5c1b9022f 0x91a2d6c39b073e 0xdfc19f45af8342) (w 0x16ce1a885a48b63 0x16d61fa81a70771 0x76a2d9c40f0b65 0x6e20edc247023a)) (q (w 0x62c0f945b78316 0x16ee10081f08b73 0xfe22dec2df07f1 0xb2c17d45bf874a) (w 0x142627f85088b83 0x8ea2e1c2e1072d 0xf722e2c40d0802 0x9bc17d41218242)))))) (q (q (q (q (q (w 0x168419245c785fe 0xcdc04680d88b43 0x172e0c5839c8b93 0x17222e6c3bb0829) (w 0xe414345cf816a 0x15722e8c321063a 0xe541da455d8836 0x107c11d45d3833e)) (q (w 0x17562108414883f 0x36a2ebc39f079d 0x2d406c45d9809e 0x62c1cc45db845e) (w 0x177e02780dc8bbb 0x1786119809301b1 0x17222f1c25505d5 0x10b412445e58166))) (q (q (w 0x10b61f184148493 0x13e22f3c23308f5 0x8cc2c244f986a2 0x17a611981ac8b0b) (w 0x17ae17b801705f5 0x17b62f5826705ed 0x17be14c828f0639 0xe622f8c25505cd)) (q (w 0xf722f9c3a90306 0x22c06c45f586ae 0xe740cf83b88bef 0x10741e745f9872e) (w 0xc921e7c351077a 0x106420a45fb8186 0x17c61e485f08bfb 0x16d2225c2370895)))) (q (q (q (w 0xf8c2af45b585c2 0x173e11785ce8abf 0x10522ecc3390bb1 0x109400045ff879a) (w 0x10dc2118000884b 0x108e21584248003 0x1782212c2db0ba5 0x8b42af442b866e)) (q (w 0x10de07085ce845b 0x4c22afc3350be1 0x1e42b545cf806e 0x7e411245d3800e) (w 0x17861418322844b 0xe722e1c2d90b85 0x17a22f8c39905b6 0x5041ba46018126))) (q (q (w 0x854123460387fa 0x10d621184348c0b 0x1722303c3c10829 0x8141ff460981c2) (w 0x183604980dc8c17 0x17a307c3e90829 0xafc190405f8062 0x15aa308c2e90166)) (q (w 0xcf41c646138316 0xc0c04682e88c2b 0x18661cf838c8c2f 0x105206bc04f01ad) (w 0xf9c20a461b87ca 0x187e19e83428c3b 0x18860b68201048d 0xfe2311c08d01b9))))) (q (q (q (q (w 0x18961d786038c06 0xbea313c0b30645 0x69c1da4629857e 0x18ae00a82fe834f) (w 0x69e1fc81a707fd 0x69c2dec2dd0b79 0xeac16283968c5b 0x18c61d683988c5f)) (q (w 0x18ce131809b05fd 0xfb2148c29100c5 0x8140f843ed8742 0x18de05f81ee8c6b) (w 0x652131c26305f9 0x18e60f981f1033a 0x18a22e9c07b0ba5 0x22406e46298112))) (q (q (w 0x1e414383228c77 0x18f62e882d3000e 0x18fe197832b04a1 0x15ea320c36d07f1) (w 0xc8419182bf04fa 0x6e40cd81968af7 0x97418482fc8c87 0xc2418282508c8b)) (q (w 0xc441878250860b 0xb7414984f6861f 0x13de05c83208623 0x7b40f880770329) (w 0xd7c07f83b68c8f 0xede168839c86bf 0xdc61b8816f0711 0x16fa324c14107f9)))) (q (q (q (w 0x17bc182464b865a 0xa4c128464d8596 0x19460c581ee8c9f 0x192e182864d0c95) (w 0x16fa326c36f07f5 0x15fc329c25106da 0x189412846558592 0x195e31f83228c4b)) (q (w 0x7b2040c08100f9 0x5ac2974659840a 0xe5a32dc205048e 0xb4427b43a7874e) (w 0x13de127837485a3 0xfea32ec50d0829 0x98417e465f827a 0x198e09781f08cc3))) (q (q (w 0x36a1f8c3e107e1 0xf0c30e466580aa 0x199e05f81f08c3b 0x19a616f82d7072d) (w 0x1812335c18703d9 0x63c0f7466d82d6 0x61c1d483988cdf 0x7c403b81ec8753)) (q (w 0x19ce01880088ce3 0x124a2cfc59f0925 0x4242cf46758372 0x103c209814b0722) (w 0x44155414b8816 0xd8a2cfc2610b3a 0x16c1554677824e 0x15fc190467984c2))))))) (q (q (q (q (q (q (w 0xdf428c84d48cf7 0x28400445198aea 0x19fe043867d813e 0x17a340c37d0ae9) (w 0xc9418882ab0b3e 0x17e17b8381063a 0xd7e2d1835f0b4d 0xc822d1c61907b9)) (q (w 0x304004468385ba 0x1294343c0c30d0b 0x2cc31f8471045a 0x1604192831d09ba) (w 0xbfc2ce82590552 0x15d41c08483010e 0x167c18885ea8d13 0xc6403880c30012))) (q (q (w 0x1a2e3448575010e 0xc04182851909b5 0xc9415482f70a33 0xde426b80870b42) (w 0x15c00442a98aea 0x17c155859f0d1b 0x15d404382f30622 0xaa418c868900e2)) (q (w 0x11c411684dc80bf 0xbdc12c863f0afe 0x21c34584a500be 0x2cc2ba83810906) (w 0x14642f5405f8552 0x154418e80090502 0x1a24154807100be 0x15d4043837909ae)))) (q (q (q (w 0xda431684dc80bf 0x13d40a542a986ce 0xaac2cd86790096 0x5041ba814b852a) (w 0xe8426e81a707fa 0xafc26d83cf073e 0xbbc18084d90586 0x120c18d838505e2)) (q (w 0x17c16580c70702 0x15d41be84d5010e 0xafc0a583f8834f 0xc6c17882ef09b2) (w 0xb2c06383810906 0x15d41be84d500be 0x186404381a7060a 0x136415f840b081e))) (q (q (w 0x135402f82cb018e 0x52e043857506fa 0x135408281090ce9 0x15d41c0848306fa) (w 0x103c1c8817b068a 0x31c26c82bf0816 0x1354043805f0596 0xd8a179c57506fa)) (q (w 0xe8c12480fb024a 0xd4c1c8838d0332 0x13741b482f306aa 0x69c18282890296) (w 0x136415f840b081e 0x31c1c0848305e2 0x1354043805f0596 0x11220a5c57506fa))))) (q (q (q (q (w 0x49c12882af09f6 0x30c15584a504ea 0x120c0a580090062 0xb342ba84130702) (w 0xc6c04382ef0586 0xaa41b0414b80be 0xc8c13e8281060a 0x52c34084d5018e)) (q (w 0x21c16585750816 0xde426b414b80be 0x52e2ba814b0333 0x69e1b386770949) (w 0x124c2d985a309b5 0x16a425280c30cfe 0xacc22484f5009a 0xafc205840f04ee))) (q (q (w 0x120c02f82cb09b2 0x21c2ba825905fa 0xaac00886728493 0x96417e82490513) (w 0x21c02f82cd0aea 0x15d417a82888493 0xa26043805f059a 0xac06181a70539)) (q (w 0xa2417e82610012 0x94424182cd0816 0x135416580c70492 0xc8c1bc84d706fa) (w 0xb0c0a585750702 0x352015c08700be 0x129405f847101c6 0x13d4044804d0b52)))) (q (q (q (w 0xa9c15782fd0892 0x31c12482510056 0x135c26a84830166 0xde41be83810646) (w 0xb0c16585750826 0xae0a5808700be 0x169206ac575054a 0xd3c26a8483018e)) (q (w 0x35413d837d0702 0xbf433f800d0926 0xa14128800904b2 0x103c0a5802b0502) (w 0xb2c16182cd0aea 0x1292006c08700be 0xe0424181270c72 0x21c16582cd0aea))) (q (q (w 0x48c02f800d062e 0x9642b882aa8057 0x13541c084830afe 0x3418a857506fa) (w 0x137206ac08700be 0x102c01580d50aca 0x15d41bc84d70352 0xfcc1fa80288057)) (q (w 0xf740e281c90cfe 0x13f418281bf05fa 0x17c18b8531069e 0x15d4006857f04b2) (w 0x15ca014c4d7010e 0xe44091812702f6 0x31c207834481ab 0x1354043805f0596)))))) (q (q (q (q (q (w 0x40be83908297 0x103c092812901f6 0x31c26c82bf0816 0x41c043805f0596) (w 0x1a32000c4d50216 0x17c166857500b6 0x42be80fb810e 0xd0c12b842f0862)) (q (w 0x120c014814b0216 0xde41c0804b09ae 0x15fc13582590556 0x124c14f8337081e) (w 0x135416580c70056 0x3418a857506fa 0x15f2000c08700be 0xafc205840f01aa))) (q (q (w 0x31c006831709b2 0x1354043805f0596 0xdf407d804b0906 0xa62ba81990aea) (w 0xd7c26b83ed09b5 0xaac12c82ef06f2 0xb0c20584050052 0xdf4165832709b2)) (q (w 0x17c00683150aea 0xe0400084dd010e 0x3540a440018aea 0x1341be84d5018e) (w 0x103c209848309ea 0xb2c26c82bf0816 0x112415884d7062e 0x3414982510566)))) (q (q (q (w 0x4043805f0586 0x62ba83810aea 0x942006c28b0571 0xb6432740298d06) (w 0x642015c3250646 0x17e1ce8397033e 0xbfc17d826f04cd 0x356165839c810f)) (q (w 0xb2c1cb819f0739 0x3ec0c8839c81f7 0x168401441078596 0x167416b82fc8053) (w 0x49c252410b84c2 0x4a612e8250824b 0xf20a5c1170c85 0xa20bec1370286))) (q (q (w 0xa617f82fb04ba 0xc8a0ccc37d067d 0x69e2fd82d305b2 0x19ea124c10909a9) (w 0x6ba12bc2510592 0x9bc134408f811e 0x9ae1d285dc84cf 0xa2622385c90871)) (q (w 0x1112149c4190859 0x37214ec055009a 0x92424942a580aa 0x24c1e682e88493) (w 0xaa61658396854f 0x179a158c2330925 0xb841da42f3846a 0xf421a2c3ff07f6))))) (q (q (q (q (w 0x40a1a9c411080e 0x101c2cb43558256 0x2640dc43618822 0x17c428a43858222) (w 0x6840f643918732 0xfb610686468747 0x2c2202c58b0769 0xdec1ba440b803e)) (q (w 0xff41fd81310532 0x19241fc440f8a3e 0xd861d08360885b 0xeca1d1c19b0745) (w 0x168414343b3880a 0x4440dc4287864a 0x15a40ca81ee880b 0x10c61bb833e885f))) (q (q (w 0x123a21cc3a507f5 0xcf424a444584aa 0xfec14c837489f7 0x15960d2851987fa) (w 0x91a19dc33b06c5 0x17ac0514571840a 0x2f4191457385f6 0xaec12582bc8aeb)) (q (w 0xaf612782b88577 0x199a2bec0230161 0xcc407b458b841e 0x31601c80c48b37) (w 0x167e1d8820907f5 0xff22d1c2b704a1 0xb4024421b8436 0x9cc034806501e6)))) (q (q (q (w 0x151c26e402d8496 0x14ae29584b484e7 0x151e256830308ad 0x169624d830308a9) (w 0xc0e26d830308bd 0x67c1ca807b032d 0x67e18184c8832f 0x9c617b82710bd9)) (q (w 0x7822d4c0e10bed 0x12d20fdc1fb016a 0x106c11245b381d6 0xdc615a8370844b) (w 0xa9a1f8c41907e1 0x28420242a7866e 0x177619b860c880b 0x141a2f3c3e90ced))) (q (q (w 0x105c2e64227844e 0x17de19b86168bdb 0x188a306c2290291 0xcd41734337866e) (w 0x35e19a80d68c2f 0x15ea19ac2290a0d 0x14054450787ca 0x8cc2ee40a7814e)) (q (w 0x89e21082268153 0x17f21efc3df0bd9 0xf0c30d457b87c2 0xcd621083348bbb) (w 0xdd22f6c3c50c35 0x7fc1dc45fd826e 0xee41cc4619840a 0x44315461b8be2)))))))) (q (q (q (q (q (q (q (w 0x18ae0dd81028c47 0x95430b462d8382 0x104c20885e28c2f 0x95c2bf85e08827) (w 0x112415684c084af 0x109e0dd8426855b 0x1222f0c2db05f5 0x6cc0f640498536)) (q (w 0xa6e03881ee8367 0x156c2e7c5cf03dd 0xe422adc1ff0202 0xdbc1ff45e38316) (w 0xdbc1d9864c8c73 0x62c21883908767 0xdec11a84828c93 0xc5618a82f68c9f))) (q (q (w 0x54a023c0470289 0x60408141458366 0x199e1c0848e8367 0x17aa1afc2e106bd) (w 0x2fc19146738596 0x19de1cf82a88ceb 0x7c233fc0c303e5 0x6ce0f981b30416)) (q (w 0x1592340c18b03d9 0xc5c1fe45658202 0x9bc2cc4683884a 0xe5a2ccc2fb05fe) (w 0x188a344c3fd062e 0x13dc1da46238596 0x7ca27bc519068a 0x4f41a2468b80e2)))) (q (q (q (w 0x73c081413d89ee 0x724081468f83a6 0x4c2349c1bf0d23 0x164a34ac13706fe) (w 0x19c234bc0370076 0x70408146998256 0x78e11781e28d37 0x1362288c22f0a21)) (q (w 0xcf42f3469d87ca 0xb5e16b85d08d3f 0x74c0e7836f0205 0xf2c08481aa8d43) (w 0x74c08141ab8462 0x1a961bd84828d47 0x1382353c2b70afd 0x22c22e46a98796))) (q (q (w 0x1a9c2cd46ab8126 0xfec1ec8389048e 0x1a3c10b816d03aa 0xf1c0d6459b8d42) (w 0x49c24541ad82fe 0x85c2cd83fe8d4f 0x128a2cdc6a10d1e 0x1242350c457011a)) (q (w 0x1aae3558455011a 0x522073c0e70891 0x138a356c04d045e 0x1ab2357c49b0212) (w 0x166419046ad824e 0x13ca358c2cb0b42 0xa8a359c26d04ea 0x8bc14942a38672))))) (q (q (q (q (w 0x78611781e08527 0x18c211cc1590471 0x42404746b5830e 0x1ae6074823a8d6f) (w 0x1aee29583b10a95 0x117a35ec0550981 0x155426c46bf8116 0x8bc20a455589ba)) (q (w 0x1b0e00084148d83 0x12e2362c0b503c1 0x91a21ec58f087a 0x62c1cd416782ce) (w 0x1b1e2d881308b1f 0x772364c16b048d 0x6140f741dd8202 0x106c117823a8d97))) (q (q (w 0x2d4237441b83f2 0x1b3e1f186c08d9b 0xf4a368c22f0d85 0x8bc0fd46d3833e) (w 0x4ec06441fb87c6 0xf9e1f386d08277 0xf7236ac3a507f9 0x8bc2d446d787e6)) (q (w 0x10742cb45a9816a 0x8960ac82248b2f 0x64236cc2170d1d 0xd041a6419180f6) (w 0xd3615a85a28683 0x133a2d1c22f0c39 0x25400444cf8776 0x18761f486c0812b)))) (q (q (q (w 0x4041d8819d0a31 0x1b761d885188db7 0x13b21dbc18d076d 0x6ca36fc3bf078a) (w 0x4d411141b3817e 0x1802370c1ef03e6 0x1b8e0bd8601879a 0x1272372c04d0875)) (q (w 0x106426b46e787c2 0xf341e484948dd3 0x173e2e781ec8dd7 0x183231cc21d0c71) (w 0x8ac11f460d8246 0x4b609681f08ddb 0x87610e8041019d 0x1bbe19580850195))) (q (q (w 0x1bc605d80b70011 0x1342379c03f00c5 0x22267c6df099e 0x13aa268c33f0226) (w 0x61c0f746df87c2 0x132c1e58490830f 0xf1427044918dd6 0x1bca2abc5570996)) (q (w 0x4fc06546f58046 0x4cc08146f78442 0xf1c1e184948df3 0x1bec35484988df7) (w 0xf941f484aa8933 0x1bf610b83b28d53 0x146237fc3e90959 0x1762109c1010426)))))) (q (q (q (q (q (w 0xf8425745d9816a 0x154250470187d2 0x3c42ec84708e07 0x38c23845d981be) (w 0x1c161df84c681c7 0x1462366c6cd0945 0x8043644707875a 0x10de21b85408e13)) (q (w 0x199625f86cd0cc9 0x1102366c055066d 0x1c1425f470b809a 0x184630880d88e0b) (w 0x16da37ec1010df9 0xf94277470d8022 0xfa425344ef87c2 0x19a633485f88e1f))) (q (q (w 0xd2428a82df09e5 0xb7e16583910736 0x145412782e10ba1 0x854122813a849f) (w 0xb86079866c8277 0x145625383bd0959 0x1382336c34b067d 0x13b2270c3bb077a)) (q (w 0xf0c14947118786 0x6e403d80288e27 0x190c0dc80770c86 0x138c38984e88053) (w 0x190e25684f109da 0x1386270871109c5 0x10520c0c1810ab5 0xf0c26f455b89c2)))) (q (q (q (w 0x182a389c4e70e23 0x18bc1894715862e 0xbec17f826f0692 0x197e32f85188e2f) (w 0xbec17f826f0625 0x160c2f083b484df 0xed609b87148627 0xc4e189859907f9)) (q (w 0x7ba2c1c33f0bc5 0x62c34085cb076a 0xef436143b5840a 0x137c1e484cc8bc3) (w 0x1c6638084148e2b 0x131a2a6c2150a99 0x12238dc44d00a2 0xfac38040498286))) (q (q (w 0x10f60a3843c8287 0x1bf22b2c1a10ac9 0x1cc14d46fd8b36 0xb6136802c8537) (w 0x23a1d9c1010765 0x8c42bb408f8782 0xa9619c82a48aef 0x1762118c2310361)) (q (w 0x8d406d4339845e 0x6b611781ac8bb3 0xaf238ec2350549 0x4dc08142bd849a) (w 0x1441df84468e3f 0x1132028c7050e36 0x1442223c447077e 0x1c16266844d82b6))))) (q (q (q (q (w 0x1c141df844d09d1 0x1462a08051088e 0x8141d981810d35 0x8d42678554888f) (w 0x117c2908470889b 0x7ba290c08d016a 0xafc0c5858f0b6a 0x2d41748611094a)) (q (w 0x150623880d90166 0x150402680f30891 0x67c22f808d01ba 0x14e4264823501be) (w 0x113a2c7c1c3089a 0x70c22f444f87c2 0x16d606f80dd011a 0x60431a85fd0689))) (q (q (w 0x12942988205088e 0x11c42e480b50166 0x112407a80f308be 0x16d402a804d0982) (w 0x111e06f81470992 0xd1431a81c10e3d 0x8d422345b5840a 0x148406d44478b1e)) (q (w 0x1b4a290c0df01ba 0xdc207839f0386 0x8140c5868103de 0x2342a045fd89b6) (w 0x3d4079819f08be 0x1294290804d0892 0x8d406f82370bfa 0x111e264858f088e)))) (q (q (q (w 0x1486264833708bd 0xc8418e818d0189 0x14e4223418d873a 0x151c2514447838a) (w 0x163e07084788a83 0x17f610081ff0205 0x11322edc0e10bb5 0x4f4123444d838a)) (q (w 0x111c22686118376 0x1c1610b81028da7 0x11340dd81c10da6 0x1c6e2a7869a8da7) (w 0x111c22681bb0da6 0x4cc316444d838a 0x1b3c25246d38d02 0x91c369853909ba))) (q (q (w 0x12ba369c44d088e 0x90436943f187e2 0x18b6100862c8483 0x1a8438180e101b9) (w 0x146c253837d046a 0x115c25484af095a 0x11a40e184a30a8e 0x16bc0e08103042a)) (q (w 0x1b4c22382410c5a 0x1b4c31687010d82 0x118c21b847688af 0x3843324437877e) (w 0x70c22e846f06fa 0x85421b850d0822 0x7042d784570206 0x111c120862d0386))))))) (q (q (q (q (q (q (w 0x192425242418da6 0x1c6221bc44d0482 0xddc2864457845e 0x1134120864908ae) (w 0x1be41234241886e 0x10de0dd82050d02 0x70421b861d0949 0x115e2238241089a)) (q (w 0x40c1be816b00a1 0x6ec12384570a1a 0x113412081c1086e 0x6ec0e08705088e) (w 0x9040dd871b0482 0x13f41a94051888e 0x136426b83a107be 0x16407b424189ba))) (q (q (w 0x7c406180bf0012 0x3de0958699028a 0x40c07b85a30959 0x70c12084ed09c6) (w 0x120c0e081bb048a 0x144241837f00a2 0x9061008102828b 0x10541a9c22f0949)) (q (w 0xf7e27784cf0743 0x1a940a281c10bfa 0x80434d414580a2 0x120c21385af048e) (w 0x11220a2c051028a 0x5141ef40e381c6 0xf7e2d885e2828b 0xe0425044478906)))) (q (q (q (w 0x150435082eb04aa 0x143411784a3094e 0x51402884470906 0x1442238701082a) (w 0x14ca0a2c1450a1a 0x70c0a24447842a 0x516028848306fe 0x1552226c0e108e1)) (q (w 0x115e241823509c2 0x62c19f81810c35 0x3dc081445788ae 0x7040dd824701ef) (w 0x7040dd8241084e 0x129a120c1c308ae 0x12bc25584a906c2 0x9043808415045e))) (q (q (w 0xd86120864309c2 0xf4220ac3bd09a9 0xcfc0a283510cee 0x1b04253436186c2) (w 0x1054120870106c2 0x12a41de86c086c3 0x904380836109be 0x2cc358424189b6)) (q (w 0x13bc2e684d886c3 0xc721e8c483046a 0xd2417f44278596 0xb7c12781b5072e) (w 0x9040a2837d0596 0x136c120837f07a2 0x13bc327855a8483 0x93e12083770482))))) (q (q (q (q (w 0xb2c0c685c30bf1 0x93c2c18145067e 0x2241b080da831b 0x1124327804d01ba) (w 0x93c241818d01e6 0x51606f8241028a 0x7040c6854d0c55 0x9041bb8241028a)) (q (w 0x114a0a2c24106f6 0x121c1a881c307aa 0x121402884810912 0xc4a0c6c4e100a2) (w 0x1c7c32c81b50d06 0x13dc1a280fd06e6 0x3f610281810b6a 0x4c20c0c145031a))) (q (q (w 0x7bc01b833f076a 0x6040c6c18b0d02 0x18aa0c0c145040a 0x63410281c10766) (w 0x6060a282050302 0x6ec0e181c101ed 0x6040a28205048a 0x3de0a282050c22)) (q (w 0xcfc318812b0d35 0xdec07b818b0d02 0x3de0a282050302 0x135426d83bd0c1d) (w 0x60607b847d094a 0x12920c6c3530cb9 0x3dc0c6824187d2 0x156c07b8352831b)))) (q (q (q (w 0xe82122c0f70d52 0xd442eb424f81ee 0x93c37f870f0552 0x9140c6833f01ee) (w 0x13541de84da848b 0x141a122c4d7048a 0x36423880b30662 0x94c17e80890bb6)) (q (w 0xcf40e1834308be 0x135427e84d9045e 0x37c1228301094a 0x3dc0a2818d09c2) (w 0x3540da82fa81ef 0x63419f80f70596 0x14fa07bc2450602 0x135c07b81bb0382))) (q (q (w 0x5140c0814707d6 0x3dc1bd818081ef 0x606028848281ef 0xbfa07ec14501fa) (w 0xed41a4867d0726 0xdc098840f0302 0x3f40c5868103de 0x3f60a280f7040a)) (q (w 0x53404481050051 0xdf426080550e3a 0x1294117812701be 0x18ec38b40298906) (w 0xdf426080550596 0x129411780290386 0x37c07e848300a2 0x10da014c14501ee)))))) (q (q (q (q (q (w 0x814123813d0382 0x70438240518376 0x14440dd8155048e 0x12941be84c100aa) (w 0x3dc01480510906 0x85c3644029828a 0x3dc1bf802880a3 0x1292014c0f706ee)) (q (w 0x45c2db40f78d5a 0x41605e865681fb 0x94208bc12f0cfd 0x7ca09ec2590a62) (w 0x62400441458c1a 0xfa424f418183de 0x7ce162839a831b 0x602122c3310641))) (q (q (w 0x1e41ce41818cc6 0x9f4151407780ee 0x7ce1d581f280f3 0x69a10fc21f0a31) (w 0xc720d3c0070186 0x69a127c5d10506 0xd7c2d342df850a 0xc6618c82aa8627)) (q (w 0x122a094c12909e5 0x13aa116c467045a 0xbf21a1c41d082e 0x13a2008c0150022) (w 0x136a00ac4170832 0x117a1a2c4930c0e 0x38422c40e781ce 0x3a422840e188d6)))) (q (q (q (w 0xa4e000829286a3 0x3b622f80ed0891 0x12da1a9c5af0205 0x15da1afc4bb077a) (w 0xf2c247415b82b6 0xd0c27843618986 0xd4607283508687 0x137a1b4c36909ad)) (q (w 0xa429d4393877a 0x4fc1fd43a18002 0xeae12f8508827f 0xece25a80e508e1) (w 0x13a206cc00101b1 0x25c05843938726 0xf2c24943b580fe 0xf5604580d887a3))) (q (q (w 0xd0a070c35101c1 0x41a24015802a 0x36e00080da8687 0xd1601f80410261) (w 0x13721a8c3d109a9 0x2cc06d436986d2 0x105e097800887a3 0x106626f8109092d)) (q (w 0x36a21bc6e909b9 0x158428c445180aa 0xdc3404453840a 0x27c00444578ca2) (w 0x37204fc1b9080a 0x417340dd8002 0xbae00082ea85cf 0xba2176c00105d9))))) (q (q (q (q (w 0x415042e98002 0x101600085008543 0x168a22ec0010bfd 0x42bd44638002) (w 0x11be00085dc88cf 0x187223ec0010bd9 0x42d444818002 0x121e00086ce890b)) (q (w 0x1762244c0010bbd 0x42ea44a18002 0x600080288947 0xb9a014c0b501b5) (w 0x42411844ab857e 0xe9429386528463 0xa8e12a82a2895b 0x12fe25f8601091d))) (q (q (w 0x132e26586010929 0xbaa22ac60108a9 0x13406e42eb84aa 0x5262038148899f) (w 0x137e10281cf0c8d 0x74c26f81cf06a9 0x1016045840486ab 0x8fa271c03f0195)) (q (w 0x120a208c4110806 0x22424444ed86fe 0x13f619a84ec89df 0x292280c0a10cc1) (w 0x19e2283c003000e 0xc4403545098502 0x8a4251406b8162 0x1e603c831c8947)))) (q (q (q (w 0x12220c4c1890d15 0x1aec081451b880e 0x108425a452787ba 0x14ce1bc842189ae) (w 0x135426c81ab0925 0x14fe10681028357 0x1506295859f07f6 0x31c1b1435d86ba)) (q (w 0x31e09384d50802 0x40a093c20d03e1 0x48421683638342 0x6fc08143fd87fa) (w 0x6ae34981aa8a8f 0x69a2a6c5330981 0xfcc31e41a78076 0x72428e4555874a))) (q (q (w 0xe5c0cd807b0206 0x6ac2a5852b0a86 0x120c21883770a96 0x6ae252842106f6) (w 0x191a0d3c1a7081d 0xfdc0d383a30d22 0x10842aa836f0c7a 0x69e29585330a96)) (q (w 0x6ac0d384ab072d 0x14ac201836f0aaa 0x10c42a583010a66 0xddc26a84c904aa) (w 0x15020d3c54d0842 0xf6c1fbc54b023a 0x6aa207c1a70a96 0xe9421c84ab8272))))))))) (q (q (q (q (q (q (q (q (w 0xe2420784a5018e 0x93413c8309034e 0xddc2a5852b0496 0x31e210837b0906) (w 0x14ac2bf842d0355 0xe9434f84d8834f 0x152c29584a5034e 0xdec241837709aa)) (q (w 0x152a0d3c0c70842 0xe1c1fb41ab87b6 0xd741c443098842 0xb5a1aec4210a96) (w 0xd741b6825105ba 0x31c0d381ab0612 0x31e21085330a56 0xf5c13c853707f1))) (q (q (w 0x16f4210854b0712 0x69e29580c706ce 0x14ac18484ab07f5 0x31c1b381a707b6) (w 0xad416b40c78a96 0xc442108533069a 0xe7c30a41a7818e 0x100418e83f9057e)) (q (w 0xae414a800d0806 0x14cc15e865309b2 0x362a5852b0842 0x10840d3837709aa) (w 0x31e06382750622 0x146a0d3c347067d 0x9c41ee41ab811a 0x174215ac5f504f3)))) (q (q (q (w 0x341c442b986da 0xffc1bb813909aa 0x14ac125832d06e2 0xaf61fa83dc801b) (w 0xb5e21080550d49 0x149a16ec6d70711 0xd6c16e816f02ea 0x152c196832904a2)) (q (w 0x5be29580c70842 0x9441ad817705b9 0x10842a5832d0652 0x5be0b7852b018e) (w 0x7c20bac2d70a21 0x4cc0ba84a507a2 0x101c241816f057a 0x55419883b305ae))) (q (q (w 0xca4128835b05ba 0x31c210854b065a 0x5be210837b0a56 0x22404985170991) (w 0xbf20bac407054a 0x117c0d584c909de 0x120c0ba84930396 0x1124136840706f6)) (q (w 0x31c2a58421056e 0xecc128816f02eb 0x14ac19683310652 0x934256863c82df) (w 0x5bc29585330496 0x5de21080c70a96 0xebc1b7800d04a1 0x14ac0df83dd0206))))) (q (q (q (q (w 0x1084063854b0392 0x195430f84d8801b 0x5dc006834f00f2 0x135412a80a90926) (w 0x108420182e506ee 0x14ac0b782d70a96 0x9441ec864080f3 0x341ab82710586)) (q (w 0x1084063816f0a66 0xe22006c52b0a96 0xdbc1ff813902ea 0x341ad81bf0206) (w 0x14ac2a584210392 0x3603c84c902de 0xddc054c33d09a9 0x100c200838d02eb))) (q (q (w 0xff429541778842 0x5d421041ab818e 0x17a4314838e82eb 0xafc2c48572837f) (w 0x5d4081838d03ae 0x6fc0bf84a5041a 0x3424984030802 0x13641d8839f018e)) (q (w 0x1e426481ab074a 0x362a5852b02de 0xffc15c82bf02ed 0xe7c1d284d9001a) (w 0x152c21085330356 0x12d2006c52b02de 0x86a03cc45f01d2 0x1e40eb81030d76)))) (q (q (q (w 0x108400683b30c72 0x15340b7852b0a96 0x1b0a063c6c3001b 0x8ac25a416f87ca) (w 0x7c2063c0c702eb 0xf8436141778406 0x6ae03d819482ff 0x6fe29780f50e11)) (q (w 0xe6a10dc1010db9 0xe72115c58d062e 0x1be2138c1ef062e 0xc82152c247023a) (w 0x22062c31d018a 0x60433882b78186 0x4bc34242b98222 0x4440c082b98572))) (q (q (w 0xaf4104853e857b 0x4341b142bd821a 0x5d4072855c821b 0x80425c82bd09d6) (w 0x436086820b08ea 0x60608681110301 0x5600681c50029 0x4440c0810d0571)) (q (w 0xdfc389816e821b 0x714000416f89ce 0x3410280148303 0x101c0c08174802b) (w 0xaf62a480008573 0x340b742d7838a 0x4342db82b905ae 0x6f40e38102821b)))))) (q (q (q (q (q (w 0xb762b284f6837b 0x1332063c1c1018d 0xe7406a82bf0bee 0xe4c06383e509ce) (w 0x6d4274837f0b62 0x6f40818461021a 0xbf609783a2818f 0x5d407485e50ad1)) (q (w 0x12e417e809f099a 0x6d40db80c70376 0x1a4c0de8461021a 0x5d40fa86b8813f) (w 0x4ac08681b503da 0x71425c800d013e 0x5ba063c1cb08c2 0x804106817507be))) (q (q (w 0x4ac0f680c7002a 0x5608681b5013e 0x126204fc0e501b1 0x1bf42a440c78596) (w 0x1b42086c00d04e6 0x1340ad416f878e 0x6de145829082b7 0x1c06085d3050d)) (q (w 0xa2e1988674837b 0xeaa148c0ef0af9 0x26404a42fd8496 0xc2605b80c8812b) (w 0x56420683d10289 0xcf611a80dc828b 0x8d426986cd08c9 0xd5e38e84c0869f)))) (q (q (q (w 0x3436182290969 0xab615684d68453 0xd6e08d85690205 0x11ea16fc38b05bd) (w 0x8d411982b90cce 0x135c27a82e2846b 0xb8e1d2865e8573 0x21aec3b10425)) (q (w 0x153c315436d84e6 0xde416b43718382 0xde426042d78982 0x3411a86c2870f) (w 0xe3620f84c68713 0x6600c80170b6d 0xa6a009c0130e19 0x11b21c7c189026a))) (q (q (w 0x4d41ad409f813e 0xa6c004435b8b72 0xe3c36385ca8727 0xe3e003818900ea) (w 0x62c0dc835b0ca1 0x16c41a580fc86b7 0xe3c0dc835b00ee 0x6e207ec18b000a)) (q (w 0x12821a5c18b0cda 0xaac282838f8b0e 0x72c18d80e10706 0x2cc106820b0bc6) (w 0x120c2e585f106b6 0x40c08980130032 0x6e408d8399034a 0x39c1c743ab8316))))) (q (q (q (q (w 0xaac2f185050396 0x2cc18b831b07fe 0x640c585cb0be2 0x1a0438f83830026) (w 0x46c1ad81130756 0x62c1cc81a50372 0xe1c16b82b70906 0x661a5835b01fa)) (q (w 0xd6c00c81110d0d 0x12c200cc18b0372 0x1b840598235013e 0x404106818b0416) (w 0x38406c409f85ae 0x6e60598089034b 0xdf419f85e30396 0x1b840448235013e))) (q (q (w 0x404106818b0416 0x3f4004409f85ae 0x110a1a5c0c30637 0x10f4073823d099e) (w 0x29417a82ab0a0a 0x40c0e38089001a 0x120c1c185cb0be2 0xcc01d812f067e)) (q (w 0x8d41a585b90012 0x27c0fa80fd05ae 0x62c0d083870032 0x131411c84b08067) (w 0xcc1bf837d0906 0x7d416b800d046a 0x17242594033870e 0x2fc0d2403b88b2)))) (q (q (q (w 0xb5c11a86130166 0x3a41c640fd8006 0x11fc081845b0392 0x68407e81470702) (w 0x7d404f80330132 0x6404482d7046a 0x26405f81b88067 0xcc32884570726)) (q (w 0xce16b82350032 0xfb204fc28f07fd 0xe0424140fd8202 0x51602a81448373) (w 0x8e612682c30cf5 0x19c032801d01f1 0x19e22b839280cb 0x119207cc2050349))) (q (q (w 0x3e423c84d30c12 0x26405f83e1081a 0x62405982b70142 0x22434e86810b72) (w 0x40c0e483de81f3 0x17220c4c0030262 0x134c23280bf0b1e 0x26405083e1081a)) (q (w 0x1b1c31841a58166 0xa3e34e80030202 0xa2201dc40d0075 0x19401d815d081a) (w 0x3840248375052a 0xc5c05f801507fe 0x16c42e5837b0002 0x10342008131029e))))))) (q (q (q (q (q (q (w 0x26434e80130006 0x2840f481a50166 0x6040ee401581f2 0x5604c8401002a) (w 0x540e4871f0871 0x1a740f481a5051e 0x107c26d401581f2 0x83c2a180e1096a)) (q (w 0x4d40c485b1040a 0x19442b4856b03ea 0x10340018099002a 0xc6a00ac0f90d3a) (w 0x3e434e8015025e 0x15ac34b85068077 0x19c07c81e90076 0x40c0e3869d002a))) (q (q (w 0x5403381a1026a 0x6200ac69d01f2 0xe4406a81cb069e 0x44c0728483067e) (w 0x11e400484bd0222 0x2fc06180c10302 0xd6c2db83e10802 0xffa00cc69d002a)) (q (w 0x40c10686810e3e 0x13442e586b5062e 0x46c1ad80c30182 0x6434e80150b6e) (w 0x661ac857e802b 0x90201dc2450765 0x10041e94015802a 0x83c31b40498812)))) (q (q (q (w 0x19e10283b280cb 0xecc0b380510b9d 0x37c032806701c6 0x1461f084dd0482) (w 0xe5a032c3e109b9 0x100c1d04067874a 0xa611780288133 0x93a060c3710019)) (q (w 0x3a420240e18aa2 0x3a6209823481cb 0xbaa07cc23301b1 0x10742f041138792) (w 0x8dc006823c826b 0x5761868672829f 0x173c1d681690425 0x19641238133054a))) (q (q (w 0x19434e8241040a 0x81411581ee8267 0xaec13d857e82cf 0x158407a80af015a) (w 0x173c1be83470692 0xe94099801506fe 0x1a740b38431067e 0x182a056c065040a)) (q (w 0xdc19f80ad0d2a 0x19432c820503de 0x994053801a815b 0xdd4125852f023e) (w 0xdec1c08151021e 0x4dc38f86950b9e 0x9c403b860b0012 0x7bc01b8015015a))))) (q (q (q (q (w 0x59c1d68659040a 0x90434e806505ca 0x2b60a08102806f 0x100421580b30add) (w 0xdc02884b5081a 0xde00a84930482 0x102420082cb0b59 0x2be34e80370992)) (q (w 0x160414180710011 0xcfc12e81290cf6 0x35433984f305f6 0x132403281f30596) (w 0xc04038c69d006e 0x3c415240af815e 0x2ac2b0410f839a 0xd242e782a505fe))) (q (q (w 0x7cc30c837f0cb2 0xeb406a833f00e2 0xdc26482cb0736 0x56032869d002a) (w 0x120c263814509d1 0x12ec1bf837d06ee 0x148c19f86ff002a 0x19402882cb01aa)) (q (w 0x2bc34e80370992 0x6ec1b7869a802b 0x90c060403787fe 0xdb40008549006e) (w 0x13240cf8616806f 0x1461ce80d5057e 0x6d413780550a41 0x100c16b8051084a)))) (q (q (q (w 0x120c06080df09aa 0x170c10b864d080e 0xdc1bb833f021a 0x408181c306f6) (w 0x70415e836d0376 0x113422f4001838a 0x14637b80cc806f 0xcf2038c46709ad)) (q (w 0x63c1ce40ab8116 0xf5422f40af859e 0x1c72086c4930183 0x2b42df41298116) (w 0x33c1d940ad8daa 0xcd426b413381be 0x5d400082b0826f 0x1b540a085be828b))) (q (q (w 0x396072845e8283 0x124a0b3c4ff0769 0x25c03e40e581ca 0x11a40fe84ae80fb) (w 0xa1408241758aa6 0x11140498494820b 0x60617482e7054e 0xc220c4c15103e1)) (q (w 0x68c058418f80fe 0x4861d281208343 0x696000821903b5 0xd8a0dac1210205) (w 0x124a090c6d50242 0xa423541bb8856 0x4860a081208383 0x19aa0c3c1ff030d)))))) (q (q (q (q (q (w 0xdf425b41c383fe 0x1e20edc3c9038b 0x41c441dd8002 0x1bb20f7c69d03d3) (w 0x155c0f7415782ae 0x7be14f803306fa 0x7ce253822509c9 0x7f626487150792)) (q (w 0x129426b822509b9 0x90414f81e883ff 0xa7c01941e983de 0x42c282850883df) (w 0x42e28083050142 0x3408581570891 0x42e1c084830002 0x42c26483c903d1))) (q (q (w 0x12d2085c37d09aa 0x42e08581e98002 0x42e08581cb03b9 0x1a720eec0a10b39) (w 0xeca0f7c24103de 0x19a42f5420d8002 0x8661e584d48427 0x43c0bb422586fe)) (q (w 0x4229410f8406 0x80e1dd846682ef 0x1362115c59309b1 0x35c21f40d581aa) (w 0x115425f80590b0a 0xc40bd85130d56 0x5440c481ed0166 0x12441c080df0992)))) (q (q (q (w 0x92c132405986fe 0x24305801b06ea 0x8140f5807704e2 0x1694074833681af) (w 0x132422a84cb0b0a 0x123a074c6ab0922 0x3a4300843f009e 0xb400080df0992)) (q (w 0x5ec289801b04ca 0x91c05380d70852 0x14641d2852f0002 0x1ad4081811f0236) (w 0x1640a9812f040a 0x91c29781030236 0x1ad41bd8381040a 0xb6000837f0b62))) (q (q (w 0x13e36a831700cd 0x16618b83950b19 0x35e30583730ba1 0x35c1f9832d008d) (w 0x3c402c83970186 0x7b40278561037e 0x16c4016812b0b76 0x81412380010702)) (q (w 0x57c3838102805b 0x814016816902c6 0xd541bd82dc805b 0x11e01682050002) (w 0xb4023812b01f9 0x1804249402d8002 0xa940f6804782f6 0x408082050992))))) (q (q (q (q (w 0x37c0dd84c8809f 0x10a2027c001009e 0x132402780b3008e 0x13e34780478002) (w 0x173a02cc0010925 0x417982050ada 0x13c28780590d56 0xb60238001005a)) (q (w 0x924224804d0571 0x11c297802c809b 0x37405a870a805b 0x11e06e86e501b2) (w 0x1a3a027c56d03d9 0x40a06bc00d0c42 0x81412383a3023a 0x3431080d704e6))) (q (q (w 0x91c171864681af 0x10dc2a482050436 0x34000812501ae 0x69c2a240d78246) (w 0x1b5414c83050d12 0x86c32383a50872 0x1524102802d0c6a 0x3a60068001086e)) (q (w 0x13a078c1250246 0x3420384030486 0x13e06b8123024a 0x117a02cc0590019) (w 0x35e006827303aa 0x3f61bb857909a9 0x100c06b865902f6 0x164027808b080e)))) (q (q (q (w 0x494006812301e2 0x35e0aa8148809f 0x124c203840301f9 0x3c60bd800d0002) (w 0x147403d833b00cd 0x10e41b3871f01d2 0x74c000819b0802 0xbea03dc00d0a92)) (q (w 0x40c14d851f07b6 0x6540d5802d09be 0x15240e9807b0326 0x66c027800101e2) (w 0x100c2c2407b801a 0x9cc0ea845f00b2 0x1ee0bd807b001a 0x10da07ec055070d))) (q (q (w 0x3c400685490db2 0x3f40a6407b80f6 0x1641bb84d50212 0x136202cc04f080e) (w 0x8142e740f1873a 0x13e02780d681fb 0x424980df0155 0x754123845f001a)) (q (w 0x13c00680590a92 0x2ae02c8436809f 0x2aa06bc2170d45 0x13e006804f0db2) (w 0x1522055c0590a91 0x40a027c059009e 0x406006816b02e2 0x3e405980b50ac5)))))))) (q (q (q (q (q (q (q (w 0x3cc22f84710116 0x124c12380df01ea 0x1ec06b800d0002 0xd7402785870202) (w 0x16400680ab086e 0x120c1bd8548809f 0x12142524059809e 0x16424981d508be)) (q (w 0x3a203dc00d0002 0x2ae02784830256 0xcc40a081ad09b1 0x2ac252807b08e2) (w 0x40c0ea845f0116 0x74c000849306ba 0x3600680590b36 0x3421b804f0d49))) (q (q (w 0x1a72027c6c3001b 0x1c00280150a26 0x1ee1f0846480b3 0xf9a055c00d02dd) (w 0xb2c26c40d7801a 0x3e60c184d881d3 0x8fa080c51309b1 0xe9426c411b801a)) (q (w 0x49616284d88247 0xb4a0a0c2c909b1 0xe5426c41498716 0x54600683ee829b) (w 0x8ea0aac18b09b1 0x172c26c4163801a 0x5be2fc84d882d3 0x13620c1c00d08b9)))) (q (q (q (w 0x3436841898c5e 0x64e2e184d88317 0x13620cac5f109b1 0x3423141a78c96) (w 0x6b616884d88357 0x52a083c10709b1 0x3ec26c414b8716 0x6fe13584d881f7)) (q (w 0x11ba0f6c3a909b1 0x19bc26c422f801a 0x8f61c5842e8477 0x136211fc54309b1) (w 0x3423e42438c36 0x9760068480849f 0x1362132c67309b1 0x95c26c426b8552))) (q (q (w 0x9c634084d884af 0x136202fc05f09b1 0x1acc26c42738d2e 0xa2635884d884f7) (w 0x1362147c6d509b1 0x3424342998be6 0xa961c585568537 0x1382153c00d0bc1)) (q (w 0xe2c35442a98716 0xade1db84d88563 0x136203bc07709b1 0xe2c18942b9884e) (w 0xaf61c583408577 0x1362033c06709b1 0x340bf42c58a8a 0xce01984d882ff))))) (q (q (q (q (w 0x1a72164c35b09b1 0x57426c42cb8716 0x4e00984d882bb 0x1362167c3a709b1) (w 0x2b426c41b5836a 0xb460068342815b 0x55a057c0af09b1 0x61c26c400d801a)) (q (w 0x61e0e184d882af 0x1362090c12109b1 0x84c26c41c38b82 0xb4e31184d88427) (w 0x13a0ffc1ff0969 0xf0c02742d78792 0x136c05484f885bb 0x7c2054c4d509ae))) (q (q (w 0x13a11dc23b082e 0xf1c02742e38596 0xb9e074828685cb 0x5860b281610205) (w 0x8820b2c6fb009d 0x90402742218272 0x4740d1810285d7 0xcc401b41a3848e)) (q (w 0xac405584a485e7 0x37c32d80010926 0xac617980e30766 0x35403b80730511) (w 0x12f203bc10700e7 0x16ca083c1750b2a 0xb7c01942f38d1a 0x141415542ff853e)))) (q (q (q (w 0x1c426e430980ae 0xb642d386030552 0xabc159812505b6 0xde4155837d0a0a) (w 0x1d4346829f046a 0x46a038c2f10a02 0x27414f823501da 0x120c25a8001087a)) (q (w 0x403883790702 0x140403a800880e3 0x1c6038828505e2 0x1434264819f05d1) (w 0x22404a80a50216 0xdf40388075057e 0xaac159802a812b 0x83405e82f30b66))) (q (q (w 0x3b60018001050a 0xbe01780390195 0x8d41c080470905 0xe61428309053e) (w 0xe04241800103fd 0xe405e83230662 0x3b4044814106f2 0xa14038807505fe)) (q (w 0x189c06c4039812a 0x52416c829f046a 0xa1407680890072 0xe60388075012a) (w 0xdf40e5850d05d9 0x2242648253057e 0xbd403a8017014a 0x3bc27140178072)))))) (q (q (q (q (q (w 0x11e225814e8073 0x127a038c015009d 0x6ba03ac10702ea 0x124c14f82350492) (w 0x12441c084830112 0x59204ac01706fa 0x5c14f823506fa 0x25604a80e90596)) (q (w 0xbe06f802f0765 0xd42052c0c70921 0x124c119804f06fe 0x3b603280c78002) (w 0x3be07685350d1d 0x124c119819b00e1 0x1c607780010a76 0x11c40bd81fb0949))) (q (q (w 0x91c22382430402 0x14d426e815f0b62 0x80c07780710206 0x1c4081853509ba) (w 0x426b84930466 0xb42038c0ef09b6 0x4083c4930466 0x46c2b880648237)) (q (w 0x1c6038811d01de 0x8cc038824105a1 0xdec07780010926 0x11c405a810c80e3) (w 0x37c00080f301ea 0x122419c86be81df 0x124c25280ef0892 0x136a077c00101be)))) (q (q (q (w 0x9ac033839f0b2e 0x31c165806501d2 0xdfc1a884d50b62 0x31e000837b09ae) (w 0x3bc063802d01d9 0x8cc03883810982 0xb02038c0010926 0xbb416a806d086a)) (q (w 0x9c02982550226 0x99a013c0dd01b2 0xca4312405385de 0x31e0fb86c480db) (w 0x1b2a06ec3330ba1 0xb1c04040ed840e 0x3be11b82288103 0x13a079c14505ad))) (q (q (w 0xadc004404f828a 0x44e0a28162821b 0x8ba092c145083d 0x25c2cc4149828a) (w 0x57e0a28182829f 0x120a0b1c1450d6d 0x51406c4165801a 0x5d604b82fa81b3)) (q (w 0x6ba06dc14501b5 0x5140d84183828a 0x67e0a284668337 0x23a0d7c145049d) (w 0x514153408f828a 0x4d60a281348363 0x11420bfc14502fd 0x51416e41f7828a))))) (q (q (q (q (w 0x80e0a282e283f7 0x9a023c145008d 0x5141724027828a 0x3060a280c0841b) (w 0x14720a2c14505d5 0xef40b142298002 0x8be000856082c7 0x13a0c0c6eb0301)) (q (w 0xdf426a4233878a 0x13c07484c90792 0x70424f423583de 0x8de006843a8383) (w 0x8dc014800d0881 0x3624183b30382 0x13240f781db009d 0xa600082850456))) (q (q (w 0x1e417985050de9 0x37c1d9810501d6 0x13a075c0070006 0xdf41c0848303fa) (w 0x3ac1bc822b03de 0xc8c19880010052 0xcc14283250282 0x17400641c1853e)) (q (w 0xa7c01980010096 0x5f409f803c801b 0x65c07c821f0a3e 0xc1be83810b56) (w 0x5c14f80330002 0x5e1bc8285064a 0xccc00b80570019 0xc940a0824b0382)))) (q (q (q (w 0x11a006c2850646 0xdf4134401780ae 0xe0403a80170556 0x3412b802b020a) (w 0x8ac14f80330006 0x50401480eb06f2 0x360008285064a 0x129426a83bd0315)) (q (w 0xcfc199806709b6 0x7bc125824d06fa 0x8d400380bd018a 0x5e14f8033001a) (w 0x5ec0f083f10951 0x7bc19f837901e2 0x1c06283270166 0xa1400b858100ea))) (q (q (w 0xa7c0198001046a 0x361be800d017a 0xf0c1be81f30e21 0xde400681ef009e) (w 0x71200bc3810906 0x127c25e82930786 0xde400680170972 0x5e00083b30002)) (q (w 0xc94014c0950295 0x3414280070006 0xaa01ec37d0057 0x5c1c0837d017a) (w 0x12d40b28448802f 0x11e00085b30057 0x96402982bb0151 0xc023830904a6))))))) (q (q (q (q (q (q (w 0x17ec161837906fa 0xb7c06182850646 0x5e1c0800d002e 0x4f41c083090055) (w 0xa2c11c83230562 0x414282df0186 0xf4015c017001a 0xc6413a82f6807b)) (q (w 0x11e18b857f04b2 0xdf402380290639 0x3414280070006 0xf4018802b002e) (w 0x5c11984c8802f 0x13a006c00d03de 0xe0400640178552 0xa637d8202801b))) (q (q (w 0xc941be80a50405 0x120a015c00d050a 0xde41c0803d809a 0x13a025c00d06fa) (w 0x24c249404d8e02 0x132437582bf05da 0xc24115832504a6 0xac192837d0282)) (q (w 0xae00682850096 0x1242025c3c70405 0x122a029c6fb00ee 0x132406c809304ba) (w 0xcfc02980b300ee 0x15e006802b0186 0xd94219836b04fd 0x1a9c24584230bce)))) (q (q (q (w 0x24c04884fb092e 0x11c1ff405d87ca 0x78c24e836703ea 0x1a9c116848b0bce) (w 0xc405e80b309f6 0x3401580c307ca 0x129a018c3810906 0x11e1f280ab0292)) (q (w 0x2c02e84c90062 0xa7c02b80d901b6 0xe0424180b3004a 0x3401580c306f2) (w 0x94c18480e28017 0x17c0ca82bf05da 0xecc26482290126 0x2f4142800700ee))) (q (q (w 0x2c249833f00a6 0x11c006802b0186 0xac061800d0926 0x3a4190400786fa) (w 0x3605780768017 0x13c2012c01d036d 0x13a015c4e50362 0xeec02740318a1a)) (q (w 0x15e0fd84d4808f 0x17604d801d0341 0x54202fc1090305 0xb841a94075873e) (w 0x194083407781be 0x3fc0e98001034a 0x32203bc07701be 0x246108803f0346))))) (q (q (q (q (w 0x1bc404880ed0011 0x2460b581710206 0x1400080bf0479 0x140988186800b) (w 0x40c10880910006 0x512002c16b02e2 0x40c00281cf0132 0x37c03b817102d6)) (q (w 0x16073803700e2 0x1494002403783a2 0x37c3644037806e 0x1de00281d10206) (w 0x85c0ea87010235 0x1429e800500ee 0x244100853c8123 0x140e68077000a))) (q (q (w 0x2460e6800480ef 0x26607182150a79 0x12054c52901c5 0x2ae04880770132) (w 0x7c00782f904a1 0x14bc02284ff0162 0x33406880a90136 0x38c00280df0156)) (q (w 0x26c205400f80ee 0x4ec297401f8616 0x7c0548099048e 0x38c00280df0c7e) (w 0x3e007809100ee 0x7e0b9816d0205 0x7c06f8605006d 0x7e03b80e30122)))) (q (q (q (w 0x67a01bc1d50009 0x124c01b84db0782 0xde00f84d70002 0x40c087806f0a59) (w 0x13d407b404583a2 0x11422480710906 0x244007803709ba 0x1dc06f800501c6)) (q (w 0x13fa007c01f09ae 0x7e0e180e90bde 0x18201bc219009d 0x5ba022c069052e) (w 0x9427f4069867e 0x37c15c80790b66 0x961698265001e 0x9431f830b00f1))) (q (q (w 0x9600783b304ca 0xb2c186804709b5 0x960078079004a 0x944081825f0acd) (w 0x18a023c0430082 0x2c404280470022 0x26c00e802500ba 0x37c03c83b30b66)) (q (w 0x3c2d94025801e 0x11c00e8078808f 0x72c249401d801e 0x67c09a83cb09b6) (w 0xffc26e807907c2 0x4e414a826309aa 0x11402e811d0206 0x135c00882fd04a2)))))) (q (q (q (q (q (w 0x26c0588085069a 0x941d98079003a 0xcbc06f800f0b66 0x2c404282fd04a2) (w 0x1e400e80df0136 0x80a008c00f0766 0x136c28182b90776 0x44188830d060e)) (q (w 0x46007802500f2 0x7616680b9063d 0x4400e85750011 0x129200ec00f0766) (w 0x2405e822b01ae 0x9600783b30022 0x1354249809d0c89 0xeec1e183c709b6))) (q (q (w 0x18fc05e822b004a 0xecc03c80110012 0xa42012c01d001e 0x25c03f863f09fe) (w 0x1e400e832f004a 0x7600785b30766 0xb3405c803b09b9 0xe0a012c00f0766)) (q (w 0x9b40b08119057a 0x18c030834d04ee 0x87412881030046 0xa0c0058083010a) (w 0xbc00380bd006a 0x13740048331007e 0x1e400880df004a 0x7400785b30766)))) (q (q (q (w 0x33c0418220804b 0x9b418a803f0072 0x944011806300c2 0xd414186ef09fe) (w 0xecc03c80df007e 0xbe1f5800f0b66 0xcbc31f802302cd 0x3340ce80508073)) (q (w 0x1fc166807d0072 0x4406f802f0012 0x3c2d983b300f2 0x74012852907d6) (w 0x76008800f0766 0x120a012c5c704a1 0x25417b402f82a6 0x9ec01a86f28073))) (q (q (w 0x53c31f80090046 0x3a4005822b0b42 0x1e400880df017e 0x7400785b30766) (w 0x20c10380c88047 0xee12c8250806b 0x63c00480bb0259 0x4406f80410416)) (q (w 0x16cc1d98079003a 0x8342494041801e 0x40c01182cb038e 0x1e41d980bb006a) (w 0x10406f801d001e 0x8408e806a8047 0x1fc01a80cb0206 0x8c00480b7012e))))) (q (q (q (q (w 0x1e400e801101be 0x10400785b30766 0x40c0c280808047 0x1fc148802104a2) (w 0x13fc0b380b7012e 0x8c01f80430012 0x1e41d985b30082 0x74008800f01be)) (q (w 0x460958482801f 0x6609080190589 0x5200ec539009d 0x50416740218dc6) (w 0xd6248804e8047 0x132201fc0f309a9 0x7dc276404182be 0x11607080088087))) (q (q (w 0x11e0748331035a 0x1461bb84fd09ad 0x12941f4800f0039 0x17a202ec051003b) (w 0x17425a40618112 0x18e0c6804e80bb 0x1ae02e82cb002d 0x9f417680d30545)) (q (w 0xcc41228323057e 0x95405980b508e2 0x17428a804e80df 0xcc4005803080e3) (w 0x2d405984f108ee 0x1394122855880ef 0x2cc28583bd01d2 0x1740388077009e)))) (q (q (w 0x77c089407780d6 0x13a03bc4a500ee 0x774004407d82f2 0x1fe15b800701d2) (w 0xffc050801f04dd 0x11cc0fa8331008e 0x62407480c703c2 0xef419f80d502f6)) (w 0xfc50d09b6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(2,12953255969),(3,1695883),(5,120960708722802),(6,1017931725500735602),(7,1761313),(8,102815948431406),(9,842273745229897842),(10,1458299),(11,136354877882483),(12,1139547610426310770),(14,16644522017),(15,42041865973787401023911877955337805850),(16,8255103031),(17,136904366006386),(18,968390482211733654),(19,35667518000198962108432406),(20,15436529779),(21,1135043460975263866),(22,139102583791803),(23,792727004046802990),(24,136354878636154),(25,102816619053134),(26,126458199982202),(27,15436038199),(28,972895730905170071),(29,968390482010407111),(30,1080990366621352080),(31,15436038231),(32,14362296375),(33,126998894870554),(34,120960373112966),(36,67628086231128),(37,942135),(38,16912957558),(39,999542),(40,15502680096),(41,1035952171592892535),(43,15436038259),(44,12550561915),(46,136354945564858),(47,531481384569921558),(48,83021047193650),(49,105565599481920),(50,2064507),(51,1139547610090717298),(52,9298276032315267891314),(53,136352328269939),(54,9335174029559939563720),(55,76468911986145286431399963),(56,1116998273187397690),(57,124259243548786),(58,1103450636370673724),(59,74960485203569018073776155),(60,12886147105),(61,138548666654744),(62,136354878374010),(63,1017931727178752114),(67,8486470663288824971398),(71,544983387358937113),(79,1139531665762771132),(82,126457998655607),(83,117659959230615),(86,9335174018562608398450),(96,83566574960666),(106,124259243802738),(108,2147696662),(109,2147696654),(110,9298113891733163573404),(112,14765670539),(114,100065759207438),(116,14430134386),(119,67078128672815),(125,124259243827314),(126,9334921798841399623852),(128,842271545871089778),(133,136903090692231),(134,1017914130361794674),(138,126456052433063),(139,102816284008587),(144,1139547609688113266),(145,139104933027954),(146,66524816048160),(147,1139513521673158810),(148,355814610286411801),(153,8117432186925086769185),(155,131945757794336),(161,12483272827),(166,134704335839346),(170,102816619585650),(171,869297544567668850),(173,508963386433069073),(174,1121514514984001650),(177,4464575984431777832985),(180,1017928977057505394),(186,972895731106128019),(187,76473708774696118665044120),(188,136354878374007),(191,1024118),(192,8486430115491096485970),(195,869297544567799922),(196,1139534964968824946),(200,950361788171845811),(201,124259646742642),(204,1859791),(205,531454995955236886),(211,1139547609486778482),(213,7718363195),(215,942167),(217,842273747042107549),(218,9335174016363585175666),(220,1695790),(221,100061396860954),(222,113262248444051),(223,9335174021861613166706),(244,1499200),(246,1121520564580032626),(249,623991299897157257984005759008),(251,43433863675930),(253,8188223591),(255,9298239982625781833760),(257,966771),(265,76171477238713925323776114),(269,1139547611030061237),(274,11745026103),(275,508942495712141344),(279,136352395272344),(280,4353895502396998934550),(285,6936818041062712983666),(287,1139547610090455154),(288,1523835),(309,134155586953330),(312,846779546565165170),(313,118208976740466),(316,75264635318065312367788238),(323,115462546604170),(324,118207835979890),(327,1139547609687883890),(332,1121520564311597170),(333,8389574715),(334,113259361722383),(336,43985767317518),(338,126458199466099),(342,131955220938833),(346,75264635367604908268863694),(347,124257096065138),(348,120960709116018),(356,842273745968218226),(357,1007731),(361,118207097659506),(371,968387179918213234),(385,136349643120727),(386,136903762043084),(391,136903761952921),(392,14832836817),(410,62126769430560),(418,783720353943920781),(427,113252852039702),(431,1117019164310954048),(432,1035941176207663182),(436,16913399917),(450,824256600088977543),(473,12886179873),(487,544999334170386520),(520,65425304322080),(522,15436030071),(524,8855473083357954695207),(525,68723839295520),(551,138548129783824),(584,126458199982199),(593,549504033309073455),(630,1892398),(639,119311441690777),(647,136353804632183),(648,32438814629902),(652,1139544862250991788),(664,139102114128026),(675,136901479989416),(687,463919145969926223),(697,7969961829223346929810),(703,16980353224),(704,139102315430088),(709,139100771664029),(712,972895730905194646),(720,14094540954),(728,1859759),(729,12886081569),(738,67624327675936),(739,118211594494102),(756,64874877435926),(765,115462278439051),(786,9335174029560409325768),(793,1040449725516685447),(794,1139516821147566234),(850,1974318),(855,9150620988537844391975),(862,13824811023),(877,1139547611030003891),(879,138554572234864),(883,138550679920694),(896,16912957563),(900,869297544030847121),(910,43433863675926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573160,get4 s2573160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x13a023c33f00fd 0x174038802b003e 0x17403e807700d6 0x50c038401f8482) (w 0xcac034402b803e 0x3a4005812508ee 0x17405a80310166 0x7e41f1806b07d6)) (q (w 0x84a005c01f0056 0x3640448087067e 0x1a607483eb053e 0x10540348047098d) (w 0x2c01883e3009e 0x1ac02e802b07c6 0xa6c015400b803e 0x17400f800b02f2))) (q (q (w 0x13fc2c882508017 0x2c1af8062803f 0x1442005c01d00ba 0xad200ec6bd02b2) (w 0xae0748123034e 0x3a409181a704f1 0x1440d584d48063 0x742414047894a)) (q (w 0x12941bb84d706fe 0xf2403781f6803b 0x1304252802b0992 0xac20d84dc8057) (w 0x1354252837b0906 0xae0058047003a 0xcfc1b4807504d5 0xc426e81f90482)))) (q (q (q (w 0x117a02ec01d094a 0xf24013808d0396 0x1354015805d0992 0x2c2608047003a) (w 0x9e029804e803b 0x10a015c71d09d9 0x132402582890166 0xac26080890126)) (q (w 0xdf400084930982 0x10600780408057 0x4015849307d2 0xcfc013402b894a) (w 0x9e000802b07d2 0x96427f8039003d 0x24c02f401f84a2 0x9e01384a48057))) (q (q (w 0x19a01cc2cd02e9 0xda021c23f0322 0x44424140378482 0x14e0a38130808f) (w 0x45202ec12f0905 0x16c42414063828e 0x1ae1c2848280d3 0x6f2037c1470689)) (q (w 0x45c2414071828e 0x1de112848280eb 0x120a03fc14701f9 0x51c01e40818476) (w 0x20e00784c8807b 0xbda036c24d00d9 0xee182806d0076 0xec12582810b01))))) (q (q (q (q (w 0xe618680388077 0x1b62bf85310c49 0x6a411f86db0085 0x9c00540438096) (w 0x2c03480428017 0x9c09b84b48087 0x10e12080410086 0x1042026c077009a)) (q (w 0x7fc026406982b2 0x102026c043004e 0x10602680430e02 0xde0208377006d) (w 0x7ec25b40418926 0x6e2021c241004e 0x22026c2410946 0x42c152803b059a))) (q (q (w 0x6e412084a3000e 0x10c020800b09ae 0x1341e181f28077 0x135c0dc80430076) (w 0x42c003810c8077 0xec19f800b0082 0xfc041403b86fa 0xde401d824106fa)) (q (w 0x7401384b48077 0x76020803b004e 0xdc24981cb00f1 0x2e00e80270016) (w 0x404005401d8412 0xde061800a804f 0x2a01dc0bf0015 0x79c005403f83d6)))) (q (q (q (w 0x10e0f8800a8083 0x2a026c20f0015 0x44005407782aa 0x17602e800a8023) (w 0x2a042c2050015 0x82c005408783ca 0x2460b4800a811b 0x2a04ac1bf0015)) (q (w 0x7b400540978bf6 0x27631a800a8133 0x2a050c58b0015 0x1c2400540a984e2) (w 0x2be0bb800a8157 0x2a058c1b30015 0xcc005407180e2 0x1d603a800a8067))) (q (q (w 0x2a05ac2c90015 0x55c00540138026 0x2e60c3800a816f 0x2a016c02d0015) (w 0x1fc005405980b2 0x206040800a80ff 0xb9a005c1270015 0x146205dc0d5007e)) (q (w 0xfc0438287029a 0x6e4008807d002a 0x1f201fc02900ba 0xfe01f80bd80ca) (w 0x48c11f80870a31 0x17405d8034810f 0xfc0438065067e 0xa419f80110372)))))) (q (q (q (q (q (w 0x341098008807f 0xc403e405d81d2 0x6d418b800a8063 0xafc0c083010242) (w 0x132403e809900ce 0x6e4014833f0062 0x27c2c0400b807e 0x962e380250afe)) (q (w 0x5ec173804100c2 0xcfc0c480e90926 0x3841fa80808063 0x9ac0188003006e) (w 0x6e4014833f01d2 0xc600580150812 0x6ec0fa80b30085 0x18626484b50b8a))) (q (q (w 0x2060208317051d 0x2c018802d00c1 0x64c070400b807e 0x9ac074805d0772) (w 0x75c081403181f6 0xc05180dd011a 0x10c17382890b42 0x574060400381d2)) (q (w 0xc0598037004e 0x35407d80310046 0xa419f8493001a 0xd400581b9007e) (w 0x1372001c00b00ca 0x3c016800b82fe 0xecc050800a801b 0x3c248803f001a)))) (q (q (q (w 0x1dc00a40038006 0x3e00b800d8596 0x13242af806b0605 0x35415f84d50012) (w 0x1dc15b809100ea 0xc19f800f0066 0x7240088546801f 0x15a008c003001e)) (q (w 0xba00bc003001a 0x2409c80470026 0x2a414c80750446 0x5c03b8095056e) (w 0x3c0e480110162 0x1a940018001067e 0x8fc04080668007 0xe2768002801f))) (q (q (w 0x124a008c2a10981 0x1c7400140138096 0xa619a8002802f 0x4e26b801303d2) (w 0x4a00ec01d0435 0xf0c26a401386ee 0x20a009c0130406 0x12c2009c013035e)) (q (w 0xbe22c848d0252 0x36c04480b30169 0x4c01980030e3a 0x4c019800300aa) (w 0x1e40178002807f 0xc02a80e4805f 0xa601484d68087 0x11e017807900a1))))) (q (q (q (q (w 0x17a025c043005d 0x123c26180518116 0x11c001804b08b6 0x12c02183608097) (w 0x1e401f8047005e 0x10e373804e805f 0x12dc04583cb00bd 0x12da023c459091a)) (q (w 0x23a025c48d00a2 0x125c23084e90832 0x12dc0b184ba80a3 0x132419a8459091a) (w 0x15e1be802e80ab 0xa7c01980470005 0x9aa023c013005e 0x4c02b833f0246))) (q (q (w 0xc025845880c3 0xbc14f803302f2 0x18400183350026 0xbc1bc84d700ae) (w 0x6c02d803c8097 0x96c03181d9023e 0x1c007802700da 0x29c001801d047e)) (q (w 0xa7c0198057067e 0x6e0258013005e 0x15c00d805500a1 0xcc02584c90006) (w 0x6e009802f053e 0x1e400d8379005d 0x89c36f80ee8037 0xae201ec3cd0006)))) (q (q (q (w 0xb4c14082ab0622 0x15cc013830504c2 0xcc074807301aa 0x12e0038013053e) (w 0x1244023803d0085 0xcc19f804b0992 0x6c009802f053e 0xf6017837900ae)) (q (w 0xc2023c057008d 0xf402b801b067e 0x4c017829f0066 0x8601080ee80a3) (w 0xa7c01981790006 0x14426480430026 0x15c0bc80470036 0xbc14f8033007a))) (q (q (w 0x5a00dc0790026 0x124c22f84c10116 0x139200bc01b0002 0xdf400b402f87c2) (w 0xb419f804a8067 0x1abc0cd403d8036 0x12400081790006 0x3a4012808902f6)) (q (w 0xb419f8189010a 0xc0400a80130036 0xcfc03980e90ae6 0x2bc1cf8001005a) (w 0x4c1bc8033007a 0x1fa023c01b002e 0x12600d8003045e 0x40bc8047009d))))))) (q (q (q (q (q (w 0x5c00d8033007a 0x12541e7849a808f 0x5342b98301008e 0xf4057839f0092) (w 0xde426b833f00e6 0x6c0008013005a 0x17a201ec033002e 0x8c4017404782f6)) (q (w 0x5403d808b02f6 0xf401980030812 0x1242024c04f002b 0x4024804b8096) (w 0xcc00d8017067e 0x6c01e80010086 0x6c000833f0096 0xcc03e8033002e))) (q (q (w 0x5600a801b0002 0xa00bc0b90205 0x54249403380be 0x6c002801b0002) (w 0x5601984d4800b 0x2b200dc02b0991 0x6418781d7065a 0x660028013003a)) (q (w 0x22404982890991 0x135c034804e803b 0xddc001801900ca 0x29400e80468033) (w 0x4c11f8067001e 0xa34199400f867e 0x24015c045012e 0x8c002815d01d2)))) (q (q (q (w 0xbc00d80590026 0x3c001833f0812 0xac013401b8032 0x574074803901aa) (w 0xd40098023000a 0x64007833f0036 0x168400f83568037 0x8c001800501d2)) (q (w 0xba00fc013067e 0x1244027800300be 0x6c01d801d003e 0x12d400c8013001e) (w 0xa425a400f8926 0x104012401986ee 0x17a200dc089003a 0x4c06a817b02f2))) (q (q (w 0x624074801b067e 0x3c19f801301aa 0x24c00a401b8032 0x640bc801b0992) (w 0x12d200ac493001e 0x132402180030042 0xcfc00980150062 0xfc007801902f2)) (q (w 0x4cc03780a0801f 0x194026803b0662 0x3c2d983b30006 0x20c24983cd009e) (w 0x72c26d4015801e 0x3c0418005077e 0x54006804f002a 0xdc139809c801b))))) (q (q (q (w 0x3e006802d0026 0x3a400786330011 0x4c002800300e2 0x9a00ac00d005a) (w 0x3c06a80250136 0x624042800501d2 0xcfc006802d0026 0x3a00ac015001f)) (q (w 0x12007c01506fa 0x40a00ac00d03aa 0x340098037016e 0x6402980168033) (w 0x4c00181d10156 0x5e002800d01ea 0x2404b827d0021 0x1c400280e90c66))) (q (q (w 0x5c1568003053a 0x2a002c01306ee 0x400a80050a1e 0x2f2002c00f001a) (w 0x40078005002a 0x66402e4005801a 0x340008013002a 0x1b9a003c007001e)) (q (w 0x113c01786df02b6 0x13c00680010006 0x5c007837d0922 0x340008005000e) (w 0x506f2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  intro h48 h79 h92 h95 h109 h111 h112 h117 h123 h125 h128 h184
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u55 := (R u119 Z2806 119)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573160 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1528,(R u63 Z3232 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z489,(R u109 Z1880 109),Z4023,Z489⟩,⟨(R u82 Z910 82),Z2223,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1262,(R u127 (R u119 Z2852 119) 127),Z1262,Z1262⟩⟩,⟨⟨Z184,Z1548,(R u63 Z3273 63),Z184⟩,⟨Z558,(R (R Z1982 u55 55) u167 167),Z4053,Z558⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R u109 Z2325 109) u111 111) u125 125),(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2966,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨Z287,(R u92 Z1643 92),Z3902,Z287⟩,⟨(R u109 Z663 109),(R (R Z2089 u33 33) u45 45),(R (R Z4105 u48 48) u112 112),(R u109 Z663 109)⟩,⟨(R u82 Z1120 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u92 Z1425 92),(R u63 Z3025 63),(R u92 Z1425 92),(R u92 Z1425 92)⟩⟩,⟨⟨Z400,Z1790,Z3936,Z400⟩,⟨(R u15 Z778 15),(R u98 Z2160 98),Z4155,(R u15 Z778 15)⟩,⟨Z1211,(R (R (R u53 Z2721 53) u55 55) u181 181),Z1211,Z1211⟩,⟨(R Z1470 u157 157),(R u63 (R u53 Z3126 53) 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1533,(R u63 Z3237 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,Z1905,Z4032,Z512⟩,⟨Z935,Z2257,Z935,Z935⟩,⟨Z1273,(R Z2911 u128 128),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z1562 63),Z3496,(R u65 Z221 65)⟩,⟨(R Z563 u79 79),(R u119 Z1996 119),Z4061,(R Z563 u79 79)⟩,⟨(R u53 Z1039 53),(R u109 Z2361 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1341,Z2995,Z1341,Z1341⟩⟩,⟨⟨(R Z298 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3909 u48 48) u112 112),(R Z298 u66 66)⟩,⟨Z718,(R u109 Z2096 109),(R (R Z4115 u48 48) u112 112),Z718⟩,⟨(R (R Z1153 u55 55) u151 151),(R u119 Z2632 119),(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,⟨(R u92 Z1429 92),(R u63 Z3035 63),(R u92 Z1429 92),(R u92 Z1429 92)⟩⟩,⟨⟨Z404,(R Z1796 u97 97),Z3945,Z404⟩,⟨(R u15 Z783 15),(R Z2193 u171 171),Z4163,(R u15 Z783 15)⟩,⟨Z1217,(R u53 Z2755 53),Z1217,Z1217⟩,⟨Z1481,(R u63 (R u53 Z3139 53) 63),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1538,(R u63 Z3243 63),(R u65 Z125 65)⟩,⟨(R u15 Z525 15),(R u98 Z1938 98),Z4039,(R u15 Z525 15)⟩,⟨Z960,Z2269,Z960,Z960⟩,⟨(R Z1282 u81 81),(R Z2938 u185 185),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1571 63),Z3651,(R u65 Z231 65)⟩,⟨Z613,Z2043,Z4067,Z613⟩,⟨(R (R Z1072 u81 81) u117 117),(R u109 Z2365 109),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨(R Z1367 u155 155),Z3004,(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨Z310,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3918,Z310⟩,⟨Z723,(R u109 Z2109 109),Z4122,Z723⟩,⟨(R u119 Z1171 119),Z2652,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u92 Z1437 92),(R (R Z3093 u28 28) u188 188),(R u92 Z1437 92),(R u92 Z1437 92)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1828 98),(R (R Z3952 u48 48) u112 112),(R u65 Z443 65)⟩,⟨Z815,Z2200,Z4167,Z815⟩,⟨Z1225,Z2795,Z1225,Z1225⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3201 u190 190),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1542,(R u63 Z3266 63),(R u65 Z130 65)⟩,⟨Z546,(R u98 Z1948 98),Z4047,Z546⟩,⟨(R u82 Z997 82),(R u109 Z2311 109),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1297 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1628 u28 28) u160 160),Z3895,(R u65 Z238 65)⟩,⟨(R u109 Z651 109),(R Z2059 u112 112),Z4075,(R u109 Z651 109)⟩,⟨(R u82 Z1113 82),(R u63 (R u15 Z2402 15) 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3017 u114 114),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z332,Z1777,Z3925,Z332⟩,⟨(R (R u15 Z747 15) u143 143),(R u98 Z2148 98),(R (R Z4138 u48 48) u112 112),(R (R u15 Z747 15) u143 143)⟩,⟨Z1191,Z2681,Z1191,Z1191⟩,⟨(R u92 Z1441 92),(R u92 Z3112 92),(R u92 Z1441 92),(R u92 Z1441 92)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1839 98),Z3960,(R u65 Z450 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2218 u111 111),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1233,(R u127 (R u119 Z2840 119) 127),Z1233,Z1233⟩,⟨Z1504,(R (R Z3224 u125 125) u128 128),Z1504,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1529,(R u63 Z3233 63),(R u65 Z24 65)⟩,⟨Z497,(R u109 Z1887 109),(R (R Z4025 u48 48) u112 112),Z497⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2233,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1265,(R u119 (R Z2855 u117 117) 119),Z1265,Z1265⟩⟩,⟨⟨Z185,Z1552,Z3319,Z185⟩,⟨(R Z559 u79 79),(R (R Z1984 u55 55) u167 167),Z4054,(R Z559 u79 79)⟩,⟨Z1023,(R (R (R u109 Z2326 109) u111 111) u125 125),Z1023,Z1023⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2971,(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨Z288,(R u92 Z1644 92),Z3903,Z288⟩,⟨(R u109 Z664 109),(R u109 Z2091 109),Z4108,(R u109 Z664 109)⟩,⟨(R u82 Z1121 82),(R (R Z2615 u55 55) u179 179),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u92 Z1426 92),(R u63 Z3029 63),(R u92 Z1426 92),(R u92 Z1426 92)⟩⟩,⟨⟨Z401,Z1792,Z3938,Z401⟩,⟨(R u15 Z779 15),(R u98 Z2161 98),Z4156,(R u15 Z779 15)⟩,⟨Z1213,(R (R (R u53 Z2722 53) u55 55) u181 181),Z1213,Z1213⟩,⟨(R Z1471 u157 157),(R u63 Z3128 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1534,(R u63 Z3239 63),(R u1 Z99 1)⟩,⟨(R u15 Z518 15),(R u98 Z1932 98),Z4034,(R u15 Z518 15)⟩,⟨Z936,Z2258,Z936,Z936⟩,⟨Z1274,Z2912,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z225 65),(R u63 (R u15 Z1563 15) 63),Z3613,(R u65 Z225 65)⟩,⟨Z598,(R Z2006 u111 111),Z4062,Z598⟩,⟨Z1051,(R u109 Z2362 109),Z1051,Z1051⟩,⟨(R (R Z1363 u28 28) u155 155),Z2997,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z3914,Z300⟩,⟨Z719,(R u109 Z2102 109),Z4118,Z719⟩,⟨(R (R Z1154 u55 55) u151 151),(R u119 Z2633 119),(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩,⟨(R u92 Z1430 92),(R u63 Z3036 63),(R u92 Z1430 92),(R u92 Z1430 92)⟩⟩,⟨⟨Z405,Z1799,Z3946,Z405⟩,⟨(R u15 Z785 15),(R Z2195 u171 171),Z4164,(R u15 Z785 15)⟩,⟨Z1222,(R u53 Z2756 53),Z1222,Z1222⟩,⟨Z1490,Z3177,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1539,(R u63 Z3246 63),(R u65 Z126 65)⟩,⟨(R u15 Z531 15),(R u98 Z1942 98),(R (R Z4041 u48 48) u112 112),(R u15 Z531 15)⟩,⟨Z963,(R Z2275 u112 112),Z963,Z963⟩,⟨(R Z1283 u81 81),Z2946,(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u63 (R u15 Z1572 15) 63),Z3670,(R u65 Z232 65)⟩,⟨Z618,Z2044,Z4068,Z618⟩,⟨(R u82 Z1103 82),(R Z2381 u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u92 Z1369 92),(R Z3013 u114 114),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩,⟨⟨(R u15 Z318 15),Z1746,Z3922,(R u15 Z318 15)⟩,⟨(R u15 Z735 15),(R Z2114 u97 97),Z4123,(R u15 Z735 15)⟩,⟨(R Z1176 u95 95),Z2653,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u92 Z1438 92),(R (R Z3094 u28 28) u188 188),(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1829 98),Z3955,(R u65 Z446 65)⟩,⟨Z817,Z2205,Z817,Z817⟩,⟨Z1226,Z2799,Z1226,Z1226⟩,⟨(R (R Z1499 u95 95) u125 125),Z3220,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z139,Z1545,(R u63 Z3268 63),Z139⟩,⟨Z547,(R u98 Z1950 98),Z4048,Z547⟩,⟨(R u92 (R u82 Z998 82) 92),(R u109 Z2320 109),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2961 u123 123) u125 125),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1629 u28 28) u160 160),Z3896,(R u65 Z239 65)⟩,⟨Z652,(R Z2061 u112 112),Z4077,Z652⟩,⟨(R u82 Z1114 82),Z2488,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u92 Z1421 92),(R u63 Z3019 63),(R u92 Z1421 92),(R u92 Z1421 92)⟩⟩,⟨⟨Z333,Z1779,Z3928,Z333⟩,⟨(R (R u15 Z748 15) u143 143),(R u98 Z2151 98),(R (R Z4139 u48 48) u112 112),(R (R u15 Z748 15) u143 143)⟩,⟨Z1192,Z2690,Z1192,Z1192⟩,⟨(R u92 Z1444 92),(R u92 Z3113 92),(R u92 Z1444 92),(R u92 Z1444 92)⟩⟩,⟨⟨(R u65 Z452 65),Z1850,Z4017,(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2219 u111 111) u123 123),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,(R u127 (R u119 Z2841 119) 127),Z1235,Z1235⟩,⟨Z1510,(R (R Z3225 u125 125) u128 128),Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1530,(R u63 Z3235 63),(R u65 Z25 65)⟩,⟨Z498,(R u109 Z1893 109),Z4028,Z498⟩,⟨Z917,Z2252,Z917,Z917⟩,⟨Z1267,Z2859,Z1267,Z1267⟩⟩,⟨⟨Z194,(R u63 Z1557 63),Z3327,Z194⟩,⟨(R Z560 u79 79),(R u119 Z1987 119),(R (R Z4056 u48 48) u112 112),(R Z560 u79 79)⟩,⟨(R u53 Z1027 53),(R (R (R u109 Z2328 109) u111 111) u125 125),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2992,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z293,(R u92 Z1649 92),Z3906,Z293⟩,⟨(R Z665 u79 79),Z2093,Z4110,(R Z665 u79 79)⟩,⟨Z1126,(R (R Z2616 u55 55) u179 179),Z1126,Z1126⟩,⟨(R u92 Z1427 92),(R u63 Z3030 63),(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩,⟨⟨Z402,(R Z1793 u97 97),Z3939,Z402⟩,⟨(R u15 Z780 15),Z2170,Z4157,(R u15 Z780 15)⟩,⟨Z1214,(R (R (R u53 Z2726 53) u55 55) u181 181),Z1214,Z1214⟩,⟨Z1478,(R u63 (R u53 Z3135 53) 63),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1535,(R u63 Z3240 63),(R u65 Z116 65)⟩,⟨(R u15 Z519 15),(R u98 Z1936 98),Z4035,(R u15 Z519 15)⟩,⟨Z948,Z2259,Z948,Z948⟩,⟨Z1277,(R Z2933 u185 185),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z1568 63),Z3641,(R u65 Z226 65)⟩,⟨(R u92 Z608 92),Z2021,Z4063,(R u92 Z608 92)⟩,⟨Z1057,(R u109 Z2363 109),Z1057,Z1057⟩,⟨(R (R Z1364 u28 28) u155 155),Z2998,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1736 98),Z3916,(R u15 Z308 15)⟩,⟨Z720,(R u109 Z2103 109),Z4120,Z720⟩,⟨(R (R Z1155 u55 55) u151 151),(R Z2644 u123 123),(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩,⟨(R u92 Z1432 92),(R u63 Z3037 63),(R u92 Z1432 92),(R u92 Z1432 92)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1826 98),Z3949,(R u1 Z424 1)⟩,⟨Z794,(R Z2196 u171 171),Z4165,Z794⟩,⟨Z1223,Z2793,Z1223,Z1223⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3198 u190 190),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1540,(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u65 Z127 65)⟩,⟨Z541,(R u98 Z1943 98),Z4044,Z541⟩,⟨(R Z965 u81 81),(R u109 Z2307 109),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1285 u81 81),Z2948,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u15 Z1573 15) 63),Z3706,(R u65 Z233 65)⟩,⟨(R u15 Z621 15),Z2053,(R (R Z4070 u48 48) u112 112),(R u15 Z621 15)⟩,⟨(R u82 Z1107 82),(R u63 Z2399 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u92 Z1370 92),(R Z3015 u114 114),(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩,⟨⟨(R u15 Z320 15),Z1763,Z3923,(R u15 Z320 15)⟩,⟨(R (R u15 Z745 15) u143 143),(R u34 Z2119 34),(R (R Z4135 u48 48) u112 112),(R (R u15 Z745 15) u143 143)⟩,⟨Z1182,Z2654,Z1182,Z1182⟩,⟨(R u92 Z1439 92),(R (R Z3096 u28 28) u188 188),(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1836 98),Z3957,(R u65 Z447 65)⟩,⟨Z820,Z2211,Z820,Z820⟩,⟨Z1227,(R (R Z2802 u114 114) u117 117),Z1227,Z1227⟩,⟨Z1500,Z3222,Z1500,Z1500⟩⟩⟩,⟨⟨⟨Z172,Z1546,(R u63 Z3269 63),Z172⟩,⟨Z548,Z1955,Z4049,Z548⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R (R u109 Z2323 109) u111 111) u125 125),(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u82 Z1319 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z244,(R Z1630 u160 160),Z3900,Z244⟩,⟨(R u109 Z653 109),(R Z2062 u112 112),Z4078,(R u109 Z653 109)⟩,⟨(R u82 Z1115 82),(R u53 Z2499 53),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u92 Z1423 92),(R u63 Z3023 63),(R u92 Z1423 92),(R u92 Z1423 92)⟩⟩,⟨⟨Z342,Z1780,Z3929,Z342⟩,⟨(R (R u15 Z749 15) u143 143),(R u98 Z2154 98),(R (R Z4140 u48 48) u112 112),(R (R u15 Z749 15) u143 143)⟩,⟨Z1202,Z2691,Z1202,Z1202⟩,⟨(R u92 Z1446 92),(R (R Z3118 u123 123) u128 128),(R u92 Z1446 92),(R u92 Z1446 92)⟩⟩,⟨⟨Z455,Z1852,Z4018,Z455⟩,⟨(R u82 Z906 82),(R (R Z2221 u111 111) u123 123),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1245,(R u127 (R u119 Z2849 119) 127),Z1245,Z1245⟩,⟨Z1516,(R (R Z3226 u125 125) u128 128),Z1516,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1532,(R u63 Z3236 63),(R u65 Z28 65)⟩,⟨(R Z510 u66 66),(R (R Z1901 u97 97) u117 117),Z4030,(R Z510 u66 66)⟩,⟨Z924,Z2253,Z924,Z924⟩,⟨Z1268,(R u119 Z2889 119),Z1268,Z1268⟩⟩,⟨⟨(R u1 Z205 1),(R u63 Z1560 63),Z3328,(R u1 Z205 1)⟩,⟨(R Z561 u79 79),(R u119 Z1990 119),Z4059,(R Z561 u79 79)⟩,⟨(R u53 Z1038 53),Z2329,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u82 Z1332 82),Z2994,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1656 u95 95) u128 128),Z3907,(R Z295 u66 66)⟩,⟨Z704,Z2094,Z4112,Z704⟩,⟨Z1129,(R u119 Z2621 119),Z1129,Z1129⟩,⟨(R u92 Z1428 92),(R u63 Z3031 63),(R u92 Z1428 92),(R u92 Z1428 92)⟩⟩,⟨⟨Z403,(R Z1795 u97 97),Z3944,Z403⟩,⟨(R u15 Z782 15),(R Z2191 u171 171),Z4162,(R u15 Z782 15)⟩,⟨Z1216,Z2753,Z1216,Z1216⟩,⟨Z1479,(R u63 Z3137 63),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1536,(R u63 Z3242 63),(R u65 Z118 65)⟩,⟨Z522,(R u98 Z1937 98),Z4038,Z522⟩,⟨Z949,Z2265,Z949,Z949⟩,⟨Z1280,(R Z2935 u185 185),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z227 65),(R u63 (R u15 Z1569 15) 63),Z3644,(R u65 Z227 65)⟩,⟨(R u92 Z610 92),Z2041,Z4064,(R u92 Z610 92)⟩,⟨Z1063,(R u109 Z2364 109),Z1063,Z1063⟩,⟨(R (R Z1366 u28 28) u155 155),Z3003,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1739 98),Z3917,(R u15 Z309 15)⟩,⟨Z721,Z2106,Z4121,Z721⟩,⟨(R u119 Z1159 119),Z2647,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R u92 Z1433 92),(R Z3092 u188 188),(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1827 98),Z3950,(R u65 Z437 65)⟩,⟨Z814,Z2198,Z4166,Z814⟩,⟨Z1224,Z2794,Z1224,Z1224⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3199 u190 190),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1541,(R u63 Z3265 63),(R u65 Z129 65)⟩,⟨Z542,(R u98 Z1944 98),Z4046,Z542⟩,⟨(R Z966 u81 81),(R u109 Z2309 109),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1286 u81 81),(R (R Z2959 u123 123) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1606,Z3868,(R u65 Z237 65)⟩,⟨Z650,Z2056,Z4073,Z650⟩,⟨(R u82 Z1109 82),(R u63 (R u15 Z2401 15) 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u92 Z1375 92),(R Z3016 u114 114),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨Z330,(R Z1768 u33 33),Z3924,Z330⟩,⟨(R (R u15 Z746 15) u143 143),(R u98 Z2145 98),(R (R Z4137 u48 48) u112 112),(R (R u15 Z746 15) u143 143)⟩,⟨Z1190,Z2678,Z1190,Z1190⟩,⟨(R u92 Z1440 92),Z3111,(R u92 Z1440 92),(R u92 Z1440 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1837 98),Z3959,(R u65 Z449 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2217 u111 111) u123 123),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1229,(R u127 (R u119 Z2837 119) 127),Z1229,Z1229⟩,⟨Z1503,Z3223,Z1503,Z1503⟩⟩⟩,⟨⟨⟨Z176,Z1547,(R u63 Z3271 63),Z176⟩,⟨Z554,Z1958,Z4050,Z554⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R u109 Z2324 109) u111 111),(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,⟨(R u82 Z1323 82),Z2965,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z275,(R (R Z1631 u28 28) u160 160),Z3901,Z275⟩,⟨(R u109 Z654 109),Z2064,Z4103,(R u109 Z654 109)⟩,⟨(R u82 Z1119 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u92 Z1424 92),(R u63 Z3024 63),(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩,⟨⟨(R Z347 u79 79),Z1781,(R (R Z3931 u48 48) u112 112),(R Z347 u79 79)⟩,⟨Z777,(R u98 Z2157 98),Z4154,Z777⟩,⟨Z1210,(R Z2696 u114 114),Z1210,Z1210⟩,⟨Z1457,(R u63 Z3125 63),Z1457,Z1457⟩⟩,⟨⟨Z486,(R (R Z1874 u33 33) u45 45),Z4019,Z486⟩,⟨(R u82 Z907 82),(R (R Z2222 u111 111) u123 123),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1248,(R u127 (R u119 Z2850 119) 127),Z1248,Z1248⟩,⟨Z1527,(R (R Z3227 u125 125) u128 128),Z1527,Z1527⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
