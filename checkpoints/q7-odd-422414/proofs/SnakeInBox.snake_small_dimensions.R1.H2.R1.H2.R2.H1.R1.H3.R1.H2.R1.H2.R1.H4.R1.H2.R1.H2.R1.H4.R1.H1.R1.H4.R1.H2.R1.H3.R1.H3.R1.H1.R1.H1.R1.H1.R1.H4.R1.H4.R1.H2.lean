import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2395449 : Store4 := (node (node (node (node (node (lf 90119) (lf 12684992653) (lf 14564368533) (lf 3359055)) (node (lf 11745222795) (lf 12685058197) (lf 14765719760) (lf 3473791)) (node (lf 1253401) (lf 4094042145) (lf 132507057627309) (lf 868387)) (node (lf 30239724216359) (lf 5436448843) (lf 1056889) (lf 131955757547606))) (node (node (lf 4765048839) (lf 96768768655502) (lf 118761685926086) (lf 3440987)) (node (lf 936845489248256136) (lf 1515577) (lf 1908965) (lf 9664610320)) (node (lf 50031738707979) (lf 1745101) (lf 132506990543024) (lf 11677810734)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 3162395) (lf 933989))) (node (node (lf 900812294115631238) (lf 132503030849705) (lf 14564384921) (lf 3391851)) (node (lf 14161240211) (lf 136901614280857) (lf 1908841) (lf 131951596797976)) (node (lf 990895282651824268) (lf 127008023109831) (lf 16712114357) (lf 548922)) (node (lf 15637815465) (lf 132505178595533) (lf 3408175) (lf 15637815465))) (node (node (lf 13624500363) (lf 100617462112403) (lf 12765570287405265141786) (lf 3506547)) (node (lf 47832446984211) (lf 4094124077) (lf 9150666052578913616040) (lf 10469916700)) (node (lf 1368227) (lf 15638077641) (lf 1121530463204868280) (lf 933955)) (node (lf 96218878664843) (lf 63227623530515) (lf 3277117) (lf 96218878664843)))) (node (node (node (lf 1204359) (lf 26941189349415) (lf 48934106587207) (lf 3490127)) (node (lf 13892706439) (lf 31339772796967) (lf 1769680) (lf 85771570872336)) (node (lf 84628054252200188107210760) (lf 11806492702015303909424) (lf 62129722695729) (lf 1335410)) (node (lf 56628540203047) (lf 14027432139) (lf 3195139) (lf 1876058))) (node (node (lf 10134610055) (lf 3288719401) (lf 118211594469526) (lf 3318163)) (node (lf 1812127763) (lf 8120639543) (lf 57731273252903) (lf 10939990040)) (node (lf 10537361547) (lf 1630279) (lf 64329148424243) (lf 12214288438)) (node (lf 1384489) (lf 114363102478478) (lf 3178789) (lf 15435907174))) (node (node (lf 2885804043) (lf 1466419) (lf 16711885013) (lf 3539307)) (node (lf 29139004497941) (lf 1116994424628740248) (lf 66527500754985) (lf 10940022812)) (node (lf 1261718) (lf 1035941177416278150) (lf 66527500640313) (lf 827450)) (node (lf 8560118009301034123400) (lf 14027448465) (lf 3522863) (lf 8560118009301034123400))) (node (node (lf 112710479093899) (lf 3557187605) (lf 1567303803253391388) (lf 3342709)) (node (lf 10268893319) (lf 4094009373) (lf 1630362445917470794) (lf 12215148598)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 2007261) (lf 13825253454)) (node (lf 4094009387) (lf 118211795902611) (lf 3473729) (lf 4094009387)))) (node (node (node (lf 1335443) (lf 11142112670088899674150) (lf 12617996333166656897094) (lf 3342675)) (node (lf 44532435656719) (lf 11437260579666835947542) (lf 106993846205060452603936802) (lf 9664151568)) (node (lf 972878684850667668) (lf 581699) (lf 13577380161132188794928) (lf 11677417518)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 3350935) (lf 933978))) (node (node (lf 13355901063) (lf 3288702993) (lf 66526426882121) (lf 3342691)) (node (lf 5570256915) (lf 3825541145) (lf 1612345848116068390) (lf 10201096216)) (node (lf 85835946946058649289785356) (lf 47834057990151) (lf 1666395090623021106) (lf 12214550582)) (node (lf 3825606697) (lf 62127843434573) (lf 3309861) (lf 16107044970))) (node (node (lf 5033517067) (lf 63225878454323) (lf 14564270233) (lf 3285391)) (node (lf 954862087250813074) (lf 33539064422427) (lf 132506789404873) (lf 113260167282716)) (node (lf 18143888220177) (lf 5973286983) (lf 13872528070709319761976) (lf 16107044922)) (node (lf 58827831877675) (lf 16174948553) (lf 3359031) (lf 58827831877675))) (node (node (lf 1171471) (lf 7852236853) (lf 14832738461) (lf 3449251)) (node (lf 12282159251) (lf 103915929829532) (lf 1941613) (lf 13825761358)) (node (lf 1417385) (lf 58829979623499) (lf 1810621) (lf 131955220676686)) (node (lf 7315267629) (lf 1744981) (lf 3178821) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 97318524477583) (lf 119311441748167) (lf 3490135)) (node (lf 114910844559501) (lf 101167352135846) (lf 860261) (lf 15369109520)) (node (lf 50029725442067) (lf 11953940565911115726914) (lf 132507057660081) (lf 11677679662)) (node (lf 127005875314855) (lf 1695823) (lf 3547567) (lf 868453))) (node (node (lf 40133852274697) (lf 7583703057) (lf 14564384981) (lf 3457383)) (node (lf 10403111059) (lf 136901614297269) (lf 127558852821158) (lf 10201374744)) (node (lf 121506572230797) (lf 118211393167559) (lf 64329148440629) (lf 12214681654)) (node (lf 12416524455) (lf 62127843434513) (lf 3162411) (lf 136355548954736))) (node (node (lf 11476787339) (lf 63225610002451) (lf 52232909905947) (lf 3539313)) (node (lf 47830433718291) (lf 11584834534455803985946) (lf 136905372803273) (lf 15369207836)) (node (lf 319523) (lf 14564270279) (lf 136904835801273) (lf 737347)) (node (lf 58827831861259) (lf 1728595) (lf 3522871) (lf 58827831861259))) (node (node (lf 96216999387271) (lf 16443154611) (lf 6376087639) (lf 3359103)) (node (lf 14429642887) (lf 4228341807) (lf 13429720636300764741676) (lf 1335386)) (node (lf 1876141) (lf 58829979607051) (lf 1056831) (lf 14362124374)) (node (lf 15906218155) (lf 14564368595) (lf 3293509) (lf 15906218155))))) (node (node (node (node (lf 155655) (lf 15906349229) (lf 16443482325) (lf 3408207)) (node (lf 13892706443) (lf 16443154581) (lf 14765719760) (lf 3506559)) (node (lf 31337759301653) (lf 3825606689) (lf 1080994217999302828) (lf 1335402)) (node (lf 56628003282983) (lf 7315497035) (lf 1056881) (lf 14362230870))) (node (node (lf 9597689991) (lf 96218677297294) (lf 972895731106496662) (lf 3473755)) (node (lf 936845489248239752) (lf 3825655861) (lf 1941733) (lf 136349106503696)) (node (lf 10404224881745549475850) (lf 1876173) (lf 132506722107568) (lf 131953073193006)) (node (lf 6715398561535624495238) (lf 114912858267791) (lf 3244315) (lf 1876082))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 136903762043081) (lf 3441003)) (node (lf 14161436819) (lf 136901614182553) (lf 66528037642343) (lf 10201481240)) (node (lf 10403111055) (lf 118211393151111) (lf 1117027413064843444) (lf 13825065018)) (node (lf 12416524425) (lf 14027448521) (lf 3440943) (lf 12416524425))) (node (node (lf 15944059559947) (lf 98968060313746) (lf 1810525) (lf 3178869)) (node (lf 47832446984199) (lf 4094124061) (lf 59930565173291) (lf 136349911810076)) (node (lf 1400995) (lf 14027399305) (lf 136904768684216) (lf 16643981379)) (node (lf 94569476931722) (lf 63228026216531) (lf 3350935) (lf 94569476931722)))) (node (node (node (lf 1335431) (lf 26941189349391) (lf 48934106587159) (lf 3539279)) (node (lf 113811198697607) (lf 31339772698647) (lf 14765719760) (lf 10939924496)) (node (lf 119307280507029) (lf 11806492702015303909408) (lf 62129722499121) (lf 16643981347)) (node (lf 56628003266567) (lf 14832738507) (lf 3227907) (lf 15435874394))) (node (node (lf 11208351879) (lf 3288719377) (lf 1777753) (lf 3514795)) (node (lf 3422740499) (lf 66524279136281) (lf 56631493189671) (lf 95667712540696)) (node (lf 85772310036618) (lf 47834058006599) (lf 1666395641519816786) (lf 12214362166)) (node (lf 3288670247) (lf 114363102445710) (lf 3195173) (lf 131956831289446))) (node (node (lf 5033287691) (lf 32439284441139) (lf 14564368537) (lf 3178861)) (node (lf 46731190542357) (lf 1116994424628641944) (lf 108807751456828358694338600) (lf 95667980976156)) (node (lf 1261710) (lf 1035945575462789254) (lf 13872528070710125199448) (lf 1876026)) (node (lf 1400875) (lf 132505178595473) (lf 3162419) (lf 1400875))) (node (node (lf 95118293082253) (lf 7852171315) (lf 1810645) (lf 3252619)) (node (lf 12282175639) (lf 11658617006051033448476) (lf 1630362445917470762) (lf 475171)) (node (lf 1384611) (lf 8560262142083443769480) (lf 2007229) (lf 15369617486)) (node (lf 3020251149) (lf 14363033811) (lf 3506497) (lf 3020251149)))) (node (node (node (lf 89070240874630) (lf 11142112670088899674126) (lf 12617996333166656897046) (lf 3408215)) (node (lf 44533509398543) (lf 11437260579666835849238) (lf 106994141352965631956762658) (lf 113259361976336)) (node (lf 972878684850667656) (lf 614467) (lf 13577380161131920359472) (lf 11677491246)) (node (lf 88859811120682653817520134) (lf 14027432077) (lf 3449251) (lf 16643981402))) (node (node (lf 13356032135) (lf 7583703085) (lf 48934106505241) (lf 3359079)) (node (lf 10134659219) (lf 8120639529) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 2007157) (lf 12214640694)) (node (lf 7046832169) (lf 44535523155985) (lf 3326245) (lf 933994))) (node (node (lf 9597722763) (lf 63225475784723) (lf 16711884953) (lf 3375473)) (node (lf 954862087519248530) (lf 32439015923739) (lf 132506789404841) (lf 117658213859356)) (node (lf 2214830105) (lf 7047028807) (lf 136905641238745) (lf 933946)) (node (lf 32438747488267) (lf 14027399313) (lf 3424567) (lf 32438747488267))) (node (node (lf 43433863553039) (lf 93091568025198314593337364) (lf 1810589) (lf 3187075)) (node (lf 14429642899) (lf 516155) (lf 62129722712141) (lf 14362001443)) (node (lf 1482921) (lf 58829979639883) (lf 16443613405) (lf 13825359950)) (node (lf 7315365933) (lf 6241820755) (lf 3195205) (lf 7315365933)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 119311441748119) (lf 3539287)) (node (lf 792713258540826760) (lf 101167352135830) (lf 893029) (lf 126453501706256)) (node (lf 50029725442059) (lf 1679561) (lf 132506789224625) (lf 11677769774)) (node (lf 100617059360903) (lf 12322848423588720623686) (lf 3383707) (lf 1876074))) (node (node (lf 92918464454791) (lf 97318524526737) (lf 136903762043093) (lf 3506535)) (node (lf 12013723795) (lf 101717107875993) (lf 1044962122311188646) (lf 15369175064)) (node (lf 990878240020267148) (lf 127007486189767) (lf 66528305913909) (lf 131953610063926)) (node (lf 15637749927) (lf 62127843418129) (lf 3244331) (lf 16643981426))) (node (node (lf 13624270987) (lf 63225878437907) (lf 12765570287955625001034) (lf 3359091)) (node (lf 30238247673863) (lf 11584834533905444192282) (lf 136905372803241) (lf 126454307012636)) (node (lf 352291) (lf 15638012103) (lf 136905574121688) (lf 15435874371)) (node (lf 90067113590792198824411146) (lf 50033618231379) (lf 3359035) (lf 90067113590792198824411146))) (node (node (lf 11745239183) (lf 12685090997) (lf 6376087631) (lf 3383707)) (node (lf 14429905047) (lf 4228309039) (lf 13429734148748914294828) (lf 1876131)) (node (lf 1876149) (lf 113813212455051) (lf 778303) (lf 15369683030)) (node (lf 12685025453) (lf 14832804051) (lf 3342661) (lf 12685025453))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 14832803989) (lf 3440975)) (node (lf 113811198697611) (lf 9002857885867424759956) (lf 1802456) (lf 3539327)) (node (lf 48932092846103) (lf 8657444897) (lf 1974385) (lf 16107044899)) (node (lf 56628540153895) (lf 7315529805) (lf 3162371) (lf 136353804124246))) (node (node (lf 11208302727) (lf 1450033) (lf 118761685926038) (lf 3490139)) (node (lf 1204243) (lf 3825655849) (lf 2007269) (lf 85772107743256)) (node (lf 10404368996933625331722) (lf 1876181) (lf 1085497268139327664) (lf 11677876270)) (node (lf 8486285992611741450374) (lf 114363102478534) (lf 3375389) (lf 16643981413))) (node (node (lf 1138699) (lf 797232803100295312) (lf 119311441666201) (lf 3457387)) (node (lf 15944596496403) (lf 833265998702641304) (lf 62129454243913) (lf 136349643374616)) (node (lf 10335993998) (lf 127007486173319) (lf 2039929) (lf 14362001466)) (node (lf 15637881001) (lf 132505178595529) (lf 3457327) (lf 15637881001))) (node (node (lf 24740957921293) (lf 1482805) (lf 51133398294557) (lf 3277173)) (node (lf 10268893331) (lf 33539064504349) (lf 59930564976683) (lf 11677319203)) (node (lf 1466531) (lf 15638143177) (lf 1121530463204868280) (lf 117661569302606)) (node (lf 1417261) (lf 63228026183699) (lf 3375425) (lf 1417261)))) (node (node (node (lf 1204363) (lf 26941189316623) (lf 48934106488855) (lf 3162451)) (node (lf 13892968591) (lf 30239992635415) (lf 1859683) (lf 95667175669776)) (node (lf 828746454143238280) (lf 11806492702015303843872) (lf 13577380161132188991568) (lf 16644333688)) (node (lf 56628540137479) (lf 15906480331) (lf 3293443) (lf 868442))) (node (node (lf 13355835527) (lf 7583703087) (lf 66526426882133) (lf 3162467)) (node (lf 5570224147) (lf 3825639449) (lf 1612345848116297798) (lf 100065759117336)) (node (lf 1286173) (lf 56630151028807) (lf 1666395641519816754) (lf 113261912113206)) (node (lf 3825541159) (lf 113813011087502) (lf 3227941) (lf 15435972710))) (node (node (lf 2885902347) (lf 63225610018867) (lf 136903762026649) (lf 3244397)) (node (lf 86321931657363) (lf 1116994424494424216) (lf 108807751488355205353373736) (lf 100066027552796)) (node (lf 1228942) (lf 1646665) (lf 13872528070710125199416) (lf 15435874362)) (node (lf 32438747504683) (lf 16174948557) (lf 3326259) (lf 32438747504683))) (node (node (lf 918828891648401546) (lf 4094107701) (lf 14832803997) (lf 3375481)) (node (lf 14429659287) (lf 12685058205) (lf 1630362445917274154) (lf 1335354)) (node (lf 1417379) (lf 1663051) (lf 1941725) (lf 126457662455886)) (node (lf 7315234859) (lf 117661972979858) (lf 3522881) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 11142112670088899641358) (lf 12617996333166656798742) (lf 3424599)) (node (lf 114908697059469) (lf 11437260579116744491030) (lf 15302680738) (lf 117657408552976)) (node (lf 972878684850651272) (lf 680003) (lf 132507057856721) (lf 113261375242286)) (node (lf 100617059377319) (lf 15906611405) (lf 3482023) (lf 15435874405))) (node (node (lf 13745036271623) (lf 3288670225) (lf 66526426882073) (lf 3408231)) (node (lf 10403094675) (lf 8120639513) (lf 128108608413863) (lf 117657945423896)) (node (lf 85837127663781805736280076) (lf 56630687883271) (lf 66528306159701) (lf 15369420854)) (node (lf 7046897705) (lf 62127843434569) (lf 3162407) (lf 16643981418))) (node (node (lf 10403029131) (lf 32439284424723) (lf 136903761928345) (lf 3457393)) (node (lf 1237015) (lf 11584834534455804051498) (lf 136904835915977) (lf 10469720092)) (node (lf 2214830097) (lf 7047094345) (lf 136905641238713) (lf 16643981370)) (node (lf 58827831894059) (lf 16174948497) (lf 3473719) (lf 58827831894059))) (node (node (lf 9731956875) (lf 12416622771) (lf 14832803997) (lf 3219847)) (node (lf 118209782145171) (lf 516151) (lf 62129722712109) (lf 14362632278)) (node (lf 1876137) (lf 50033081278475) (lf 134156258083004) (lf 136353267253326)) (node (lf 11879686315) (lf 7852433491) (lf 3227973) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 96768768688294) (lf 119311441649815) (lf 3178841)) (node (lf 936828446616682632) (lf 101167352037526) (lf 958565) (lf 9664544784)) (node (lf 50031738724379) (lf 1745097) (lf 132506990739664) (lf 15369355310)) (node (lf 127005875364007) (lf 12322848423588720623630) (lf 3424537) (lf 16107044965))) (node (node (lf 110512261243017) (lf 132503030849709) (lf 14564384969) (lf 3228009)) (node (lf 14161207443) (lf 136901614297257) (lf 127558852591782) (lf 126454038577176)) (node (lf 990895282651873428) (lf 113812943986823) (lf 13724918087123332661300) (lf 12214747190)) (node (lf 12416589993) (lf 62127843385361) (lf 3309867) (lf 12416589993))) (node (node (lf 11476885643) (lf 92484965266054652776169490) (lf 12765570287955625000986) (lf 3391859)) (node (lf 47830433718279) (lf 1548349) (lf 8855486620552901755048) (lf 10469851164)) (node (lf 417827) (lf 13490512009) (lf 136905574121656) (lf 868419)) (node (lf 90068884478223274941366282) (lf 63227757764691) (lf 3391803) (lf 90068884478223274941366282))) (node (node (lf 13892722831) (lf 12416622741) (lf 6376054863) (lf 3408255)) (node (lf 118209782145159) (lf 4094107697) (lf 16175177933) (lf 15435874339)) (node (lf 1026919682631073954) (lf 13691871370) (lf 210015311609918) (lf 126458199326806)) (node (lf 11879686285) (lf 14832836821) (lf 3162439) (lf 11879686285))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 1761367) (lf 3457359)) (node (lf 11745222791) (lf 1499191) (lf 1802448) (lf 83572547584016)) (node (lf 84628054252200188107210772) (lf 11806195463340117327904) (lf 62129722695761) (lf 16107462768)) (node (lf 30239724199943) (lf 7315628109) (lf 3187075) (lf 827482))) (node (node (lf 13355786375) (lf 3288719405) (lf 118761685827734) (lf 3244381)) (node (lf 3422724115) (lf 3825655833) (lf 1892455) (lf 10200834072)) (node (lf 10537361555) (lf 125358554317000) (lf 64329148555347) (lf 136351119769646)) (node (lf 8486322021408760414342) (lf 936862535504150670) (lf 3522845) (lf 16644874360))) (node (node (lf 1812062219) (lf 1080961228892078224) (lf 136903762043033) (lf 3506539)) (node (lf 46732801122323) (lf 1116994424628740264) (lf 62129454243881) (lf 10469269532)) (node (lf 10335993998) (lf 963883583378350214) (lf 66528306077785) (lf 737338)) (node (lf 15637749897) (lf 16174948559) (lf 3506479) (lf 15637749897))) (node (node (lf 86321394720907) (lf 3825639475) (lf 51133398229021) (lf 3309941)) (node (lf 100615582834835) (lf 4094074909) (lf 58830516477995) (lf 12214255651)) (node (lf 1859747) (lf 14564270217) (lf 2007277) (lf 13825163342)) (node (lf 3288703019) (lf 102157552558725185994768402) (lf 3440961) (lf 3288703019)))) (node (node (node (lf 1335435) (lf 25841409253391) (lf 47834326425623) (lf 3277139)) (node (lf 7600842263877932630150) (lf 11437260579666835947558) (lf 63229100089443) (lf 100065222246416)) (node (lf 972861642219094152) (lf 11806492702015035408416) (lf 13577380161132188991536) (lf 100067235512366)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 3326211) (lf 16107044954))) (node (node (lf 11208417415) (lf 62125695688721) (lf 48934106603545) (lf 3309923)) (node (lf 3422773267) (lf 8120639541) (lf 1612345848116297766) (lf 10201022488)) (node (lf 51129505521691) (lf 56630687948871) (lf 1666395641519685682) (lf 117659958689846)) (node (lf 7046766631) (lf 1712209) (lf 3260709) (lf 136354877866086))) (node (node (lf 5033385995) (lf 32439150206995) (lf 16711885001) (lf 3342701)) (node (lf 99516339658901) (lf 33539064487979) (lf 136905372803303) (lf 10469457948)) (node (lf 10335993998) (lf 5436416071) (lf 13872528070710125068344) (lf 868410)) (node (lf 58827026571307) (lf 14027432081) (lf 3391797) (lf 58827026571307))) (node (node (lf 918828892453707914) (lf 7852204085) (lf 1810637) (lf 3424633)) (node (lf 118209782161559) (lf 12684992669) (lf 1630361895557480490) (lf 13825064995)) (node (lf 1482915) (lf 50033081294923) (lf 1941693) (lf 13825294414)) (node (lf 4094042157) (lf 14228807826) (lf 3547567) (lf 4094042157)))) (node (node (node (lf 1543626759) (lf 11142112669538808283150) (lf 12617996332616565440534) (lf 3473751)) (node (lf 114908697059465) (lf 101717107859607) (lf 827491) (lf 9664413712)) (node (lf 1269787) (lf 811075) (lf 132507057856689) (lf 117659421818926)) (node (lf 127005338443943) (lf 14832738445) (lf 3514795) (lf 15436914790))) (node (node (lf 22541666230281) (lf 7583703081) (lf 12691900403601361141784) (lf 3424615)) (node (lf 14161191059) (lf 101717107974297) (lf 127558852821190) (lf 10201284632)) (node (lf 121506572230805) (lf 98530627489893313900199942) (lf 66528306159669) (lf 126456051843126)) (node (lf 11879653543) (lf 44535523123217) (lf 3211559) (lf 16107061360))) (node (node (lf 10403045515) (lf 63225878470707) (lf 9150562459341049888920) (lf 3482023)) (node (lf 30238247673875) (lf 11584834534455804051482) (lf 136904835915945) (lf 10469810204)) (node (lf 2214797329) (lf 14027399367) (lf 136905641107641) (lf 14362001475)) (node (lf 58827026554891) (lf 8855378520966094717072) (lf 3506487) (lf 58827026554891))) (node (node (lf 9731956871) (lf 12685058227) (lf 14832738461) (lf 3416479)) (node (lf 12282159239) (lf 516143) (lf 62129722466349) (lf 737315)) (node (lf 1482925) (lf 58829174300683) (lf 1056863) (lf 14362034262)) (node (lf 12684992683) (lf 7852466261) (lf 3260741) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 118211661586583) (lf 3391835)) (node (lf 936845489248256140) (lf 100617260679318) (lf 1876195) (lf 131951059927056)) (node (lf 50031738707987) (lf 1876169) (lf 132506990739632) (lf 126455514972206)) (node (lf 127005338427527) (lf 12322848423588720590862) (lf 3490073) (lf 16108003440))) (node (node (lf 756688309946753158) (lf 97318524493969) (lf 16711885015) (lf 3342697)) (node (lf 12013756563) (lf 136901614297241) (lf 127008761233574) (lf 10201415704)) (node (lf 990895282651873420) (lf 127008023060679) (lf 16712114389) (lf 136351656640566)) (node (lf 11879653513) (lf 14027448525) (lf 3359023) (lf 11879653513))) (node (node (lf 13624369291) (lf 92487031301390908245950482) (lf 12765570287955624935450) (lf 3424627)) (node (lf 47832447000599) (lf 4094124085) (lf 9150634525732254580904) (lf 131951865233436)) (node (lf 811043) (lf 14564335817) (lf 136905573990584) (lf 16107044931)) (node (lf 90068884532266470469812234) (lf 63228026200147) (lf 3522875) (lf 90068884532266470469812234))) (node (node (lf 113811198713999) (lf 16443187381) (lf 14832836817) (lf 3441023)) (node (lf 7896026202252887867526) (lf 4094107681) (lf 16175177901) (lf 15436374118)) (node (lf 1368103) (lf 1679437) (lf 8658034801) (lf 14362165334)) (node (lf 15906250925) (lf 16443449557) (lf 3211591) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef611c822d0d19 0x1efe18883170959 0x1f060ac815f095d 0xea23e1c35f064d) (w 0x1a8a3e2c3ad06ae 0x1ef428947c78472 0x18ce33d86328f93 0x17923e5c6710b85)) (q (w 0x16642f647cd8cf6 0x19be338866e8bdb 0x8e418747cf8bce 0x1f4e33d85be8fa3) (w 0x1f5617b82f50e1d 0x15f22a5c4c30a95 0x19e42be47d78d06 0x1f6e33687d98b36))) (q (q (w 0x19b23eec67b0cd9 0x19ec2ed47df8c66 0x17e431485b08fc3 0x153a3f1c31902d2) (w 0x165431c454f8fb6 0xa6a3f2c4b30c73 0x1f6c2a547e78372 0x16fe3e685be8a97)) (q (w 0xa6a3eec7dd0ba1 0x6ec27047e98542 0x1fb601483aa8fd7 0x1fbe1d583890f85) (w 0x19e43f8c67b0ca5 0x130c2be85130fe7 0x1fde1bd83268feb 0x13e42d6866b0c99)))) (q (q (q (w 0x62410844f982d2 0x1fee116830e8ff3 0x1ff62be85990d09 0x8823ffc2e30dbd) (w 0xbd43944801811a 0x1fbc1d6480385e6 0x1f2626187c88fdf 0x1c42402c1d50425)) (q (w 0x144a388c2f705e6 0x19cc2e545498a92 0x97e0b4825f0b52 0xa3a2e5c0fb029d) (w 0xe4428f48078552 0xd7c21348098a46 0xf04193480b86ae 0x1792406c3570692))) (q (q (w 0x19ac2fa480f8fc2 0x12e2313c3190c4e 0x11442444811833a 0x20561e384889027) (w 0x1cba40bc0ed0299 0x20660a480eb01da 0x4a40dc08d0295 0x207e040881d8dea)) (q (w 0x2086387808d0e59 0x1c3c37480810025 0x3b4222810e8e1f 0x208e179830c888b) (w 0x1592412c6570c0d 0xf44244456588a6 0x18263158608904f 0x164c2e945c78b8e))))) (q (q (q (q (w 0x20a633b85dc8b27 0x4a37cc6f90025 0x49c09486ed8dda 0x11ac1e183269057) (w 0x20b6242848908de 0x15f2417c3410749 0xefc243467f8cfe 0x20ce193846f1063)) (q (w 0x20d641684510896 0xc9a3fec7fd0bb1 0x20e6237883788d6 0x20ee38c808d0ecd) (w 0x20f623d847d0eed 0x1dec41fc8350ec9 0x1d9a420c47908f6 0x1712421c6f90106))) (q (q (w 0xefc19348458b2a 0x1cbc23c8730908f 0x1dec23c87889093 0xc9c37d80129097) (w 0x174633d85d08df7 0x175a426c2930bca 0x19c430a45978b2e 0x185637480128baf)) (q (w 0x15f42e286570d01 0x16642e445c5842a 0x1ba62eb86048b93 0x1e12427c1e1043d) (w 0xa7a428c72f0552 0xafc14d4853833a 0x215e041814a90ab 0x5f242cc08d043d)))) (q (q (q (w 0xc6237ac77b0dea 0x16442d9485b8be2 0x2040a5459182d2 0x217607281488b67) (w 0x217e0b08165053d 0x53a430c081029d 0xf4441c4863811a 0x187e33b861e90cb)) (q (w 0x21a622e88678c26 0x20e419383cd0901 0x157c2b1853f09b2 0x21b62c0878490d7) (w 0x219639a88650e75 0x174a437c6390c2d 0x134441c45d38f96 0x21c633886048f97))) (q (q (w 0x184439c19d0445 0x2141d583a90696 0x21de1f1878a90eb 0x1f3433c48798f5a) (w 0x1b6a33cc57d061a 0x1d4a3e6c74d05c6 0x4a43dc6e105c6 0x4dc069485f90be)) (q (w 0x4a09bc0b5080a 0x203429146f18de2 0x6960b081a490fb 0x148428f836109bd) (w 0x1a0e315868290ff 0x220625084a50ab9 0x220e1af83650a45 0xb62442c5950ca9)))))) (q (q (q (q (q (w 0xb222cdc59b0bb6 0xc3a164c2cb02e6 0x19c432f42cb8456 0x197e1c4837c8bb7) (w 0x196a443c3ab075a 0x3b40a4465b8cf6 0x5c40bb82c68cf7 0x1cc40c4878a858f)) (q (w 0x222e09381489113 0xeaa446c66d0aa1 0x1794185488f875e 0xc2c40782d69123) (w 0x225633985849127 0x225e0b480050b52 0x197244cc1cf03ae 0x75410b465d8cee))) (q (q (w 0x22761b380409137 0xc3244fc2a90f69 0x12450c2130b7e 0xd2a2c2c5870b0a) (w 0xc41d5458786ae 0xa4c3ee85509147 0xeb42c383a88fbb 0x22960fa81e28b0f)) (q (w 0x229e15382a90d89 0x1c9a407c80f05b1 0xa4a454c75503aa 0xf1419348ab8312) (w 0x22be0c48216915b 0x53a2ccc5990bbd 0x62425945df81aa 0x22ce044814c9163)))) (q (q (q (w 0x223245ac2a9061d 0x1fc4300488d8986 0x16562ca85e88c03 0x1fc60bf81cb0445) (w 0x15ec2bb82e31125 0x16562ca86549127 0x95c4494655861e 0x22de12b85309127)) (q (w 0x150a457c57b115d 0x195c322454387fe 0x7dc0fd821e8c8b 0x22ee0db821e9173) (w 0x190245ec25705ad 0xf141d546418cee 0x146628c8502917f 0x1472460c59905a9))) (q (q (w 0x62414748c389a2 0x1836339860c918b 0x1f42463c3c70901 0x1a7a3e8c57b0aee) (w 0x8b4464c7230456 0x1ef446448cb840e 0x2336260855a9193 0x109419c8439064d)) (q (w 0xd641a448cf8852 0x234e214842511a3 0x69246ac6710c6d 0x15c1d447e78fce) (w 0x23661fe832691af 0x137a46dc08d0751 0x237628e85210382 0x121246fc3ff064d))))) (q (q (q (q (w 0x10f419348e187fe 0x7ec17848e38872 0x239e060812a91cb 0xc9a2e9c5d30421) (w 0x92414f48e9889e 0x23b60b882cc91d7 0x12ba477c8e3084d 0x13042b148f18fbe)) (q (w 0x71426e48f38542 0x13b247ac55b0abe 0xf0c42348f78c8a 0x23e604683ac908f) (w 0x207247dc3c70749 0xa7a47ec6f908f2 0x52405f87e78fce 0x1aa400948ff81e2))) (q (q (w 0x1dac23d87888d53 0x1444a85f09203 0xe401a85f18632 0x41c08480cb018a) (w 0x95444b403982a2 0x11ec3c940cb8496 0xfec242424b8eea 0x5ae0b58012912b)) (q (w 0x240e37c847b0de1 0x52a482c3d1064d 0x11ec396490780ea 0x11ec35b49098e62) (w 0xe3c242490b8d66 0xc8422b890d8912 0x11e43b2490f8636 0x1212488c83d0ece)))) (q (q (q (w 0x1d1a489c48706be 0x1b4a48ac74508f2 0x1e2a48bc777023a 0x1c6248cc77d08f2) (w 0x1ada48dc71708f2 0x1e3a48ec6b508f2 0xd1a48fc78108f2 0x20c0a6492186b2)) (q (w 0x156c0e2855e9247 0x249e130829a924b 0x116c494c61f0cf9 0xdd42f8492b8afa) (w 0xd5c25e437586de 0xb4c298492d86c2 0xd74021492f89de 0x133c2914027804e))) (q (q (w 0x1144225832686bb 0x89426085229263 0x24ce15a830f0aa2 0x2412474c44911d1) (w 0x8c0214905879a 0x10a249ac0a3013e 0x22ec11149378682 0x235e02f88d69177)) (q (w 0x10233ec67d0af9 0x1ff414849398386 0xa442cb86188ffb 0x1a06340857c8b2f) (w 0x1862303c6070cae 0x19f232bc57d0d06 0x17ec18c46838cee 0x81610281408bf7))))))) (q (q (q (q (q (q (w 0x156a49dc083029d 0x18ac30c493d8a2a 0x24fe1d7839a8c33 0x15f416d85990d09) (w 0x17662f785d89283 0x250e21080310849 0x250e4a183490841 0x12024a2c43f11e9)) (q (w 0xbc0d24947887e 0x12024a4c2990536 0x12024a5c3950722 0x1fcc2be494d927a) (w 0x253e26184ac8fe7 0x158a4a8c0bd0535 0x254e26b84b90372 0x135c4aac1990971))) (q (q (w 0x17d62fa831892af 0x12dc25c8033068d 0x12dc3f584be92b3 0x177634185dc8fd7) (w 0x133c2ad468385b2 0x25761d7848692b7 0xc62245c3af0915 0x6bc26645f98bf2)) (q (w 0x18920d7c4ad0966 0x177416b46258c56 0x18de43886368bbb 0x21c62be892908b9) (w 0x24a624383fd0911 0x10824afc32f0735 0x133c28e49618682 0x2596153830e92c7)))) (q (q (q (w 0x68a131c16504c5 0x59c24a41a382c2 0x78e0b181e2892b 0x140a0d3c161034d) (w 0x128426e45038946 0x138625084e089bb 0x150a26fc4a109bd 0x58c4524543894a)) (q (w 0x7760ad81dc914b 0x132a0efc15b03bd 0x126426644cb8932 0x14f624e853c899b) (w 0x63a12ec15d04b9 0x126c27d418f82b2 0xf9e18a83e689f7 0x64a0edc15b03b5))) (q (q (w 0x5640c8419382b2 0xcde18883368323 0x1242249c15f0925 0x128c28c449182be) (w 0x201e17a88068a33 0x226212fc15d04bd 0xc4c1ba489982b6 0x21ae440886a86eb)) (q (w 0x122c6c58d0009 0x1624002458f8b1e 0x162c580048b13 0x5a22c5c5a902d1) (w 0x16b40b445a98b56 0x16b62d781688b57 0x9ca0b4c5b102d1 0x17cc18c42738b9e))))) (q (q (q (q (w 0xc662fb83188b5f 0x9ca2bec6850af9 0x19c42ce42738cee 0x167e315859e8b3b) (w 0x18b22d3c5ef0b4d 0x19cc2fe45b18ce6 0x168633985a08b9f 0x16e22dac6730b69)) (q (w 0x19d42c445b98ce6 0x16a633a85a88b13 0x18f22d7c6750b5d 0x19ac00245ef8cd6) (w 0x16ae33585aa800b 0x16b22f9c66b0be9 0x194418c45ad8ca2 0x1636314858c8633))) (q (q (w 0x17322fac6290bf1 0x178c2c745cd8bc6 0x5860b080128b1f 0x4a0b7c16f0025) (w 0x58c009416782ce 0x5960b2801282c7 0x4a0b6c16d0025 0x1c2400945e38dfe)) (q (w 0x17e638380128bef 0x4a2fec6c90025 0x1c0c00946298e1a 0x4e34580128c57) (w 0x5f2005c00b02f9 0x440be400f801e 0x5f618b84928023 0x5f2248c3170921)))) (q (q (q (w 0x125c248417d892e 0x124e24f84948923 0x1f2224ac3910a31 0x1c43a45198afe) (w 0x18f643784ac8c5b 0x10c6218842d0be9 0x14661d783cf0a31 0x1c9a328c3290749)) (q (w 0xdcc4af466b8b02 0x19ce30f86028ce3 0x1f9a33ac2e30615 0x179233bc009017a) (w 0x1ba41d046858fb2 0x1b2627e88dc8d17 0x52a37fc86708c1 0x1c1e0388703822e))) (q (q (w 0xdf2384c2390a21 0xeac1d2870d80b6 0xcc419585f08f93 0x52c029813a90eb) (w 0xf1c243495f8252 0x25a6342830e92cf 0x4fc059828101a1 0x18c2140c1490276)) (q (w 0x181c1ce46318b1e 0x11c41e784868c0f 0x25b608b813e92d7 0x15424b7c1b104bd) (w 0x13043e7c30f0f9e 0x25c6290851d044a 0x25ce260817f0979 0x4aa4bac0fb084d)))))) (q (q (q (q (q (w 0x1c40a649778012 0x1fa612487e892f3 0x12b422d86250c75 0xc2a31dc373065e) (w 0x1c7441b497b8d0a 0x1c1a583aa906f 0x5824bec37d00b6 0xcac1ba497f8056)) (q (w 0x12424c1c3311303 0x191430b46318c62 0xcbc247841109d2 0x5324c2c3e306e6) (w 0x3dc0a6498780ee 0x262e41b84849313 0x1c44c6c0d50299 0x175c1ce8413131f))) (q (q (w 0x11843118621104a 0x3641ba8149022e 0x104c198832b01aa 0xf8c372871b0822) (w 0x195a310c7150e2e 0x10ac1f886210e22 0x121c1d7844b0d56 0xc9c4c58439106e)) (q (w 0x25a2310c7250e3a 0x1c4411c82b502ae 0xf241e3868d0e46 0x112c35587270c42) (w 0x121c38e83271316 0x246a310c719106e 0x1c7419384850872 0x144a310c621106e)))) (q (q (q (w 0x262a2cac30f0b2a 0x1c7419386210892 0x1a3622484848c43 0x4ea33bc0c30ced) (w 0x342085c1490216 0x20de0a0813f016a 0x14724c5c02d0851 0xdcc49549918982)) (q (w 0x1fac28c871e9257 0x1824329839b0652 0xdcc39187d70fb2 0x1c8424983af079a) (w 0x11bc393871d090e 0x1c6438a87110c42 0x265607684249327 0x11d623a8477064d))) (q (q (w 0x11de08b8071028d 0x5224cbc5910c9d 0x266e08b899981aa 0x109c21080bd07dd) (w 0x267e24984b6933b 0x26861ad83570a39 0x268e29083610a3d 0xcc420a80170741)) (q (w 0x1a163428822934b 0x12424d3c329096d 0x17bc32649a98c5e 0x26ae2c8863e8bdf) (w 0x26b625f835b0971 0xc3a4c8c9910959 0x241424349af8bca 0x26ce19784109363))))) (q (q (q (q (w 0x26d64d884390909 0x26de18e83571339 0x26e618e833f1339 0x14ba4ddc9b70911) (w 0x244c4c949bd87b2 0x10b419883749327 0x52406a8413082e 0x117422d81170232)) (q (w 0x19fc33e85d70c3e 0x1c9c372871b07c6 0x10f44dd4331869a 0x1b2c38c83310e2e) (w 0x264c231883908e6 0xcc639283990e3a 0x44c08a80b301a5 0x1b96150830a885b))) (q (q (w 0x7762d585bb03b9 0x68a2d5c0710295 0x1c9e25c84b70066 0xa7c14e827504c5) (w 0x26fe07b81a11327 0x2706150842b0abd 0xc9a4e1c4d9064d 0x12da4e2c4430876)) (q (w 0xd644ac49c789aa 0x113419349c9896e 0xe3c3e1444d88aa 0xa5c0d1438f87fa) (w 0x109c25d802f0372 0x150415c855c8347 0x162c2dc81da88ab 0x19fc2ed852a8977)))) (q (q (q (w 0x272e15e85628f87 0x273618e83210c41 0x273e1c4838b128d 0xca4197899d0e2d) (w 0x12041e787bc93a3 0x20e4310848b0a26 0x1c8c3ec86530e3a 0xcc426084cf09aa)) (q (w 0x122c4d3839a8c43 0x18241f1892b08c6 0xdcc31087250fae 0x1ef624987210e32) (w 0x20e4194893f128d 0x1ef438b89b90346 0x124c38e87d70c12 0x158c38c872106e6))) (q (q (w 0x13ea0d1c3310c42 0x141c0f681af0bde 0x13a42778355070a 0x2354320839b095a) (w 0x1f5c33f867d0c12 0x68c38f848f13a2 0x1c6c3908373139a 0x1c9438c83310a8a)) (q (w 0x6be1f189b28347 0x6ba2f7c1170291 0x266c23046218cae 0x1f5c30c86250826) (w 0x1c5c1f1872106e6 0x1c640d1842b087e 0x12b20d1c3310e4a 0x1f40a543318c72)))))))) (q (q (q (q (q (q (q (w 0x1ef61a084b68caf 0x1fb61a187ed084d 0x23d618e853f11e9 0x225a49fc2370b21) (w 0xce44ce49a7808e 0x16bc2ff49b3863a 0x24fe119893e8bff 0x6162648185095d)) (q (w 0x236212fc26704bd 0x130425e42678716 0x22b61e088ac91b3 0xd04417870d0755) (w 0x274602f814a8e1b 0x1f6c2a849d3875a 0x27561aa84ac8fb7 0xeaa4ebc1d909dd))) (q (q (w 0xfe41f749d980fa 0x109c05e896093b7 0x2e449b49dd8682 0xd943f549df8182) (w 0x1f41d449e1896e 0x135c161856293c7 0x271e19d89c689af 0x51a4f2c3e30825)) (q (w 0xf8c20849e7824e 0x27ae078814893d3 0x105a446c7d91119 0x121a4f6c45b10ce) (w 0x273441949ef9072 0x20ce0d187150e3a 0x27c618d83590f91 0x1c544e688471066)))) (q (q (q (w 0xa62419c71d0346 0x113c4f749f38492 0x9742e685fa93eb 0x12cc1fb828d04d6) (w 0x4741b8852b0a62 0x117422d80a9091e 0x176c4f484170e3e 0xcec30c862511aa)) (q (w 0x1f243eb867f0652 0x26cc38b83e30e42 0x118c38c87130e36 0x1c9441c834d08de) (w 0x20cc24084730d96 0x1c5438e89cd108e 0x15cc2ad41a38346 0xdc626c851d04bb))) (q (q (w 0x157a2e6c4811072 0x100c19347138a82 0x20ce4fa84888e37 0x68c4e6c5830e45) (w 0x6bc247863c93eb 0x133c38f8721065e 0x1c5c392851d0982 0x10ac474843f09fa)) (q (w 0x1c6438e85cd0e3a 0x27d40d1866b0e2a 0x68c474866a8b9b 0x121231ec71d079a) (w 0x18f438e890508d6 0x20c22e6c9f50b9a 0x18f622788e91072 0x68c33585cd0e3a))))) (q (q (q (q (w 0x160c1b887228e2b 0x1c54240871d1072 0xdc60d1866b0346 0x68c1b883c71399) (w 0xefc47441a38b9a 0x173612d858486e3 0x1472333c58d0ccd 0x3ac0a6466b8aa6)) (q (w 0x1c6603e814c8e2b 0x1c7e1b281c109c1 0x582390c11d08b9 0x77a391c02f017a) (w 0x18522dcc58b0b72 0xb8c3424831824e 0x273615a873e8d0b 0x1b32418c1291061))) (q (q (w 0x8a42c549f582aa 0xab418549f7844e 0x3c30a49f985be 0x27ee00587350022) (w 0x87a03cc0790441 0x2141d649fd847a 0xfb61fc83ec93ff 0x280645d81a70445)) (q (w 0x21a64f483e310d1 0x229611088a50445 0xeaa501c1970971 0x244c22b4a05811a) (w 0xcbc34581ae940f 0xf8c37f81ae8d17 0x118443384108dff 0x27ee39a89fa90cf)))) (q (q (q (w 0x27404f81bf004d 0x8b426187ce837f 0x15443ef84b08f9f 0x5023efc2b50986) (w 0x24d2504c13f016a 0x28e05181c706d2 0x87249ac1bb034d 0x7ec2904197832e)) (q (w 0x264631c89909417 0x109a2b0c5330ac1 0x21fa391c4210e46 0x87a506c171047a) (w 0x5fc1114a0f8a36 0x284e2f687d09423 0x208a50ac5c90425 0x2134187480f901e))) (q (q (w 0x285e4ed8426909b 0x78a50cc0bb02c9 0x229450081a702e2 0xeaa50dca0100ba) (w 0x229232fc8f90cbe 0x225a47cc22300ba 0x67414e4a1d83d2 0x58c0b08222943f)) (q (w 0x2136153884c9443 0x1a5a4e9c08313a5 0x8b4115878f0796 0x23741c683a89447) (w 0x554411480d901a 0x55c3e84a2585c6 0x26260448988944f 0x12f2514c0f30291)))))) (q (q (q (q (q (w 0x3cc3544a2b86ca 0xd0425f40f38d6a 0x6e4131829a945b 0x28be4c981a502e6) (w 0x62e0c58183112d 0x1a42518c7e105ad 0x95c2974a33845e 0xc442ff8336946b)) (q (w 0x28de32e852e8bff 0xa3a51cc5c90421 0x1ef43cb4a3b84ae 0x259251ec49f0942) (w 0x10643f74965845a 0x16fc108441987f2 0x28fe1bd83a88b7f 0x29061b2835b084d))) (q (q (w 0x290e2f285d1051d 0x10a4212802d11a1 0x2916015899291a3 0xb425f4a47945e) (w 0x3c440e4a498056 0x3407f4a4b81ee 0x292c0a740ff800e 0xb540bf89f2949b)) (q (w 0x27ce2e485990422 0xa7414c80f71431 0x294624984be949f 0x12e219ec33d117d) (w 0x5fc10848bf899e 0x15dc06f884c94a7 0x211a426c1570af6 0x2956242848908da)))) (q (q (q (w 0x295e07280e90df1 0x212c42688350d6d 0x532426c4791222 0x1be252cc07d14ae) (w 0x24440a580b91146 0x1a5c03e83c90e32 0x1c6623c8911109a 0x2841d581c7004d)) (q (w 0x247c03e8a590a46 0x8ac1168a230d2e 0x11e44888719044a 0x53405c88fc804f) (w 0x24441d183450296 0x5fc0c4891914a2 0x212c41c41c7804e 0x28aa1a2c1c7090e))) (q (q (w 0x24640bf83450676 0x122448880270312 0x2fc0a44027838e 0x5320e3c0f10536) (w 0x1be40448345805e 0x9c3988a4f038e 0x20b2013c4791222 0x3c447e43a38c7a)) (q (w 0xcec41c463d81ee 0x1f4c2f28a248e33 0x1c42bd8577042a 0x1b5448a807d0d2e) (w 0x2fc14f817f024e 0x11e441e88430292 0x244431e814d0112 0x53403e86970456))))) (q (q (q (q (w 0x213623c89110c7a 0x1b540aa88930f21 0x210c08b8127122a 0x20f40a681490112) (w 0xe8c16448439222 0x2444425884314ae 0x212401382a108f2 0x6fc1d34843909a)) (q (w 0x23a41c58397074f 0x296424484870592 0x210c34b807d0792 0x9c23c89111096) (w 0xdc42434027909a 0x13dc2c542c9890a 0x32406285110b0a 0x42408383bb006a))) (q (q (w 0xd2a01ac5770072 0x28fc474403986b6 0x144c20188cc818b 0xb2424483af108e) (w 0x15dc21584350f26 0x32648884791096 0xd42cf85eb0fa1 0x1d6437b87870192)) (q (w 0x9c041898d008a 0x8bc0a884791222 0xdc4201855e806b 0xd45098658820f) (w 0x41c423403582a2 0x41c0628488820f 0x2444041884b0592 0x31415a8792818b)))) (q (q (q (w 0x9c23c80350542 0xff41ac87f6806b 0xeac24484870752 0x32408440c5878e) (w 0x179c2f4859d110a 0x26342bb8a250562 0xdc1178151122a 0x20c062891f006a)) (q (w 0xd64258911004e 0xd434b83c9074d 0x4040a5805f00aa 0x2444013808308f2) (w 0xde1ac834a806b 0x31642588351221 0xd623c80350d6e 0x1b54064c1290295))) (q (q (w 0x24440138083006a 0x21cc1a5402788f2 0x1c4e9805d01fe 0x197a01ac14b029a) (w 0x31401a86f90062 0x246c0a6814b0172 0x11e441e80271076 0x1be201ac9110786)) (q (w 0xd41d588d70062 0x20ec0a6814b0172 0x2444013883d08f2 0x18c0328896804f) (w 0x18e247852c806b 0xe7a032c4d90a39 0xee428940c5865e 0x42646281a2820f))))))) (q (q (q (q (q (q (w 0x16f20a8c8c10af9 0x17da164c1db0b1a 0xe9e3d1800f0016 0x1d2c007800b0dd9) (w 0x3a4043814c8777 0x58c0b0821c89ef 0x25fa2cec00f0016 0x167e10f821d00ae)) (q (w 0x16722f3c3730e9d 0x2340d2459d8022 0x26b41a345eb8056 0xa7c05f89ea8cb3) (w 0x6f40dc821c8fa3 0x210e3f286228fef 0x52a424c4ff1419 0x3ac07480e50e1e))) (q (q (w 0x1c3e17a82f70292 0x200a426c2f30e51 0x21243a848978e2a 0x181446a84b10986) (w 0x23443a2832f0742 0x15ec0bf819d0e9a 0x1d54038817901d6 0x2343a18803057e)) (q (w 0x1d3c1b9829f05e6 0x2fc06087430e8e 0x225c40180eb011a 0x2040b682f30e1e) (w 0x1c3e3888897010e 0xeec44bc74b0021 0xadc179870f0777 0xb32387c8030576)))) (q (q (q (w 0x10e440648a3887e 0x1d543ef8751119e 0x1abc3a688970572 0x1c3c2bc82f30e96) (w 0xca421581b902fe 0x2fc14f819d0692 0x304214842506b2 0x5dc45147df81f6)) (q (w 0xa7c0dc870f0fbe 0x217c0608425017e 0x17aa3efc71101f6 0x67438845eb926e) (w 0x6e43ef85eb11a2 0x217c05f80c1053e 0x15c0a645eb81f6 0x137a2f5c0fb0bd6))) (q (q (w 0x241429147df9482 0x3ec2f58148901b 0x66c04388a48bd7 0x17ae2f580070e22) (w 0x87404381b9034d 0xdcc1cd4897843e 0x23060938a289147 0x11c424383930281)) (q (w 0x17ae2f58802918b 0x21c03d80810025 0x1d403b885e919b 0x123c39b48cf81f6) (w 0x23f6215848891a3 0x2456231842b0909 0x2466524819f0441 0x121248dca430611))))) (q (q (q (q (w 0xf4c193491f88a6 0xbc1104937879e 0x1640f1497f8052 0x6e40b887f70442) (w 0x130c28747f7837a 0xe6a4e9c22d131b 0x147a506c4110dd2 0xdcc3034a13899e)) (q (w 0x2414240460788f6 0x15d413d855c9447 0xdcc22f4a298a82 0x267400483489457) (w 0xd942704a3f87de 0x29662ac81c51487 0x85252dc1d509d5 0x13541934a5d8b8e))) (q (q (w 0xf2403f83a894bf 0x11d4177857480ff 0x123c3f2868094c3 0x27b61f189ec8fcb) (w 0x1aba531c70f0221 0x18a2532c755086a 0x1f42533c6a9086a 0xd8438d47d181e2)) (q (w 0x1c6e244890d090a 0x283e1b08a0f09b9 0x29a618e832107ad 0x1092535c2790531) (w 0xd6c4a14a6d8182 0x16410e49438842 0xa6405d826280b3 0x140c2ba40bb853a)))) (q (q (q (w 0x882537c32108d6 0x24c4413405980b2 0x21bc2574a718636 0xe450783aa90df) (w 0xc6c1be87c4941f 0x123c42184608f8b 0x1222421c57b06e6 0x3a430a4a7391c6)) (q (w 0xda408a461581ca 0x9a08ac4df06ca 0x7fc24a4027880e 0x125607d8a4a86d3) (w 0x19230ac0eb0c29 0x11e44f243c5878a 0x292e074898693cb 0x19c2424c1791091))) (q (q (w 0xd7c4db467188f6 0x6be23d81ae936f 0x27e24f8c35f13e1 0x172c52649f985e6) (w 0x274e2bf89d2949b 0x26fa47ac32511e9 0x11ec31049bf8012 0xb260ad82c88c43)) (q (w 0x1c6a4b2c2f512c9 0x5e4530471b8942 0x152e2bf854a94c3 0x1bfa4d2c47d1349) (w 0x11e443346ff88f6 0x228617b88a090cf 0x28320c5c1590315 0xbdc3e74a0d88fa)))))) (q (q (q (q (q (w 0x18ee23e863a8f9f 0x27ca4b8c58112e1 0x160449942f985f2 0x27a623c89e89267) (w 0x2592221c4431365 0x11ec49549658b06 0x21a623c88689257 0x197a345c47d0d15)) (q (w 0x11e44f6465f811a 0x261623e89849367 0x283a3e7c5830f9d 0xa44c548bb9176) (w 0x27b60cd89929317 0x12ba2efc0710bbd 0x1c4bb49f3891e 0x283e27987e292ef))) (q (q (w 0x12d601984b51269 0x87402c81f903c5 0x29d619784b083f3 0x882493c0f1124d) (w 0x1a2a53bc07102fe 0x2fc1314a7986e6 0x98c00481a494f7 0x1284251851e834b)) (q (w 0x29fe1978a0c94fb 0x21fa1a4c349084d 0x27aa540c19d032a 0x9e453d4a83824e) (w 0xd2a53dc14f0536 0x2a1632f87c58f8a 0x13822cfc05d0b3d 0x86a543c4b9135a)))) (q (q (q (w 0x118c4ae4a8980ba 0xfec1eb84809517 0x522546c31d0642 0x16dc0c74a8f81d6) (w 0x132e4d584ca9523 0x293a044c0890679 0x66c0b0433d82c2 0x3dc5104a93949e)) (q (w 0xf8c4334a9581e2 0x2a5e03d814c90cf 0x1eea54cca190531 0x1ed254dc7ad0986) (w 0x288254ec7a90986 0x443144a9f8022 0x2a863d3800b001e 0x91a32cc659097d))) (q (q (w 0x146c46d495792ae 0x13ba551c4b90cb2 0xf8c2954aa586e6 0x2aa623888e2954f) (w 0x2c007801102cd 0x440b04aab893e 0x1a841dc8772955b 0x17862d685e0955f)) (q (w 0xa72558c4c30a99 0x10d44f24ab38062 0xac014829c956b 0xd841af8562956f) (w 0x241428085209573 0x2a4255dc8e90892 0x7045434a918b52 0x2afe07a829a957b))))) (q (q (q (q (w 0x1f72560c19d0531 0x1f76155843501be 0x2a8a561c0fb143d 0x21cc11088a500c2) (w 0x26fc0ce8659011a 0x95c1484aa38926 0x20e421e882c958b 0x242c35d891d158f)) (q (w 0x101c07c80f2923b 0x3c407b86a881e7 0x3c005862a9593 0x58a565c79b0022) (w 0x1bc20b1c0110016 0x1dac008800f0016 0x2b3e38881a2959b 0x1d12568c4cf0e4d))) (q (q (w 0x1d4c3a6874714f2 0x14fc4824a798e9e 0x15d423f851c95a7 0x72c10e4ad58ab6) (w 0x1cc3b94ad782fe 0x1ca40ea873895b3 0x4f402a806c95b7 0xbcc51d4add8282)) (q (w 0xac0f1821e9477 0x3c0094adf800e 0x4400585e295c3 0xe9a571c797001e) (w 0x171c1ce43a78022 0x28e42be45c78426 0x2c605885309473 0x28721e5c3cb0a45)))) (q (q (q (w 0x287610a82110092 0x274a2eec2f30bb9 0xc2232ac22d0caa 0x8b418645bf8b7e) (w 0x95612a829493a7 0x158a51ac3e31469 0x1c6e229855f0e36 0x25e1b180970081)) (q (w 0x2b9625284a10ab5 0xe7419783730f51 0x6243d44ae7873e 0x2ba610a88050e72) (w 0x2bae2c185810f71 0x293a4b4c2a912d1 0x5dc4764aed80b2 0x2bbe2ec880691db))) (q (q (w 0x532578c4950291 0x2bd60758af3811a 0x13dc57bc1291039 0x2bde57b814a95f3) (w 0x2af6408819d1579 0x84410980190325 0x2bee00e81908327 0x64a57ec12710b9)) (q (w 0xeaa0c9c58b0b6a 0x1ec0a54aff80e2 0xb3c28484ea9603 0x2c1632284ea9607) (w 0x1962042c085043d 0x4a44834a499492 0x2c26043881c960f 0x1572585c2f30fb1))))))))) (q (q (q (q (q (q (q (q (w 0xf342904b0d899e 0x23a422784dd161f 0x157a588c55d0abe 0x8f437a4b1388a6) (w 0x26841d54b158482 0xf242444b1791ba 0x121423689369633 0x25ac4988b1b8912)) (q (w 0x2c7e23188c6963b 0x280400380330cbd 0x8e40834a018446 0x1ad457e86d29643) (w 0x1a5440e815702aa 0x2c8e03d80870102 0x279a592c05d1039 0x25fc59249e781ca))) (q (q (w 0x1f62592c0b9043e 0x2be43694b279222 0x2e40ab81550d6a 0x2be6591814d0296) (w 0x24c2594c9170bb9 0xbbc37a4b2b877e 0x2c2c3a24b2d85da 0x24d60158934965f)) (q (w 0x1e12598c2f30cf1 0xfd429e491f923e 0x2cd62da858a9667 0x1e0a59bc4ff0de9) (w 0x1cbc3a28b3984ae 0x26f629989bc9677 0x207a59ec4d91019 0x207e0a4814b01ca)))) (q (q (q (w 0x79c2c58585002a 0xc2c16a82a50546 0x166408b8121023e 0x15f433c85dd0bda) (w 0x1de43ab87771082 0x1cbc3a282f30de6 0x17bc16b40159676 0xbcc14880d505e6)) (q (w 0x17443f0872f0e8a 0x1ad4153830b0bca 0x1d141798b3b002a 0x1a344d840158e5e) (w 0x160c3c287810d1b 0x177259fc77b0b02 0x33c420813d022e 0x1c0c5184b418eee))) (q (q (w 0x1ad415383090bca 0x2cb437a82571682 0x89411d823f0f06 0x1a5403d8b3f05e6) (w 0x13dc57b4a3195f2 0x2c940a549e793ce 0x1a5403d8a9715ef 0x2cfc00a8a3115f2)) (q (w 0x207200ac7450e5e 0x279c40f8081024e 0x4a458449e789ee 0x3540a4814d024e) (w 0x17942e88783158a 0x2cfc1798225061e 0x1212518c6b5054e 0x2bdc0a64a07940e))))) (q (q (q (q (w 0x5340938b0895ef 0x2cc09e4b098292 0x20440e8b09024e 0x28c4059caf7010e) (w 0x5416e872f13ce 0x10040a04a318e8a 0x121c49b80990283 0x2be434a877b090a)) (q (w 0x2be434a807b15ee 0x5600a82dd1462 0x22f204cc2e31661 0x45c3c188bd85e6) (w 0x1f8439784f7103e 0x1b4c17188230bca 0x28c61128745002a 0x247e5188581123d))) (q (q (w 0x1214243844b126d 0x247c57c86951463 0x245c45e491f8ef6 0x2bde2f287e10f06) (w 0xbcc39782a7060e 0xb8c48f86b502a6 0x8943a280150da6 0x177441e883e923f)) (q (w 0x1dec27b881f022e 0xa9c44985dc903f 0x95c40f86b5122e 0x1b4c171872f0f06) (w 0xbc240fc745002a 0x2c4413d889703ee 0x15ac28f8a1309b6 0x2b4c290456b8ade)))) (q (q (q (w 0x23a44a6483d8aea 0x15ac41e856709fa 0x16042c187850f02 0x15ae48f80150ef6) (w 0x54c34a8a310d69 0x1dec2b5881f15f2 0x177200ac0150da6 0x3fc095456b84ae)) (q (w 0xf4c0a580b91026 0x543bd8839152e 0x11cc00a481f80f6 0x224e57b8822907f) (w 0x207c34a8af71449 0x1b4c171872f044a 0x2c9a44bc745107e 0x1f8416c81cb10b2))) (q (q (w 0x1a540aa830b0bca 0xbcc428881f122e 0x1d1441f86d305c6 0x8e44494917912e) (w 0xb8c3bd8b3d0f02 0x207c34a86d302aa 0x225c48b883908d6 0x1cbc3a2877b107e)) (q (w 0x1f8445e481f802a 0x15b428e483f8bca 0x11ac48284d91127 0x1e143c088979072) (w 0x1dec40f85810b06 0xda42ba4015802a 0x1fdc59b481f890e 0x247e2bf8ab0922f)))))) (q (q (q (q (q (w 0x12bc25983530999 0x220c1ca8326929b 0x26c424488838a42 0x1a54512c3d51252) (w 0xe5c05185249563 0x121c4748453072a 0x1e0434a83d50912 0x1dec112822d0456)) (q (w 0xe560ea877e8147 0x54617981d502a1 0x23a21cbc8e90911 0x1496243848908e2) (w 0x22b2569c1210eed 0x2ccc2984af78a7e 0x19a42488b098a5a 0x2c462c585910b62))) (q (q (w 0x32a2e9c5d3100d 0x73410840cb802e 0x85c02380ca964b 0x89c3bf81d505b2) (w 0xc2440382930452 0x20a42f685c90bb2 0x1de43ab867d0afa 0x6242c082f30de6)) (q (w 0x2841b388388197 0x1dec0388489090e 0xb644cd8292964f 0x17042e188290b26) (w 0x1a541ea8b27115e 0x894116822b0f02 0xbcc3bf81d50b7e 0x32e06581890b02)))) (q (q (q (w 0x1a542dfc3d5090d 0x1706116822b0f02 0x21143bf81d50422 0x11cc59c88070baa) (w 0x62406582e30da6 0x1f2c24340cb85e6 0x1e0434a83d50a46 0xc24112822d0456)) (q (w 0x75416a87e10bca 0xbcc3bd8b3b0efe 0x2144065877d0b02 0x1cbc00a87170f0a) (w 0x17042e945c38e8a 0x2a4569858c8b83 0x1bcc3ab87fd1282 0x259c48845d385e6))) (q (q (w 0x22be23987810f97 0x2a1c0b985430909 0x140a4b3c4730aea 0x24c422b8401040a) (w 0x121c48984850722 0x124c457850512ce 0x5fc065877d0ef6 0x1e1423981d50b82)) (q (w 0x5a42e9872f05e6 0x7542e081870302 0x1b4c2398b3b0efe 0xb7417082e305be) (w 0x1de442885810b86 0x1cbc3a282f30de6 0x32e3c280150e2e 0x1a52102c3fd1105))))) (q (q (q (q (w 0x1dec0ab883307aa 0x14e422c83e68b83 0x1844248852d0a62 0x16342c78b110c5e) (w 0x2a40ea81d3039a 0x1f6456288bd05aa 0x6042e887e10cb6 0x246c2f28189030e)) (q (w 0x116612b82f30612 0x28242ba854101a1 0x112446283930722 0x149424288e908a6) (w 0xb7417186d308e6 0x20e424243918ef6 0x14e62298a710923 0x17943f0839505a9))) (q (q (w 0x14e435a85c1060e 0x1d5c22c85830f02 0xbcc379877b0ef2 0x95c38b80a30a8a) (w 0x2ca21cac3910e5e 0x1e0423985831222 0x114c41a8539090a 0xe441ca82a70d6a)) (q (w 0x1d143bd878304ae 0x5606580150e5e 0x1bd2065c5570909 0x270a1cac2b9057a) (w 0x116629085230a02 0x97a280c1d505a9 0xbcc16c82d5015e 0x1644bf8a18815f)))) (q (q (q (w 0x97e0ce8a1f0532 0x8722abc48f0a61 0x157a2c7c05903c6 0x11542a084dd06ca) (w 0x170e0e289548b83 0x13ea2e9c99709f5 0x17b437246118706 0x296c01d86490392)) (q (w 0x13c44968347091a 0x148c1e584b9097a 0xbcc26981990a3e 0xe0c0c185d28077) (w 0x211452d84ef0422 0x123c33e86810c82 0x2cc417082df0f06 0x141417986f30ef2))) (q (q (w 0x13ea0e4c74503aa 0x13bc2c883830c9e 0x1904128834794b6 0x1e0c247867d02a2) (w 0x141417986f30ef2 0x89c114874503aa 0xec37a41c98392 0x8ac509869509fe)) (q (w 0x11543a28b31044a 0xee3bf8015099e 0x1df21e5c6691611 0x1e143a282f30fea) (w 0x45c47582da891b 0x844038817f028a 0x16640ea82f3100a 0x190427741458b92))))))) (q (q (q (q (q (q (w 0x2532317c48f0cfa 0xa62324c5910c7e 0x244213bc27704f6 0x204578465b95ea) (w 0x1b9600a81170e06 0x2c5a397c081109d 0x279c35a484f878e 0xc3c34282b50da6)) (q (w 0x2ca342c58105e6 0xb7417186d308e6 0x1d9419987e48167 0x8742c2808d02fe) (w 0x74412d858b043e 0xacc15781cb03b2 0x2cc18582d905ae 0x19f44148685044a))) (q (q (w 0xbcc37987790eae 0x2af411046858b02 0x26fc32c8aa3011a 0x1794342877d033a) (w 0x1e142c086e5165e 0x124c3bf87450f06 0x16045854685802a 0x1c5435a48518e8a)) (q (w 0x20141878071056a 0x542c0874505e6 0x8ac55887809107 0x17244418225045a) (w 0x1dfc42885e50afa 0x16043a282f30ef6 0x1a1634287170f0a 0x2c5437a84ff0a3d)))) (q (q (q (w 0x123c25784c108aa 0x5fc0ce81950efa 0xa7c040849490a3 0xb5c0e582490446) (w 0x21441c886e505b2 0x1f8400a82f30f06 0x220e3bf87450c66 0xe44402870705b1)) (q (w 0x220c38b81d50146 0x1dfc59785830f02 0x1f4c342874505e6 0x8e446648838fc2) (w 0x72c3c080f1043e 0x92416c88510536 0x19fc2ee859911aa 0x8941508aed0afa))) (q (q (w 0xe44372830d0616 0x1dfc3c1874505e6 0x5434288830bca 0x13a40e885d2915f) (w 0x18d41b9864109de 0x9dc31688510eca 0x154c49385751526 0xf34290851d162a)) (q (w 0x23a4227837f09fa 0xa8415682b110d6 0x1e0c3a286f30ef2 0x1e0400a85390d6a) (w 0x18dc1ce42ad8ef6 0x1c410e837310a2 0xebc45c81f70eca 0x2aec290883d118e))))) (q (q (q (q (w 0x1dec15c8395122e 0x13f45874539802a 0x89429c886b11d2 0xbcc3bd82ad060e) (w 0x1df424787450722 0x17943bf87811546 0x543c186851106 0x15c426c8ad4855b)) (q (w 0x225c15645398ad2 0x1dec45785830f02 0x1df2156c7770d0a 0x8b43c081c90076) (w 0x1dfc3a282f3061a 0x1d1415687170722 0xee34288830bca 0xa8443584491361))) (q (q (w 0xbcc3bd80a3060e 0x160c3c087450e2e 0x23a41ca886a8147 0x7263bd84fd09fe) (w 0x1dec05185391071 0x542c187810392 0x1d14156803b0722 0xee34288830bca)) (q (w 0x213a051c1950175 0x1dec4888aa3011a 0x1fc425741c9802a 0x17943f0863305b2) (w 0x15d2156c2f30616 0x1b4c2398a0711c2 0xab21c8c2dd05c6 0x21cc3be84c3091e)))) (q (q (q (w 0x17943f082d90396 0x1ad415a83910616 0x244432d86e5011a 0x15dc3a282f30efe) (w 0x1e0400a87830f0a 0x166a0e4c03b0392 0x208c03885e50e06 0x7542bb82f31142)) (q (w 0x8941cac77f055b 0x72438b83c70a42 0x1ddc42083911222 0xe5229cc7450076) (w 0xe4429c8781045a 0xec3a287771082 0x25f20e4c1c90e2e 0xf1c46388db13e2))) (q (q (w 0xe462b68aa309fa 0x21cc112898d0ef9 0x221416c81cb043e 0xc2c2f285e90fc2) (w 0xb6600a874505e6 0x1e0416c881f0165 0x15bc2b3856d0722 0x72427885770e8a)) (q (w 0x210435a82b5002a 0x23437287850eee 0xab2059c03b1222 0xd6c171887d044a) (w 0x11ac36980890676 0x1f243e584731072 0x1dec27e83c70efe 0x294c25c40899222)))))) (q (q (q (q (q (w 0x124c156c4c103aa 0x1f4c442850f0efe 0x1fec3be85e50bd2 0x2243c0822d0caa) (w 0x1ad415a80b30e2e 0x1d1417987771082 0x13c43c2803b0aee 0xe8c48840898392)) (q (w 0x22401d877b0167 0x22647484848077 0x1ad20e4c487079e 0x1a5422582d982ae) (w 0x1dec2df84851362 0x11b448285248723 0x54c40986b4872b 0x11cc41c86d307a2))) (q (q (w 0xe4601d877b0722 0x1ad409481530da5 0x5340a58a31092a 0x1dec57c8b230d2a) (w 0x114c16c8694892b 0x726242877b0392 0x144a16cc2bf0e35 0x17243bf8493055a)) (q (w 0x12343ec857d0ca6 0x7241d78717045a 0x1d141798487092a 0x1e042c1803b002a) (w 0xf4c40941c98722 0x55435a8695055b 0x11cc41c86d302a6 0x72601d877b0392)))) (q (q (q (w 0x1dec49883bf1221 0x24421c8c485090e 0x1ad40ab86950792 0x1b4a1c8c4870722) (w 0x207434a8a8302aa 0x534459805700fa 0x244414380eb1032 0x4e40df87ee891b)) (q (w 0x2c6403e846d0cae 0x54c34a86d30792 0x244424686b502ae 0x543bd81c90722) (w 0xca425e403b8076 0xc4418a84168273 0x83411081a2837f 0x726112807102fe))) (q (q (w 0xbaa106c235061d 0x7ec50942eb8bc2 0x179416542038406 0x273435643918fb2) (w 0x5fc09c448d914e 0x125617b86aa8273 0x58a29cc22d0cf1 0x6242e24163801e)) (q (w 0x6de0db87268acf 0xe9a2b7c32913d1 0xaa434743a78f46 0x5fc53a45718d46) (w 0x1d9c08e86d08b37 0x6660cc80ba8b8b 0xc3c0bf82a10539 0x133c2b145e1842a))))) (q (q (q (q (w 0x2c0088ae08bd3 0x195629f855e8c6b 0x25a232dc8a90f69 0x14e2342c581045a) (w 0x168c09145398b06 0xdcc36e4005800a 0x101408741238da2 0xcbc25945a387fa)) (q (w 0x27ec1548aa08d2b 0x2c00885fc8d6b 0x442fc46d3801e 0x14c2372c00f0016) (w 0x1f8a379c25707c6 0x1c0e3c386f70eb2 0x163238bc6710e6d 0x15ba08fc11f0242))) (q (q (w 0x13f44b141218856 0x58e0fa81628adf 0x1ed2393c18913e5 0x1ec23bdc75503aa) (w 0x1d423c2c75103aa 0x2c37c47cb9466 0x1b923f0c011001e 0xcbc3d546e58f3e)) (q (w 0x1f863c487e08fc7 0x18d2389c2b90e25 0x26e43f546358d32 0x129c1a08a3d13c2) (w 0x6660b981988fe3 0x109a40cc4a1096d 0x2c556481d8682 0xd043f74823801e)))) (q (q (q (w 0x98e13c82628fdf 0x20f6018841d1241 0x1fce11787f3020d 0x6964a481a50175) (w 0x215a369c6d90da5 0x68452748418252 0x1d44e841a1867a 0x214607b8986909f)) (q (w 0x233c42bc0fb0299 0x23c4ef885e90fb 0xd8c021488380ae 0x1f6a021c09b013e) (w 0x1bb42fc84c305e6 0x53204dc5e30c52 0x220e07d81491106 0x228635180730ee9))) (q (q (w 0x25a454cad90d41 0x3b407940238046 0x3ce0758ac8812f 0xb6a16bc2f305ad) (w 0xbcc16a42db85e6 0x2016179880485ab 0x228a062c47d0189 0x160c590447d88f6)) (q (w 0x1fee2c187fa9147 0xb2a457c57f1319 0x29f443f42cb85ee 0x132e24c84ca90ff) (w 0x12ea45cc3f91519 0xbec2b344bb82b6 0x1a1617d86848acf 0x25022e9c49b0ba5)))))))) (q (q (q (q (q (q (q (w 0xbcc57448cf85e6 0x11e623c8ae691c3 0x116248bc2f512d1 0xbcc341445982f2) (w 0x246e18f8a708d07 0x1fea493c2f31589 0x11ec51547fb85ee 0x14061798500925b)) (q (w 0x81248bc581122d 0x27a43ab420594fa 0x285a4a0c3110ec2 0x1e3a4aac98b005a) (w 0x2adc42f4967915e 0x5240a68057038e 0x8bc34e496981f6 0x6824bec1d50f0a))) (q (q (w 0x24a422b41c7838e 0x243c1eb89878912 0x1d165328744921f 0x50623681410909) (w 0x1214236c44b1361 0x2636197878a9317 0x3124cbc41513ca 0xee406249c3875e)) (q (w 0x1ebc4508775139b 0x6fc3ab49d18d46 0x1dfc21a86be837f 0x1b6c08e878a93bf) (w 0x281e0ce8a8693cf 0x1df63be84350d79 0x17fa0ddc1bb0b1d 0x12ea2ffc4af0042)))) (q (q (q (w 0x5cc0514a0980a2 0x1e2c4b387928147 0x285e2f5896892cf 0x84250cc19500b1) (w 0x30c4c94a2b845a 0xad43614a33853e 0x4a407586a4949f 0x44444e810c94a7)) (q (w 0x29965838628913b 0xe4253ac32f0ee5 0xfe41a4439185ee 0x14c21a4c3ef063a) (w 0x155a1f7c15d02be 0x29d43d6455787c6 0x234a53ac9e5082a 0xacc10643498692))) (q (q (w 0x1b263648326841b 0x237250cc2411431 0xe9418d8323071a 0xf043644a8d8f92) (w 0x30c4a84aad8642 0x5e41228a7c8187 0x15c2c3495182ea 0x123c5524ab180be)) (q (w 0x66c04588a49577 0x18f445989108117 0x11ec3b6463d800e 0x244aa4abd8f16) (w 0x1e3c23d877092ab 0x2b2623d8696958b 0x3f4569c9550299 0x234510463d8c7a))))) (q (q (q (q (w 0x130c15a859495ab 0x120256cc57b0aee 0x3ac1664ae19072 0x5840b2833d053e) (w 0xea0b2c16f02d6 0x2bcc3f34ae7804e 0x18f442f89eb017e 0x3ec4918ae701f6)) (q (w 0x15a42ad492395ce 0xd2406089ea95d3 0x248c48880fb11a6 0x10f436449238c7a) (w 0xf1c21f8af18872 0x1284251851c95eb 0x2be457a8ae095f3 0x11ec3a34ae1878e))) (q (q (w 0x20644f04af58e86 0x59c51648199242 0x1c8e1a089dd0e46 0x99c24989b50fd5) (w 0x16c391843f087a 0x28f441783410756 0x2b9c49184a70c7a 0x2786564869293bb)) (q (w 0x1224516c43d1071 0x121c57389dd1202 0x30402b890293bb 0x240a564c149029a) (w 0x220c02b819d0fa2 0x10e449b8149029a 0x248c07d89dd0c7a 0x18f456448839202)))) (q (q (q (w 0x18f607d8883084a 0xefc51e834111dd 0x248c25380fb0c7a 0x170c0cc463d93ba) (w 0x170e31e8ae68333 0x10fc21e87a7064d 0xce619c88388c7b 0x20e2441c1550d0d)) (q (w 0x240e24388ef9202 0x1a22491c4350d65 0x218a4eec15302ae 0x28141a1841d1436) (w 0x15421a1c5c3011a 0x1c74155818911e2 0x10ac2208343123a 0x123c2618489090e))) (q (q (w 0x1c3457087970f3e 0x1e9c39a879b0f46 0x170c2bb89ef0646 0x220c35243439206) (w 0x1a7c0ab86c08e1b 0xd0e1a18ae68e3b 0x1e5e0b0816b150d 0x11ee3b9847b0f21)) (q (w 0x541a1843d0911 0x2b621a1c0270b86 0x7f403748838472 0x4a037c09d0142) (w 0xd6c57440a182ae 0x228c34e41fd933a 0x1a3c451873a91e3 0x133c4e449038e5a)))))) (q (q (q (q (q (w 0x10fc42580b2923b 0x23ba059c3430912 0xd0e0598911136e 0x212e05983af1105) (w 0x220e48089b51221 0x242c477c4410909 0x12e40bf8a3a9217 0x179455e84c10ba2)) (q (w 0x8e4513884b0b2a 0xebc2bd857702ae 0x170c48482ab0166 0x10e449b89e115ea) (w 0x2cc249847b090a 0x2b1412589011222 0x244448583431106 0x24f42ba424b8686))) (q (q (w 0x92c21f848488f7 0x144a125c3431222 0x253c31986530472 0x1e8c4ce848f0652) (w 0x1e6c3cf86990986 0x20b423587a7147a 0xf1c1d7857708fe 0xd0e12580b30792)) (q (w 0x1a6435d81571095 0x238c31e8a3d0f3e 0xf1c1df84850872 0x23bc12580b30792) (w 0x25121a1cae70686 0x2b941fd840312c2 0x2b944238485087e 0x92c05983c70786)))) (q (q (q (w 0x9c00a8343087e 0x1e7c19340278b86 0x44c13e81368167 0x34a125c149021e) (w 0xd0e087811304fa 0x1c32201c3170c61 0x54c367457793ba 0x9c3ec457b8d5e)) (q (w 0xb401484268b2b 0x1adc0a986d48b87 0x18c641384748ba3 0x1bea26dc4db1395) (w 0x130c451463380ea 0x1c361e984888c7b 0x1e4a3cdc5810ee9 0x9c58547d98b02))) (q (q (w 0x220e03a809c9097 0x162a448c2e31121 0x55434b48ef855e 0x242611683089203) (w 0x25ea33cc0270cf1 0xbdc4e9490b804e 0x1a6c0c4868e9223 0x1e60cf8078928b)) (q (w 0x245a33fc0270cfd 0x9c4384917804e 0x1046013841090e3 0x117222fc02708bd) (w 0x9c22d445d804e 0x1056013841488b7 0x104a20bc027082d 0x9c2304413804e))))) (q (q (q (q (w 0xe76013839c88c3 0xe6a1cfc027073d 0x9c1d0439b804e 0x1ff601387fc8743) (w 0x15f22a7c0270a9d 0x9c33e457d804e 0x1f5e01387d68cfb 0x233a340c0270d01)) (q (w 0x9c0d148cf804e 0x42601381088347 0x1f92390c0270e41 0x9c3e147e5804e) (w 0x26601380988f87 0x171a2a5c0270a95 0x9c56745c7804e 0x177601385dc92f7))) (q (q (w 0x18ba0a8c02702a1 0x9c51c462f804e 0x159e01385669397 0x1a0a0e4c0270391) (w 0x9c3424683804e 0x14e601385388d0b 0x22322b5c0270ad5 0x9c3f9488d804e)) (q (w 0x265e01389968fe7 0x1f6a04dc0270135 0x9c0df47db804e 0xe460138390837f) (w 0x1fd24e9c02714e9 0x1e8c41c4027804e 0xf1c4eec4870feb 0x136412e88c693c3)))) (q (q (q (w 0xf1c4f0844f00ca 0x27863d1883280cb 0x29842ba82ed074d 0x11d429f8925127a) (w 0x1e8c482844907a2 0x1cc10f81a285db 0x166c3c14a1b80e2 0xf640d18943043a)) (q (w 0x235418384610456 0x180c30285ed0c3e 0x7dc50d839d0c16 0xdcc3a983a7023a) (w 0x15d43c882dd04f6 0x24f4260851b0542 0x1ecc2ad89250abe 0x14fc4ad81550f5a))) (q (q (w 0x1943b985791072 0xf5435083d1075e 0x1b843d189050892 0x1052032c9e105da) (w 0x165c20942ed8c32 0x127c48243078af2 0x127e0198ab287a3 0x69a183c0df060d)) (q (w 0x24d410f45978056 0x11e43bf459b843a 0x7cc265460b86e6 0x25523bfc5130a22) (w 0x9fc16240298052 0x15be1e6856e858b 0x7d60fa849312ad 0x249615c8a6b0abd))))))) (q (q (q (q (q (q (w 0x67402c81f510e5 0x24d6102848883eb 0x144249ec261157d 0x290426e4387870e) (w 0x255e0de80a292ab 0x282a108c1ad0421 0x14fc4ad49e189fe 0x258c0ff835c9417)) (q (w 0x2433b88d2944f 0x132e0da84ca8cef 0x17820c9c2110325 0x17da108c5ed0b92) (w 0xc222f0c149024e 0x16340b482a305be 0x6040c381cd03a6 0x17b42e482150426))) (q (q (w 0x3942fb41d385ea 0x12f43d64a3981d2 0x41c1cf817f0952 0x1a8411788a9042a) (w 0x4dc0874a3d8ee6 0x1c343504137890a 0x20e4370845102aa 0x1792520c7a308e6)) (q (w 0x167a535c3090b2a 0x1e8c518459f801a 0xe4c0854a759482 0x29d435081550dc2) (w 0x290424287a31262 0x28f2085ca41090e 0x228c1cf84c10652 0x1a043298845104a)))) (q (q (q (w 0x1edc3b988a90b2a 0x1eec1e683bf0b02 0x12141d784531262 0xbcc52087a3090e) (w 0x17dc27b87250ea6 0x1b8408581270252 0x42e53a86a102aa 0x1a0a51ec2f30ea5)) (q (w 0x17dc017821b0396 0x2c0405c8753022e 0x55c350807b152e 0xc14112810b0d86) (w 0x814318402f8602 0x8b43db83d50b7e 0x1e8c112802f0e4a 0x54c37081570d42))) (q (q (w 0x15d2017c10b0d86 0xc2428882dd09e2 0x165415a85e50ca6 0xffc47485830f76) (w 0x12143db83af126e 0x1e8c23985bf090e 0x55c350896b147a 0x42c36181530dc2)) (q (w 0x19c441402f805e 0x11d423f8367005e 0x1a840a986e11636 0x1e8c08586c302ae) (w 0x19c094813a840b 0x121c49b8401005e 0x1a843708b1b040a 0x42c361815702a6))))) (q (q (q (q (w 0xbdc29c402f8f46 0x42e0ea88ce80cf 0x31606286e9035d 0x21c20bec17d1549) (w 0xf8c230420587c6 0xc16247863a8437 0x2a7a29cc4931391 0x2b1a2fbc00f0016)) (q (w 0x18c61e388c715f2 0xe9402d85830bf1 0x109c05e87ed0756 0x2bac57288470842) (w 0x2b9442384810672 0x20b202dc63115d6 0x16e02d8339864a 0x8645284631887e))) (q (q (w 0x27842a185748c77 0x134c31d824502ee 0x1fbc27e85210a3a 0x1b2441c83270682) (w 0xf1c21c843d15f2 0x16e02d863115d6 0x2a32122c5810ea9 0x2be441c89a11186)) (q (w 0x18c657588c7078e 0x18c2374c5810f75 0x18c657588c70ada 0x156a3f6c5830165) (w 0x160c3db47ef8a7e 0x1e041f1878e90e3 0x1c643e448838b06 0x230e1e38af88e33)))) (q (q (q (w 0x9724d0c21d0345 0x231c41c83c509b2 0x157a12ec6311186 0xf1631884810ad2) (w 0x17544228aff0429 0x68c46481890526 0x13541ad87ab140a 0x1b0439d80df0ab6)) (q (w 0x15e42a082c10572 0x1e041e282a10c62 0x11ac23780b300b6 0x175612e84810b06) (w 0x186c0d185d91155 0x220c1b6841711b6 0xcec43889b30f56 0x1b041b580df0652))) (q (q (w 0xb0c0e181c50e76 0x2cc2ea86e5057a 0x15e42c187810f1e 0x11ac231863100b6) (w 0xa8412e848108de 0xd6c3e4405b878a 0x15a4240846f0ab6 0x16c0bc80b39072)) (q (w 0x1d4202dc6310902 0x189c23442c384ae 0xefc19c87ec878b 0x16e12e805b0786) (w 0x1ed212ec44f15d5 0x160455043398b02 0x17564f8805a88d3 0x186e1e388c313de)))))) (q (q (q (q (q (w 0x20ca313c3bf0fd9 0x189c318c7ed0646 0x16c30d8aeb0892 0x160c36f405b8baa) (w 0x186e2c1878e8bab 0x1e02313c5830d81 0xf2402d46e58b06 0x97422486309157)) (q (w 0x2ca318caeb1156 0x2bac318848115ca 0x2c6402d40b39156 0x2cc2df805a8c63) (w 0x278413389e293c3 0x2cc461863113e2 0x185a02dc05b1156 0x26140d784f11322))) (q (q (w 0x12ba059c48f065e 0x1c40bf839d0c6e 0xe72318c21f043a 0x235430484af14ee) (w 0x123c55286430c8e 0x190e47483388c6f 0x1e6a31bc3730c6d 0x18c2323c05b11d2)) (q (w 0xdcc24786370396 0x18de03286e88c63 0x1ba62c088e90f5d 0x18dc31888e90fb1) (w 0x29f432383af0c86 0x95c1834631879a 0x1604246873f0d8a 0x283419484bf1502)))) (q (q (q (w 0x238c498803b07c6 0x133c3ec824506e6 0x124c32186370dd2 0x147c26086470c62) (w 0xf341d7842b14fa 0x283419786e8848b 0x124c1f183731392 0x190c01d87d90c6e)) (q (w 0x1e6c234817b11c6 0xf341d7842b00b6 0xdcc1f18a7e860f 0x247456587e115c6) (w 0x28a401d83d1159a 0xc1c032843f0892 0x91428d823d0482 0x11fc1d7842b00b6))) (q (q (w 0x19425188e880cb 0x16c29c4245879a 0x19425188e30a2a 0x26144364307879a) (w 0x1f6418386e90c6e 0x191c321824511c6 0x10ac03284a309e2 0x29741ce4065879a)) (q (w 0x160435188a10456 0x1ba425f817f0af2 0xf8c5068329065e 0x124c3ec837310da) (w 0x10e422486470c86 0xebc215805b064a 0x1940d183d5079a 0x254448286370af2))))) (q (q (q (q (w 0x24a4032c3d500ca 0x238c1b289c8848b 0x11bc2434307864e 0x91402d830707a3) (w 0x21b2183c06515f2 0xc6c21e86e90166 0x124c3ec83070d92 0x1942158af90672)) (q (w 0x16c3cd8637048a 0x5d40bc84688167 0x2be4419424582f6 0x2042032c0650166) (w 0x1eac39d8a1f0ab2 0x16ac1ce40b38b06 0x1fb42378487075e 0x19412e8aeb0892))) (q (q (w 0x160c3d54307822e 0x187c18384608673 0x104c30b8613104a 0xdcc43883e30856) (w 0x194575843f0dca 0x1a2c23b86fe860f 0xc1c06a80df0166 0x1b9421588710926)) (q (w 0x2bac2298627087e 0x121a059c37300ca 0x25742e34307926e 0x11bc18388cb0af2) (w 0x112412e87ed0646 0x1e14039806515d6 0xc8c18385830d3e 0x97422487ed08de)))) (q (q (q (w 0x15e405981a306e6 0x19430d806515d6 0x16c2c187708167 0x2cc2c187b084bb) (w 0x1212032c06504ba 0x1c3424840b388e6 0xe6c339845a88d3 0x12121cdc32f07c6)) (q (w 0x11f43d8447780ca 0xe7c383845c8a2b 0x185c30988250c3e 0x37c12586c08a73) (w 0x220c29c841701aa 0x20e4231836310e2 0x1e7c37284770c36 0x21c2125c58300ca))) (q (q (w 0x18142eb84171106 0x204c31380df0a2a 0x11dc30d88390496 0x92e2c1879f0dca) (w 0x267a069c0d3021d 0xca4197833909aa 0x2bac39d824b0a73 0x1e7c37284771072)) (q (w 0x14e4575424b8b06 0x11dc2c1879f1072 0x3741ba45398dca 0x105c21780ab01bb) (w 0x27a4313852f08b6 0x21c415f85331106 0x1c1403285630ab6 0x20e41a684630f3a)))))))))) (q (q (q (q (w 0x11dc30d85830f3e 0x3722accaeb0dca 0x117420b842f0232 0x1c1444189e90736) (w 0x20e41a684630f3a 0x175430d85830f3e 0x21c4372847708e6 0x135440983390c4e)) (q (w 0x19742eb855906c2 0x145430186050c3e 0x20e4575824b0a72 0x160c3cf84770c36) (w 0x130418287b081bb 0x11dc30d84630b06 0x220c574833910e2 0x19457586e510e2))) (q (q (w 0x1cc0d1411988ee 0x1cec41288110742 0x26cc22d80df0c46 0x15e43d8849306e6) (w 0x21c4441811909aa 0x1b9430d846315d6 0x189c03284690d3e 0x20e406e83af1026)) (q (w 0x4662c1879f08ee 0x12f40e18025007d 0xce426a856306d6 0x204c08c8329065e) (w 0x19423480dd075e 0x1e7c23b883915d6 0x11ac0fe86e50b06 0x160c3cf84771072)))) (q (w 0x156a012c06515d6 0x3764ad803f9286 0x91408cc8270921 0x14fc51f83ea8387) (w 0x916023858483fb 0x1fbc2ad84a51445 0x156c03280250ad2 0x24b80ca))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,14362787926),(17,114910240563337),(18,16107184207),(19,38690090848697359413002288),(20,14429577351),(23,933921),(26,16616688715103144019930474951534026758),(27,1035947225669755014),(28,1049465171377447046),(29,1753174),(31,75264635318065312367788238),(33,53198934853679317580349574),(44,96768768655499),(45,1695873),(49,13651113095330943262770),(50,1777793),(51,62126433886240),(55,62871669594184056575180936),(60,1040428282691068039),(63,113813010899089),(66,932341891634380939),(68,136904500281548),(69,932345739924816007),(75,118207634554904),(76,576493191117930525),(77,5030631862443092946351995080081464),(80,5387097863744825597977),(81,101167352111273),(87,52174511276858908223245567086349860904),(88,13651108582381641228307),(89,1769629),(93,101167352152230),(97,116010826260627),(98,284757342233196325944519417870),(100,10537255051),(101,136905641132217),(105,534854176681254366302696521864),(110,75264635367604908268863694),(121,100615448510488),(127,963870386017198219),(131,111225898279992691517685777),(132,93698170950976262201860146),(133,4722848400468722704410),(138,74961998034774438123348116),(140,16175104216),(143,122407096840672632358789126),(144,12618550336945597931607),(145,927827291252809756),(155,7969804172997873025160),(156,127558851551271),(160,117110606110860),(162,130872972157213357795311663),(168,4722848401019082522671),(176,91819019944070),(177,1026919682966642856),(178,1116993322700849286),(179,124804368777350),(180,14905419600110310195234),(181,92918531571846),(182,95117554827398),(183,99515601338502),(190,896375582583990803756034416682),(194,13208413748962376736809),(197,2089335797133173826439968242941962),(199,10846928735012546469894),(200,10847144907794660253702),(201,3367551376800435435113348226649338853659590690),(203,1040428282691272873),(204,127008761110697),(208,1040432681274458250),(209,11677450286),(210,8486331036855224877224),(211,1035927981128999046),(215,103367400792108542938767439),(219,70126220951324129169359015),(221,1049435481946030249),(223,188030850195478),(225,136355616850049),(227,127005942538378),(228,34088149114895),(233,589390329183402363656569190938310137233422),(237,10994520702001000833034),(238,2150183021712667094620374800023562),(239,10994736881380184383498),(241,11544125578),(250,616566683636516271652800151691),(252,130303940485286),(254,75264672211553459518423240),(257,1121528813870096557),(258,38689869393186286123597850),(262,96718788480622846145724433),(264,8782736489774992624030804913422350),(269,12765664862997775466522),(290,117570471080877648846643206),(293,136904767971407),(298,93694038682141518159069203),(302,16107184206),(303,1040432681274704047),(305,16443138194),(307,1026942225639629000),(313,126034796609696959604080660),(315,103916131229862),(320,8117522241875204046988),(342,13490135185),(353,1080927140004159539),(354,1103483625746530456),(355,136351858475181),(356,163425616307353245215308726278),(357,11806492698715896414225),(362,1414163272303001642),(363,1414163272303001626),(364,16711606425),(365,1414162721943142426),(373,247606446115881701997610811420),(374,1932092624492609558),(380,1072111691360620170398830813226),(387,125359091253393),(396,14794739153262386675778),(408,1914087023150121030),(411,12027664488512367419398),(414,828762946549137542),(417,65289816381322892860866696),(418,11208343687),(419,4036587345214876296287292840751223722029154338),(420,8486470661086043586694),(430,1121528813870252208),(436,15906513073),(440,1121521666105155791),(442,2028466290842674116885172300431366),(451,111225898279986644271079472),(455,125359158403281),(456,576491541783379985),(458,1121528813669032093),(459,136904500183244),(462,1504246261309063182),(463,1504246261309030414),(464,1504245711217672206),(465,16711975119),(467,98967590600818),(477,98967590600762),(482,30226576963107594317611036),(485,123324084731801904668377138),(488,1704141),(499,12470404365078758055954),(502,119311374639250),(503,203417369329699),(513,32040297801453765893636102),(520,1540279456911474758),(521,1540279456911474710),(522,1540279456911376406),(523,1540278906820018198),(524,8412692696942356586638),(534,65289816507438526236926088),(536,122408203798455938494070850),(545,136903627759817),(546,968384431072116872),(550,1121521666105114777),(554,136904768413877),(556,9187564032779745624237),(557,1558296054712647754),(558,1558296054712647706),(559,1558296054712582170),(560,1558295504352788506),(564,15302590609),(566,1085492869287583897),(570,125359158263965),(572,100953791849970842697588750),(573,75264635367607107359219900),(574,12322906976431257542726),(581,14765719633),(582,136351656902713),(585,227),(586,95667712679960),(591,109413756493959),(602,128106460790951),(605,247605539200129040543652315146),(613,297137347494716231541116469282),(614,13282196226605859799080),(619,1121523315305160857),(621,1121528812863414441),(622,1080992019110232232),(623,1117020816129196200),(624,1117024664621220008),(635,11745304711),(636,269902968788123804504984715298),(637,1639371844329504812),(640,11585037196439035723823),(641,131957301805228),(652,111228887066902283909210215),(658,136904500183197),(670,1675405039931916340),(673,136355885293748),(676,911162559004888571988586995760),(677,4464634545523806371902),(679,4722911482202137542712),(683,111829881547431942942285874),(688,1121523865061097589),(690,1121530463204606105),(691,4722830383871055749134),(693,4722884429816101527578),(695,136905372786893),(696,1116992772810154000),(699,85772108693537),(701,85772107989025),(702,28992077886),(706,14351864145614343323654),(707,8486466158039661658246),(708,14499438098204019736582),(709,14315123789751604543522),(710,14942159955973048975366),(711,96768768704678),(712,15089887040847405711394),(713,3449143),(714,27717009470),(715,1035927981128999055),(716,3547451),(717,8597218666330316988586),(718,8412526042313250930856),(719,96768768565387),(720,3186971),(721,995412625906122888),(723,3547421),(724,14499591230488700059682),(725,1261583),(726,14794739135668052885538),(727,14499591248083033849922),(728,3187043),(729,11745312907),(730,3186983),(732,2150183023526277184971203076702218),(735,16175038609),(736,75264487744095128357609640),(737,118761685377159),(738,927827290380263451),(740,3547439),(741,118209782169742),(742,963152109616575732607795412998),(743,3187015),(744,85772108251169),(745,33853944681719847509622818),(748,3547447),(749,3449203),(750,576493741612089370),(751,10334953487),(752,707147614131372146),(753,1035908187906162790),(755,50033081278522),(756,1121528813870317752),(757,14429921343),(758,3547457),(759,1228827),(760,2028448957264014187361744988487686),(761,14647165200672710262850),(762,14942313105852063088706),(763,8412526041763293757582),(764,1080944184179867760),(765,15052993570294320398402),(766,702641815480746012),(767,487301631484064890391735115939970007236679),(768,3023183),(771,38689574240771459292577806),(772,3514703),(773,827013467372878199909706719246),(774,3187027),(776,1639371844329496620),(778,84122774093878),(780,3514711),(783,3416411),(784,316947410474810426097557692478),(786,3514715),(788,1116972981198831736),(789,80273610948714),(790,64685206127272410331078795),(791,38689869460746876731506730),(793,64080595611957619311370374),(794,810742502202146832),(796,3481959),(797,1040440377453437071),(798,13577348635934461648913),(800,3416427),(802,3481963),(804,487304290122605574901487157182466651111458),(808,114363102478407),(810,136903694917816),(811,13892796561),(812,8523413693231168536710),(813,136351119769643),(814,3416435),(815,113812742463626),(819,13761568335255637671942),(821,9187582063123053093072),(823,3449209),(824,100949254004974105169363023),(826,96718788214908819870056477),(827,69521167655635012883234963),(828,576494841190809632),(829,14429667481),(830,27918336062),(831,28186771518),(832,28455206974),(833,576493741612023834),(834,544997681010171936),(838,136905372762332),(842,13208332681419566997542),(852,684627416971264024),(858,9150404814659709632569),(873,810742502202245148),(886,80273610948666),(888,927821796849270862),(889,111829881506892948957519927),(890,963869287847886934),(892,80273610948698),(893,7822338331537795268742),(895,284757342233196325944452268058),(897,27203930336646697224339496),(899,221199),(900,13577380161132188794897),(903,12416393279),(904,1425471),(905,136903694672053),(906,12282175630),(907,6774894315047802002097637035728950),(908,8523422704278848528588),(909,16711614617),(910,1080947483117223969),(911,1117024664621359281),(912,12765561280206010277917),(913,8523368657784717525126),(915,108203104088588605979025455),(919,96768768712843),(930,1117010365533331514),(957,136347495292971),(958,8486466127797655748697),(959,4103511361042210280158765329497078970909524002),(962,131948911910955),(971,74962256293718157952106630),(990,1044962122311327951),(991,196819561537603),(992,196819561537571),(993,4722888963654916128830),(994,69521130766659259036942470),(995,1116971880479072305),(996,114363102494918),(997,1080943079298834479),(998,126454307012669),(999,36574175471422334782791712),(1000,12282282131),(1001,3383599),(1002,12215238719),(1003,28723642430),(1005,4722911475605067776056),(1006,316949223900415307494430392345),(1007,9150634525731381903510),(1008,98967590600794),(1009,8855473044873370263623),(1010,38689869460746876463071270),(1011,8486326530506415587462),(1012,100615380738099),(1013,74962256293719262832951494),(1016,9150666051479267893455),(1017,38689795660246588066226193),(1018,14832697458),(1019,12416573609),(1020,91277699689437103546294314),(1021,1441214006924009504),(1022,4722645736836559159318),(1023,1080949679992578107),(1024,113811266068646),(1025,1491007),(1026,11142315338119512449038),(1027,1396182408629731366),(1028,132506722082992),(1029,118211527385238),(1030,1085495068847669424),(1031,316931390621136404740642701338),(1032,1044962122311065775),(1033,13960290457),(1034,16175005903),(1035,14429659278),(1036,614090803558139188981421162630),(1037,13892968602),(1038,1040450275608486038),(1039,134155184079025),(1040,819733752497750062),(1041,1026919682631073959),(1042,3481935),(1043,16175005897),(1044,3416379),(1045,86322065752122),(1046,15302590671),(1047,1040449725382910154),(1048,819741454247182390),(1049,16711975120),(1050,15302516889),(1051,66498742345067553988214924),(1052,15302631624),(1053,78621121822766),(1054,119310837670039),(1055,11843327642267988451354),(1056,13892821131),(1057,19109822912278910582534009236425588762),(1058,3481903),(1059,125358554357967),(1060,1117025214175502509),(1061,27717009467),(1062,12214329398),(1063,13624287371),(1064,12282110087),(1065,1040432131183337622),(1066,1121496924475826326),(1067,14429905038),(1068,113811266068650),(1069,14315123807345938333762),(1070,10336018579),(1071,824241204979908742),(1072,96217603424395),(1073,113811198787734),(1074,995410428828713014),(1075,34759975017706604842237978),(1076,34760011924706101771681818),(1077,136905372663992),(1079,1544791853705740326),(1081,1040432130981970062),(1082,16617114724944771795730637837180223498),(1083,1035891143059628115),(1084,126450683011155),(1085,10469916733),(1086,118209782104209),(1087,9150670557827942449320),(1088,16711983288),(1090,3481969),(1091,113812742193290),(1092,1035927975893524519),(1093,10537320595),(1094,38690090848697359949873208),(1095,113812742193233),(1096,124524082066045290888298525),(1097,132506722214096),(1098,14497259731),(1099,136905372762333),(1100,2170465435547780508135207559380998),(1101,91277847263391892178780174),(1102,55616786497414924738887814),(1103,136346555850807),(1104,9150512881256066572303),(1105,1657386792259280913),(1106,96218408665226),(1107,136349642858551),(1108,927820695726317583),(1110,1085492868750647503),(1111,13577348635934797389872),(1112,13208332681418425950255),(1113,13892763783),(1114,96718788480622847085379616),(1115,13651108582383788974135),(1116,1080981022718935184),(1117,576949579437753854169768378502),(1118,11585073225236054728730),(1119,1121528813870399654),(1120,14429692051),(1122,112712559599764),(1123,132505916866767),(1124,131953073455153),(1125,131951059410991),(1126,96217066496016),(1127,576493191252230170),(1128,8486321992267675230262),(1129,8486470663288824971398),(1130,3449191),(1131,114363102093451),(1132,127006881923177),(1133,114363102478511),(1134,74962293209726508034818248),(1135,1103507267595632840),(1136,91282385702865980080119822),(1137,125358889951436),(1138,103915929870492),(1139,116008946983050),(1140,136904500256972),(1141,100616455241779),(1142,136351858401432),(1143,117270269065076169429549090),(1144,13577452218726092701775),(1145,136903694032953),(1146,1121528264047395029),(1147,1914089222441615402),(1148,96218408771726),(1149,132505044336838),(1150,1704025),(1151,1035928531287302278),(1152,79170877267997),(1153,111230030769542853118722102),(1154,132506453704913),(1155,10335953035),(1156,96718788444594050402025519),(1157,576494841190875168),(1158,1769677),(1159,74962256217145972794523792),(1160,11806492730052850343968),(1161,1802441),(1162,761945),(1163,66524144861216),(1164,1040455770549117063),(1165,16174882969),(1167,13872496542763753201720),(1168,977398780709625990),(1169,7600743172038122463310),(1170,1121515066753458342),(1171,11437499272096421175318),(1173,38689574245281106435366974),(1174,12765628834750780792858),(1175,7505387856700126030729720984199195),(1176,125358889861273),(1177,7626978365443625745080110457028633),(1178,132505983910064),(1179,125358554357905),(1180,900821639964467334),(1181,113809789468811),(1182,968375087236817043),(1183,15089945614031377539106),(1184,1540348726412509251),(1185,8597218685024632193230),(1186,8486322008206566809616),(1187,136903963369680),(1188,8486331036855090659496),(1189,15906570445),(1190,891425031574052344718489354278),(1191,13208413754460270772294),(1193,1121523315976634537),(1194,8855486620552029077654),(1195,100617193644201),(1196,8560329705974331457736),(1197,1121530463808970968),(1198,1802321),(1199,120956816359563),(1200,1040450275608510671),(1201,1121528814205984976),(1202,11806425144171730042905),(1203,111230326070596805665177648),(1204,14429913271),(1205,13758603409),(1206,990895282651758619),(1207,2312442300053332916468614301057042),(1208,596758433233301074223443673120),(1209,127006881423399),(1210,118761685827767),(1211,10470252679),(1212,1228815),(1213,1425454),(1214,8855085706165807865899),(1215,96768768532615),(1216,16617195862012337906097615151594356742),(1217,2028466291749552967052931537059858),(1218,284758853980834210783664201807),(1219,1117010369292337304),(1220,13893034119),(1221,132506453770393),(1222,1035877398157582407),(1223,188431),(1225,100616455241874),(1226,118761685926041),(1227,103371643597287042329468950),(1228,1261591),(1229,221207),(1230,118761685942470),(1232,792727004046147630),(1233,132506990485680),(1234,103375480398456633684475911),(1235,16616688715104353167133541411229655046),(1236,222108463186019),(1237,13318999609771288756258),(1238,127008761258150),(1239,15200693611577592905760),(1240,132506453770452),(1241,34760011924705551143452694),(1242,132506453770455),(1243,14430118089),(1244,127008090284233),(1245,14497276105),(1246,1666466566462398514),(1247,15503646855),(1248,136905572950073),(1249,12323366350190788861966),(1250,1121521666105204940),(1251,1121523315976560841),(1253,4722645732437975711782),(1254,100949475365900790123339790),(1255,136903627743435),(1256,6774938895399978805198602399047727),(1257,103371644007116257754800150),(1258,13208332681419164295238),(1259,13355924648406880313355),(1260,114363102445713),(1261,14564352146),(1262,13960282226),(1263,963853891262038105),(1265,114363102478481),(1266,12618090910408166268950),(1267,1035913683047768091),(1268,12618090910408166268998),(1269,12282183827),(1270,824254949143756935),(1272,14564319433),(1273,13208386729564038815782),(1274,819740897712545809),(1275,14315123789751940145186),(1276,11806492700365566509081),(1277,819754099772031030),(1278,1085463729074946190),(1279,932356186829086859),(1280,8486434619096563007630),(1281,1044962122311000233),(1282,114363102445743),(1283,74962256293718160435437736),(1284,247610677356250354299502420008),(1285,1121528813870317781),(1286,26599578134329822517215302),(1287,153825742750172195952898288667683769876514),(1288,96218677100583),(1289,1121528814205984944),(1290,15975159617400802197518),(1291,14429904959),(1292,1085468127255666827),(1293,6494019569317285339151),(1294,27586958531725566733702461551460960173513735553030),(1295,1040432681274695830),(1296,788210208669253766),(1297,1085492869287575764),(1298,132506453409937),(1299,1121528813870252205),(1301,11142342361366476963878),(1302,125359158403287),(1303,8486326528305781686406),(1304,125359090770065),(1305,116010759012502),(1306,111829918476942290041921591),(1307,1878064824006098994),(1308,84122774093938),(1309,11437499272096421175334),(1310,933951),(1313,1117024664621359272),(1314,824241204979949703),(1315,8486326528305781686415),(1316,8523413693231168536719),(1317,10268844167),(1318,824243403734728790),(1319,83571004817465),(1321,6752206471942394576920),(1322,125358822776989),(1323,84122774093914),(1324,131957033476281),(1325,13355929156955920621615),(1327,9187528014429429596364),(1328,1099008064873668765),(1329,972861642219094079),(1330,9150292205975515480184),(1331,74959009283906837427200087),(1332,1080981022584717456),(1333,576494841190875184),(1334,972895727415115923),(1335,1099010264769462444),(1336,132506453614745),(1337,125358755676364),(1340,8486466092610464727054),(1341,1103483076057677966),(1342,16175112368),(1344,614091105974070521880817033383),(1345,12282208403),(1346,69521130766646064897409158),(1347,9150666051479267508390),(1348,6494042135150420148363),(1349,761937),(1350,9150670554527931424966),(1351,12282183833),(1352,2028374673607142817089751238328326),(1353,828762948495360138),(1354,824254949210833034),(1355,11745280145),(1356,6789226069126523469958),(1357,1117019159076413545),(1358,1117019159009247337),(1361,1085494518152093871),(1362,13355924648408021327914),(1363,13651113095330339184727),(1364,1026942225639727261),(1365,124806650757288),(1366,74962293182703809349656776),(1367,927820695726858321),(1368,8486466158036507517062),(1370,103367622207080622914215958),(1371,101167351849095),(1372,136903225057464),(1373,109412029908202684592807978),(1376,1040432681274720431),(1377,1040449723772100783),(1382,927840490828922958),(1384,75264524642109965081100456),(1385,14429634695),(1386,932341339932147846),(1387,96768767647783),(1389,100059182391339),(1390,66498447197157976588845200),(1391,792729753228730503),(1394,16711983320),(1396,136904768725208),(1398,828762948562706598),(1399,1950125162796302374),(1400,74962293182703810020827344),(1401,13892968598),(1403,9187582063122516156623),(1404,16175112400),(1405,10847144907794660253719),(1406,10537345171),(1408,11745312913),(1409,7342512083313423121744144143638577),(1410,1914089222441812010),(1411,10537279627),(1412,112443752355270242096021554),(1414,1121530463808970936),(1415,132506990518448),(1416,503637843795665278203456558679590902759458),(1417,136905573728409),(1420,14497210513),(1422,125354862911633),(1423,132505648357469),(1426,91276187042908412123127846),(1429,1026940026079535257),(1434,10884029392041627942946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395449,get4 s2395449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc164b184a51209 0x9412584a10231 0x9403281c300ca 0x70e2498952804b) (w 0x92e4ad8a0b0609 0x16c3b580650231 0x92a012c02504ba 0x15040e18acd09fe)) (q (w 0x271c37d405b92b6 0x44007800b09fa 0x22b451389631556 0x70c252854100b6) (w 0x26ba005c95b1416 0x159c394405b8b2a 0x1172032c8e10e9a 0x235c49d425d87c6))) (q (q (w 0xce6012805a860b 0xdae3a989b30e8d 0x212a1cdc3e3082d 0x9448543eb804a) (w 0x11de2528af688bb 0x68a248c0250615 0x3dc4c945158faa 0x10922acc0090a73)) (q (w 0xf8c3b2856981f6 0x212c448457987b2 0x1b440a9874305e6 0xa8415f8a610d66) (w 0x13fc2ad855f09b2 0x171e26d8713159a 0xbcc24785790f85 0x1dcc3a1876f0ece)))) (q (q (q (w 0x1db401285c70a66 0x1d922bcc00b102a 0x1bcc29983d901ba 0x19fc2ed852d0a62) (w 0x1d9c3b98257091e 0xbd43b687430ede 0x2c40a85790e5a 0x1654329400b804a)) (q (w 0xad435940dd8a26 0x25641ab84b68af3 0x16c44285488b8f 0x9433e45498d02) (w 0x17522ebc61f0bab 0x181629886038cba 0x1ff2309c0250fad 0x943e1461b804a))) (q (q (w 0x188e30c86128c3f 0xe72313c22d00b5 0x28dc33e460b8c16 0x18de01286788c63) (w 0x1a02321c8250d01 0x29a4140464791ee 0x246c23a898a8ce7 0x1b262f287fa8d17)) (q (w 0x34a066c0cd0275 0x158a069c31d06be 0x1a02162c55b058a 0x165c10e46e58c8a) (w 0x942b34597843e 0x28c415688388dd3 0x1c362c186268df7 0x20323b5c0250b29))))) (q (q (q (q (w 0x134641c846b09a2 0x191a144c2891299 0x942be464786e6 0x1f0e1b984608f37) (w 0x1f2a1d2c38b0749 0x1f6610a821712fa 0x24ca3f6c6430ce1 0x17ea3f7c5e50cda)) (q (w 0x19f21d8c3b50762 0x1a0a1dac0251052 0x19e2406c11d05c6 0x18da425c0250472) (w 0x1f5a436c15505c6 0x21c619782ed85da 0x522441c0250cfd 0x8d447748919062))) (q (q (w 0x22ae186830b0462 0xeac133c35904cd 0x89402d43598752 0x13be37284ee9187) (w 0x278a372c2a90ea9 0x9427748d78792 0x542477c1d511c3 0x13fc43f4151804a)) (q (w 0x95c467487f82e2 0x247601289ca91ef 0x1d92494ca150af9 0x1dcc3b7876d0aae) (w 0x9443847658ece 0x11d44b5808890e3 0xe6e197839a8113 0x24ce423837111e9)))) (q (q (q (w 0x1e44031c0630f19 0x9417b87d69277 0x14bc1f1893a929b 0x24ee4cb87668a5f) (w 0xe7a32ac4490ca9 0xd5426549518772 0xd741ff890486ab 0xd7653e8b0d0bd2)) (q (w 0x5321ffc0df0829 0x132e046881b0172 0x6740cc81f5150d 0x130c4378ab483eb) (w 0x254e474856290df 0x5fc14b886f0eaa 0xdec11188bb0e8e 0x1d342c3848f00c2))) (q (q (w 0x3dc06a875103ea 0x1abc3a5808d152a 0x1d3c07d803b01d6 0x7d624982f30ea6) (w 0xca44f88b1f06d5 0x236c502862d06da 0xbcc01d81f5078e 0x2bcc54a80fb01aa)) (q (w 0x7d63888803011a 0x2ac21b5c0071561 0x241c437c05d10e6 0x23407b80fb152a) (w 0x200c38881f5152e 0xda0fac2f30e86 0x6542c748db883a 0xe241d541958b3a)))))) (q (q (q (q (q (w 0x27c441c4389875a 0xf1c57c882d090e 0x20b60128a6a8b3b 0x1e124acc9c51029) (w 0x294c0794963845a 0x24462c1891081e7 0x1fe24bec473090d 0xbcc33a42fb85f6)) (q (w 0x1fe617b8a2a8ceb 0x2372106c5810419 0x2447f458195f2 0x7760ad81dc91bb) (w 0x34a436c2f310d9 0x15c43740d386c6 0x210e42181f490df 0x9a47fc08d1509))) (q (q (w 0x154c0fe40278afe 0x84617b821083fb 0x2232018c03111b5 0x1c437488d8afe) (w 0x170615c85c090df 0x17d207ac0f50ced 0x1dda233c46708ca 0x182e305839f131a)) (q (w 0x1a5c3c789cd0f15 0x1cc34f46778eee 0x262e32189cc91b7 0x18c432e852f10f1) (w 0x1abc15a87548a5f 0x2636155854e90f3 0x65e50181c1032d 0x1ee2372c6e50e51)))) (q (q (q (w 0x10424c8c73b0552 0x9447b499f865e 0x1f8e3f1877091ef 0x104c39b80df0d79) (w 0x232433c49af933e 0x1340f381dc9393 0xbe20eec2d705aa 0x273611381cd05c2)) (q (w 0xf4e29283d30111 0x237a3fec0d50ff9 0x237e23980b31226 0x15d2311c62313c9) (w 0xafc589466b8cd6 0x32e065857493c3 0x146e1b0851b09b9 0xbc2281c94b0a05))) (q (q (w 0x15d413d82470112 0x2260e084a10aaa 0x7042508937048d 0x20e404486550902) (w 0x22626a84cf0942 0x9ee39c88b50f69 0x1c2c3b18a0f0f69 0x126426184c7098a)) (q (w 0x24aa250c5130a22 0x5e452f48b5804a 0x252e242846f08d6 0x5c44a5851b0911) (w 0x81601282048a37 0x1e0a4a5c0250d01 0x146c57449e3933a 0x26ec41c451b890a))))) (q (q (q (q (w 0x1b724ddc48502f2 0xdcc1ce49ef85c6 0xcbc247894e9407 0x44c13e810e9417) (w 0x11cc36c8838821f 0x9f617186d08227 0x21b2507c1d50edd 0x10d43f74a158456)) (q (w 0x28a60ea8682944f 0x1ada18cc37f0631 0x190c3054a2b854e 0x1edc45186a09463) (w 0xc2c4888990946f 0xee43844991804a 0x1ec42ab87aa8e13 0x28fe3c087b70f1e))) (q (q (w 0x1e343bb8a0b0f15 0x17fc25647778f26 0x1b1437d86a28bff 0x1e9e3d3815302aa) (w 0x7ac053826912dd 0x4d4099830b061a 0x1a92053c5a70bda 0x2c942c54133856a)) (q (w 0x4d615182a513ee 0x13a20f5c0e104a9 0x12ba12ac381070a 0x1d32134c1b5035a) (w 0x1ce21c0c74f091e 0x23450045a791a2 0x25be0ea82fa91a3 0xe824fbc475090d)))) (q (q (q (w 0x943214a018c12 0x13419985f09483 0xd3c1f283df154a 0x123c49683a104aa) (w 0x20941b98a031256 0x1f5c31286810c8a 0x17c615a888c87bf 0x1e1c3d08aa70ef1)) (q (w 0x19f23bcc49d092e 0x155c34e452f8a5e 0x232402d492b8d36 0x294e30c841294a3) (w 0x21b24f6c00913d9 0x22b45464a5d8472 0x22e003808a915b 0x2a1a077c0ef143d))) (q (q (w 0x17f20e2c4b9038a 0x121252fc0f101ee 0x86a535c4871656 0x18a253ac373023a) (w 0x280a53bc129024e 0x8e434e4a7f80e6 0x208c55588be950b 0x6744df8658951b)) (q (w 0x2a542f58ac2952b 0x19622f5c1f50732 0x7d41cc84bf093e 0x17ae24985ea893f) (w 0x52c2d980870dd9 0x26ce19789b2953f 0x41a54fc9eb153d 0x80c2cd41078c02))))))) (q (q (q (q (q (q (w 0x266414a41f783ee 0x89408b821d02fe 0xbcc2be85d90e7e 0x2c0435142038eaa) (w 0x1b12300c65b022e 0x19e40a4815701ca 0x52c04380810c52 0x2a9e1128aa185e6)) (q (w 0xac04089eb0c51 0x2a8410e821f0406 0x72c0128601154e 0xb4416981170cb6) (w 0x22a449442038eaa 0xfcc1a983c485a3 0x11f449684610a26 0x1a043048625110a))) (q (q (w 0x22141c383730fae 0x1f5c312892d0d02 0x5040358a6e85a7 0x121c4b5893711be) (w 0x25b4169406b88e6 0x1a841eb82390726 0x1e8c3d0876100d6 0x1edc09683990f22)) (q (w 0x121c1d78913004a 0x293c3dd414188e6 0x1a841e982d38df6 0xb74186830b0472) (w 0xbc3db87a30282 0x506012857d0bda 0x2ba185ca3d0af9 0xb843a9438785fa)))) (q (q (q (w 0x28f439282270cf2 0xac402d43c5804a 0x941c846018452 0x16fc13388148723) (w 0x99e1ea88d713b2 0x89432dc935090d 0x21ea40ac3d50ec3 0x2bc1c382d107a6)) (q (w 0x1e8c3d0875303aa 0x94300830b0b32 0x1eec15383c5147a 0xbc39287b3056a) (w 0x20543db40af8d86 0xb2c313805b0d42 0x17b40178399015e 0x28f401287250616))) (q (q (w 0x1a8413387b6815f 0x28f43d182cb0c4e 0x9418585ed005e 0x1e8c1d142678e4a) (w 0x1dcc13382b50f76 0x1a82057c6c3015e 0x1c943d182cb0df6 0x28f42ca85e5015e)) (q (w 0x1a82133c02f004a 0x8b411587b7144a 0xb4639287a3044a 0x2bc3d1868b10f5) (w 0x28dc0e38a9a8617 0x2a3c38a877300ae 0x2bc3d186fb106a 0xb4433c830b0f6e))))) (q (q (q (q (w 0x22143dd82a90e7a 0xa840128a3d0d02 0x1c6a168c02f04ce 0x2bc16882670542) (w 0x99e51c85e0815f 0x16ca168c38509f1 0x13dc133830b8252 0x2340574267815e)) (q (w 0xe1e1558292870b 0xc3651e82250619 0xa121e2c43507fd 0xd6424443ff8582) (w 0xa142b98adc86b3 0x1eec15a86c3019e 0xa84124873d08aa 0x150406783fe89f3))) (q (q (w 0xaa415387bb0d86 0x145c27e84f887ff 0x8f41d383ff0486 0x13e612480af0482) (w 0x33c14285410229 0x15d2067c0af1582 0x1eec2a084d908ea 0x1e8c06786c3056a)) (q (w 0x33e1ff873d0542 0xad408ac2670d85 0x13e406784550f76 0x21ec02d83ff0e7a) (w 0x89411e8241074e 0x92451e82dd015e 0x33e0b980ce850b 0xad43dd85530165)))) (q (q (q (w 0x1e0a26cc2670d86 0x2c3d689430ce2 0x133c23b855303fa 0x1e4426c854d0f76) (w 0xebc3d985750a66 0x268c29084c108ea 0x1f5c30487a30a3e 0x7f651e867f0cde)) (q (w 0xe1423bc3c70751 0x28f43c886470ee6 0x13b41b687b309e2 0x21ec0fe84f10f66) (w 0x233c34182dd050a 0x7f651e86810c8a 0x7f20ddc1710375 0x1bec36141fd804a))) (q (q (w 0x2b042e082d2850b 0x92415083ff0e7a 0xb7443d88cf00b6 0x1e8c12383a7101e) (w 0x8940fe80af147a 0xefc4fb42d3804a 0x504474844f0ee6 0x11cc24285750a86)) (q (w 0x1e8c3d9880f10f6 0x9411281fd147a 0xb4c0ff81fb02ee 0x1cf4153811483fb) (w 0x203c43d805b0146 0x28f401281fd037a 0x144a08ac225015e 0x24cc35082391536)))))) (q (q (q (q (q (w 0x1a0a0fec3af0792 0x1e8c03541ff804a 0x8e4350887b0a0a 0xb742c18a3d00b6) (w 0x9d613a885285a7 0xe161d68061110d 0xeb611084b50755 0xad439e80ef0d85)) (q (w 0x3be15080af0552 0x3bc3dd843f0bd1 0x28f4012805b0542 0x3be1128783005e) (w 0xeac28d83690111 0x1ef43f8863b087e 0x13821dfc4930682 0x26ec4dc85030112))) (q (q (w 0x22421f871e8113 0x10fc48b87ba8113 0xcfc41c8485005e 0x22440884b70e7a) (w 0x47408a81cb032e 0xefc3b981410dc2 0x124c3d987530f22 0x28f43d1822501de)) (q (w 0x2263c180af005e 0x122c077ca4108f9 0x2a5c5574115947a 0x15fc340882508fa) (w 0x45421f883d0f76 0x1dcc194833f1072 0x28f43d187bd096e 0x1edc3c187910926)))) (q (q (q (w 0x290a0cbc0af0f66 0x11a445c433f887e 0x4541948421133a 0x20e43c887b30ee6) (w 0x6ec19f87a31372 0x1e0c0cb80af0112 0x21403089fe822b 0xcfc08a83410e46)) (q (w 0x24643c181970376 0x45604480af0926 0x1e8c08a84d11369 0x1b0a044c0890f06) (w 0xaa415387bb0e36 0x99c43d41158542 0xa4c48580df0d86 0x28f40bf857d0bb2))) (q (q (w 0x4540128089005e 0x21c0468658832f 0x101c05781970442 0x2a520cbc4930112) (w 0x65c39e819d1002 0x124c0448407015e 0x71c437881a832f 0xa8408a873d152a)) (q (w 0x124c0448407015e 0x8940178a3d00b6 0x1212044c025032e 0xa9c36184530fea) (w 0x245c01287bb00b6 0x274a08ac02f147a 0x1e0c3c886c301be 0xf1c48289b50896))))) (q (q (q (q (w 0x121421580890f46 0x2a6c24687da832f 0x28f4224844b0f76 0x99e21580250112) (w 0x24dc35082390229 0x12140cb87b704ce 0x186414387a31072 0x277451e80250fae)) (q (w 0x65e169890a822b 0xbc15686c3054e 0x244a133ca3d022a 0x19e443d82ad88e6) (w 0xbc13386a10472 0x29c2133ca3d022a 0x21ec48542d38f46 0xbc16986c3054e))) (q (q (w 0x45413387b7147a 0x99c3db890512fa 0x4563d18115063a 0x1eb43c8867113c5) (w 0x9408a42678112 0x15d41308262822b 0xb7443d8473019e 0x8f4186805b074e)) (q (w 0x148428e82250482 0xf1c2ca85e5005e 0x1cf451e8025015e 0x238c01b405b822a) (w 0x15b43e4808b118e 0x1b0a067c4fd078e 0x1e8c21589310fde 0x16a130c02f147a)))) (q (q (q (w 0x2bc04487a3019e 0x1b0a02dc1150e7a 0x23a449887bb0be2 0x2243d68a3d0f46) (w 0x20d436140cf8856 0x1e8c3dd888d056a 0x10ac51e80890f5a 0x98e02d87b70902)) (q (w 0x251c4c4862d11fd 0x1204067831b04c6 0x1edc08a873d015e 0x2ba2057c08900b6) (w 0x262422187c90072 0x2034273845e8073 0xca43a9894f023a 0x1f5c31287b30f92))) (q (q (w 0x943d6867f11aa 0x1e443708463147a 0x1edc06780390f76 0x20e4237847300b6) (w 0x45439e80af0f46 0x29c16b40398112 0x1d4c43d811d101a 0x15f42cc802f0f42)) (q (w 0x1b8451e8115004a 0x194c0fe8038814f 0x1e8c02d87b70b2a 0xe60128089147a) (w 0xbc33c814110f5 0x1dcc51e80250f66 0x23d202dc5050072 0x8e435089370892)))))))) (q (q (q (q (q (q (q (w 0x141404487a300b6 0x1b0c15a819680b7 0x1eec54d8a370df6 0xbc3d1850500b6) (w 0x28f401285950ca6 0x16e04480390ee6 0x1e0c19488e312e9 0xf343c8867108fa)) (q (w 0x1f5c304805b0f6e 0x9451e87a30f66 0xe43b981150e7a 0x16e1d780890f5a) (w 0x940178a3d032d 0xad41428a36805f 0x2243d687a30986 0x2be28280390ee6))) (q (q (w 0x10fc3c186710f21 0x2243d680390ee6 0xd6c13341158f66 0x45424085631072) (w 0x2bc3dd86550f66 0x16c3d1802f0542 0x1f5c30485950ca6 0x28f401c8773004a)) (q (w 0x118c23980a6805f 0x454053c4810f22 0x943eb860900b6 0x13f42c040af947a) (w 0x98405341158636 0x1edc05787bb022a 0x942ca805b005e 0x29a017c089147a)))) (q (q (q (w 0x11bc18340a780b6 0x1e8c55780cf0642 0xbe053802f0072 0x16c3dd811504c1) (w 0x22451e80250b2a 0x20cc01787b7014e 0x1f6a017c05b0f46 0x39c4764039804a)) (q (w 0x254202dc1e302da 0x232c4024089820e 0x94c1f08530814f 0x192c32685850be6) (w 0x6cc28484fb0ba6 0xd4c025801b03e2 0x17244f982171396 0x197434086390afa))) (q (q (w 0x123c27783830cfa 0x18e4328894e8097 0x211c0fa857f0d02 0x1b1421c86bb0d66) (w 0x1aec55640af887e 0x89410489a0819f 0x7b40bf834f0942 0x12bc4a784e90396)) (q (w 0x18e432285ff09de 0x14dc29a836d0ca6 0x152c05785950d02 0x33c360857f0986) (w 0x1ae435e802f091e 0x1b1421e842b080e 0x7d4471837f087e 0x2be35f86bb0d66))))) (q (q (q (q (w 0x10fc24989b50fe1 0x211c057882f0716 0x1aec47186b30872 0x33e17986ae815f) (w 0x1a04194882508f9 0x14142bf83b90fd6 0x39c183868681cf 0x10e424989b50d82)) (q (w 0x1adc067843f0d8a 0x1aec41c86bf015e 0x124c0734107887a 0x13d40e884ea81cf) (w 0x253c19685fb0b22 0x9bc13485350c8a 0x1f6c2a5868111aa 0x123c35782f30cfe))) (q (q (w 0x1b042bf84c3005e 0x10ac35c86b10d4e 0x1afc35d88e306fe 0x1b1408386bd015e) (w 0x41c57840af887e 0x10e40578905087e 0x190c23e40af8d76 0x2bc35d81188283)) (q (w 0xb8c2b5802e832f 0x52c08b81290d4a 0x215c35780250d5a 0x7f607d814883db) (w 0x130410a813912a1 0x1a0406e8845104a 0x7f435685670d7a 0x1acc35588c90772)))) (q (q (q (w 0x20c04080570d0e 0x1b040f6807100ea 0x33e01280cf032e 0x4e606780970291) (w 0x5320cbca6d0d51 0x65a0f6c0cf012e 0x25c09c81ed0b86 0x24b2067c0af019e)) (q (w 0x11cc352811d0bae 0xbcc35b848708c6 0xb5209cc6b30d7e 0x17642cc8a3b15ae) (w 0x3a4069419784ae 0x1b0406f873a83db 0x1adc21a879283fb 0x94e20a841707c6))) (q (q (w 0x98608c8a2d1369 0x246c08c883908d9 0x99e23f80ca84c7 0x137c18e835b1159) (w 0x6de0db84b884d3 0x9be172825105ad 0x10ac21f89e50029 0x17e02f89fe850b)) (q (w 0x1e4a169c5d90f35 0xb9601287b50c0e 0x502186c7c70f71 0x16ec19985f313aa) (w 0xdcc27781db0592 0x506012867f11aa 0x24220edc46f0e31 0x9406e42c9804a)))))) (q (q (q (q (q (w 0xc7654e87b081bb 0x772196c9830739 0x7760d882570546 0x1dc2199c0250ff9) (w 0x94187433f91b6 0xc260128308861f 0x15321adc0250aa1 0x942884383804a)) (q (w 0xe9e012850c8717 0x144a1dfc0250a1d 0x942a743e1804a 0x105e012862087ff) (w 0x1f9221ec02513f1 0x9404c4443804a 0x117e01287dc8133 0x18ba236c0250bb9))) (q (q (w 0x94165447d804a 0x11fe012856a8597 0x26a245c0250fe5 0x943bf409b804a) (w 0x84601282108943 0x1920e9c02503a5 0x9433a4065804a 0x12d60128548895f)) (q (w 0x1fb226cc0251155 0x9417644df804a 0x1386012863085db 0x28c2276c0251315) (w 0x944e444ef804a 0x13ee012880c89f3 0x42a27ec0250e11 0x944c6410b804a)))) (q (q (q (w 0x9ee012827a8a07 0x28a2284c0251185 0x94528450d804a 0xf7e01283de8a1f) (w 0x222288c0250a5d 0x940254089804a 0x12e3ff8750804b 0x1e3c3c681d50ff1)) (q (w 0xb8c22e45138e8e 0x8fc11d800e8a5f 0x8ee0948860801f 0xce211fc2d31475) (w 0x123c58242d3891a 0x17243cd45499296 0x153e577879a8a9b 0x145e0fc85170971))) (q (q (w 0x116a2a8c2a91475 0xea091c7210246 0x1dac2f24567884e 0x1b7422186da8ad7) (w 0x1d3c221874c8ae7 0x140413884e08afb 0x15fe3cd859904a2 0x1cc412b82a90c35)) (q (w 0x1d1c179802f0f26 0x1024210803a8b03 0x1c0c159835b0856 0x18c298853507b2) (w 0x2ec14c82650492 0xca43c6802f091e 0xa8447e835a8843 0xd3c0bf83af0842))))) (q (q (q (q (w 0x13cc4a789f307c2 0x259c24784c309ea 0x8944ab8a070f16 0x22143c7878d0926) (w 0x175432e894b0c72 0xbc3c988830cde 0x872210c74705e6 0x25fc14b805900b6)) (q (w 0x5fc02c8a9880b7 0x97c3c584c313e6 0x1e34210897f00b6 0x1e4c4a586390f1e) (w 0x16043a382f3005e 0x2c40c5405981aa 0x42c3c58047091e 0xb7c0b98249150e))) (q (q (w 0x273417c80bb0532 0x19743c387590926 0x84c289817f0baa 0x1e3c06a8581045a) (w 0x1e3402c897b03aa 0xbcc017879b0b92 0x14d438140b18e8e 0x247c279894f069e)) (q (w 0xb7c24780270306 0xb243c5896705c2 0x5fc05882a1038a 0x1644bd8513045a) (w 0x17b43c7878d0926 0x18e4442879b0b92 0x1e4c441866f1296 0x9e3a382f3005e)))) (q (q (q (w 0x103429888eb0b01 0xca4213803b0812 0x123c446894f0856 0x1e3424981c50f16) (w 0x19744a586390f1e 0xbcc01787930baa 0x16615080270e8e 0x1e2c058c4c313e5)) (q (w 0x1cc428981a3140e 0x1640bf81b91476 0x1e3c3c684930542 0x18e43cd85d90b92) (w 0xbcc01787931296 0x144c4bd40598e8e 0x1cc20c1c17f033a 0x2c43c581830aa2))) (q (q (w 0x17243c7878d02fe 0x252c31c879b0bb2 0x1d1c179802f0f26 0xbcc2a78792838b) (w 0x71414e873104ae 0x1d1c0178059004e 0x102c1948566852f 0x22344a785310856)) (q (w 0x74a14cc02f091e 0x2a4170822d134e 0x25ec29b810b0a02 0x13040e081bb0706) (w 0x1e2c54384b90352 0xa5c00e828b0532 0xa74398858104ae 0x19bc0138059038a))))))) (q (q (q (q (q (q (w 0x220c2cc86390cba 0x1e4c3cd894b0baa 0x1bdc3ac802f0926 0xbcc3c7878d0f0e) (w 0x45c2ef40278e8e 0x2a62f7810a80b3 0xb7c2d441c581aa 0x7940e585b705aa)) (q (w 0x6ac2c7821d0322 0x95c3c386f7044a 0x129c017879b0b32 0x1d1c17981a302fe) (w 0x1ec0448696852f 0x45c02c814f1076 0xbcc0d1832901aa 0x14f2044c78f0e8e))) (q (q (w 0xfd413880ad0cce 0x138c0ec852d0a62 0xefc04488f708fe 0x12fc26081c5052e) (w 0xa440bf801d0972 0x1bdc3ac84931476 0x9c2a2878f0f1a 0x22143cd85d904ae)) (q (w 0xbc2ea865d1296 0x199a00ec74705e6 0x2262988b09015a 0x53e1c58355077d) (w 0x198c071860d07cd 0x2c2404483f5015a 0x53c271852d0a62 0x11fc0ec81d104da)))) (q (q (q (w 0x252c442825711ee 0x17bc17985d50cba 0x15143c686f70eb2 0xbc06a84a70e8e) (w 0x8e454b86968113 0x42a044c0d50112 0x2244bd889b00b2 0x172412b878d0516)) (q (w 0x1d1c179802f0f36 0x1c1c116880480b3 0xbcc3cd85c90216 0x72c17e82d48113) (w 0x53e3a38225043a 0xb54171812511ed 0x2c24001800109c6 0x16842da86690322))) (q (q (w 0xefc27a858b0b22 0x2240d182a3029e 0x5fc0d684b90982 0x129c00e8059052a) (w 0x1e343c386f70926 0x95c01385450f1e 0x22143cd85990bb2 0xbc2ea865d1296)) (q (w 0x6ea000c74705e6 0x13740d180038382 0x157c26083650e4e 0x18e4013878d0aba) (w 0x1e2c03185331296 0x175432e82570002 0x76017874705e6 0x2554256840f0075))))) (q (q (q (q (w 0xea02cc0d50982 0xf64194840f0852 0xc64307408981aa 0x49601d83e7138a) (w 0x49406f84530d6d 0x156c04484ad098a 0x2b40d187f700b2 0xa8451d82911112)) (q (w 0x14c429983f5003a 0x43c5848f00c6 0x17542ec86390cba 0xa1c12b879b1296) (w 0x1e1c3ac8789005e 0x1d1c179878f0f1a 0x24fc1e54001804e 0x76179830f087a))) (q (q (w 0x55c36a83d30d2d 0x1adc00e805982a6 0x14cc2ae82a1057e 0x1e1c37b878900c6) (w 0xbc24785450e8e 0x1e2402c401d8f1a 0x2c0c22e40598d6e 0xbcc4a58645061e)) (q (w 0x164075885480c7 0xec1ee85f48113 0x5a44a9843f06fe 0x68c05187e103ca) (w 0x14cc0bf861f0a26 0xa842b1855d0176 0x924128808900c6 0x131c2628455003a)))) (q (q (q (w 0x1bdc3ac87890982 0x1cc4013878f0f0e 0x17943c6848f0002 0x19743cd85c907d6) (w 0x1d1c179802f0baa 0x18e0b985c0803b 0xc3c38681ab1521 0x1adc02c81e5087a)) (q (w 0xa8415e82bf0fc2 0x5fc01080630176 0x18e400e89f3095a 0xfac247894b0bca) (w 0x1e1c37b802f094e 0x1d1c179878f0f1a 0x760008731004e 0x68c0fc8a610da9))) (q (q (w 0x1174386822505c6 0x15543a382f30672 0xa843c784b9135a 0x1e2c0cc82b90fc2) (w 0xafc02c8493003a 0x8601380010e62 0x6743e986c912f5 0xafc02c80210306)) (q (w 0x1cc4013878f0542 0x8600e878b0002 0x1d1c179854d0305 0x743c580010e62) (w 0x1074176803a80b3 0xca406a89250856 0x16425f829d0176 0x1cc400e878b0042)))))) (q (q (q (q (q (w 0x1d1c17980270002 0xe3c2ba40018926 0x186424f8612803b 0x124c25f832913d2) (w 0x401d802f0856 0x8440186128043 0x12fc19489e90c32 0x401d842b0926)) (q (w 0xc26e4021805e 0x18640d7400386ca 0x187c29581f50cc2 0x9e1f1874d0702) (w 0x187c28882570b4d 0x150401380bb05e6 0x9e01783e30a66 0x18641f18453135d))) (q (q (w 0x223a02cc42b0c26 0x8b403280dd00e2 0x95c51f80590eca 0x172444185db0b4e) (w 0x18644f483290f36 0x10ac01780010c26 0xde40c540598076 0x296c23e84f50113)) (q (w 0x2b6c12d825113e6 0x14c439c873b0e6e 0x23541f180590de6 0x18644a0894b0c8a) (w 0x1de421580010c26 0xbc01d88830bb6 0x1d34393872880b3 0x235402c81258e9e)))) (q (q (q (w 0x5cc05d87d51106 0xd9400184dd12f6 0x84013855d0982 0xbc01d842b0002) (w 0x42405487a88007 0x220c2c982a104ae 0x184c30c841301aa 0x864bd842b005e)) (q (w 0x11f427a825b0111 0x15fc4f98a5b0aae 0x1cec39b85a715b6 0xf8c09280210e72) (w 0x25044a5864511aa 0x10ac00086130c32 0xec44185db0ef2 0x92013c97b005e))) (q (q (w 0x169c56d8a5b0952 0x8439c86e70e6e 0x25ec017894b0c8a 0x226401285488043) (w 0x62426380e1049a 0x1d443a687290aae 0x9c010874f0dd6 0x176c3bc894112f6)) (q (w 0x104c4f4801f1106 0x41f186130c32 0x8601d842b005e 0x1d0c431805f0cbd) (w 0x27a4194874d082e 0x9e1f1841301aa 0x28ec25584530d79 0x164c15086f301be))))) (q (q (q (q (w 0x104c4f488830bb6 0xbc1f186130c32 0x234202cc03b0856 0x1cb41038821070a) (w 0x27a41948737082e 0x16401786130c32 0x184c30c8021004e 0xbc01d842b0002)) (q (w 0x3543e889928043 0x8401783e30826 0xec21586130c32 0xc52c84b90002) (w 0x141c19840218926 0x267c1978a0d0c2e 0x1d341c0898506e6 0xbcc0fa874f0ea2))) (q (q (w 0xc52c84b90042 0xbc249803b07c6 0x2c22001c42b0002 0x10fc00140218cca) (w 0x9e12b810a8007 0x2c1c52586151121 0x17e08e820480b3 0x33c246815308b9)) (q (w 0xb8c426843f0882 0x1a3a044c7290d9a 0x55435680a98df6 0x1732084c73502a6) (w 0x1364236821b00a2 0x1794171811d09f6 0x1ca430986250ed6 0x114c37d873f0d1e)))) (q (q (q (w 0x1cd439586e70e66 0x27a44f2801f0212 0x5421586130c32 0x1b3442680890e62) (w 0x40c01a81308217 0x474257843d0562 0x1b9c399872905c6 0x1dac2d285e50e56)) (q (w 0x1b344f4801f0212 0x279408586ad01b2 0x1cc442686130c32 0xd604480150856) (w 0x118c03385bf0e75 0x68c394805f05c6 0x35401a868f152e 0x184c30c89e50212))) (q (q (w 0x22439880150856 0x1c5a01ac6cd109a 0x5439c873101ce 0x1cec229873f0882) (w 0xebc58e868f0d16 0x2134309860913ee 0x114423a8a6b0e5a 0xa02044c0350e6a)) (q (w 0x1b2073c3270726 0x51c1008053012a 0x1cb2036c13b027a 0x20c410d89811166) (w 0x35406c806d022e 0x18942088413003e 0x5430983e30c32 0xc841f884390802))))))))) (q (q (q (q (q (q (q (q (w 0x213421586e70e66 0x121c04487310d5a 0x188c00a401f806a 0x1cda036c0d501f2) (w 0x5420b80dd11b2 0xb40d1822f0052 0xebc0a680870056 0x26c439d83070d1e)) (q (w 0x121c00f88470e5a 0x1cd4398883100da 0x39c2158035109a 0x1cd44898487003e) (w 0xd42398089006a 0x108c05b8342803f 0x11ac1ab8363088a 0x3b41c780b31072))) (q (q (w 0xae0a986cc8053 0x1b3439a81550151 0xac356402d80b2 0x7c017402b805a) (w 0xae015802d8166 0xac347802d13e9 0xd61d7897c8057 0x1b8a02cc20305a9)) (q (w 0x5e408c406d8f4e 0xd7c44985748113 0x13fc53082ef06ca 0x224a04ac1770a86) (w 0xff4237832706ca 0xe2054c179071e 0x15d40fd851f0982 0x150c04a806d0152)))) (q (q (q (w 0x13fc0bb80890856 0x11bc193408985ea 0x2de08985748153 0x2240bc8263114d) (w 0x22444b868c8113 0x19ac511408982f2 0x11cc2ba853f120a 0x36617784ff02f2)) (q (w 0x5c4509823d15a1 0x2cc06c809481cf 0x36617a861a812b 0x14bc3a1410384ae) (w 0x89416941098da2 0xb4a085c2f5050e 0x12fc194839f0392 0x44e4a5882502fe))) (q (q (w 0x47425782e3107d 0x4c63c686dd0e9e 0x4ee17a83330291 0x8f410e817f047d) (w 0x9c16d85150396 0xbd4143813b022e 0x95c04480950262 0x123417a83b5005e)) (q (w 0x98400a413b850e 0xebc260811308be 0x42c43f85210a3e 0xbd427f81790e86) (w 0x1d5404482870926 0x42e2ce813b0d5e 0x42e085817904c5 0x11fa042c1e10109))))) (q (q (q (q (w 0x1b743a7811d05c6 0x44e01780950f1a 0x1b5209dc4ff161d 0xb5424782e3154a) (w 0x23dc2cc864513ce 0x95c17a879b1296 0x2c2a9801c829f 0x165c0fb81cb029e)) (q (w 0x39c04a817902e2 0xa1c01784930216 0x13fc28f85210226 0x279c46a8726803b) (w 0x7428a80271106 0xbd404a851f0982 0xbc249810b01ce 0x76089828709fe))) (q (q (w 0x7544f381891239 0x89411e8515004e 0x39c17a8095003a 0x13fc01784930216) (w 0x2c2200ec113050e 0x1644332863f0512 0x25615182a50b5a 0x14fc23588e908f5)) (q (w 0x148416e813b064e 0x254284845d1346 0xe0444188d50bb6 0x743a486eb0e9a) (w 0x124c085854501ce 0x5e41438505005e 0xbd404484ff03ca 0x2261148648803b)))) (q (q (q (w 0x39e371811d0f25 0x101408889390b45 0xa4457d828e8217 0x1a9c1ba86b28223) (w 0x37c24c853508b6 0xffc31280e101c6 0xf8c30986230072 0x3fc02a81468073)) (q (w 0xe2089c06f013a 0xbd4143811300fa 0x10ac2a28987069a 0x54c36c40398912) (w 0xd9c01c41138d76 0x12241cb848d00da 0xa1c01d81130aee 0x1b608b82048073))) (q (q (w 0x297c365814905ee 0x52a09dc07500f6 0x1be037809d00aa 0x1aa424a806d13d5) (w 0x1d403d813b02a6 0xe4015885100de 0x11a41b389370076 0x11a447185770226)) (q (w 0x15dc08988390ba2 0x11cc231846b08de 0x18d40aa86d28073 0x232c2d5806480db) (w 0x81428a85c9022e 0x42c784bd0f36 0x39409b814880df 0x1c3c037803a813b)))))) (q (q (q (q (q (w 0xa415d81b9037a 0xf41b08357085a 0x2a422888131236 0xe4231806d02ea) (w 0x1ba43a6403d88d6 0x48c28a80710f96 0x45c31285b30296 0xf8c10285c70c26)) (q (w 0x246c23180010926 0x5bc014803b106a 0x3ac01582f501ca 0xd841b1810f01d2) (w 0x5ec05484511026 0xf601c803d08d6 0x1be0bb809d02d9 0xb2204ec00903d9))) (q (q (w 0x62c3a881810942 0x96414981bf0ef2 0x176c0ae824d04ae 0x17b42ec86530c32) (w 0x1dac30988830c36 0x25ea074c8cb0f36 0x151428d80e90e5e 0x354075802b058e)) (q (w 0x1bc006804501a6 0x10b4150870f013a 0x246c1d7802906c6 0x2a41a684511026) (w 0xf40bb817903ca 0xa3a014c46b0072 0x23dc17f81cb1422 0x20a44418593117a)))) (q (q (q (w 0x249a01ec2570baa 0xb84588406f81be 0x2a615a8390813b 0x17a44ad827f1519) (w 0xb12069c241047a 0xaa424840e98386 0x1c545228164821f 0x1e22080c10101e6)) (q (w 0xbcc3a541238c46 0x51e15089688277 0x1dc319414f8592 0x55c0a68a830c6a) (w 0x48c22e80d50226 0x5d41928323063e 0x1aec09d817902f6 0x5d40bd81790dea))) (q (q (w 0x2b9421584a513c2 0x2da03bc8810542 0x129418f82dd05c6 0x1dc3d140b78946) (w 0x40203bc74b016e 0x2cc22b8a8f0252 0xc9418f812d1506 0x17c23185748203)) (q (w 0x129408086d905e2 0x1bd43c4813b0946 0x5ec0ba81790f46 0x53a02fc74b00ee) (w 0x8ec54940778ad6 0x20b436c82a11506 0x2a5c34c823910da 0x2dc09d80770346))))) (q (q (q (q (w 0x51c416407781f6 0x1dc3cf8a7d044a 0x17c3a580b70276 0xa8444086b480bf) (w 0x1de0bc817502f6 0x2dc23f899b124d 0x1cd43cd85d900ee 0x1e8c3a5813b00be)) (q (w 0x1de220899480bf 0x1bea05bc0fd13d9 0x1c343a840fd80be 0x44e1c282228203) (w 0x17c42383f91129 0x2f41f684888247 0x48c20d8488817b 0xc9a05ec123017a))) (q (q (w 0x17c41a412380be 0x4ee02f8838825b 0x238a0a3c05f108d 0x17c3f5414f80be) (w 0x5b602f890482bb 0x24c20b8c05f11d1 0x17c008417380be 0x5d602f89b48023)) (q (w 0x20ca0bbc05f1361 0x17c226417980be 0x64602f837082f7 0x24da0d6c05f0831) (w 0x17c54041af80be 0x70602f85248377 0x11d20e2c05f1551 0x17c2fb41c980be)))) (q (q (q (w 0x7b602f846883cb 0x1a2a08cc05f0231 0x17c53941f780be 0x80602f84d083f3) (w 0x6520b1c05f02c5 0x17c411419580be 0x87602f89328407 0x2562117c05f0745)) (q (w 0x17c4a9423b80be 0x94602f83d2847f 0x2a3212dc05f06b1 0x17c4fb426380be) (w 0x1ae02f806a84e3 0x98213fc05f0d19 0x17c134426180be 0xa2602f839484d3))) (q (q (w 0x3a0edc05f03b5 0x17c52a400f80be 0x17e02f80d28517 0xe7a069c0df070d) (w 0x23bc4bd4291865a 0x1d0417983170626 0x258405e881c852f 0xc5418b88b6817b)) (q (w 0x7a42dc42998c06 0x2f621f80bc8563 0xbc3a082f30531 0x76e0ed84808533) (w 0x181214bc2970eb9 0xaee0178315062e 0x1d7c20882610ead 0x23543df894f0a8e))))))) (q (q (q (q (q (q (w 0x184c30f88830c32 0xbc18a83170622 0x984179874084c3 0xa5a130c7630eb6) (w 0xb1e14c872b0bd6 0x16c16681f711c9 0x15d44298ac104ee 0x14ac29885330492)) (q (w 0x4ec50385170c06 0xb1c24989ad0332 0xc5418b8261033a 0xa643958297005e) (w 0x4ec001848480b7 0x67424989ad117e 0x16c14b82990e56 0x35421f81be84c3))) (q (q (w 0x5fc260829f0ab6 0x14cc46a84b30f7e 0x187c44186190492 0x9843ad86130576) (w 0xc5c188874105e6 0x1cac02d802f062a 0x14cc4e0405b8532 0x6fe270861b0c46)) (q (w 0xb2a130c153095d 0x17944c8427782ae 0x2a2214bc2f70ed6 0x15644c986ed0286) (w 0x123c259817f0fa2 0x1c4454f874f005e 0x1ca450b803b065e 0xa660fa82f505e6)))) (q (q (q (w 0xda40fd82670a35 0x185c31c81790532 0x285c01d832f082a 0x7d417a82f30e52) (w 0x1d1c1b989b283f7 0x1214231874f005e 0xec0fa81fb0856 0xbd41798729142e)) (q (w 0x102c0bf884283f7 0x1bb453c87470fa2 0x1c40438081005e 0x2a7c0a681170e9e) (w 0xec19784a70e22 0xbd41798729142e 0x7ee0fd80d503ea 0xbd417985eb0e51))) (q (q (w 0xf8c42142678e22 0xbc05d874702fe 0x7ec54f81170e9e 0xeec133874d065e) (w 0x285c01d871103ea 0x7ee17a82f30e52 0xbc197837310cd 0x45c3a7874d0e8e)) (q (w 0x1c440fa8a9f04ce 0xbcc3948a170076 0x7ec389842b05ea 0x7ee17a82f30e52) (w 0x1d3401785e70dfd 0x3dc376805d10e6 0x1c540a6874501e2 0x1d1c50b803b03ea))))) (q (q (q (q (w 0xbd43948a9f022e 0x1d12133c2f30e22 0x50c50b842b14c6 0x21c04086ed016a) (w 0xbd43948a9f04ce 0x31214cc2f30e22 0xbc19788691516 0x2fc429874d0532)) (q (w 0x21c04081430dda 0x2a7c08b826700e2 0x285c01d871103ea 0xbcc3a382f50e52) (w 0x28a0a1c1fb018b 0x1ca40a180a3857a 0x314179871105ea 0x244049830e818b))) (q (q (w 0x20941b980ef0742 0x3143cd85ed1296 0x1184122861c8123 0x16c1ba84370742) (w 0x57c34a86fc8127 0x314309414382b2 0x7d6062879a82bf 0x21d20fdc0c50ed5)) (q (w 0x12c22e424580b6 0x15344024267818a 0xa6606281a30f62 0x1ec214fc0c50ba9) (w 0x280c3d842bb891e 0x182414842bd8ee2 0x25e4148c0c50c26 0x121c22083af0f02)))) (q (q (q (w 0x11940968771090a 0x1e7438280a508c6 0x49c36f80e50f1e 0x24b43d842c790ba) (w 0x1e3c3b886130c4a 0x314163885d022e 0x31410242c7825a 0x9de1538276840b)) (q (w 0x984169c7e908d9 0x179436f804b023a 0x2a0c16dc0c50ed6 0xbb63c782c70d82) (w 0x1b0436f82a704c1 0xbbe3b585e5058e 0x222c06282ed0e76 0x68c112880085db))) (q (q (w 0x1a7c38e8277061e 0xa9c149817f0cae 0x35416380c50d82 0x17643b585e50172) (w 0xbb4078873b0f36 0x25cc3f141a3818a 0xf141ad80d30652 0x9443dc84350556)) (q (w 0x1dac33681a30d82 0x184c30c879b0bb2 0x31416388c10f02 0x7642d8817c84ef) (w 0x1ec41d9824510b6 0x21c419583db0522 0x1c144f284150826 0x184c30c87710f3a)))))) (q (q (q (q (q (w 0x16c3c7894b0c8a 0xebc0e0417d818a 0x10d421787b90522 0x1a7c0a5807102fa) (w 0x23043c081fd04ee 0x1b043ce8705014a 0x68c3b8878f058e 0x1cea0bec287024e)) (q (w 0xb6a0bec17d1506 0x5f416386c101e2 0x5f417741a38f1e 0x5f606281a30e76) (w 0x34e062818901a5 0x7e20bec17d0ea1 0x31410a41a387a2 0x7f6062821283b3))) (q (q (w 0xc3a109c0c5042d 0x3141844215818a 0x9160628292842f 0xa3a13bc0c50921) (w 0x31414a428f818a 0xa4e02d88988523 0x252a14ac0c51105 0x31445a42c7818a)) (q (w 0xbb6062897085b7 0x1632177c05b0861 0x16c2fd42f180b6 0xbd602d85ae85e7) (w 0x162217bc05b0b09 0x31420b42f980b6 0x62e02d818a860f 0x187a184c0c50885)))) (q (q (q (w 0x3142a5430f818a 0x31402d8a1c8623 0xc5606286368627 0x1208fc05b023d) (w 0x314446400580b6 0xc66062848a862f 0x286a0c9c0c50325 0x31419c431f818a)) (q (w 0x74e02d81d28647 0x12d2192c0c50fb1 0x3141064327818a 0xcb602d83b0841b) (w 0x137a198c0c511c1 0x16c2334333818a 0xd0e06284e08673 0x13ba1a7c0c509d9))) (q (q (w 0x31427c4355818a 0xd66062884a86af 0x140a1adc0c508b9 0x3140f5435f818a) (w 0x9ee062827a83d7 0x1c3209ac0c50269 0x3142874361818a 0x31402d83de86c7)) (q (w 0xd9e062851086cb 0x9206ec0c501b9 0x502012c05b018a 0xb9202dc05b018a) (w 0x3140774141818a 0xb2606282c881df 0x15ca172c0c5144d 0x3140844369818a))))) (q (q (q (q (w 0x43e062810e8213 0xf21b8c0c50c45 0x3142a4403d818a 0xdfe062857c86eb) (w 0x4421c1c0c51059 0x3140804111818a 0x31606281be8203 0x9fa0dfc1550dbd)) (q (w 0x2b7c2c7427f8512 0x8761e3821c8513 0x7f21c2c1330dc5 0x255c12343878456) (w 0x9dc11c8570848f 0x9de0fa85ed062a 0xe3e115807303f9 0xe564f98639058d))) (q (q (w 0x12821cbc2a106b5 0xc5432981b505be 0x6d60fd80dd0646 0x3640af852914a5) (w 0xd7e15580df06be 0x121a1cfc61902bd 0xddc4eb425b84b6 0x31c12782728743)) (q (w 0x16a416f82af0a76 0x63c2db82f905ea 0x4a427b85f8818f 0x35c01d86c10cf6) (w 0x162c17b80a501c2 0x1e743a8804b05be 0x13416b40d78e0a 0x176c04a418f85aa)))) (q (q (q (w 0xc8c24782e10c72 0x245c18a82c7052a 0x93e382879d0f62 0x2b52139c2f70b15) (w 0xbfc16a42d7868a 0x7d42c98599124e 0xdd217ac257052a 0x28040af4025804a)) (q (w 0xb0c39d42f9865e 0x9d613a8a1e8587 0x25ea179c93f05e5 0x714140425f84be) (w 0x276c21443458872 0x3e456943a3884e 0xec6452897a81f3 0x88411181bd02c5))) (q (q (w 0x33609380cc82c7 0x53c24289b70391 0x202c1fd8122824f 0x49c2bb80ed00ee) (w 0x1a42093c14f090a 0x1a41a241bd82ae 0x2bc05084410252 0x11c446084830882)) (q (w 0x15c473406981f2 0x3b403b88170292 0x1a40fc40778aee 0x8c09b406980ee) (w 0x25c220867b102e 0x5bc0b58157019e 0x8e46080f90026 0x25e33d81750ce5)))))))) (q (q (q (q (q (q (q (w 0x14c04b8471024d 0x8c09488410192 0x7b2011c07700d2 0x1a60d183cf029e) (w 0xbfc08140238046 0x90c4bd407788fe 0x109c0d68428812f 0x6400d83088143)) (q (w 0x13402783308033 0x13611e897a8037 0x362027c2e10325 0xdc449d40af891a) (w 0x3e64fe897a81db 0x281a081c2fd03b9 0xb0c51f41278332 0x287a09bc29f0cba))) (q (q (w 0xb8c1ad414f82c6 0x44659a811082d7 0x7620b7c21f12f5 0x53a0d1c21312c6) (w 0x9820a7c19d04ea 0xe943e441ad856a 0xe3421582ec83bb 0x77447d87c9118e)) (q (w 0x53c4bd41dd878e 0x126424d83be829f 0x64e0ea819283f3 0x5ae016816b0d99) (w 0x25ea109c2f10b79 0x8dc0884127824e 0x28ca10fc2e105be 0x184452423d883e)))) (q (q (q (w 0x87c087424390e6 0xb0e0e882d4843f 0x97e11282a104bd 0xbb60ac87f90e09) (w 0x64a089c11312f5 0x64e3d487950dfa 0x245c1548685043d 0x1e5437e873704ae)) (q (w 0x164c0fd85e50f56 0x1844198421f852a 0x19a458482cf09d6 0xb7c17085910c9e) (w 0x13aa178c2950bb6 0xe520e8c1d103e2 0xc8c17881b30356 0x1af20d9c48f06b6))) (q (q (w 0x13a20f8c6db03ee 0x13c426483751412 0x163c0bf81bb13e6 0x994103874f0e92) (w 0x7541a341bb832a 0x1b6c36386d7091e 0x7cc16842658dba 0xacc17e88af07c2)) (q (w 0x1b5c157c4c3055e 0xc42168c04b0d8e 0x13cc2ba82ef0a66 0xec0b4847309e2) (w 0x1a9c35e8133115e 0x1afc36080cf0d72 0xc741f087b085df 0x95427983a68623))))) (q (q (q (q (w 0x88e111897a84ab 0xabe03382af06c1 0x99e36082b504cd 0x1e4a045c08b12f5) (w 0xbe218ec7af0736 0x3f435742f986e6 0xc0c1f043318d22 0x121c21583af062e)) (q (w 0xd1626184730166 0x20421a3c53f0245 0x58c05d43758926 0x1c4c0ce84931492) (w 0xa9411b82148177 0x8de15c893c842b 0x27ea11ec23d097d 0xb141608a1309fe))) (q (q (w 0x7c0e185e900be 0x74404a405f899e 0x70e127848f0366 0x1dd2162c1d50db9) (w 0xd7c357438d9246 0x121c48983d686bf 0x9419a8292872b 0xdfc2638259049a)) (q (w 0x1d240c481250522 0x1d3c394874d0dd6 0x9614a88d50b26 0x1d343a3839b0e85) (w 0x1bca1cfc39f074b 0x23e21d3c0e30806 0x206c04684cb05ae 0x1bcc08f89a885af)))) (q (q (q (w 0x234402e82d68767 0xaac037405d9036 0x722037c7930d6e 0x5d60ba81c5104e) (w 0x7163a2835f0ea9 0x59c3cb42ab8076 0x66e0cd897a86bf 0x25ea0cfc19f12f5)) (q (w 0x81c0474087810e 0x886110897a811f 0x25ea120c24112f5 0x2044bd419d833a) (w 0x1ee03d897a8103 0x25ea10cc21912f5 0x7844bd408d811a 0xed6103851883c3))) (q (q (w 0x1f9a1ddc207145d 0x28844bd43bf840e 0xf2e1038a46878b 0x25ea1e7c4f712f5) (w 0x1fdc4bd43d19092 0xf6e466897a87a7 0x25ea03fc07f12f5 0x2a4c4bd43dd90c6)) (q (w 0xf9e502897a87bf 0x25ea1f6ca9712f5 0x22ec4bd43f191fe 0xfee551897a87f3) (w 0x25ea1fecac312f5 0xa244bd43ff95da 0x100e10389488513 0x692202c20715a1)))))) (q (q (q (q (q (w 0x81c46e41a5840e 0x102e2d9897a8813 0x25ea206ca1912f5 0x166c4bd407980f2) (w 0x1056580897a8823 0x25ea07ac20701e9 0x167c4bd41e583ca 0x106642c897a882f)) (q (w 0x25ea20dc81b12f5 0x81c1ab4195832a 0xd8e103836286af 0x6da185c30b12f5) (w 0xeb44bd41b7840e 0x65e0cb897a875b 0x25ea01ec03d12f5 0x2144bd400f801e))) (q (q (w 0x107647c897a810b 0xa6220fc58f12f5 0x91c4bd4207840e 0x58e0b1897a848f) (w 0x25ea06bc0d712f5 0xdd44bd427584ea 0x28e051897a8533 0x25ea05dc0bb12f5)) (q (w 0x90c4bd41bb8376 0xb5e16b897a8487 0x25ea02ec05d12f5 0x17c4bd40b7816e) (w 0xdd6011803a80bf 0x157a062c3e30189 0x29fa1a3c4d5068e 0x114c48644218772)))) (q (q (q (w 0x10a616e83148847 0x96e1e3808d04b5 0x250a216c3cf0bf1 0x10c62b1855f137a) (w 0x5fc12280d507d9 0x89411c82210d22 0x10de0fa85d90646 0x7ac0ad80e30625)) (q (w 0xc4e0c482fb0522 0x12415842cf859e 0x1bac3a686e905f6 0xc4c37e8b108563) (w 0x9b4158825705c2 0x8b4033821506c2 0x17642e481fb0bca 0xac614a85db03ea))) (q (q (w 0xc4e24e84970a59 0x7a40ef80ab0425 0x914024801702b6 0x1ba417d8a3b051e) (w 0x60458840ab8312 0x95c1708a3b05be 0xb24055874d0dfa 0x2ac16441df845a)) (q (w 0x1ec34840ab845a 0x84e19184370472 0xbda164c43f0861 0x1ba40f58291002e) (w 0x734588858b0312 0xa8c0c782d502b6 0x8b40ef82ff054a 0x5e12b831306ea))))) (q (q (q (q (w 0x12c41a184c10ac1 0x109c212832907b2 0x7d42ec829101aa 0x736223829511aa) (w 0x45c01e4343802a 0x1aba01ec08d0836 0x84c15082a70e36 0xa2c0c881c0884b)) (q (w 0x55458c86908323 0xa2e2bd86cf08a6 0xbec13682a5059d 0x17642e483150646) (w 0x2bf42f142cf83ea 0x8e41914427879e 0xa1c3728212886f 0x56408842138ea2))) (q (q (w 0x28ec17082df0356 0x7d42ec835b0646 0x95c14a85db0626 0x3fc05c812a8223) (w 0x8c2bb83ed082a 0x29dc42e862881ff 0x1b520d5c30b079e 0x89410b44399202)) (q (w 0x74a0cbc5ed032e 0x11b447b8301041e 0xc4c0ac8149022e 0x176c06a80e11476) (w 0x7d414a80d90bb2 0xa420e9c25706ea 0x158a180c0e3030e 0x3121a3c17b068e)))) (q (q (q (w 0x272220c1171332 0xd8403382150546 0x135c1608262813b 0xa2a0bdc17b0bd2) (w 0x45c03b428b8322 0x110e143805c8583 0x9ca10fc21f0f5d 0x634056823305be)) (q (w 0x249c191835b02b2 0xc4c0fa85d91476 0x85414a85db04ae 0x1eaa056c1fb0bca) (w 0x190446a87050386 0x176c12b8313053e 0x35416041c3852a 0x1eaa119c14d0296))) (q (q (w 0x10a42ba42bb8576 0x24b41ce84630a16 0x14cc02d801b0092 0x14c429683f507ca) (w 0x176c0af86250c12 0x13d42788abb052a 0x19041b984e909e6 0xfcc196405b853e)) (q (w 0x1244968461073a 0x93425d85910036 0xdcc27484f500b6 0x182422187431576) (w 0xa7c320815f0c4a 0xe043a687490dd6 0x1d4410a87470e9e 0xfa00dc1fb0bca))))))) (q (q (q (w 0xb74035403f887e 0x9ec1ad8131150a 0x7ec2f28287113e 0x2cc15081308093) (w 0x4ea02dc43f0862 0xfdc0498485069a 0x37c07080e30856 0xe6c1f18a35060e)) (q (w 0x151402d8015065e 0x1dbc3d4878d0092 0x186430482870e02 0x95c189815f0c4a) (w 0xcda024c2950bb6 0x2b40c683510742 0xaa4058894f062e 0x16b42e786651612))) (w 0xa7c32088d50b16 0x7ec2f282150626 0xa542ed848f0a62 0x16e17082df04ae)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,17530678889124769464139782),(5,136905372663886),(7,810745249437671470),(8,98967590600851),(9,657604719695413264),(10,14362787926),(11,276896103710351863370182017552013635786006744699101217),(12,517972787932028935),(13,72544035197097503552290848),(14,16174653495),(15,119309226369078),(16,120906233092572646318964786),(17,1761313),(18,569507428439327483624784519190),(19,4243233054552609906714),(20,995381289220464673),(21,12214255649),(22,12215099446),(23,114),(24,126458401448087),(26,1286225),(27,1035947225669755014),(28,121506236358689),(29,1753174),(30,7637469992912186359841),(31,9187577553474702426318),(33,53198934853679317580349574),(36,4868347819558395146929185569038368),(37,131951865233469),(38,132503030833198),(39,3367551376800415157656411500290138221190660130),(44,94909826965273894745161755),(45,19109944616643679731791320755183304736),(46,126457730220078),(47,75264524642085771328012334),(49,1121528264047124661),(50,11142869348493644128270),(51,62126433886240),(52,1761425),(53,131954013085841),(54,6641602578040793202721),(55,767597783366080039295002304567),(59,4243016879569996300310),(60,1040428280677720110),(61,9731956782),(63,113813010653230),(64,9597706286),(66,932341891499909166),(67,9597673518),(68,3991996744684384869592982791661288652735299618),(69,113811735502894),(70,13892706350),(71,7600707155339020124207),(72,3948013102775342137361),(74,4126125166018348756271647798104106132606124066),(75,132503030603822),(76,32438814507037),(77,614090803520885369427733446712),(78,276896101546914127460986777041680348085014395391066144),(80,968387732626915470),(81,136901479964718),(83,91282754466637057448337422),(84,544961395582771217),(85,53175408126124311449108911534423597103),(86,2332756910001722875032166165905418),(87,9150404799258694139926),(88,108203325485551235583762470),(89,1769629),(91,118209782013998),(93,75264155639667901020430382),(94,136904701567183),(97,116010826260627),(98,75259875432023017860251670),(99,312047499297970129331802322202770304161591971738107910),(100,10537255051),(101,1121526064352821433),(102,990878239953150092),(103,14429650968),(105,93696215596118192817561625),(107,39879111654468394394336423746058928134),(108,30790016974870),(110,62129386946608),(115,1116978477548396571),(116,9187523510828996673688),(118,103371644007129451894333462),(119,481935193277063238),(121,824243954093621272),(122,8486470661088258187311),(124,1085462629361762350),(126,1253521),(127,819740904289320993),(128,1080895800164605984),(129,6368961373795883984928796530057262),(131,1040450825363849240),(132,927827290380238880),(133,547234787217611050929297162374),(135,1441218405239021600),(136,34760380715454793553133600),(137,932353985658077230),(138,1117025214175772877),(140,1974488),(143,14942272559708702466054),(144,12618550336945597931607),(145,14228750536),(146,108207347177501578609770543),(147,9150666051479267631150),(150,1695897),(153,702645112874147868),(154,7870322672225898957079418149060642),(155,8855473100954838917232),(156,936861982391754776),(157,1810632),(160,1116958683654905870),(161,1612415116274950179),(162,130872972157213357795311663),(163,14228791503),(167,1040432129304018990),(168,481918149437308975),(174,9150666051479267770566),(175,428),(176,91819019944070),(177,833264898251276334),(178,1116993322700849286),(179,124804368777350),(180,14905419600110310195234),(181,819687571532988448),(182,16174973137),(183,96768432914478),(184,16711885004),(185,14564294809),(186,16174997661),(187,16175038676),(188,2040016),(189,9187564043224837619865),(190,16107331696),(193,11142914411437013393498),(194,13208413748962376736809),(197,255045873156951779398740230154),(199,1414163272303001611),(200,16711803037),(201,50183022047647015859545163626417872940),(202,824257699667869742),(203,130870462994668978352611374),(204,127008761110697),(205,100616522227758),(206,127005875298350),(207,127004801294382),(208,1040432681274458250),(209,1360219032015650830),(210,8486331036855224827951),(211,1035927981128999046),(213,1116979029519302702),(214,1441218405171699737),(215,14228791441),(217,492748808054210104164368166965532556541984),(218,2434168957717639150332246824861728),(219,8560329705972183736367),(221,270913263334214616653508156870447595856054926784708652),(222,79168729784345),(223,1080949679992348689),(224,16711811229),(225,4868347793566490020711608441298976),(226,74961296707180927637733431),(227,127005942538378),(228,14832697501),(230,5050852361142391573011155040747558),(232,13355924648405873598509),(233,4243016880121228681249),(236,1360113478899384334),(237,127008090226895),(238,8892262997510641352736),(239,33800793904509212887218781950373744790933120409647),(240,95119232557102),(241,11544125578),(242,810742502202130478),(245,11437373171306787553299),(246,1769617),(248,1085493960878817304),(250,432),(251,16174522521),(252,202317723639856),(253,413),(254,1360113478899417102),(255,32989308600346),(256,132506655105200),(257,98967590600871),(258,517964540790104090),(259,8854941590977664901134),(262,1441218403963764753),(264,130872972157180921396854798),(265,9150665956360035090464),(266,1441214006856851488),(267,175925887434800),(268,97317987409966),(269,12765664862997775466522),(270,136904634409167),(271,614090803521047486367787343904),(272,96768164479022),(273,93469629595694),(279,2040015),(281,639574372965081121),(283,1121514516997644435),(285,1121528812796502220),(286,8523413693781260034214),(287,136904768585912),(288,132503030800430),(289,8523310093394624233518),(290,1396146674501730326),(291,8855261411430716538926),(293,1121528814205984984),(295,594245979606831028252195553312),(296,16711393425),(297,103372307846721725492936726),(298,111234531356220838533414989),(301,16174932014),(302,12765664863547799822362),(303,1040432123062132782),(304,1441184320109912089),(305,9187564043223227007144),(306,492767085770738369657108538836518147784732),(307,8855139800493459374112),(308,9150670556178675261608),(311,11585073224685896048666),(312,13960282269),(313,247603725516224686323537100806),(314,1040432131384459310),(315,9150404794864540024864),(317,11807033199944372977696),(318,927827290380279867),(319,16712081565),(320,8117522241875204046988),(322,103372345032980684209872918),(324,96768567074862),(325,136903089668129),(327,1396146674501828646),(328,1396146124410372118),(329,264949393471234821048244518918),(330,420),(331,9150666024530091565088),(332,127558852468782),(335,416),(341,9150548914450796593207),(342,1646749),(343,7464226349789387355821755026653216),(344,38217739052729134647637054575807422496),(349,1080990362124550243),(350,100954161302780018669781006),(353,11585037196439035723821),(354,702593980617285660),(355,424),(356,916150893189923075179802419250),(357,1441182670238515217),(359,255045874448277913801855459360),(360,7464520992515243253019105022124060),(361,6752183903911110189082),(362,1414163272303001642),(363,13892665390),(364,16711606425),(365,481935743771099215),(370,124528251687765581783891993),(373,247606446115881701997610811420),(374,1360219032015683619),(375,33617214061125608301851925821657679114223879421976),(376,492748808054210104164257477494990757494818),(377,279804675123381625397363220514),(378,4243016879570600337430),(379,1751918947952836614),(380,3948067152569081389070),(381,11142297321521979711530),(384,11437373169107428827143),(386,114363102052491),(387,4243215057748501389391),(388,517972787932479526),(389,10537230382),(390,1117024658647875633),(391,63779392733266),(392,111230326070596805530878000),(393,203417369485362),(394,4026925088),(396,508963937799495697),(398,846825948758058984129268670486),(399,792726998207307791),(401,3758489632),(402,11142914363599129722894),(403,4464621021529240895520),(408,3892510736),(409,3948067152569081397327),(412,14942313110800872046621),(414,828762946549137542),(415,8855364976076176875535),(417,41375953782828998407182735672183504934),(418,13577510769919764783137),(419,1121523314499977369),(420,8486470661086043586694),(423,4169428079254035374094),(426,1035945567408742414),(427,1080943079433035808),(428,62126433763345),(429,4026990624),(430,1121528813870055600),(431,9150666051473898553478),(432,62126165450784),(433,1080943079164600352),(434,2332742054721878788405404268511246),(435,1035891693687857202),(436,8486204898674880069660),(437,1035945575932190859),(440,517963990832963606),(442,704545),(447,1035891140911906854),(448,126451555524666),(449,4026990640),(450,1116978479695863836),(451,1360112928807854094),(452,113813212414094),(453,1657386792527724592),(454,9150512885652033036366),(455,1360130521329647633),(456,30789479956497),(458,1080984870674071696),(459,12415631392),(461,103367400792108542871592982),(462,1504246261309063182),(463,8486430078657389608982),(464,13355924648407215857675),(465,118210788769938),(466,103371644007129451826987030),(467,4125794409231288888138392282597397246993645578),(470,70427603770432002836250670),(472,91268995694638),(473,503637012845616319352831089184252593659910),(474,111228887066873146314121263),(477,8486326515111373619247),(479,8486326530504804843567),(482,657603620183785518),(485,8486326515111373692975),(487,10268762158),(488,1117025214175485998),(489,12416524334),(493,80273945772048),(494,113809789468718),(495,828762946549137454),(496,1657386792259289136),(499,114363102445614),(501,3383355),(502,10067517486),(503,203417369329699),(504,8486466158035366625326),(508,576949579437753851419110195246),(509,1085494518152093742),(510,1040449723772100654),(511,828762948562632750),(513,8486331036855090610223),(514,75264524642109965081051183),(516,126456119320623),(517,10335903790),(518,1085468126852767790),(520,8597218666330316947502),(521,1540279456911474710),(522,10335952942),(523,96767426256942),(524,113811266027566),(525,13892796462),(526,91269868142638),(527,96768567328814),(528,100949475383917387656323089),(529,16711786649),(530,9186987487354778140704),(531,8486209423169792294958),(534,8855126286397183229998),(539,62126165327889),(540,85771571380257),(542,1441184319908610073),(544,75259875432023017860251675),(545,126457729179694),(554,136904768413877),(556,9187564032779745624237),(557,1558296054712647754),(560,1558295504352788506),(571,132505044336782),(572,100953791849970842697588750),(575,517946946456313882),(582,136351656902713),(585,227),(599,1441184320109936669),(614,13282196226605859799080),(621,1121528812863414441),(637,50031738830877),(638,1657386792527716369),(646,481918149437284378),(653,136903694622893),(668,100616455209095),(683,111829881547431942942285874),(684,12282282119),(690,1121530463204606105),(692,118761685926071),(695,136905372786893),(699,85772108693537),(700,927825094242844729),(701,85772107989025),(707,8486466158039661658246),(709,14315123789751604543522),(716,3547451),(718,1974479),(726,14794739135668052885538),(735,16175038609),(738,927827290380263451),(740,3547439),(741,118209782169742),(744,85772108251169),(748,3547447),(749,3449203),(753,1035908187906162790),(756,1121528813870317752),(758,3547457),(764,1080944184179867760),(766,702641815480746012),(772,3514703),(773,12323460986805389221902),(778,84122774093878),(780,3514711),(786,3514715),(788,1116972981198831736),(789,80273610948714),(796,3481959),(798,13577348635934461648913),(800,3416427),(802,3481963),(810,16711852216),(813,16174940336),(827,827016490278277024780626026510),(834,544997681010171936),(852,684627416971264024),(882,136351656132665),(886,80273610948666),(888,927821796849270862),(889,111829881506892948957519927),(892,80273610948698),(906,12282175630),(909,16711614617),(910,1080947483117223969),(930,1117010365533331514),(944,16174940209),(946,13651626560120932646962),(955,886440030015614491292758392911),(956,24832032869),(957,136347495292971),(958,8486466127797655748697),(962,131948911910955),(992,196819561537571),(993,12765628834200420999194),(994,69521130766659259036942470),(996,114363102494918),(998,126454307012669),(999,36574175471422334782791712),(1000,12282282131),(1007,9150634525731381903510),(1012,100615380738099),(1016,9150666051479267893455),(1020,1360149213027319846),(1021,1441214006924009504),(1023,1080949679992578107),(1026,11142315338119512449038),(1027,1396182408629731366),(1028,132506722082992),(1036,614090803558139188981421162630),(1039,134155184079025),(1042,3481935),(1045,86322065752122),(1051,66498742345067553988214924),(1056,13892821131),(1058,3481903),(1063,13624287371),(1064,12282110087),(1071,824241204979908742),(1074,995410428828713014),(1077,136905372663992),(1078,32438814482449),(1083,1035891143059628115),(1084,136349642866745),(1086,118209782104209),(1090,3481969),(1091,113812742193290),(1093,10537320595),(1102,55616786497414924738887814),(1104,9150512881256066572303),(1105,1657386792259280913),(1107,136349642858551),(1111,13577348635934797389872),(1112,13208332681418425950255),(1118,11585073225236054728730),(1122,112712559599764),(1123,132505916866767),(1125,131951059410991),(1129,8486470663288824971398),(1130,3449191),(1131,13893189777),(1144,13577452218726092701775),(1145,136903694032953),(1147,517946396431958042),(1153,111230030769542853118722102),(1155,10335953035),(1159,74962256217145972794523792),(1160,1441214007192444960),(1162,761945),(1163,66524144861216),(1165,16174882969),(1168,977398780709625990),(1171,11437499272096421175318),(1173,916145147618989501822013947920),(1174,12765628834750780792858),(1175,7505387856700126030729720984199195),(1186,8486322008206566809616),(1190,3506223),(1191,13208413754460270772294),(1192,12322933991431280402446),(1198,1802321),(1199,120956816359563),(1202,11806425144171730042905),(1207,91277847448039477437923375),(1211,10470252679),(1212,1228815),(1214,1704093),(1220,13893034119),(1223,188431),(1225,100616455241874),(1227,103371643597287042329468950),(1228,1261591),(1229,221207),(1231,12618036865563303231567),(1234,103375480398456633684475911),(1237,13318999609771288756258),(1245,14497276077),(1247,15503646855),(1249,12323366350190788861966),(1251,1121523315976560841),(1255,136903627743435),(1256,6774938895399978805198602399047727),(1257,103371644007116257754800150),(1260,114363102445713),(1263,963853891262038105),(1267,1035913683047768091),(1268,12618090910408166268998),(1271,85769021005883),(1272,14564319433),(1273,13208386729564038815782),(1281,12322906976431257542670),(1285,886401642377635721902182555727),(1287,927784408151613483),(1290,32438747373585),(1301,83568923975735),(1305,116010759012502),(1306,111829918476942290041921591),(1309,11437499272096421175334),(1316,8523413693231168536719),(1318,824243403734728790),(1323,84122774093914),(1326,62126366629905),(1327,824244503850336284),(1330,9150292205975515480184),(1331,74959009283906837427200087),(1332,1080981022584717456),(1338,856689267750810177992959418397),(1339,1116979029653635192),(1341,1103483076057677966),(1345,12282208403),(1347,9150666051479267508390),(1351,12282183833),(1370,103367622207080622914215958),(1371,101167351849095),(1372,136903225057464),(1373,109412029908202684592807978),(1411,10537279627),(1417,136905573728409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x56c37b8abb0ddd 0x43c02c847e8127 0x7d42cc81fb0bca 0x1ddc3b2405984ae) (w 0x16402d84070aae 0x2354143821f0126 0xa7c32082950bb6 0x13042b2405b84ae)) (q (w 0x2b425682a11456 0x1d942ab83a1065e 0xf64299803f002a 0xa1c24785310a5a) (w 0x190414a85db11aa 0xb6a01fc257053e 0x114c242887708c6 0xa9c16486bd002a))) (q (q (w 0x4443b6878b0542 0xa1c024805b007e 0x110c12b82950bb6 0x63406b403f8036) (w 0x43c40383a1124e 0xaec0e881850552 0x1ec412787710386 0x7ec2f2803f0f56)) (q (w 0xa5446a81f50bb2 0x6c12b829f0c82 0x4b40e2401b8886 0xfe1ba80230516) (w 0xa341bf403d807a 0xe7c3a1832f0aae 0x1263a6874f0e8e 0x182c33b83b91255)))) (q (q (q (w 0x1d94119807100f6 0x4dc01e804904ae 0x176c0af8609050e 0x6c1ba8023052a) (w 0x1ea41a7869c8037 0x96401040498ede 0x7a400c82930b5a 0x244415181a30ff2)) (q (w 0x4040c484c3098e 0xe04092874f0ea2 0xa1c37587490e9a 0x7d42e481fb0bca) (w 0x6c14a85db11aa 0x62415083428033 0x1ea40ef86bf0562 0x7ec2f282870f62))) (q (q (w 0x176c12b83130bb2 0x172414a801b0032 0x25943da854503ea 0x7ec2f287b10d0a) (w 0xbf451d40218036 0x95c0a8818912de 0x61c08f800080b7 0x24e10a87f902d2)) (q (w 0xb7c170805b0f56 0x754013815105da 0x6412b83130042 0x17642e481fb0bca) (w 0x6c14a85db03ea 0x14c4135830e8033 0x3843fc840f0526 0x62445884c701c6))))) (q (q (q (q (w 0x4943a78751004a 0xa1c3a4874d0702 0x176c46a81f50b92 0x2aa010c01b052a) (w 0x1ec43d480170552 0x17642e481fb0bca 0xa542ed81f50b32 0x641ba80210036)) (q (w 0x9c4cd82f4802f 0x5c055c1d5004b 0x6c00c83750042 0x1d442128212802f) (w 0xb8c0d586e28033 0x4441548059114e 0x4840ed401b894e 0x51c09180150712))) (q (q (w 0x124c4e380bd011a 0x2b638d80ce8043 0x1b0435988a30d0d 0x157458983ed0982) (w 0x28d4062853301aa 0x401080ad002a 0xa84153801b0caa 0x176c00c82570222)) (q (w 0x57c14a86530c32 0x5c253828703f6 0x11c07080048033 0x10ac5018413134a) (w 0x4bc2438485075e 0xf8c10d845b08c6 0xfc3a1874706e6 0x18241ba86eb0e9e)))) (q (q (q (w 0x160af86250c32 0x10e452b888b0df1 0x18a2010c37500de 0x266407280d90552) (w 0xe9a037c2570292 0x86c02880e109ce 0x57c31288f700ee 0xdd41f183ef0de6)) (q (w 0x2ba028c2950bb6 0x14408b899900de 0x7d42ec82870042 0x1104028406f84ae) (w 0x20403d806f0002 0x1412b8233010e 0x641ba8017094e 0x1de0ad82ec8033))) (q (q (w 0x1b941508423068d 0x7ec2f287510ff6 0xa1c3a889650d5e 0x640fd85e5002e) (w 0x1ec4116827a815b 0x179404e87b0815f 0x176c12b831303f6 0x7d42e48077052a)) (q (w 0x7ec2f28092813b 0x1dc14a85db0626 0x9c0ea81f50b92 0x95c0a882e105be) (w 0x1ac46589168127 0xb8c04986df0f72 0xa1c14b80af05ba 0xaf2057c1fb0bca)))))) (q (q (q (q (q (w 0x1ac3c783af067e 0xb8c36f897d0322 0x2740a8809305ba 0x5c25380af0a8a) (w 0x95c00c815f0c12 0xa14155406b815a 0x118c07e80df090a 0xf8c16d86910662)) (q (w 0xfc3a387430842 0x1824143874f0ea2 0xdd4011815f0c32 0x9ca01fc01900d6) (w 0xb7c17080e10302 0x11e02382f50ff2 0x176c3c683b300a1 0x2012028c375052a))) (q (q (w 0x7540138151008e 0xc4c2e4822d00a2 0x95c18082950bb6 0x11e1ba81f50bb2) (w 0x11c3d887850049 0x5c2538077007e 0x1ac00c81f50b92 0x13941ce4017805e)) (q (w 0xe3c27e80730772 0x5f4185842c8033 0xfe0668628804b 0xfa023c30b05ad) (w 0xe542138393068a 0xf3c239897d0616 0x1a740aa86dc807f 0x1a6c199869280a3)))) (q (q (q (w 0x1b4419986da80d7 0x1ae1ba806b02aa 0x243a049c13b090d 0x2760118577055a) (w 0x6fa056c84f00fd 0x9638e869f004a 0xf72056c0ad05ad 0x5ca057c08d083a)) (q (w 0x2f608c865b079a 0x46c1db83391259 0x1d0c1bb8747073a 0x78c0b7841900e2) (w 0x1abc06d82f7008a 0xbac2c58169017a 0x3541f68691046a 0xa3c1228259049a))) (q (q (w 0x8940f7841f02fe 0xd6c2ec86090c4a 0x7d40af8005122e 0x1d243758017003a) (w 0xa1c37287550e9e 0x5fc112841e800b 0x2f64038917008b 0x1ebc24780950365)) (q (w 0xb8405e87b50e16 0x176400e850500b2 0xa7c32088d503ea 0x95c14a85db0626) (w 0x1400d8017000a 0x11e401a80508037 0x1bc253848f0eca 0x20403d80210de6))))) (q (q (q (q (w 0x18242ed8071010e 0x57c14a82330bb2 0xdd4011825703ea 0x5c002801b04b6) (w 0xebc0494005805e 0x10e448d805100d6 0x5c14380ff01fa 0x8623985be8037)) (q (w 0xba01ac1d3005d 0x1a400a406f8156 0x1d34198869101a6 0x2512049c005050e) (w 0x99451d84730b7e 0x7d42ec8505050e 0xb7c017829f0c82 0xd6c1c88093095e))) (q (q (w 0x17640fd85e50552 0x245c114822703ea 0x16fa049c005002e 0x1a5a055c6910402) (w 0x23dc08f86d50042 0x5640c3820902d2 0x176412b8a3b0626 0xbc14a85db03ea)) (q (w 0x24c05584af05be 0x179411282270452 0x7ec48b839106b6 0x24e1548017000a) (w 0x2cc0bb84010279 0xb8c08b86e308e6 0x5c02c802705ba 0x1404987b50eaa)))) (q (q (q (w 0x6f43574027805e 0x11cc0fb85bf00b3 0x54c0aa83308127 0x12049c0930d9e) (w 0x5c0138093006a 0x1bc3da40358552 0x140138093006a 0x9341754005802e)) (q (w 0x69c14781a9004f 0x7bc20f828902fe 0xa1c1ad8323044a 0x5c3a486eb003a) (w 0x133201ac1f50bb2 0x27cc0d483531356 0xa240bf81a706fe 0xba41738225083e))) (q (q (w 0x74282835b0646 0x1d3c3a486eb0a8a 0xbc14a88d50e9a 0x1be1438017000a) (w 0xa3c0f78229004d 0x7d42ec835b0646 0x73c11382fa804f 0x9c17380888157)) (q (w 0xe0404a835b0646 0x1bac2a280170a0a 0x176c46a81890e92 0x7d42e480ab052a) (w 0x9e3a7874d000a 0x10140db81b906b9 0x252044c4cf0972 0x11419140ab8586))))))) (q (q (q (q (q (q (w 0x7d42ec801d1476 0xbc40554045802e 0x23540fa8599091e 0x95c189829f0c82) (w 0x2ae15282950bb6 0x22f205ec30b084d 0x1af405e87cd13ce 0x16642a285050156)) (q (w 0xa9c00b800503ea 0xbf40c740ab808a 0x38c0f582cf05ee 0x1afc09a81cd002a) (w 0x62402d82910e02 0x16642ec85c9050e 0x176c12b831303ea 0x16e15382a1052a))) (q (q (w 0x9e013806f0069 0x7dc18a82e90d9d 0x25419886af0462 0xe043a68027054e) (w 0x5c28286eb0e92 0xa542ed88d50a8a 0xd60228027800a 0xd6c34d80210f99)) (q (w 0x28ec01a82cb0312 0x17640fd85e5002e 0x21aa010c02703ea 0x7dc4f74035887e) (w 0x166408186bf062a 0x176c12b831303ea 0xa42022c2a7052a 0xfbc37e8309081e)))) (q (q (q (w 0x5402280ab02b2 0x176400b8287006a 0xa8414a85db03ea 0x1401382570042) (w 0x7c41718150802b 0xa9c00a805b0f52 0x5c01382570042 0x3a200ac02f000a)) (q (w 0x133c2b7817102f6 0x5c00e8287002a 0xb7440f4015800a 0x6c0cb841f08e6) (w 0x28ec0e9817f007a 0x14cc0fa85d9003a 0xdd4049825706ce 0x182a00ec015002e))) (q (q (w 0x1d94038897d075e 0x182401e82230036 0xa440bf81cb02be 0x45c2cc82d51332) (w 0x95c00e82ff08fe 0x8c14a85db0126 0x540fa85d9002e 0x6c10780648037)) (q (w 0xb5408b89990522 0x7418182ff08fe 0x17642cc809304ae 0x5c14381f50b92) (w 0x248200dc02f002a 0x12dc2ce8119033e 0xa1c24984b90112 0x6c26780150046))))) (q (q (q (q (w 0x1162002c017000a 0x25c32d4015809a 0x1ac21c401787aa 0x1a740ab86be8037) (w 0x1894497821a803b 0x190414a85db02be 0x652010c3e3053e 0xdac2054027810a)) (q (w 0x106a01ac02305ae 0x21e421b403d883a 0x1b52022c7510d22 0x146c013405b835a) (w 0xd2a013c17106fa 0xea4013831b139e 0x18c10e81e50756 0xc52013c0a30116))) (q (q (w 0xda417181ad061a 0x284022817f0652 0x3ec03480cf015e 0x9c0fa85ed008e) (w 0x196096805d011a 0xc5407383270ffd 0xf9c10d8371075e 0x89412983290002)) (q (w 0xf7420c804501aa 0xdb41b58061082a 0x19401d858707e2 0x18640458047025a) (w 0x234013815f0c4a 0x1f14443400180ba 0xd4000802e804f 0x1cec05682768003)))) (q (q (q (w 0x1ca401686cd05c6 0xf241d64035800a 0x89411c85630d1e 0x7c0b583150542) (w 0xb436682e30e76 0xd4002808d0e52 0x124c0934035805e 0x78403f8246808f)) (q (w 0x88c1d882210486 0x401a819d011a 0x674046803c806b 0x401a802b007b) (w 0xf1c0ed4001800a 0x1740028001003e 0x11541014035805e 0x18408980f907f2))) (q (q (w 0x22c2c38027006e 0x8dc42f40278002 0xea401881e506f6 0x10ec1e08389002a) (w 0x22c00080270476 0x14742b688c6802b 0x103418282690062 0x11dc1f3811506fa)) (q (w 0x23401a8001078e 0x28c00a800a804f 0x41cc808d004e 0x601a803d006a) (w 0x172c1df80bf0775 0x2940c5400b81f6 0xd84096848c802b 0x4002802b0e76)))))) (q (q (q (q (q (w 0x1ec415787a8804f 0x1dc0fd86530f32 0x402018c1f50b92 0xad4177403590f2) (w 0xb7416f82e10566 0x8b403383610132 0x1b0201bc1fb0ca6 0xd401b878f156a)) (q (w 0x18640a680d501d6 0x9c005803b02be 0x29dc0a5400b8002 0x1ee411680990dc6) (w 0x2e000800b0eaa 0x1d243a680150dd9 0x9b40f4880503ae 0x1dec1b183570062))) (q (q (w 0x20c19288cb03fa 0x1724005807100fa 0x9a005c00103ea 0x29a005c00b1312) (w 0x21e200ac07100fa 0xba018c14d01d6 0x3ac108400b8016 0xde42788d6806b)) (q (w 0x1c54078801d0c56 0x2a0c315401d829a 0x7403e808300a2 0xf6415857a803b) (w 0x29dc06484350135 0xdc52f405d8296 0xb8c079805d0aee 0x45c01e850d05fe)))) (q (q (q (w 0x53438a814b01e2 0x2c000801d06ea 0x2a0c3674037804e 0x5434886ed02aa) (w 0x7401b807d0106 0x9c00581f50b92 0x2e01389890002 0xad40d683910d11)) (q (w 0x1a8a00ac1fb0bca 0x2a013c77b070e 0xb7c027400b8b3a 0x7d403383610b92) (w 0xf1c3b04037845a 0xb8c033873b0132 0x14394802d0d9a 0x20c38a404f8002))) (q (q (w 0x1760be85f90d82 0x68c1b080710061 0xc60fa85c90ea2 0x10d40ea803700b9) (w 0xf0c1d5405d93be 0x1c5402e406182ba 0x1c4030832913d2 0xf8c1f780310346)) (q (w 0x17242ed81830ef2 0xa5401d817f0c32 0x1fc4543815f03ea 0x26fc2538001000a) (w 0x13c00584930332 0x41c15a81dc8063 0x27a435b404f8682 0x57c0fd861905ca))))) (q (q (q (q (w 0x115c19087c90652 0x10ac4f8804f0076 0xc41e3812d03b6 0x1e4a018c02f0016) (w 0xcec13886e309f6 0x1c4013404f878e 0xf1c02783ab13b2 0x7d401b85c90f72)) (q (w 0x1d543d2870b0ef6 0x129c00080050062 0x21041af40318016 0x15ea027c9891506) (w 0xac005804f025a 0x1b7a02ec0050062 0x740ea84fb0ff2 0x2a1c0bf818300ba))) (q (q (w 0x13c4c484930332 0x40fa85c90016 0x167400280310056 0x1b3417180668003) (w 0x14394873b005a 0xb8c16280368017 0x61178000803b 0xc60ce823d0ad1)) (q (w 0x26004819b0a71 0xd22027c0eb07d9 0x2dc07d8993033a 0x283c3a1405d8002) (w 0x20442f40618002 0x58a032c14f010e 0xf7c0cd80870572 0x18401b406b8bc6)))) (q (q (q (w 0x1da43778743000a 0x7b448140378002 0x1cfc1f584c30ca6 0x1ca439d801f0e6e) (w 0x1a22037c001000a 0x11419182610472 0x2a0c1508a8f019e 0xfb41a480c30182)) (q (w 0x1bc05b80fb11a6 0x11600081f50bda 0x1d0c3a6863d0d21 0x31a03ec0010eaa) (w 0x7cc1de8379066a 0xf84010894f04aa 0x123c05888af062a 0x1dbc3b38239041a))) (q (q (w 0xa7c00080050d26 0x7d42f68645110a 0xb1c31c84c30f82 0x8450588f08043) (w 0xb1c31c88850986 0x1fe4bc834e8043 0x401087750d46 0x2f435e402187da)) (q (w 0xc8c18a82b50f9a 0x843d7869b0472 0xb1c44283ed00fa 0x1d9c1c689d28043) (w 0xc743be89968107 0x3ac1298083065e 0xec3bc802101aa 0xa5430c85db008a)))))))) (q (q (q (q (q (q (q (w 0x86037800102be 0x532022c17d1325 0x1140cd81610102 0x17401d839b01aa) (w 0x1eac0af86190f1e 0x84022c17d0ee2 0xc52010c00100de 0x1a3a037c2390f9a)) (q (w 0xb8c18a823903da 0x1ca4016801f0d9a 0xe6c3784085800a 0x18c00740898df2) (w 0xec04480550086 0x35407b80f101f6 0xfb420a807b009e 0x28c000815f0c32))) (q (q (w 0x26ec008400f8042 0x28c21f805d046e 0x10ac47983228023 0x1a4418382391146) (w 0x194c00087430e8e 0x35403f404383f6 0xc2c04486f10026 0x9f41ac40139506)) (q (w 0x12ba031c0010d26 0x1a24171811d05a6 0x29ec2ae407f8d2e 0xc8c03884c10542) (w 0x1fc11c834f1146 0x18c0fd86530bca 0x297434b40898086 0x22406a839b0daa)))) (q (q (q (w 0x10c004801300c6 0x21400780110076 0x84000815f0c32 0xfb4037807e801f) (w 0x1cdc02e80fb1506 0x7d42f6874d000a 0xc541b782f28087 0x118421e842f0866)) (q (w 0x45c35e87cd0826 0x1054027825101aa 0x1d34002873707da 0x43b687950dfa) (w 0x189430c81f50bda 0xcac077406f82be 0x8e41dc81b50f52 0xec43b806f0d36))) (q (q (w 0x1bf43a685450086 0x3c3c580010eda 0x11439d400f8042 0x3e0008005001e) (w 0x2a0c185800902c9 0x3e007802e8043 0x1d143e740438016 0x1163aa874d10f2)) (q (w 0x19c1b082e30709 0x1ee2022c04500df 0x2c1c38a804504ce 0x10240b2887d00ea) (w 0x116007804310a2 0xe8c1a480331325 0xce00080fb01ea 0x25f41ca83b50325))))) (q (q (q (q (w 0xd84136800508e6 0xb1c42288cb110a 0x3c03382e10002 0x18c21086d480ff) (w 0x1fc34487cd05a2 0xb8c019803b13a2 0xd84442882500fa 0x3c00082c700ce)) (q (w 0xcfc103407d8086 0x1f4042c75100ff 0x3c00080451196 0x5e432a81ae808b) (w 0x27a03ec3610542 0x89410580551386 0xc5427d890700ea 0x1e3c02586df0bf2))) (q (q (w 0x1f43a887710f56 0x2144204887d0076 0x2094021800f04a2 0x10e0008045058e) (w 0x762025c4a90631 0x228c03989510952 0x43a1874d0d22 0x20dc141855c80ab)) (q (w 0x72426088c50726 0x29a455c80dd0246 0x2260e0871b075e 0x25440ec804b0f99) (w 0x224344806300e6 0x232c442805505c6 0xd5c16e83630542 0x10c1638845104a)))) (q (q (q (w 0x214000800f008a 0x3c00080431196 0x105420b8614801f 0x9dc112848d07da) (w 0x1b34171831506b6 0x14394873b005a 0x10c023800e8087 0x124c01880ba8087)) (q (w 0x3c0ce80010006 0x2e420b83c48007 0xfb420a807b00f2 0xc5411282390d1e) (w 0x1cec01686cd05c6 0xb600780050e52 0x1741e281671491 0x15640008a830616))) (q (q (w 0xc0214031833a 0x2e0058003805a 0x2a3c38a8057038d 0x14c239813e805b) (w 0x2a0c0d080c900ae 0xa84016887900de 0x3c033836105ba 0x1b02016c0030016)) (q (w 0x1d436f8715035a 0x232c03f4043960e 0x11e3a88001008b 0x11c42880430bf1) (w 0x5f43a881fb0bca 0x2c001802d0f72 0x7e400e80668017 0x761638885045a)))))) (q (q (q (q (q (w 0x6634880190e9d 0x1f40448037003a 0x19c1b082dd0542 0x129c002822d00ee) (w 0x22144a68609001e 0xc00582c7108a 0x1e1427d400f8002 0x11c12886df0f1e)) (q (w 0xc005800f0ea2 0x400c87428007 0x10ac4cb80828017 0x1864007c37503da) (w 0x354027800102be 0x14001802b07da 0x51401e4019805e 0x3541d781490622))) (q (q (w 0x3f401c800f090e 0x7d4002802b10a2 0x57c30c82c7110a 0x6411680030002) (w 0xa44ae400f805e 0x27401f80510036 0xc00082c7110a 0x12200cc00f005e)) (q (w 0x3ac38a814500e2 0x2114412800b013a 0xdd416381f5110a 0xc00080050056) (w 0x2e00780191196 0x3e5418b0702c9 0x124c011881903d9 0xac005800110a2)))) (q (q (q (w 0x19200cc0050006 0x843e8857701d6 0x26fc047401b833a 0x4547871500ae) (w 0x14015800b0036 0x272005c0190006 0x2c00c80030002 0x1c540a986c08017)) (q (w 0x17e400780750dbe 0x9200cc17d10a2 0x2c3a88019008a 0x14001802b0002) (w 0xdc448a82048017 0x241c0a6811701aa 0x11240d7401980ea 0x6e00581ed02f2))) (q (q (w 0xcf407b8ab70299 0x7241c982810252 0x2a0c16c8ab907ae 0x1aa00ec1c114d2) (w 0xdd4000830b0026 0x4e002802b1506 0xb7446280390729 0x34415088cb042e)) (q (w 0xb64541801d0572 0x70453480050056 0xc0fd85e50036 0x4a012c0010016) (w 0xac00d80250012 0xc0af8619000a 0xb6438e802f0016 0x14001802b0016))))) (q (q (q (q (w 0xe406540138036 0xe2c278838305ba 0xc446583eb0ca6 0xebc16c80590e3a) (w 0x6c00e82a10382 0xc002802b0016 0x15dc01780130002 0xac005801b05b2)) (q (w 0xc52001c0050006 0x2e171835b04be 0x17a009c809047d 0xc26780050532) (w 0x92c27f82628037 0x11542b7817109b6 0x78c111401d899e 0x1e003819b010e))) (q (q (w 0x1d3c36e81ad0d7d 0x1a7450a86dc804b 0x1a4c50a86d08053 0x12bc3f482d4805b) (w 0xb41c7868905c6 0x7ec2f2802903aa 0x40fa85990b92 0x445080268063)) (q (w 0x1acc0548692804f 0x171413e81fe806f 0x3a01ec00100c2 0xf8c16d400f90a2) (w 0x1a407e803b004a 0xfe00185bf08c6 0x10e00087430e8e 0xf409c803f00b5)))) (q (q (q (w 0xf5400b800101fa 0xc0fd85e50086 0xf54244801f001e 0xea01fc0050006) (w 0x1e4c073825d00d2 0x1894007803f0eaa 0x122400f846302be 0xc2df800507aa)) (q (w 0x12144328488801f 0xc2828005003e 0x178c5338306807f 0xc2c01d86f90de2) (w 0x7dc0ba8a830012 0x1212021c0030002 0x196c0b6844b0216 0x2272022c0eb1236))) (q (q (w 0x90405a83230542 0x204022812b044a 0x3ac5478715079e 0x8c40dd40478006) (w 0x1d341c08323044a 0x18e4001869110f2 0x148a024c2c70c8a 0xf4c0b682190fbe)) (q (w 0xfa451980c1149a 0x174469800d0186 0xc000840701f6 0x42bc8108801b) (w 0x1b5421a83068097 0xd6c25787cd0d4a 0x13e02581fb0bca 0xad40998a750d6d))))))) (q (q (q (q (q (q (w 0x124006803b009e 0x179401283d1000e 0x189400780470096 0x10c00181fb02be) (w 0x9d41664007807e 0xfec26980fb07fa 0x1c01080470532 0x1e01f800f0006)) (q (w 0x5041b283b70671 0x6c418f81690f6a 0x12bc0e581e7044a 0x166413784fb10da) (w 0x7d407386e30bca 0xfc3d7804303f6 0x1dd438587a50eaa 0x1c35187930002))) (q (q (w 0x2c371400d801e 0x1c3aa800d0042 0x21e41654007807e 0x263c4cb400b8d22) (w 0x2cc1d7842b06aa 0x40fb803712fa 0x57c30c800f0006 0x1c01f80330076)) (q (w 0x1d3c03982f8801b 0x1d0c34887470e9a 0xe3c34340218002 0x5401881d501d6) (w 0x34010802d0052 0x3c00080330076 0x7d42e4803f000e 0x5dc200895e801b)))) (q (q (q (w 0x59423980158166 0x344df80031506 0x8ac01a400d807e 0x1d0c348800b00e6) (w 0x13ec344400b8002 0x7d42e4838f0d2e 0x840ea80288043 0x1794006800b005a)) (q (w 0x3c00081fb03ea 0x9a005c03f000e 0x2c00781f50b92 0x55c3544007800e) (w 0xc2c1e283db03ee 0xac00480031506 0xadc086400b800a 0x4ac0368041016a))) (q (q (w 0x114040804d0482 0x3ac547891b0e2a 0x2400580170aee 0x14003802b0006) (w 0x265c197877c8013 0x532005c08304a6 0x186400580d50796 0x2a0c0118375129a)) (q (w 0xac00181f70002 0x2e0048005000e 0xc0fb80390029 0x2a0c00589bf02ca) (w 0x2e00280070056 0x55c351885114c9 0x2a0c0fb800b0d8a 0x14003802b0006))))) (q (q (q (q (w 0x15c07e808e8017 0xac0008a8f0e2a 0x260048005000e 0x15dc00180390b7d) (w 0x2600580070012 0xac07b89770291 0x2c004800d800a 0xe6c35e4007800e)) (q (w 0x3b2004c6b30d6e 0xa005c15f0c32 0x1cc2007c00704fe 0x158c20881cb09f6) (w 0xc541ad82250542 0x7c366801b05c6 0x5600287290056 0x86003800f05b2))) (q (q (w 0x1c00780110029 0x13044f9876e8023 0x8941ff801302fe 0x9f408483150542) (w 0x5400087430eda 0xb1c31c8003001e 0x4140484013800e 0x1abc3a78307065e)) (q (w 0x1a443a3874d074a 0x8e0af86190002 0x12bc012c1b30db9 0xb1c32281fb0bca) (w 0xd9c293899e804f 0x5fc124842b0966 0xa8414e829b10d6 0x1514282832f004e)))) (q (q (q (w 0x18e40a1815f0c32 0x1f0c3d44027858e 0x9c3c589e710ee 0x5400183ed0046) (w 0x189401d8021001e 0x176c3bc801302be 0x560088007052a 0x3544cb842b0231)) (q (w 0x57c30c8013002a 0x46008803b0006 0xc00880170aed 0x1c00d8021001e) (w 0x100c13c81a48023 0x4e00184db0abe 0x12bc36b80250db5 0xb1c32281fb0bca))) (q (q (w 0x401e8742802b 0x16fc0188022802f 0x114c005813b01aa 0xcc01d842b089e) (w 0x40018017007e 0x2e003800f0022 0xa8415f80150045 0x50c005801303da)) (q (w 0x15140018505002e 0xcc01d82c70c72 0x1c0078011007e 0x54c00c85fc8017) (w 0x35400485770ba2 0x340af83bb0c32 0x2c1ba82d90812 0x3c0038001007e)))))) (q (q (w 0xe5c2f440018022 0x1ca400f86cd05c6 0xa004c003000a 0x3c0008009003a) (w 0x740154009800e 0x1400380010012 0x2f0006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h55 h59 h61 h79 h80 h95 h96 h97 h112 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2395449 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1119 82),(R u98 Z2158 98),Z3680⟩,⟨(R u79 Z340 79),(R u82 Z1331 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3884⟩,⟨Z565,(R u32 Z1620 32),Z2795,(R Z4007 u117 117)⟩,⟨Z922,(R u34 Z1906 34),(R u63 (R u32 Z3271 32) 63),Z4120⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3737⟩,⟨(R Z404 u80 80),Z1394,(R u98 (R u82 Z2583 82) 98),(R Z3915 u121 121)⟩,⟨Z638,(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),(R Z4029 u117 117)⟩,⟨Z963,(R Z1984 u55 55),Z3441,(R Z4147 u121 121)⟩⟩,⟨⟨(R Z190 u66 66),Z1215,(R u112 Z2256 112),Z3803⟩,⟨(R u65 Z450 65),Z1436,Z2647,Z3936⟩,⟨(R Z723 u80 80),Z1789,(R u126 Z3004 126),(R Z4051 u93 93)⟩,⟨(R u82 Z1009 82),Z2040,Z3538,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1264,(R Z2302 u61 61),Z3840⟩,⟨Z528,(R u32 Z1502 32),Z2699,(R Z3958 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),(R Z3121 u123 123),(R Z4097 u121 121)⟩,⟨Z1052,Z2074,Z3602,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1130,Z2172,Z3686⟩,⟨(R u79 Z344 79),Z1343,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3896⟩,⟨Z590,(R u32 Z1628 32),Z2872,(R Z4012 u121 121)⟩,⟨Z935,(R u98 Z1932 98),Z3319,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1187 32),(R (R Z2222 u111 111) u123 123),Z3756⟩,⟨(R u1 Z417 1),(R u32 Z1401 32),Z2604,Z3921⟩,⟨(R u79 Z646 79),Z1746,Z2922,(R Z4034 u93 93)⟩,⟨Z970,(R (R Z2008 u111 111) u119 119),Z3488,(R Z4153 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),Z1235,(R u112 Z2261 112),Z3809⟩,⟨Z471,(R Z1443 u96 96),Z2656,Z3942⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1795 u97 97),Z3091,(R Z4057 u93 93)⟩,⟨Z1021,(R u112 Z2046 112),Z3543,Z1021⟩⟩,⟨⟨Z282,(R u18 Z1296 18),(R (R Z2355 u48 48) u62 62),Z3849⟩,⟨(R u79 Z543 79),(R u32 Z1514 32),(R (R Z2721 u55 55) u61 61),Z3984⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R u126 (R u125 Z3209 125) 126),Z4106⟩,⟨(R u18 Z1081 18),Z2094,Z3617,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1151 u55 55),(R Z2191 u59 59),Z3706⟩,⟨Z362,(R Z1364 u59 59),Z2511,(R Z3902 u93 93)⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1663 1) 34),(R Z2883 u55 55),(R Z4018 u93 93)⟩,⟨Z940,(R u98 Z1943 98),Z3328,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1196 32),Z2231,Z3774⟩,⟨(R u1 Z424 1),(R u32 Z1411 32),(R (R Z2619 u55 55) u59 59),Z3926⟩,⟨Z692,Z1764,(R (R Z2938 u59 59) u61 61),(R Z4040 u109 109)⟩,⟨(R u18 Z981 18),Z2014,Z3495,(R Z4158 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1242,(R u112 Z2267 112),Z3823⟩,⟨(R Z509 u66 66),Z1455,Z2679,Z3949⟩,⟨Z788,(R u34 Z1801 34),(R Z3096 u59 59),(R Z4061 u93 93)⟩,⟨Z1032,(R u112 Z2054 112),Z3572,Z1032⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R u112 Z2370 112),Z3861⟩,⟨(R u79 Z550 79),(R (R Z1547 u93 93) u96 96),Z2753,Z3994⟩,⟨(R u82 Z906 82),Z1860,(R u126 (R u125 Z3213 125) 126),Z4110⟩,⟨(R u18 Z1089 18),Z2117,Z3632,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1161,Z2198,Z3722⟩,⟨Z395,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨Z625,(R u34 (R Z1729 u2 2) 34),Z2901,(R Z4024 u109 109)⟩,⟨Z952,Z1958,Z3339,(R Z4143 u117 117)⟩⟩,⟨⟨Z159,(R u32 Z1202 32),(R u112 Z2250 112),Z3789⟩,⟨(R u65 Z443 65),Z1424,(R (R Z2642 u119 119) u123 123),Z3932⟩,⟨Z706,Z1777,Z2975,(R Z4045 u117 117)⟩,⟨(R u82 Z998 82),Z2021,Z3517,Z4163⟩⟩,⟨⟨(R u65 Z232 65),Z1251,Z2289,Z3832⟩,⟨Z516,(R Z1471 u61 61),Z2690,Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z3117,(R Z4083 u109 109)⟩,⟨Z1043,Z2064,Z3579,Z1043⟩⟩,⟨⟨Z332,(R u82 Z1323 82),(R u63 Z2394 63),Z3880⟩,⟨(R u79 Z556 79),(R u63 Z1568 63),(R Z2778 u62 62),(R Z3998 u109 109)⟩,⟨(R u82 Z912 82),Z1872,(R u63 Z3236 63),Z4116⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3639,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1120 82),(R u98 Z2160 98),Z3682⟩,⟨(R u79 Z341 79),(R u82 Z1334 82),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3885⟩,⟨Z568,(R u32 Z1623 32),(R Z2802 u117 117),(R Z4008 u117 117)⟩,⟨Z924,(R u34 Z1911 34),(R u63 (R u32 Z3273 32) 63),(R Z4121 u121 121)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1181 u95 95) u119 119),(R Z2218 u111 111),Z3738⟩,⟨(R Z405 u80 80),(R u32 Z1395 32),(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨(R Z639 u15 15),(R u98 Z1740 98),(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨Z964,Z1991,Z3445,(R Z4148 u121 121)⟩⟩,⟨⟨(R Z191 u66 66),Z1218,Z2257,Z3805⟩,⟨(R u65 Z452 65),Z1440,Z2652,(R Z3937 u121 121)⟩,⟨(R u79 Z761 79),Z1790,(R Z3015 u121 121),(R Z4053 u93 93)⟩,⟨(R u82 Z1010 82),(R u112 Z2042 112),Z3539,(R u82 Z1010 82)⟩⟩,⟨⟨Z249,(R (R Z1286 u93 93) u121 121),Z2329,Z3842⟩,⟨Z532,(R u32 Z1503 32),Z2707,Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),(R (R Z3122 u123 123) u128 128),Z4099⟩,⟨(R (R Z1074 u93 93) u117 117),Z2076,Z3613,(R (R Z1074 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1132,Z2174,Z3688⟩,⟨Z345,Z1349,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3899⟩,⟨Z595,(R u32 Z1629 32),Z2875,Z4013⟩,⟨Z936,(R u98 Z1936 98),Z3321,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1190 32),Z2223,Z3763⟩,⟨(R u1 Z420 1),Z1404,Z2610,Z3922⟩,⟨(R (R Z669 u93 93) u109 109),Z1751,(R (R Z2933 u59 59) u61 61),Z4036⟩,⟨(R u18 Z971 18),(R (R Z2009 u111 111) u119 119),Z3489,Z4154⟩⟩,⟨⟨(R u1 Z207 1),Z1236,(R u112 Z2262 112),Z3810⟩,⟨Z472,(R Z1445 u96 96),Z2671,Z3943⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1796 u97 97),(R Z3092 u59 59),(R Z4058 u93 93)⟩,⟨Z1023,Z2047,Z3553,Z1023⟩⟩,⟨⟨Z287,(R u18 Z1297 18),(R u126 (R u112 Z2367 112) 126),Z3854⟩,⟨(R u79 Z544 79),(R Z1525 u62 62),(R (R Z2722 u55 55) u61 61),(R Z3985 u93 93)⟩,⟨(R u82 Z901 82),Z1850,(R u126 (R u125 Z3210 125) 126),Z4107⟩,⟨(R u18 Z1082 18),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3618,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1153 u55 55),(R Z2193 u59 59),Z3718⟩,⟨Z363,(R Z1366 u59 59),Z2512,Z3906⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1666 1) 34),(R Z2884 u55 55),Z4020⟩,⟨Z941,(R u98 Z1944 98),Z3333,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1197 32),Z2232,Z3784⟩,⟨(R u65 Z434 65),(R u32 Z1412 32),(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨Z694,Z1765,Z2965,Z4042⟩,⟨(R u18 Z983 18),Z2015,Z3496,(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z221 65),Z1245,(R u112 Z2268 112),Z3826⟩,⟨(R Z510 u66 66),Z1464,Z2680,Z3950⟩,⟨(R u32 Z789 32),(R u34 Z1802 34),Z3111,(R (R Z4062 u93 93) u121 121)⟩,⟨Z1037,(R u112 Z2055 112),Z3575,Z1037⟩⟩,⟨⟨Z310,Z1311,(R u126 (R u112 Z2371 112) 126),Z3866⟩,⟨(R u79 Z551 79),(R u63 (R u32 Z1557 32) 63),Z2756,Z3995⟩,⟨(R u82 Z907 82),Z1866,(R u126 Z3220 126),(R Z4111 u121 121)⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),Z3633,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),Z2200,Z3724⟩,⟨(R Z400 u80 80),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨Z627,(R u98 Z1735 98),Z2904,Z4026⟩,⟨Z960,(R Z1979 u55 55),Z3341,(R Z4144 u117 117)⟩⟩,⟨⟨Z173,Z1211,Z2252,Z3791⟩,⟨(R u65 Z446 65),Z1428,(R Z2644 u123 123),Z3933⟩,⟨(R Z719 u80 80),Z1778,Z2981,Z4046⟩,⟨(R u82 Z1000 82),Z2027,Z3521,(R Z4165 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),Z1254,(R Z2297 u61 61),Z3833⟩,⟨Z520,(R Z1473 u61 61),Z2691,Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),Z4091⟩,⟨Z1044,Z2065,Z3589,Z1044⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1325 82),(R u63 Z2396 63),Z3881⟩,⟨(R u79 Z557 79),(R u63 Z1571 63),(R Z2779 u62 62),Z4004⟩,⟨(R u82 Z914 82),Z1882,(R u63 Z3246 63),Z4117⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3641,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),(R u98 Z2161 98),Z3683⟩,⟨Z342,Z1337,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3886⟩,⟨Z575,(R u32 Z1626 32),Z2859,Z4009⟩,⟨Z926,(R u34 Z1917 34),Z3317,Z4122⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R (R Z2219 u111 111) u123 123),Z3739⟩,⟨Z406,(R u32 Z1399 32),(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨(R Z640 u15 15),(R u98 Z1742 98),(R Z2911 u128 128),(R Z4031 u121 121)⟩,⟨Z966,(R (R Z2005 u111 111) u119 119),Z3451,Z4149⟩⟩,⟨⟨Z194,(R Z1229 u96 96),Z2258,Z3806⟩,⟨Z460,(R Z1441 u96 96),Z2653,Z3938⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1791,Z3071,(R Z4054 u93 93)⟩,⟨(R u82 Z1011 82),Z2043,Z3540,(R u82 Z1011 82)⟩⟩,⟨⟨Z261,Z1288,Z2336,Z3847⟩,⟨(R u79 Z539 79),Z1506,Z2710,Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),(R Z3123 u128 128),Z4103⟩,⟨Z1076,Z2083,Z3614,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1135,Z2179,Z3697⟩,⟨(R u79 Z346 79),Z1355,Z2488,Z3900⟩,⟨(R Z612 u80 80),(R u32 Z1630 32),(R Z2880 u55 55),Z4014⟩,⟨Z937,(R u98 Z1937 98),Z3325,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1191 32),Z2226,Z3765⟩,⟨(R u1 Z421 1),(R u32 Z1406 32),(R (R Z2615 u55 55) u59 59),Z3923⟩,⟨Z671,Z1752,(R (R Z2934 u59 59) u61 61),Z4038⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),Z3491,(R Z4155 u121 121)⟩⟩,⟨⟨(R u1 Z211 1),Z1239,Z2265,Z3813⟩,⟨Z486,(R Z1446 u96 96),Z2673,Z3944⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1799,(R Z3093 u59 59),(R Z4059 u93 93)⟩,⟨Z1025,(R u112 Z2051 112),Z3561,Z1025⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1299 18),(R u112 Z2368 112),Z3858⟩,⟨(R u79 Z545 79),(R u126 Z1545 126),(R (R Z2724 u55 55) u61 61),(R Z3986 u93 93)⟩,⟨(R u82 Z902 82),Z1852,(R u126 (R u125 Z3211 125) 126),Z4108⟩,⟨(R u18 Z1083 18),(R (R Z2112 u97 97) u109 109),Z3619,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1154 u55 55),(R Z2195 u59 59),Z3719⟩,⟨Z383,(R Z1367 u59 59),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3907⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1668 1) 34),Z2897,Z4022⟩,⟨Z948,(R u98 Z1948 98),Z3335,Z4141⟩⟩,⟨⟨Z146,(R u32 Z1199 32),Z2233,Z3786⟩,⟨(R u65 Z437 65),(R u32 Z1413 32),Z2630,Z3929⟩,⟨Z695,Z1766,Z2968,Z4043⟩,⟨(R u18 Z985 18),Z2017,Z3498,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1247,Z2269,Z3829⟩,⟨Z512,(R Z1469 u61 61),Z2681,(R Z3951 u109 109)⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),Z3112,(R Z4063 u93 93)⟩,⟨Z1038,(R u112 Z2057 112),Z3577,Z1038⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1316 82),(R u126 Z2374 126),Z3868⟩,⟨Z554,(R u63 (R u32 Z1560 32) 63),Z2757,Z3996⟩,⟨(R u82 Z909 82),Z1867,(R (R u126 Z3229 126) u128 128),Z4112⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3635,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1177 u95 95) u119 119),Z2205,Z3725⟩,⟨(R Z401 u80 80),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3913 u117 117)⟩,⟨Z628,(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z4027⟩,⟨Z961,(R Z1982 u55 55),Z3434,Z4145⟩⟩,⟨⟨Z187,Z1212,(R u112 Z2254 112),Z3795⟩,⟨(R u65 Z447 65),Z1429,(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨(R Z720 u80 80),Z1779,(R Z2991 u62 62),(R Z4047 u121 121)⟩,⟨(R u82 Z1007 82),Z2030,Z3524,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1256,(R Z2299 u61 61),Z3835⟩,⟨Z521,Z1500,Z2696,(R Z3956 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R (R Z3119 u123 123) u128 128),(R Z4093 u117 117)⟩,⟨Z1046,Z2067,Z3591,Z1046⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1328 82),(R u63 Z2399 63),Z3882⟩,⟨Z558,(R u32 Z1617 32),(R u126 Z2793 126),Z4005⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4118⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3642,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,Z2170,Z3684⟩,⟨(R u79 Z343 79),Z1341,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3895⟩,⟨Z588,(R u32 Z1627 32),Z2871,Z4010⟩,⟨Z934,(R u34 Z1922 34),Z3318,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1184 32),(R (R Z2221 u111 111) u123 123),Z3745⟩,⟨(R u1 Z414 1),(R u32 Z1400 32),Z2594,Z3920⟩,⟨(R u79 Z645 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2920,Z4032⟩,⟨Z967,(R Z2006 u111 111),Z3458,Z4150⟩⟩,⟨⟨(R u1 Z205 1),(R Z1234 u96 96),Z2259,Z3808⟩,⟨Z469,(R Z1442 u96 96),Z2654,Z3941⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z1794 u97 97),Z3085,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u82 Z1012 82),(R u112 Z2045 112),Z3542,(R u82 Z1012 82)⟩⟩,⟨⟨Z275,(R u18 Z1290 18),Z2338,Z3848⟩,⟨Z541,(R u32 Z1512 32),Z2719,Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),(R u126 (R u125 Z3208 125) 126),(R Z4104 u109 109)⟩,⟨(R u18 Z1077 18),Z2086,Z3616,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1141,Z2185,Z3703⟩,⟨Z349,(R Z1363 u59 59),Z2499,Z3901⟩,⟨(R Z613 u80 80),(R u32 Z1631 32),(R Z2881 u55 55),Z4017⟩,⟨Z938,(R u98 Z1942 98),Z3327,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1192,Z2227,Z3773⟩,⟨(R u1 Z423 1),(R u32 Z1407 32),(R (R Z2616 u55 55) u59 59),(R Z3924 u93 93)⟩,⟨Z675,Z1763,(R (R Z2935 u59 59) u61 61),Z4039⟩,⟨(R u18 Z974 18),Z2011,Z3493,Z4156⟩⟩,⟨⟨(R u1 Z212 1),Z1241,(R u112 Z2266 112),Z3817⟩,⟨Z497,Z1452,Z2678,(R Z3945 u93 93)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1800 34),(R Z3094 u59 59),(R (R Z4060 u93 93) u117 117)⟩,⟨Z1027,(R u112 Z2052 112),Z3564,Z1027⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1303 18),(R u126 (R u112 Z2369 112) 126),Z3860⟩,⟨Z548,(R u126 Z1546 126),(R (R Z2726 u55 55) u61 61),Z3993⟩,⟨(R u82 Z903 82),Z1854,(R u126 (R u125 Z3212 125) 126),(R Z4109 u117 117)⟩,⟨(R u18 Z1087 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3620,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1155 u55 55),(R Z2196 u59 59),Z3721⟩,⟨Z386,Z1375,(R u34 (R u18 Z2551 18) 34),(R Z3908 u109 109)⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z2898,Z4023⟩,⟨Z950,(R u98 Z1949 98),Z3337,Z4142⟩⟩,⟨⟨Z158,(R u32 Z1200 32),(R Z2249 u48 48),Z3787⟩,⟨(R u65 Z441 65),Z1423,(R (R Z2641 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨Z704,Z1768,Z2969,Z4044⟩,⟨(R u82 Z997 82),Z2018,Z3500,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z231 65),Z1248,Z2273,Z3830⟩,⟨Z515,(R Z1470 u61 61),Z2682,Z3953⟩,⟨(R u32 Z794 32),(R u98 Z1826 98),Z3113,Z4081⟩,⟨Z1039,Z2060,Z3578,Z1039⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1319 82),(R u126 Z2375 126),Z3875⟩,⟨(R u79 Z555 79),(R u63 (R u32 Z1562 32) 63),Z2769,(R Z3997 u109 109)⟩,⟨(R u82 Z910 82),Z1868,(R u63 Z3235 63),(R Z4114 u109 109)⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3637,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),Z2211,Z3735⟩,⟨(R Z403 u80 80),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z637,(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z4028⟩,⟨Z962,(R Z1983 u55 55),Z3437,Z4146⟩⟩,⟨⟨(R Z188 u66 66),Z1214,(R u112 Z2255 112),Z3800⟩,⟨(R u65 Z449 65),Z1430,(R (R Z2646 u119 119) u123 123),(R Z3935 u117 117)⟩,⟨(R Z721 u80 80),Z1780,(R u126 Z3003 126),Z4048⟩,⟨(R u82 Z1008 82),(R u112 Z2039 112),Z3536,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1259,(R Z2300 u61 61),Z3837⟩,⟨Z522,(R u32 Z1501 32),Z2697,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),Z4095⟩,⟨Z1048,Z2070,Z3596,Z1048⟩⟩,⟨⟨Z336,(R u82 Z1329 82),(R u112 Z2472 112),Z3883⟩,⟨Z562,(R u32 Z1618 32),(R u126 Z2794 126),Z4006⟩,⟨Z917,Z1905,(R u63 Z3269 63),(R Z4119 u117 117)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3644,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
