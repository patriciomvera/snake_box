import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2209581 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123155772080156) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 63227757764691) (lf 2039929)) (node (node (lf 112710479093899) (lf 15704342586) (lf 112710479093899) (lf 112710479093899)) (lf 16174686381) (lf 1794139) (lf 3522845)) (node (lf 954862087519248530) (lf 33539064422427) (lf 127558852821190) (lf 3490127)) (node (lf 103914386137229) (lf 15638077641) (lf 1135037413930401964) (lf 3309941))) (node (node (node (lf 79187223900077411688054791) (lf 14362632278) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637749897) (lf 133605092909203) (lf 70926889558125)) (node (node (lf 3154239495) (lf 126458199326806) (lf 3154239495) (lf 3154239495)) (lf 92487031319405306755432466) (lf 14698586269) (lf 3244331)) (node (lf 118207768879251) (lf 12685058205) (lf 132506789404873) (lf 3490139)) (node (lf 2214830105) (lf 128656552321162) (lf 132507057856689) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 16912769148) (lf 92919001325703) (lf 92919001325703)) (lf 3020251149) (lf 48934106587207) (lf 8658067569)) (node (node (lf 114910844559501) (lf 128657893703776) (lf 114910844559501) (lf 114910844559501)) (lf 12148170901) (lf 1135030265628426396) (lf 3473719)) (node (lf 720660063086346376) (lf 103366442483872) (lf 1630362445917470794) (lf 3424615)) (node (lf 15100813465) (lf 5436399631) (lf 134706483716275) (lf 9664503824))) (node (node (node (lf 80396297311661228071944203) (lf 14362001462) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189349391) (lf 48934106603545) (lf 3482023)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 128658297348258) (lf 3178821)) (node (lf 6107127819) (lf 56630687883271) (lf 59930564993069) (lf 3342701)) (node (lf 1482915) (lf 62128917192781) (lf 112434528969722038816768052) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 50033618214931) (lf 66528305946681)) (node (node (lf 918828891648401546) (lf 16912449594) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174686353) (lf 190221619118106) (lf 3473695)) (node (lf 1677910023) (lf 1414163272302936090) (lf 127008761233574) (lf 3293523)) (node (lf 6936696433977169445004) (lf 1663051) (lf 62129722695729) (lf 3408249))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 1744981) (lf 1711438235534524524)) (node (node (lf 9597698182) (lf 136353804124246) (lf 9597698182) (lf 9597698182)) (lf 1089970077883973778) (lf 16980386005) (lf 3408175)) (node (lf 1253401) (lf 16980091037) (lf 128108608430249) (lf 3408225)) (node (lf 6509830169) (lf 7315529805) (lf 132506990739632) (lf 3277185))) (node (node (node (lf 110512261177481) (lf 14362001454) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 1540279456911474710) (lf 8657969249)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443187381) (lf 1585320401054597152) (lf 3309881)) (node (lf 828750302635262088) (lf 811075) (lf 130307900137643) (lf 3178857)) (node (lf 352291) (lf 183623811121166) (lf 134156727894194) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 15435874358) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 66526426882121) (lf 3424519)) (node (node (lf 14161207443) (lf 133057014022256) (lf 14161207443) (lf 14161207443)) (lf 31339772715033) (lf 860261) (lf 3293509)) (node (lf 120407060603027) (lf 127008023044231) (lf 110016824868412175078228012) (lf 3441009)) (node (lf 98967590600866) (lf 123709085556881) (lf 136905641320661) (lf 131951596797976)))) (node (node (node (node (lf 89070240874630) (lf 376867) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 102158438002440724053245970) (lf 13872528070709319761976)) (node (node (lf 3154255887) (lf 15704342595) (lf 3154255887) (lf 3154255887)) (lf 63225610018867) (lf 14698504347) (lf 3195173)) (node (lf 3691175955) (lf 68723570860085) (lf 62129454243881) (lf 3473751)) (node (lf 1812127759) (lf 7181393995) (lf 70926084153393) (lf 3219847))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 5973385237) (lf 1711436585663037500)) (node (node (lf 82208726765350394861289480) (lf 126458467762266) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4094074931) (lf 16980385949) (lf 3522863)) (node (lf 84628054144109948558278664) (lf 1548465) (lf 136904835670185) (lf 3514795)) (node (lf 88521223381137) (lf 15906480331) (lf 1990771) (lf 9663963152))) (node (node (node (lf 1138699) (lf 15435874350) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 14430126278) (lf 3195139)) (node (node (lf 3422724115) (lf 16241279077) (lf 3422724115) (lf 3422724115)) (lf 9002857885867424759956) (lf 15101206689) (lf 3473723)) (node (lf 3959660571) (lf 1745101) (lf 129758144315562) (lf 3342697)) (node (lf 1400995) (lf 7583965261) (lf 2007157) (lf 10200834072))) (node (node (node (lf 13624500363) (lf 16643981366) (lf 13624500363) (lf 13624500363)) (lf 26941189365777) (lf 53332287332377) (lf 3326221)) (node (node (lf 15944596496403) (lf 138554706460786) (lf 15944596496403) (lf 15944596496403)) (lf 12416622745) (lf 57731273482311) (lf 3162443)) (node (lf 33537319477275) (lf 5973286983) (lf 132507057873069) (lf 3539313)) (node (lf 56628540153895) (lf 132505178546321) (lf 134706483601589) (lf 10469269532)))) (node (node (node (node (lf 2617368583) (lf 475171) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 118211795902611) (lf 16712106168)) (node (node (lf 122891) (lf 16912449603) (lf 122891) (lf 122891)) (lf 63225878470707) (lf 15101288653) (lf 3326245)) (node (lf 5838659591) (lf 68723570810909) (lf 108807456308923179341512744) (lf 3359067)) (node (lf 157232310468622) (lf 129207314784459) (lf 13577312604388730732592) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 16241680498) (lf 22541666230281) (lf 22541666230281)) (lf 94569476931722) (lf 14295916693) (lf 16980484285)) (node (node (lf 97316511015053) (lf 136354072559706) (lf 97316511015053) (lf 97316511015053)) (lf 7852204085) (lf 1008926177527169180) (lf 3277107)) (node (lf 101715094462613) (lf 1450145) (lf 1925227) (lf 3309923)) (node (lf 123705863938193) (lf 1941709) (lf 1666395641519816754) (lf 9664151568))) (node (node (node (lf 5033287691) (lf 16643981358) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 14430027926) (lf 3326211)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 30239992635415) (lf 106993846205060452603936802) (lf 3309885)) (node (lf 50031738724379) (lf 6912811079) (lf 68727060930667) (lf 3539307)) (node (lf 434221) (lf 5436416017) (lf 68727329415253) (lf 10201022488))) (node (node (node (lf 9887797121271134789642) (lf 14630469690) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62125695688721) (lf 66526963769369) (lf 3424537)) (node (lf 117108257235091) (lf 16711622809) (lf 1612345848116297766) (lf 3359055)) (node (lf 10478020867438799962124) (lf 7047159881) (lf 139104396091565) (lf 3473779)) (node (lf 56628540137479) (lf 1080987069898653840) (lf 1135043461982863572) (lf 10469457948))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469810204) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 92370185240710) (lf 63228026200147) (lf 70926621122617)) (node (node (lf 95118293082253) (lf 16107044922) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 50033349713947) (lf 3359007)) (node (lf 1237015) (lf 32439015923739) (lf 127558852821158) (lf 3539279)) (node (lf 10537312397) (lf 14027399305) (lf 1135039063399170220) (lf 3342709))) (node (node (node (lf 9597689991) (lf 14630469667) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 133605361344659) (lf 70926889558077)) (node (node (lf 385039) (lf 128657222615126) (lf 385039) (lf 385039)) (lf 133602810945683) (lf 16980336845) (lf 3309867)) (node (lf 118207768879239) (lf 16980091061) (lf 132506789404841) (lf 3539291)) (node (lf 2214830097) (lf 1679437) (lf 132507057660081) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 442414) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 48934106587159) (lf 8658067553)) (node (node (lf 114910844559497) (lf 131956428636256) (lf 114910844559497) (lf 114910844559497)) (lf 16443154611) (lf 1843297) (lf 3506487)) (node (lf 828750302635278484) (lf 581699) (lf 1630362445917470762) (lf 3457383)) (node (lf 15100813457) (lf 5033746447) (lf 134706483585203) (lf 126453501706256))) (node (node (node (lf 9597722763) (lf 14630469686) (lf 9597722763) (lf 9597722763)) (lf 26941189316623) (lf 53332287348809) (lf 3514795)) (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 1515577) (lf 133056343859362) (lf 3195205)) (node (lf 6107389979) (lf 98531217821732469624815622) (lf 68727060930637) (lf 3285391)) (node (lf 1417385) (lf 62128917192777) (lf 112434676543674628493180980) (lf 10201374744)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 63227757748243) (lf 13872528070710125199448)) (node (node (lf 918828892453707914) (lf 14362001475) (lf 918828892453707914) (lf 918828892453707914)) (lf 1080961228892078224) (lf 1558295504352788506) (lf 3490079)) (node (lf 3691192343) (lf 1414162721943142426) (lf 1908841) (lf 3342675)) (node (lf 2214813719) (lf 6107537483) (lf 70926084186193) (lf 3424633))) (node (node (node (lf 10134610055) (lf 1335397) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 5973385299) (lf 14020102025498824900668)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 133052920774802) (lf 15101239453) (lf 3440943)) (node (lf 31338296188951) (lf 139100905906333) (lf 136905372803273) (lf 3440993)) (node (lf 6509830161) (lf 5436448781) (lf 132506990543024) (lf 3309953))) (node (node (node (lf 110512261243017) (lf 14630469678) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 1540279456911376406) (lf 14167680481138641338464)) (node (node (lf 7674638256168252850312) (lf 15435874405) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058197) (lf 1585337444088872992) (lf 3359035)) (node (lf 1269787) (lf 11953940565911115726914) (lf 129758144512202) (lf 3211625)) (node (lf 417827) (lf 183623408467982) (lf 134156727763122) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 15704342582) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 48934106505241) (lf 3391755)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 66524279136297) (lf 893029) (lf 3342661)) (node (lf 120407060603019) (lf 117661167575174) (lf 110016824881924623227781164) (lf 3457393)) (node (lf 1368103) (lf 132505178579089) (lf 136905641320629) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 1335342) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 102158438020455122562727954) (lf 136905641238713)) (node (node (lf 139279) (lf 16107044931) (lf 139279) (lf 139279)) (lf 63225878454323) (lf 120410684874907) (lf 3227941)) (node (lf 5838659603) (lf 33539064438813) (lf 66527500754985) (lf 3490135)) (node (lf 1288047087359016974) (lf 6107521035) (lf 70926083956785) (lf 3375485))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 7852433429) (lf 16980549869)) (node (node (lf 82209907429036952849072140) (lf 128657491050586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3557187605) (lf 16980287645) (lf 3178801)) (node (lf 84628054252200188107210772) (lf 1548449) (lf 1080992019110232232) (lf 3539297)) (node (lf 10805813401) (lf 1712333) (lf 64329148555347) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 15704342574) (lf 1006739467) (lf 1006739467)) (lf 12685025453) (lf 118211594469526) (lf 3227907)) (node (node (lf 1812127763) (lf 16643981413) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 15101198496) (lf 3506491)) (node (lf 6107144219) (lf 14228750536) (lf 1062978719843958954) (lf 3391851)) (node (lf 1466531) (lf 5436448785) (lf 68727597867123) (lf 10939990040))) (node (node (node (lf 7453250302387237781643) (lf 16912449590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 66526426865689) (lf 3457297)) (node (node (lf 29139004497941) (lf 138555109113976) (lf 29139004497941) (lf 29139004497941)) (lf 16711622837) (lf 57731273482279) (lf 3244363)) (node (lf 33537051025421) (lf 7047028807) (lf 139104127639757) (lf 3359091)) (node (lf 30239724199943) (lf 132506252353681) (lf 139104933028053) (lf 10940022812)))) (node (node (node (node (lf 4764852231) (lf 1335354) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 133605361361107) (lf 16712007864)) (node (node (lf 3154239499) (lf 119861129461846) (lf 3154239499) (lf 3154239499)) (lf 63225610002451) (lf 16980386011) (lf 3211559)) (node (lf 5838921751) (lf 68723570745373) (lf 108807751456828358694338600) (lf 3391835)) (node (lf 157232310435854) (lf 120410282221707) (lf 13577380161132188794928) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 2007253) (lf 139104597409980)) (node (node (lf 97316511015049) (lf 138553095848026) (lf 97316511015049) (lf 97316511015049)) (lf 7852236853) (lf 1135030266031145116) (lf 3309875)) (node (lf 101715094462601) (lf 12685090993) (lf 59930565173323) (lf 3342691)) (node (lf 15100813469) (lf 1679501) (lf 1666395641519685682) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 16912449582) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 118211594469526) (lf 3350935)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828646) (lf 106994141352965631956762658) (lf 3326269)) (node (lf 3959644179) (lf 6912925767) (lf 62129722712109) (lf 3178861)) (node (lf 10773348927599370633250) (lf 7584096337) (lf 68727329415221) (lf 10201096216))) (node (node (node (lf 86321394720907) (lf 15033172026) (lf 86321394720907) (lf 86321394720907)) (lf 62125695639569) (lf 66526426767385) (lf 3244315)) (node (lf 99516339658901) (lf 1116994424494424216) (lf 1612345848116068390) (lf 3408207)) (node (lf 86322065875085) (lf 14027399367) (lf 132507057627309) (lf 3506547)) (node (lf 88858040197222780681601030) (lf 1080987069898621072) (lf 1117027414004367540) (lf 10469531676))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 63227623530515) (lf 66528306077785)) (node (node (lf 112710479126669) (lf 16241279034) (lf 112710479126669) (lf 112710479126669)) (lf 11879653521) (lf 190221619183690) (lf 3408159)) (node (lf 1677910035) (lf 1414163272303001642) (lf 1044962122311188646) (lf 3162451)) (node (lf 12684861589) (lf 15638012041) (lf 1974385) (lf 3252619))) (node (node (node (lf 10134560903) (lf 14631067738) (lf 10134560903) (lf 10134560903)) (lf 32438747504683) (lf 981902380739747986) (lf 70926889492541)) (node (node (lf 9664848010) (lf 131955757547606) (lf 9664848010) (lf 9664848010)) (lf 98968060313746) (lf 14698520733) (lf 3326251)) (node (lf 83573018345606) (lf 12684992669) (lf 136904835915977) (lf 3318163)) (node (lf 6509830173) (lf 5436448843) (lf 132506789224625) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 475182) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 48934106488855) (lf 8658034801)) (node (node (lf 6493974569610265067656) (lf 133055940280416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685090997) (lf 53332287299617) (lf 3522871)) (node (lf 828746454143238280) (lf 614467) (lf 1630362445917274154) (lf 3506535)) (node (lf 1335331) (lf 183623811153990) (lf 133605898215603) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 15033172022) (lf 11476770955) (lf 11476770955)) (lf 25841409253391) (lf 66526963769431) (lf 3547567)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 133056612294818) (lf 3227973)) (node (lf 50031738707979) (lf 127008023060679) (lf 68727060930605) (lf 3375473)) (node (lf 1482921) (lf 62128917192721) (lf 112434676557187076642734132) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 63228026183699) (lf 13872528070710125199416)) (node (node (lf 1171471) (lf 14630469699) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 14698569931) (lf 3522847)) (node (lf 5838675991) (lf 1548349) (lf 66528037642343) (lf 3359063)) (node (lf 2214813711) (lf 7181279307) (lf 70926084186161) (lf 3449251))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 7852433491) (lf 1711438235534524476)) (node (node (lf 44531361882121) (lf 123159932829786) (lf 44531361882121) (lf 44531361882121)) (lf 1482805) (lf 16980385997) (lf 3457327)) (node (lf 48932092846089) (lf 1135011022027194524) (lf 136905372803241) (lf 3473761)) (node (lf 18143888220177) (lf 14027432139) (lf 132506722107568) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 15033172014) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 15704342629) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443220149) (lf 1585337444088807456) (lf 3391803)) (node (lf 1946378259) (lf 1679561) (lf 129758144512170) (lf 3228009)) (node (lf 811043) (lf 1712209) (lf 1099011914909499570) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 16107044918) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 66526426882073) (lf 3457291)) (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 958565) (lf 3211591)) (node (lf 119857170497674) (lf 126457260597382) (lf 139104396091627) (lf 3482023)) (node (lf 30239724216359) (lf 132506252353737) (lf 139104664576213) (lf 136349643374616)))) (node (node (node (node (lf 2617319431) (lf 442403) (lf 2617319431) (lf 2617319431)) (lf 12416524455) (lf 120410953392339) (lf 16712106216)) (node (node (lf 3154255887) (lf 16241279043) (lf 3154255887) (lf 3154255887)) (lf 63225475784723) (lf 120410617757850) (lf 3260709)) (node (lf 47832446984211) (lf 68723570860077) (lf 66528037642313) (lf 3211609)) (node (lf 1288047087359016974) (lf 7181262859) (lf 13577380161132188991568) (lf 3391869))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 1745107) (lf 139104664527037)) (node (node (lf 82209907429036952849072136) (lf 131956025983066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852171315) (lf 16980222109) (lf 3244337)) (node (lf 84628054252200188107210760) (lf 1515697) (lf 1117020816129196200) (lf 3162467)) (node (lf 123705863938201) (lf 15906513101) (lf 64329148424243) (lf 9664053264))) (node (node (node (lf 1812062219) (lf 16107044910) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 14430126230) (lf 3260675)) (node (node (lf 3422740499) (lf 16912449637) (lf 3422740499) (lf 3422740499)) (lf 31339772796951) (lf 1859683) (lf 3522875)) (node (lf 32437539397651) (lf 1630279) (lf 129207784521898) (lf 3457387)) (node (lf 1859747) (lf 6510223433) (lf 66528306159701) (lf 10200924184))) (node (node (node (lf 15944059559947) (lf 548922) (lf 15944059559947) (lf 15944059559947)) (lf 26941189333009) (lf 66526963769417) (lf 3522833)) (node (lf 46731190542357) (lf 12416524441) (lf 57731273252903) (lf 3293515)) (node (lf 10477894764999764770828) (lf 5973352521) (lf 139104127639725) (lf 3391859)) (node (lf 56628540203047) (lf 1008921229187940496) (lf 139104933028021) (lf 10469359644)))) (node (node (node (node (lf 2617434119) (lf 1335363) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 133605361377491) (lf 136905574121656)) (node (node (lf 3154239495) (lf 123159664394326) (lf 3154239495) (lf 3154239495)) (lf 92484965266054652776169490) (lf 15101288605) (lf 3309863)) (node (lf 47832446984199) (lf 11658900734477227950124) (lf 108807751488355205353373736) (lf 3440987)) (node (lf 157231907782670) (lf 129207314768011) (lf 13577380161131920359472) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 1745045) (lf 3129472)) (node (node (lf 114910844559503) (lf 15033213024) (lf 114910844559503) (lf 114910844559503)) (lf 12416622771) (lf 1135030266031079580) (lf 3408183)) (node (lf 101715094446217) (lf 12685025441) (lf 59930564976683) (lf 3359079)) (node (lf 10805780625) (lf 5436432455) (lf 1666395090623021106) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 475190) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 53332287348821) (lf 3416479)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 1396146674501828630) (lf 106994141370980030466244642) (lf 3350935)) (node (lf 6107127827) (lf 5839052807) (lf 68726792478797) (lf 3244397)) (node (lf 1384611) (lf 6510223377) (lf 68727597867093) (lf 117657945423896))) (node (node (node (lf 95117487743115) (lf 827450) (lf 95117487743115) (lf 95117487743115)) (lf 11216124826914660876304) (lf 103972048137830297584173128) (lf 3391773)) (node (lf 117108525703317) (lf 33539064487979) (lf 1612345298024710182) (lf 3440975)) (node (lf 103914386186389) (lf 15638012103) (lf 139104127393965) (lf 3539315)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 1135041812513849524) (lf 117658213859356))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 63228026216531) (lf 66528306077753)) (node (node (lf 112711552966797) (lf 16643981370) (lf 112711552966797) (lf 112711552966797)) (lf 16174686377) (lf 190221619183642) (lf 3440927)) (node (lf 30238247673875) (lf 1414163272303001626) (lf 127558852591782) (lf 3277139)) (node (lf 12684861581) (lf 1044949476249747592) (lf 62129722695761) (lf 3375481))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 58827026571307) (lf 1089990970819895442) (lf 68727329366077)) (node (node (lf 9664848006) (lf 133055269191766) (lf 9664848006) (lf 9664848006)) (lf 133052988022946) (lf 16980336797) (lf 3359023)) (node (lf 117657878806662) (lf 16980091053) (lf 136904835915945) (lf 3375457)) (node (lf 2214797329) (lf 7315497035) (lf 132506990739664) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 548910) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 1540279456911474758) (lf 8658034785)) (node (node (lf 7674566190327676371080) (lf 136354475212896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622741) (lf 1585337444088873040) (lf 3277113)) (node (lf 828750302635278472) (lf 680003) (lf 1630361895557480490) (lf 3539303)) (node (lf 319523) (lf 183623811153934) (lf 134156727894226) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 827446) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 53332287348761) (lf 3383707)) (node (node (lf 12013723795) (lf 138554169589866) (lf 12013723795) (lf 12013723795)) (lf 66524279136309) (lf 827491) (lf 3260741)) (node (lf 85232590957988797898440714) (lf 118210990497927) (lf 110016382146554406048989228) (lf 3408241)) (node (lf 1482925) (lf 132506252353741) (lf 139104933028083) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 102157552558725185994768402) (lf 13872528070710125068344)) (node (node (lf 25839664226315) (lf 15033172035) (lf 25839664226315) (lf 25839664226315)) (lf 32439284441139) (lf 14698569883) (lf 3178789)) (node (lf 47832447000599) (lf 33539064504349) (lf 62129454243913) (lf 3424599)) (node (lf 2214780943) (lf 58829040082955) (lf 70926084153425) (lf 3187075))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 7852466261) (lf 1711438235534458940)) (node (node (lf 44533509398537) (lf 14630559834) (lf 44533509398537) (lf 44533509398537)) (lf 3825639475) (lf 15101173917) (lf 3506479)) (node (lf 84626873552489231146975240) (lf 1548473) (lf 132506789159081) (lf 3490145)) (node (lf 53328528777241) (lf 1679563) (lf 1085497268139327664) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 827438) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 118211661586583) (lf 3187075)) (node (node (lf 1543675923) (lf 16107044965) (lf 1543675923) (lf 1543675923)) (lf 16443154581) (lf 12987084341976047943712) (lf 3440955)) (node (lf 1946378251) (lf 1745097) (lf 1062978719843958954) (lf 3309929)) (node (lf 1368227) (lf 6510223437) (lf 133605831098546) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 16241279030) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 66526963769429) (lf 3244301)) (node (node (lf 14161436819) (lf 136355683172466) (lf 14161436819) (lf 14161436819)) (lf 11511308765289616048152) (lf 1892455) (lf 3342663)) (node (lf 1286173) (lf 1646665) (lf 132507057873101) (lf 3506545)) (node (lf 56628003282983) (lf 123709085524113) (lf 139104664576181) (lf 138548666662936)))) (node (node (node (node (lf 1543626759) (lf 1335350) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 3154239499) (lf 16643981379) (lf 3154239499) (lf 3154239499)) (lf 32439284424723) (lf 15101288661) (lf 3309861)) (node (lf 3691175943) (lf 68723570860061) (lf 66528037642281) (lf 3277145)) (node (lf 157232310468630) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 16241279011) (lf 13745036271623) (lf 13745036271623)) (lf 90068884532266470469812234) (lf 16443416787) (lf 16980549821)) (node (node (lf 79724190736521) (lf 133055537627226) (lf 79724190736521) (lf 79724190736521)) (lf 4094107701) (lf 1135030266031145164) (lf 3162419)) (node (lf 84122774184073) (lf 1515681) (lf 1117024664621220008) (lf 3260771)) (node (lf 10805813393) (lf 14027432077) (lf 1666395641519816786) (lf 9664118800))) (node (node (node (lf 2885804043) (lf 16241279022) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 118211594469526) (lf 3293443)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 31339772698647) (lf 63229100089443) (lf 3277117)) (node (lf 32437539397643) (lf 5839069255) (lf 1941613) (lf 3506539)) (node (lf 434217) (lf 7583965257) (lf 66528306159669) (lf 10200989720))) (node (node (node (lf 24740957921293) (lf 14362001466) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688745) (lf 53332287234073) (lf 3211543)) (node (lf 86321931657363) (lf 16711622825) (lf 1612345848116297798) (lf 3342667)) (node (lf 10478020867438799962132) (lf 7047094345) (lf 139104396091597) (lf 3424627)) (node (lf 56628003266567) (lf 1080978823225868432) (lf 136905641074869) (lf 10469425180)))) (node (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 120410953375891) (lf 2072701)) (node (node (lf 122887) (lf 14362124374) (lf 122887) (lf 122887)) (lf 92487031301390908245950482) (lf 16980336853) (lf 3162411)) (node (lf 84023517546404981246148614) (lf 11658900734476825231388) (lf 136905372803303) (lf 3473755)) (node (lf 1318945) (lf 119860459298954) (lf 132507057856721) (lf 3408255))) (node (node (node (lf 110510650499207) (lf 16912449571) (lf 110510650499207) (lf 110510650499207)) (lf 4094009387) (lf 1761367) (lf 8658067577)) (node (node (lf 97316510998665) (lf 126458870415456) (lf 97316510998665) (lf 97316510998665)) (lf 12685058227) (lf 1135026967093543068) (lf 3424567)) (node (lf 6789122479188201341064) (lf 12416589985) (lf 58830516477995) (lf 3408231)) (node (lf 123705863905425) (lf 5436432399) (lf 134706483716307) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 548918) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 66526426882133) (lf 3449251)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 1396146674501730326) (lf 133606435250403) (lf 3547567)) (node (lf 3959644171) (lf 6912794631) (lf 68726792478765) (lf 3309933)) (node (lf 1417379) (lf 7583965201) (lf 68727597867061) (lf 119856968712216))) (node (node (node (lf 95118293049483) (lf 15435874362) (lf 95118293049483) (lf 95118293049483)) (lf 11879686289) (lf 103972048106303450790821912) (lf 3490077)) (node (lf 954862087250813074) (lf 33539064487963) (lf 128108608643271) (lf 3457359)) (node (lf 10537361549) (lf 13490512009) (lf 1080994218401956012) (lf 3277173)) (node (lf 88859811120682653817520134) (lf 50033618231379) (lf 1135043461982617780) (lf 119857237147676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213247ac41d08a1 0x15a247bc7bf04f2 0xf6c1e248f989d6 0xd0c1a484f691f7) (w 0x71c0e684f891fb 0x2406048826891ff 0x1a0a481c79d0e79 0x1e3435546838f3a)) (q (w 0x231a483c741120b 0x65a484c8bf0a1a 0x1e343c5490b82c6 0x243e0b1887a921b) (w 0x1a9a488c4df0a01 0x1e3439546a78f3a 0x1434305478b8f16 0x22c40b1887e9227))) (q (q (w 0x245e3418726922b 0x1e6c31e49198336 0x1e743cd491b8cce 0x18f448fc727123b) (w 0x1e1a491c4cf1243 0x1e7436549259206 0x249e33087428d97 0x24743c3492989fa)) (q (w 0x1d92495c63d123b 0x1994346492d8f3a 0x1d72498c199125f 0xd2c2b486e50f0a) (w 0x24ce0fa82668ad3 0x1d9249ac5bf0a95 0x1e9431e46a78d4e 0x18f433287a6926f)))) (q (q (q (w 0x1db4344468d8d1a 0x48c22c49398d5a 0x24f60b181989277 0x1ada49fc22d04d1) (w 0xa7c34786b78f1e 0xb242ff494183b6 0x177c188862a9287 0xdec22c49458c7e)) (q (w 0x25261bd836c928f 0x66a4a5c9390331 0xa924a6c1a90216 0x15b42d3494f857a) (w 0x254e2f385ca92a3 0x22224aac56d0a95 0xbd40a449578652 0x256e410801092b3))) (q (q (w 0x1cba333c6670f25 0x1db437f495d8e62 0x134a4b0c7a312bf 0x1cc4380496387da) (w 0x1afa4b2c6af0e03 0x245c266465f8cbe 0x1c663ce871892cf 0x1b324b4c6630da5)) (q (w 0x25b6342896b8f2e 0x424b4c9690e41 0x1c643c94825904a 0x25c6420801092df) (w 0x42414c8290021 0x196c375481b9036 0x18f24b9c6990696 0x12a41a949758f42))))) (q (q (q (q (w 0x19843564977895a 0x25ee146830692f3 0xb7c4bec6630d85 0x1e34387497f8d16) (w 0x112c4c1c6871303 0x1c363ce870c930b 0x1dc24c3c65f0d0d 0x424c4c59d0cca)) (q (w 0x1db43d14817902e 0x9ac356c63d0d5a 0x263633286b09317 0x128c1a9498f84d6) (w 0x218423288708947 0x1e5c3ca499190ca 0x265617c81489327 0x652331c6630d15))) (q (q (w 0x20840f44195930a 0x2086370834a8d17 0x1a62420c84103d1 0x186232dc1db0cb6) (w 0x25ac35e46998bce 0x26661708307132f 0x15324cdc5e70b91 0x1c6c243499d89be)) (q (w 0x1e7437c465d8cba 0x25da4d0c727133f 0x1e5c38d49a387da 0x64e4c38192934b) (w 0x269e43989a310d9 0x1a224d4c5e70c29 0x26b61e489ab92be 0x26be452851f1141)))) (q (q (q (w 0x26c6321863f118d 0x26ce3228649118d 0x21c24dac5770b55 0x1c424dbc8650c8e) (w 0x241435f4711924e 0x1fbc32087e8920b 0x10f40c281009373 0x1e3437e42cb8596)) (q (w 0x26f628684fa9377 0x23724dfc8130021 0x66a4e0c8bf0c8e 0x16b24e1c26b1272) (w 0x106422a49499292 0x84c10b85ac8833 0x16a41c08534938b 0x54440249c78b56))) (q (q (w 0x1cc43d249c990fe 0x272e346819a8f4b 0x26cc461864711d5 0x2736330876a9367) (w 0x273e424846510b1 0x274612682590aa1 0x274e18b822d0611 0x27560f181e705f5)) (q (w 0x3123bbc78d0eed 0x16a2032c06500d6 0x7d445849d78aae 0x1e5c35e49d990c6) (w 0x1dca4eec77513b7 0x264c3c446678cce 0xb6a3b9c60d0c52 0x277e1368789920a)))))) (q (q (q (q (q (w 0x19324f0c90504d9 0xc34789e38f1e 0x89c11789e583b6 0x279e285860c845f) (w 0x1dd24f4c4790c1d 0x277416e49eb8f2e 0x9b24f6c5b913bb 0x193400149ef845a)) (q (w 0x25ac39f464d8c9e 0x1cfe4c987668c9f 0x16ea3b3c5d10c55 0x1e5c35449f18ba6) (w 0x2162366c6cd13e7 0x1b524fac887045a 0xbb44f446658cca 0x27de0fa84fc93d3))) (q (q (w 0x1e4a271c1d509c5 0x27ee18389f98d96 0x18b2330c6610d81 0xe041fa49fb93f6) (w 0x15524fec5a90b56 0x9aa036c06b00da 0x143430849ff8d4e 0x280e2b6854c9403)) (q (w 0x1be2502c5d10b71 0x265c16d46f9925a 0x128e24f84a2925b 0xbb4085819305b9) (w 0x281e09084528327 0x1a3a504c50b070d 0x282e0ed87050f1e 0x1d523bac9f30ee9)))) (q (q (q (w 0x283e3688a0d8eda 0xc1a330c6610e85 0x8b42a24a118532 0x28563cb87529427) (w 0x168c2bf4a178d7a 0x286e33283049433 0x9a250ec5210b4d 0x27cc3a94a1f8d4e)) (q (w 0x27ce2ab85a68ea7 0x1c123c4c1f50f11 0x288637087058f1e 0x18ba378c78f0de1) (w 0x107424a4a238ab2 0x289e2ac859a944b 0xd4a514c78d0e81 0x86c29a4a2b8932))) (q (q (w 0x99a516c5a70b56 0x276c38d4905920a 0x28be21a835293b7 0x185430d82c90bf9) (w 0x28ae24b8a2a9463 0x198627d866105bd 0x142c519c5d10c29 0x186410f8532946b)) (q (w 0x26243584a378c2a 0x1f4e3e980108d63 0xd2c00189e30dc1 0x3c401d80370dc3) (w 0x6b4099813501ea 0xa3c14b89e49313 0x18dc16685fe93c7 0x1fc19281889473))))) (q (q (q (q (w 0x28f621a84549477 0xd4a0eec1dd0021 0xe041a94a3f87da 0x290e1d984d29483) (w 0x76a522c50b0c2d 0x2414170497392e6 0x1260248352920b 0x12ee25d83510979)) (q (w 0x115225ec7310edd 0x10ec2e3476f883a 0x1852524c41b148f 0x87c30c4a4b8a62) (w 0x2443db4a4d8c2a 0x245c2654a4f9086 0x29461d78494922f 0x1a12529c10d032d))) (q (q (w 0x69c0cb4a558f2e 0x24743074a5782c6 0x296e2e98a598c7a 0x1e7a52ec9210995) (w 0x18f42428a5f934a 0xb72531c64314c3 0x101c14c848713b6 0xe2c1c986e093b7)) (q (w 0xe041bd850694cb 0x29a626f85c694cf 0x294c535c96d0611 0x261c0cd4a6d82a2) (w 0xee42c04a6f85ba 0x29ce14385a894e3 0x150253ac9a1098d 0x147c2d64a778ab2)))) (q (q (q (w 0x295652a871a94f3 0x29ee0b184891216 0x44c53ec3ff0dc1 0x29f253fc44b088e) (w 0x1e8c31e4a7d8812 0x1d0c541c76d1503 0x2a1628585ac8e87 0x122251fc3e7147d)) (q (w 0x29c2543c39102a6 0x2a262d685a704ae 0x1d563aa876d0e3d 0xe7a545c151032d) (w 0x1f3a546c353082a 0x13a547c7ad0346 0x13e06680c90046 0x152a10ec21d0099))) (q (q (w 0x12f43974a918ae6 0x143c1f18594897b 0x2a4e1ed84cc8e5f 0x17a40f485710a6d) (w 0xa342e54a958be2 0x25f64be8712952f 0x65c54cc98705b9 0x2a762b6885a9537)) (q (w 0x28dc15e857103d1 0x215254fc619149a 0x2a76322863f153a 0x65a550c3db0b29) (w 0x148c2814985930a 0x2a961ea84ce9547 0x1c4a553c1a90fa9 0x1e96225863d0f4a))))))) (q (q (q (q (q (q (w 0x18f2554c68d1215 0x1e5c3cf4aab8f3e 0x2ab631e87958f2a 0x1bac1a54aaf8c52) (w 0x2ac601e813e8dd7 0x7a42c182011545 0x140401a85029567 0x17b455981e3152a)) (q (w 0xd4426f85c70be2 0x1d0e3a184f69567 0x186255ac8550a1a 0x39c0924ab7929e) (w 0x185255dc5cb1573 0x1d0455ec4f70a16 0x2afe31e87a10f1a 0x13542f4885106b6))) (q (q (w 0x1c4a560c5e90b8e 0x46c3d247138e62 0x2b161ad88431587 0x1e5631e87950c5d) (w 0x2b1e42489cf1589 0x2142562cac510a1 0x2b144244ab5956a 0x2b261b68451158b)) (q (w 0x1ed4565c1bf09a5 0x1d942ca83cd07be 0x143427b873d0f3a 0x2b3630286288e7b) (w 0x1e343c9874109ee 0x18f43cd87a10f3a 0x21542b6885b159f 0x10ec2e384d50e7a)))) (q (q (q (w 0x155c564846d0faa 0x2b1c426885906b6 0xdb422888491582 0xf341e2473d90a2) (w 0x2b1e33287a69583 0x1142564c63d0616 0x1b7c3624ad186da 0x18f416e87a70d8b)) (q (w 0x2b5618b879495a7 0x2b5e228803308a9 0x2162562c73d158a 0x13541ad8ab7159e) (w 0x204c21d85c70b96 0x2b5c42480070aae 0x183255bc8510e7a 0x2adc5624acf85c6))) (q (q (w 0x2b1451b89ce956f 0x17b456b8977109a 0x2adc42d873d0ada 0x2ade18b83068e7b) (w 0x204c22a80e70549 0x137c2e385cf0be2 0xdac2804ac58e7a 0x137c0f18a9515b3)) (q (w 0x2b6e36282e0952b 0x160c0f4852315b1 0x2acc1a88ac5152a 0x171c2f685f11026) (w 0x2a7a39ec73d09be 0x17a42e385cb09be 0x204c39e8a9d10b2 0x2a5656b8ad08e7b))))) (q (q (q (q (w 0x244a54fc4551091 0xee41a94ab39256 0x1daa39ec73d158b 0x2a0e2ca876b9506) (w 0x28ba568c11b032d 0x13da39ec73d0772 0x6442454ad98a1a 0x4640898a650796)) (q (w 0x1c6c38786ff089a 0x1e8c3cb878d0eda 0x186a56ec79f0f42 0x2b7e2938503042a) (w 0xd2a570c4350849 0x248426346e58dca 0x18a2572c3db15c7 0xdaa573c5950e7e))) (q (q (w 0x1404574c503006a 0x2bb628f861495d7 0x210c17681c10fa9 0x2bc60b1830a95df) (w 0x204c0088121154d 0x2bd61c4855095e7 0x25dc4264af78446 0x1904324885b15f3)) (q (w 0x299408a844c95f7 0x137427e81f914fa 0xd2c37487250e72 0x23ec231845d0726) (w 0x1c3c3a086ff098e 0x1e743c6876d0e4e 0xd6c3cd87a10f46 0x211c08ac63d07b6)))) (q (q (q (w 0xe8c29c884f1022 0x210c428885506a6 0x6942664afd9092 0x18f43cd879d0e4e) (w 0x212c25287f507b6 0x2bf642a835315fa 0x161c31485d1146d 0xebc2a584d509ee)) (q (w 0x1e6c3ce879306b6 0x18f43d0878d0e82 0x1cf442a8afb10a2 0x29f408d844c95ff) (w 0x13dc27e850f03f2 0xe241c9854b09aa 0x1d0437f8aff078a 0x1e8c3c6876d0e1e))) (q (q (w 0x2044423863d0f42 0x210c1a983a3109e 0x2bec54a884906b6 0x143e428873d10aa) (w 0x143c57fc4991095 0xd4c2d88afd109a 0x143e42a8afb152a 0x12b442581151099)) (q (w 0x210c287885b0946 0x16c44278811108e 0x21241a983a30a72 0x214442a8afb152a) (w 0x29940b08488822b 0x10241ff811914fe 0x1e5c38d84470896 0x1e843c6870f0f3e)))))) (q (q (q (q (q (w 0x1c6e26a84f68a1f 0xd2a3cfc1630911 0x24743084a7f8dd2 0x13542e3491d8c7a) (w 0x244c27b85d115fb 0x1e743c687870e82 0x1434322879b0f42 0x173c16185fe9227)) (q (w 0x244c31e4b018b8e 0xd6c3a149138c8a 0x215442c850d0c8a 0x187c58084d510a2) (w 0x1d0e54a8849022a 0xd6c42a891310a1 0x212442c8851139e 0x1d0c42d8a9515f2))) (q (q (w 0x91c2b44115822a 0x1d0e3c5860a8ad3 0x211c26383d50a1d 0x1c9c321884f1022) (w 0x1472287c79b0f3a 0x1e6e27b84fd0416 0x1c9439c874f09ba 0x118c22e834b0dd2)) (q (w 0x1e843c687410a1e 0x2a54424835b0c7a 0x213c40888470c86 0x16141d185390b62) (w 0xd4c08a88510c02 0x1ba619c84d28a1f 0x244e1f3879d8b56 0xd4c39e850f109a)))) (q (q (q (w 0x4843ea450f822a 0x2b8a57cc47908aa 0x273c5168b03879a 0x45439e884d152a) (w 0x2c1628788590c7e 0x143c58283e71459 0x143e08a83530e7a 0x27442d3852d03d1)) (q (w 0x18ec1d783b3057e 0x28b2582c5e70b96 0x143c42d8b050766 0x4541a9873d1026) (w 0xf1c4d084cc8a1f 0x2c1e0b18844960b 0xecc11c824b0b55 0x15444098a5100de))) (q (q (w 0x28841a54b098732 0x143c584884a9443 0x45639e8353022a 0x1ed2287c5e9146d) (w 0x2c2e0d58b098512 0xa341118af11089 0xe2456085a6961b 0x2c3427b85510a16)) (q (w 0x1db436a87410dfe 0x1e843d186df0f1a 0x143c1ad863d0f4e 0x2c3e39e88511092) (w 0x1222390c7310e41 0x5641c4830712d2 0x1fd40f4884513a2 0x12cc18682bf149a))))) (q (q (q (q (w 0xa342f488130c76 0x216c3218b0e9027 0x204e426873d1026 0x1ed43c6868714ad) (w 0x1f5416e83f30d7e 0xbe408d88450b56 0x18641718843066a 0x2a544248813146e)) (q (w 0xa342e384d50e7a 0x1afe08a85e90b96 0x2afc32184971099 0x214454a884906b6) (w 0x295e563863c9027 0x88c0a58ac91089 0x2afe1468551092a 0x212c24f881310b5))) (q (q (w 0x17a42e384d50d7e 0x46c16e46bf822a 0x2b1e21d81149027 0x1bfc1e28b0d15e9) (w 0x1b7c3b683cd0daa 0x2ad43d387a3145a 0x214442c835b0c7a 0x2c360ac88448dab)) (q (w 0x172c35f873d0da9 0x212456385c709aa 0x295e52b83068dab 0xf1236aca950da9) (w 0x2ad451683cd14ea 0x21641ad8abf0712 0x21344e7884910a2 0x1b544258a95092e)))) (q (q (q (w 0x172c35f81150e7a 0x1b5656385c709aa 0x15342a58071073d 0x26ee4dd874094eb) (w 0x191c42d84a91099 0x46c4214abf8c7e 0x13541c4854a958f 0x18f448f84cc961f)) (q (w 0x216455f86d4923f 0x121a08ac1150d7e 0xf1235fc63d14be 0xebc1a946d586b6) (w 0x45426f854b148e 0x142c30541158e7a 0x297e42c8aeb139e 0x18f255fc51f0b4d))) (q (q (w 0x70c3da496192c2 0x2c4e04981989623 0x1bfc58ac3550791 0x1e8c081876d08b2) (w 0x1bfe049863d1396 0x1e8e04989ad0331 0x45439e85c514e9 0x13dc1bc8adc8b8b)) (q (w 0x1e343878741088e 0x211c1ad863d0f42 0xde6428884f1022 0x1c3e2438b0d0fe9) (w 0x10a442483fd06f1 0x172442584d506a6 0x4541a984370b8a 0x13860ea84e086f3)))))))) (q (q (q (q (q (q (q (w 0x80a154c1d30551 0x7542724203839e 0x8e60e8823889cb 0xa9a155c1d30555) (w 0x74c15242a783a6 0x17160e9894e854b 0x8d23a0c43b1471 0x13a428c42358392)) (q (w 0x178e27685e28a33 0xe5a1b1c34306c5 0x72411b4397868a 0x146e274851a846f) (w 0x179228ec4e90a39 0x13b42f045e589da 0xa860e582a08bc3 0xa7214fc1cb053d))) (q (q (w 0x71c0fd429d8396 0x15ae275856a83f7 0x104a2b3c4eb0acd 0xd1c2074413868e) (w 0x10461a38410881f 0x7fa119c1c90465 0x71c0fe41ff838e 0x136e0e684da83fb)) (q (w 0x137226cc1cd09b1 0x48420c44dd839a 0x1e860e089948833 0x25024a7c64713d1) (w 0x72411749418396 0x27a61a28a64845f 0xa51cc34714f9 0x196400146578cae)))) (q (q (q (w 0x194632880028cb3 0xa329c6530005 0x19a401040038caa 0x195633680608043) (w 0x76a030c66b00c1 0x1a440ed46698d1e 0x19b634981da8cd7 0x76a347c69503b5)) (q (w 0x1b8c1a541db8d2e 0xd2e373834a8d23 0x192a31ec7a70c79 0x1eac32546938f52) (w 0x19f63cb867c8c97 0x19e2030c79700c1 0x1e3401046798f1a 0x19ce3b686728043))) (q (q (w 0x19fa32ac76d0ca9 0x1b7c33a467f8e62 0x1a0636f86808ceb 0x1a7a34ac78f0e69) (w 0x1e4432846978f1e 0x19ae3c8866a8ca3 0x1d32348c7910d21 0x1e14329469f8f0a)) (q (w 0x19b63c2866c8ca7 0x1cda36fc7850dc9 0x1d8c00146e38ec6 0x1a3e3b1868e8007) (w 0x1bd21a5c7630695 0x1c9438446e58e4a 0x195e39286568dcf 0x19c237ac72514fd))))) (q (q (q (q (w 0x1b7435246718dba 0x1b6e36e86da8d4b 0x4232cc6dd0cb1 0x78400841cf839e) (w 0x7560ea801083c3 0x420e2c1c50021 0x74c00841d183a2 0x77e0ef801083a7)) (q (w 0x4236ec81d0021 0x20b400847099056 0x1cc641c80108e4b 0x4239ac8350021) (w 0x20f400847378fe6 0x1d8e41880108e9b 0x7a2008c7b30021 0x340f440098012))) (q (q (w 0x3e00781e8801b 0x13620f4c34909b5 0xd2426e44d98692 0x7a627381e889b7) (w 0x136a26cc4e709b1 0xed450c44db89ce 0x1db60d08a6c89bb 0x247a3c2c64314b9)) (q (w 0x1c4427b478d8c86 0xd6c26a810f089a 0xbe453a87d51086 0x216430a86190a16) (w 0x106c1fe83790c7e 0x216c42884171092 0x4541a9843712ee 0xebc2a543798e7a)))) (q (q (q (w 0x11a422f86f48e23 0x11a64d28aaa88bf 0x1fd43c7cb0d0d7d 0x1bfc3da4791895e) (w 0xff43c84797833e 0x21523c8c11506f2 0x1cf43c88afb1226 0xde424c884b06f2)) (q (w 0xd4c20d839e86f3 0xce42d5479180e2 0x4541d787908f4f 0x1cf426f854b133a) (w 0xe4436a437986f2 0x1e464bb885a8dab 0x1b523d4c9a50df5 0x56455b47ab879a))) (q (q (w 0xde427085c68f67 0xd4c21a83530876 0x3400481d28fe7 0x1ecc25787f4903b) (w 0x216a415caab12d6 0x2114415882d895a 0x2b4a415c28d1096 0x20ac2e448318216)) (q (w 0x20ae3f9837909c2 0x12bc24381590fe9 0x20e61c88a60906b 0x3bc2e4483d87fa) (w 0xee42d54913884a 0x1e4631f87909433 0x210c085809314dd 0x70c0e087b50faa)))))) (q (q (q (q (q (w 0xb8c521819f051a 0x17243c888590c32 0x1fcc415837909c2 0x20ae1c88a7a8f23) (w 0x18b4530c3171089 0x12bc3fa8a65955a 0x1e442e8897710b6 0x1dac2cd4a6d8fe6)) (q (w 0x29fe180854494fb 0x20b642c863f1059 0x40c54f4ab78fe6 0x18c254fca8b14a6) (w 0x264c18484890a7a 0x1f5256ec96b134a 0x290c0cf81c1153e 0x56418b8add0d0a))) (q (q (w 0x174442984af0fea 0x2adc2f3884510b6 0x66254fc7f306f2 0x195c35d4ab794aa) (w 0x42c084829f15bb 0x1f5453d80d10566 0x290c0cf81c102ee 0x14f40ac8811108e)) (q (w 0x1ecc18486310462 0xc5c34086650f26 0x1fd4391871902b2 0x214c42584af106a) (w 0x211442d83fd0ba2 0x29b454f882d0bce 0x1fcc1bc85b10f22 0x54418340d19096)))) (q (q (q (w 0xf9c57d88548d03 0x20b6049819a8f23 0x3463f9849901a1 0x2b423f9c6c505b9) (w 0x15dc516483582a6 0x291e21a8a4694db 0x2a7e2e484370b9d 0xf2c58bc9ab0331)) (q (w 0x1c8458684889633 0x212c58dc391126e 0x125c25587f510a6 0x160258ec37906a6) (w 0x2c7e2d385ad04ae 0x29dc590ca0d1501 0x1962591c85310aa 0x2c960cd81190226))) (q (q (w 0x564317896f0911 0x17a45764b27862e 0xd741ab86e09653 0x2bf61fe8afc9657) (w 0x24bc0cc80931621 0x67c0a98a870e46 0x2c7425787f51486 0x1cea596c37910a6)) (q (w 0x65a597c1e90cb2 0x147c5444b318d1a 0x2cd632c870a9667 0x340078009137d) (w 0x2ce61fe85ca966f 0x142c59dc1eb0a0d 0x2c5c1e34b3d86aa 0x294a58bc09307be))))) (q (q (q (q (w 0x1f543fa8a5382a6 0x2cfe0cf81c10376 0x214c42a85590f29 0x2d060d38b168f2b) (w 0x2c9e2ac8391164d 0x2bfa53ec55914f9 0x216257fcb1d165a 0x190431f88551652)) (q (w 0x3441a984a910b6 0x2ccc42c4b1d95fe 0x2bec42d88550c7e 0x1e44068837912ee) (w 0x1e3a1bccaff163a 0x2a54424478f880e 0x2bee2ab8a748f23 0x27a257fc1a30f45))) (q (q (w 0x121c2448b2d881a 0x1eac3d484849687 0xf123d5c391080e 0x2ab43164b4586aa) (w 0x2d262ab8628968f 0x1e425a5c96f090d 0x299442d4791880e 0x174c2558a658fea)) (q (w 0x216c1bc885710b2 0x1fd25a6c3530952 0x16d432e4b4f8f1e 0x210c5698a651556) (w 0x212422a8103161a 0x186417187f5169e 0x12ac21d84350952 0x215c1a984971096)))) (q (q (q (w 0x214a32ecb4d06f2 0x2a5453a88490f56 0xbcc17b8b368f57 0x2c365a5862c94cb) (w 0x18b43d985b5090d 0x1e4c4b589a51697 0x56418b891b1556 0x2d3e2b885aa969b)) (q (w 0x152a2dac5b50c59 0xa6454d4b518aae 0x210c57788450216 0x2a6e0cf81c10faa) (w 0x1554577c2510b05 0x2d56081845896a7 0x2d5e1ae835713d1 0x2d6626a85d10b6d))) (q (q (w 0x1d7a5adc6f50e9d 0x2a6a5aec5670dea 0x2a6e0dd87f502a6 0x2d7e335874b0a31) (w 0x6561ad80930329 0x2d8642282991085 0x26fa5b1c68d1625 0x2c4a503ca070246)) (q (w 0x1ed43fa8b6582a2 0x2d9e0cf81c30376 0x2da62b2856312e5 0x21125b5c5590b29) (w 0x2d9c4224b4d969a 0x18625b6c63d125e 0xff422a4b6f866e 0x2dce2e88ae696e3))))))) (q (q (q (q (q (q (w 0x121a5a5c1591695 0x54c35f4b7582a6 0x2de628585a696ef 0x2d343fa4b7b8c16) (w 0xde442b865d095e 0x216c256865c969b 0xd8a5a6c84b169a 0xff42284b7d8dda)) (q (w 0x23ec242835516ff 0x1504121856a9703 0x1c4453a4b838a8e 0x2e161918b368e23) (w 0x2cda5c3ca210821 0xef42634b898bde 0x26944ae8447090a 0x25d455589371302))) (q (q (w 0x2e3600d83629717 0x2e3e1ed83c711f6 0x14625c8c09f0dc1 0x146652c860b0422) (w 0x25d448684d70b66 0x1b7c3a5875d1706 0xe4441c84030d22 0x16aa5c1caab142a)) (q (w 0x101c5c54b938512 0x6c32c86ee972b 0x2e3c206805b172f 0x151424488fb078e) (w 0x28544d283911072 0xf6c49b87011556 0x103402a8b969733 0x122447d83c7171e)))) (q (q (q (w 0x6725c7c3db090a 0x27a404f83c9003e 0x13642db840d0906 0x2e3c1c586f50e72) (w 0x1654302850d1732 0x11d44088847109e 0x18f4497846f08ca 0x2aac4d289750eee)) (q (w 0x246c3b289370e02 0x12d41a94b9787b6 0x6943fa8b998966 0xf6c5cec4cd1737) (w 0x12225cfc93712ba 0x15b44298391160e 0xf7458485aa9743 0x2e962668ba3879a))) (q (q (w 0x2e7c42a8ba11736 0x24dc4ae8aab134a 0x2e7e25a8a749737 0x13325cdcb9b1095) (w 0x257424483c7031a 0x2aac49b89a50e02 0xff42424ba18722 0x1cf45d08852974f)) (q (w 0x25745ce4ba987b6 0xe242424b9d926e 0x137c1fe8bab8a96 0x2e6c42d4bad822a) (w 0x1d825d7c84d1737 0x2e8c2634bb18cb6 0x28b25d9c93712ba 0xa0c59b4bb5975a))))) (q (q (q (q (w 0xf541e78b82976f 0x174c5574b83898e 0x155c39e88571773 0x1674106860c9777) (w 0x143426c4bbd8a2e 0xac415b85b90c1a 0x1bd439c8bbd03b6 0x18a431685650ac6)) (q (w 0x264c4e6847508de 0x2a045728777121a 0xf6c2e989751556 0x36417382dc977f) (w 0x7ec4f481db01a6 0x13e42b2835f040e 0x136c2ca859d156a 0x214434d87390a1a))) (q (q (w 0x2eb424386910dea 0x273423a846f0716 0x298c3628a29134a 0x25d45558a8115ca) (w 0xff45dd83db0c7a 0x21545df8857022a 0x214c42788471022 0x15643144bbb90b2)) (q (w 0x264c2e98bbf1783 0x12045cd4bc39556 0x211c40888591786 0x2dfc2db4b9b909e) (w 0x181442884d906ca 0x23e4123859d0a1a 0x1b7c37a875d0e72 0x2f161b78847109e)))) (q (q (q (w 0xf6c5e2838b1701 0x2e8442c89cf08de 0x25d43bb87210e02 0x213c42388111786) (w 0x2e5c1ed89371736 0x216454089cd15ca 0x11440748426972f 0x2f0e1b28b9b88b2)) (q (w 0xd341a78a7509c6 0x130c42d8baf0ada 0x142c5674bc5939e 0x2b3e58585a90682) (w 0x18a43168557061a 0x24342d88bc50ba6 0x2164555899312ea 0x2f1e2b68ba4978b))) (q (q (w 0x18a431682490acd 0x2f1c42d85d30acf 0x13341e786df0eba 0x2154423884f178a) (w 0x11bc23a8aab1326 0x2d0a5e2c85310b2 0x54c5988199002e 0xf743da81b10fea)) (q (w 0x2044427819f099a 0x2f1e29085009687 0x27c32c4bc986ca 0x11441aa81610796) (w 0x12243808811108e 0xff449b87210722 0xf3c3758839081a 0x1f545a18bc51742)))))) (q (q (q (q (q (w 0x273c23a846f08f2 0x2e5c2408847109e 0x24dc4ae87210cc6 0x15b45d94b4390b2) (w 0x142c4f94bb390b6 0x2ecc2e9860b0c52 0x2aac4c98975121a 0x24dc4ae84c7079a)) (q (w 0x8442af81da9767 0x182c314862d056e 0x100c2e98a5b0dea 0x2ecc42988391706) (w 0x2d0c26383d5079e 0x2aac4ae890d1326 0x211c427893712ea 0x2e5c42a88591022))) (q (q (w 0x2e0e1a78bc29687 0x16e25cbc10308a9 0xd942804bb389b2 0x143442884df1787) (w 0x273442985950a16 0x2f161ed8a811742 0x121a5d4c5571752 0x2f2e1fe8b07960e)) (q (w 0x137c55a835508a2 0x214c55589a509aa 0x29d442a83db1742 0x2e844298baf069a) (w 0x2ea41ed84810986 0x2d0c42b89cf10aa 0xd9422c4ba990b2 0x177c173860c975f)))) (q (q (q (w 0x167410381fb03b6 0x2ad4286835f09f2 0x28a4408884f10a2 0x2a044e68975121a) (w 0x137c53a4bcd90aa 0x1a6c39c84db179a 0x15942b186910dea 0x2eec1a68bc50aae)) (q (w 0x211c4278ba110a6 0x273c23784750902 0xf6c42c8b4310ae 0x29d25d4cba910aa) (w 0x1c1c2084bbb869a 0xf3c244834b02ba 0x20e45558ba1134a 0x2e86423884f0722))) (q (q (w 0x2cda5e2c4df1791 0x2c2c1a082f505e2 0x36c2084bcd833e 0xef453184890823) (w 0x1c1c39c84db09ee 0x13341e7834b0dea 0x18bc302830d179a 0x26944c9895d0c52)) (q (w 0x25d455589371452 0x15c42ab8847109e 0x2f14428856d10b6 0x1f545d088530e7a) (w 0x11d4232846f08f2 0xdec2d34bcd90ae 0x6ac3da4bcf86fa 0x105c1a983eb17a3))))) (q (q (q (q (w 0x16a25e9c115176a 0x2c2c5eac5ab0702 0x26944ae8ba517a6 0x214c42b8aab126e) (w 0x11d4232846f1742 0x2d0c4e78ba9179a 0x2f1439e4ba190b2 0x12242088484974b)) (q (w 0xf1c5c683c48823 0x137c5dd8bac971b 0x2e845724ba98902 0x2f3614485ac975b) (w 0x136c1de84f70a16 0x1ed438387390822 0xf3c1ee834b0dea 0x18a426385dd079a))) (q (q (w 0x28a44d2899312ba 0xdbc4ba8aab126e 0x2e9439e885b10a2 0x211c42785390ada) (w 0x10462ab843f10ae 0xd4c314857710b5 0x2e962ab8429085a 0x2144278818d0795)) (q (w 0x10b45d2860b1792 0x13541ea83cf170e 0x12242a084c701b6 0x28544c9870112ba) (w 0x24dc52e890d134a 0xe4441c89751556 0x213c2ab841110a6 0x2ed2208c43f108e)))) (q (q (q (w 0x26944ae84c7079a 0x2e842088aab126e 0x21545a1885710b2 0xa245ea44f1975a) (w 0x257426383dd0f6a 0x215420884f1126e 0x21645a18ba1175a 0x2e1c2168b7a89e3)) (q (w 0x36c1e683d5079e 0x26944ae8489098e 0x25d45558937121a 0x13c442983911072) (w 0x211c427843f0822 0x21545d08b4310b2 0x137c5804411975a 0x122402a83ca89e3))) (q (q (w 0x13f400e89e90c9a 0x208439c84db0896 0x257426383cf0dea 0x260451489a50e02) (w 0x10244ba8aab126e 0x2dee1ad8b8b07fe 0xd3c1b784f110a2 0x213c29c856d0e7a)) (q (w 0x2d0c42b8811108e 0x2e2c1fe8bad10aa 0x2e965d084111092 0xd7422580170795) (w 0xf541e78a39175b 0x12242a284c700b6 0x269450a870112ba 0x25d455589371302))))))))) (q (q (q (q (q (q (q (q (w 0x155c5d288530722 0x21245c58811109e 0x21425d2cba10822 0xdbc53a8b7b09be) (w 0x213c29c8115069a 0x215c2408811108e 0x7a25bdcb8b07fa 0x16c1e5854706b6)) (q (w 0x1ce45d6864d00aa 0xf541e786f51042 0x1c044ae8489098e 0x24dc4c089a5142a) (w 0x214c1c889751556 0x10241ff8ba516f6 0x213c20888491716 0x2e845a18811108e))) (q (q (w 0x2d0e26f854a8823 0x2dee2f684170b8d 0x19625c5c5ef0b91 0xf241e28059002e) (w 0x112c06b84129743 0x14844884ba5888e 0x15044294bb58e7a 0x2e941aa83bd176a)) (q (w 0x208439c870503d2 0x211c42783d50dea 0x2f4e42b855710a2 0x2f5e4ba890d0a31) (w 0xd2a5ecca211749 0xff4383811506de 0x211c4278447174a 0x106c08a4bdb90ae)))) (q (q (q (w 0x3742074bdd86a6 0x4525efc5b90b6e 0x13625e2c41d178a 0xe642a54be18e72) (w 0xc840064be38ade 0xf1402c839697cb 0xa242d74be78792 0x2bcc0918aa697d3)) (q (w 0x2bce0818196954f 0x1d725f5c35508b1 0xa241a0469f8d3e 0x18b4171830d17db) (w 0x2fc652d85d317df 0x216c25381a50fe9 0xf743da8bf117e7 0x264c4ae819f098e))) (q (q (w 0x2164555893714ba 0x2b9442a84111096 0x8441b78b5e97e3 0x183c52f8249056e) (w 0x213c314862d0c16 0x297e42888591022 0x2d0c5afc39917b9 0x2ed64888bb50a42)) (q (w 0x297c1aa85dd17b5 0x212c42c84df176a 0x215442888571092 0x157c15b865a94bf) (w 0x18b430582110ea2 0x243452c8bd70c52 0x2ed6555899312ea 0x2ed42ee8bd31725))))) (q (q (q (q (w 0x20444278a5f10a6 0x2154424841110b2 0x24344c08bf115ca 0x2aac4c98a1512ea) (w 0x1ed41e783d5079a 0x24dc4ae84c707ba 0x264c5f78a5894bf 0x2f625dac19f1556)) (q (w 0x297c1ad8bb50bba 0x104442c8847109e 0x2fc457288551092 0xf544ba898114ba) (w 0x131c1ee87b5079e 0x29745f9893712ba 0x80a52fc4111096 0x13fc2284bd38062))) (q (q (w 0x10745e28a8917af 0x28940b584c0978b 0x1154553839d0983 0x138408a834d069e) (w 0x215c20e85c7178a 0x187c5da85d10ba6 0x131c1e68a5d0986 0x128a5dac93712ba)) (q (w 0x2d842de4bc59792 0x2f6e1b2845097b3 0xf743da8bb517e5 0x24dc52e895d098e) (w 0x297c42c8ae510aa 0x45252fc4111096 0x4525dac4f1069e 0xa644fd4bef97b6)))) (q (q (q (w 0x5ac3fa8845062e 0xe7442184950296 0x174c57c8ad7137e 0x159c3338bde93f7) (w 0x1ce43af870509b2 0x2f422b3c6f51042 0x25741c384cd07e2 0x16dc101877b0096)) (q (w 0x148426a893b0a0e 0xf3c1a98bc906ca 0xff420a85670746 0x211c427853913f6) (w 0x212c237846508ea 0x174c2c284790faa 0x5343fa456789de 0x27c1a9864d0942))) (q (q (w 0x52c1e5805114a2 0x2b5c5798355137e 0x211c57c845508a2 0x2e8c5c646679022) (w 0x1bb43828bdf0a76 0x155c2ae86911042 0x1ddc4c987010c52 0x214c4ba8aab126e)) (q (w 0x211c42784ef0ace 0x174c237846508ea 0x12344fd456790ae 0x174c31485570a96) (w 0x15745108bde8ddb 0x18a4376885309ae 0x25d455587771326 0x174c2b3885109c6)))))) (q (q (q (q (q (w 0x212c423884f10ae 0x159e237846508ea 0xe741a6834f0981 0x199a260c41d022a) (w 0x40c266819b077e 0x67c567466788aa 0x157418688210cce 0x213c314862d0aae)) (q (w 0x24bc2378475108e 0x264c4ba890d0c7a 0x24dc4ae87011556 0x2b4a333c45106ca) (w 0x174430485cb051a 0x1dee5238b008ddb 0x214c376866709c2 0x40c4df88430982))) (q (q (w 0x107457c845515ae 0x273c261861f0ace 0x216452f84111096 0x141c10982028acf) (w 0xd942908bd51276 0x114a333c56d0946 0x12342518bcf140e 0x199c271854b073a)) (q (w 0x37459a46678ada 0x7e42db85b917be 0x13dc27e80510c0a 0x2b5c1aa89bf1086) (w 0x20444238af908a2 0x1502376c46f08ca 0x1bac334838d0ac2 0x7c402886590c9a)))) (q (q (q (w 0x48c42189bf0536 0x13e41aa835f08b2 0x16f430285d709ee 0x1bb41fe841f0b6e) (w 0x11d44088847109e 0x11e43ea884b08de 0x2f14028c85109ae 0x2aac5148777142a)) (q (w 0x199c42984e512ea 0x11e43ea89cf10ae 0x1044425885914be 0x16ba2b0c56710b6) (w 0x272c31980931612 0x254427081a50b8e 0xdec1be83650fea 0x114425184a70206))) (q (q (w 0x216c2b0841d08aa 0x104442589cf0ace 0xd94251456194be 0x2fca333c4510acf) (w 0x211c4278539177e 0x2164208884b1022 0xf6c49b895d099a 0x1bb642b856110aa)) (q (w 0x16ea4fdc5d31781 0x2d844218ad30c12 0xff42b384590206 0x104442589cf0cce) (w 0x216c4ba877714be 0x215c376885313f6 0x158442a8aab1326 0x1bb4429805110b2))))) (q (q (q (q (w 0x297c20889cf10ae 0x25d43bb8a2910b2 0x2892028caab142a 0xe243fa866782d6) (w 0x2a9c1aa88fb034a 0x14420e845508a2 0x24dc380895d099a 0x273c2b0885507b6)) (q (w 0x14652f84111096 0x160a208c389078d 0x155439e8251069a 0x17222b0c4df1686) (w 0xdf428146ed8ba2 0x2de427b49cf8a12 0x281e04c86e093f7 0x137c5a183af14e9))) (q (q (w 0x297e1b484589443 0x65a567cbcf08a1 0x15b45674af392ce 0x2be62df8a74959f) (w 0x26fa584c5bf0c75 0x29d24dfc1230242 0xc5c5a34b099612 0x21642e9849d0fea)) (q (w 0x216c42b8051109a 0x121c17f862c966b 0x1ddc4d289930b76 0x212c20389751556) (w 0x215c2e98849166a 0x2cd6422885910b6 0x134a5b0c5890c19 0x28fc31e892f16ce)))) (q (q (q (w 0x213459a8379069e 0x8d25b3c84500a2 0x5440ce83090132 0xd6c55a4b8d958e) (w 0x1a945c64ab590a2 0x15942b185dd0dd6 0x19944c9862f0c5a 0x14e431e8aab125e)) (q (w 0xc5c5b388550f2a 0x211c427849d0fea 0x2114424885b10b2 0x213459a837906de) (w 0xe245d34b8d80a2 0x2e9e2b08bb51747 0x165c11d82070cb5 0x29d42ab8583128a))) (q (q (w 0x135426d84fb0e76 0x214455a835b0a1a 0x20444278539174e 0x2114424885b10b2) (w 0x2cd41bc834d0b62 0x2e344258051109a 0x264c4d289751452 0x215454089cd1556)) (q (w 0x29fc244494596ce 0x214c3ca83910ab2 0x212c422885b128a 0x2aac50a89a5171a) (w 0x27a23cacb6710aa 0x12140ae89458232 0x7a253fc487089a 0x24444284b358d2a))))))) (q (q (q (q (q (q (w 0xe441ad885316cf 0x1ed404983c70792 0xf341f7838106f6 0x2e9e2b18594971b) (w 0xdec5cd43d187a2 0x2c7a5dfc34f176b 0x2dc25e0c34d0a42 0xff42dd4bc58206)) (q (w 0x197424c8b4c97a3 0x1fd25a6c051109a 0x2134530c49d14c2 0x2aac4c9862d00a2) (w 0x216c42b88590ba6 0x2fc65df84d297bf 0xd3c5ef84bf0376 0x21343ca8b4d069a))) (q (q (w 0x26945834b4d80a2 0x1074583c84b1556 0x134c1bd845107fa 0x21343ca8b4d06f2) (w 0x26945ba4bdf80a2 0x40c4e54bf38d0a 0x24c25f841d08aa 0x67c0dd81c30f6a)) (q (w 0xde41a6834f17be 0x1444268795169a 0x1e3c5f888488f2b 0x12c424d87f51096) (w 0x144426879512ee 0x1484271478f90ae 0x2d362b6895114ea 0x100c206810913d1)))) (q (q (q (w 0x54c2438489032e 0x204442781bf0faa 0x2a6c42541bf833e 0x21343ca878f0936) (w 0x1e3e42c885700a2 0x21343c7896306f1 0x1d6c47c4a9b80a2 0x136c1e286950716)) (q (w 0x187c42c8ab506b6 0x21443c785b10f2a 0x21245bf8b06956b 0x16542ce8247156a) (w 0x214c48888510a1a 0xf341c0837b1636 0x12c43fa885909a6 0x1e3c1bc849b1096))) (q (q (w 0x257c3ca8051109a 0x2a6c42a8a81139a 0x2ad65c4863a9537 0x402583cb8d06f1) (w 0x2c6e0a3814901be 0x102459889450911 0x26945bb815307fe 0xdbc408884f1556)) (q (w 0x212c25887f5033e 0x1e3c1bc8a9b0936 0x1e3e3ca8051109a 0x2cc44a2cbc5090d) (w 0x67c55589a502a6 0x126c42584b10fea 0x1e54028884d1536 0xd4a028c78f1092))))) (q (q (q (q (w 0x28c23c7c4a50942 0xee457747958a4a 0x185a54dc54b0aaa 0x1bc44104aef8ba2) (w 0x2d6c28d46f197ce 0x140401a820296ef 0x2ccc42a40358a06 0x1f525c4c3cd07b6)) (q (w 0x6bc30d8b8d85f2 0x14449b895d099a 0x18cc5f44bdf87b6 0x21543da852b0c2a) (w 0x13341e683db07ba 0x2fa649b895d00a2 0xfd25facadf0069 0x16a42d38219176e))) (q (q (w 0x102c089844c97ef 0xd6c563844c8817 0x2b1e1fe88511092 0x28c45fcc52b06a5) (w 0xf541e78a0697f7 0x111c1e283cb0802 0x281e1ad8bad0816 0x2f0a5d6c06f0471)) (q (w 0x11742634bc38a4a 0x117404c8b9097fb 0xd6c2058a070796 0x28c2503c3cf07aa) (w 0x2e4628f8aed0876 0x15c45d64bff80a2 0xe242a58555092a 0x213c4248ac7140e)))) (q (q (q (w 0x214442b8811108e 0x14ac5184ac789c6 0x28bc54a4c01869e 0x2f8c5638c011807) (w 0x25d44c0805109c6 0x2b1e5ff8a8112be 0xd045ffc1850291 0x1f543c7804705f2)) (q (w 0x6a458587f50f6a 0x13340cf81a50356 0x24dc4ae8051158e 0x2c2e2b785a6958f) (w 0x3ec602c5fd0c31 0x1e3c02382f90292 0x1fd43da87d50942 0x67c0d281ab0352))) (q (q (w 0xf6c49b895d099a 0x21340288ac710aa 0x86459b4ac79096 0x302617c861a980f) (w 0x302e10c8281166d 0x6945f44c0d97aa 0x2fa625184a70fea 0x2b1e426884b158e)) (q (w 0x3022607c51f17e9 0x16543ea8c118a16 0x246c48f87650352 0x2dde1078b769827) (w 0x2cc406c80990c99 0xa4c2dc4c159396 0x1a9432d82330bb6 0x18a2119c811109e)))))) (q (q (q (q (q (w 0x144411986eb0bb2 0x150c2ca859b047a 0x15641ca838d0e5e 0x213c42a8b2307b6) (w 0x1e4c3b284d7108e 0x28544ba87771236 0xf12119c8531556 0xd6c3898701140e)) (q (w 0xc410a82028e5f 0x1a72503c4590a0a 0x82c00e81fb0cae 0x102c561844b072a) (w 0xd6c39784f709fa 0x135c4088847109e 0x156460941fb8e26 0x1445c48c0f10aa))) (q (q (w 0x82e42d885309ca 0x117437a874f0f35 0x1cbc0fd838d08c6 0x2044423884f06b6) (w 0x40c60a41fb89ae 0x20841aa835f08b2 0x142c1d183d509ee 0x28c41a984cd0bb2)) (q (w 0x10d40d285b70b7a 0x1e3c54a87f507fa 0x1ddc0fd88491802 0x25d42c287271452) (w 0x135c119891b126e 0x211c427820b10a2 0x215c02886011022 0x2b1c5f4885b10a6)))) (q (q (q (w 0x2a420fdc84d1096 0x165442a420b8732 0x28c2119c50b0a56 0x2c4a34ec34f0702) (w 0xf7c588472f925e 0x27c32c86f69523 0x102c1e48be70132 0x2a2c422440b86b6)) (q (w 0x102c42484590206 0x21540cf83d11522 0x3004269850b06fa 0x2044423869d1462) (w 0x1d9424e87f510b6 0x1c4c38086631236 0x1e544288857126e 0x212c24b84990cba))) (q (q (w 0x102e29c805103f6 0x215454885590465 0x1a745188c0109a6 0x246c3b2885b10a6) (w 0x212c24b84990cba 0x8ce205805103f6 0x102e4ba87770b6d 0x212c0fd849b0465)) (q (w 0x8ce1fe8a5083f7 0x121c1ae815d13d1 0x298c389872114fe 0x101c408884f126e) (w 0x216c5ca845d08c6 0x29fe426885703f6 0x17dc1a88b4917ed 0x2bb4518861b0ba2))))) (q (q (q (q (w 0x16e2548c85b0a3e 0xa642e88489161e 0xbe4422861902c6 0x6a42ab87d51086) (w 0x21541ed84cd1826 0x1e4c3938b831522 0x1ddc49b87211236 0x213453f884912ea)) (q (w 0x1440fd848110ae 0x30045e58a949523 0x7ec49b872100a2 0x16541c48b50958f) (w 0x186c0b1850b0912 0x6a43ea82f9108a 0x2b1c42a83db099a 0x1d943908a9109c6))) (q (q (w 0x212448d89370e4e 0x1440fd884d14fe 0x25164a2819694ff 0xd741ed8ba10899) (w 0x36457689e910aa 0x13642db85bd0ba2 0x1bac203881109de 0x213c1c586f50e72)) (q (w 0x28d42ca4a91908e 0x264c39689cd0c52 0xb342fe47298e52 0x28d656f8b368e5b) (w 0x2a42563c24b15e9 0x121c242846308ba 0x1c4c3908777172a 0x101c49b89750e02)))) (q (q (q (w 0x14e442b81fb00a2 0x17d46054a91909a 0x147c57685a90c36 0x186a57ac0510ada) (w 0x2e0c5ce4b0f94ca 0x7ec54888490902 0x29fc57a885507b6 0xbdc30d4a91909a)) (q (w 0x2c46022814695eb 0x1c425a4c5f5166d 0x142c58747118ada 0x2e562ab85750b2a) (w 0xf6c02885311739 0x1442fa8b37161e 0x138c5dd8532973b 0x2f7c5cf87f49777))) (q (q (w 0x2e545ce81e31776 0x138c388885507b6 0x7ec48d87650902 0x1444268a7f1522) (w 0x18545268bba973b 0x21541ed8b95173a 0x138c48d87650e22 0x1444268a7f1522)) (q (w 0x2eaa53fc1fb0902 0x147c27189370e42 0x19741a8856f1462 0x101c0288a7f1802) (w 0x1972548c1fb10ae 0x2f625cac34f06a2 0x12141c4854b09aa 0x1e5432e83b9080e)))))))) (q (q (q (q (q (q (q (w 0x24dc4ba87770e42 0x7ec53f8051172a 0xf5c4f4479590ae 0x2d4431485950bb2) (w 0x113427d80d3003a 0x1e5442884e306b6 0x28a424384850712 0x1d943c987130e42)) (q (w 0x142c48d893712ea 0x213c5488a3110aa 0x29fc5ca80511022 0x7ec42b840710b6) (w 0xebc271854a803b 0xdf432e851f0ade 0xebc27f854a87af 0x2e6c1be865d0772))) (q (q (w 0x2e5451881fb0902 0x29fc028801d1092 0x14cc0f285fc8cbb 0xdf41eb865d146e) (w 0x744248a311736 0x2e5402881fb0902 0x12c4387401d94fe 0x7ec49b8721080e)) (q (w 0xf5e00e8a7f10ae 0x2e6c00e837d12ed 0x29fc5ca81fb0902 0x254232ec3d71092) (w 0xf7c37f470f947e 0x67c3fa81bf0f6a 0xdbc5df84d30962 0x24dc331872112ee)))) (q (q (q (w 0x212442b81fb0902 0x1974387885507ae 0x7653f8b95003a 0xf6c2ac85b315cd) (w 0x20e41c888551646 0x6fe429885703f6 0xd6402d855d0dc1 0x13dc2a3854106be)) (q (w 0x6fc28f885109ae 0x1c845148a150912 0x25d45558403081a 0x211c4278839126e) (w 0xe4442b80511022 0x6fe28581fb10a6 0x155c2ac8bf710a9 0xd442e885f70c52))) (q (q (w 0x28c430a861b069e 0x214c028891b0f26 0x74426885b037e 0x101c1b88b8e837f) (w 0x215447d883915ca 0x204442384ef0a3e 0x1c04426839100a2 0x7442989370e42)) (q (w 0x20e21ebc85703f6 0xd541ad884916fe 0xf5c42884d709ee 0x214c42b89751452) (w 0xf5e28581fb003a 0x2dda206c5791469 0x23ec2cd859506e6 0x155c206885507b6))))) (q (q (q (q (w 0x13bc3008847109e 0x14041e68b44881b 0x10345c088550b4e 0x21245c183530746) (w 0x1c0439084070806 0x246c49b88390eca 0xe4427288570902 0x21340fd801d10a6)) (q (w 0xf5c30a85f50be6 0x21120dfc1bf00a2 0x18542e885b90606 0x1ddc50a84890a8e) (w 0x24dc4ba8aab0e42 0xf5c0df885109ae 0x214c1c8885700a2 0x18a20dfc1fb003a))) (q (q (w 0x2c8c3c988390b66 0x7ec1c888571236 0x7442988550ab2 0x2e540288a310a3e) (w 0x21221ebc85b037e 0x10361aa835b1736 0x28fc2a0855713f6 0x2aac5918a29142a)) (q (w 0xf5c42884d712ea 0xe4442b848110b6 0x2e540fd801d10a6 0x6fc4bb83d7837e) (w 0x13945fa80510a4a 0x15aa2d9c051003a 0x161c121879b0d3e 0x15042a383770752)))) (q (q (q (w 0x28a450a83c509ee 0x24dc4ba8aab0e02 0x16cc42884d7081a 0x6fc5ca83d70c3e) (w 0x213c00e88530722 0x7ec24080510c02 0x100c596401d90ae 0x7ee2b78b92837f)) (q (w 0x11421ebca3f1615 0x1ed22d9c11506fa 0xf341ee85ab0506 0x1a7e20e85b28cbb) (w 0x15862928b5f0ac1 0x133237fc4df17e9 0x155c31d4795897a 0xb141938b3693f7))) (q (q (w 0x29fe0858196946b 0x21542e3855916e5 0x2a545c4851f09fe 0x216c429850b06fa) (w 0xecc1a94a9188a2 0x2daa573c3651666 0x20f42e34b0b87b6 0xf344f94b2389c2)) (q (w 0x1c9c3c984c70c52 0x2bb42e8891b13e7 0x14457288550a3e 0x155c5d44b2d909a) (w 0xf6c585859510a6 0x24dc42a87650e42 0x144285851f1236 0xf125a2c84d003a)))))) (q (q (q (q (q (w 0x36c5c383d506e2 0x20e42ae84890856 0x155c5d488530722 0x1c8430a85d10c52) (w 0x246c49b87930e02 0x742d88847109e 0x2d14596884d00a2 0x2d465918852965b)) (q (w 0x12da5afcad31085 0x14cc5b5c34d069e 0x293442d8b2d0902 0xecc2d5453380a2) (w 0xe242a88a650496 0xff420b848506a6 0x14ac5a881150e7a 0x14400e86190a66))) (q (q (w 0x2cb449b87211092 0x67c1a0453390b6 0xf6c2ce84cd04de 0x16fc5d5473d861a) (w 0x2dce08a8b5187fa 0x20e45bbc3fd1529 0x21542958b7310a6 0x18a431685570e7a)) (q (w 0x7429985d10c26 0x1c9c424884d00a2 0x1c8448d87930eca 0x216c2858b2d126e) (w 0x24dc3908b508a67 0x18a42ac88530aae 0x7448d87930ba2 0x4541a684b6965b)))) (q (q (q (w 0x12042ac8853165a 0x18542e886290bd2 0x1e4c028801d0a66 0x2dca596c85b1236) (w 0x7402885eb181a 0x10ac1b88b8696a3 0x2eda5bfc4c7078a 0xf742d787b50432)) (q (w 0x36c5bf8219879a 0xe4441c855d0912 0x2cb442a8b5110a6 0x17442f586290aae) (w 0x1c8429986150c36 0x24dc39387930e02 0x16c4423884f1236 0x213442d8051003a))) (q (q (w 0x11741c586f48a67 0xff4223848508c6 0x14e426d85c70e72 0x1b82596c4d50b62) (w 0xf541e780550032 0x12241e583ff0812 0x1c041c888390daa 0xffe1ad89370e42)) (q (w 0x215236ac52b16e5 0x18b42ab86d50e7a 0x2cb42e886130c52 0x13dc27d83ff10a6) (w 0x1c4c3908a2906b6 0x214439387650f26 0x2d1448d893712ea 0x2044423884f0a16))))) (q (q (q (q (w 0xffe4268051003a 0x2e3236ac61500a1 0x2154572873d88ce 0x155c028861b16a2) (w 0xffc36a85d10c52 0x1c84426891b0f26 0x11045604b2d926e 0x18a42ab89f30b4e)) (q (w 0x20e42ac88550f26 0x18a459688530722 0x1e4c38086d50ba2 0xffc426891b126e) (w 0x2a421ffc85b0a66 0x2082299c41d0d3e 0xf3c23881f9182a 0x13343ea82dd05be))) (q (q (w 0xdbc42888430996 0x4545f78aa7137e 0x2044423884f0982 0x115408189750cbe) (w 0x14cc30d82e3083a 0x246c39383ff1096 0x456028801d109a 0x13842e7828d16bd)) (q (w 0x214c2ac885515ce 0x17a41718629022a 0x14cc30a861b0ba2 0x107422884550206) (w 0x212c42d884d00a2 0x246c3c9801d07fe 0xd6c38d8be2822b 0x147c295885117ba)))) (q (q (q (w 0x158442841f98a16 0x1b7c3798be706b6 0x2b941e88bfd08c6 0x14e40fc885507b6) (w 0x21340288847109e 0x741ff884b10b6 0x1c0448d87650e4e 0x21244ba8a29126e)) (q (w 0x111a0fcc50b022a 0x18642e383fd0e7a 0xd6c00e884d00a2 0x14ec32e83c48983) (w 0x17ac3148b370aae 0xd6c27b84c10ba2 0x147c296885109c2 0x7e44298b0b10aa))) (q (q (w 0x213400e80510a16 0x246c3c9876510b6 0x28a449b87130e02 0x7e608a884912ea) (w 0x13061aa835b16cd 0x174431485630de1 0x2b945fe84630c2a 0x144423884f07b6)) (q (w 0x1c9c1ff885b109a 0x24dc380891b0f26 0x21240fc84c10a72 0x29921ffc01d022a) (w 0x16a41e683c5158e 0x174431485570b4e 0xffc42a86150c36 0x7442d80510982))))))) (q (q (q (w 0x24dc380891b0f26 0xffe0fc81151092 0x1442ac8a330c51 0x7e448d879310b6) (w 0x131a1ffc3ff10a6 0x18a42ab82190e7a 0x185430d85d10bd6 0x21240fc83ff10aa)) (q (w 0x246c3938793022a 0x216c4268051003a 0x7e604180c4822b 0x169c2d68571180d) (w 0x165451a89fa8433 0x21341ed891b0eca 0x18542858619149a 0x14408a801d0bce))) (w 0x13062bc863a87ff 0xffc42a8a65146a 0x4542f38619149a 0x8ac051003a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,16241393710),(16,127242025229758921382625287),(26,127558852821160),(36,954875282531164297),(39,515043509127709532471063355532),(40,16644046894),(48,126033247002113479417102347),(50,6494024117452704669832),(54,129207784038539),(104,1094501168389357614),(138,15033434158),(201,36572035410388215885144078),(202,31133086873864435642056721),(223,284756435538809090376894529542),(226,80273610948643),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(244,194621209362531),(252,53199119357155448965939336),(253,1085496716772876433),(254,10847144907794660253702),(255,10847144912192706764806),(257,11275657350),(261,1139539913509396685),(268,72846451646445526441164846),(270,900821639964467334),(279,2170465435547780508135207559380998),(281,120410281820243),(282,10994736874783114616842),(283,10994736881380184383498),(284,11544125578),(334,11289668611578937106450),(335,11289920813158069854226),(336,11289920815357093109778),(338,12081062034),(339,16241819827),(340,133052988022930),(341,16241811602),(357,12684796050),(421,14794739153262386675778),(433,12027736550504451858438),(444,133605763907630),(459,12175328519691929477130),(488,13577380167729594302541),(491,8892389116998885998797),(517,576524531696156754),(518,8929206032949335089198),(519,12470404365078758055954),(520,183632065593358),(521,12470512453668838203410),(524,118211795427475),(559,122408203798455938494070850),(564,2842752),(593,16980336840),(605,138553499271324),(606,3023201),(608,1139544862318100653),(620,194620672491619),(621,194621209395299),(622,1067481768574460076),(624,15705358563),(625,16242229475),(626,16242262243),(632,76171477315286115515269330),(647,9187573055373639852232),(652,7627077366491404415415201427030088),(653,13282196222757367775272),(654,13282196226605859799080),(691,1139537714016346311),(692,2515288693821595292415957181939761),(693,13429788193594314162220),(729,8966176093842808913966),(730,114852675792885822152736819),(738,12416606354),(752,13724918087124272185396),(753,13724936101522781667380),(754,13724936103172250435636),(798,3539072),(805,14905550244087023403104),(806,14351864145614343323654),(807,2941243),(808,14499438098204019736582),(809,14647012050793696149510),(810,128451098641342737766514699),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,3449143),(816,31435871654542306642804758),(817,3514655),(818,3547451),(819,8966104026352293486731),(820,14315123789751604543522),(821,14499591230488700059682),(822,14647165183078376472610),(824,3350797),(825,3481873),(826,3547409),(828,3449113),(830,3416349),(831,3514653),(832,1414163272303001629),(833,3383583),(837,963869287847886934),(838,2351232),(839,14794739135668052885538),(840,14499591248083033849922),(841,14757976291497346990176),(842,3187043),(843,3186987),(844,139104933011640),(846,1135044011537080521),(850,3350827),(851,3023151),(854,2482304),(856,11179303431549678649392),(859,3186995),(863,70374851756058),(866,3547447),(869,3383611),(870,2580783),(877,3350845),(878,80273610948675),(879,14647165200672710262850),(880,2028448957264014187361744988487686),(881,3285347),(882,3318091),(883,3318099),(884,15101198513),(885,15052993570294320398402),(886,133605830836341),(890,14942313105852063088706),(892,3023183),(895,1121529913650512103),(896,3514703),(898,3187027),(900,80273610948709),(902,3383639),(903,9335137998015416770772),(904,1139543212648317146),(905,3514711),(908,3383643),(912,3514715),(914,1035908187906162790),(916,106696890636069211388870736),(918,1135041812513849533),(919,238046415110161),(920,1089951383434608754),(922,1080944184179867760),(923,702641815480746012),(927,3121521),(928,16645005501),(929,13023977843319485825112),(934,1116972981198831736),(937,2973999),(938,2974043),(945,1053922586415644778),(947,14020628948305098670140),(949,3022976),(950,3210003717241516040217),(951,133605361377430),(953,38690238458685894813351992),(954,3039535),(955,3449203),(957,1135043461848514770),(962,68725987016736),(964,11179190810219624415279),(965,3088737),(966,68725986951200),(967,14698479773),(968,69520983161135289057566766),(970,1661898637754105888),(971,7932825110408541634606),(973,7302553858654636807934968194465862),(974,132506990682320),(975,190221619118139),(976,1121520012542247048),(977,360326455244308497),(978,576509136654090262),(979,132506990543009),(980,2842959),(981,2631801030759293760303060935603258897973600302),(985,11585118278274758623261),(1001,684627416971264024),(1017,1950089428668399638),(1033,1396163716999209010),(1035,80273610948662),(1037,80273610948666),(1038,810746350761476242),(1040,14315123807345938333762),(1042,981864992377716826),(1044,1008886590141939808),(1045,481935191867392022),(1046,157232310435857),(1048,576491542320398361),(1050,10551947485560401297437),(1052,70375925571666),(1054,116007067541595),(1056,1135006073687965820),(1146,133605361377478),(1147,1008885488952279089),(1148,13429788191944845393964),(1149,1504264404458881094),(1150,196819561537603),(1151,196819561537571),(1152,1360113478899417105),(1153,3383655),(1154,16624574910307145563291670),(1155,2941231),(1156,9150621011627119288416),(1157,1288079525166710806),(1158,3449209),(1159,123151745507355),(1160,1094503917638443206),(1161,73753441132045579415355603),(1162,126458467762203),(1163,1292603468309790752),(1164,194065949966350),(1165,3383424),(1166,576527279736946744),(1167,70375254392864),(1168,2891904),(1169,576514084523606048),(1170,3088743),(1171,3481959),(1172,1914086473058533414),(1173,3088512),(1174,1418664672638681126),(1175,3547423),(1176,238046415110158),(1177,11142297321521979711530),(1178,9039999100585275711690),(1179,3506304),(1180,2482463),(1181,118210788794503),(1182,1288079525166710798),(1183,11142315338119512449038),(1184,282280554095039643588122443794),(1185,1135043461982617785),(1186,12766435046704044834842),(1187,118211527385238),(1188,8892375605098747134086),(1189,166578159304718),(1190,1288082823433101326),(1191,13872496542762679066649),(1192,1139543212648366288),(1193,1139547611231568050),(1194,1139543212648317130),(1195,103914385932346),(1196,761196308224704648),(1197,963850593868234838),(1198,3514721),(1199,3481935),(1200,2744448),(1201,132506252288160),(1202,2744623),(1203,1292603468309725216),(1204,2842939),(1205,3416379),(1206,2580767),(1207,3121499),(1208,1134987379708313724),(1209,2028448957264014187371642338213922),(1210,3440768),(1211,16980385992),(1212,3481903),(1213,1414228693312036890),(1214,2810167),(1215,1292563883072208918),(1216,3449175),(1217,2810143),(1218,3247018808625516986390),(1219,2547999),(1220,3122240455364105195389349438561857214248787978),(1221,576487143736918030),(1222,3547439),(1223,1950085030084919310),(1224,1117015867252219958),(1225,3416445),(1226,1121484278414344328),(1227,2580791),(1228,18136064257745605194104854),(1229,1139547611231699122),(1230,1094504467595583658),(1231,3383631),(1232,2892111),(1233,139104395993297),(1234,3416411),(1235,1013424823445880886),(1236,139104933011688),(1237,2744607),(1238,157785287868430),(1239,9187528005075795230806),(1240,136354475286653),(1241,136355549806721),(1242,1139543210836205744),(1243,136354475286582),(1244,1135039057694302232),(1245,2941263),(1246,13208413754460270542886),(1248,1117019166458519654),(1249,1771099121151471960078),(1250,132505111175335),(1251,9150670557827942449320),(1252,126454307012635),(1253,70370891841550),(1254,3481969),(1255,127008761258150),(1256,129206173802669),(1257,94905289007684416478355482),(1258,136351858401432),(1259,132506721845357),(1260,1035947767102824487),(1261,284753715308032908034016755734),(1262,1670866251771428886),(1263,16926990841658739207225358),(1264,1400645325454360590),(1265,16616688732438838669006218255830958086),(1266,2028404384168011861222355525255174),(1267,13873000952519625441336),(1268,247615514018863101733507317766),(1269,3416435),(1270,35063091961344752762634262),(1271,11142315338119445266446),(1272,13651153631026661179442),(1274,136347495784491),(1275,13208332681418425950255),(1276,3121467),(1278,8892393616199057277072),(1279,1661854653933207566),(1280,113643749955255696299327544),(1281,1139543212648317098),(1282,1666466560019808306),(1283,8560329705974398501049),(1284,936859236700323945),(1285,12507342870528068485154),(1286,3481963),(1287,2974011),(1288,11585073225236054728730),(1289,13355929156954310008879),(1290,3416427),(1291,2974007),(1292,132505111470256),(1293,1950091627960090666),(1294,1085497268072218825),(1295,1661854653933240334),(1296,1094504467595583706),(1297,14020102025498623565884),(1298,1094495120404332698),(1299,111225898334040836727767088),(1300,3449191),(1301,15101288648),(1302,9150670557827942711496),(1303,14161641672),(1304,1135044011537268948),(1307,1121530463741853896),(1308,2028466291749516060052333485178886),(1309,6383294111765882896523),(1310,14430150806),(1311,132506252378321),(1312,128107333427404),(1313,15101173920),(1314,136905573728361),(1315,16309305557),(1316,133605831172309),(1317,136905573867689),(1318,16712106153),(1319,9664118799),(1320,120410617782426),(1321,10551947485558857768985),(1322,2842911),(1323,576493741612089370),(1324,576527280542253112),(1325,4722929499351238246456),(1326,70375254458400),(1327,127008022642823),(1328,1013430321070710830),(1329,563003285842837578),(1330,136901614207022),(1331,127007620407462),(1332,1099011915513651410),(1333,1292566082363932698),(1334,76473708761179823231574216),(1335,2066283061724913516558),(1336,138554371817644),(1337,132506990739625),(1338,1062978719844090060),(1339,13356005721448725102666),(1340,1121528813870252208),(1341,409868251980627990),(1342,4722929494952654798896),(1343,1288059732145422361),(1344,3473536),(1345,576522881959002192),(1346,132505111232617),(1347,190222692999197),(1348,1135039612953886928),(1349,1288061931168702486),(1350,7933050323380293140618),(1351,702645114417455128),(1353,1585337445162688544),(1354,126458267320520),(1355,134156727762995),(1356,1292563883072307222),(1357,1135039063265132746),(1358,1067482312961105966),(1359,133605831123122),(1360,13577380161132188991585),(1361,1085494518957285542),(1362,12987084341976047886368),(1364,576510784042172438),(1365,3408000),(1366,3121280),(1367,70377133736044),(1368,55616491349509745386070151),(1369,4722911482203815600216),(1370,76473524271197995838799918),(1371,190767415115790),(1372,98416492470406),(1373,9003105598138634920070),(1374,13208990287230585815110),(1375,1121528814205984976),(1377,576509136654090295),(1378,15906537672),(1380,576493191252230170),(1381,123709018022033),(1382,114852675792889122365710425),(1383,9335137998014275797193),(1384,1288077325875019802),(1385,576491542320398358),(1386,576529479028400157),(1387,14430126215),(1388,13208413754460270772294),(1389,1950088878576943126),(1390,11326598117525976858630),(1391,136904701657257),(1392,119861130453138),(1393,70375254458448),(1396,8560329705974331408583),(1397,1044962122311319752),(1398,136905574195431),(1399,136904768422005),(1400,1414180314733232170),(1401,4722803376016112959510),(1402,16712007849),(1403,129758143275051),(1404,74055672631994579100000460),(1405,1058470171877408877),(1406,134156726853715),(1407,360326455042981905),(1408,9298276039463033012434),(1409,114907555831896),(1410,4722803376018931580942),(1411,100954272068866180161134638),(1412,626471110829865676385589756092),(1414,38690238436154151035961370),(1415,136904768323630),(1416,6789163015433339715729),(1417,157232310468625),(1418,183631797157902),(1419,508947441970790417),(1420,333304857480085518),(1421,64079857652130375701569672),(1422,1094498418201002030),(1423,9298244509318241714380),(1424,2973824),(1425,73753441168080967731863643),(1426,1012721393541574235948188811274),(1427,38690238422652148850843677),(1428,1121529914053157077),(1429,2028456387322249135360833805762570),(1431,282281160218219458583758716934),(1432,70370891874326),(1433,9298280541963685781712),(1434,213862662848611),(1435,98967590600750),(1436,134156727500883),(1437,127558852591655),(1438,127000640020519),(1439,10552551008594815541294),(1440,508947441568129041),(1441,1094504467595583690),(1443,70377133735996),(1444,9335174032305966874670),(1445,63145348290971402350547984298843529245),(1446,626470808782878213465190269129),(1447,1085496716772638893),(1449,76171182140359338062610634),(1450,14430027799),(1451,247615514129584100224161562642),(1452,1666466567536140370),(1453,13318999627365622546498),(1454,2271899778577775247328590166507564),(1456,930969599633468180381940777009),(1457,70370891874321),(1458,1288061931168702481),(1460,20771479616325677961960456857401491490),(1461,138553499271369),(1462,123705863700526),(1463,16712106145),(1464,14429634643),(1466,190221619183645),(1467,126458267238483),(1468,132506990542953),(1469,1139544311555875029),(1470,14462706768234112671750),(1473,1089998118048161993),(1474,1139514621117661230),(1475,2312442308819152052944432278290450),(1477,1139544311555596466),(1480,1135044011537342695),(1481,132506990542993),(1482,123709353361454),(1483,14430126103),(1484,16980181149),(1485,1089990971021230278),(1488,1012735900393173226457181380626),(1489,190229673238619),(1490,846853145309220565352855535686),(1491,111225898334040836526440525),(1494,11544125595),(1495,127008023060630),(1496,13466573562360965169186),(1497,111838699131638170830815282),(1498,8929206034605918527689),(1500,576529479901274220),(1502,931042135440921994812029796393),(1503,1089990971021205705),(1504,9298244509318174605513),(1505,1121523315976626377),(1506,14429085719),(1507,1085494518957547718),(1508,1085494518957662409),(1510,132506722107537),(1511,132506990485703),(1512,1666447868389384242),(1513,11275657367),(1514,132506990485680),(1515,1049465722005807314),(1517,127008023134409),(1520,222108463186019),(1521,1085496717980950733),(1522,851274898848587915),(1525,14429634631),(1526,1085470876638642321),(1528,8929237561452778823840),(1529,157786026164253),(1530,136904768807138),(1532,1121528814004502732),(1533,9298280542513911201996),(1535,6973698010165114249352),(1536,1135044011537342665),(1537,126458267271368),(1538,9298280542511964815540),(1540,16712007833),(1543,136905372786914),(1544,16711360617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209581,get4 s2209581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a1ffc9130b8d 0x4541bc838116da 0x6e425f4533803a 0x70c269456189a6) (w 0x1a7e1ef87b50cbb 0x1b561a68af908a1 0xde2378c4df1785 0x1e4c31485570daa)) (q (w 0x45400e85d11236 0x15843cb84d28dab 0xd345ca86d506f6 0x1e4c314855910a6) (w 0x14cc30a85d11236 0x14408a801d06f2 0x2c1c269456190b6 0x1c042b08849167e))) (q (q (w 0x45442589370cc6 0x29843164561803a 0x216c2b0891b0f26 0x45429986150ba2) (w 0xf3434f453380a2 0x2c7a299c1150a66 0x185430d85eb0432 0x14cc42a8a3f0a56)) (q (w 0x741bc834d172a 0x134a10cc051022a 0x14ce30a838116de 0x14400e83790bce) (w 0x2d2a00ec219022a 0x15bc1a94051862e 0x8661288238822b 0xd4a2b0c5f70c31)))) (q (q (q (w 0x15d431d469f886e 0x1c6e0b1819c8dab 0x2e1239ec5d30c59 0xd3c25c4797864e) (w 0x144c0f884f89023 0x244e08d819a909f 0x17824dfc02d0405 0x12222f0c6f50f02)) (q (w 0x17824f9c9370e42 0x171a4fdc2bb085e 0x27ec3144a338bd2 0x147c37f49fb8c5e) (w 0x28d615f82a48dff 0x672530c52314e5 0xebc5174a9194aa 0xa7635c829c954f))) (q (q (w 0x133a35cc5250c29 0x182a25ec595097a 0x1d0c2674ac18f0e 0x2b1e20384488e87) (w 0xc22572c3210311 0x4340cd496992d2 0x2be62fa861895cf 0x299459b85f50c39)) (q (w 0x169c2d68579050e 0x18ec1408b48960f 0x1862585c7970b56 0x2cb6319857914ca) (w 0x2164583852d1616 0x216c32488550c8e 0x42c53d4b078c86 0x2c2e21d835294f7))))) (q (q (q (q (w 0x1e5c59fc3b30c76 0x2d161c0859f0a5a 0x1e5c59b85f50c75 0x1e5e2d48a730502) (w 0x2d143cb8579161d 0x21543238859160e 0x2134321885b0c92 0x26943c884868f2f)) (q (w 0x10d40a98b130d0a 0x70c1a987f50f6a 0x134c1dc819f0376 0x34442b86e90b56) (w 0x190442a851f0a56 0x34600e863f10b2 0xee40dd85f7097d 0x299459b84d30c3a))) (q (q (w 0x169c2d68281050e 0x21543cb884b01a2 0x216c31f88590c82 0x10d43d540d1803a) (w 0x167c28f885109c6 0x18fc42c8a3f1096 0xfb41f38b1d10ae 0x190442a879701a2)) (q (w 0x185230ec01d10b6 0x18fc42c87918876 0x34451f861d003a 0x1e5c42d864110aa) (w 0x54c5a040d1803a 0x70c3ea87f50f6a 0x212230ec1c10376 0x21441ad840d0b66)))) (q (q (q (w 0x25dc243852507fa 0x10363cb884b0952 0x10342d9c3370c35 0x2c4c3d18685134a) (w 0xe440a983df10a6 0x70c30e87f50f6a 0x212c269819f0376 0x191442c80d10f2e)) (q (w 0x42c537440d803a 0x215c3d5c2990c3b 0xb8c3ea85e71086 0x185404981a3108a) (w 0x1fd4422c61b1812 0xe041f787b50962 0x191442c840d12ee 0x34400e879710aa))) (q (q (w 0x21463198614881b 0x29964bb852b0b4e 0x17bc31d4b0f8f2e 0x92c19e8ab4963b) (w 0x15445a685ab0a5e 0xe244298a9d0e1e 0x1a144d28489150e 0x1fd43da81531626)) (q (w 0x70c2548977095a 0x2164269819f0376 0x743cb884b161e 0x1d5a19ec40d01a2) (w 0x268c19e484b8e02 0x743cb80d1081a 0xcf655b8a8681a3 0xb7a206c6650611)))))) (q (q (q (q (q (w 0x126c42d47978d8a 0x216429585b290a7 0xd4c320863f10aa 0x126c24b849910b6) (w 0x74583884d09a6 0x125c51f4a9d81a2 0x19044268855156b 0x34400e885b0c86)) (q (w 0x2d14422485b953a 0xfc43da84a70fea 0x2a74068885b0946 0x213400e864910aa) (w 0x34424d885a8f6b 0x214c42647b58f6a 0x1ed442c86470c7e 0x18ea00ec0d1003a))) (q (q (w 0x135427c40d184ae 0x1fd61ed859c8f6b 0x17745b44845939a 0x56424348538bbe) (w 0x19a434b823690b3 0x216e2a8886a8d2f 0x116254ec5cb10dd 0x15524cfc99f162a)) (q (w 0xc5c3174b0789be 0x2c561c88488961f 0x2d1628a851716d1 0x2a762e885d31539) (w 0x2d260ad815f0cb1 0x2d2e0ae81610cad 0x2d4625784ab06a5 0x205a4dac3eb1369)))) (q (q (q (w 0x2d7e004800f001a 0x2d7a5b3c3910a8d 0x13ea5b6c3250642 0x13a492c611124a) (w 0x13e0668221070a 0x2d4e5a184df16a5 0x2d7a57ecafd14ed 0x6625b7c2f105ea)) (q (w 0x27e45114b7382a6 0x16e25bfc31713a6 0x1ac41354b818532 0x289c1168a1e8d63) (w 0x2e1607381d2943f 0x171c5c4c2c30549 0x10742e74b8d8b9e 0x171c16185ce971f))) (q (q (w 0x8fc4f24b95883a 0x2e5415285ce973b 0x85c1014b95883a 0x230210bc5010a12) (w 0xc1a5cfc87b045a 0x1b34182492d925a 0x155410c854a9753 0x2eae3a985448433)) (q (w 0xd941a94bb784d2 0x7dc0f789e49777 0x18ec1dc84b89787 0x2f6613c87b89797) (w 0x15425eec2990b75 0x27ac2dd4bdf8aae 0x2fa64c6826697cf 0x27925f7c29905b5))))) (q (q (q (q (w 0x13621a4c34909ce 0x18dc3964bf783ea 0xe641dc855297fb 0x2ea65d4826c980f) (w 0x302e016802f0a11 0x22fa606c50b0b2d 0x147c2814c1383ea 0x2a161e68a84982b)) (q (w 0x305e14783110609 0x306603a807713c9 0x171c07785c50c31 0x30762f38c1b8b92) (w 0xec62a683b10aa9 0x167260fc3df0f45 0xf6c25e4c2187be 0x28c4e544bd8c92))) (q (q (w 0x304e60988649847 0x1122612c3df0f7d 0x5444044c278236 0x15c42a64c299106) (w 0x30b608d8a6e9857 0xf2a617c3db078d 0x2a82618c8d906b6 0x286c31e4aa18c92)) (q (w 0x30ce32b86a29437 0x30d600680090e61 0x30de00680091035 0x1c9a3d4c7a9078d) (w 0x3c61b499f933e 0x123c21a8426986f 0x172454f89429873 0x16b41da85809877)))) (q (q (q (w 0x107c2294c3d8b52 0x31064e7836a987f 0x140a621c4df0a11 0xd542844c4589be) (w 0x125452883a0988f 0x17ee21d85fa8743 0x271a021c0430281 0x11e43ef4c498ae2)) (q (w 0x28fc2d64c4b9172 0x313e2b685a8989b 0x196c628c73b03d1 0x31561c883c498a7) (w 0x2262bc391078d 0x12fa62cc2f305ee 0x179c31d4c5b9486 0x317e26b886898bb))) (q (q (w 0x31406583b70115 0xe4c1c58a38876f 0x318e1dc857e98c3 0x12fa59cc5d11671) (w 0x18ea632c34d069e 0x2b5c0924c6398c6 0xfbc1a94c6788aa 0xd341fd43e987d2)) (q (w 0xaf42e443f987f2 0xdec4e243fb8592 0x31a629785030a02 0x6f4635c0470281) (w 0xd3c51f8bc098db 0x85410983409783 0x31c628f85a898df 0x247a639c7770b79))))))) (q (q (q (q (q (q (w 0x14b457a4c75879a 0x31de2b6863a95eb 0x150a63cc2f30c31 0x31ee1168aab142a) (w 0x2c5263ec2f70c2d 0xd4a63fcaab134a 0x26ec27b4c8187e2 0x2e6c003836c9907)) (q (w 0x15645414c85884e 0x137c60d4a838c82 0x32261168542990f 0x9aa645c0710471) (w 0x84c01a4c8d92ca 0x324607782a4991f 0xd4a649c4df1839 0x85a64ac56f0a42))) (q (q (w 0x1adc3344c97800a 0x326600382168d6f 0x25ca64dc52506a5 0x23ca01dc03b0072) (w 0x32764d888c90c8e 0x24a626b89291501 0x14da4f9c15913e5 0x11b43f04c9f8702)) (q (w 0x119c463446d88ca 0x1f72236c46d0fda 0xd4a23cc89d08f2 0x3bc1544ca19486) (w 0x13ea154c2c30b86 0xd441fb45c386b6 0x11e44544ca3869e 0xe44473446d88da)))) (q (q (q (w 0x11441be8a9488f3 0x329e1c1804c994b 0x115a654c38309a5 0xa3c569445786da) (w 0x48c0a34cab85ce 0x39c5c44cad8082 0x2a7c20b84550b8e 0x32be2968c3c9713)) (q (w 0x1d8a53fc1a114fd 0xbcc62c800d001e 0xdf430d4cb185ee 0x13d41354cb388a2) (w 0xf6c3248ae289eb 0x32de05f8148996b 0x32e6143828116bd 0x21b265dc0a31085))) (q (q (w 0x5443fb4cbd87b6 0x88c116885a997f 0x16743b8898d04d2 0xeb41da88650c92) (w 0x210c65d83cd1486 0xe042d2886d1616 0x186442e833904de 0x169619a861b0a16)) (q (w 0x192448d87650fe9 0x1e542ce485b90da 0x1edc0d583e50f2b 0x9bc42d4cbb84fe) (w 0x219419a861b0a16 0x216e19c85a509a6 0x32e429585f706a5 0xcd430d861910b6))))) (q (q (q (q (w 0x8940ad8bc28bef 0x9a413581990456 0x2a0449b89790cc6 0x21a40d588730c86) (w 0x293c3db82ad0bea 0x217c1448cb90a3e 0x210c1378867102a 0x218c3c787f690b7)) (q (w 0x28c0cc893d02a2 0x21742fb834d1086 0x192442286889983 0x330e051819c908b) (w 0x50c0c481030296 0x6a43fb87d7010a 0xa2c4228cc1034a 0xcc413781e7059e))) (q (q (w 0x21b410d85f70a16 0x1694269886510b6 0xcd430c861b0672 0x2d7a2fbc84310ba) (w 0x21b432485f71976 0x1694269886510b6 0x186430d850b0436 0x217419a833904de)) (q (w 0x1edc1f2891e8b4b 0xa145af45f78c8a 0x17dc436484584fe 0x1fda2fbc8451972) (w 0x24f40a88863093a 0x17dc432868d0332 0x32e4436864510ba 0x211452785a510e2)))) (q (q (q (w 0xeb41da85508bef 0xe0c081814690b7 0xd4c0b184d3033a 0x127425784ab10c6) (w 0x1f5c3fb89370cc6 0x6ac0d381a310ca 0x217419a83390bee 0x21c465c886d0c8a)) (q (w 0x21143db8a4f0b4a 0x30c012804c8bef 0x12fc21e81490286 0xa2a061c3b318ca) (w 0x218265dca3f07d2 0x198c390894514a6 0xc1c3eb86d30342 0xc5c43180c302a2))) (q (q (w 0x21cc24b87f7051a 0x10f425484ab05a2 0xcd43748cbb0876 0x79c0f2885d0662) (w 0x522061c3390bee 0x28c0cd46e981f6 0x294e0518198928b 0xf7443682890f6d)) (q (w 0x26dc43284cd1526 0x26dc49085a50186 0x672490c5a50186 0x50c0818cbb8d1a) (w 0x32dc0c480a30296 0x1edc3eb87f701f6 0x24840d581a9034a 0xcd40618865136e)))))) (q (q (q (q (q (w 0x17dc2d288430662 0x10ec30c40c38672 0x137612b84dc8b4b 0x30e22fbc43b17f9) (w 0x1904513492181da 0x2076007881c944f 0x288a39ec63f0e79 0x7341a44a238c82)) (q (w 0x2a4e3248a928693 0x17825c3c347170d 0x19045bf45e189da 0x2ff60f18c4896ff) (w 0x2aca61cc1e3195d 0x18fc52d4ab38c8a 0x2ef63228bbc94b7 0x2d125b4c4eb16d1))) (q (q (w 0x13ac4294b4589d2 0x2f0e0e38bc290a7 0x1ca23a1c6470e85 0x1405347298c82) (w 0x19041e840a5814a 0xf461a68b4c814f 0x203a50fc641143d 0x17225a6c8c9034a)) (q (w 0x2ba2624ca9f0bfe 0x13e2574c91109be 0xf743e64caf89ae 0x16061a68580996f) (w 0x14d2660c73b09b5 0x26ec1e445358b02 0x140c4e785368b03 0x33161c48c2e9377)))) (q (q (q (w 0x322e2a68c8b0a95 0x2d0c038824b0471 0x2cd42a14cc7933a 0xc5c39e4b358cd2) (w 0x15341d885829993 0x236c28688ee9997 0x34007874c999b 0x3104284474d8012)) (q (w 0x229c2e988aa9883 0x1d563aa8546999f 0x752668c5fb0981 0x334e004800d001e) (w 0x17f20e7c00f039d 0xf7c3e445fd886e 0x335e2e9887099ab 0x183266cc10d158d))) (q (q (w 0x107456b4cdb8a1a 0x17403a817899bb 0x288c39f8a2699bf 0x289e2f986188e7f) (w 0x1532670c3810c35 0x30f2671cccb04ae 0x2ab439e45358a6a 0x2ce43164ce58c7e)) (q (w 0x1c843c98b39890e 0x186a673c9371236 0xb72674c2f70a4e 0xbcc6694ceb8532) (w 0x31f630b8c7d19db 0x33be49b87010795 0x1be03780711449 0x24006800f0fa5))))) (q (q (q (q (w 0x34004876280e3 0x240e84cf1801e 0x18d42d44cf3801e 0x14b430d4cf58c2e) (w 0x15dc59f85aa99ef 0x33ee2f9835319f3 0x18ec2bb8a2706a5 0x33ee30d852b19f6)) (q (w 0x33f631d85a10c2d 0x24f467fc1510ffd 0x2eac49f4d018332 0x33f467d4bab845a) (w 0x340e28f803499fb 0x1dd62dc877504cd 0x340c39284d703ea 0x334c13780c30532))) (q (q (w 0x206c1408b37045a 0x30d40e88a0319e2 0x334c007800d0012 0x33f42e885e70bea) (w 0x33ee67d828119ee 0x2bbe2dc850b15dd 0x7d4493877709f2 0x1c9436886cf09ae)) (q (w 0xa641168d03060a 0xc345018cf1166e 0x266c61a81d1186e 0x340048cd3103a) (w 0x33ec1918327001e 0x33ec191832716be 0x34163bb868699fb 0x5444034d078b72)))) (q (q (q (w 0x25ac1828307045a 0x185a684cd010d0a 0xe444564d0b8bce 0x343e1f583529a1b) (w 0x33d267fc16319fd 0x33ec67e82870a5a 0x33ee295897699eb 0x33f667a833b0b52)) (q (w 0x16a2688c6130c75 0x33d467e8d11066a 0xb6a428ccfb10a2 0x285e0fa8c89142e) (w 0x3294345811b1055 0x6bc17982f716be 0x2e6421a88250e6e 0x147c1a98c370946))) (q (q (w 0xbe403885770a56 0x15b467888511052 0x15e4006800f0012 0x6be67a82f305ee) (w 0x214614c84d7142d 0x2cb401a8725186e 0x33c44cd8731035e 0x3440e800f0012)) (q (w 0x15b42bc8b5f19a6 0xbdc17982e30aae 0x10b45ad41af99ea 0xdcc107851d074e) (w 0x13f42a385bd0b72 0x8b4428826709f2 0x2834493897909ae 0xb6c35e89eb0d82)))))))) (q (q (q (q (q (q (q (w 0x32c250bc1f50532 0x30d461b8a171406 0x1c2436e87251336 0x18042c281d303a2) (w 0xbdc6698b5f05c6 0xbcc0048cf505e6 0xbdc0068cf505ee 0xbcc0078cf505e6)) (q (w 0x334c6818cf505ee 0x2cdc67a82f305ee 0x74e67a82f705e6 0x130236eca2f15ad) (w 0xa0467a85a90c26 0x6be0d781d3064e 0x74e08d810b0fb9 0xc2a330c1f50cc1))) (q (q (w 0x21aa4cbc2dd132e 0xfd250bc85d045a 0x244144a2f8766 0x1fe2596c00d001e) (w 0x43443b4b3782a6 0x4344304b5b8fb2 0x1efa0e9c1d30fae 0x24f2658c1a70352)) (q (w 0x4267ac2691272 0x243924cfb801a 0x30d2392c00d001e 0x7d44e14c35801e) (w 0x21fc085809119fb 0xf1a689c7d90f72 0x33d268ac26912ca 0x2fa431e4cf58122)))) (q (q (q (w 0x23d268bc1f517d3 0xdec47a4d1986fa 0x23d427f8ca49a37 0x294468c8353148e) (w 0x28c48c4a51883a 0x190454049199526 0x347e08d82de9a3b 0x9ac13380571739)) (q (w 0x34861718340973b 0x66432f819f05b6 0x348e186830112ea 0xb82692c15114fd) (w 0x76a693c0d3052e 0x34a627682090572 0x9aa38dc0a30e35 0x101c5ee4d2b83da))) (q (q (w 0x18342798bee97bb 0x246c31e87870d8a 0x34b62e8861889e7 0xf1c1ad839111ad) (w 0x7d446b4d2f8792 0x34c6135893f10d6 0xf22699c5591911 0x25a42444d3586b6)) (q (w 0x34de048819892d3 0x8b467a4d3982c6 0x67c14488490f76 0x189c3064cf584de) (w 0x2e9e1f08ba68c4f 0x2a9269dc2cd1891 0x177c6294aa588ea 0xdec5754c538ba6))))) (q (q (q (q (w 0x90c47c4aeb8a02 0xf862ce859707c2 0x196a47ccacd098d 0x256a566c2eb05ce) (w 0x7d427c495b873a 0x333c5c04d3d8a1a 0x58c2074d3f914e 0x350e50685429a83)) (q (w 0x1baa505ca0b081d 0x137c5514d45959a 0x2a8e0f581f51142 0x185a6a3c15f0c99) (w 0xf6c4914d498a3e 0x15646a18d1c9a97 0x353e1f985aa9a9b 0x275a206c40d0c79))) (q (q (w 0x174431649d78a16 0x354648d87930b92 0x354e26984ab07d1 0x355644d816314ad) (w 0x355e2e78a9f0849 0x356608181eb05c1 0x2c361fe85d11619 0x2ce64c989a51671)) (q (w 0x1ff26adc3250d15 0x356a6aec151093a 0x25b40ce4d5b8642 0x226a6b0c3091abf) (w 0x31e26aec1631aba 0xfa42694c798bd6 0x359608b864c9ac7 0x33c00b83750dc1)))) (q (q (q (w 0x18b41d580530866 0x6640cb84cb099a 0x25743c9817902ee 0x1b4c365867f0cc6) (w 0x190c18b8151060e 0x190c0b18af2819f 0x1b2e2918c4e8867 0x49a4f3c5d113cd)) (q (w 0x295454340338066 0x359e5ea84a295e7 0x18326b4c2ff15a5 0x10b42f24d6b841e) (w 0x2f462e88bd08bcb 0x44408b80530c99 0x14e0a88a8b0332 0x336a6b6c1651591))) (q (q (w 0xc9c3454d6f8c8a 0xeac1ba88209ae3 0x132c266843100a6 0x198c4ae817702f2) (w 0x186a029c1510cfe 0x2ca462643ab935e 0x10c645088a5135e 0x267460d85570ecd)) (q (w 0x13f41b9851c8cff 0x349c52b451d89f2 0x1d9e31e86c5052e 0x19a439c84db109d) (w 0xd4a693c64d0cae 0x137c33f4d7399c2 0x13642ed85b88cff 0x196432b873b03b6)))))) (q (q (q (q (q (w 0x33ac0f981ed01a6 0x1b4a2edc29917de 0x190c0a8830900a6 0x222c0cf81b30ffa) (w 0x14e44e881f113e 0x331c6bac5a10069 0xbac4f24d7789be 0x312416683409af3)) (q (w 0x228426f85c91876 0x14c146826f03ea 0x22ac182826904da 0x67408b8d2680a7) (w 0x35e2693c28f0606 0xb8416d811705ce 0x198c0fa87671a4e 0x28a431e86c5126e))) (q (q (w 0x349e112822b12ea 0x22844ce85570c5d 0x1f7402982231a4e 0x227c44580a3129a) (w 0x22a44248861103e 0x19944c689370cc6 0x190c48d87930c7a 0x14e42d888ab113a)) (q (w 0x312400385c480a7 0x228417884df1882 0x9bc0f581f50682 0x2124430826904da) (w 0x7b416d4d798366 0x19343348d7b85d6 0xbf40ce8111022e 0x1f746bc822b0602)))) (q (q (q (w 0xc443fe80a3129a 0x14c1868317062a 0x218440f889f1116 0x24dc33188a91092) (w 0x190c31e86c5131a 0x14e43b88ab113a 0xb8c1a083211891 0x6443dd82df036e)) (q (w 0x99c136826f0122 0x35e645084e103ea 0x19a40f482471911 0x7b45a4864d0e76) (w 0x28c49f826d03e6 0xa343fe8d7909de 0xc140ad815102be 0x207c44f888b0612))) (q (q (w 0x228c1168c170b62 0xa3461d4d799156 0x6dc1a082e305b6 0x9b413780910f76) (w 0x228427081f504ce 0x6ac63a85aa9afb 0x3224452827d0aae 0x1cec35a81e91a66)) (q (w 0x9bc0f6865b0cda 0x207c44f893f04da 0x305c5558a15131a 0x190c31e8665045a) (w 0x83c3134c75862a 0x193426a86691912 0xb6c14682971876 0x99c137834105c6))))) (q (q (q (q (w 0x189e18a830d045a 0x35fe0ad82971591 0x6dc313c1ed0c4d 0x24432687bb0cd2) (w 0x35fc63a8097013a 0xc543fe8d7d09de 0x305c6bc830d062e 0x16c402988a3045a)) (q (w 0x218440f889f1116 0x1b144c688a91092 0x246c3c3863d0cca 0x22743218aab142a) (w 0xb82029c8771156 0xd2263ac26d0322 0xc5463a81f303da 0x35fc564830502be))) (q (q (w 0x1994362898d182e 0x45c1a44d798c7a 0x13cc17082eb0222 0xa6431e86c503ea) (w 0x196c0f68bee89e7 0x13cc26c873b159a 0x227c29c8ce50622 0x8ac31e86c5103e)) (q (w 0x13ce14c8d79044a 0x35e4279822d1145 0x229c6678d3f0532 0x22a44ba877700a6) (w 0x190c43b884910c2 0xeaa029c8ab113a 0xbe4326866904e6 0x1f740fa81f303da)))) (q (q (q (w 0x28c4a6826904da 0x207c44f888b02be 0x136c10784f89af3 0x1964326873b0cd2) (w 0x99c1368097013a 0xb640ce4d7d83ea 0x2b240518d8184da 0x198c6bf88491af2)) (q (w 0x199460b898d126e 0x22ac43086430c7a 0x56c6a34d7990ee 0x1ff41028d5a9a8f) (w 0x67c0d289e30682 0xc0c0ce8199022e 0x227440f889f1116 0x13e42c4851c9ab7))) (q (q (w 0x1ce415c84db0c56 0x193432b87490cd2 0xb8416d8117041a 0x1f7413782f91ab6) (w 0x227c445894d04d6 0x8ac1168601103e 0x263449b8663044a 0x246c3c9863d0d8a)) (q (w 0x7d43b389751452 0x2284051889d0c86 0x88c2d888610cfe 0x246c3c9822d1146) (w 0x34aa6adc89d0c86 0x19341a0866904de 0x44408b819f05f2 0x25340ce81990fba))))))) (q (q (q (q (q (q (w 0x28c40f889f1116 0x253618683110602 0x18f4331898d1ab6 0x22ac3218861126e) (w 0x22746bc82250456 0x19a2695c84910ee 0xc540f981ed1a8e 0x2b241828c1718ea)) (q (w 0x18f433286c5131a 0x19a415c862c9ab7 0x9ac10681171a8e 0x1b144c68bef05c2) (w 0x356c112891b0f26 0x222c44f881f0532 0x35e631e86651422 0x195c39d8d291765))) (q (q (w 0x7d40f985db1692 0x28440ad80a31af2 0x1ddc31e86650d8a 0x8b4112822b12ea) (w 0x207c32182991ab6 0x8944a6888b113e 0x198c4c68d5b0456 0x229c14c89370c7a)) (q (w 0x227432180531a56 0x218440f889f1116 0x14e43b88ab1092 0x21dc0298d5d0819) (w 0x176e45588a90c7e 0x331c2578d770b05 0x31241a081e503ce 0x35f445084df1876)))) (q (q (q (w 0x207c44f888b0a72 0xc5418685b11092 0xc5c3fe81bb0622 0x26344308d7f0bb6) (w 0xa344ba8a290c7a 0x22ac454863f1592 0x253643b80531aba 0x25c04e862713c5)) (q (w 0x28544a688a31b02 0x198c4c686c50f0e 0x18f448d8aab1592 0x207c44f888b126e) (w 0x18fc6ae884910c2 0x6ec18883151152 0x22ac2ed83170ffa 0x35422edc05310ee))) (q (q (w 0x222c69388a109be 0x228c2d8881f113e 0x18fc52b828d045a 0x189e6ae88610146) (w 0xb824a6c1111ac9 0x19a44a6819d04ca 0x189c18882fd1af6 0x24dc31e86630d8a)) (q (w 0x218440f889f1116 0x894115863f1aba 0x22ac42488a90bb6 0x10c22edc87700a6) (w 0x9a4136826f03ea 0x2aac32080a30c4f 0x2ece368896b12f2 0x18f4331898d1b01))))) (q (q (q (q (w 0xa043454d27926e 0x30241a085eb0436 0x6740e982f90c32 0x229431386af0cc6) (w 0x28c4308d270c82 0xc3418b87fd0376 0x21845d9830b0612 0x136c27c46279aba)) (q (w 0x142c693c7391767 0xb644508c090cae 0x67433f81d3022e 0x25d433187931452) (w 0x207c44589371236 0x19fe45185b110c2 0x1d44695c4db0a39 0x9d4218865b0e76))) (q (q (w 0x207c44f826b04de 0x278a6a8c6010b62 0x89411581f303da 0x24bc4a6819c9acb) (w 0x354413a87470cd2 0x9ac40f889f1116 0x35e61f9865c9aa3 0x22946b28d510f76)) (q (w 0xa3c14b867f0c82 0x218440f889f1116 0x89411582231aba 0xa045a74d51845a) (w 0x17a4296868b147e 0xbe430c8c090bd6 0x2294331819d03a6 0x295c18386410da6)))) (q (q (q (w 0x349c4d74b4f9aba 0x45c60486570a16 0x28a4331819d03a6 0x19fc35586af0c82) (w 0x2d3c14b8d651aa2 0x218440f889f1116 0x8ac1118d5d0b62 0x328233fc22d1146)) (q (w 0x30240a385e9070a 0x40c0e982f90c32 0x10c45518d76935f 0x19040fa88a51142) (w 0x198c32f893705c2 0x6ec4d7819d0d0e 0x19fc18b82fd0ffa 0x8b44518d5d10c2))) (q (q (w 0x22ac02985db0c4e 0x2124051884910ee 0x222c31f8d5a8863 0xa64455881f113e) (w 0x74c67545db914e 0x7d41d582e305f2 0x1b3c4bc865f04da 0xc2c05188610da2)) (q (w 0xeae43082991aba 0x22a41d586411ab5 0x207c44f888b0bb6 0x218445382991156) (w 0x13cc3bb8d3e8757 0x22ac31f88a712ea 0x357452b44f3999e 0x3ec07e8c048bb7)))))) (q (q (q (q (q (w 0x40c0e982f90286 0xc043fe819d0376 0x24dc33185db062e 0x218445382991156) (w 0x134c21e8a3e8c4f 0x67c33fc2f90286 0x6740cc810303a6 0x40c33f81d2935f)) (q (w 0x7d460788a08cff 0xa64424867f05c2 0x16e40dd84d510c2 0xc1c18b86230ffa) (w 0x1a1c4b589eb0cbe 0x22946ae89af0d0a 0xa6445586270c82 0x13cc45480a3114e))) (q (q (w 0xeac11688a310c2 0x21dc02984311092 0xeae23a84c680a7 0x214a218c22d1435) (w 0x330442744f384ee 0x189e14b89e30cb2 0x19fe334869509b1 0x142c27c84d51839)) (q (w 0x28a40fa85e70c2e 0x2292427c86112ea 0x17942de48ab989e 0x1e0c26c85e58b72) (w 0x19a432d8695135f 0x26e04d89e29437 0x137c2e489e70a05 0x195c1158d6c93cf)))) (q (q (q (w 0x16f42ea80d7081e 0x1b9c55589eb0b72 0x594253889a9547 0x2d3e0a887fc82cb) (w 0x6cc5a74c058652 0x1f746028c0f8682 0x64416f82e305da 0xc24133826d04de)) (q (w 0x22aa660c1f51943 0x13ec137850b0a1a 0x22ae00b801f04d6 0x2294135826f189d) (w 0x13f4285850d0036 0x2b3439d84db09f2 0x89431388ab05be 0x222c4518cc10456))) (q (q (w 0x189e0fa881f113e 0x2792650c22d1941 0x8ac11282e71156 0xc146bd82db05c2) (w 0x7d440f889f1116 0x22ac14c86269157 0x1b145148ca11146 0x25d43b3896b131a)) (q (w 0x189e0fa8aab0c7a 0x303a455c3231ae1 0x9bc16f8c0505c6 0xc2413682670322) (w 0x804211895a93cb 0x1a2c24589cf1136 0xec42ba838906a6 0x88c181899d160e))))) (q (q (q (q (w 0x17444a787dd13ca 0x173c2e48a9f07fa 0x24dc390828d1716 0x228c26f8975121a) (w 0x2aac4b5898d1942 0x189c450863d0d8a 0x2534334494f8c8e 0x8944f2c2e712b7)) (q (w 0x301616d82e10456 0x222c4a783051af6 0x2aac4b5881f113e 0x253e323863d0d8a) (w 0x22945cc8a671439 0x7a464485570ab6 0x59432b89e30e72 0x279c18488a3169e))) (q (q (w 0xa3414b82d31aca 0x16c440f889f1116 0x7b40f981eb1142 0x142c2cb88a4969f) (w 0x26742818a030aae 0x88c12f8c0f89be 0x2d3c21883051146 0x189c450894f03d6)) (q (w 0x24345558a1512d6 0x191c48d876512ea 0x2fbc4f282e0929f 0x35ec40f889f1116) (w 0x175c2dc49e58532 0x328639c81db09b2 0x7cc650815b0cad 0x35ec115822513ca)))) (q (q (q (w 0xa645088431060a 0x27ac362894f114e 0x189c555863d12d6 0x21dc40f889f1116) (w 0x191c029884910c2 0x343a4a7c89d1152 0x15b42d58bd5093e 0x9cc13888a50f76)) (q (w 0xa1c62749e584de 0x3306285850d114a 0x22ac345856d1639 0x33062868cc1114a) (w 0x11bc371877f0bc5 0x13e4306861109b6 0xa0462746e38c8e 0x142c2868cc1114a))) (q (q (w 0x243451486e28eff 0x26c05088488dc7 0x222c136826713ca 0x218443b881f113e) (w 0x330a4f2c0531092 0x15d42704c4f8cc6 0x1a2c1468c5d1336 0xbcc17b82db1156)) (q (w 0x7d4277884f05c6 0x213e430863d0d8a 0x228c1118cc50aa9 0x10c418282e10322) (w 0x229c27182991422 0x1c044b586c5109e 0x7d449b8aab0c7a 0x2294324886109de))))))))) (q (q (q (q (q (q (q (q (w 0x149c63e484f835e 0x330619388ab0a4f 0x3304644855718b9 0x128a667c5e709aa) (w 0xffc2e28d0b0a4a 0x333c2e38a4701de 0xa3418286d1141a 0x324c451822d0bce)) (q (w 0x343e424887700a6 0x343c4cd8b21199d 0x22943248c931146 0x227442788a1035e) (w 0x253c43b884900a6 0xae42168a0a9a1f 0x155426a85b90b7a 0x9dc6aa8481198a))) (q (q (w 0x1d9c170819104d6 0x295c40f889f17de 0x26344f589370e02 0x10c4451863d0d8a) (w 0x25ac18282250446 0x1d9e14c86491556 0x15d41f0850b18f9 0x330432b863b0ebe)) (q (w 0x16e42de85d101b6 0x187c40f888b09aa 0x228c0d788a50c92 0x140c2ab8c0c87c3) (w 0x7cc12f83e10a9a 0x88c115876703d6 0x27ac3b288a3060a 0x246c2188a5712d6)))) (q (q (q (w 0x343c45382991556 0x218443b884f1142 0x6bc45286491092 0xf8644e8053129e) (w 0x1d7e04e80970cad 0x213e13b876783b6 0x240c2ab87651541 0x99c1228acc9207)) (q (w 0x1cec14782fd0dc6 0x28a40fa84f909b6 0x91411282668dc7 0x14e43bf86e2929f) (w 0x16c430f881f113e 0x191c376860c8dc7 0x9f2376c89d1152 0x19b44f186b5011e))) (q (q (w 0x5c376850d0a26 0x207c44f888b05be 0xa3c14688a903ea 0x222c1758766811f) (w 0x23c289c81f113e 0x9b413386e309c2 0x13bc147829705fa 0x253c486889d1152)) (q (w 0x1dfc5d9408f83ea 0x9b2371c5b10a72 0x8b4376cac90322 0x2b3439d86e31146) (w 0x253c04782db05c2 0x25d44c686c51452 0x227c45486470c7a 0x23e0fa889d103e))))) (q (q (q (q (w 0x342c17982f70d15 0x15d426a84f90a16 0x79c64846e3983a 0x15fe2bf899b0b8e) (w 0x25d451486e309c2 0x317445283b90c92 0x21dc04781af0bce 0xf84186889d00a6)) (q (w 0x212443081f509de 0x18f44c686ec811f 0x1b8c115894c8dc7 0xb846bd82e70cd2) (w 0x1b144a78bef0ddb 0x22a4323863d131a 0xa6440f889f1116 0x1dfe32487f48ecf))) (q (q (w 0x2e74363810705dd 0x5c3bf85110d1e 0x41e15b81f504d6 0x41c13782611a45) (w 0x253c5f782e10dc6 0x198c4c686c50eca 0x192449b863d1236 0x1d9c30081af114a)) (q (w 0x7d404788a70532 0x21dc40f889f1116 0x2274029884910c2 0x164245408f87c2) (w 0x83c4f289e31136 0x173c2e883fd0c1a 0x227c44584df0b92 0x243449b8721103e)))) (q (q (q (w 0x5c133828d12ea 0x9b443086c505be 0x21dc31e898d1092 0x278c2e88d6a820f) (w 0x151c2ab80590c76 0x1d7c39c42619912 0x228c13086c783d2 0x144c16f8017020e)) (q (w 0xbfc17e826d04ce 0x227c445828f052e 0x2aac50a830d103e 0x253c4ba890d0d8a) (w 0x22a4323863d131a 0x23c4508767114e 0x2184424889d07c2 0xb6a083c05310ee))) (q (q (w 0x222c4a781070dda 0x2124430881f113e 0x18f4362898d07c2 0x21dc44e88a90c8e) (w 0x322402c8b2e820f 0x914124893f0a8a 0x24fc2e88b6084c3 0xe9c02c863b0ad6)) (q (w 0x7a464485470aae 0x19a432d86950ec2 0x279c451826113c6 0xa3c14b82fd05a6) (w 0x207c44f888b051a 0x7ac450830d0c3e 0x144e2d881ed03e6 0x273c0b184a31135)))))) (q (q (q (q (q (w 0x16242b546ed89be 0x19642e887610c1a 0x155c1d3805d0c76 0x1d8630f8c890a8e) (w 0x55e0ab81650ff9 0x98432c8c510ec1 0xb740c880d3127e 0xc340ab881f1116)) (q (w 0x222c0ad826082cb 0x55418f4261903e 0x1a3c32687618dae 0xb9c13087678cd2) (w 0x1bb4451815702ca 0x207c44f888b1592 0x2aac50a88a10c3e 0x243431e86c5131a))) (q (q (w 0x228a0b2c5b112ea 0x88c116825f181e 0x2854450851302ca 0x243431e898d1556) (w 0x7ac48d876512ea 0x195a0b2c1ed03e6 0x9a41228ca102be 0x227c445819101a6)) (q (w 0x263455589eb103e 0x191c14c8ac90c7a 0x914051826884c3 0x5542ea840e8a27) (w 0xc7c2dc85bd02b2 0x1b9c39d86d709b2 0x144c6508acd0d1e 0x14e41308d691956)))) (q (q (q (w 0x27ac30f881f113e 0x2b2431e898d1556 0x35020aac6470532 0xaec52c85bb08de) (w 0x1934122870b0cd2 0x644069893f0cb2 0x207c44f888b19d6 0x1b144c68aab13d6)) (q (w 0x98614c86470c7a 0x1ff4289c9cf1731 0x98417387670626 0x55445184e502ae) (w 0x207c44f888b1592 0xa6432388a10c3e 0x175c32d4155914e 0x35c26c85bb0e76))) (q (q (w 0x2aac4f58ca11546 0x9946508657033a 0x8b411582250602 0x594453829902aa) (w 0x41c0f581f303da 0x24dc555866313d6 0x227c44588a90c8e 0x21244308877103e)) (q (w 0x23c1f0889d00a6 0x266c66788a2820f 0xa3414c88a71926 0x333c2bf415590c2) (w 0x179c62e88a30772 0xc3442488771926 0x41c02981af07c2 0x26ba130c08f1142))))) (q (q (q (q (w 0x8443fa457f8e76 0x8b42bf865b041a 0xb6c17082b70dc6 0x27ac40f889f129e) (w 0x18f4362898d1556 0x15fe324891b0eca 0x74c17c81bd0681 0x9a413782790f76)) (q (w 0x222c5a446e38322 0xddc28d46e7903e 0x914124859b0b2e 0x1a3c3b0834886ef) (w 0x1e0c2f2815706ee 0x35a415b86e70ea2 0x207c44f8ac90dc6 0x1804186861f10c2))) (q (q (w 0x26344f581af114a 0x55448d87650c7a 0x55e4508aab142a 0x196415b80d719d5) (w 0x16e42dd84d90e76 0x8ac1128a1b0576 0x7cc0f68157045a 0x55413088a70afe)) (q (w 0x18f450a89eb0d8a 0x207c44f888b1556 0xf8430f886110ee 0x212404786011142) (w 0x41c0d788a50c92 0x16aa047c89d00a6 0x357418441078ada 0xb7a0aac6a912d6)))) (q (q (q (w 0x25ac36283090322 0x41a0abcaab0c7a 0x28404d42619346 0x984452827304ee) (w 0x554136826704de 0x26e40f889f1116 0x7d4450892b13cd 0x74a1bbc8a703d6)) (q (w 0x18d43458c6f0382 0x26745c585c90aea 0x228416f84df13ce 0x25d431386c5121a) (w 0x21841bb88a70c7a 0x22ac58e868a87c3 0x15b41308281050e 0x26c11183e08a37))) (q (q (w 0xa6414688a306ee 0x55c136409b90c2 0x2d3a0abc22d02aa 0x25d44b58a15121a) (w 0x7d414c88a71556 0x26e430809b02ae 0x5540abc0a304d9 0x28c6b04155845a)) (q (w 0x55416c83e19aba 0x229428d88a3045a 0xa64453809b0c8a 0x213c133409b90c2) (w 0x222c4c6894f04da 0x55631e881f113e 0x146c452864506ee 0x55a1bbc8a710c2))))))) (q (q (q (q (q (q (w 0x5920abc63d131a 0x229c0ab816583ea 0x218414c809b05fa 0x15fe4b1897682af) (w 0x1b6418f45e58382 0x253c1368a7f0ebe 0x1b0436189790cc6 0x222c3ee81d305be)) (q (w 0x179430f8861103e 0x16b467a89628c4f 0x126c1f685211136 0x189c0fa88a112ee) (w 0x228c0ab8645114a 0x26c17f82fd06ee 0xa5c147828d1152 0x32ea04dc8610532))) (q (q (w 0x89418189e30142 0x227c44583e10456 0x28616a82eb103e 0x146c451822d07c1) (w 0x229c0508645114a 0x552050c2d50532 0xbf42f288a50c8a 0xbb416987dd0142)) (q (w 0x21dc14782970136 0x23c029884910c2 0x17940e9409b9152 0xb745558645114a) (w 0xc14367896b0cbe 0x19142ed40a190c2 0x8b4451851b114a 0xb5c13640a18142)))) (q (q (q (w 0x1b444bc83e10146 0x146c451822d060a 0x2842ed8645114a 0x1b1431e40a190c2) (w 0x21840b282da82ab 0x265a0aac1550142 0x8b44308d5d03a6 0x229428d85e51146)) (q (w 0x263a0aac1550c8a 0x191465d863d05ae 0x22946ae80a304de 0x1f740e085e50682) (w 0xc340aa82e305da 0x212443088770142 0x26c454808f00a6 0x195c0fa8ca08143))) (q (q (w 0x8ac1128d7b05b6 0x1b1408b8111045a 0x18f45698ac913d6 0x139428141559556) (w 0x596365852302af 0xd041788cd10d15 0x5960e081651156 0x8ac11282ad12b5)) (q (w 0xa1c14082690d16 0xdde051816504de 0x197c45082dd03a6 0x7ac0fa81ed12f2) (w 0x284449686d10d9e 0x35740aa8645114a 0x227c40f8861114e 0x28121f0c8a91116))))) (q (q (q (q (w 0x15b4501863b09aa 0xc2c111822d1146 0x228228dc96b13d6 0x7ac0fa81d306ee) (w 0x1af46bd82db05ba 0xf84186851b0d52 0x35740aa8645114a 0x218440f889f1116)) (q (w 0x55642488a71152 0x32ec115822512b5 0x207c44f888b1592 0x8941a443778146) (w 0x1ddc13685b90456 0x1b3c08b811112f2 0xd2618389990da2 0x146c13786a904d5))) (q (q (w 0xd261a4830d0682 0x59434283310a35 0x7d416b88a1033a 0x180c452834903d6) (w 0x357405183770c8a 0xbac17382e3114e 0x22a417687dd0382 0x21dc04d80a102aa)) (q (w 0x23c029884910c2 0x28617c86188137 0x12a41ff86b909c1 0x317424d857512ee) (w 0xbcc17b88ab0d16 0x23c02986990bce 0x33844bb41558136 0xd2617c816589a6)))) (q (q (q (w 0xa6452b43778382 0xddc0e98cc287c3 0x218450886d30cc6 0x313c361451b9aba) (w 0x25e449f8a1a8bb7 0x24413c831313d6 0x1eec3fe86850d12 0x67c0e181bb032e)) (q (w 0x7d40b2881f113e 0xb8417182b705d2 0x1f740e985db19d6 0x187c6ae851b06ee) (w 0xa640d788a50c02 0x26c0aa88a710c2 0x23c029884910ee 0x23e49c826880a7))) (q (q (w 0x26e4bd81631671 0xe443cf415582c6 0x1a4438a847e82cb 0x92c12b855086ef) (w 0x16b42bd8bf888ff 0xfac640451b8b56 0xc12301c51b0bb7 0x10bc2f14627845a)) (q (w 0x15aa217c60d0c22 0xe9c2b545e39762 0x14841f885ac8c23 0x1b2e051893c8d17) (w 0xd4a371c091127d 0xe4450946e78a5e 0x1c561f789768ddb 0x1d862558a3f09a5)))))) (q (q (q (q (q (w 0x8b449f86cd0611 0x1d9e2e9880e8d9b 0x141a3bfcadd0541 0x19ec0b3478386aa) (w 0x24e413641678ca6 0x3643bf46538336 0x2a64568467b8396 0x24bc568477f8236)) (q (w 0x1f761ad89f68f77 0x1fd612c825318e1 0x13240fcd2d0b75 0xf6c3e34849870a) (w 0x1904461484f87ba 0x222e0068cf290c3 0x167241ac9171069 0x7d44c5476b8ed6))) (q (q (w 0x23ac2b688e4913b 0x1e561ed8794913f 0x22ae40481531169 0x224248bcaf316e5) (w 0xd1e1a3888d1072 0x34d2496c92f16e5 0x295a4a7c1f5191a 0x147c30d495b851a)) (q (w 0x226c08d886292f7 0x265e3318b729317 0x247c4d283a50911 0x11406249af9556) (w 0x240078cfa93cb 0x27de161881c93cf 0x2816002800702d9 0x12da505c16310b9)))) (q (q (q (w 0x27d44724a138876 0x47e33b811e93eb 0xb8233bc031028d 0x343446049e193c2) (w 0x2b76022813e9547 0x21b2579c1eb1881 0xf541d54b2f9526 0x12240df84868757)) (q (w 0x2d862f58618969f 0x5022e1c1f50b85 0x3c39b4b9d887a 0x1cd25d8c00d0012) (w 0x1cd60068009001e 0x2ece14c84070b79 0x22bc411888d12e5 0x233c449897297f3))) (q (q (w 0x96461e49739066 0xf340644c0d8b52 0x31062f58616981f 0x1e7a578c22d15e1) (w 0x121a3aac22d0eaa 0x313e2038ac70316 0x222a314c96f0c51 0x31f610d896f8496)) (q (w 0x32ba640c1a50ff1 0xc9c6684c8d83ea 0x69449687229923 0x6bc472492d950e) (w 0x2c5a655c8e711c2 0x1f1258bc39102a6 0x3402660c8811a72 0x21e43ff80a3034a))))) (q (q (q (q (w 0x333e1408cd2998b 0x3346193832319a5 0x1eba679c96716e5 0x318a67ac1a50356) (w 0x355a67dc1e70646 0x5444e94d0b903a 0x221c479880d1a1f 0x349e0d587b89a47)) (q (w 0x34b6324864311d9 0x34fe441822d11c1 0xa2a6a0c2a50b95 0x2ea26a8c1e503ce) (w 0x2f644414ba9845a 0x35560d28a8a97b3 0x200265fccbf10b9 0x5443d74d578346))) (q (q (w 0x357661482790f72 0x22ca6b4c39d03b9 0x69441a4cc19982 0x3c6698d0a906b) (w 0x3400488249a17 0x6943e74d6b801e 0x15b45304d6d8352 0x22e40b188869ae3)) (q (w 0x2c1c1288b429aef 0x9fc14487349afb 0x6ac0d487ac9aff 0x360e04a87bc9b03) (w 0x1ef46c1827904d5 0x10f407f4d83916a 0x9fc1a040ff8312 0xc8461a4d85836e)))) (q (q (q (w 0xc941908d6a9b0f 0x362e40e899a9b13 0x322a648c1e71921 0xe7c2a94d8d8ada) (w 0x93e127808704b6 0x36122a9c3af00e5 0x58c45d4d85864a 0xecc25b4d8f9112)) (q (w 0x1ef40b187b89b23 0x364e0cd81970122 0x23925f2c32517c9 0xf743e44d239a46) (w 0x222411688e69b2b 0x263e137898e9b2f 0x73e0068009039d 0x1b52068c0d118c5))) (q (q (w 0x143448e46d5864e 0x17ee2fd86d49b33 0xa1c6cdc5231879 0x95c1454d9d83c6) (w 0x6cc5f283409b3f 0x368e19683409b43 0x36963fc815310f1 0xd026d3c0a90191)) (q (w 0x9e42ce4da984de 0x1daa1f2c50d07ca 0x242c3ff476b8a1a 0x15645574dab9516) (w 0x252e4a582689b5b 0x1f2a6d7ca231169 0x71c6944db1812a 0x35fe1428d7e9a53)))))))) (q (q (q (q (q (q (q (w 0x17ea648c1af1921 0x19045d345fb83ce 0xeae32383aa974f 0x2d721f2c64507c9) (w 0x7346294b5d89d6 0x35960e58d6498a7 0x2c5a6d9c1b11aa5 0x13ac2f14b178346)) (q (w 0x33e0d280ce8bc7 0x2d1a4f1c1cb13c5 0x191c47c4db58c86 0x2a963238aa491f3) (w 0x314a6dbc6430c59 0x19243ca4c5389da 0x29f63208a7c8f2b 0x33ca141c2830c05))) (q (q (w 0x190c0aa4603834a 0x33ce1ee83c682ab 0x33ca128c2511115 0x17226dcc7b9012a) (w 0xf9445a46358c6a 0xf9645887bd1172 0x21626ddc5591181 0x4345454dbd94aa)) (q (w 0x34fc13c87c49b7f 0x5644074dc1845a 0x1ef40d387de9b87 0x371e0d387ae9b8b) (w 0x203c04881a316e5 0x203a6e4c7cd1176 0x6844044dcb8342 0x373e1908b2c9b9b)))) (q (q (q (w 0x371a6e8c3210681 0x3402547ca8f0342 0x34d26e3c9370cc6 0x9646654dd387be) (w 0x21dc232887a9bab 0x375e4978d0090ef 0x271a001c0030539 0x355c3df429d8a6a)) (q (w 0x329c0a4453599ea 0x37343f44ca789a6 0x355e0d0880099eb 0x2d4306812d0c15) (w 0x1dc43b48675121a 0x1f0a096c3df1842 0x4b23b4c8d904f2 0xd545aa412d8a1a))) (q (q (w 0x373604987cc96ab 0x70c6148b130f8d 0x167427985949bb3 0x143447e88ff0c1a) (w 0x23f60cf8dd889e7 0x202a340c3170d01 0xfa247fc7eb0342 0x54460f4a3d947a)) (q (w 0x2f6e5ed8352983f 0x376622c8a431775 0x202c4428d0f11c5 0x1ee40488b729a1f) (w 0x7fa5b9c8790ff2 0x19ac4a0869b0002 0x13ac64440018396 0xac4103800109ce))))) (q (q (q (q (w 0x2bc4184826d048a 0x28544bc822d127e 0x58c342868912d6 0x7fe3908b148003) (w 0x220a335c28d15e1 0x2f643dc8887025a 0x1f0a096cdc70fb2 0x28c09689c916c6)) (q (w 0x250643b8886825b 0x1b2a6edc1bb11f9 0x36a2000c0a30002 0xa141a04ddd85c6) (w 0x378667183409bbf 0x34d20e8c1d11995 0x10ec2e54de387b6 0x3dc0d8813e9bcb))) (q (q (w 0x37a620b85ca9bcf 0xd4a6f5c1b10311 0xebc1cf4a6d94da 0x280c1268d8c9bdb) (w 0x359e31c8d669407 0x12da6f7c43b1285 0x17b46f44df1948e 0x37ce22784949bd3)) (q (w 0xdb26fac69d07ed 0x1fcc3ac436d86fa 0x271401382028fe7 0x9e2908507070e) (w 0x724a4c3391291 0xa0444549c583ea 0x2c045538a9a9bef 0x77c0e84df9948e)))) (q (q (q (w 0x2eec47a41d183aa 0x4d4079803a9bf7 0x274c42e403b8266 0x30e2099c86b0fee) (w 0x340c28f85030426 0x2ca420b8a949a07 0x37fe1bd84509bfb 0x402700c69d1519)) (q (w 0x380e0a08147058e 0x3816322863f11d9 0x381e4738b151175 0x22ca6e1cdc31175) (w 0xac22c4daf9b5e 0x19044754e09805e 0x2c9c3ef4e0b8c7e 0x2c9e0d08cf50fce))) (q (q (w 0x2aa44e580930f79 0x383e0b184869c1b 0x383a6e6cdcd078d 0x134a708c90b14aa) (w 0x385651f8e138376 0x343453d4e178956 0x29ee43288c10fc2 0x36066c08cb10fc1)) (q (w 0x10ce41584331181 0x38661c8816312d1 0x386e0ac831712d1 0x156456a4e1d8722) (w 0x2b5670588b50ffe 0x151458a83011445 0x246c50687210f26 0x15643208d1d126e)))))) (q (q (q (q (q (w 0x5960b288b49c3f 0x12fa4adc95b19cd 0x288426f83b9148e 0x38860ac895a99cf) (w 0x388e26983f30f79 0x340270cc22d1c31 0x33fc05189d312da 0x203431f8aaa9c4b)) (q (w 0x2c5411689a51c36 0x256a70dc1630722 0x201c47283170c7e 0x1b2a70dc1631c36) (w 0xff42438723125e 0x316c599819f152a 0x58c70d8dfd147e 0x388a70dc01d18ca))) (q (q (w 0x1ffc712819f0346 0x386e00e8e1b1166 0x24bc00e8d791b91 0x22ec6e18b150e46) (w 0x1e9a70dce1b11ce 0x316c25f84d10772 0x386c6738a95086a 0x25ac04d47a798ca)) (q (w 0x385c3d3409b8d0a 0x386e2f58aec8f4f 0x345e111826f1a2d 0x115427f81211719) (w 0x11a47074e2388a2 0x295652a8b149c4f 0x1ab60fa86ad04d9 0x37c2714c16318fd)))) (q (q (q (w 0x37c651084df0772 0x12dc715c4351529 0x24f41df879e9c5b 0x2aac3c6892f134a) (w 0x2ddc7074e2f8c7a 0x2dac718caab134a 0x286271acdf11c67 0x2ca46c84a198766)) (q (w 0x31fc4604d919666 0x38be717816318ff 0x106421d85c50b95 0xa2450c8341096e) (w 0x2c541fe87c50fce 0x256c4d2830d1c1e 0x6a40d581631556 0x58c717819f18fe))) (q (q (w 0xecc1dc8a2c92b7 0x38be365801c98ff 0x724adc7a712b5 0x9bc14487bf0dc6) (w 0x291c4c684b71432 0x36443cf84e10e46 0x190c4d888c11a1a 0x38b2371c7a712b6)) (q (w 0x37c45b5895b98fe 0x1e9c71a86e29363 0xebc23f8a189c5b 0xcfc5b08cd288ff) (w 0x28642a582870502 0x263c50c4b618772 0x7d470784b70e46 0x741fe84350146))))) (q (q (q (q (w 0x190c45f8865152a 0x2dac3718df11c5a 0x39c22b46e38f4e 0x10d47114457800e) (w 0x1ef41448a19096e 0xf341ee8c4b1512 0x263e456891f14ba 0x10d421d84191a81)) (q (w 0x28641a084b705e2 0x6ac3ef87bd0512 0x36244c7819f0352 0x263e45684bb1b3a) (w 0x218c051822d0d59 0x291c63f84b69513 0x263e5b5898f09c2 0x247a6a0c2891431))) (q (q (w 0x1ef4711c3dd0356 0x138452384b71a82 0x26c4456898f1b22 0x1e9c37188ad0c86) (w 0x1ef42ab8b92931f 0xf3c1ea83dd13f6 0x223448f8a5d079a 0x190c5558993115e)) (q (w 0x350450986189363 0x6ac3ef87bd05f2 0x263c30089b10352 0x1e9c2d886e3115a) (w 0x32742348e068dc7 0x115e22b85c4931f 0x2dac4c78df112b5 0x1e9c37188bb02c6)))) (q (q (q (w 0x350465b8dcc92b7 0x13844af8a47096e 0x381c6c883910e3e 0x263e45d88c911ce) (w 0x75c059825f0a39 0x8fc18f8079046a 0x37426d830b060e 0x1a9436d86950e9e)) (q (w 0x208437a89e90ce2 0xe4c1c5842b0dd6 0x1c9c3cf8e0f0992 0x25ac4d28a290ce6) (w 0x1a1434386890d06 0x24c589835f06b2 0x20fc65b87cd0f46 0x75e0b188d51132))) (q (q (w 0x10ec2e584570c31 0x6ac0eb423f886a 0x8fc25b8d410f9a 0x263c29c8df111be) (w 0x22ec0b1895b0c02 0x5bc5b586e31192 0x16c42c287a70976 0xd661c88e1e83af)) (q (w 0x388222bc809100e 0xff470744c9862e 0xfdc338c37b08a2 0x12bc0dd84d307d2) (w 0x269426484570956 0x115e0eb8e0b1556 0x8d20b2c35902c9 0x1a94564819d0146))))))) (q (q (q (w 0x2e1c37580dd01ae 0x11bc1c9838b062a 0x58c3cf8e0f02aa 0x23844728cb50756) (w 0xd1c0b288c1119a 0x24bc33289a512ba 0x10fc31e8aab126e 0x1bb20b2ce0b0b62)) (q (w 0x115c0b24347941a 0xe3453b416583ae 0x9ec2868bf918a6 0x1ef418a8a8314fa) (w 0xdbc1f78daf079a 0x264c2ef85dd09a6 0x36b40dd8b51142a 0x22d47058ad51556))) (q (q (w 0x2a0a13dc8b31172 0xf6c65a8dad0c0a 0x22e4459827b115a 0x75c7058165116a) (w 0x13c45d18b5282cb 0xd661f784d284f7 0x38c21c5c3fd1c4d 0x75c7058c6519ce)) (w 0x45782ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241184),(1,1338782651207984607975840436797446),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,46),(16,127242025229758921382625287),(19,1085494517749588166),(25,117661100073106),(26,127558852821160),(29,209530010094338696736556621852831749666599765115322385),(33,7416311777694326096007),(36,954875282531164297),(39,70427603630808318149271692),(40,7708172398800220013494626989596701),(41,1753174),(48,126033247002113479417102347),(50,6494024117452704669832),(54,129207784038539),(55,1094495120404078731),(56,810742502202212376),(71,1292559484488859662),(77,710651029516279349369333309466),(80,16712106137),(82,1179791),(83,1657393389933232205),(97,1450038),(103,309515236545801054768156917789),(104,9335151511563211866289),(127,465519862336850895076083253388),(131,1139543212648169648),(138,1085497818096500936),(143,118477903405421912725274630),(150,337599989490938501082582771849514677821472),(153,94909310618605151255388186),(170,1032536902406527520764768780347),(171,1089999768255258790),(178,623996742166819347554834030651),(179,1825580289944514897476308764278790),(201,36572035410388215885144078),(202,31133086873864435642056721),(215,16980582641),(223,284756435538809090376894529542),(226,80273610948643),(231,98967590600871),(232,9298240006262598221958),(233,14362542103),(234,124804368777350),(235,9298253520364847685691),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(244,194621209362531),(252,53199119357155448965939336),(253,1085496716772876433),(254,10847144907794660253702),(255,235852425551898),(257,11275657350),(261,1139539913509396685),(267,127008761233542),(268,129207784521866),(270,900821639964467334),(279,2170465435547780508135207559380998),(281,120410281820243),(282,10994736874783114616842),(283,10994736881380184383498),(284,11544125578),(287,9187573049875075080392),(295,71032730812560617791135882),(296,130304208887976),(304,1139543212648308912),(317,57494222599009442308622323437616595035),(321,1121528812594897041),(334,623996742093032377854448730280),(335,11289920813158069854226),(336,11289920815357093109778),(338,12081062034),(339,16241819827),(340,16443400371),(341,16241811602),(357,12684796050),(414,3948013076934067175438),(419,15680218910242854363183),(420,1139547610023198873),(421,14794739153262386675778),(428,123708548317329),(433,12027736550504451858438),(438,128108541304966),(443,2434136767347830231678982132613144),(444,133605763907630),(453,116007067410491),(459,12175328519691929477130),(464,1053962723422060682),(469,193522167455817),(472,129207784546474),(475,435806883542358030672054009992),(488,76473487400253688167137481),(491,8892389116998885998797),(496,4722884429816101527578),(498,7464540824947335925644485429248047),(500,123709286916241),(508,131956429430928),(509,133605830893749),(511,9003105606939157643476),(517,576524531696156754),(518,576493741612023834),(519,12470404365078758055954),(520,183632065593358),(521,12470512453668838203410),(524,118211795427475),(535,7627107077052457967525339045756980),(536,4722848401019082522671),(537,579423642843552277864477098006),(555,5111781311829993785815607198572603),(559,122408203798455938494070850),(564,2842752),(566,1117015867252736089),(572,1135035757280059467),(575,132506923409581),(593,16980336840),(605,138553499271324),(606,4169450606599229603872),(608,1139544862318100653),(612,8965694149300729634845),(620,194620672491619),(621,194621209395299),(622,130307833077937),(624,15705358563),(625,16242229475),(626,16242262243),(632,76171477315286115515269330),(633,4193041052453414041352769845756149384232763439),(634,91277773661069779199713294),(647,9187573055373639852232),(649,1139537714485706909),(652,7627077366491404415415201427030088),(653,9187564032779745624237),(654,891425031574052344718489354278),(659,9187577554025263235241),(665,136905574064329),(666,123155772473377),(681,7563930766829495091339),(688,136903493353653),(691,1139537714016346311),(692,2515288693821595292415957181939761),(693,13429788193594314162220),(703,139104395993248),(704,197367706468366),(722,16711852216),(729,16712007841),(730,114852675792885822152736819),(737,13208337187767973240879),(738,12416606354),(749,132505379938449),(752,297140974714950986839901093940),(753,307042983687456028022492430370),(754,139104395993241),(763,16443654333),(765,1139547061408850093),(766,1135041812513841332),(769,4722803382066648162318),(776,13429788193594314154028),(782,2066283061724913541134),(787,11585037196439035723823),(788,1562819447831298156),(794,9335147006313780191410),(798,3539072),(805,14905550244087023403104),(806,14351864145614343323654),(807,2941243),(808,14499438098204019736582),(809,1734183115005916004366),(810,128451098641342737766514699),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,15101198481),(815,3449143),(816,31435871654542306642878486),(817,3514655),(818,3547451),(819,8966104026352293486731),(820,14315123789751604543522),(821,11585361481452877209647),(822,14647165183078376472610),(824,12766115287839349104699),(825,3481873),(826,3547409),(827,6789154008234084860039),(828,3449113),(829,282270278373146871828672757766),(830,3416349),(831,262474119626695491017844785186),(832,1414199006430904349),(833,3383583),(837,1085494517279621265),(838,2351232),(839,14794739135668052885538),(840,14499591248083033849922),(841,14757976291497346990176),(842,3187043),(843,2150183023526277184971203076702218),(844,139104933011640),(846,1135044011537080521),(847,134704336044232),(851,3023151),(854,4722830383870988599310),(856,316946806048744545341571121166),(859,11326751249810657181730),(860,136905574113481),(863,70374851756058),(866,3547447),(867,282281160218219465731658104847),(869,1288079525166833696),(870,32340979549718945017839630),(874,139104597401773),(878,118211191832711),(879,14647165200672710262850),(880,2028448957264014187361744988487686),(882,3318091),(883,1085495617529675945),(884,6789217058629136621704),(885,15052993570294320398402),(886,13355929156955450859567),(888,9187573052624927908041),(890,14942313105852063088706),(892,3023183),(895,1121529914053189863),(896,3514703),(898,3187027),(900,80273610948709),(902,3383639),(903,9335137998015416770772),(904,1139543212648317146),(905,3514711),(906,139103322120337),(908,3383643),(909,1288079525166833686),(912,3514715),(914,1035926881885814886),(916,13024522781073219616848),(918,1135041812513849533),(919,238046415110161),(920,1089951383434608754),(922,1080962878159519856),(923,702641815480746012),(926,1711436585998639164),(927,4612194984014522056752),(928,16645005501),(929,36574286156395326617550880),(934,1116991675178483832),(937,2973999),(938,3948044634570071957551),(943,14942159963120948363279),(944,132506251952285),(945,1053922586415644778),(947,9297861641219789971484),(948,8855473062466562695215),(949,4722911480553876881456),(950,3210003717241516040217),(951,133605361377430),(953,38690238458685894813351992),(954,287236849347309189185243791398),(955,3449203),(957,1135043461848514770),(959,3209985700644520198170),(961,127558852329543),(962,68725987016736),(964,11179190810219624415279),(965,3088737),(966,68725986951200),(967,14698479773),(968,16712007893),(970,508963939007463456),(971,1950089428668301334),(973,7302553858654636807934968194465862),(974,132506990682320),(975,190221619118139),(976,1121520012542247048),(977,360326455244308497),(978,576509136654090262),(980,190770636734478),(981,34758794281953104350093326),(985,11585118278274758623261),(986,1612413468148555814),(989,1950106471098482714),(1001,684627416971264024),(1006,13208332681419566800943),(1017,1634837454752464918),(1018,1121528813870096557),(1032,1008926176990273692),(1033,1396163716999209010),(1035,80273610948662),(1037,80273610948666),(1038,98968060395688),(1039,13651712112015071395890),(1040,14315123807345938333762),(1042,981864992377716826),(1044,1008886590141939808),(1045,481935191867392022),(1046,157232310435857),(1048,576491542320398361),(1050,38689205305894383684870173),(1052,70375925571666),(1054,116007067541595),(1056,1135006073687965820),(1058,98967925956662),(1060,1049431081818857606),(1061,2974031),(1063,131951059804241),(1064,284758853980834193189330411567),(1065,2535600817311215543840439949131810),(1068,1558295504352665629),(1069,129206643695786),(1072,1080987064529297504),(1083,1008923972396064826),(1093,98967590625448),(1102,4722830383871055749134),(1103,9335169524304802873450),(1109,1080983767806246939),(1146,133605361377478),(1147,1008885488952279089),(1148,940940819941246109653683413072),(1149,1504264404458881094),(1150,10552618597778296373360),(1151,1089956881932107809),(1152,1360113478899417105),(1153,1616922565938053217),(1154,16624574910307145563291670),(1155,2941231),(1156,9150621011627119288416),(1157,1288079525166710806),(1158,3449209),(1159,123151745507355),(1160,1094503917638443206),(1161,1288077325875019790),(1162,126458467762203),(1163,481935190055428110),(1164,508960087361191958),(1165,3383424),(1166,576527279736946744),(1167,70375254392864),(1168,16242073755),(1169,576514084523606048),(1170,316949223900487379383126261798),(1171,3481959),(1172,4722884455657577693222),(1173,3088512),(1174,481938492549734414),(1175,3547423),(1176,238046415110158),(1177,11142297321521979711530),(1178,9039999100585275711690),(1179,3506304),(1180,2482463),(1181,118210788794503),(1182,1288079525166710798),(1183,11142315338119512449038),(1184,1117015867252219962),(1185,1135043461982617785),(1186,157233317150742),(1187,118211527385238),(1188,8892375605098747011206),(1189,1771099123350495248398),(1190,14351864157160289263626),(1191,31133049948863736691679246),(1192,1139543212648366288),(1193,1139547611231568050),(1194,1139543212648317130),(1195,103914385932346),(1196,761196308224704648),(1198,3514721),(1199,3481935),(1200,2744448),(1201,132506252288160),(1202,2744623),(1203,1292603468309725216),(1204,3357640720776872411162),(1205,3416379),(1206,2580767),(1207,98967926169768),(1208,1134987379708313724),(1209,594245071879327059109264850984),(1210,3440768),(1211,16980385992),(1212,3481903),(1213,136905372786872),(1214,2810167),(1215,1292563883072208918),(1216,3449175),(1217,2810143),(1218,3247018808625516986390),(1219,2547999),(1220,3122240455364105195389349438561857214248787978),(1221,119861129461783),(1222,3547439),(1224,1117015867252219958),(1225,3416445),(1226,1121484278414344328),(1227,1932094270068727822),(1228,18136064257745605194104854),(1229,1139547611231699122),(1230,1094504467595583658),(1231,1589888876028755982),(1232,2892111),(1233,139104395993297),(1234,3416411),(1235,1013424823445880886),(1236,139104933011688),(1237,2744607),(1238,157785287868430),(1239,4722803382066446860314),(1241,136355549806721),(1242,1139543210634641553),(1243,136354475286582),(1244,1135039057694302232),(1245,9150666051479267508390),(1246,13208413754460270542886),(1247,11275657359),(1248,1117019166458519654),(1249,1771099121151471960078),(1250,6912663591),(1251,9150670557827942449320),(1252,126454307012635),(1253,70370891841550),(1254,3481969),(1255,127008761258150),(1256,129206173802669),(1257,94905289007684416478355482),(1258,136351858401432),(1259,132502963200105),(1260,1035947767102824487),(1261,284753715308032908034016755734),(1262,1670866251771428886),(1263,16926990841658739207225358),(1264,16624574905800796888285198),(1265,2028404386284037923462673126735878),(1266,53198971783200660266270860),(1267,810742502202146832),(1268,247615514018863101733507317766),(1269,3416435),(1270,35063091961344752762634262),(1271,11142315338119445266446),(1272,13651153631026661179442),(1273,576510785049026589),(1274,136355146301483),(1275,134702188298408),(1276,3121467),(1278,8892393616199057277072),(1279,1661854653933207566),(1280,113643749955255696299327544),(1281,1139543212648317117),(1282,14631002247),(1283,8560329705974398501049),(1284,936859236700323945),(1285,6107349019),(1286,3481963),(1287,2974011),(1288,11585073225236054728730),(1290,3416427),(1291,128646484713515),(1292,16174915760),(1293,4125806661722910743014263376384913609589063714),(1294,1085497268072218825),(1295,309519165923712734181814820878),(1296,1094504467595583706),(1297,1711436585461702716),(1298,1094495120404332698),(1299,139104932765880),(1300,3449191),(1301,15101288648),(1302,9150670557827942711496),(1303,123159329702032),(1304,1135044011537268948),(1305,1121529913046376658),(1306,12685041810),(1307,1121530463741853896),(1308,2028466291749516060052333485178886),(1309,6383294111765882896523),(1310,1013428127685329041),(1311,132506252378321),(1312,128107333427404),(1313,15101173920),(1314,136905573728361),(1315,16309305557),(1316,133605831172309),(1317,136905573867689),(1318,16712106153),(1319,9664118799),(1320,1094502817254269082),(1321,157233317150746),(1322,157787099979802),(1323,576493741612089370),(1324,576527280542253112),(1325,563016481593032760),(1326,70375254458400),(1327,127008022642823),(1328,132506990731433),(1329,563003285842837578),(1330,1139547611097473232),(1331,127007620407462),(1332,1099011915513651410),(1333,1292566082363932698),(1334,76473708761179823500034248),(1335,2066283061724913516558),(1336,138554371817644),(1337,132506990739625),(1338,1062978719844090060),(1340,1121528813870252208),(1341,579423646274921403949964025888),(1343,1288059731944095769),(1344,3473536),(1346,132502963167313),(1347,190222692999197),(1348,65891180017421950684454959),(1349,1288061931168702486),(1350,7933050323380293140618),(1351,85772108693537),(1352,190767012429838),(1353,193521630584864),(1354,126458267320520),(1355,134156727762995),(1356,1292563883072307222),(1357,1135039063265132746),(1358,7748434220419281494070),(1359,133605831123122),(1360,1657386792527921249),(1361,1053965472737525835),(1362,1585333595798052896),(1363,14161633480),(1364,576510784042172438),(1365,3408000),(1366,3121280),(1367,70377133736044),(1368,55616491349509745386070151),(1369,544999334170386520),(1370,132506252435665),(1371,190767415115790),(1372,98416492470406),(1373,9003105598138634920070),(1374,13208990287230585815110),(1375,1121528814205984976),(1376,15200693644017212915800),(1377,576509136654090295),(1378,15906537672),(1379,12618090910408166268950),(1380,576493191252230170),(1381,123709018022033),(1382,123617129618052973334986786),(1383,9335137998014275797193),(1384,1288077325875019802),(1385,576491542320398358),(1387,14430126215),(1388,13208413754460270772294),(1389,1950088878576943126),(1390,55616823422429918951276689),(1391,136904701657257),(1392,119861130453138),(1393,70375254458448),(1394,6678442016945235722380),(1395,1288077324331458574),(1396,8966176093294126874824),(1397,1044962122311319761),(1398,136905574195431),(1399,111834825621627466419028018),(1400,11585037213481465954351),(1401,1040455773098917927),(1402,16712081577),(1403,129758143275051),(1404,139104932528309),(1405,1058470171877408877),(1406,896342341883292443312474710090),(1407,360326455042981905),(1408,9298276039463033012434),(1409,114907555831896),(1410,4722803376018931580942),(1411,1094503917571096746),(1412,626471110829865676385589756092),(1413,16443343048),(1414,74054491553924620269092890),(1415,14020102025498287628317),(1416,6789163015433339715729),(1417,157232310468625),(1418,190222692999194),(1419,508965587872096273),(1420,333304857480085518),(1421,64079857652130375701569672),(1422,1139544312226742453),(1423,9298244509318241714380),(1424,2973824),(1425,73753441168080967731863643),(1426,1012721393541574235948188811274),(1427,39881586497183741521770913742486511645),(1428,1121529914053157077),(1429,2028456387322249135360833805762570),(1430,1008905284121591904),(1431,1585399016739749920),(1432,70370891874326),(1433,9298280541963685781712),(1434,492747810991224017340240771176099479879714),(1435,85768014348315),(1436,1032515441575166157706720935962),(1437,127558852591655),(1438,127000640020519),(1439,1139540462124204220),(1440,508947441568129041),(1441,1094504467595583690),(1442,2535600816102142132265419658395682),(1443,70377133735996),(1444,15089733922307694616582),(1445,14942272563556993163270),(1446,1135030261869674529),(1447,856689267492555752711668318214),(1448,15101132957),(1449,76171292834334579537576138),(1450,14428987415),(1451,247615514129584100224161562642),(1452,1666466567536140370),(1453,117657945194519),(1454,277331515939597768003812868140),(1455,98967590600758),(1456,75264598474127205539070113),(1457,70370891874321),(1458,1288061931168702481),(1459,1630361895557619754),(1460,2535581007851665260734022372622370),(1461,138553499271369),(1462,103915124400182),(1463,101716369547318),(1464,14429634643),(1465,86446239585502833955692576),(1466,190221619183645),(1467,126458267238483),(1468,132506990542953),(1469,1139544311555875029),(1470,14462706768234112671750),(1471,37783101309035418944249882),(1472,13651113095330338922551),(1473,1089998118048161993),(1474,98416425255046),(1475,282280555275775397087943393298),(1476,133605831139541),(1477,1139544311555596466),(1478,133605831098514),(1479,1094498968963571890),(1480,1135044011537342695),(1482,1094498968963571858),(1483,14430126103),(1484,16980181149),(1485,1089990971021230278),(1486,959354691829022856),(1487,1053965464549842987),(1488,1012735900393173226457181380626),(1490,846853145309220565352855535686),(1491,13577366650333038387277),(1492,32340979549720044529565710),(1493,32644945066125572801159182),(1494,11544125595),(1495,127008023060630),(1496,810742502202245148),(1497,111829881506892948957519927),(1498,8929206034605918527689),(1499,32644945066119525420056590),(1500,576529479901274220),(1501,1040449725651321031),(1502,113652604392412726822567977),(1503,1089990971021205705),(1504,9298244509318174744777),(1505,2089335797133173826439968242941962),(1506,14429085719),(1507,1085494518957547718),(1508,1085494518957662409),(1509,76473561110659443088392348),(1510,132506722107537),(1511,132506990485703),(1512,1666466566462398514),(1513,11275657367),(1514,132506990485680),(1515,1049465722005807314),(1516,1080943079298834479),(1517,1040449725651370188),(1518,111829918476942290041921591),(1519,129206173646957),(1520,222108463186019),(1521,1085496717980950733),(1522,103915124400267),(1523,1878064824006098994),(1524,576487143736950822),(1525,14429634631),(1526,1085470876638642321),(1527,11437499272096421175334),(1528,8929237561452778823840),(1529,157786026164253),(1530,136904768807138),(1531,13060772240176380764199),(1533,9298280542513911201996),(1534,9150670557278186635437),(1535,6973698010165114249352),(1536,1135044011537342665),(1537,126458267271368),(1538,3456780219054525053593191237696735566205599778),(1539,1058470171944525994),(1540,16712007833),(1541,127008760782983),(1542,9298244509318241558704),(1543,6493974569610265067601),(1544,16711360617),(1545,1035951066040360999),(1546,1121528813870399654),(1547,11585118260682304167978),(1548,16616688715103144019930474951534026758),(1549,136905574211810),(1550,139104933011682),(1551,4169279445070015340561),(1552,13577380161131920097297),(1553,70371898556438),(1554,1008885488952279121),(1555,1540279456911474743),(1556,131951865233435),(1557,1085496717980573866),(1558,3209985700644520198158),(1559,1504264404458881038),(1560,100954161410866409458188302),(1561,11031450212346624032774),(1562,1089970077414260850),(1563,98967590600762),(1564,9298280541963685331113),(1565,9298276039463032791218),(1566,9298244509318241452204),(1567,986406529182908563),(1568,1121529913448792245),(1569,1094503917571063974),(1570,1094503917638443174),(1571,127008760971335),(1572,9298276039463032750258),(1573,9150566928848098377817),(1574,1085495068646342832),(1575,104584701487575831778353185),(1576,224308023312483),(1578,1504261105521393734),(1579,1504261105521393678),(1580,136901614207111),(1581,9298172442926768193692),(1582,1139547611231781052),(1583,1035891143395270710),(1584,247615514129579596624601300998),(1585,9335151511563211866284),(1586,138553096478876),(1587,118211594092690),(1588,1085494518957547689),(1589,7416311777694326096017),(1590,905307647808536721),(1591,103365435777184),(1592,1121528814205984944),(1593,1896078671618916402),(1594,767614100285683728870908674075),(1595,1139544862318485692),(1596,16712097973),(1597,4722852930459850465327),(1598,128105185681579),(1599,1117025214175748296),(1600,85768417001505),(1601,1508763056686776390),(1602,73148498570861901959028936),(1603,1121530463943221479),(1604,13355929156955920621615),(1605,129758144512172),(1606,108203104088588605979025455),(1607,1044962122311016615),(1608,139104463233197),(1609,1139547611231772903),(1610,8892398125847945208020),(1611,127008761233547),(1612,127008761233555),(1613,1121524415823773900),(1614,138555109933185),(1615,1117024664621293736),(1616,549957784193497929607120731413282958934050),(1617,131955691233424),(1618,128108541436114),(1619,557128634464950065476003823750),(1620,123708548317321),(1621,1053910490579599466),(1622,7932928706946014584967),(1623,13208386729564038815782),(1624,123154966257689),(1625,1121514518809747640),(1626,7584096344),(1628,132503232192566),(1629,70370489188366),(1630,131947905556534),(1631,10469425179),(1632,86446830160536372779540512),(1633,157233317101590),(1634,10552519480649047556143),(1635,1094504467595583665),(1636,14020088512500852023325),(1637,9298240006267967209642),(1638,9150675058121249792105),(1639,1085492316847087784),(1640,139103456174248),(1641,124806650757288),(1642,1089950282312196177),(1643,1116961434917298230),(1644,12618090910408166268953),(1645,113643749955257346237980728),(1646,133605361377415),(1647,85836500474483299611451403),(1648,136903225057464),(1649,9298240006267967250602),(1650,68727597850684),(1651,9298253517067185242268),(1652,16711999657),(1653,11437499272096421175318),(1654,1121521114201555112),(1655,70373710807054),(1656,1053941280395296874),(1657,1504255606821888014),(1658,1080949682677350433),(1659,136905372401833),(1660,9335137981520594567344),(1661,1139544862251368629),(1662,31131869213123432084062222),(1663,119857236893723),(1664,10552519480646496944142),(1665,9298280541963685781730),(1666,3039519),(1667,1292596872448065586),(1668,4746623636261940145002764738756622),(1669,8966099522201434030248),(1670,1008926170479853643),(1671,94909606117808148738621487),(1672,9335174027362258354361),(1673,569498362565343814608765706272),(1674,2951812344557387202574),(1675,6530917588005118468143),(1676,1094502817254269129),(1677,1094495120404390089),(1678,28455182449),(1679,1396163716999208998),(1680,103365905481785),(1681,94909975115782900746747951),(1682,1288061932712206361),(1683,79171347234849),(1684,1819518574713471015),(1685,59822521789457141373682874577469112358),(1686,138554572284001),(1687,100953940049925980071526414),(1688,91282533492991351870316558),(1689,109412398870107956040917039),(1690,1504258906229702670),(1691,1288055334098911249),(1692,10551947470166701637649),(1693,76171477324297712480788658),(1694,108203325476538538166509615),(1695,1080992560945946667),(1696,16174915729),(1697,1914089222441812010),(1698,20106601885204116591857456178595725346),(1699,14351864159359312551942),(1700,1121530463808970936),(1701,576522881220673568),(1702,563012083009732650),(1703,1085497267669303441),(1704,131953543487632),(1705,123705796829329),(1706,1288082823701569558),(1707,1008892084880678937),(1708,1396207703839662130),(1709,21270183481367067735327128900281384994),(1710,8855139796090580492315),(1711,173174826385422),(1712,2213875024314650247182),(1713,123709286514833),(1714,247607957310063223079140941863),(1715,1139543211574272176),(1716,8670956114573656211590),(1717,981883686357368922),(1718,85772108308513),(1719,13872496542763753201720),(1720,1139543212648358057),(1721,1121512869475221688),(1722,8892398123648451748008),(1723,136354072559643),(1724,16175079569),(1725,11437526291494759424041),(1726,1094503917571096749),(1727,98967925956720),(1728,123155504037921),(1729,91282754799923772919242790),(1730,101166680875153),(1731,8929075406574271570034),(1732,981888633891168346),(1733,76473745663672969002844328),(1734,1139543212648317100),(1735,138553095847963),(1736,623997044398305785206686875866),(1737,10552519474048621871126),(1738,1089950282312065105),(1739,1135035757279698987),(1740,4722911480553876947000),(1741,76171219020334484220641449),(1742,1135039612953878697),(1743,1080994214576455824),(1744,6789194545029046280331),(1745,76169115848285464615452828),(1746,119857236885531),(1747,62870636594530327215554694),(1748,103366442352689),(1749,10552519480646496944150),(1750,576529479565713515),(1752,1116971880478531599),(1753,123705595469969),(1754,68727262158908),(1755,1711436585662947388),(1756,12323073612915602309167),(1757,8634085101539662078048),(1758,1292583126337806365),(1759,10551929455767185498137),(1760,72544182901655031775617067),(1761,9298140883638609731611),(1762,981868291314892833),(1763,8043483048051938164750),(1764,86447494243329625943932975),(1765,1134992876326101017),(1767,8264992619920727711840),(1768,828761849050955933),(1769,12322934004626560786446),(1770,76171182140359338062487722),(1771,15975862238317105119246),(1772,8523409190181699584150),(1773,1288161449924108400),(1774,103364830896177),(1775,846777896358117521),(1776,623994324019996167825358405792),(1777,12322934004627232448526),(1778,133604958683314),(1779,55616380669045303061651592),(1780,1139544310817661106),(1781,56825306493165181198278796),(1782,14631395466),(1783,138555110105273),(1784,9298253517067185291482),(1785,8080642289268698595479),(1786,76171514204273410609610896),(1787,1085466478122459304),(1788,76171477315288864562888904),(1789,8966158071747718054092),(1790,9187573055922389033160),(1791,118211594559689),(1792,5111783787407730203222801297006730),(1793,64078972100324597892792456),(1794,138554572284025),(1795,12766281934770598281242),(1796,14429577351),(1797,136355549028477),(1798,8043429004856409718806),(1799,190221619183675),(1800,409872650027139094),(1801,15101198493),(1802,132506252378269),(1803,16175079581),(1804,481935191934722095),(1805,1121529914053157045),(1806,4612167953619255377949),(1809,8590729233),(1810,539789009847558706420095647773),(1811,70374851756091),(1812,70375925571643),(1813,126458267345096),(1815,157236270161952),(1817,623991301299582747673440772155),(1818,5111768930011970667255719048994875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273c6ec81e317a5 0x288426f85831bf2 0x160e0dd84af0956 0x2aac4d2867106a5) (w 0x181621082a48bbf 0x12bc0dd85df09a5 0x75c70584570956 0x160e2c18ce688af)) (q (w 0x7c617581f105bd 0x382c0b284571c69 0x160c6f8445783ae 0x1f7c0e08c5a8bbf) (w 0x1ffc54a8d25086a 0x9e400e467198ca 0xfbc1e687bd0b3a 0x19c40dd8b5109a6))) (q (q (w 0x177c458850d10c6 0x1d9431e892f1172 0x19c60eb88b51236 0x2da431682b70c19) (w 0x136c27c820710a6 0x167423788210d2a 0xf6c65a8aa10756 0x28a40538671115a)) (q (w 0x264c4ae87650f0e 0x2aac49b891b12ea 0x22bc44685390b62 0x177c458850d1046) (w 0x75c45a8e0b02ca 0x1852053c4571172 0x12ac25781659936 0x202469f8e1c88af)))) (q (q (q (w 0x39c2e245df91c2 0x115465985cf0ce3 0x2a545868a368d4b 0x2c5236dcc6502c6) (w 0x134a314c5590c52 0x6740cf8103128e 0x33842df8a068dc7 0x316a3a7c52506ca)) (q (w 0x2a5a3d3cc65047e 0x2c9c62d8d09086a 0x7430c80a1066e 0x1e640cf8dd6911b) (w 0x174421d862d18b6 0x38640518807111a 0xd1c38f488d803a 0x177c4038b150ab2))) (q (q (w 0x339c0b1888d062e 0xd1e053801d03ae 0x115c5ed874f09a5 0x12ac25781bb16a2) (w 0xd1e053834708af 0x28c0b1809b1279 0x25ac0aa409b833e 0x1b2c53d868502ab)) (q (w 0xeec027474f9b02 0x2f5c523404f8766 0x1d3c02784b7086a 0x186430a82f9066a) (w 0x17445a3404f803a 0x13e00e809b009e 0x26e30a84ff0b8d 0x10cc47083db1181))))) (q (q (q (q (w 0xff422a8103162a 0x24f434289a51c1e 0x740cf80a302c6 0x199433585c88e9f) (w 0x2c543aa872309aa 0x10ca335c1630722 0x21ac1ed81a90216 0x19ac47088c10fce)) (q (w 0x2462219c61905f2 0x1e523aac1a90216 0x142c13787c50356 0xbe460483411b0a) (w 0x33c443587550fce 0x17ac71488e11182 0x13c186874f0866 0x37c425d8ce9003a))) (q (q (w 0x13e05381d7068e 0x171c2e482f30c09 0x18a440343478c32 0x58c36d83171012) (w 0x1816051801c8867 0x1c8c4978629833a 0xff40818e0f02c6 0x2d4426986a5128e)) (q (w 0xd1c2e884330376 0x75c02780a709c2 0x31941c08e128867 0x1fda352ca370c2a) (w 0xff470887cf0216 0x2a5418b819f0382 0x13c63286db0f4e 0x3fa36dc1d7014e)))) (q (q (q (w 0x281462c824f064a 0x10842df8125000a 0xdec4a382f908a2 0x6ec5a884d319c2) (w 0x10cc35285eb0db6 0x38cc02780a703ae 0x339c2ef404f809e 0x230c053801d08ae)) (q (w 0x75c02786430c82 0x376c1fe8dbc81ff 0x31943d38809152a 0x69c708424f83ae) (w 0x114408187e907fa 0xdec4a382f90f8e 0x2d442698ce107d2 0x1a9421d824f0376))) (q (q (w 0x190c32088c301fe 0x13e05381d7009e 0x26e21d809b08a1 0x67c71240ff886a) (w 0x339c62d801d1166 0x13c22b80ff0ffe 0x33fc397424f814e 0x70c31687bd0f32)) (q (w 0x1ffc3d38317033e 0x2abc57d88b28867 0xdec22885bf1b5a 0x12bc0dd8b5109a6) (w 0x93c35285d10866 0x75c02788b50c82 0xbe46d4424f814e 0x6a405187df143e)))))) (q (q (q (q (q (w 0x33a46c483db003a 0x15643948a93033e 0x12ec0538df11166 0x22d412788ad07b6) (w 0x22ca219c1d7009e 0x2a542df8a9b1b5a 0x174402788b50c82 0x12dc1d781d7146e)) (q (w 0x29c5b58433047e 0x9ec473404f849e 0x29e5558839134a 0x372211fc46910b1) (w 0x13545238c5b0386 0x1c7c4978a0d0a8e 0x381c6cb83910e46 0x22ec6738dc311ce))) (q (q (w 0x1914053424f803a 0x115c5ed88f307fa 0x22ec12784ab095e 0x29e02781d711da) (w 0x1c7c4af8605185d 0x37c447383910f3e 0x23b445d80a71192 0x1f32053c04f03ae)) (q (w 0x67c0e1892f1626 0x10d442c8c5b0e46 0x203c6e18a9507fa 0x23ca127c8bb18ca) (w 0x2a44707427b9c0a 0x40c1fe81630126 0xdec4a387cd08a2 0x6ec5a884d307d2)))) (q (q (q (w 0x13c45d824f0956 0x34b41c5424f814e 0x93c5b588c9152a 0x13c0eb88bb014e) (w 0x29e6dd88c2809f 0x22d20ebc0950021 0x25444e424f87b6 0x10ce41e8b008717)) (q (w 0x269441c8859100d 0xd9401344699556 0x11540818daa895f 0x24dc331846907fa) (w 0x1ef467f8b128bbf 0x177e49b85df0cc6 0x24ea352c3ef1595 0x23ec40046db86ce))) (q (q (w 0x11440ac83551012 0x269438083fd162a 0xe44555893708d2 0x2304686879e8e53) (w 0x1d3e2578b988e5f 0x11545c680e70b9d 0x1e9e5ed84e10f2b 0x2694707883d87fa)) (q (w 0x13c25984b51556 0x13341df8d00911b 0x198c4ae872f0912 0x58c5558937134a) (w 0x1cbe4bf8196877f 0x23ee07b81210281 0x12e24adc56d17a9 0x288426f83b916f6))))) (q (q (q (q (w 0x20461a68810931f 0x2a5463f84350971 0x8fc40049b192ee 0x2a842b4859c847f) (w 0xf6c65a850d08de 0x1fec40488050756 0x1c8442c880d1006 0x246c49b87270eca)) (q (w 0x230433588ac8ad3 0x22d433588e093f7 0x3314323868c940f 0x27ec1df8a139172) (w 0x191c3358caa877f 0xa941918340943f 0x12e46f484190b8a 0x14d46b682891432))) (q (q (w 0x284c50f83bf033e 0x742c2861f13f6 0x25dc51f84ae94ef 0x29de0278a770952) (w 0x27ec3238a1f1171 0x2f2c19182a4943f 0x10842e48b7b12ee 0x13c53b84e10b8e)) (q (w 0x3304116830a94f7 0x121c391892f0cca 0x25b41854a7d82c6 0x2a4667f8d011507) (w 0x28c53e88b3045a 0x20444b1819f0386 0x171c14683fd14f6 0x7453b84e10b92)))) (q (q (q (w 0x26cc39488c094ef 0x172c09082a494f7 0x1144ac4a7d88aa 0x4045e585c919a2) (w 0x29f42108435054a 0xefc0cf85351ada 0x25dc4d9801d13f6 0x4060278a7719f6)) (q (w 0xefe472864511c1 0x256645c86451169 0x2b5c2e58a7d1571 0x28c65d49fb88aa) (w 0x22e254bccff14fb 0x2a5c32283bf0cd6 0x13841b284590206 0x27ec21082a50b92))) (q (q (w 0x19ae67d801d140e 0xd342e38bdb09c1 0x19ac08049fb869e 0x31ba080c04f14ee) (w 0xc409282030366 0x13843a7894714ce 0x2a24458466b8652 0x24dc3908e0f1166)) (q (w 0x287c3358bc90e9f 0x12c430f8585003a 0x2e644fd842107fa 0x2232335c101009e) (w 0x19ac08084b11366 0x31ec459488d809e 0x742e484d5111a 0x19ac67d89b3054a))))))) (q (q (q (q (q (q (w 0x155c5cc89fb0842 0x40425883290c76 0x191c3a64101809e 0xa1c140866b965a) (w 0x33c44968b2c911b 0xa040518bb11ad6 0x25dc5168a611432 0x18cc2f68353167e)) (q (w 0x7408085ef0e82 0x2adc2434741809e 0x194a4fdc0a302c6 0x8b40fa8a078216) (w 0x22cc45888630fbe 0x28c3ca83fd13f6 0x12bc0cf81c109c2 0x1d044088a3f12c6))) (q (q (w 0x13c00e81010bda 0x198c6aa8806895f 0x26cc53d89370e52 0x1ca450988ac8e53) (w 0x1ca622a8103003a 0x2a4a234c9b308d1 0x22b43ff88b5034a 0xff448d872708d2)) (q (w 0x13c4bb89b30e52 0x68c3de4469895e 0x34943ef86a50bbe 0x1ffc43189370cc6) (w 0x19143e545df9c4e 0x251c26981c311fa 0x1a964158b130206 0x134c1e68605078d)))) (q (q (q (w 0x24bc4af86a5033e 0xe440b187230e3e 0x177c1df89591c1e 0x20441a687a707fa) (w 0x4042f684af08d2 0x191c4604469809e 0x12be00e822d13ea 0x177e45c86471159)) (q (w 0x9b435489a51c1e 0x26dc05181f5095e 0x2f2400e874f1382 0x1ca64d98e268d4b) (w 0x1d3c1b2893b042d 0x22d465a8c4b003a 0x1a944d98729115a 0x17b43d383fd0b7e))) (q (q (w 0x11a45cc84b50962 0x16ba080c101009e 0xce44ad44698502 0x15b451089b112c6) (w 0x1a9440889b08d4b 0x172a352c56d1442 0x4b463385d101ce 0x134c0cf81c30382)) (q (w 0x11542288bdb06f6 0x11640188216825b 0x1d0626f8365139e 0x1ffc3de81a31b8d) (w 0x70c1ac474f8146 0xff4713874e86b3 0x2362096c359025a 0x21b23a7c8dd0c8a))))) (q (q (q (q (w 0x13f427b81f50b1e 0x1a24514895f0792 0xd5426a819d0d0e 0x115422887950206) (w 0x24bc371893c8b1f 0x163c1fe8e0f0e46 0x4b44ac81630e9e 0x12a44bb87410146)) (q (w 0x404352801d095a 0x15a411f412d809e 0x1a9c6c1423f9366 0x6944b343e587ca) (w 0x1ffc45a83db198a 0x12e41d1823f115a 0x26cc54a83fd086a 0x1a940968811131e))) (q (q (w 0x40400e85390c3e 0x2b3c1a9412d809e 0x1c6a11fc56d1612 0x2b622b4c9370cc6) (w 0x22c405183db0b02 0x15a445c88ad116a 0x1e54081835509aa 0x26cc00e845508a2)) (q (w 0xd4c3a084b1047e 0x4b425a84b30652 0x18ea2b4c101009e 0x13542df84f91206) (w 0xa942e286e88b03 0x17243198b088b1f 0x6cc02385810b1e 0x7d428687df07ca)))) (q (q (q (w 0x22d443188b10eaa 0x108439488b9115a 0xd4c3a0856907fa 0x12d42598329047e) (w 0x40400e812d0962 0xf7c3e54101809e 0x10d4228412d8c8a 0xee429284ff06a6)) (q (w 0x334436a8c5d09c2 0x29341a382f319a6 0x4042f386990c2a 0x263c63f404f809e) (w 0x15e423441019022 0xf9629384e0868f 0x20e450a85d115f9 0x11a61c88aab1b5a))) (q (q (w 0x2a1a2b4cc7f1805 0x220443c8aab134a 0x221c31f804f0ff2 0x9ea2c0c04f1112) (w 0x2ddc243427b9c16 0x1fe40a98aab134a 0x339c027856904f6 0x13c43c8c650b02)) (q (w 0x1fe45f98b728ad3 0xff40e1837910f2 0x316c599819f152a 0x31940278dfd147e) (w 0x143a2c0c5690976 0x2c5c3dc40ff81fe 0x143e44087f91106 0xcf647088ab0679)))))) (q (q (q (q (q (w 0x19d40cc81730165 0x166c39f8771125e 0x156432083df04f2 0x1ffc45988b50f7a) (w 0xde4051850f1176 0xcf20b9c1c3033e 0x5cc62d43798126 0x3194027858101fe)) (q (w 0x2d8207fc4bb0ad2 0x316c25f8a95154e 0x319407f8ce71c56 0x1eda0b9c4bb0ad2) (w 0x28da25dc7c303ea 0x12fc1dc8173126a 0x339c54a8e2b154e 0x3fe632856901fe))) (q (q (w 0x37920b9c1e31b35 0x15a61a9850f886a 0x6622c0cbc116a1 0x15742a0467594aa) (w 0x10a45238b8709aa 0x36c1448a19096e 0x257c58a83ab1b72 0x2a044d28a150e4e)) (q (w 0x21ec5318aab1236 0x21f42d8843f0b02 0x22041c880ff003a 0x150602788890c7e) (w 0x15042708a470865 0x220444488870c7e 0x16046c84433809e 0x35044b08db88a83)))) (q (q (q (w 0x385443d84b70c86 0x2204444801d0722 0x13c2a084e1148e 0x13c43c80ff0866) (w 0x220432084688867 0x10cc02788891106 0x862219c04f10f2 0xe2c43f446989aa)) (q (w 0x160c42e87b917b2 0x2d440dd835912c6 0x221c31f843301fe 0x150600e804f1112) (w 0x13cc23782731a89 0x220c1ed8cb50ed6 0xe8c1d983b9145a 0x28a41d58e2b096e))) (q (q (w 0x25d44ae87650f0e 0x21fc42e89371236 0x15045b58df110f6 0x2224443863f003a) (w 0x13c40c887d10ea 0x2f641c544f38866 0x1ee44418641003a 0x21fc42e83591c2a)) (q (w 0x115c255804f1112 0x3fe27980ff16a2 0x115e46c81f510d9 0x2a6c54a85bf146d) (w 0x154468b801c8a83 0x15041d783b91432 0x21fc42e887b0c86 0x12dc1d7804f1112))))) (q (q (q (q (w 0x3fc5b58df11c56 0x232207fc43309e6 0x2dca219cd2d10c2 0xf1c1e684d3033e) (w 0xd643dc801d012a 0x1c8c38f892f12be 0x22041fe8391090a 0x12a425688790f4e)) (q (w 0x1ee2242c9770962 0x27fc61044b78126 0x220c5ec86450a1a 0x1ee404a88870d4a) (w 0x13ce07f801d009e 0x1a6452586d519d9 0x13cc2f38541983a 0x743a0887f03ea))) (q (q (w 0x12c44bb848506b2 0x1216027885d01fe 0x24b2279cb231101 0x220443c801d0146) (w 0x13c3fc887b0abb 0x6a43ec4581890a 0x220441e88388b07 0x12d425988870c8e)) (q (w 0x21e4242887b0b02 0x1fe22c0c0ff009e 0x13ca2aec04f0aba 0x19242ae8b990d72) (w 0x16042f381af1106 0x121443d887901fe 0x28c30144f3809e 0x74080888307b6)))) (q (q (q (w 0x191c43c8e2b0972 0x1fe4408887b110e 0x13cc02780ff131e 0x40c4cf4101890a) (w 0x12e61ed89191526 0x1a42aec1390311 0xd0406680c5128e 0x206c03d86b104de)) (q (w 0x6ac3dc804711f6 0x1f640d986db0972 0x7d428680a30eaa 0x220c1ed874110fe) (w 0x13cc42e823f003a 0x121443d88870c8e 0x13c5cc84b3096a 0x13e07f81010652))) (q (q (w 0x6bc2f38811146d 0x4042a08b988203 0x13cc02785e71926 0x2512027c0ff090a) (w 0x37da07fc10b12fe 0x334c6c54101850e 0x2a547158c84847f 0x27e43d94485809e)) (q (w 0x2e0c5a844b99992 0xc1c4fc873c89e7 0x16064cb89368a83 0x190c47481af11e1) (w 0x4344c246038c92 0x16b419f861a8d4b 0x1f240ca88db0a3e 0x7043f5810d0386)))))))) (q (q (q (q (q (q (q (w 0xd6c5c888da832b 0x17845ae8630867f 0x5dc0bc82b30482 0xd2c3838413150e) (w 0x1e8c22683d301ba 0x6542358461067e 0x1a0418b81510eda 0x225446886010b0a)) (q (w 0x264c4d2896b0cfa 0x66c34389810d0a 0x24c0e087eb021a 0x299447881c30f92) (w 0x28ac24240dd910a 0x229c6008b91032b 0x9040cf80dc8483 0x202a06ec4d314ca))) (q (q (w 0x2d4206ec0dd1c26 0x268c06e424187da 0xcfe17985608567 0xc241e3857115ed) (w 0x1a244b5895f1a1e 0x68c0a881990d0a 0x215c4428c35062e 0xf344058af5067e)) (q (w 0x90451f83f30f92 0x24c15988f101ba 0x37606e83f30f92 0x90636986631625) (w 0x2172159cadb0e8d 0x7d44f0446b9a26 0x146e140851a8ac3 0x1786344895f078d)))) (q (q (q (w 0x21a2318c9830899 0x21fa353c8a1185a 0x258a358c805062e 0x342a35cc52b0b66) (w 0x15c427046e3809e 0x34d41ad8c828e0f 0x2a3c00e80a30d4e 0x15c42d583cd07e6)) (q (w 0x14c28582e3051a 0x18642e584d509c2 0x10d452380a10c2a 0xa042f48b290956) (w 0x2bd463c86e3009e 0xa0450c835301ba 0x31e435c8af50dc6 0x37635c8a2b01ba))) (q (q (w 0x21e444089170ff1 0x6bc6008a2a8d4f 0x235a371c0dd0b62 0x1ac44e4887f0d9a) (w 0xf9c2cf8a748d63 0xe4469788a28d9b 0x25ac50888628e37 0x1f7c6df83170d0a)) (q (w 0x33fc0d787ff1176 0x67c0dd81c101ba 0x242c59b47298dc6 0x2d64280473d832e) (w 0x2604226835515da 0x1cf4342868713d6 0x70421f851f03a6 0x374203819f0376))))) (q (q (q (q (w 0xd6c5ba88048e7f 0x26944c0844d080e 0x1cfc39e86850d0e 0x67c0dd80dd080e) (w 0x1b8c39488788e7f 0x1ca40e9873e8e53 0x1ca602981c1087e 0x300430d851f0909)) (q (w 0x1b8c3948337035e 0x22d2242c0dd0b62 0x190440487c706f2 0x1ca65aa83c886f3) (w 0x13ca39fc49b177d 0x11dc37544f3893a 0x1e0c1e4447188e2 0x1864295869e88ef))) (q (q (w 0x28c1e4469f8c36 0x14f629e82688e83 0x6623aac3cf0999 0x41432c476d82a2) (w 0x23e047819a820b 0x82413347718122 0x1e9e03e825c8f07 0x95e55f825714f1)) (q (w 0x2b8a3d9c57118e1 0x29f2408c64708ca 0x20ae324814b0206 0x3146c282851869) (w 0x20e609b813901f6 0x20ae144882b11d1 0x314022813b1b41 0x1ec03488571056)))) (q (q (q (w 0x30d2415c7c90fd6 0xa140a4883d85e2 0x218641c80c504fe 0x20f20bfc17f1015) (w 0x5fc430483d85ea 0x20ac398802b004a 0x202c3e487eb01ca 0x20f40c3834082ff)) (q (w 0x39c155482b8106 0x2fc3748c3490c3 0x20c41e882b050a 0xa144f2482b9016) (w 0x6241928321186a 0x20ae405882b1072 0x1140a480df0595 0x20f41a08321186a))) (q (q (w 0x30d407d8ae49073 0x2e641c80b9050a 0x20c192855d1b09 0x202c0bf882b0172) (w 0x6ac0d287eb0f92 0x229a05cc19f0352 0xecc1a989471022 0x4f447780cd079a)) (q (w 0x36140c482f9087a 0x5fe13f8083064a 0x20f407d8b111869 0x1146c3455d82fe) (w 0x20f42ae813f0312 0x377c61a455d82fe 0x20ae41e80fb0302 0x11405f8dd11869)))))) (q (q (q (q (q (w 0x20f42ae882b027e 0x1f24405817f82fe 0x2e40cf81ab034a 0xd6c0fa89248abb) (w 0x141c23288db199a 0xbc0168857114e 0x1a464f87311c12 0x4f407b80c5019a)) (q (w 0xb647788e905c6 0x2c0c06480690151 0xf422a88a708ca 0xbe32389210282) (w 0x3f401685db0199 0x23bc323802f027a 0x9fc0418d8505f2 0x30d2016c86f03c6))) (q (q (w 0x20f4190817d15ba 0x5f607d8142805f 0xbc1a08285186a 0x1f24405802d107a) (w 0x2e40cf81ab034a 0x6a43f5402d8aba 0x67c6a9402d805a 0xb7a017c02d118a)) (q (w 0x69c3e440b99aca 0xbe47f87eb005e 0x1f222aecd6504d5 0x67c26947318346) (w 0x202a415c02d118a 0xfcc3e48b510346 0x23140cf89631056 0x2bdc4f9482b805a)))) (q (q (q (w 0x2c3c45b840d0aae 0x343c5158151062e 0x22146d983591016 0x2d4453384d29073) (w 0x227413588db03d6 0x9e40d180911016 0x19943c988390f92 0x347431e891b12f2)) (q (w 0x23140cf88f10c82 0x215c437802f005a 0x1cc2017c82b11d2 0x12c44bb880b06b2) (w 0xb601688c5005e 0xf22017c22d1591 0x133e1ed84cf1342 0x23ba398c2791201))) (q (q (w 0xf1a301c6470c06 0x101c35f482b8df2 0x18c6318819c9073 0x1dfe14c81510efd) (w 0xf9c1eb852314d9 0x1c3a1ebc34d06a2 0x101c24543e78dce 0x20f61ef8afe8e1f)) (q (w 0x215e04989ad1059 0x1dd60fa82990ee9 0xc2244ac96504d9 0xb82121c2490486) (w 0x43442b48a18532 0x23fe005839e91fb 0x169a480c4d70ee9 0x13441e84903947e))))) (q (q (q (q (w 0x13a1e8c49b12ee 0xd6c47e490b8936 0x21fc44e885c91fb 0x1cf443c49179a62) (w 0x15b459f473d9b56 0x152c1d68a749233 0x24b6389844c924b 0x2aaa38dc71b078d)) (q (w 0x7342a3493597ce 0xf0c226493b8392 0x29fa1e1c48b033a 0xac0a0496582a6) (w 0xf406680cb02f6 0x25fe29185ac82f7 0x261604283eb0199 0x25da4c7c2f31881))) (q (q (w 0x17d4631499786b2 0x1484626499f83ce 0x1d824d0c9770952 0x3b421241b5836a) (w 0x672247c435091e 0x18245ee498b9316 0x1b1408d8c2719d6 0x1c743bb89810e46)) (q (w 0x2d943fb4609880e 0x67c0e181bb0f6e 0x9b46e08bd88e3b 0x16437049ad84d6) (w 0x21643cf80d70856 0x66400b8721135e 0x54459889370cc6 0x5e48f8a5d06ea)))) (q (q (q (w 0x118e22e84630dd5 0x21c43228a0110d1 0x26be5b388628dc3 0x21524d8cce510e1) (w 0x22ac24449e58146 0x2694455c49b116a 0xf3426949f38d0a 0x25ca4fdc8c313f3)) (q (w 0x19541ba8473074a 0xc4c05789e3026a 0x30646b0808f0cf2 0x7b46b286870d12) (w 0x7cc545828f052e 0xbb408581930e5e 0x21b442a88831852 0x202446788331126))) (q (q (w 0x4d61de84fa815f 0x67c4f280af11d5 0x1fa40e187c70376 0x2be46189fb0382) (w 0x20240a789f30331 0x27ec4f2819f0376 0x83405846559186 0x3d44b9803b0072)) (q (w 0x5e40ba83190636 0xe646788331126 0x5e401dc3171105 0x53c0dd8809033e) (w 0x1f1c0dd880900ea 0x195447640b18386 0x664342867d0162 0x20240cf89e5029e))))))) (q (q (q (q (q (q (w 0x2c646189fb0376 0x26940dd88ab11d9 0x27940cf81990d0a 0x5da0a7c8c313f6) (w 0x202401dc0f50076 0x19f40e087e90376 0x27940cf81990d0a 0x19641af88d882f3)) (q (w 0x4c430d80f10a4a 0x22d405682e31456 0x40c24480391312 0x20cc452847d08b2) (w 0x6ec40481c30f8e 0x2c430081c10fd2 0x19e434289a50cfa 0x66434486730d0e))) (q (q (w 0xd541a587170dd6 0x2bc0a781791632 0x27ec0cf88cf1126 0x28aa18cc8c313ca) (w 0x2dd430d88b50a4a 0x4c4097844105c6 0x2b40ba412f821a 0x30c432680f1025e)) (q (w 0x208458c831906ba 0x1f1c46788331126 0x1fa40dd88090386 0x269433e80b10382) (w 0x257c34386790d0a 0x27940cf81990d12 0x27ec057814f02f2 0x122445a40ad9186)))) (q (q (q (w 0x1a144d2836f1456 0xf4c05640b18332 0x1f1c0cf89e50162 0x30a446189fb0386) (w 0x2b646189fb0376 0x230c4fd81bb1851 0x23640fa81348163 0x142c292886d10aa)) (q (w 0x1a1c51480ad0b66 0x27940cf80b10332 0xde2097c0af13f6 0x1e6c26d85391456) (w 0x1bd4349874b0e72 0x1a94230834b0d22 0x4d646188cf1126 0x16c409a81951149))) (q (q (w 0x4d646c86011186 0xe5c3a584d70f35 0x18c423084070d22 0x654452810d0d4a) (w 0xf641de813511d2 0x1f1c0dd88cf1126 0x18040e087e90386 0x28a405683a5015e)) (q (w 0x67c05881990d0e 0x4bc46189fb13ca 0x137c579413591b2 0x4c01b802111d2) (w 0x120451c8407067a 0x43440488cf1066 0x28ac45a414f914a 0x22940868631029e))))) (q (q (q (q (w 0x4360cc86871186 0x1dc10480f312e5 0x11f401c89890262 0xdc010834b0e2e) (w 0x23a45a784030212 0x22d402788ed090e 0x43421f8a2b12ee 0x4bc09a83d9077a)) (q (w 0x1f1c46788331126 0x1fa40dd88090386 0xe9405786010382 0x1a144d2867d015a) (w 0x1a2433986870cf2 0x27940cf80b10332 0x1b7a01cc8c313f6 0x233c44983d90076))) (q (q (w 0x6ec40481c30f8e 0x2b41d281c10fd2 0x2c40cc86850cfa 0x230c4fd89e5033e) (w 0x1804372864b0de6 0x9d44b9403b815e 0x3cc07a831b1296 0x337c0ba88ed10aa)) (q (w 0xf641c988b50936 0x19f41d281c10fd2 0x67c05881990d0a 0x1d4056805f13ca) (w 0x6ec404803b0072 0x230c4fd81c30f8e 0xee1d385e28073 0x220a03bcb210a8d)))) (q (q (q (w 0x29c2056c8b502c6 0x18f2058c2590c72 0xa6456440f395b6 0x426497819a81eb) (w 0x1a02086cbf312c9 0xa64692812f92da 0x4d632089368263 0x53e34081511abd)) (q (w 0x112c226842b0825 0x5e6208855082eb 0x5444e7878f1015 0x1b2c0cc81eb116e) (w 0x263449788db04da 0x28c016863d0d5a 0xc6629c84e5045a 0x18fc47480dd11dd))) (q (q (w 0x19d445b431b8c82 0x12c4405849b02a2 0x180c462831b11e2 0x28c437802d0632) (w 0xf444b14319803a 0x3184453433d92ee 0xd5413580151736 0x335441e8279016a)) (q (w 0xcf447483590f92 0xdbc45b879f1c1e 0x23444bb84a90936 0x19cc34289a5106e) (w 0x5440cc868912f2 0x7405184b11016 0x5618c88e3005a 0x22dc0a884a71015)))))) (q (q (q (q (q (w 0x18f449786cb0332 0xb400a88c50c06 0x133200ac01d0146 0x202c0d9817f1b2a) (w 0x1fac0cc814b02a2 0x40c0858727125e 0x190c611891b0c7a 0x74051886f005a)) (q (w 0x202a05ac01511e2 0x66445b8151093a 0xc6c31e892f0d96 0x5447880b5118a) (w 0x221400e802d0146 0x334031808a802b 0x20ac2cd402d8196 0x2d60d88c6a80c7))) (q (q (w 0x252a0bfc2231a29 0x11c0a443198122 0xd2e2ed80a48637 0x270a1afc0a30795) (w 0xfc06343798122 0xe960de80cc807f 0xf4645f81a90fc9 0xf4e30c8437084d)) (q (w 0xf664a289ab06bd 0x10de4278c251185 0x1186444876d101d 0xde223ec68d1279) (w 0x180e3df88f71b02 0x27d4257864710f5 0x18c61ef83c8895f 0x2a2a325c5e701a1)))) (q (q (q (w 0x244573412f825e 0x19563d787cf0ffa 0x19e639a86450e99 0x1a363a6863f1081) (w 0x66c5ad876d0ca9 0x1efc32387ca8cab 0xc660a883188d23 0x132a349c6e71899)) (q (w 0x42c4a246a588ca 0x17b420d85ca8d97 0x1b9e497819c8dcb 0x1bce14282f50681) (w 0x1bca38bc5e70b8d 0xd3c71546f3837a 0x1e6e1a68c7e8e97 0x5ea3d7c1a711f9))) (q (q (w 0x19046d6417b8362 0x1dae322876a8363 0x13323e4c3ad1c01 0x19146cc47eb8c86) (w 0x133e32484ce9017 0x352a415c63f1771 0xbc400448378c92 0x1814489484f85ea)) (q (w 0x21be1dc8c5c90ab 0x9b22dfc5bf08a1 0x2ba442c5450ea6 0x54444340af825a) (w 0x4b66148645101a 0x22963e586450f8d 0x2392453c2230ca5 0x22ae40688b9150e))))) (q (q (q (q (w 0x22de45c863f1175 0x23163e6863f0f95 0x2346443863f1111 0x20323d4c7a90911) (w 0x22dc0ac8dc30c7e 0x22d46e988b091b7 0x202244dc89b0f7a 0x221a471c80d0c8a)) (q (w 0x2022474c8830c8a 0x172a478c80f0c82 0x355c3f048f78ce2 0x31f42d348fd9ada) (w 0xec42b789250b56 0x1f7c085886292cb 0x231c176883092e7 0x6f402648318fc2))) (q (q (w 0x21920a2c1450286 0x29ac68048319062 0x36940cc498999fe 0x11e445d49ab9a02) (w 0x11e43218aa288f3 0x1f840858b3088f3 0xdec1fa49e590ca 0x16a42d685770bb6)) (q (w 0x27fe051861c93e7 0x280649b866314a5 0x379a425c84b078d 0x9442aa4a138242) (w 0x25f422642518a96 0x12c58d497d85c2 0x199e1ce8666943f 0x306a516c3db1105)))) (q (q (q (w 0xd645154a4b8bd6 0x12e614c84b894ab 0x16ac28585570ee5 0x13d41e447738b5a) (w 0x1be42ce44f58146 0x2a6a37cc50d1a6a 0xf1427b838909aa 0x2ec21e2c95f124e)) (q (w 0xbc41a04a638346 0x298c536c32314cb 0x25da531ca8f0516 0x12c40f282f5143e) (w 0x29b44f34a1f8952 0x298e547828b14c6 0x1982536cca91635 0x2fc2330c35b0236))) (q (q (w 0x29de4bb849b009e 0x29ee3db894f0f85 0x201447186f91019 0x28c53d81a31012) (w 0xf7c0d188088df3 0x1f2c286866094f7 0x29ec3db87c30f8e 0x110c37089a68cc3)) (q (w 0x262c0ce8e0f0236 0x2f6449789a5121a 0x1bec37e84d31aba 0x1be43b48d350e06) (w 0xbe453b80530cc2 0x79c4bb8a6d05c6 0x740518a1f14c6 0x12a4258861f151e))))))))) (q (q (q (q (q (q (q (q (w 0x9e44a744438936 0x2c5c4354661812a 0x1b8643687f70f6e 0x43c14c89dd17b9) (w 0x1be63e787ff0fee 0x384237ec77f10c5 0x1be637c86fd080e 0x1bf60a382c70281)) (q (w 0x1da60a981630ff1 0x201a3bfccff1b49 0xb24c5c7c50346 0x25da016c2850092) (w 0x179c52640498a4a 0x198c58987b6934f 0x277659889370236 0x25fa531c22d0819))) (q (q (w 0xd543a04a6d850e 0xf9e25483e694f7 0x8fa505ca0b10c5 0x9e447549a7934e) (w 0x2034559880494fb 0x327c2694a879012 0x2a5e0e089629513 0x2eca550c48511e1)) (q (w 0x27ac185848b0a7e 0x101c342896b134a 0x201c3ff877f0e7a 0x300229fc7f90532) (w 0x82427c4aa38b62 0xed453c42098422 0x105c22a43b598e2 0x25965f1896494f3)))) (q (q (q (w 0x176a553cd9d199d 0x21aa55bcb331652 0x11944914ab998be 0x2b261168932957f) (w 0x3232565c6a3046d 0x35942064acf8a1a 0x884424440d94ae 0x101c3048e0e9093)) (q (w 0x2b5648c89508c13 0x1fb256cc0910f8d 0x22a447788b919b2 0x21c1dc825c9153) (w 0x191c3218caa91df 0x140c10f89ba95b7 0xe14110853695c7 0x131c2c3882a8a6f))) (q (q (w 0x1fda2c3c91b0e4e 0x200c3fc8315159a 0xac46504acd8fe2 0x183466d8517168a) (w 0x2b342b285d30c8a 0x1ddc2b186eb0dea 0x200c4ba8ce51056 0x6c432287fb0fe2)) (q (w 0x246c3c385178ba6 0x2034322846f08ea 0x161c5604acd9002 0x19144008acd1236) (w 0x2f6a2c3c80d0ba6 0x10043ff87fd0932 0x136420583fd0806 0x2d1432d84290e76))))) (q (q (q (q (w 0x339441582b70aca 0x19143fd87f11006 0x182c10885d30362 0x174c55986450c1e) (w 0x19142c28a871256 0x84640685d30b0e 0xb8c13781c10681 0xdd43e7860d0b3a)) (q (w 0xc34322847b0a2a 0x336c6ee859c8803 0x19a434a84d90a1a 0x200c26983cd177a) (w 0xac40e086450fe2 0x10ac3e789350816 0x1594200851708e6 0x20ac3b28787061a))) (q (q (w 0x6c4108891b19ca 0x161c40685d30c8a 0x10066ea854c8423 0x8b449f89330d8d) (w 0x1d7c35681e88807 0x9dc33481db0d2a 0x8b4699840304e6 0x11ce0278bb48807)) (q (w 0xd4c1bd85bf1791 0x26a41a986f1163e 0x147c1da8b2915da 0x73c6698c1488f7) (w 0x141c2b3804e8a2b 0x23dc30c45178b42 0x159620b85e908aa 0x3a2c3cdff1529)))) (q (q (q (w 0xd4a2dfc321064a 0x39c22d409b8136 0x1b1e2e385cb09fe 0x1ce42ec84d90815) (w 0xe4c1c8865713d2 0x17663c88c5a8727 0x3fa0dcc1b91aa5 0x2ad426946f185da)) (q (w 0x23de08587708f23 0x42c53f82ed1531 0x27a60d18d369257 0x1a244bc855d0631) (w 0x10b4209455d8eda 0x2cc406b848a8827 0x35e49b872102ba 0x2c12245c11b0ca5))) (q (q (w 0x662543c4950712 0x259e543814b12ce 0x2a1e340896d0ed9 0x90c11a80d51865) (w 0x246254cc309060e 0x44c1e1491992b6 0x147c57543c38812 0x414238425784ae)) (q (w 0x41e48c8106820b 0x84e10d82130a0d 0x134a204ca6707ed 0x10142de44718382) (w 0x1d7432686df052a 0x16242b585e30eb6 0x16400d8247041e 0x32bc1368be906e6)))))) (q (q (q (q (q (w 0x2a04493863d131a 0x1dc1d38aab13d6 0xc5c3ec401b89ae 0xc5c672405999ca) (w 0x9bc1c587d4852b 0xd642d687ad0fae 0xff454a8587194a 0x1fb431f8299126a)) (q (w 0x356a1b9c7d70fca 0x1f540fa8d7b180a 0x18fc3f187db0fa2 0xff470787de8717) (w 0x9b2202c4550ede 0x92417e81db0ebe 0x40c0f88aaf0c5a 0x7d455589a5080a))) (q (q (w 0xe2c3ea8297051e 0x18fc3f187db0fa2 0x26343eb87d90fda 0x1fb431f8aad0d8a) (w 0x18fc1b980150c7a 0x1f643f287ed0fde 0x1dbc66e8aba83e3 0x174c00a804f083a)) (q (w 0x1fb43f781f10ba2 0x7c435c819483e3 0x92647a804e83e3 0x9245cd80271455) (w 0x1602013c451086a 0x67c0e187ad0126 0x13c5c887ed0c7e 0x2d4451587cf0fbe)))) (q (q (q (w 0x1fbc269802706ca 0x258462a402783e2 0x12ac02c87ce85fb 0x540138a3f0fda) (w 0x1660f88b910fde 0x1f9c51582fd0fbd 0x137c5c442fd8c7e 0x1fb4228835505fa)) (q (w 0xfb402c8b29082e 0x7c401383cd147e 0x16648580278fde 0xdf41b389490afd) (w 0x126c02c89771736 0x7c601384a9004e 0x25da17ec49b004d 0x1640f882fd1706))) (q (q (w 0x1244d44027804e 0x13c68d8a2a80b3 0xbf614c801483e3 0x20b21b9c42718cd) (w 0xfda1c5c0930e52 0x10161d98df50e7e 0x190418b815907c1 0x25dc3e787df0fde)) (q (w 0x10141ac81b91456 0x1f643eb81f1002a 0x32ea2b5c0270fd2 0x1f7c24d87ef0c82) (w 0x114408183fd1c1e 0x1a141aa89a508b2 0x24c0a8876d0f46 0x70c3e787ad07be))))) (q (q (q (q (w 0x15ac2698e13033e 0x15ae3ec80270fd2 0x269c60d86d509c1 0x160663c80590bce) (w 0x25dc3ef84b90fdd 0xd3c25587cf1456 0x15ac3f687d90fae 0x251c6ac85068973)) (q (w 0xe2a2c4c37b0702 0x16241fb8a43033e 0x1c0425c83e90f5a 0x18f449b892f0d8a) (w 0x19143ec80150532 0xf343eb856b0fda 0x12e60f880270fd2 0xff424d89f10fdd))) (q (q (w 0xa640ca8587177e 0x25d43bb87d9002a 0x1fb432287d703e2 0x9c3f484b90ad6) (w 0x1eb40a88b628973 0x67c0dd81c30f9e 0x1fb432284b909a6 0x9c3f487d90ad6)) (q (w 0x12e62ab86ec804f 0x18ea2b5cc430029 0x1c7c1868a0d0972 0x8b41c88b1512d2) (w 0x16261e784c68973 0x356a2b2c56506a5 0x88c6ad46b9845a 0x1ae43f3839d00e6)))) (q (q (q (w 0x1b7e3e887db0fc6 0x1b426a8c7312e9 0x190c35c87e70dbe 0xff414c84a70fde) (w 0x4943b78455002a 0x14005807b02d6 0x1f5c3f187db0fa2 0x2a2036c7d90faa)) (q (w 0xcc460746df9c12 0x37c1c48189078e 0x37e20f8455092a 0x301c3e4803f1519) (w 0x16f43f684d50432 0x1f4c63383fd13e2 0xa6436f80a301be 0x1fbc00a87d70fb2))) (q (q (w 0x1a7c665403f8faa 0x16f43f684d518b2 0xa643f783fd13e2 0x1fa206fc7d90fae) (w 0x319a34fcc2f179a 0x1fa206fc00701be 0x2b4c61782e317da 0x12540818389030e)) (q (w 0x37c3e9841f08aa 0x28c01f8083010a 0x1ddc49b870100da 0xa646ad822312ea) (w 0x1f643ea87e3002a 0x1fbc32187d10fb6 0x2e5c65d403f8fae 0x16f206fc7d50146))))))) (q (q (q (q (q (q (w 0x37c1fe849308d2 0x25d43bb803f0296 0x1f643eb80150532 0xfe3f7864300da) (w 0xb8465d83030d59 0xd5422d81030146 0x137c3f281f509fa 0x1f5c0038b9509aa)) (q (w 0x18f4362841d0fb2 0x1a7a06fca81124e 0x1e3c1c48d1b0146 0x1f4c0b48a2514a2) (w 0x190c49b870101be 0x1b43ea803f0fde 0x1b6345878e807f 0xa6414782970805))) (q (q (w 0x2a0435c898d141a 0x12846fd40df8c7a 0x37c3f44403894a 0xfc58f86430fce) (w 0x129c68d8d190fde 0x1f6c3e8878f094a 0x1f643ea87d70fc6 0x190c35c87e6883f)) (q (w 0x1f6c3e887ef007e 0x1f643ea87d70fc6 0x107c00a8299094e 0x5201fc7d90fae) (w 0x6bc3f4441f971e 0x116e32386490fda 0x1f8447e803f1b01 0x116c3f7403f833e)))) (q (q (q (w 0xadc334445b8c86 0x5560aa801488d3 0x743248c130c05 0x21b422b89e08927) (w 0x124e00e849315b2 0x1286436864910c9 0x231a22dc45b0fc1 0xb42301c7cb0356)) (q (w 0x1924456469f85e6 0x1dc43df46df916a 0x217411683188e3f 0x743fb87b710d6) (w 0x34fc3248b9e8e53 0x12be00e84af035e 0x6740a884b1100d 0xbb405c892a8e7f))) (q (q (w 0x1a6400a40b982a2 0x18046cb8a1b0eb7 0x67434289eb03ea 0x7b43348d4704ca) (w 0x35940f981c9044a 0x285c1168891119a 0x16e406e47a3803a 0x190431188c11a7e)) (q (w 0x27ac18387a30c86 0x13640ce868512d6 0x196c334873b1a8e 0x7b413282250392) (w 0x23346b281f503e6 0x7450b822d1122 0x1f263248ada8f47 0xfcc403898b150d))))) (q (q (q (q (w 0x121405184d3036a 0x14a3e9c7c91182 0xc5c0ca8999021e 0x1d844038c6502b2) (w 0x340c3f388d703ea 0x1e4427287d31166 0x121465585b10532 0x21ac30081af01ba)) (q (w 0x1f4e47087c91182 0x6ec40381631255 0x1f563e488c110d6 0x42c67589870e7d) (w 0x1f24460886b0146 0x23043ea857e9217 0x1f5643582990f92 0x242e43582ed1215))) (q (q (w 0x42c343865f0171 0x21ac0dd88071a4a 0x1f244608891119a 0x2e63e488c10afe) (w 0x365c05c85e50fcd 0x22043e989f50c7e 0x2e647087c91182 0x1e8e17182e50f45)) (q (w 0x42c2ae89c30c3a 0x201c3e28dc10146 0x7040dd81c30fce 0x2244466886b033e) (w 0x2e42c283bf1102 0x26b248cc7c91182 0x23344358d650e2a 0x246426988811122)))) (q (q (q (w 0x2e432088e70b0a 0xb7238ac7c91182 0x25e438a82e10f46 0x1cfc34386890cbe) (w 0x220443580a30216 0x16141df864111ce 0x1f9c3e488c10172 0x290c6518d728e2b)) (q (w 0x134c38a82f9132e 0x19041df88e71232 0x1f2446080b90b0a 0xd242bf88e88173) (w 0x1e440da84be8693 0xbe444185a51486 0xd246cb88d10c82 0x365a1a4c0b9045a))) (q (q (w 0x8b4257887b0c86 0x101c02944af8172 0x1fe45c88195021a 0x21e43b08c650b62) (w 0x1904441879101ba 0x1f6450b8d9711a2 0x2e411684af0692 0x1c560d087f8821b)) (q (w 0x28c24d84b10d4e 0x8b425783490fb2 0x2e42086c10d0172 0x1f1a1a4c19503e2) (w 0x8ba39fc7cd0c82 0x7b40f9829b0522 0x21b23d1c2df05ba 0x2102448c8730c82)))))) (q (q (q (q (q (w 0x235248ccb2d0c86 0x33f24a4c8cf0c82 0x24447688df04f2 0x21b4322887092b7) (w 0x53418e817692c3 0x1a3c11786d701e2 0x8b40e4861d05ca 0x7cc0f68641044e)) (q (w 0x66c342867d1386 0x52078c0910216 0xb4c3d1814d8b02 0x270c343865f01e2) (w 0x365c08580910336 0x1f643fc87b917b2 0x7040dd81c30c82 0x21d42578d3f11d2))) (q (q (w 0x2e41168a1710fa 0x2682078c10d033e 0xb7c0fa887f0672 0xbb40cd86870cbe) (w 0x1ee44fa88d10122 0x7040e184850fb2 0x67c05c822d095e 0x237a078c0f1021a)) (q (w 0x1fb20bbc8bf0c86 0x70418ec7ef0c7e 0x190c3df467d993a 0x7043ec468f8f9a) (w 0x2174078810b095e 0x2e605c822d021a 0x3232078c7c91181 0x21ca086c933120e)))) (q (q (q (w 0x432257c8650c86 0xb0c30c46d7948a 0xa1c64e891905e6 0x50c22d47a38502) (w 0x6bc4db83390216 0x1f263d182c10206 0x1f2243ac11b136d 0x1e8c0d7866b057a)) (q (w 0x1dc23e4c2870502 0x6bc05c87cb0c06 0x50c1518032920f 0x140c2838d8109ca) (w 0xce431d85a10e3e 0x7ac16082c3057a 0xa3448281f51382 0x1f244838647136e))) (q (q (w 0xa1c14081af0cd6 0x9bc14480b90f46 0x168428b81568067 0x7d44e080330c76) (w 0xb0c3e4890503d6 0x1e8c0d789b70cd6 0xa1c137828d0172 0x137426940338502)) (q (w 0xce440e82c30c76 0x55e0198281050e 0x340c39287891265 0xaf465c8cd30d1a) (w 0x9bc14680b905c6 0x21c2151c281050e 0x42c28bc8730c7e 0x121433e88c50ee2))))) (q (q (q (q (w 0x1e4445b45a1833e 0x25ac18581630e3f 0x234404882690d52 0x186405c85a1118a) (w 0xcc4fb81570546 0xa3414382890502 0x33845a8403384de 0x68c478815789a6)) (q (w 0x115433180531226 0x9a407380ef0d5e 0x1cfc6a88091054a 0xce4448843304de) (w 0x1fba151c27b066a 0x23c40d08cf50c82 0x16946b182a28f13 0x9ec2198339066a))) (q (q (w 0x14c08580268547 0x1aac32f881305ba 0xa8a19cc09104d2 0x2292151c0330172) (w 0x6ec0e188e30632 0x68c18c47a3833e 0x229414289ba8633 0x24cc4f481eb0e9e)) (q (w 0x1b4c4bc866304ce 0x238c096830b0da2 0x17044d988e90962 0x34416182a70c96) (w 0x9bc01982a30186 0x1d3a019c28d0172 0xb6c0f581f515c6 0x4b418586cf0cbe)))) (q (q (q (w 0x23a41a084b105c6 0x64c47542a392c2 0x229413c80910fd2 0x6ec0e187a3025a) (w 0x2584151819f0382 0x1a4c4fb419391d2 0x28fc2d585790aee 0xa342e085ed0326)) (q (w 0x150c5078af08547 0x268447483bf12b2 0x18ec26a84e10aae 0x3bc151849b0b8e) (w 0xa3405c82a7054a 0x2a4435342a38066 0x126c258819f0146 0x2e415182bd0682))) (q (q (w 0xa9a151c033051a 0xa8c0d7899f0b02 0x150c0e987f28547 0x1a6426a82e305f2) (w 0x3bc2ab84550b8e 0xa942f38c5d01ce 0x26cc250899f054e 0x1cf2325c0f1051a)) (q (w 0x299c0cf84a31732 0xb8417181eb0682 0x1d6449786c505ba 0x14c53685430236) (w 0x115440e84d509c2 0x18ec26085c70aae 0xa9407780e7051a 0x270405185608983)))))))) (q (q (q (q (q (q (w 0x14c4fb811b18d2 0xd4c5ea84550af2 0xa3426085c10bda 0x6bc4db80f10066) (w 0x39c15180b90c96 0x33e2260c2a501de 0x1eec02945ed869a 0x13542a1804f0eb2)) (q (w 0x128c5cc8a470efe 0x299c4e046a786a6 0x26dc4f0856103d6 0x21d44a380528f77) (w 0x1eee05187bb0206 0x14c08d835b12f9 0x171c0fa83fd0492 0x14841be84e11382))) (q (q (w 0x155c35387bb0b5a 0xb0c1a0863b033e 0xa342f684c1057a 0x6bc4db80f10066) (w 0x92615180b90c96 0x142c0fa82b31919 0x1eec4e785ad1382 0x260445442b3936e)) (q (w 0x116c23686871256 0x51439e853f0efe 0x46c15984a31732 0x80c22a819f00a6) (w 0xb0400380ef0682 0xaac43081e5057a 0x92400a84e5054e 0x3c432581af136e)))) (q (q (q (w 0xcc14680b90546 0x9e430e87e88493 0x145a151c3390122 0x231433e80910c3a) (w 0x1cfa159c1c3033e 0xacc24288910546 0xa8e0cf81c10386 0x32c2160c9ff095d)) (q (w 0x7d41608177156e 0xbe44ef82a708b6 0xa3405c82e3057a 0x92421984af193a) (w 0x35242e084e48583 0xaa422a43399a06 0x40c08d80530c32 0xb0419c81770ac2))) (q (q (w 0x3274219828d0172 0xaa60518249095e 0x2d442388a8f1521 0xa345e082c19456) (w 0x2c02260c65d11a2 0xd3c15382a501de 0x138453882c103ce 0xa342d5865d0982)) (q (w 0xe444c542c191a2 0x22dc5488cff0f52 0xf344688ab516a2 0xa3416083f307da) (w 0x16c415e82a68583 0xb0424280dd0682 0x2f640a788ec8583 0x74a0a7c08f04f2))))) (q (q (q (q (w 0x53c260c10b004e 0x6ec0e18aa10e7e 0x224413d819f0382 0x3714533871a8a7f) (w 0x12744af83cd16a2 0x1e243608d5309a6 0x11540298c2d1026 0xbe44ef80ef03d6)) (q (w 0xd0417185c50ce2 0xb0413d88910a7e 0xcc12482a90146 0x53a019c28d0172) (w 0x1cfc048873f0346 0x46c0ab88f11ac6 0x22442d2845500a6 0x53e197833304f6))) (q (q (w 0xb61f484ad0059 0x238c47481a31311 0xb41d08699114a 0xc9c254881d0146) (w 0x3ac077814f0652 0x28d4153800b01ce 0xa3405c8333065e 0x53e01982bf061a)) (q (w 0x55e46f864111b1 0xafc06e85b1054d 0x1952124c14f0066 0x1952154c19f0382) (w 0x1b1c1548141151e 0x1d041aa82170b82 0x16ac42483cd0146 0x198c4e38c0d1a9e)))) (q (q (q (w 0xc1436886d312be 0x1c07380ef01c2 0xc9451a82a711a2 0xa3405c868d04b2) (w 0x53c01982bf061a 0x3bc3bd42a98492 0xcc6ce84e1146a 0xa9c124814f0552)) (q (w 0x1c92124c033057e 0x27dc06e83390dae 0xa1c65c868d19e2 0x924137833b04a6) (w 0x53c01982bf0172 0x94e143800e8493 0xaa604881a31295 0x25fc27086370b8d))) (q (q (w 0x3bc129881d1346 0xc9c0a782a7146a 0x53e01982bf0492 0x92643d8647110d) (w 0x34243b7891300a5 0x2e418286d30cc6 0x94e1468033061a 0x23f429a82f515b9)) (q (w 0x3841248253033e 0xa9c33589b701ce 0xca419381af146a 0x28c0a78033057e) (w 0x7d43fa817681c3 0x32741868ba9065a 0x190c4444253895e 0x367448c42c190f6)))))) (q (q (w 0x94c0fa832502ee 0x38425782c11752 0xafc186828d0146 0x3860a780f10066) (w 0x1c5c270852719a5 0x28d415380ef0bce 0xafc4d98433064e 0xce019814f01c2)) (w 0x147c681898f09c9 0x1c3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287045049480241184),(1,1338782651207984607975840436797446),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1982578),(11,2596396046595079620666413895909405),(13,11693395901397533929811390012770551132068507861026),(14,46),(16,127242025229758921382625287),(19,123709487775768),(22,626465669777949941298262933649),(23,4722848400468722704410),(25,128654873993263),(26,127558852821160),(28,1080934836585889873),(29,307042983687451524422865059874),(31,8265127751547974066200),(33,7416311777694326096007),(36,1139547610560651489),(39,16309240023),(40,7708172398800220013494626989596701),(41,1753174),(44,1139547611231740129),(48,126033247002113479417102347),(49,38689795678261537136836622),(50,6494024117452704669832),(54,8892371095450262151313),(55,1094495120404078731),(56,810742502202212376),(59,576519582752784426),(71,1771099123350495215630),(77,75264598429080214484648136),(80,16712106137),(82,1179791),(83,8855491120847081283680),(86,131956025983003),(87,9150666003644001550417),(88,15906717885),(90,7416298266895443984529),(92,128651517878315),(97,1450038),(103,309515236545801054768156917789),(104,9335151511563211866289),(107,576510785048805395),(110,136905372737650),(111,21270183513565901759080624585122897954),(112,9298280541963685781685),(120,128657893892202),(121,576490992228941846),(122,4722884429266077171738),(127,2066283060076048810009),(128,132503232192683),(130,16617317561419301641822431885672923142),(131,1139543212648005808),(132,238046415077390),(134,284758551638698822890219233322),(138,1085497818096500936),(143,118477903405421912725274630),(150,1117024659453255707),(151,4611951758295341178902),(152,4612203964823819755545),(153,94909310618605151255388186),(154,28723617905),(162,60453080139239443955613830),(166,139104932864114),(170,126035128894307208792604731),(171,1135039062928793702),(178,1121530463137726668),(179,1825580289944514897476308764278790),(185,9298244509318174343337),(186,846853145309220564801958363154),(187,1135033564968001638),(188,12323488019954065342478),(189,62870636581025026764054663),(190,6789217058629136621718),(191,6309146801864008130574),(201,344406966260196979200167136170474975125546),(202,126458938450120),(215,16980582641),(216,68727262290027),(218,132506251927705),(220,15100780689),(223,284756435538809090376894529542),(226,80273610948643),(231,98967590600871),(232,9298240006262598221958),(233,14362542103),(234,124804368777350),(235,5387097863744825712655),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(244,194621209362531),(248,133605764030673),(252,53199119357155448965939336),(253,1085496716772876433),(254,10847144907794660253702),(255,235852425551898),(257,11275657350),(260,1612345298024603689),(261,1139539913509396685),(264,9150287690829002579996),(265,127006882013353),(267,127008761233542),(268,129207784521866),(270,900821639964467334),(279,2170465435547780508135207559380998),(281,120410281820243),(282,10994736874783114616842),(283,10994736881380184383498),(284,11544125578),(287,9335174031206992150696),(288,173175229071377),(289,1414190210337841178),(292,136354475286586),(295,1080983763846643793),(296,1058470170803470504),(299,9187564043226314358957),(304,1139543212648308912),(317,138555110064257),(321,1121528812594897041),(330,563016481592795165),(334,623996742093032377854448730280),(335,11289920813158069854226),(336,11289920815357093109778),(337,623989787817617568316323651626),(338,12081062034),(340,1771099123350293921809),(341,16241811602),(345,623996741502407749189553766447),(352,138553498542138),(357,12684796050),(382,133044866834483),(396,2176931999321182937105),(397,7416419867933875011729),(398,1135043455740813336),(414,1139543762806857953),(415,16711852213),(419,1139543212446843053),(420,76171514199761565047726280),(421,132505379938447),(428,15101141137),(431,183623408468015),(433,12027736550504451858438),(438,128108541304966),(441,8929206034605918060690),(443,2434136767347830231678982132613144),(444,1771099121151471960081),(453,12323713188934277398545),(457,11693407051768969978620065752717767249644155453446),(459,12175328519691929477130),(466,7674638252319962136712),(469,193522167455817),(472,129207784546474),(474,1121528813870227632),(475,435806883542358030672054009992),(479,1117024664687747178),(481,104584702257691367991099411),(482,1052325204574704513776796434502),(488,1035951069798907937),(489,9187568539678109270162),(491,76473708761182573151494313),(492,333304858486767638),(496,4722884429816101527578),(498,9187577555674530676905),(499,9335137998014946836649),(500,123709286916241),(508,131956429430928),(509,133605830893749),(511,9003105606939157643476),(512,9298240006267967348906),(513,1094501717742641309),(514,75264561576129961605603472),(516,8855477601807164031120),(517,576524531696156754),(518,2596396037224760788993072257359898),(519,12470404365078758055954),(520,183632065593358),(521,12470525977662262501394),(524,118211795427475),(527,1017933926738837618),(535,7627107077052457967525339045756980),(536,4722848401019082522671),(537,138554573062273),(539,131956428898385),(545,76473413563732295976878113),(555,1080990361922691111),(557,123155503915032),(559,122408203798455938494070850),(560,10552672603038189617166),(561,123314123386405015691821122),(564,117269494126184688160931874),(565,69518843086589820649463840),(566,1117015867252736089),(568,15101198489),(569,981902930495545545),(571,12323470003356264169486),(572,9298212978622351810635),(573,9187573055923462791344),(574,576510784042172430),(575,132506923409581),(578,136905372737697),(581,26296165930158567381532686),(583,14363025563),(585,4868347824999926533880703590154262),(592,131956428775478),(593,16980336840),(599,138553498542134),(603,9664151567),(604,76473560583668457428869146),(605,1035907082286850064),(606,4169450606599229603872),(608,123705259122711),(612,8965694149300729634845),(615,4169401058205423108110),(620,194620672491619),(621,194621209395299),(622,130307833077937),(624,15705358563),(625,16242229475),(626,16242262243),(632,76171477315286115515269330),(633,1089998118517923997),(634,100956448244176647748976687),(647,16309199026),(649,1139537714485706909),(650,9187564043223227007144),(651,138555109154870),(652,7627077366491404415415201427030088),(653,1121528812595183789),(654,891425031574052344718489354278),(665,136905574064329),(666,123155772473377),(667,136355549880457),(670,91277921253038966408863758),(671,5111761499347095715273127332495374),(672,37783396492969945877331994),(681,7563930766829495091339),(686,136123914096138966376646545428456040177678),(688,31131869222130632009891854),(690,1121529912308105416),(691,1139537714016346311),(692,133604354621618),(693,1058472919313989746),(703,139104395993248),(704,139104933011681),(705,83569393745953),(707,126458267320529),(708,1585337444088873037),(711,6604655040650330390664),(720,5111763975227174353631102317748266),(722,16711852216),(729,16712007841),(730,114852675792885822152736819),(735,103915124400275),(737,13208337187767973240879),(738,12416606354),(748,76171514159229168602316956),(749,132505379938449),(751,1117015867520983130),(752,157785287901198),(753,307042983687456028022492430370),(754,139104395993241),(758,1139543210634739888),(763,16443654333),(765,1139547061408850093),(766,1135041812513841332),(769,1117015862554853409),(770,15),(772,4464630029828477116471),(776,13429788193594314154028),(782,2066283061724913541134),(787,11585037196439035723823),(788,19193348118),(792,1504264402646474766),(794,9335147006313780191410),(798,3539072),(806,14351864145614343323654),(807,2941243),(808,14499438098204019736582),(809,1734183115005916004366),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,3449143),(816,34155954825249610090799121),(817,3514655),(818,3547451),(819,8966176086146227085451),(820,14315123789751604543522),(821,9150593965844059193473),(822,14647165183078376472610),(824,12416606359),(825,3481873),(826,481935190055403534),(827,6789154008234084860039),(828,9150666023438097121409),(829,282270278373146871828672757766),(830,1135043456344793112),(831,262474119626695491017844785186),(832,1414199006430904349),(833,3383583),(837,1085494517279621265),(838,9298276004824792498305),(839,1135030261064409104),(840,1117015862554927120),(841,8892344070006086434985),(842,3187043),(843,2150183023526277184971203076702218),(844,139104933011640),(846,1135044011537080521),(847,9187577530382676279444),(850,12987084355170791514144),(854,4722830383870988599310),(856,579425457376132966859451785230),(859,11326751249810657181730),(860,21270183498708504413061611276277768226),(863,70374851756058),(866,3547447),(869,1288059733152104473),(870,72846451650959024357851345),(874,139104597401773),(877,118210990121095),(878,118211191832711),(879,1080987070502019162),(880,8855491083464960860214),(881,136905372737755),(882,1139544311086096562),(883,238046012424206),(884,6789217058629136621704),(885,15052993570294320398402),(886,13355929156955450859567),(888,4464359789658290520089),(889,103365435662481),(890,14942313105852063088706),(892,36224627317405962231882288539369734166),(894,815239503753166984),(895,1121529914053189863),(896,3514703),(898,3187027),(899,1085497817761079469),(900,80273610948709),(902,3383639),(903,12765664862997775466522),(904,1139543212648317146),(905,3514711),(906,85765799551001),(908,3383643),(910,1288153199291097142),(911,76171477306273413936980058),(912,3514715),(914,1035926881885814886),(916,8633778867206401425440),(918,1135041812513849533),(919,2066283055127843782678),(920,1360149213027319825),(922,1080962878159519856),(923,702641815480746012),(926,1288149350664634390),(927,1135039057157431312),(928,183623811121199),(929,36574286156395326617550880),(933,15436800213),(934,1116991675178483832),(935,1117024664419311718),(937,2973999),(938,1585337444088782880),(941,139104932528242),(943,14942159963120948363279),(944,132506251952285),(945,1053922586415644778),(947,9297861641219789971484),(948,10469728283),(949,544997684231667760),(950,1288061931168702478),(951,133605361377430),(952,1771099123350495215633),(953,596749969572003696644126048312),(954,2353044271366085089298874074783786),(955,3449203),(959,14631010331),(961,11142090152090762821673),(962,68725987016736),(964,9298239962832291504161),(965,3088737),(966,68725986951200),(967,14698479773),(968,132506252435616),(970,133605831139538),(971,1950089428668301334),(973,136355616964813),(974,132506990682320),(975,190221619118139),(976,1121520012542247048),(977,5030631860932489033582286196826154),(978,576509136654090262),(979,71333560125763489681776779),(980,409871551522095118),(981,34758794281953104350093326),(983,463918595743883281),(985,9187564045425672847533),(986,1612413468148555814),(1001,75264265928263093891588143),(1002,42041724006807375241025648087682998297),(1006,13208332681419566800943),(1013,1585335794821365792),(1029,544997684231733304),(1032,66526963753040),(1033,1396163716999209010),(1035,80273610948662),(1037,80273610948666),(1039,13651712112015071395890),(1040,14315123807345938333762),(1042,981864992377716826),(1044,1008886590141939808),(1045,68727597850732),(1046,157232310435857),(1048,9150593950447943024690),(1050,38689205305894383684870173),(1051,62128917250080),(1052,576523980329639962),(1054,508945242746208273),(1056,1135006073687965820),(1058,98967925956662),(1060,128102769434758),(1061,199566729756686),(1063,101716369547399),(1064,284758853980834193189330411567),(1065,2535600817311215543840439949131810),(1066,157236001693728),(1067,360326455244275729),(1068,1558295504352665629),(1069,129206643695786),(1079,1139547611231527100),(1082,1117015861547950103),(1083,1008923972396064826),(1090,32644945066118975328665614),(1093,98967590625448),(1094,9150670551227517247617),(1096,138554572283958),(1098,1508731716511252494),(1101,827016490278295077665666449422),(1102,4722830383871055749134),(1103,9335169524304802873450),(1104,11437499272096353927190),(1106,1117024658647949328),(1107,6308998163284021657614),(1109,12766263920372089061496),(1115,1135043460169998426),(1122,1135043455203942416),(1128,138555109154874),(1133,76171477202652687275352091),(1137,1117024659453255708),(1140,136355549028410),(1143,7564011843719496286365),(1144,1135039057962737692),(1146,133605361377478),(1147,16624501118824501647450129),(1148,940940819941246109653683413072),(1149,7932820613957418115208),(1150,123155772538913),(1151,119860459298963),(1152,2353044272575195376354240345006122),(1153,1085497268139466964),(1156,9150621011627119288416),(1157,5132029024654580487837171184951321),(1158,3449209),(1159,123151745507355),(1160,1094503917638443206),(1161,1288077325875019790),(1162,126458467762203),(1163,91282533493029285021474830),(1164,9298167918433735606401),(1165,3383424),(1166,576527279736946744),(1167,70375254392864),(1168,16242073755),(1169,576514084523606048),(1170,1062978719844090065),(1171,3481959),(1172,4722884455657577693222),(1173,4464359791306953932825),(1174,1932092074401251350),(1175,3547423),(1176,238046415110158),(1177,11142297321521979711530),(1178,576524531696025650),(1179,3506304),(1180,2482463),(1181,199018785882147),(1182,1288079525166710798),(1183,11142315338119512449038),(1184,1117015867252219962),(1185,1135043461982617785),(1186,157233317150742),(1187,118211527385238),(1188,138554572284005),(1189,1771099123350495248398),(1190,14351864157160289263626),(1191,31133049948863736691679246),(1192,1139543212648366288),(1193,1139547611231568050),(1194,1139543212648317130),(1195,103914385932346),(1196,1117024663614005338),(1197,5111761500856887597461936594403345),(1198,3514721),(1199,3481935),(1200,136355549028406),(1201,132506252288160),(1202,1085496717980836020),(1203,66196436832925989313183758),(1205,3416379),(1206,2580767),(1207,98967926169768),(1208,1134987379708313724),(1209,119856968712215),(1210,3440768),(1211,16980385992),(1212,3481903),(1213,136905372786872),(1215,1085494517749383337),(1216,3449175),(1217,2810143),(1218,72845344589573134576918664),(1221,1053928084376207393),(1222,3547439),(1224,1117015867252219958),(1225,3416445),(1226,1121484278414344328),(1227,16980385937),(1229,1139547611231699122),(1230,1094504467595583658),(1231,9335174029561348718773),(1232,1139543212379873456),(1234,3416411),(1237,1288149350664634382),(1239,13356424552914931335210),(1240,1116961434782629942),(1241,136355549806721),(1242,1139543210634641553),(1243,136354475286582),(1244,1135039057694302232),(1245,9150666051479267508390),(1246,13208413754460270542886),(1247,11275657359),(1248,1117019166458519654),(1249,1771099121151471960078),(1250,6912663591),(1251,9150670557827942449320),(1252,126454307012635),(1253,70370891841550),(1254,3481969),(1255,127008761258150),(1256,129206173802669),(1257,94905289007684416478355482),(1258,136351858401432),(1259,132502963200105),(1260,1035947767102824487),(1261,284753715308032908034016755734),(1262,648588720924262426),(1263,16926990841658739207225358),(1264,16624574905800796888285198),(1265,2028404386284037923462673126735878),(1266,8264825962540426330138),(1267,810742502202146832),(1268,1288055333897584657),(1269,3416435),(1270,35063091961344752762634262),(1271,11142315338119445266446),(1272,13651153631026661179442),(1273,76473450466227096385020080),(1276,15100805201),(1277,1080951879016120401),(1278,8892393616199057277072),(1280,70371898556442),(1281,1139543212648317117),(1282,14631002247),(1283,16624464202816157068238862),(1284,936859236700323945),(1285,14630174747),(1286,3481963),(1288,11585073225236054728730),(1289,64986551913254707258335368),(1290,3416427),(1291,128646484713515),(1292,16174915760),(1293,4125806661722910743014263376384913609589063714),(1294,1085497268072218825),(1295,1139534412125569177),(1296,1094504467595583706),(1297,1711436585461702716),(1298,1094495120404332698),(1299,139104932765880),(1300,3449191),(1301,15101288648),(1302,131947905556538),(1303,123159329702032),(1304,1135044011537268948),(1305,1121529913046376658),(1306,12685041810),(1307,1121530463741853896),(1308,2028466291749516060052333485178886),(1309,6383294111765882896523),(1310,1013428127685329041),(1311,132506252378321),(1312,128107333427404),(1313,15101173920),(1315,16309305557),(1316,133605831172309),(1317,136905506963637),(1318,16712106153),(1319,9664118799),(1321,157233317150746),(1322,15101288593),(1323,576493741612089370),(1324,576527280542253112),(1325,563016481593032760),(1326,70375254458400),(1327,127008022642823),(1328,132506990731433),(1329,4722848401019082498074),(1330,846776247560437913),(1331,127007620407462),(1332,1099011915513651410),(1333,1292566082363932698),(1335,2066283061724913516558),(1337,132506990739625),(1338,1062978719844090060),(1339,139103322169504),(1340,133605092925590),(1341,183631797157935),(1342,9150665990444492906513),(1343,1288059731944095769),(1344,3473536),(1345,1292565532004139034),(1346,132502963167313),(1348,9150666052578712027296),(1349,1288061931168702486),(1351,85772108693537),(1352,65892212818888156025978894),(1353,193521630584864),(1354,126458267320520),(1355,132506252288153),(1356,3501365376894895094145792193696597306704478214),(1357,1135039063265132746),(1358,7748434220419281494070),(1359,133605831123122),(1361,1135044011469906035),(1362,1585333595798052896),(1363,76171219020334487643259057),(1364,576510784042172438),(1365,3408000),(1367,70377133736044),(1368,55616491349509745386070151),(1370,132506252435665),(1372,1053968764360220726),(1374,13208990287230585815110),(1375,4722911471756710117408),(1377,576509136654090295),(1378,15906537672),(1379,12618090910408166268950),(1380,91277847448039477437923375),(1381,14905446625006609326090),(1383,886401642377635721902182293551),(1384,1288077325875019802),(1385,576491542320398358),(1386,9335137998015416565948),(1387,14430126215),(1388,1080943082922696719),(1391,136904701657257),(1392,119861130453138),(1393,9150666051479267647654),(1396,8966176093294126874824),(1399,111834825621627466419028018),(1400,11585037213481465954351),(1402,16712081577),(1403,129758143275051),(1404,139104932528309),(1408,9298276039463033012434),(1411,1094503917571096746),(1413,16443343048),(1415,14020102025498287628317),(1416,6789163015433339715729),(1417,157232310468625),(1418,190222692999194),(1421,64079857652130375701569672),(1422,1139544312226742453),(1426,1012721393541574235948188811274),(1428,1121529914053157077),(1429,2028456387322249135360833805762570),(1430,1008905284121591904),(1431,1585399016739749920),(1432,70370891874326),(1434,492747810991224017340240771176099479879714),(1436,1032515441575166157706720935962),(1437,127558852591655),(1438,127000640020519),(1439,1139540462124204220),(1440,508947441568129041),(1441,1094504467595583690),(1444,15089733922307694616582),(1445,14942272563556993163270),(1446,1135030261869674529),(1447,856689267492555752711668318214),(1448,15101132957),(1449,76171292834334579537576138),(1451,247615514129584100224161562642),(1455,98967590600758),(1459,1630361895557619754),(1462,103915124400182),(1463,101716369547318),(1464,14429634643),(1466,190221619183645),(1468,132506990542953),(1470,14462706768234112671750),(1471,37783101309035418944249882),(1472,13651113095330338922551),(1473,1089998118048161993),(1474,98416425255046),(1476,133605831139541),(1477,1139544311555596466),(1478,133605831098514),(1479,1094498968963571890),(1480,1135044011537342695),(1482,1094498968963571858),(1483,14430126103),(1484,16980181149),(1485,1089990971021230278),(1486,959354691829022856),(1488,1012735900393173226457181380626),(1490,846853145309220565352855535686),(1491,13577366650333038387277),(1492,32340979549720044529565710),(1493,32644945066125572801159182),(1494,11544125595),(1495,127008023060630),(1496,810742502202245148),(1497,111829881506892948957519927),(1499,32644945066119525420056590),(1501,1040449725651321031),(1503,1089990971021205705),(1504,9298244509318174744777),(1505,2089335797133173826439968242941962),(1506,14429085719),(1507,1085494518957547718),(1510,132506722107537),(1511,132506990485703),(1512,1666466566462398514),(1514,132506990485680),(1516,1080943079298834479),(1519,129206173646957),(1520,222108463186019),(1521,1085496717980950733),(1522,103915124400267),(1524,576487143736950822),(1525,14429634631),(1526,1085470876638642321),(1527,11437499272096421175334),(1530,136904768807138),(1531,13060772240176380764199),(1533,9298280542513911201996),(1534,9150670557278186635437),(1535,6973698010165114249352),(1540,16712007833),(1541,127008760782983),(1542,9298244509318241558704),(1544,16711360617),(1545,1035951066040360999),(1546,1121528813870399654),(1547,11585118260682304167978),(1549,136905574211810),(1550,139104933011682),(1551,4169279445070015340561),(1552,13577380161131920097297),(1553,70371898556438),(1555,1540279456911474743),(1556,131951865233435),(1557,1085496717980573866),(1559,1504264404458881038),(1563,98967590600762),(1564,9298280541963685331113),(1565,9298276039463032791218),(1566,9298244509318241452204),(1567,986406529182908563),(1569,1094503917571063974),(1570,1094503917638443174),(1571,127008760971335),(1572,9298276039463032750258),(1574,1085495068646342832),(1575,104584701487575831778353185),(1576,224308023312483),(1579,1504261105521393678),(1581,9298172442926768193692),(1584,247615514129579596624601300998),(1588,1085494518957547689),(1590,905307647808536721),(1591,103365435777184),(1592,1121528814205984944),(1594,767614100285683728870908674075),(1595,1139544862318485692),(1596,16712097973),(1600,85768417001505),(1603,1121530463943221479),(1604,13355929156955920621615),(1605,129758144512172),(1606,108203104088588605979025455),(1607,1044962122311016615),(1608,139104463233197),(1609,1139547611231772903),(1610,8892398125847945208020),(1611,127008761233547),(1612,127008761233555),(1613,1121524415823773900),(1614,138555109933185),(1617,131955691233424),(1618,128108541436114),(1619,557128634464950065476003823750),(1622,7932928706946014584967),(1623,13208386729564038815782),(1624,123154966257689),(1625,1121514518809747640),(1626,7584096344),(1629,70370489188366),(1630,131947905556534),(1631,10469425179),(1632,86446830160536372779540512),(1633,157233317101590),(1635,1094504467595583665),(1636,14020088512500852023325),(1640,139103456174248),(1641,124806650757288),(1643,1116961434917298230),(1646,133605361377415),(1648,136903225057464),(1649,9298240006267967250602),(1650,68727597850684),(1652,16711999657),(1653,11437499272096421175318),(1655,70373710807054),(1656,1053941280395296874),(1657,1504255606821888014),(1659,136905372401833),(1661,1139544862251368629),(1663,119857236893723),(1665,9298280541963685781730),(1666,3039519),(1667,1292596872448065586),(1669,8966099522201434030248),(1672,9335174027362258354361),(1673,569498362565343814608765706272),(1674,2951812344557387202574),(1677,1094495120404390089),(1678,28455182449),(1679,1396163716999208998),(1680,103365905481785),(1681,94909975115782900746747951),(1682,1288061932712206361),(1683,79171347234849),(1684,1819518574713471015),(1685,59822521789457141373682874577469112358),(1690,1504258906229702670),(1691,1288055334098911249),(1692,10551947470166701637649),(1693,76171477324297712480788658),(1694,108203325476538538166509615),(1697,1914089222441812010),(1699,14351864159359312551942),(1702,563012083009732650),(1703,1085497267669303441),(1704,131953543487632),(1705,123705796829329),(1706,1288082823701569558),(1709,21270183481367067735327128900281384994),(1710,8855139796090580492315),(1712,2213875024314650247182),(1713,123709286514833),(1714,247607957310063223079140941863),(1715,1139543211574272176),(1716,8670956114573656211590),(1717,981883686357368922),(1718,85772108308513),(1719,13872496542763753201720),(1720,1139543212648358057),(1722,8892398123648451748008),(1723,136354072559643),(1724,16175079569),(1725,11437526291494759424041),(1726,1094503917571096749),(1727,98967925956720),(1728,123155504037921),(1730,101166680875153),(1732,981888633891168346),(1734,1139543212648317100),(1735,138553095847963),(1737,10552519474048621871126),(1742,1135039612953878697),(1743,1080994214576455824),(1744,6789194545029046280331),(1745,76169115848285464615452828),(1747,62870636594530327215554694),(1749,10552519480646496944150),(1752,1116971880478531599),(1753,123705595469969),(1754,68727262158908),(1755,1711436585662947388),(1762,981868291314892833),(1763,8043483048051938164750),(1764,86447494243329625943932975),(1765,1134992876326101017),(1767,8264992619920727711840),(1769,12322934004626560786446),(1776,623994324019996167825358405792),(1777,12322934004627232448526),(1780,1139544310817661106),(1781,56825306493165181198278796),(1782,14631395466),(1783,138555110105273),(1785,8080642289268698595479),(1789,8966158071747718054092),(1793,64078972100324597892792456),(1796,14429577351),(1797,136355549028477),(1798,8043429004856409718806),(1799,190221619183675),(1803,16175079581),(1805,1121529914053157045),(1806,4612167953619255377949),(1809,8590729233),(1815,157236270161952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac5338b2906a5 0x199463a830a81df 0x150a0a7c98d0d8a 0x1d1c3ac8caf13ae) (w 0x135c1608299029e 0x7d407880b9002a 0x2e3c23c414f895e 0x24469a83c700a6)) (q (w 0xa0c28d868f079a 0x2a7c61c85eb1232 0x138464e80330b92 0x244347425389de) (w 0x263448c826d0506 0x2a7c61c87030bd6 0xcc05c82530b92 0x138425781f5193a))) (q (q (w 0x20020a7c14f09de 0x270a153c80f0c86 0xce622d8d810216 0x17442f589010029) (w 0xa9c19c80fb0d3e 0x246404882c10632 0xa1c14482810d1e 0x2e40fa814f04de)) (q (w 0x12bc64e80f10066 0x1b140778d1e829f 0x14c4bd875905c6 0xed42ab847b0a86) (w 0x16a42d684d509ca 0x147c68180e1154e 0x542858cae81c3 0x28a41988253181a)))) (q (q (q (w 0x9b435787010d56 0x5dc0fa814f0146 0x12bc0788c9d01c2 0x24450340e18172) (w 0x19f428b88c503ea 0x1722077c19f090a 0xc1414c80151a76 0x24413686a912d6)) (q (w 0x145c46288d103ea 0x138418680330172 0x1cb430c414f89de 0x53c06e85a50b62) (w 0x23720a7c0e1065e 0x1862129c8df0c7e 0x1c92162c2cd058a 0xf3419285af0a5a))) (q (q (w 0x1bb462b88050aae 0x283416280951c3a 0x22c418286d112be 0x21a446b87910532) (w 0x340c46f87c310fe 0x121406e85b109ca 0x3840a7830d0172 0x5440d18240858b)) (q (w 0x1a34190880d1a46 0x125c45b424191a2 0x16ac4068a3f1c3a 0x2e41208259064a) (w 0x3846ce88d1118a 0x18fc472814f04a6 0x42c6b04241858a 0x19f4407809102a2))))) (q (q (q (q (w 0x1db2198c5170376 0x2440a881a314d6 0xcee468880f0673 0xcec19083250d19) (w 0x23141298d9d0482 0xc3405c814f058a 0x53c0588d4e829f 0x2cd4473414f81c2)) (q (w 0x348c14c863f11aa 0x72c28b80b911a2 0x90401d80608483 0x278c17f82b100ea) (w 0x2264198880f0546 0x348c31f82ed11aa 0x7cc342896b142a 0x42c329819b038e))) (q (q (w 0x145c468827104ea 0x19f42d088c501de 0x67c0dd81c3090a 0x38405185850172) (w 0x90430880608547 0x19b450a80750eba 0xc3c185868513c6 0xc640d1876d048a)) (q (w 0x2264407833b02a2 0x2e4691863f11aa 0x71c46880a30b0a 0x18628b81ed03e6) (w 0x28ac6e4863f1155 0x198c39080e11782 0x231412980610da6 0x3841298bc116a2)))) (q (q (q (w 0x1d6027805280c3 0x197c00a8d1f1456 0x9b44ef86ab0532 0x2e41298bc100c2) (w 0x53c1a082e30146 0x134c1f988d10a2e 0xbf2030c0e10546 0x7d427089df1876)) (q (w 0x145c468806109de 0xb8c05180330172 0x1860a782a30682 0x2fbc16f810b0fb1) (w 0x21ac55c89ae8483 0x1aac50a865f0482 0x37405c826d0d52 0x1d8454786748483))) (q (q (w 0x21740b184d307e6 0x1d8440242c590d6 0x21fc3f288df0262 0x9044ec82c503ea) (w 0x1b8c2d884e51a06 0xb8c03080dd05f2 0x53c05182a30682 0x244358406181c2)) (q (w 0xa2413785a10ec2 0x340c46f80b900c2 0x38406e85b109ca 0x139468184bb029f) (w 0xa2407080dd0b62 0x7d4061424180c2 0x26ba120c0610482 0x3744358ab90f22)))))) (q (q (q (q (q (w 0xb163e988808547 0xbf617985a51205 0x210461b86210ee9 0x150c285855705fa) (w 0x285406e84d7021a 0x1f0a17ec2670d52 0xa8c16282fd029e 0x90413386a9142a)) (q (w 0x3742d884e51a06 0x168414082870b0a 0x18414480e104de 0x18fc472414f8172) (w 0x1d400a424191ce 0xf2c26b835b00eb 0x99e240839116ce 0x1c7a151c5cf0029))) (q (q (w 0x2854380809504ce 0x94c49986a90d5e 0x2e4070826f0b42 0x18414488c50a2e) (w 0x2c52133c14f0482 0x28ac5a888b711b6 0x25413486a9134a 0xa2446280b904de)) (q (w 0x53c468824100c2 0x18607082671782 0xa64657864f0609 0xc9c191866a81c3) (w 0xc340708248829f 0x142c4e08b3f03ea 0x29cc53085ab17aa 0x38614381af136e)))) (q (q (q (w 0x9062d58bd5167d 0x28942ef4267850e 0x315c0a580530712 0x1c041848d35078e) (w 0x9b435486af12d6 0xf342ed8691012a 0x5454f89b703ea 0xc3412485ab01c2)) (q (w 0x298427089c104ce 0x1840d780330172 0x34d2070c28701e2 0x2e3c02985c3150a) (w 0xe4451487010bbe 0x9b444286ab0d5e 0x3c401980b90146 0x7d40708557050e))) (q (q (w 0x138403081af136e 0x2c4070426789de 0xbf64258544858b 0x14c43a819f0ca5) (w 0x299c68d81eb18de 0xe442ef86e506a6 0xcc05c80a305fa 0x3842bb855701e2)) (q (w 0x99c4e0897f079a 0xb141438061035e 0xa1c24f89f284cf 0x9b43a98542858b) (w 0x177a198c1f509ae 0x6bc17e8391058a 0x148c4bf8501079a 0x139405183311382))))) (q (q (q (q (w 0x3842ab8267002a 0x26dc07880b9050e 0x2702070c061035e 0x16c419884e5006a) (w 0x6bc07880b9136e 0x122a133c06101c2 0x26dc53381eb0a6a 0x34d2162cd1b00a6)) (q (w 0xb144e081f5112a 0x99c00a8d1b00a6 0x128c1f889b7094e 0xf3417e83910bbe) (w 0x1840d780f10172 0xe442ef84a30702 0x3c405c83cd05fa 0x1132133c061035e))) (q (q (w 0x17bc2e683fd10ea 0x170c28583470cd6 0x177c5c7805306b6 0x1aac1c889811452) (w 0xcc41368885002a 0x2e427089c103ea 0x3844db80f10066 0xb161338061035e)) (q (w 0x28542a184d50069 0x16b413782690d52 0x38407880b90a42 0xf2a133c2c504ce) (w 0x1d5c0f58701188e 0xbf61c88545110a 0x139417e84a30bbd 0x6bc07880b90b62)))) (q (q (q (w 0xb16162826700c2 0xd4c33582810bd9 0x6bc0a78a9f1716 0x9bc2f6856885fb) (w 0x150c3ac898d04d2 0xb1400a82fd09aa 0x3c401980b904ce 0x1840d780e1029e)) (q (w 0x20040ac824884cf 0x128c2ef8b99162a 0x177c1c88cf3035e 0x1a440788a1d0946) (w 0x432162c1af0512 0x3c416289c116f2 0x1c0435489a5136e 0x2e413782690d5e))) (q (q (w 0xa043358b1d002a 0x53c05182670aae 0x43603081af01c2 0xb162dc82990491) (w 0x345429d863b0ba2 0x2c7400a810d079a 0x9a433586a913d6 0x3c405c826f0502)) (q (w 0x28c1338557136e 0x1840d780e1029e 0x28c13385570482 0x1840d780e1029e) (w 0x2ec418c8c3681c3 0x9bc144828113ce 0x43658e84b10482 0x2eac1c8849b1ad5))))))) (q (q (q (q (q (q (w 0x33c44f38c37012a 0x38c19a82d084cf 0x12a402785cb084a 0xa2413385ef0936) (w 0x15e42ab803304de 0x18405c80e1021a 0x13841fd82d084cf 0x172c21289a101c6)) (q (w 0x17bc24d84a9009e 0xbf603080e10066 0xbf466986330b91 0x2e4086857904ce) (w 0x43603080e10066 0x12e444f87d50fcd 0x1840d7858502c6 0x1f7c176885084cf))) (q (q (w 0x218c45988b91162 0x155c03081af04ce 0x21fc051833084cf 0x11c4133888110ba) (w 0x12a43198a3f1342 0x1842ab80b90936 0x99e086801501c2 0x161444f890b0fcd)) (q (w 0x1b2a17ec061035e 0x1bb443187df1b8a 0x2854331847105fa 0x28c13486a90d5e) (w 0x155c00a80e10172 0xa2413784dd021a 0x2545db410d84ce 0x220443c87b90722)))) (q (q (q (w 0x9bc144849b021a 0x18405c855704ce 0xa246a7410d81c2 0x1841f68b3e84cf) (w 0x4343ce80e1021a 0x265c4f3410d81c2 0xc8c5d88c370672 0x4341868329064e)) (q (w 0x43607080610172 0x25dc51f852f0b5d 0xa1c07084a90162 0x1a4a058c061021a) (w 0x2c414385ed0952 0x18603080e1021a 0x32242a3838f0bc5 0x7d40f981e90cae))) (q (q (w 0xa6454840b1852e 0x2e43bf894b17b2 0x192443d40e180c2 0x1924400410d9106) (w 0x190444142fd9012 0x6ec47884610eda 0x2382198c433033e 0x27ea19dc8e70c82)) (q (w 0xd1e1e385450b16 0x9b435786630661 0xc121c7c0610172 0x192459643a193c6) (w 0x9e422b43b58e6a 0x2e413682690976 0xce445243f180c2 0x26cc05c81c307f7))))) (q (q (q (q (w 0x126c4ac446180c2 0x1cfa23cc9b302b2 0xc8c4cf447b8122 0x1efc3248ad88917) (w 0xa141da44ad8122 0x192446c44b984fe 0x28c07044bb917e 0x194c0f5851289bb)) (q (w 0x2e40db84ad0926 0x2a0a249c19f00c2 0x124c17e8d2502a2 0x139405c81290216) (w 0x18408680150532 0x544541876c8927 0x6cc0de82fd095a 0x2e40cf849308b6))) (q (q (w 0x18408680150532 0x1b7c25382fc8927 0xc2c57881510a03 0x12b413486a912d6) (w 0x122c05c826f0972 0x18408680150532 0x349457885008917 0x1b0c35e866312d6)) (q (w 0xbe422d810b19d6 0x124c245834105c6 0x18408680150532 0x138421a81648917) (w 0x266c2f3895310de 0x13720b2c0330916 0x126c1c084d3033e 0x382245c3590962)))) (q (q (q (w 0x16cc5fa80a30886 0x12c424d80610916 0x54272897706b2 0x5960b2848b8b02) (w 0x5960b2848b01e1 0x9e40b781a30e51 0x122e030886d0f6e 0x265c24584b10fed)) (q (w 0x594245c0610942 0xfc453d850882cb 0x1b440f5897912be 0x139414c83051752) (w 0x8fa249c0b9002a 0x8fe4cd85e707ca 0x124c13485930071 0x1b444bc80610146))) (q (q (w 0x2e400a8299060a 0xc8c11f848b061a 0x130c0198165064e 0x68c24d80e087cb) (w 0xca43fc87b90122 0xc8c11f80150916 0x3860198165064e 0xf9440383390f89)) (q (w 0xca418680b901c2 0x12b41f840e182ca 0x1b444bc8adf00c2 0x4341da8299060a) (w 0x8fc00a84e501c2 0xc3403080330172 0x122c0b28323064e 0x135c5778c8c81c3)))))) (q (q (q (q (q (w 0x249c3bb8adf0976 0xa6418286d10d9e 0xbdc11f801509ca 0x2e4078810d076a) (w 0xc9c18680610066 0xce24581650646 0xce019899701c1 0x238c09689e91149)) (q (w 0x1abc258802d0cc6 0x258405c89330f46 0x1844d988e90952 0x24e44f440e18066) (w 0x28c47188a507e2 0x12a4258802d01e3 0x59601980611366 0x5940e181bb01e1))) (q (q (w 0x384137819305fe 0x23a405c84ef09c2 0x38601980611366 0xee2a3803b0a85) (w 0x19a450a869503d2 0xc3c41988cf0d0a 0x3574471827913d2 0x2e40e181bb114a)) (q (w 0x81447483bf0c3e 0x91401980611366 0x1a1450a803a81e3 0x9e44f484d51066) (w 0x4b44528ae3061e 0x31bc016834111c6 0x9bc12280f10962 0x12a41df861f0172)))) (q (q (q (w 0x1d3c4d9820511d2 0xee030803301c2 0x238c09682a91149 0x2e43d184b1005a) (w 0x1844d988e90952 0xfec47140e18066 0x2e425880f1805a 0x1844d988e90952)) (q (w 0x118447141658066 0x38401d81650376 0xcc03088e91366 0xca419980f08077) (w 0x12a405c803b061a 0xcc03088e91366 0x3862f78cfa8077 0x7cc4f18395068d))) (q (q (w 0x25e44af830b04da 0x1a14344896b142a 0x27a413a88cf1126 0x2e404882a904f2) (w 0x8ec26183bf12c2 0x38433c8997114a 0xcc47484791366 0x12c447140f180c2)) (q (w 0xcc4d980f102cb 0x1a5405840f180c2 0x19a4176861d04da 0x1fa450a897903b6) (w 0x20cc467889311d6 0x9d413c86850d12 0x24415489e9061e 0x22944718461025a))))) (q (q (q (q (w 0x67c0e081c30376 0x2e433c823b01e2 0xefc4b089b30c3e 0x54070803311d2) (w 0x78c01d40b180c2 0x265c4d9403b8162 0x27a445280610066 0x4b418586d30cc6)) (q (w 0xec47482990172 0x18401988e312c2 0x2c625889b28077 0x3c619383230cf1) (w 0x18401980b10075 0x23b418b83388067 0x25e43b8873117b2 0xcc429f868905b2))) (q (q (w 0x1cfc0cf88910172 0x11ec1c781bb11e2 0xcc03084330386 0x274c4b68a7e8077) (w 0x23b461488830fd2 0x64e0d388f68163 0x163413b81f51669 0xc4c05182690ca6)) (q (w 0xc2c1848299051e 0x1a244b58a1512f2 0x22240a88d250d0a 0x2c40858641107e) (w 0x224405c87891372 0x354c478833b1292 0xcc03084330076 0x8fe2d28d628163)))) (q (q (q (w 0x10cc13d80b105f2 0x2c601d80610066 0x290c26985a51481 0x150a154c2f91812) (w 0xc2c312829903d2 0x19a439d8d471ac2 0x7cc4b58c170cb6 0x23b4342875903ea)) (q (w 0x42432988331126 0x9e41388bd90336 0x64c08581a704ea 0x1cfc23d82a91372) (w 0x10cc19d803b0162 0xcc13d88911292 0x3112019c0b900c2 0xd0400a8c870c26))) (q (q (w 0xc2c18682990077 0x115c3348d471ac2 0x194c60b81eb03e6 0x66c342896b0066) (w 0x55a030c8931066 0x100426d84df0a3a 0x196c1a0873b0ea2 0xa6414782e3002a)) (q (w 0x88c12f82e105be 0x2f6441988ed00c2 0x9bc13a827904e2 0x224430080330a72) (w 0x28a432f873f1292 0x18623d819b0d0e 0x19bc1fb83a300f1 0xb94269866d19c2)))))))) (q (q (q (q (q (q (q (w 0x2cc3408a6f05c6 0x190444980391aca 0x1a144b589490986 0x9ac0f681c90ce6) (w 0x11ec0cd868912f2 0x1840c9822b044a 0x1cfc448810b034e 0x137c1868de080f3)) (q (w 0x286c6a38015060e 0x29bc17182e50cd2 0x89403c88991aca 0x252430080330a72) (w 0x72434289eb12d6 0x7cc0f681930446 0x18413581f502ae 0x11ec0cd868912f2))) (q (q (w 0x224439f81a70216 0x220c320888880c3 0x1d7c13e826a80f3 0xba433681db0d6a) (w 0xa3c6b2822505be 0x20cc4498309052e 0x42c3208317025e 0x197c342896b02a2)) (q (w 0x349434489790d0e 0xb7c171823e8163 0x5426f8ce28167 0xb941868a1b0682) (w 0x55c537830705c6 0x14e405981f51aca 0x25ac0a8810b0c02 0x1a1c32f868513d6)))) (q (q (q (w 0x2c444c883f1a4a 0x2ac0198d5311e2 0x88c448894900c2 0xb7a058c079044a) (w 0x55a059c1ed05d2 0x7d418682990076 0x3584185826f03d6 0x544058808f0ca6)) (q (w 0x197c059868512d6 0x354c4788d250d0e 0x42c03c803300c2 0x354c3c480a31122) (w 0xee4dc807900c2 0x5402981d30df1 0x16042e882e31736 0x25dc2998ce106f6))) (q (q (w 0x2c626980618936 0x88c0f5885b0811 0x1ee408581931386 0x2c442e8bd91a26) (w 0x134c4cb8ca30146 0x2c6019803b0962 0x2a3c05880610fb1 0x134c4cb8ca30962)) (q (w 0x1b342ec403b8076 0x16c45c884e309a6 0x6bc06e86e30ec2 0x2f3201dc0330076) (w 0xadc50d406187e6 0x324c16e8307002a 0x197c0a8855d044a 0x1f643f2896b13d6))))) (q (q (q (q (w 0x7b40fa86850d0e 0x23c4e189130c82 0x14c0e9809104f2 0x1eb43e787e91372) (w 0x1f6c3f180270fa2 0x180401985390fae 0x12140dd81c3033e 0x3414692408f8076)) (q (w 0xa6427684e70b72 0x12602485b28163 0x2e0400a40b38076 0xebc2a58b4309aa) (w 0x14942e88b0b0772 0xcdc2d980790c32 0x66c34289eb090a 0xcc059847b0216))) (q (q (w 0xec24281c3033e 0x17c1e34079811e 0x147426d8299046e 0x196c350873b0ea2) (w 0xb8416f82af0cda 0x9c432f8a2912be 0x1a24419803904ea 0x19044e186530d0e)) (q (w 0x42c4ad81f50336 0x252439f847b02ae 0x11aa01cc0330a72 0x1df440f40b397b2) (w 0xa6402984071262 0xdb205cc0a30166 0x2e6c1b985b3000e 0x2e4381889a81bb)))) (q (q (q (w 0x6ec67f80dd1262 0x5419b8a270166 0x23c03c80390b02 0x130c300819f090a) (w 0x126c01d81c30146 0x180426180790072 0xec24281c3033e 0x2f7c2cc4039811e)) (q (w 0x20f41de84f50712 0x88c0a880331682 0x21743db82790632 0xc3c149830680f3) (w 0x1e402488688167 0x1a244e6897912be 0x1fdc527885d0eda 0x67c01c886d1122))) (q (q (w 0xec24281bb0386 0x69c1bc4039811e 0x13543ee403b8216 0xa2401d88c48093) (w 0x1e628b827b04de 0xd742e5841700a5 0xb3414c89e3002a 0x197c1a082e1057e)) (q (w 0xb8c1a1822b11a6 0x215c32986f10d0e 0x9d413886cb01fe 0x28c462803b034e) (w 0x134c1e683f3147e 0x145c468810b00f2 0x23e01c827b063a 0x8412983551885)))))) (q (q (q (q (q (w 0x4c01b84f90406 0xa644f1801509b6 0x16b428588d10456 0x234c32d873b09a2) (w 0xb8416f82ed112e 0x1a1c0e4865f1452 0x66c13a82710ca6 0xec048810b00f2)) (q (w 0x23c0cf81c3118a 0x14e413d8517063a 0x8615680390066 0x1cbc01d82ed14f9) (w 0x258409688a50216 0x67c0e181bb020e 0x1cba01bc0330682 0x42c0b188e30342))) (q (q (w 0x126c4b089590962 0xdc17182c918ee 0x23a203cc3230066 0x1e6019807904c2) (w 0x984047c6450fd1 0xe401980790fda 0x138c51f8a1c80f3 0x15b458e84a912ee)) (q (w 0x1fb432287e91b1a 0xc8c01981e70072 0x15b458e833c8173 0x8406ec3230066) (w 0x4244cb8d508213 0x2342010c02100f2 0x6b403cc5170f56 0x288400a4109901e)))) (q (q (q (w 0x64e0d3807882af 0x231418e851705da 0x5411bc03904ce 0x98626f8c8a847f) (w 0x145c0fa8253047e 0x25401981e70072 0x8fe01c8267118a 0x231413ac3f309a5)) (q (w 0x168216ec039012a 0x99413182dd0386 0x137c54f8c9484c7 0xa3403c8015188a) (w 0x7ac019819f0566 0xb7628b81f504a6 0x311426f8a471929 0xcc62cf84d28633))) (q (q (w 0xfcc5a881091189 0xc6400a84d307da 0xbb411f826305ba 0xc7401981eb0c7e) (w 0x8428b81f504a6 0x2312084c0dd0072 0x64e26983f30326 0x23140d6812f11a1)) (q (w 0x134c5a883f3101a 0x64c16b82d312c6 0x23cc0108517063a 0x64e01c80dd0212) (w 0x6ec406813111a1 0x145c18e8193047f 0xe408480dd11e6 0x64c0308db08327))))) (q (q (q (q (w 0xcc2030c1090072 0xc7428b8061047e 0xe406e810911e6 0x18418c801480c3) (w 0x7d412981eb0066 0x37401c80210a2e 0x203416b812e80c3 0x145c0cf81bb0566)) (q (w 0x2d44406412f91e6 0xc7428b80390262 0x1484468803911e6 0x7d41298261002a) (w 0xe401981e70a2e 0x195c06d83068327 0x894115862303b6 0x27ac13485bd0b72))) (q (q (w 0x1c0c37d898d0cca 0x234414c84d508ee 0xab401a8517002a 0x7cc0f681c703d6) (w 0x984469889711e6 0x79c28b81f504a6 0x36c41e685a904de 0x8406e81930b4e)) (q (w 0xe4019806104ce 0xe240bf40618212 0x286a06dc54b0a9a 0xc2c11280b11256) (w 0x2a2c342896b13d6 0x12c4471812d0342 0x137c08580150532 0x7d43a788e91376)))) (q (q (q (w 0x382c4b080b903da 0x7ac0e3806104f6 0xe429c82ad0042 0x2bdc13640218066) (w 0x1a2439189790f3e 0x2a3c0488d391262 0x1d3c0fa8033114a 0x33fc510899712c2)) (q (w 0x256425885fb11d2 0x8433c85750936 0x3632030c0390066 0x41a058c03319a6) (w 0x1840588281064e 0x9b2030c0210066 0x88c14c8237025e 0xe246be8551002a))) (q (q (w 0x1a244bc895f078e 0x145c1a0819f0d96 0xbec4688bfd063a 0xa042d58095079a) (w 0x1a342b88267118a 0x18413d80330042 0x178436540b18072 0x145c4e88a8f0712)) (q (w 0xa042d583cd063a 0x25413d80330ae2 0x99c0588325118a 0x18413d868d0ae2) (w 0x8601c80330042 0x1a24111895f02f1 0x7d40d3882d0ca6 0x28c12988c5079a))))))) (q (q (q (q (q (q (w 0xcc53082670b56 0x42c010827b050e 0x18601c831d0a2e 0x9c402f82990d2d) (w 0xb8417288d31076 0x3fc378803b0ca6 0x1a1c32f80330a72 0x234a02fc10b0336)) (q (w 0xcb2058c8d50c7e 0x78c0f283330ec2 0x2e601c827b0042 0xa3412984df1875) (w 0x1e430e87af002a 0x134c1a083cd05c6 0x35e446281a70a2e 0x2cec02f407984f6))) (q (q (w 0x215c1e3801506aa 0x25fc29183cd15d2 0x15bc349834f040a 0x66c344895f00c2) (w 0x2440d385170216 0x9ec1438d79118a 0xcc01c831d0042 0x1d440988d2a80bf)) (q (w 0x23cc40688d10d2a 0xb9417686690cb6 0xec16f81c904e2 0x17c12981f501de) (w 0x14e402980790376 0x197c0588585040a 0x42c0cd86871452 0x2e40d380910a2e)))) (q (q (q (w 0xa1c6bc88c5063a 0xe4019827b0042 0x1d4414c8d2a80bf 0x19a432d88d10d2a) (w 0x9c40e482e505da 0xec32982df05c2 0x1614019853903ea 0x28a432f80b104f6)) (q (w 0x145c085819b0d0e 0x49201dc1a70122 0x114428380e90402 0xf3442b835508b2) (w 0xec129897f0a46 0x231408581a700be 0x145c18e82871af2 0x84102803904f6))) (q (q (w 0x141c29489768077 0x7ac10a803680bf 0xde01c80210076 0x2ac1aa80af10ad) (w 0x35c4261805f00c3 0xcc01c80210076 0xde08581a7006e 0xb202fc08f0fd9)) (q (w 0x70c258802d8952 0x17c0f18037114a 0x8401d8d7112c2 0x18201bc0390066) (w 0x12c41098a8f0216 0x2584452805f0986 0x35c401c8037050a 0xde01980210076))))) (q (q (q (q (w 0xa3426f86351339 0x25ac5088307002a 0x66c19c86850446 0x6b423c810b0122) (w 0x258402f88e9114a 0xdc19488e3061a 0x8401d8d710072 0x70c01640618066)) (q (w 0x78c01b832900c2 0x13e2016c03b0042 0x1a544e184db0b22 0x8944f18669013a) (w 0x7d401985390456 0x9cc4f140378532 0x9b4499809d012e 0x225c469883b006e))) (q (q (w 0xb9417682e111d6 0x1cbc32f8a2912f2 0x6840a886870d12 0x42c47481f51a4a) (w 0x84102816512c2 0xb401c874f0076 0xde1eb83e6805b 0xec01b802d00bd)) (q (w 0x8601980390042 0x8413d81c1143d 0x29dc08d8052805b 0x4b447181a30e5e) (w 0x7041a082e30962 0x3c44cb88a512c2 0x29dc029403784f6 0xb401b826f129e)))) (q (q (q (w 0x25840e0874f03ea 0x265c05788a5012a 0xb6261802104f6 0x7ac33c8c450bf5) (w 0x2a241a0803705e2 0xde13d80f10382 0xa2c6cf8cc70bf5 0xb40108997006e)) (q (w 0x9ec50f803304f6 0x82016c0210382 0x67201bc02d0bca 0x46c0b18bb31a0a) (w 0x1b7421e8ca68073 0xe40298a4318b6 0x98426a80150122 0xbc46458963036a))) (q (q (w 0x99c46285170d1a 0x1e4445b8a6111a2 0xcc01680210382 0x1144029403b806e) (w 0x152c26a84ff0072 0x1ea400a83890a2e 0x288421a88db012a 0x2f541e68a3f16a2)) (q (w 0xec14085ab0b52 0x23140e08791116e 0xb4468803304ce 0x329a01cc0370042) (w 0xbc40a18149004a 0x368a012c1c10d1a 0x10f401281e505ea 0x11c41a983f30b46)))))) (q (q (q (q (q (w 0x15c42b78963036a 0x840e080370072 0x1c0a012c02d0066 0x14c69a811b0dce) (w 0x1da40ca83cd0146 0x11c428b8253116e 0x258c3c881b512ee 0x9401680210382)) (q (w 0x8601081c10552 0x15341d78c9b09c5 0xd0410d896f0aa2 0x17d434c86330c6e) (w 0x10ec01980210866 0x31e427140258c32 0xebc23f854b1232 0x25ec29583530ade))) (q (q (w 0x10ec01281af15ea 0x9630c80330042 0x79c63c84e31915 0x246419f8352805b) (w 0xbe40128c08806f 0xd4c29883b48073 0x13542a683b10aea 0x27ac18585b90446)) (q (w 0x54342829912d6 0x1a642f981510eda 0x43425682fd15f2 0xcc01084a10866) (w 0xe40d981bd033e 0xbe430c85d11812 0xec461580368077 0x13e413684d50446)))) (q (q (q (w 0x1a1c3448a2912f2 0x5dc048876d03ea 0x12bc160868f054e 0x6bc57a897b0a56) (w 0x6cc604850b0076 0xbe401c819f037a 0x2fea01bc0330042 0xe60d78c79067e)) (q (w 0x88c49387b51855 0xcc17085610d82 0x143c00a403b83ea 0x28c01d828d0532) (w 0x16a41a981770a16 0xa042b88bd518e2 0x2bd401980391232 0x6bc257810b0582))) (q (q (w 0xe6010803708b6 0x28c65888a70aa1 0x246428d8283075a 0x2bd427781f5005a) (w 0x116c0d784af0216 0x15bc1a88021006e 0x28c201dc0330072 0x5dc02fc6ff0a3e)) (q (w 0x6bc01c83510076 0x27b201cc0210066 0xd42e882e309aa 0xee67486150c36) (w 0x341a030c32f1a21 0x67c2a58dab09aa 0x945cc84a3075e 0x15cc03086190ba2))))) (q (q (q (q (w 0x43414c803b069a 0x10cc0198c93002a 0x128401b845b0216 0xed2012c0210072) (w 0xd4c2f9833f0daa 0xa6401d80250a4a 0xcc6498ce9002a 0x1284085810d0866)) (q (w 0x8401b845b0072 0x293417983b4804b 0x10cc01986d50c32 0x170c029403b8042) (w 0x542dd83fd08a2 0x13ec26a8355183a 0x1af449389eb09f2 0x116c08582e10d82))) (q (q (w 0x9425d81f5006e 0x10cc01d85d10942 0x18628580210072 0xe24253879f0dbd) (w 0xbdc692825105fa 0x1b0c30d86630e42 0x138c14c82e100c2 0xec2fa85e7002a)) (q (w 0x42c01284bb03ea 0xe42508433021a 0x8401b845b0066 0x67c5f68d80804b) (w 0x46c22c8052806f 0x26dc29a87710206 0x41c144869104de 0x2b544aa84ff1732)))) (q (q (q (w 0xd4c1d785510446 0x35c40a78c770876 0x9464e89b30ada 0xf1a01cc0330042) (w 0x26344af826915ee 0xf34137877d0ef2 0x41c01c80a3143a 0xcc6b8814f0ada)) (q (w 0x8401289b3193a 0x174416289b68077 0x19ac58e801518ee 0x35c40a781070502) (w 0x26cc0198c9d0ada 0xee01d8021004a 0x28c01d84d501b5 0x9bc01c8a1d079a))) (q (q (w 0x15b46b8814f020e 0x944d98033193a 0xa0464540398042 0x26cc01dc56d020e) (w 0xcc0108025193a 0x32744d980331406 0x2032030c021004a 0x9401088010c8e)) (q (w 0xc2457b848880f3 0x9246b385df02b2 0x1d1c3328287061a 0x142c27c87450e42) (w 0xcc2b68cd114e6 0x13544db81f51366 0x1e401c89c100c2 0x840128c9d0652))))))))) (q (q (q (q (q (q (q (q (w 0x41c58e888c80f3 0xe403084e300f2 0x944d98c9d0ada 0x374a010c0330042) (w 0xe542a340258126 0x8400e40338462 0xe61ef86608043 0x16d2030ca55009d)) (q (w 0x246c52b86bf0f26 0x8450040798042 0x24e0108c22811f 0x198c4ee89131415) (w 0x2782057c021126e 0x2c60e481cb038e 0x8420385d30815 0x842b18aae8173))) (q (q (w 0x3760ae83c281b7 0x1d04077cb57078d 0x17c453440f18146 0x99407940ff89e2) (w 0x3ce01080f50532 0x292a084c99d0029 0x107400a410d89be 0x4be2f58014825b)) (q (w 0x52098c5ef0029 0x171c00a414f8b92 0x5962e5801482b3 0x17e20bbc4df0029) (w 0x16c427241798b62 0x64e2d8842682ff 0x183a0cac0210995 0x84305419d8042)))) (q (q (q (w 0x806010860c835b 0x52109c4170029 0x108c00a42318836 0x8fe2108014846f) (w 0x1652124c0210b35 0x8431742518042 0x98e010859684a7 0x1332132c0210c55)) (q (w 0x8426342678042 0xa0e010862c84f7 0x52153c5b10555 0x842ce42a98bd2) (w 0xace01089ca8557 0x138a160ca250029 0x8452e42c58b62 0xb76524801485a7))) (q (q (w 0x2b4a172cb010029 0x8456142fb8042 0xc26278801485fb 0x52185c5b11735) (w 0x8448d43199222 0xcc60108a58863b 0x18f2199c0210a31 0x844ba43378042)) (q (w 0xcee0108aaa8673 0x2a0219ec021126d 0x291c00a43478042 0xdce0108b3086db) (w 0x52028c02100a1 0x16c45c143799686 0xe5647a8014871f 0x2efa1d1c5b10d39))))) (q (q (q (q (w 0xffc00a43b58b62 0xefe5ca80148773 0x248a1e1cc1b0029 0x2d4c00a43d78042) (w 0xf9e2d8872c87cb 0x24821f6c5b10bed 0x8449443f18b62 0xffe0108c2087f7)) (q (w 0x52204c99b0029 0x2ba400a440b9892 0x106e66e8014882f 0x5220ec021123d) (w 0x8455744219712 0x109e5c680148847 0x295a037c06f0029 0x346c00a44338042))) (q (q (w 0x11863b7801488b7 0x10c2235c02119dd 0x331c00a44318042 0x8459c801488ef) (w 0x11ee649801488f3 0x356a217c021085d 0x2c1c00a447f8042 0x122e0108be8890b)) (q (w 0x2272249c0211069 0x841f044a18042 0x12b60108dc687c3 0x52257c5b10bf5) (w 0x16c464844b994d2 0x131e010891c8977 0x52265c021161d 0x8455444cd9bd2)))) (q (q (q (w 0x13e027801489a3 0x5226ec0210d59 0x386c00a44df8f2a 0x13966fd801489c7) (w 0x1322278c0210d7d 0x3832264c0150042 0x843aa44f58042 0x1406010883889f7)) (q (w 0x245a287cd0b0029 0x31e400a45138042 0x14662d885fc8a2f 0x5207ac02101e9) (w 0x84031451b988a 0x1de010807680c7 0x1a9200bc021002d 0x8465d45278042))) (q (q (w 0x14c601087a48a5b 0x24d21e9c5b107a5 0x28cc00a45338042 0x14fe01089dc8a77) (w 0xba2a2c0210ee5 0x84418402f8042 0x11f6010847c8a8f 0x27922aec6670029)) (q (w 0x8453145618042 0x1036010840c8ac7 0x522b4c0211c45 0x29e400a409b8136) (w 0xe4e01083928ae7 0x35a2bac02112cd 0x16c427940d78042 0x15de0108abe89e7)))))) (q (q (q (q (q (w 0x5200dc0210035 0x7c400a405980b2 0x10162d8840483e3 0x522c0c0210b11) (w 0x8435c45658aca 0x8601080de8b13 0x5206fc4030029 0x38400a4403963a)) (q (w 0x986130801481c3 0x52030c0610029 0x43400a40ff81fe 0x4360ff833c802b) (w 0x7fe1a384d71a85 0xfee44083fb10fd 0x130226bc8591019 0x323442e458b8382))) (q (q (w 0x21922c6c88110fe 0xbea2c8c86d106e 0x69440345938532 0x165e14c802e8b2b) (w 0x1c844ae83ab169d 0x265c3db43ab867a 0x166e14a885c8b33 0xce2061c0c30681)) (q (w 0x30a2cecac71302 0x167e0d487d705f2 0x21cc52685d11b69 0x6943fb832916da) (w 0x67c17c8341061a 0x168e0d387b68b43 0x129c25984731731 0x11ce43281a50fee)))) (q (q (q (w 0x7c44cb838f0885 0x11cc24d89770afe 0x6843fb4473833e 0x1f5c0d488650962) (w 0x68c2cc88648b5f 0x6ac4324599834a 0x16643fb84b10b63 0x264440588688b67)) (q (w 0x26fc239886d14ce 0x20c0fc83a50696 0xb8c1788b6f108a 0x167c37980c310e2) (w 0x16cc3db80470652 0x12cc5cc84b110ca 0x67c2d785990fee 0x1fdc0d288648697))) (q (q (w 0x169418689b088e7 0xd2c439819f0186 0xbe42cd88708b33 0x18426983e90b32) (w 0x1861a58873033e 0xd6c438850d0789 0x21ac25c8869146e 0x54c08683470a02)) (q (w 0x10d421d886d10c6 0xfbc1f483f314aa 0x184029834b079a 0x6843eb81a30f6e) (w 0x1fdc0cf847309a6 0x54e0cf814880c3 0x54c1e2c0fb1089 0x1840cf80cb07e7))))) (q (q (q (q (w 0x67c0c0834088e7 0x67c0a4818180c2 0xfcc06240c18182 0x1840cf84730182) (w 0x2f40c283408183 0x2f60cf80610182 0x1a4072802b102d 0x67c05e81488183)) (q (w 0xfce0aa833a817b 0x2f40cf81810199 0xf1403040bd82a6 0x2dba05ec153017a) (w 0x54e05e80610106 0x2db406280c10311 0x67c17882f5108a 0x54c05e813900c2))) (q (q (w 0x38244c88cb48183 0x219406280bd05f2 0x3342ed886d07d2 0x3f40a986fd108a) (w 0x1840cf80c10282 0x251c40880528303 0x205c03588ef06a6 0xf341f488650302)) (q (w 0x21c45b680cd018a 0xbe417a8b6f108a 0x50437e80fd01ee 0x67c05e81530182) (w 0x1ac47740bd80c2 0x3f407b8353102e 0x2db4030819f0312 0xc846f5406b80c2)))) (q (q (q (w 0x1840358b5f01f6 0x59421d85fe80d7 0x1e1c3868719189e 0x2a740298991033a) (w 0x218c17182f108aa 0x5a40758b6d0682 0x1a440b80e501da 0x21cc0cf887100d6)) (q (w 0xf402380610696 0x2f405b80bb008a 0x2f405d88650b42 0x182035c0611b66) (w 0x2db403040b79b66 0xcda05dc0bd008a 0x28c29640c1925e 0x624421814b02a7))) (q (q (w 0x4ec09b8341017e 0x18405d819f0206 0x1e2c0ce4181817a 0x11541e6899104f6) (w 0xb8c5b7827f0192 0x21cc1f88cd70286 0x167c438806b0696 0x6240c080b710ca)) (q (w 0x2de0cf80bb00c2 0x10ec0b280eb0b89 0x9fc06483b306a6 0x123c0a2819f16de) (w 0x13c0cf80610312 0x1ac022803d016e 0x11c030878f0176 0x50a035c181017a))))))) (q (q (q (q (q (q (w 0x67c035808316de 0xd02035c18100c2 0x67c07d813d108a 0x2f405d806b00c2) (w 0x15641c8806280d7 0x36c22f8be080c7 0x335c52d80530172 0x21a44358319071e)) (q (w 0x25413c876b00c6 0x1e8417188711086 0xdec1c188630292 0xfe41fb849d0702) (w 0x67c42f886710da 0x1edc030834b10e6 0x18e1d983cd00d6 0x18403181b50b61))) (q (q (w 0x16c2031c06b0f6e 0x1ac3db806308e2 0x1094280816480c7 0x11640b1894300a6) (w 0xdec43182f90272 0x6145a8849d0186 0x67c42e82a509a6 0x3dc07d80fd0696)) (q (w 0x1edc0d5886500c6 0xcda031c06100d6 0xa340b2406b931a 0x2d441f785a2812b) (w 0x1f5c030819f09a6 0x6a4432406180c6 0x18603187d700c2 0xf2402983550615)))) (q (q (q (w 0x12ac527802507be 0x21b40dc87b7093a 0x21a443681350e02 0x18e70b84b110e6) (w 0x20b40da84f303a5 0x18c03081b90f6e 0xa05bc33d0cc6 0x13642db85bd056a)) (q (w 0x7c2418b4b0e72 0x315c1e380d302c2 0x20b4589863108fa 0x217c40a87b7149e) (w 0xcf4380866300c2 0x1edc1ef83390eee 0x218c05b886d0372 0xe24e806309de))) (q (q (w 0x1274031c47d10c5 0x6e442e8061149e 0x2e624e804e816f 0x293c030849d015d) (w 0x5441f040af8372 0x2f614c85328177 0x30e2bc82810481 0x2f3c5e340d3864e)) (q (w 0x4d604884a081b7 0x21e443d88770925 0x22e20c0c0530ff2 0x1c9c13343c589ae) (w 0x50c10e8b9c84cf 0x18c42e421d887a 0xe1405480ca80c7 0xa245cc85db179a))))) (q (q (q (q (w 0x3a065c00b000e 0xf7e0a182f105ea 0x22407b818901ca 0xca406980cb1b02) (w 0x2c0cf84b3096a 0xd4c02383a48197 0x5921d2c2890bb6 0x1ff43fc83ef8c12)) (q (w 0x1c5c2812101d2 0xfc60d7880d0016 0x1ffc1f880f907bd 0x22c1d2843b093e) (w 0xa244da43f18016 0x14c1f7818088bf 0x231c1ef8b850242 0x10d421d849f115a))) (q (q (w 0xfc41d281a501f2 0x117c045800711fa 0x34c005819f0a6a 0x32e065834b035e) (w 0x606427803d0291 0xf7e17882f50019 0x16a400682210291 0xd0431c82cb0646)) (q (w 0x69439b43ef87be 0xac1db43f19052 0xfc401e83a5173a 0x34c47e83ef0116) (w 0x67c29a828908be 0x18cc0a7408b8196 0x1d8c0b182410b2e 0x17140ea881b104a)))) (q (q (q (w 0x41c1a0801d109e 0x6ac00843a58512 0xa1c1a040119052 0x3ec008884f0012) (w 0x5b41d280890312 0x12d425380cb033e 0xd2c069808b0652 0x13c1bf830a8113)) (q (w 0x3ec0a181270292 0xfbc1a98287001a 0x67c044800507be 0x12d425384b30196) (w 0x14a044c0d30116 0x7d418586c51a3e 0xf441be814f066e 0x1a2c5e6863309c2))) (q (q (w 0x12cc1a985db0482 0x171400e82e3096a 0xa2408380370196 0x22c1948d81094e) (w 0x80a044c0890696 0x2eec10b408b98de 0x37b410c40cb800a 0xd4c04589ce820f)) (q (w 0x41e0cf8107000a 0x14a425786fd0019 0x51a0b6c5250a6e 0x30241bf84af07be) (w 0x1f620b6c16d0a0e 0x5b4120c7df1766 0x22c1c78053024e 0x6a40cf80050016)))))) (q (q (q (q (q (w 0xd4c26a83390eee 0xd2c2538329020e 0x5b625984b50112 0x33ac3de82e30635) (w 0x26544a0431b9766 0x21e43dc8c4f008e 0x46c12080f70636 0x7541c7819f00a6)) (q (w 0x90626a81ab0352 0x9043cf8013037d 0x1b1438987210eee 0xcf419c816d09e2) (w 0x1f7c1b78163066e 0x23f401f87e11732 0x9c3e887e30fb2 0x3cc296416d82fe))) (q (q (w 0x21ec0b1801d01e7 0x6fe25884a7115a 0x25dc47e8359151d 0x6a40df424191fa) (w 0xc6e120834b0216 0x12d4259816d020d 0x199414c8af10fce 0xd2c19b87d90fbe)) (q (w 0x904194801d094e 0xb142aa41078636 0xe243f38223020e 0x58c3cf8af101ea) (w 0x199439087d90532 0xc6c3ef8337067a 0x90400e834b094e 0x101c0b184f0820f)))) (q (q (q (w 0x6fc0d487df0fb2 0xd2c083805303a6 0xcda083c241094e 0x5fc282416d8d8a) (w 0x1b1468f84af03d6 0x14c19b82e305f2 0xdec1c1838f1636 0x25dc23884430702)) (q (w 0x41c0cf81e70976 0xd2c29a849b0952 0x35ac3048c36837f 0x90617c82f10e9a) (w 0x2c6c1918d510681 0x110c1c780530482 0x126c2548a970706 0xd2c083819f143e))) (q (q (w 0x25dc2388535037e 0x41e4cb81070a6a 0x6fe3ff81a51159 0x19a40f6827704d5) (w 0x3cc0c7c18f129a 0x2634189830f0456 0x213419b83e101ea 0x223c461887b02a2)) (q (w 0xd2c0d28827117a 0xc7c12282688483 0x16e2187c301056e 0x89418dc4d91a52) (w 0x1b6418783050862 0x7d40f986570e72 0xb840af818d02b6 0x263414c80f305f6))))) (q (q (q (q (w 0x1ddc19b86650d8a 0x2fdc2dc430f8672 0x1ce415b82bb17de 0x8941158657031e) (w 0x62c01783e101ea 0x1ddc18781170222 0xcdc19c898d0d8a 0x202400e818b8532)) (q (w 0x1fc440187fb0ff2 0x9061a5861f0482 0x1182044c1070112 0x39e1df841f01ce) (w 0x1eda04ac5d10129 0x2cbc43242b7979a 0x132c439849b12a2 0x1a1434189930e4e))) (q (q (w 0x1fdc2a88a8b0aae 0x205c2ae806f10ba 0x106c030849101ca 0x161c65284610206) (w 0x1be09680e702ee 0xb041c483d91085 0xe541aa806100de 0x2a2a037c4610206)) (q (w 0x1841418799125e 0x1fdc18b84610206 0xd9425188730f1e 0xaee1ca80e709c2) (w 0x17440b2828d019d 0x2054433885d0576 0x1e3c3fb812d10be 0x128c4398a2b10ca)))) (q (q (q (w 0xe5407384e106ca 0x307c3db406f80de 0x18405b8a550fee 0xf6c030841c819f) (w 0xc3e4af83468577 0x95c4bd821516bd 0x66212bc4e3182a 0x1c1404c8ba51306)) (q (w 0x1bac4108b490cb2 0x149a1a5c1130232 0xdbe037805300c2 0x15b424f80db06a5) (w 0x105a06dc17717c6 0x6b4172850b069e 0xff425c85d101b6 0x1cac386890d088e))) (q (q (w 0x21c44c8836f0e4e 0x1bc029817704ae 0xf3c1a540db8986 0x21c44c88577154a) (w 0x18442f881510ce 0x130c03780530902 0x2af212bc33d12ba 0x95c29d82a909aa)) (q (w 0xce451484290462 0xfac52783c884af 0x13dc28585a7079a 0xb965f1856f09aa) (w 0x14c030852710e1 0xd2e19e895d00de 0xd4c1a5852b1811 0x1c04514825705ca)))))))) (q (q (q (q (w 0x21a40e9833d0672 0x1bc15d886d01b6 0x7043c840db90ba 0x74e03781d304af) (w 0x21940e980cf10d9 0x942067c85d01b6 0x23c04c83c11532 0x1fdc0a883170eda)) (q (w 0x25ac432892f016e 0xcec41b8337139a 0x217c40a88731a3a 0x12e206dc85d00c2) (w 0x155c2e88379091a 0x21941ed84bd0e86 0x36c23d88710936 0x46429c806110da))) (q (q (w 0x21a418c850b088a 0xd54037805306b6 0x326421340db819e 0x2f8c29083530462) (w 0x21a40bb831901b6 0x14c067835506b6 0x1842c840cf80de 0x22e41768a5a81b7)) (q (w 0x43e087859d1176 0x174c52d82d50a65 0x1fbc3f684070b3a 0xb820e9c7d70fbe) (w 0x10409f425182da 0xaee4c9833a8083 0x15640ff42e59446 0x4d613c81348697)))) (q (q (q (w 0x121a13cc92d0679 0x6a43ef436f8efe 0x6ac04882b286f3 0x2b821c0c7c3117e) (w 0xf1444343a5891a 0xa64693887a876f 0x364c03081f505c2 0x197c19e86630702)) (q (w 0x58c07943818672 0xf1643488b110fe 0x3ec2ff858f02c9 0xf660c4843d026e) (w 0xf221f7c1530039 0xfc6051833d0e02 0x10f62288355003a 0x64c0a48045086e))) (q (q (w 0x13c5a883df001a 0x12940c48321064a 0x6cc1a683510102 0xd4c21a843c8887) (w 0x1409281270886 0x12c0228b51086e 0xb4221ec005024a 0xe5415384a702f2)) (w 0xa9e0c9804e82f3 0x62403f807b0515 0x4ec21e8da117ca 0x1ee00281250366))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,282282671486287045049480241184),(1,123705595158582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,8264798949741574537249),(10,1121525515335147634),(11,247617327665806401165731299357),(13,1382802750310584181911351040286974821047517218),(14,46),(16,2535581007247792619711620637384738),(18,1504264404861640721),(19,123709487775768),(22,1121526065359798453),(23,481917599077490714),(25,1630361895557357579),(26,127558852821160),(27,8892339553210977157153),(28,4169428079252425007121),(29,1139543212648317116),(31,8265127751547974066200),(32,55616823422429918951276679),(33,7416311777694326096007),(36,13208891130522139811887),(39,14631493746),(40,940939013525403965817992208413),(41,1753174),(44,1139547610426384498),(47,9298280541963752890580),(48,442401),(49,119850391568398),(50,6494024117452704669832),(53,303),(54,8892371095450262151313),(55,120410952581174),(56,810742502202212376),(58,14630666326),(59,58830449360938),(60,4612203982416341590042),(61,594258674877679705766621175945),(68,139098690838561),(69,103365301502086),(71,3154378778),(73,3154378774),(74,115456573587507),(77,75264155635162102235725938),(80,16712106137),(82,1179791),(83,8855491120847081283680),(86,131956025983003),(87,123705594929206),(88,247723820377620494),(89,11585073224685896048666),(90,7416298266895443984529),(91,15100780598),(92,123709487816818),(93,517946946456313885),(94,522480784196984887),(96,287),(97,139104395690157),(101,8523413693781327315083),(103,1058466316606160919),(104,9335151511563211866289),(105,16980517037),(107,50032745381907),(109,131956428439606),(110,12766687287315840819219),(111,1040451924875518066),(112,1139542662825025650),(115,124259512541298),(119,55497297290311987246705499096362401806),(120,6774572423133787505701353259548690),(121,4243016879570935824406),(122,517946396431958042),(127,76171477279255118063509618),(128,132503232192683),(130,16617317561419301641822431885672923142),(131,1139534411252785185),(132,1062978720179241074),(134,7181393946),(135,623996741243946144036853047321),(138,1085497818096500936),(143,118477903405421912725274630),(150,120410953375858),(151,136905640812658),(152,139104664068210),(153,94909310618605151255388186),(154,508963386433069073),(162,60453080139239443955613830),(166,139104932864114),(167,134155586650226),(169,3154329622),(170,126035128894307208792604731),(171,1062978720179634290),(172,134155586912370),(178,134154512908402),(179,1825580289944514897476308764278790),(182,311),(185,9298244509318174343337),(186,846853145309220564801958363154),(187,129208120270962),(188,337596499963198579038219370133512210514066),(189,62870636581025026764054663),(190,6789217058629136621718),(191,15705333875),(192,6346400621419037859975),(197,168799163937384779213455618639567203344412),(199,3367566349224661081091790417276970943113256970),(201,981901281160478835),(202,193520556769312),(206,1693419988130136120),(214,1693419988130267224),(215,16980582641),(216,68727262290027),(218,132506251927705),(220,15100780689),(223,1008926173768138785),(226,80273610948643),(231,98967590600871),(232,9298240006262598221958),(233,623996741244112792066540101656),(234,124804368777350),(235,5387097863744825712655),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(244,194621209362531),(248,123709488242802),(252,53199119357155448965939336),(253,1085496716772876433),(254,10847144907794660253702),(255,517973337956999210),(256,1693419988130267192),(257,11275657350),(260,1612345298024603689),(261,1139539913509396685),(264,9150287690829002579996),(265,118211795902578),(267,127008761233542),(268,129207784521866),(270,64382679312768550460063878),(279,2170465435547780508135207559380998),(280,120410819158130),(281,120410281820243),(282,10994736874783114616842),(283,120410684416114),(284,11544125578),(287,118211661160562),(288,9335133488363374272545),(289,1414190210337841178),(292,1657386792527724592),(295,1080983763846643793),(296,30239925518358),(297,208915598770236),(299,132506252435609),(304,1062978720179257458),(305,1657386792527921200),(306,1711436585663037500),(307,226505905537056),(314,132506251952273),(316,47834259308566),(317,193520556769360),(321,208915598835772),(330,563016481592795165),(334,623996742093032377854448730280),(335,11289920813158069854226),(336,11289920815357093109778),(337,124258908258418),(338,12081062034),(339,981902930495561874),(340,136905641074802),(341,1657386792259289136),(345,2147663886),(347,1085495067504197648),(349,381),(352,986406529451376754),(354,15436898419),(357,12684796050),(361,6510280736),(366,124259512524914),(370,68727060914236),(381,30790016974870),(382,48384350666807),(388,76171477279255118197964914),(389,981902930495455347),(391,335),(396,1058473471284658290),(397,67133519155187911042231414372339908647),(398,413),(408,66528238829624),(409,931039717331005828323848421448),(411,432),(412,420),(413,416),(414,428),(415,16711852213),(419,424),(420,76171514199761565047726280),(421,4612203994514123972650),(428,15101141137),(431,183623408468015),(433,12027736550504451858438),(438,15168348274),(439,1558365328307347538),(441,2147696662),(443,2434136767347830231678982132613144),(444,981868288160776225),(448,69521499751050090746601494),(453,12323713188934277398545),(455,1040451375120064627),(457,1393953121746632990587090987503092396695109638),(459,12175328519691929477130),(464,427411269541433626037819477481425268195334),(465,1135044009322422387),(466,117661905805458),(469,299616249814161661050187104262),(472,129207784546474),(474,981902930294153331),(475,12766263911571834994770),(476,9003029041347177382002),(479,1017933926738575474),(481,136905574072434),(482,8486484121853924597782),(488,1035951069798907937),(489,9187460449436949430387),(491,53332220182560),(492,2810231490018892465337052939756773910703603826),(495,101716369547403),(496,517946946456313882),(498,76171182131349938308202610),(499,1135041810500395123),(500,123709286916241),(502,16443220083),(503,213014),(504,5369282607),(505,4612199482117329485883),(508,131956429430928),(509,8634112117636982063142),(511,1657386792259026961),(512,9298240006267967348906),(513,1139540460714762354),(514,75264487721594174395514995),(516,1139547610090455154),(517,9298276030114096889970),(518,247607957346974727824092749850),(519,12470404365078758055954),(520,183632065593358),(521,12470525977662262501394),(523,8671014676764995158130),(524,118211795427475),(525,120410952753266),(526,6510215200),(527,1017933926738837618),(528,124259244089458),(529,8389558380),(531,124258907996274),(535,931043344219167655751412285492),(536,481918149437308975),(537,32989308665882),(539,131956428898385),(555,1080990361922691111),(557,986406529921523826),(560,120410952876146),(561,123314123386405015691821122),(564,117269494126184688160931874),(565,4966629390),(566,1117015867252736089),(568,15101198489),(571,1062978720179298418),(572,126037084298727963754987546),(573,1139547610694869106),(574,50031738748942),(575,2535548808413768866215935795871778),(578,1058472919582457970),(581,26391433527334),(583,14363025563),(592,463901001410535438),(598,981870484633419790),(603,9664151567),(604,1099007517198532722),(608,123705259122711),(611,66527433523256),(612,563012631691485213),(614,1139528917520367730),(615,4169401058205423108110),(616,50031738748950),(620,194620672491619),(621,194621209395299),(622,463901001343385614),(623,124259244064882),(624,15705358563),(626,8523382168583935721586),(632,6107578394),(634,981863887563653142),(637,193520556679200),(647,8043744285425212391538),(649,11142887389280432676878),(650,9187564043223227007144),(651,16711590002),(652,1135041810433212531),(653,1058473471284396146),(654,891425031574052344718489354278),(659,1585333595798167584),(662,1745010702),(664,48384350666774),(665,63779392602162),(666,123155772473377),(670,91277921253038966408863758),(671,79170675933210),(672,37783396492969945877331994),(674,72845455270018332964585528),(675,1117015863091527730),(681,7563930766829495091339),(686,8670956121169920614514),(688,1008889885857415194),(689,481918149437284378),(690,1121514518407086194),(691,1139537714016346311),(692,794641),(693,1058472919313989746),(697,118211795402866),(698,8080619713538214330382),(703,139104395993248),(704,193520556769357),(705,83569393745953),(708,2535566149850446600698311792255010),(709,123705863102487),(710,108207494967626950399967279),(713,517946396499173398),(714,1053928081825996833),(715,4243233054552609906714),(718,517963990832963606),(735,103915124400275),(738,12416606354),(749,132505379938449),(769,1117015862554853409),(770,15),(787,11585037196439035723823),(788,19193348118),(792,1504264402646474766),(806,14351864145614343323654),(808,14499438098204019736582),(811,14942159955973048975366),(812,15089733908562725388294),(815,3449143),(817,3514655),(818,3547451),(820,14315123789751604543522),(824,12416606359),(827,6789154008234084860039),(829,282270278373146871828672757766),(831,262474119626695491017844785186),(833,3383583),(837,1085494517279621265),(859,11326751249810657181730),(866,3547447),(877,118210990121095),(880,8855491083464960860214),(884,6789217058629136621704),(885,15052993570294320398402),(889,103365435662481),(890,14942313105852063088706),(894,815239503753166984),(896,3514703),(899,1085497817761079469),(900,80273610948709),(903,12765664862997775466522),(904,1139543212648317146),(905,3514711),(906,85765799551001),(908,3383643),(910,1288153199291097142),(912,3514715),(922,1080962878159519856),(926,1288149350664634390),(928,183623811121199),(933,15436800213),(934,1116991675178483832),(941,139104932528242),(943,14942159963120948363279),(945,1053922586415644778),(947,9297861641219789971484),(950,1288061931168702478),(955,3449203),(959,14631010331),(961,11142090152090762821673),(962,68725987016736),(966,68725986951200),(967,14698479773),(968,132506252435616),(971,1950089428668301334),(973,136355616964813),(979,71333560125763489681776779),(985,9187564045425672847533),(1013,1585335794821365792),(1032,66526963753040),(1033,1396163716999209010),(1035,80273610948662),(1037,80273610948666),(1040,14315123807345938333762),(1042,981864992377716826),(1045,68727597850732),(1046,157232310435857),(1056,1135006073687965820),(1060,128102769434758),(1063,101716369547399),(1065,2535600817311215543840439949131810),(1066,157236001693728),(1093,98967590625448),(1104,11437499272096353927190),(1148,940940819941246109653683413072),(1149,7932820613957418115208),(1150,123155772538913),(1151,119860459298963),(1156,9150621011627119288416),(1158,3449209),(1159,123151745507355),(1161,1288077325875019790),(1162,126458467762203),(1170,1062978719844090065),(1171,3481959),(1175,3547423),(1177,11142297321521979711530),(1181,199018785882147),(1182,1288079525166710798),(1183,11142315338119512449038),(1184,1117015867252219962),(1185,1135043461982617785),(1186,157233317150742),(1187,118211527385238),(1190,14351864157160289263626),(1195,103914385932346),(1198,3514721),(1199,3481935),(1201,132506252288160),(1202,1085496717980836020),(1205,3416379),(1207,98967926169768),(1208,1134987379708313724),(1209,119856968712215),(1211,16980385992),(1213,136905372786872),(1218,72845344589573134576918664),(1221,1053928084376207393),(1222,3547439),(1225,3416445),(1227,16980385937),(1237,1288149350664634382),(1246,13208413754460270542886),(1250,6912663591),(1251,9150670557827942449320),(1252,126454307012635),(1255,127008761258150),(1256,129206173802669),(1258,136351858401432),(1260,1035947767102824487),(1261,284753715308032908034016755734),(1265,2028404386284037923462673126735878),(1267,810742502202146832),(1269,3416435),(1271,11142315338119445266446),(1272,13651153631026661179442),(1276,15100805201),(1278,8892393616199057277072),(1281,1139543212648317117),(1282,14631002247),(1284,936859236700323945),(1285,14630174747),(1286,3481963),(1288,11585073225236054728730),(1289,64986551913254707258335368),(1290,3416427),(1291,128646484713515),(1292,16174915760),(1297,1711436585461702716),(1300,3449191),(1301,15101288648),(1302,131947905556538),(1303,123159329702032),(1306,12685041810),(1308,2028466291749516060052333485178886),(1309,6383294111765882896523),(1310,1013428127685329041),(1311,132506252378321),(1313,15101173920),(1319,9664118799),(1321,157233317150746),(1322,15101288593),(1327,127008022642823),(1328,132506990731433),(1330,846776247560437913),(1333,1292566082363932698),(1337,132506990739625),(1338,1062978719844090060),(1341,183631797157935),(1349,1288061931168702486),(1351,85772108693537),(1353,193521630584864),(1354,126458267320520),(1357,1135039063265132746),(1361,1135044011469906035),(1362,1585333595798052896),(1363,76171219020334487643259057),(1368,55616491349509745386070151),(1370,132506252435665),(1372,1053968764360220726),(1378,15906537672),(1380,91277847448039477437923375),(1381,14905446625006609326090),(1383,886401642377635721902182293551),(1384,1288077325875019802),(1387,14430126215),(1391,136904701657257),(1392,119861130453138),(1400,11585037213481465954351),(1402,16712081577),(1416,6789163015433339715729),(1421,64079857652130375701569672),(1426,1012721393541574235948188811274),(1429,2028456387322249135360833805762570),(1430,1008905284121591904),(1438,127000640020519),(1444,15089733922307694616582),(1445,14942272563556993163270),(1446,1135030261869674529),(1448,15101132957),(1464,14429634643),(1466,190221619183645),(1470,14462706768234112671750),(1471,37783101309035418944249882),(1483,14430126103),(1484,16980181149),(1486,959354691829022856),(1488,1012735900393173226457181380626),(1491,13577366650333038387277),(1494,11544125595),(1495,127008023060630),(1496,810742502202245148),(1501,1040449725651321031),(1504,9298244509318174744777),(1505,2089335797133173826439968242941962),(1506,14429085719),(1510,132506722107537),(1512,1666466566462398514),(1514,132506990485680),(1516,1080943079298834479),(1521,1085496717980950733),(1522,103915124400267),(1525,14429634631),(1527,11437499272096421175334),(1535,6973698010165114249352),(1540,16712007833),(1541,127008760782983),(1542,9298244509318241558704),(1544,16711360617),(1545,1035951066040360999),(1547,11585118260682304167978),(1555,1540279456911474743),(1556,131951865233435),(1559,1504264404458881038),(1563,98967590600762),(1564,9298280541963685331113),(1566,9298244509318241452204),(1567,986406529182908563),(1574,1085495068646342832),(1576,224308023312483),(1579,1504261105521393678),(1581,9298172442926768193692),(1584,247615514129579596624601300998),(1588,1085494518957547689),(1590,905307647808536721),(1594,767614100285683728870908674075),(1600,85768417001505),(1604,13355929156955920621615),(1605,129758144512172),(1607,1044962122311016615),(1611,127008761233547),(1617,131955691233424),(1622,7932928706946014584967),(1625,1121514518809747640),(1626,7584096344),(1630,131947905556534),(1631,10469425179),(1632,86446830160536372779540512),(1633,157233317101590),(1636,14020088512500852023325),(1641,124806650757288),(1648,136903225057464),(1649,9298240006267967250602),(1650,68727597850684),(1652,16711999657),(1653,11437499272096421175318),(1656,1053941280395296874),(1659,136905372401833),(1678,28455182449),(1679,1396163716999208998),(1680,103365905481785),(1691,1288055334098911249),(1694,108203325476538538166509615),(1699,14351864159359312551942),(1702,563012083009732650),(1705,123705796829329),(1706,1288082823701569558),(1716,8670956114573656211590),(1717,981883686357368922),(1718,85772108308513),(1719,13872496542763753201720),(1722,8892398123648451748008),(1723,136354072559643),(1725,11437526291494759424041),(1727,98967925956720),(1728,123155504037921),(1730,101166680875153),(1732,981888633891168346),(1735,138553095847963),(1744,6789194545029046280331),(1747,62870636594530327215554694),(1753,123705595469969),(1755,1711436585662947388),(1762,981868291314892833),(1765,1134992876326101017),(1767,8264992619920727711840),(1777,12322934004627232448526),(1781,56825306493165181198278796),(1783,138555110105273),(1785,8080642289268698595479),(1793,64078972100324597892792456),(1799,190221619183675),(1815,157236270161952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209581 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec0a48a3b07bd 0x1ee00281250366 0xf141c084a1016d 0x28c027828b871e) (w 0x32c035851285a3 0x1382065c01d02fe 0xe7406583bf09ca 0x1cc1d7835305a2)) (q (w 0x361400e80a50146 0xd04137807f0496 0x30241ec40738366 0x4b416084a700ce) (w 0x35a406540678366 0xe1a065c0050736 0x12743c783f91be6 0x3f409b80670196))) (q (q (w 0x3410d86f304de 0x6cc09c834101f6 0x206040855280cf 0x88c040828b06a5) (w 0x40c19b898d04d2 0x2940518067009e 0x1cc00686f3003a 0x49c081834104de)) (q (w 0x3f407d81390366 0x614002812500f6 0x40c296406780f6 0x14b203dc14b00e7) (w 0x1ec03340818296 0xfd2033c01d0146 0x15bc5ff804b008a 0x6d45398c0d0b5a)))) (q (q (q (w 0xbd414383410652 0x10e40a4404b8366 0x88450c8353152a 0xa1c02585230a5e) (w 0x1ba2025c1b305ea 0x1ba203dc0051092 0xa9a052c005009a 0x5241bf845102f2)) (q (w 0x1ec30d80a5069e 0xa24140800d01f6 0x1ee5f281b31b42 0x52c039c0a300e5) (w 0x4e41ef807f0312 0x740258be500f6 0x49c09281b300ce 0x107c027404b800a))) (q (q (w 0xb8c2e2881b0b26 0x40c091881703aa 0x96c4fe40678096 0x2040c4407b810e) (w 0x7e405181b500f6 0x49c015884f064a 0x6cc081801d00ce 0x19e19a813b0272)) (q (w 0x271a03dc12303bd 0xa244c2407f8e0e 0x15bc14e4081836e 0x21e4e3857b138e) (w 0x184432878510e5 0x29623681d3021e 0x402065c1bb1485 0x28643cd8551005a))))) (q (q (q (q (w 0x11aa016c56f075e 0x16ac144801d03ae 0x153c1aa8389075a 0x3c66980090a12) (w 0x2984445800d039e 0xa0450c41018ade 0x14a080c02d0202 0x2961a8830b014a)) (q (w 0x29427f8bad0a9d 0x79c17882c70312 0x12c0be410f8642 0x13fc11c80a50016) (w 0xebc0878c8b0aa2 0x169c25a84a50776 0x4040f382610766 0x2962b7802d0196))) (q (q (w 0xb405281af00bd 0x2a9c50c402d86a2 0x80202fc4e1096a 0x5442b040a585ae) (w 0x67c0db81bd1002 0xef408e844a8197 0xf54278848918c2 0x40619e87210e26)) (q (w 0xd7a077c0ef0791 0x211c1a28343061e 0x5dc0038426821f 0x4960bb836c823b) (w 0x474092804f0849 0x5dc10b4007800e 0x10942134007800e 0xd4c1b2839f0016)))) (q (q (q (w 0x1c0bb83b1090a 0xe7c002836a823b 0x1c1d884850426 0x4760bb811d069e) (w 0x23fc08e8177084d 0x4760bb83b1090a 0xdb4319804f0771 0x55a09bc15702ee)) (q (w 0x313209cc125158a 0x273c1be83e5191e 0x4dc0038177069a 0x49408e81570a92) (w 0x5840cc40078272 0x176c2d5411d8132 0x1f840858372824b 0x4e62908506826f))) (q (q (w 0x1f320abca6b032d 0x6a40d388c90372 0x118402741799b96 0x23c02d894c82fb) (w 0x105454a4185821e 0x12e20cbc3e7069e 0x53a07fc0ff0262 0xf545be41a78ba2)) (q (w 0x45c1e383cb0ca2 0x43c19e82b30e02 0x6de0878b2a835f 0x297c01883690ad5) (w 0x230c52a87c68063 0x74e40481a50346 0xf5a0ebc08f0039 0x24fa0f3c5310782)))))) (q (q (q (q (q (w 0xc34182406b80d6 0xcf438080ee83f3 0xaa41f483f681df 0x2842698a4319c2) (w 0x17fa050c1c105f2 0x8ba0e0c43b1732 0x43c32b421b821e 0x8be08786588443)) (q (w 0x1bd211cc10f1649 0x43c410424b821e 0x98608786ea84b7 0x1942145c10f0c99) (w 0x43c5d0429d821e 0xb1e0878b4a8583 0x2d22168c10f10a5 0x43c5e142d7821e))) (q (q (w 0xc3e087847e8617 0x253219ac10f0ebd 0x43c4f14343821e 0xd360878d46868b) (w 0x19ea0b3c10f02cd 0x43c1bb4351821e 0xdae087846286d3 0x103200bc10f002d)) (q (w 0x43c1c9436d821e 0x86087802086ef 0xe8200dc10f0035 0x43c082437d821e) (w 0xe060878588820b 0x62a0c7c10f031d 0x1e5c19b410f821e 0x21b400e84570317)))) (q (q (q (w 0x7c60f884d2870f 0x256198809505f5 0x2b82005c00b0095 0x69400b404b854e) (w 0xa9e1808268802f 0x1ee2133c68304cd 0x34dc52787c50b2e 0x7419e86630332)) (q (w 0x5fe0bf8c0a8727 0x20fc46a810f1111 0xfac0fd4395834a 0x7ec1ca88ec83f7) (w 0x290c46481ab0f9a 0x67c5214395833e 0x5f41ca801c8737 0x67c1d980c8872b))) (q (q (w 0x23240d587cd010a 0x2b3c4764085969a 0x8c0bf808111be 0x2d34042801d0152) (w 0x28a447381ab0f9a 0x232443983950672 0x8e0be88f30736 0x28c1e3853d0491)) (q (w 0xa24476801d07b6 0x1d944af802304de 0xcdc18e8347131a 0x6ac3e6839511ce) (w 0x8e1cd88c910e6 0x18640a182cf0a31 0x1fbc01182f908aa 0x67c1cd88c90352))))) (q (q (q (q (w 0xd9c4b8402382fa 0x20607e80e306a6 0xd4c014841912e1 0x115404080b50282) (w 0x8c0cf8b4d08b2 0x8c51e84708047 0x114a011c1790fde 0xe0c1bd88fb0326)) (q (w 0x11c424e8b510956 0x68c0d5880f1192 0x5e43f780230f9a 0x26f2011c19f02fa) (w 0x79c159408197d6 0xc1402d8306810b 0x40608088108153 0x11da0bcc1ab0f8d))) (q (q (w 0x7fa0bfc1771aea 0x99c49e401b8036 0x79e1ad846a8327 0x47a133c3cf0839) (w 0x11bc169411f853a 0x4741a1830784b6 0x24a1b3c33d0cc6 0xf437e43958216)) (q (w 0x4ac170439b8246 0x4ae362829917de 0x116c2ae841b1b4d 0x39c06f878f09c2) (w 0x8ac0c740df809e 0xf8407a898d0622 0x18408780f3066e 0xb1449285aa831f)))) (q (q (q (w 0x63c3f487b30ae2 0x1f640b185970fce 0x18411d827f003a 0x5bc3ef87d10fc6) (w 0xbcc1908036873b 0xf821cfcaf500e2 0x184087818f062a 0xa1417b8340831f)) (q (w 0xeb60b1818e8743 0xe7c3f4801d0fb2 0x1f7c3e887e3073a 0x145c1cec16f1b02) (w 0x130c0d4803f1ada 0x1f641f987ee873f 0x1c41d0830d0652 0x36043ef819f073e))) (q (q (w 0x6a401f8d6d073a 0x9fc06f40718986 0x67c1ce80710106 0x35b42618d81007e) (w 0x27546c240718352 0xe7e1fe84f0873b 0x6a4261803f009d 0xb2415e81648743)) (q (w 0xb2626a8d3c857b 0x1fbc0b182990a81 0xebe18683290fb2 0x1f8c1d581170b25) (w 0xeae0b187ed0fa2 0x1fa400e83ad0b05 0x130c3e887e3006e 0x1846b683af02de))))))) (q (q (q (q (q (q (w 0xb8c1d58060806f 0x1c43f683a1006e 0x6a4261803f0fbe 0x9c3f040378b06) (w 0xa2c2768668804f 0xa64112822b0b72 0xd24202403f8392 0x304c16f40718746)) (q (w 0x4b470788ac8693 0xcf415e872107fa 0xd2215ec87b0b26 0xaf41a0434982ee) (w 0xe741768b2d0642 0xaf6013810b118e 0x164c596808301bd 0x9c08582e305e6))) (q (q (w 0x373a06fc2bd10f6 0x37c15ec3411b0a 0x37e0308037033e 0x9a412382ff06f9) (w 0x28c2a18cc30066 0x304c0f9850309aa 0x1b143328a0d05be 0xcdc1a38663131a)) (q (w 0x21ec1168547067a 0x2304013810b117a 0x87c10a82f7003a 0x1382019c20505c6) (w 0xa34461840b02e6 0x22f441385470042 0x5ce46488c103ca 0x18461c80211185)))) (q (q (q (w 0x232446088bd104e 0x151c14c8172840b 0xd0443d8329040a 0xdc030819f0066) (w 0x102a019c0df003a 0xa3414c86c50692 0x231c2a3833705da 0x142c30d41738216)) (q (w 0x155c2e88264840b 0x13e2179cc8b029e 0x5dc45f8c13040a 0x1e4c51482f309aa) (w 0xa64464831d0672 0x9420f1c1e3051a 0x78c67482059826 0x9c085801d02e6))) (q (q (w 0xc340f28061006e 0x21ec0cf83410652 0x5ce01980df006e 0x146c0c5cc130315) (w 0x87c10a887b0b26 0x37c019817305c6 0xdc01380610216 0x72019c1b9003a)) (q (w 0x8446440df8316 0xc40b9c8c101c2 0x164c45e882701be 0xa2400e88c310f6) (w 0xc613f8285165a 0xc3c1a682250cd1 0x1840878299031e 0xba446385170317))))) (q (q (q (q (w 0x5bc009803105da 0x42c46188bd104e 0x6e443d8b2d055a 0xcc144828504fe) (w 0x18401b8027003a 0xcdc0f9812a8027 0xba446385170316 0x209c013806105da)) (q (w 0xab400e88c3117a 0x5ca018c03710f6 0x21ec46188bd104e 0x5f4227856a8257) (w 0x145c06f812b01fe 0x4c10180310b26 0x6e4596810b10f6 0xcc144828504fe))) (q (q (w 0xdc013806102de 0x5dc01a4013803a 0x28c3bf852c8063 0x741ac8a2b0067) (w 0x4c47e80610216 0x134a009c037004e 0x2e45a8849d076a 0x3604547819f006b)) (q (w 0xed405c40138026 0x202201bc4d316a2 0x1ee205cc80f0422 0x68c3e587cd052a) (w 0x41c26980710172 0x72038c19f006a 0x10d43bf845500e6 0x134c0388ab5147e)))) (q (q (q (w 0x67c0f8819f006a 0xce019801c80e3 0x29542698a3d0206 0x36cc0cf807100e7) (w 0x772038c01300e2 0x14b206fc1230016 0xb2c09f41078686 0x11417a8a1301be)) (q (w 0x37e0cf80130de6 0x4ae19083251081 0x1d8c0e88515032d 0xbe400e86190702) (w 0x240e287090532 0x4fc672874c827f 0x4ac6698c3701ce 0xc841928be50b7e))) (q (q (w 0x184009830d0652 0x2f14299413f81be 0x30dc14c85d305f6 0x5cc253884082e7) (w 0x184669874d01ce 0xbc417c82e301be 0x4c0cf813f0682 0x77c36d878e82e7)) (q (w 0x4f44a380cc82fb 0x2c0b581890f1e 0x4c0b9808302fa 0x4fe0cf813f0682) (w 0x48407b8c6d0f1d 0x115209fc013027e 0x3c0418deb01da 0x12a076c12101ee)))))) (q (q (q (q (q (w 0xbc40768455086a 0xe7c26f404b8682 0x1cd40b1801d031e 0x206c0ea8709038a) (w 0x2c033882503be 0xbc4076804b0246 0x67c009816f0682 0x1e2025c13f01be)) (q (w 0x1a1431440ed82c6 0x58c08180ed08f2 0x69c6db40ed986e 0x1c6433287931422) (w 0x58c6698e0f0e46 0x2cb40768b71186e 0x16fc6c48a350256 0xc341948321064a))) (q (q (w 0x1c4030813f0096 0x48c558404b81be 0x3ec090814281db 0x78400581428257) (w 0xbc407d80ed0256 0x187c671876281db 0x184073810f0042 0x334c4b78c3702de)) (q (w 0x3c00681c50e12 0xe7c213410f8012 0x43c6b58163031e 0x240078709038a) (w 0x30dc6bf8cd3001a 0x67c009816f01da 0x7413f828901be 0x694596400f8096)))) (q (q (q (w 0x8fc0b2404b9762 0x17fc219828d0532 0x37e0a8861f062e 0x34c120823f08a9) (w 0x106409080df1192 0x9fc1a082f900c2 0x69443d8013033e 0xdec2be835281bf)) (q (w 0x1f403280cd04ba 0x115422881df0276 0x13c40df407d95ae 0x133403e83fd025a) (w 0x54400980d30482 0xd042e281a510f6 0x592076c19f04fe 0x1324456812d1bde))) (q (q (w 0x2d3418b84330532 0x54406f85c501da 0xbe403081a510f6 0x1bcc025827f0682) (w 0x4c0cf8071001e 0x155c03287a681bf 0x131447c813b00f6 0x250c19882010ae6)) (q (w 0xb8c0cf81650ba2 0x1e4c3c387270c3e 0x2e5c6754065863a 0x1962e2806480f7) (w 0x1ec032812108a9 0xd0417c82e300c2 0x1b14009819f04fe 0x1d9c05e4065866e))))) (q (q (q (q (w 0x4b41b781be80f7 0x1941fe807b017b 0x18430f833d0e42 0xd0417c880d1002) (w 0x12c0cf87f904fe 0x3c03880130de6 0x1dfc278406581be 0x1ee1fe812d037e)) (q (w 0x48433884cd00f9 0x34c120807b08aa 0x9fc1a08065101e 0x4c379804b033e) (w 0x19606f800f00e2 0x7d4040810305bd 0x133407c8a3480f7 0x230203ecb1b0292))) (q (q (w 0x22419640818b2a 0x72044c065001e 0x1fc440182990702 0x37e03081a51902) (w 0x2ee40080bb10f5 0x37e030808101be 0x634380841113a1 0x2ec64083e1067a)) (q (w 0xc3406f85ab079a 0x2d3412c827f00c2 0x224193800f00e2 0xfb430c40df80ca) (w 0x4c0d280b905f2 0x1940448327001e 0x1c403080bb01be 0x226032830d001e)))) (q (q (q (w 0x12c196804500f9 0x67c009800f0112 0x2ee0328071065e 0x230c4008b7f0101) (w 0x32cc2b240df969a 0x13e409683991212 0x34742648927115a 0x42426a88bf1826)) (q (w 0x2d3406f89d10802 0x2ec193824d04b2 0x21ec0a8801d065e 0x1c400788011186) (w 0x114205dc08900ca 0x4b426a84fd06aa 0x249c0aa81bf01ce 0x7468e833b03ea))) (q (q (w 0x20240308109100a 0xb9404040df834a 0x93412c8b4d01be 0x32041868071064e) (w 0x1f2040c1a51012 0x12c196804505ea 0x67c05d80810097 0x194038800f0026)) (q (w 0x13fc54a407d8112 0x176c109842108a2 0x9642d48bd50b56 0x1f4144808900ca) (w 0x67c03280890096 0x12e038800f0026 0x16ac2ab82bb04a5 0x1960b282130bb6)))))))) (q (q (q (q (q (q (q (w 0x339446381a51019 0xafc5a6861900ca 0xd041868323059a 0x1c4007819f0512) (w 0x196009804b05e2 0xcec0968155037d 0x69464080b902ca 0x4b4456407d969a)) (q (w 0xcec1f0847902ca 0x1f4400887b02a2 0x1c45a6830d00c2 0x2060d2880880fb) (w 0xb3415f861900f9 0x67c1a0807d8646 0x4c02582f1001e 0x204461408980ca))) (q (q (w 0x12c178807c8103 0x1f600780650026 0x201205dc3fd0179 0x3fc0ac80bd8592) (w 0x1c8451485950176 0x203419e83390042 0x20403086190172 0x1fc4640801d00ca)) (q (w 0x12c17881a51006 0x3c0388b4d0026 0x3fc05e82a281bf 0x1c8451485950176) (w 0x203419e83390042 0x320404080610172 0x2d340d288030fe2 0x1dfc11983528173)))) (q (q (q (w 0x63c02385330296 0xcfc09781490532 0x174416182cf0172 0x194040806101be) (w 0x1fc4640801d00e2 0xbc400781a51006 0x2e60cf80130096 0xc743b283db0491)) (q (w 0x2e412084030aae 0x204137804b00fa 0x224038800f00ca 0x142c28d890880fb) (w 0xc74045876504c6 0x38430c85570736 0xc8c12081310806 0x22e00982f1033e))) (q (q (w 0xdb44c680a304d5 0x22c5a68317066e 0x22f4400887b02a2 0x9bc025806100fa) (w 0x1c400780650102 0x41a007c089003a 0x7b40f98669069a 0x9a4135822b044a)) (q (w 0x244025c337131a 0x209c45e887b0f7e 0x7413782ad00c2 0x67c17883210682) (w 0x4c038800f0a6a 0x1ec402587b880cb 0xab403081ab0f82 0x9bc00e80650c0a))))) (q (q (q (q (w 0x3c29a83210682 0x67c00982f100e2 0x213c02080088097 0x2c00840418246) (w 0x3c29a80130242 0x48c021406580e2 0x1f61bf84588087 0x1e3c02180650282)) (q (w 0x3c29a8013033e 0xbd40a1408980e2 0x4c0cf807d009a 0x67c0a08065001e) (w 0x622026c01300ca 0xc940448255140a 0x14d40cf804b0082 0x4c0268071001e))) (q (q (w 0x297c6b788be80fb 0x13c2e9831d0f0e 0x6ac3e1408b9186 0xc743c38a5f1ade) (w 0x174c171808b02f2 0x2e640118089009e 0x180c09180050086 0xc9403e834105f2)) (q (w 0x14d4025804d0082 0x1c40078013033e 0x22c51785448117 0xbe4301804f0ba6) (w 0x8c03e834105c6 0x10402183251732 0x22402680050246 0x3c29a8013033e)))) (q (q (q (w 0xd4a002c04b00e2 0xbd452f86db010e 0x22011c1230682 0x8c192832f195a) (w 0x1407e804b033e 0x1c400785350026 0x28ba011c61f0c02 0x15140118065128e)) (q (w 0x2cb2011c071001e 0xa1c14089e70356 0x2400680108083 0x12c02080228013) (w 0x17a006c071001e 0x465ea8353005a 0x1fc22c857b1775 0xd0417a806719a6))) (q (q (w 0x442ab8253061a 0x3f418e87930816 0x3dc0cf8041054a 0x3c29a8013000a) (w 0x187c300804b00e2 0xd02006c00d0ba6 0x3dc00682e30596 0x12c020819f000a)) (q (w 0x4c038800f0a6a 0xd0417a8008801b 0x14d40cf832901a6 0x6ac3e640118082) (w 0xc9400440239192 0x180c17c8cf70682 0x1040088023001a 0x1407b804b033e)))))) (q (q (q (q (q (w 0x1c400785350026 0x4c0918064800b 0xd5421b83f08013 0x74002800908b2) (w 0x21ea002c071001e 0x2822004c8c100d6 0x9bc1e482ab06aa 0x3606380cd011a)) (q (w 0x98c0ed824504a5 0x17745d382d10496 0x3c1f18810801f 0x1e1c17582e7035a) (w 0xc7426389930eca 0x522007c4650676 0xac093401181ee 0x140628011028e))) (q (q (w 0x33c417a8285008a 0x61c0cf83250642 0xd0405f86e88023 0x67c0418cf105e2) (w 0x50a009c0110de6 0x3ec6c28181024e 0x140cf8d8519e2 0x1d8a011c0110de6)) (q (w 0xae064817b00d2 0x171408d8ceb02c9 0x1744171886b1102 0x1cac362890d033a) (w 0xac1e6827b0e66 0x4c0cf8deb091e 0xbe4472846505c6 0x33c413f800500a6)))) (q (q (q (w 0x44379802305e2 0x176c65a88e08057 0xac07e813d019a 0x2394678846504fe) (w 0x67c01182f905e2 0x44379800500a6 0x2d40e040238026 0xbe417889db02ca)) (q (w 0x52c247886b05c6 0x22cc08d81431bd6 0x22040b480eb01ca 0x4c01180f71bd6) (w 0x14029819f0022 0x6a43f3401190d6 0x6ac3e240118022 0x25ea008c5950022))) (q (q (w 0x4b42ba401385f2 0x7405181931166 0x23841ed88810022 0x2202011c2f912f6) (w 0x1c841b4842b1c1e 0xcf421183750752 0x4446687850f1a 0x138407388b30252)) (q (w 0x10fc3ad88e70046 0xbe430c85d10c02 0xdcc5e284f08047 0x1d8c00588068057) (w 0x2b5c08181211516 0x14cc1fe84550083 0xcf433188810532 0xbe430c85d10046))))) (q (q (q (q (w 0x1d8a011c86b0022 0x115456b81210016 0xa242538cc08017 0xca41a080d1003a) (w 0x27c429988e70ba2 0x24bc0d9800b07fa 0xa6419d89eb066e 0x8d2021c86b1102)) (q (w 0x88433486a31af6 0x2cc02b83130686 0x45c08880f507c2 0xa646aa876d02a2) (w 0x35ec03d867e808b 0xcac06188e1003a 0x33c447385d70476 0xbc44f885330b7a))) (q (q (w 0x10c1fe82e305ea 0xa6402288070016 0x44466882f1102 0x1994362892f10d6) (w 0x27ac01188e5066e 0x2e19c8a290676 0xd9a021c01105a5 0xc7439384d109f6)) (q (w 0x4b40208460808b 0x10c23a80451166 0x2334417833d0cc6 0x8c472886b0022) (w 0x72005c8810016 0x10608d80238126 0x44435800b1146 0x26c1a784e48017)))) (q (q (q (w 0x21ac00883948087 0x2e00e800b0fce 0x1e0a022c15d06e5 0x1114160404b841a) (w 0x129c400404d8226 0x2e00588c080af 0x14b202fc90f1159 0x1a6c14e809902be)) (q (w 0x33ac17082eb03fa 0x19619b86c50532 0x2282033c82d0f71 0xddc38740698236) (w 0x198c06e87f10efe 0x1c842038b750e26 0x71c136406b867a 0x1dfc66140718392))) (q (q (w 0x1f623282d280f7 0x99203fc11b019d 0x1341b540838572 0x136c117873a809b) (w 0x22608d8092810f 0x22ca045c1611471 0x5c431408d8042 0x219c40a885d0fee)) (q (w 0x2a941b3401790ca 0x13ec43e888710ba 0x24643d833d12ba 0x50c01e80e9024d) (w 0xcd435d403d8292 0xac406a8099853e 0x2ce2ab81088137 0xcf449787010715))))))) (q (q (q (q (q (q (w 0x13ec1b540b5866e 0xdcc04f872705ae 0x2161598085063a 0x125c54d83a50611) (w 0x5dc16e40b982ee 0x2d61ee80b48177 0x2a94130846f0329 0x45c0cd40bd89f6)) (q (w 0x30e2308052817f 0x19a2062c30305c1 0x31e0b1834d115e 0x326114855f0a85) (w 0x33611482470a85 0x30a02bc49b00ad 0x992067c1030236 0x1132068c4ed09d6))) (q (q (w 0x34e1ad81e70906 0x29d456f8571039d 0x540bb851b12ca 0x27c05f40158a3e) (w 0x57c0ad830a813f 0x376516841c817f 0xd6c08d836b0895 0x27c117804f00a6)) (q (w 0x1c4c06b84fb023a 0xcf41c887270cc6 0x21fc42e8881063a 0xd4a06bc87d1032) (w 0xb145f1874b1546 0xee501803a81bf 0xd7a072c36b05a5 0x353441f40e98712)))) (q (q (q (w 0x3ae0e481cd105e 0x32f404284fb0099 0x219c42e881501b6 0xcf4380831d0e4e) (w 0x2161c78976809b 0x290c01b8435097d 0x36e081858b08aa 0x36c39e81bb006d)) (q (w 0x21419e8663006f 0x3b642a8052810b 0x21619e8663010a 0x293c07ac99710e5) (w 0x21743fb89ab1992 0x198c04288710006 0x3de18e833d0f26 0x13a07cc1b909e9))) (q (q (w 0x10402940fb81ee 0x7207dc0fb0083 0x218c42e886b0002 0x3dc00380fb0003) (w 0xd9451540f789de 0x3ee011810308b2 0x29543dc40f781ee 0x1db452a8a4e81fb)) (q (w 0xcf43fb866301ff 0x14a083c00310ba 0x3de00e80f70112 0x2dc3fb8151011d) (w 0x7407b810990ba 0x293c02880f481ef 0x1e4c390866500a3 0xc7419e8337095a))))) (q (q (q (q (w 0x217400187f710c6 0x53401b4085810a 0x3dc19e866301da 0x2140038001010a) (w 0x1264021400189de 0x2cc1324037825a 0xf0c0ab85d10446 0x4cc18b817700fe)) (q (w 0x1a144c9896b02a2 0x21743fb80a30eda 0x10c02c88728087 0xdc0298089015e) (w 0xde00080f7003a 0x41c02080fb0001 0x102000c001006e 0x282c0eb4037809e))) (q (q (w 0xaa027c0370087 0x186417c897302c6 0x11541fe85bb0ba2 0x16608183390eee) (w 0x21619e86631c5d 0x46c029829900b1 0xf4a02cc04f0046 0x115452f814501c6)) (q (w 0x1f645d782f919d2 0x40c08d810b00a6 0x16602780590046 0x56c411801900c9) (w 0x13444a282e11aee 0xcf433182b306e6 0x6614c83390cbe 0x11bc2ea84cf0665)))) (q (q (q (w 0x1bbc3a8826106c6 0x28c047826705ae 0x22bc4568aa5003a 0x45c04288b91046) (w 0x427780190236 0x13c18e87870e4e 0xa2c183401980b2 0x27c08e8091008a)) (q (w 0x21ec43c8aa509f6 0x6443e8819110e 0xcf4393866300b2 0xada00cc001063a) (w 0xf3465e83dd0a3e 0x6600c8042808b 0x13e14c8b7113e1 0x74051876d00ad))) (q (q (w 0x46c029804f1192 0x192027c87b0206 0x13c1b9894502b6 0xce43318777013e) (w 0x231c43d8827067a 0x13e00c800109de 0x7b41228a9304f9 0xe5c21889ef127e)) (q (w 0x57c37b86b3035e 0x23c13382d7069a 0x15e00e80a300e2 0xcdc05a8727131a) (w 0x12042778299063a 0x16608b81110236 0x2f34136850b0149 0x8bc1e68a2d00b6)))))) (q (q (q (q (q (w 0x21f405e85d30fd6 0x159c22c40659032 0x28c04780651112 0x1e1c4c687b9003a) (w 0xc7419b80b50e4e 0x221c08181170222 0x13c08d805300b2 0x10545dd404f8032)) (q (w 0x8a02cc45508b2 0x118400c404f809e 0x40c08d8053009e 0x2f4422a404f8046) (w 0x1f8414c82f90c32 0xa6402b406590f6 0xc74393848109de 0x198c04f8337131a))) (q (q (w 0x15e02980b5067a 0x116400e8a2d14f5 0x15c3ec82f912f6 0x444085805300ca) (w 0x6400081030236 0xce43bb833d0e02 0x62027c023009e 0x3222027c04f019e)) (q (w 0x15e43d88c9014e 0x74051804f0565 0x1db425287f6809f 0x198c02c801d0146) (w 0x14a02cc103067a 0x217400c80590a4e 0x4432831d0e4e 0x66011804f10e2)))) (q (q (q (w 0x219400c80450839 0x1862000c04f0002 0x25ec05040198552 0x8bc628404585f2) (w 0x2854116893b00ee 0x31a4018404f8676 0x4400440318a42 0x136401f4009927e)) (q (w 0xce43bb8269127e 0xd0201fc337131a 0x166137825f03f2 0xfc26c82b90b71) (w 0xb5c39d8059127e 0x2c403481f303da 0x1ddc4c6866505c6 0xbec0c6815b0cbe))) (q (q (w 0xa640a98339066e 0x18408d819f09de 0xfe000800500a6 0x186414d85d10a65) (w 0x11041ae82f902ce 0x17465a87411282 0x54c19e8701185e 0x21ec1ed81a50b06)) (q (w 0xfc40c88830146 0x1402980610236 0x1174077405d8002 0x21ec516859d02ba) (w 0x54c43e88190146 0x18408d803f00ba 0x74000800500a6 0xffc59e863080bb))))) (q (q (q (q (w 0x220c5ec87b904d6 0x354c52a877e80cb 0x1d94380898d00ca 0x54c18e833d066e) (w 0x46c0cf803f0146 0x4002805300c2 0xc6a01fc01d00ba 0xb5c11282210e76)) (q (w 0x189c054830502b6 0xce43bb829907c2 0x7cc0e383370cca 0x3cc0c682a680bb) (w 0x7402cc05900ba 0x263433282e300d2 0xce419b82fb0cbe 0x14029811b033e))) (q (q (w 0xde202ec0610532 0x17c6b58d8914ca 0x2032c19f02c6 0x1b202ec4ef00ba) (w 0x6ac3dc806d8512 0x17443d8c81007e 0x4c4a040858002 0x2142ce88788027)) (q (w 0x4c02980610236 0xfc02e887b0b06 0x162042c001000a 0xcdc332898d033e) (w 0xa6408d82fb05c6 0x14c19c865f00d2 0x1fe202cc061000a 0x95c3ec81a1093a)))) (q (q (q (w 0x22241ae806a8113 0xdc44b1857f16a2 0x67c277859d04f2 0x101c43e80610236) (w 0xfc042808910f2 0x4002805300ba 0x4600888c0807f 0xdf41a684691025)) (q (w 0x81c13981f3068a 0x2c413489ef1006 0x46c0c6815102be 0x19944c683390cbe) (w 0x8b40028053066e 0x2c4457808c80bb 0x6340b180ad1b1e 0x1ae00280530236))) (q (q (w 0xd041a282e31025 0x9bc13b827303e6 0x244f788af0652 0x58c0af80ad00d6) (w 0xce432f819f031a 0x140298337131a 0x96a042c01100c2 0x309c1c684eb08ba)) (q (w 0xff402b8c8906ae 0x1c2c24a81e902ea 0xd3416b83890e76 0x2c44f781f3009e) (w 0x52c0c6815f02b6 0xcf438980110236 0xcec50a8337131a 0x330c240800500a6))))))))) (q (q (q (q (q (q (q (q (w 0x14c19e86630236 0x1740404057800a 0x15c040ccc3094e 0x7401f811b09de) (w 0x14c19e86630022 0x15e0008061000a 0x198c08d806b1985 0x1ae0028053067a)) (q (w 0x330c042c0850efd 0x46c19e866300ae 0x4002805300c2 0xc0c1364057803a) (w 0xd4c4e781eb05c2 0x46c0c68a9b0732 0xcdc4c683390cbe 0x46c661800500a6))) (q (q (w 0xcf43318177003a 0x19da046c00500a6 0x11b418c8217070a 0xff413c8c2706aa) (w 0xb7c14682e30546 0xd4c4e781eb05c2 0x197c046847b0416 0x67c19e83390e26)) (q (w 0x1402980610236 0x15c00080bb02ee 0x325c10c408d807e 0x30bc3a0838906aa) (w 0x58c056805f049e 0x1c04661801d031a 0x18408d833d0cc6 0x74000800500a6)))) (q (q (q (w 0x23401f805702ee 0xd5409c835280af 0x12540ba82311432 0x13c16b83890e16) (w 0x27bc13781eb03e6 0x57c0ad80b10012 0x46c277814b031a 0x263419e87130022)) (q (w 0x12040028053066e 0xfc00e811b1986 0x14c19e866300ae 0x13e0008061000a) (w 0x1cec13e81e90199 0x7cc1a682d70d66 0x244f781ab040e 0x46c0c6805f0162))) (q (q (w 0x285419b898d0022 0x330c00280530676 0x13bc19e8663009e 0x1402980610236) (w 0x15c2c2803f0002 0x5dc0184009803a 0x2ec5f183528023 0x15c453a403182ee)) (q (w 0x67c3bf8065005a 0x105c291817f1986 0x44018833d0cc6 0x46c00e800902ee) (w 0x4002805300c2 0x3022004c057007e 0x32d43c789410a4a 0x21ec2c18c81000a))))) (q (q (q (q (w 0x252016c0010012 0x3c613860707fa 0x21f408d88871282 0xcf4389887b1032) (w 0x98a007c00500a6 0x185c1a0850b04de 0x1744186800f05f2 0x67c2ac842304a6)) (q (w 0x2443d8583007e 0x18418e87930eca 0x28b4408400f8002 0x143c6c282f9110e) (w 0x22244ab80e10de6 0x14c441802d001e 0x6ac3dc803f000a 0x220443d8c810b06))) (q (q (w 0x330a007c0010012 0x16041ab835d0116 0x1c9c3318713184e 0x21e418e833d05fa) (w 0x46c007801300da 0x21f4002805300c2 0x1ee42c18c811032 0x24000887b0356)) (q (w 0xb4441400f803a 0x117465a402d8012 0x14b4380815d01e2 0x28c516811b067a) (w 0x184441802d10f2 0x206443e800500a6 0x74000800910f6 0xf3c21481b6805b)))) (q (q (q (w 0xd4c17e816102ba 0x221c0fd81011022 0x1a2c0188879002a 0x3c01680130512) (w 0xfc030800500a6 0x6ac3dc881910fa 0x24000887b0b06 0x74c02e898a8013)) (q (w 0x14c08d83ef093a 0x2452a801d000a 0x1ea007c00100c2 0x198c007806b0962) (w 0x18408d801d067a 0x24000800500a6 0xc2411b80b8801f 0x1c05d849b008a))) (q (q (w 0x5624e80068027 0x4c00a8a55151d 0x4002800f000e 0x28aa007c009007e) (w 0x2f02016c49b1782 0xb403d8b510962 0x46c00e833d0cc6 0x4002805300c2)) (q (w 0xc2016c009001e 0x3c01680070022 0x2222007c009007e 0x1fe424d81711446) (w 0x27e462b4011893a 0x330c0088879005b 0x46c0cf801d0146 0xc743c9800f1102)))))) (q (q (q (q (q (w 0x2419e87010cc6 0x4030800500a6 0x1f62008c00f1106 0x4400980150e2a) (w 0x2401f8001000a 0x28c0164011801e 0x1c0400e888110f2 0x440448007067a)) (q (w 0x67c01f8009001e 0x353443940018002 0x2ae4435886d142e 0x232c1c088de800f) (w 0x165c63a81c703ea 0x197c11680070532 0x1e19b898d0672 0x28c3b684a70fed))) (q (q (w 0x304c54984568013 0x2414c859718ea 0x198c18e8727045a 0x263419c865f067a) (w 0x40058007066e 0x1640fa80688013 0x3e002805300c2 0xa4c18f82210db1)) (q (w 0x90c04e809701aa 0x5bc2688af10ac6 0x218c505806303fe 0x8b44348815002e) (w 0x197c00783370cca 0x31d2008c0010672 0xa642cb8af113b2 0x187c00780090022)))) (q (q (q (w 0x197c4c68665000e 0x8b40008339066e 0x13402940078016 0x74432800701ce) (w 0x237a004c00109c2 0x2352008c8cb0042 0xb8417f834501a2 0x2b240fa827704e6)) (q (w 0x4e0af80eb0022 0x305c364846705dd 0xcd4169807d0096 0x20cc461838711da) (w 0x1e4c005822d0026 0x263419c865f063a 0x56c08d83370cca 0x198c489809d15a2))) (q (q (w 0xd12009c01d067a 0x30a400ac27704e6 0x200c56481f505c2 0x27400984a7100a) (w 0x2b444898a8b02be 0x14c00580090236 0x198c00e800701ce 0x263419c865f067a)) (q (w 0x2600084e1066e 0x2c4009c01111b1 0xb7a00bc22d09ba 0x2b240fa826f1a42) (w 0x72c1868013005b 0x5c0c6802f0ac6 0xcdc4c683390cbe 0x204009c061033e))))) (q (q (q (q (w 0x198c00480610236 0x13840738053067a 0x74003800b0002 0xbc04d85628013) (w 0x218c40a806309a2 0x74003800b1416 0x22bc01040178012 0x58c0568d8f1046)) (q (w 0x13a427384f88043 0xce45148011002a 0x46116848b0396 0x25c008802b1169) (w 0x664029811705b2 0x845688373005e 0x52008c33d0cc6 0x13744578c75013a))) (q (q (w 0x57c0568ac903ea 0x197c116891502c6 0x8619b898d0672 0x10bc274820f0689) (w 0x91418f816f076e 0x122c36c878107fa 0x25c19a84090546 0xa3414782d905aa)) (q (w 0x66408881170396 0x841b9802f0ac6 0x198c39080110c3e 0x5c18e833d0f0e) (w 0x2c116800109c2 0x46004801d000e 0x694644855b063d 0x1b6445f88d903d2)))) (q (q (q (w 0x187c19a802d0e72 0xc3432f898d142a 0x14b40e5828f052e 0xce419b833b0026) (w 0x21408d802f0ac6 0x67c002805300c2 0x7400380090022 0x103a003c00b0002)) (q (w 0x262de85b9085a 0x1bdc1cb8beb06bd 0x45c038826705ae 0xcf438081030322) (w 0x14e40af8337131a 0x24c08d80530902 0x74047801d000e 0xd0419484008023))) (q (q (w 0xb8c0de84a104de 0x1ef40c889730446 0x4d41708c7517de 0x2454056877f13b2) (w 0xce432f801d02c6 0x41628337131a 0x44009c08f0532 0x24ca008c01d000e)) (q (w 0x24a00ac303002a 0x30446bb4017819e 0x31c26d82e709f2 0x89413b873b05b6) (w 0x137425082d70606 0x197c0c8811712e6 0x276448a83391452 0x860b188230002))))))) (q (q (q (q (q (q (w 0xacc170809d0029 0x2b44ec88af0042 0x197c0b1815f122a 0x419b898d0672) (w 0x860e68086802b 0x4400b8015011d 0x4600e80070a72 0x12841378b110579)) (q (w 0x32c0a881911002 0x22fc46181350f7e 0x9c0818bef05c6 0x14c14c82050216) (w 0x197c00e8c1300d2 0x4404780010672 0x5c00a4011803a 0x1c008808f0a72))) (q (q (w 0x1c9c5494007803a 0x24a008c86d063a 0x282c037805300fe 0x1c0088864802b) (w 0x3e0b6800e800f 0x236446e84651969 0x33840c1800c8023 0x12543c7803d008e)) (q (w 0xbe41ed8c2f0712 0x23641e889c90f86 0xc743b281ab033e 0x4002833d0e02) (w 0x1372006c18d0296 0x4200bc1f5018a 0x40028053001a 0x14c08d818d002e)))) (q (q (q (w 0xce432f801d00c2 0x54a006c007000a 0x7400680118236 0x1c030800500a6) (w 0x46c0c68016801b 0x54c013c00500a6 0x22fc19c865f003a 0x14c08d8001001a)) (q (w 0x360038061000a 0x63448a80170039 0x3403080530236 0x1c00283390cbe) (w 0x4400e400d8002 0x1840028053001a 0x129c46f4007800e 0x7d446589c90702))) (q (q (w 0x58c63a81c713b2 0x197c11685970532 0x419b898d0672 0x33c26e88b0801b) (w 0x58c049802b8322 0x23c000822d001a 0x28c4f7402d803a 0x41408f4031803a)) (q (w 0xb5c049819501ca 0x2054433815f02b6 0x7fc1d3831d0e4e 0x23c000822d10d2) (w 0x1dc4c6803103ee 0x741168ab9066e 0xc6000802d10d2 0xc4421882b50505))))) (q (q (q (q (w 0x144c4f78271017e 0x21a400e87b7149e 0x263418e879310ce 0xa7c218403d866e) (w 0x1aec13e81d9062a 0xd3411081ef0d66 0x64408c851313de 0x56c0af881510d2)) (q (w 0xcdc4c6806f00a6 0x1fdc00084a710e6 0x2ac4a28a0b02a2 0x198c2538873007a) (w 0x54450587f7067a 0xb400e80010b0a 0x2640cc403d8062 0xdcc33180d50562))) (q (q (w 0xf419e802f0ac6 0x7401688150062 0xb4a016c0070016 0xae4299840f0856) (w 0x2fbc112820d03b6 0x13640fa84dd0942 0x1cec385800909ce 0x64403882d70442)) (q (w 0x57c0b18299022e 0xce43bb865f02b6 0x8c08d8337131a 0x74047801d0a72) (w 0xb9c28e4009805a 0x28a416d820903b6 0x8943a483390cbe 0xd0c11080210606)))) (q (q (q (w 0x208c45888af0056 0x58c0af80cf13b2 0x40eb81170222 0x8c00e85390b0a) (w 0x26003802d0012 0x155c00f80e90a95 0x7e05e882b05ae 0x37c029823901c9)) (q (w 0x24c133801f10e2 0x219c0af8a0b0146 0x21cc18e8727102a 0x1c0433182c50076) (w 0x74047801d067a 0x7c00a801c803f 0xb400080070012 0x3400e400983ae))) (q (q (w 0x20a006c8650016 0x8342a686690aae 0x88c180822517de 0xc3c3c9865f0942) (w 0xc7419c80a30686 0xec1028c131192 0x209c45e815f003a 0xa6400082c5117e)) (q (w 0x1c004800d10ca 0xa2437982bc802b 0x20043df82e30366 0xc3418b8d3717de) (w 0x10cc09b86630cbe 0x304c464833d0672 0x3400a801d0076 0x219400382c50532)))))) (q (q (q (q (q (w 0x8a006c0010012 0x24432805f019e 0x72004c1d7001a 0x322006c009001e) (w 0x1acc39d827d03d2 0x129c1a682d711be 0x272448a81ed03e6 0x9c058826913de)) (q (w 0x184029811b031a 0x263419c865f045a 0x1419d8a15066e 0xcf43318cc30002) (w 0x1c2c2800b003a 0x18400280530236 0x2e00680090356 0x186c092852b0229))) (q (q (w 0x3e14482f90032 0x1d2438584130665 0xd741ab834d05ae 0xbf4224815b02c6) (w 0x1f0c00788dd08ca 0x1c4c32f802707a2 0xcf419c80b10f0e 0x14c08d8585063a)) (q (w 0x740d58061000a 0x1c006800b0002 0x14a003c009031a 0x2e03080050022) (w 0x1e004801d000e 0x18400e816d004d 0x40048007117e 0x2e005801c800f)))) (q (q (q (w 0x6a003c009000e 0x37443d40098696 0xabc1a8400d800e 0xb7c04e8097001f) (w 0x461b982b305c2 0x255c07086f3186d 0x17440d840159112 0xa346c28015029e)) (q (w 0x138468f82e105c6 0x419c865f1102 0x14029811b1106 0x1ee42c18c8110ba) (w 0x1c43d800d0356 0x442e887f138a 0xd8410d4015800e 0x144414d82910012))) (q (q (w 0x7d42c682e107f6 0x217443f881910fa 0xce4514865f1102 0x14c08d8015003a) (w 0x2174441800d000a 0x21e2004c001000e 0x46c02980e701ae 0x443d84e110ba)) (q (w 0x21fc0fa8011000e 0x1c19c865f10ba 0x3c16f400d8002 0x36006801c801f) (w 0x83c359856904f9 0x13742508227030a 0x21fc40c858d0146 0xce4514888110f6))))) (q (q (q (q (w 0x400680090b0a 0x8c00e800710ba 0x142c2c6840a801b 0xca461b8c3d1872) (w 0xb8c6c283410642 0x7d417082df051a 0x46c3dc801d0512 0x1402981ab1902)) (q (w 0x28a4004800d033e 0x21fc27083390cbe 0x1c43d885d0002 0x27400782e08013) (w 0x2b2a006c05503ea 0x21e402d823d058e 0x64406784dd0942 0x206408b801d03ae))) (q (q (w 0x1c42e800110fe 0x72007c0090a72 0xdcc159865f001a 0x2174000887f0672) (w 0x1ada006c00f000e 0x1284150823d04ee 0x54c0c680d909ba 0x7d417082df055e)) (q (w 0x46c43f881910fa 0x3442e800500a6 0x1c19c865f1106 0xbca007c01d0002) (w 0xd0418689570092 0xb7c14682e31b0a 0x1e4c32f8a2905c2 0x740fa831d0672)))) (q (q (q (w 0x46c3dc800f0512 0x1402981ab1902 0x443f800d033e 0x24003887b10ba) (w 0x8f41108aca801b 0x64426e84a100b6 0x294c007c111022e 0x2429c887f1032)) (q (w 0x2174000833d0cc6 0x46011801d000e 0x1402986051bc5 0x220c19e87010022) (w 0x1c43d800110fe 0x74007808e802b 0x174c57a8886801f 0xc842ab8265186e))) (q (q (w 0x36141a08c8b061a 0x1e4c32f82df05c6 0x7d4444831d0672 0x1ee400e803b0512) (w 0x14c0d58c810236 0x54008819f000a 0x21fc004800d058a 0x1c43d885d0002)) (q (w 0x206429c800e800f 0x8c42e800110fe 0xdec61f8e028013 0x290c65183f70706) (w 0x14c52a803509a6 0x1c08d84c10b16 0x3fc3fb400d8206 0x24003800d0006)))))))) (q (q (q (q (w 0x24009801c801f 0x4619e8663001e 0x218c3fb80510959 0x199400780110006) (w 0xcdc3c986630e42 0x24003831d067a 0x40c03f80c2801f 0x4e08d80748023)) (q (w 0x8c00780110086 0x1f641ca801c801f 0x3c003825710ba 0x1e44060871c8023) (w 0x4401182570982 0xdca008c007001e 0x1c06d80f90efe 0x4400082c50e22))) (q (q (w 0x560208009001e 0x1fdc439831700f1 0x5400188631416 0xb1438880070012) (w 0xe00780110002 0xe0018011006d 0xe00180110085 0x21fc441802501f9)) (q (w 0xcf43808053000e 0x2012004c001000a 0x14b40a88027093a 0x14c08d80070146) (w 0xcdc362800900c2 0x74004c001000a 0x1274547400f8006 0x1c007825704ea)))) (q (q (w 0x21e2007c003033e 0x1b1448a80d3004e 0xcf419b852d0e26 0x4007801d0146) (w 0x18400280530236 0xe43dc40038006 0x34049400f90fe 0x740038109003a)) (q (w 0x1a004c01d0012 0x32fc0cc400d893a 0x7404980a30982 0xcf4331800904ae) (w 0x8c00d000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,231),(1,235),(2,1761313),(3,224),(4,1966299),(5,270362),(6,1794205),(7,69518547799088996437909551),(8,1794080),(9,119854418288663),(11,767553956373754371656273543182),(14,46),(25,14631010326),(26,123709487841437),(41,1753174),(48,442401),(51,1288108662157738006),(57,1013428124397043857),(91,15100780598),(105,103366958016205375263653902),(134,7181393946),(218,132506251927705),(220,15100780689),(270,64382679312768550460063878),(299,132506252435609),(314,132506251952273),(345,2147663886),(411,432),(414,428),(441,2147696662),(457,1053921485359677466),(503,213014),(574,50031738748942),(603,9664151567),(608,123705259122711),(634,981863887563653142),(671,79170675933210),(703,139104395993248),(709,123705863102487),(817,3514655),(866,3547447),(880,8855491083464960860214),(905,3514711),(959,14631010331),(1162,126458467762203),(1201,132506252288160),(1319,9664118799),(1351,85772108693537),(1486,959354691829022856),(1581,9298172442926768193692),(1762,981868291314892833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2209581 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x440cf8275151d 0x1c0048257001a 0x360dc80068013 0x2dc08d803500a5) (w 0x19a008c0070376 0x24006801109ea 0x72008c33d0cc6 0x14c0008883001e)) (q (w 0x5c48a400f800a 0x1b1400e83ef0146 0x46c006800f066e 0x2dc008800500a6) (w 0x360008009000e 0xdcc08d807300a5 0x24006877f000e 0x21ac0868862801f))) (q (q (w 0x343bf8003001e 0xe4c009400f8012 0x343bf800306e6 0x218a008c00f0012) (w 0x3c00880138dc2 0x3e00680090006 0x46003858b06e5 0x1c00781c30026)) (q (w 0x24006877f0006 0x14c08d80328007 0x1840028009001a 0x6ec13a40038006) (w 0xacc27a84b6801b 0x6340698914801f 0x37141f7800500a6 0x3419e8713001e)))) (q (q (w 0x405b81b50982 0x60018009000e 0x160018275000d 0x2e7410e802908a5) (w 0x258c2bf8c5b086a 0x14fc08184c100a6 0xc000877f06e6 0xe00280070012)) (q (w 0x21744318a4f08f9 0x240028003001b 0x24000877f0016 0x70c008800c8007) (w 0x43bf8003033e 0x70012 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h39 h55 h59 h61 h95 h96 h97 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2209581 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3952,(R u1 Z9 1),(R u1 Z9 1)⟩,Z953,Z2067,Z3071⟩,⟨⟨Z282,(R Z4060 u93 93),Z282,Z282⟩,(R u96 Z1223 96),Z2276,Z3458⟩,⟨(R Z510 u66 66),Z1455,(R (R Z2641 u119 119) u123 123),Z3686⟩,⟨Z714,(R u98 Z1837 98),(R Z2804 u114 114),Z3848⟩⟩,⟨⟨⟨Z113,Z3996,Z113,Z113⟩,(R u82 Z1012 82),Z2106,Z3188⟩,⟨⟨(R u39 Z319 39),Z4118,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1260,(R u110 Z2362 110),Z3521⟩,⟨Z542,(R u96 Z1538 96),Z2679,Z3739⟩,⟨(R u15 Z778 15),(R (R Z1901 u97 97) u103 103),Z2898,Z3883⟩⟩,⟨⟨⟨Z175,Z4016,Z175,Z175⟩,(R u18 Z1082 18),Z2172,(R u63 Z3266 63)⟩,⟨⟨Z395,Z4136,Z395,Z395⟩,(R u82 Z1322 82),(R u110 Z2381 110),Z3577⟩,⟨(R Z613 u108 108),(R (R u96 Z1658 96) u128 128),(R (R Z2721 u55 55) u61 61),Z3787⟩,⟨(R u96 Z822 96),(R u39 Z1965 39),Z2947,Z3910⟩⟩,⟨⟨⟨Z218,(R Z4039 u91 91),Z218,Z218⟩,Z1132,Z2227,Z3335⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3632⟩,⟨(R u15 Z633 15),Z1766,Z2763,Z3817⟩,⟨(R u82 Z903 82),Z2025,Z2989,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),Z2077,Z3087⟩,⟨⟨(R Z296 u66 66),(R Z4064 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1228 96),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3464⟩,⟨(R u15 Z517 15),(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3704⟩,⟨Z718,Z1852,Z2872,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z2117,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4122,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,(R Z1286 u93 93),(R u110 Z2367 110),Z3538⟩,⟨Z565,(R u96 Z1542 96),Z2683,Z3759⟩,⟨(R u15 Z784 15),(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128),Z3890⟩⟩,⟨⟨⟨Z186,(R Z4023 u87 87),Z186,Z186⟩,(R u18 Z1094 18),(R (R Z2193 u47 47) u59 59),(R u63 Z3272 63)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,(R u82 Z1329 82),(R (R Z2457 u46 46) u47 47),Z3586⟩,⟨(R Z617 u108 108),(R u34 (R u1 Z1669 1) 34),Z2736,Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4044 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),Z2231,Z3343⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1402,(R u34 (R u18 Z2557 18) 34),Z3639⟩,⟨Z651,Z1792,Z2778,Z3828⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2052,Z2994,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3981 u87 87),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),Z2088,(R Z3096 u59 59)⟩,⟨⟨(R u15 Z308 15),Z4093,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1239,(R u110 Z2311 110),Z3489⟩,⟨(R u15 Z524 15),Z1507,Z2654,Z3721⟩,⟨(R u15 Z735 15),(R u39 Z1866 39),Z2877,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,(R u34 Z2132 34),(R (R Z3202 u46 46) u61 61)⟩,⟨⟨Z374,Z4127,Z374,Z374⟩,(R u18 Z1293 18),(R u110 Z2371 110),Z3543⟩,⟨Z587,(R u96 (R u95 Z1634 95) 96),Z2693,Z3763⟩,⟨Z814,(R u98 Z1937 98),Z2912,Z3898⟩⟩,⟨⟨⟨Z194,(R Z4028 u87 87),Z194,Z194⟩,(R u82 Z1109 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3319⟩,⟨⟨(R u1 Z414 1),Z4147,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1337,(R u110 Z2476 110),Z3594⟩,⟨(R u15 Z621 15),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3800⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2014 39),Z2965,Z3920⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4048 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1185,Z2236,Z3380⟩,⟨⟨Z460,Z4166,Z460,Z460⟩,(R u96 Z1432 96),Z2597,Z3661⟩,⟨Z674,(R u34 Z1801 34),Z2783,Z3832⟩,⟨Z926,Z2056,Z3001,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3985 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),Z2094,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4101,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1248,(R u110 Z2357 110),Z3496⟩,⟨(R u15 Z530 15),Z1519,Z2670,Z3733⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1886,(R Z2882 u55 55),Z3879⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,(R (R Z1070 u87 87) u93 93),(R u98 Z2152 98),(R u110 Z3223 110)⟩,⟨⟨Z382,Z4131,Z382,Z382⟩,(R u18 Z1303 18),(R u110 Z2377 110),Z3559⟩,⟨Z594,(R u96 (R u95 Z1640 95) 96),Z2700,Z3773⟩,⟨Z818,(R u110 (R u98 Z1948 98) 110),(R (R Z2934 u59 59) u61 61),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4032 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3327⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1355,Z2511,Z3603⟩,⟨Z628,(R u39 Z1752 39),Z2755,Z3809⟩,⟨(R u18 Z894 18),(R u39 Z2018 39),Z2971,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4055 u93 93),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1192,Z2242,Z3434⟩,⟨Z489,(R u96 Z1439 96),(R (R Z2616 u55 55) u59 59),Z3680⟩,⟨(R Z695 u46 46),(R u34 Z1813 34),Z2794,Z3839⟩,⟨Z937,(R Z2061 u103 103),(R Z3012 u114 114),(R Z3945 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3953,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z964 u87 87) u91 91),Z2070,Z3084⟩,⟨⟨Z287,(R Z4061 u93 93),Z287,Z287⟩,Z1224,Z2294,Z3460⟩,⟨Z512,Z1464,(R (R Z2642 u119 119) u123 123),Z3688⟩,⟨(R u110 Z715 110),(R u98 Z1838 98),(R Z2805 u114 114),Z3849⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z2109,Z3190⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4119,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1271,(R u110 Z2363 110),Z3524⟩,⟨Z547,(R u96 Z1539 96),Z2680,Z3741⟩,⟨(R u15 Z779 15),Z1905,Z2901,Z3884⟩⟩,⟨⟨⟨Z176,(R (R Z4017 u87 87) u91 91),Z176,Z176⟩,(R u18 Z1083 18),Z2174,(R u63 Z3267 63)⟩,⟨⟨Z398,Z4137,Z398,Z398⟩,(R u82 Z1323 82),Z2435,Z3578⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3789⟩,⟨(R u96 Z823 96),(R u39 Z1971 39),Z2948,Z3912⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4040 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1135,Z2228,Z3337⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1394,(R (R Z2538 u97 97) u114 114),Z3633⟩,⟨(R u15 Z634 15),Z1770,Z2767,Z3823⟩,⟨(R u82 Z906 82),Z2028,Z2990,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z2080,(R Z3092 u59 59)⟩,⟨⟨(R Z298 u66 66),Z4081,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1231 u87 87),(R (R Z2302 u47 47) u61 61),Z3465⟩,⟨(R u15 Z518 15),(R (R Z1473 u31 31) u61 61),Z2647,Z3706⟩,⟨(R u15 Z725 15),(R u39 Z1854 39),Z2873,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,(R u34 Z2119 34),(R Z3199 u61 61)⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,(R (R Z1287 u91 91) u93 93),(R u110 Z2368 110),Z3539⟩,⟨Z571,Z1546,Z2690,Z3760⟩,⟨(R u15 Z786 15),(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128),Z3891⟩⟩,⟨⟨⟨Z187,(R Z4024 u87 87),Z187,Z187⟩,(R u82 Z1103 82),(R (R Z2195 u47 47) u59 59),(R Z3290 u32 32)⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,(R u82 Z1331 82),(R (R Z2458 u46 46) u47 47),Z3589⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4045 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),Z2232,Z3363⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1403,(R u34 (R u18 Z2560 18) 34),Z3641⟩,⟨Z653,(R (R Z1794 u97 97) u103 103),Z2779,Z3829⟩,⟨Z917,Z2053,Z2995,Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3982 u87 87),Z88,Z88⟩,(R u82 Z997 82),Z2089,Z3112⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4095,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1242,Z2320,Z3491⟩,⟨(R u15 Z525 15),Z1508,Z2656,Z3722⟩,⟨(R (R u15 Z745 15) u31 31),(R u39 Z1867 39),Z2879,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,(R u34 Z2137 34),(R u110 Z3220 110)⟩,⟨⟨Z377,Z4128,Z377,Z377⟩,(R u18 Z1296 18),(R u110 Z2374 110),Z3545⟩,⟨Z588,(R u96 (R u95 Z1635 95) 96),(R Z2696 u114 114),Z3764⟩,⟨(R u96 Z815 96),(R u110 (R u98 Z1942 98) 110),Z2920,Z3899⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4029 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1113 82),(R (R Z2218 u108 108) u111 111),Z3321⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1343,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3595⟩,⟨(R u15 Z622 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2751 u125 125),Z3803⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2015 39),Z2966,Z3921⟩⟩,⟨⟨⟨Z244,(R Z4049 u91 91),Z244,Z244⟩,Z1186,Z2239,Z3395⟩,⟨⟨Z471,Z4167,Z471,Z471⟩,(R u96 Z1433 96),Z2598,Z3665⟩,⟨Z679,(R u34 Z1802 34),Z2787,Z3833⟩,⟨Z934,Z2057,Z3003,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3986 u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),Z2096,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u39 Z316 39),Z4114,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1251,(R u110 Z2358 110),Z3500⟩,⟨(R u15 Z531 15),Z1520,Z2671,Z3735⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1887,(R Z2883 u55 55),Z3880⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z1076,(R u110 (R u98 Z2160 98) 110),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z385,Z4132,Z385,Z385⟩,(R u18 Z1306 18),(R u110 Z2378 110),Z3560⟩,⟨Z599,(R u96 Z1643 96),Z2706,Z3774⟩,⟨(R u96 Z819 96),(R u110 (R u98 Z1949 98) 110),(R (R Z2935 u59 59) u61 61),Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4033 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1363 u31 31) u59 59),Z2512,Z3604⟩,⟨(R u15 Z630 15),(R u39 Z1763 39),Z2757,Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2019 39),Z2972,Z3926⟩⟩,⟨⟨⟨Z275,(R Z4056 u93 93),Z275,Z275⟩,Z1201,Z2243,Z3445⟩,⟨Z497,(R Z1444 u91 91),(R (R Z2619 u55 55) u59 59),Z3682⟩,⟨Z702,(R u98 Z1826 98),Z2795,Z3840⟩,⟨Z938,(R Z2062 u103 103),(R Z3015 u114 114),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,Z2074,Z3085⟩,⟨⟨Z288,(R Z4062 u93 93),Z288,Z288⟩,(R u96 Z1225 96),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3462⟩,⟨(R u15 Z513 15),(R (R Z1469 u31 31) u61 61),(R Z2644 u123 123),Z3697⟩,⟨(R u110 Z716 110),(R u98 Z1841 98),Z2859,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,(R Z2112 u97 97),Z3192⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4120,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R (R Z1282 u91 91) u93 93),(R u110 Z2364 110),Z3525⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 Z1540 96),Z2681,Z3756⟩,⟨(R u15 Z781 15),(R u34 Z1906 34),Z2904,Z3885⟩⟩,⟨⟨⟨Z184,(R (R Z4018 u87 87) u93 93),Z184,Z184⟩,(R u18 Z1087 18),Z2179,(R u63 Z3269 63)⟩,⟨⟨Z400,Z4138,Z400,Z400⟩,(R u82 Z1325 82),Z2453,Z3579⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3791⟩,⟨Z830,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2958,Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4041 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1141,Z2229,Z3339⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1397,(R (R Z2539 u97 97) u114 114),Z3635⟩,⟨Z638,Z1780,Z2768,Z3826⟩,⟨(R u82 Z907 82),Z2031,Z2991,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z2083,(R Z3093 u59 59)⟩,⟨⟨Z300,Z4083,Z300,Z300⟩,Z1235,(R u110 Z2307 110),Z3467⟩,⟨(R u15 Z519 15),Z1500,Z2652,Z3716⟩,⟨(R u15 Z726 15),(R u39 Z1855 39),Z2874,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u34 Z2125 34),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z366,Z4124,Z366,Z366⟩,Z1288,(R u110 Z2369 110),Z3540⟩,⟨Z585,(R Z1551 u93 93),Z2691,Z3761⟩,⟨Z788,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4025 u87 87),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),(R (R Z2196 u47 47) u59 59),Z3317⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,(R u82 Z1332 82),(R (R Z2459 u46 46) u47 47),Z3591⟩,⟨(R u15 Z619 15),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3795⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,(R Z2963 u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4046 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),Z2233,Z3366⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1404,(R u34 (R u18 Z2561 18) 34),Z3644⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z1795 u97 97) u103 103),Z2781,Z3830⟩,⟨Z922,Z2054,Z2997,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3983 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z998 82),Z2091,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u39 Z310 39),Z4097,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1245,(R (R Z2328 u111 111) u125 125),Z3493⟩,⟨Z528,Z1509,Z2664,Z3726⟩,⟨(R (R u15 Z746 15) u47 47),(R u39 Z1868 39),(R Z2880 u55 55),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,(R u110 (R u98 Z2148 98) 110),Z3221⟩,⟨⟨Z378,Z4129,Z378,Z378⟩,(R u18 Z1297 18),(R u110 Z2375 110),Z3547⟩,⟨Z590,(R u96 (R u95 Z1637 95) 96),(R Z2697 u114 114),Z3765⟩,⟨Z816,(R u98 Z1943 98),Z2922,(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4030 u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3323⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1344,Z2488,Z3596⟩,⟨Z624,Z1746,(R (R Z2752 u119 119) u125 125),Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2016 39),Z2968,(R Z3922 u87 87)⟩⟩,⟨⟨⟨Z249,(R Z4051 u93 93),Z249,Z249⟩,Z1188,Z2240,Z3399⟩,⟨Z472,(R u96 Z1437 96),Z2604,Z3668⟩,⟨(R Z693 u46 46),(R u34 Z1810 34),Z2788,Z3835⟩,⟨Z935,(R Z2059 u103 103),Z3004,(R Z3943 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3991,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),Z2102,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u15 Z317 15),Z4115,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1256,(R u110 Z2359 110),Z3505⟩,⟨Z532,(R Z1522 u32 32),Z2673,Z3737⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1898,(R Z2884 u55 55),Z3881⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,(R u18 Z1077 18),(R u110 (R u98 Z2161 98) 110),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z389,Z4133,Z389,Z389⟩,(R u82 Z1316 82),(R u110 Z2379 110),Z3574⟩,⟨Z605,(R u96 Z1646 96),Z2710,Z3784⟩,⟨(R u96 Z820 96),(R u39 Z1959 39),(R (R Z2938 u59 59) u61 61),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4034 u91 91) u93 93),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,Z2224,Z3331⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1364 u31 31) u59 59),Z2513,Z3613⟩,⟨(R u15 Z631 15),(R u39 Z1764 39),Z2761,Z3813⟩,⟨(R u82 Z901 82),(R u39 Z2020 39),Z2977,Z3929⟩⟩,⟨⟨⟨Z276,(R Z4057 u93 93),Z276,Z276⟩,(R Z1208 u32 32),Z2244,Z3452⟩,⟨Z498,Z1452,(R (R Z2620 u55 55) u59 59),Z3683⟩,⟨Z703,(R u98 Z1828 98),Z2799,Z3841⟩,⟨Z940,Z2064,(R Z3016 u114 114),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),Z2076,Z3086⟩,⟨⟨Z293,(R Z4063 u93 93),Z293,Z293⟩,(R u96 Z1226 96),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3463⟩,⟨Z515,(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3703⟩,⟨(R u110 Z717 110),(R Z1850 u108 108),Z2871,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,(R Z2115 u97 97),Z3195⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4121,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R (R Z1283 u91 91) u93 93),(R u110 Z2365 110),Z3536⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 Z1541 96),Z2682,Z3758⟩,⟨(R u15 Z782 15),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3886⟩⟩,⟨⟨⟨Z185,(R Z4020 u87 87),Z185,Z185⟩,(R u18 Z1089 18),(R (R Z2191 u47 47) u59 59),(R u63 Z3270 63)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R u82 Z1328 82),(R (R Z2456 u46 46) u47 47),Z3585⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3792⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4042 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),Z2230,Z3341⟩,⟨⟨(R u65 Z446 65),Z4161,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1398,(R u34 (R u18 Z2551 18) 34),Z3637⟩,⟨Z643,Z1781,Z2776,Z3827⟩,⟨(R u82 Z910 82),Z2051,Z2992,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),Z2086,(R Z3094 u59 59)⟩,⟨⟨Z303,Z4085,Z303,Z303⟩,Z1236,(R u110 Z2309 110),Z3488⟩,⟨Z522,Z1506,Z2653,Z3719⟩,⟨(R u15 Z729 15),Z1862,Z2876,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u34 Z2131 34),(R (R Z3201 u46 46) u61 61)⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,(R u18 Z1290 18),(R u110 Z2370 110),Z3542⟩,⟨Z586,(R u96 (R u95 Z1633 95) 96),Z2692,Z3762⟩,⟨Z790,(R u110 (R u98 Z1936 98) 110),(R Z2911 u128 128),Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4026 u87 87),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),Z2211,Z3318⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1334 82),(R Z2460 u47 47),Z3593⟩,⟨(R u15 Z620 15),(R u98 Z1736 98),(R Z2749 u119 119),Z3799⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2013 39),(R (R Z2964 u123 123) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4047 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,Z2235,Z3375⟩,⟨⟨(R u65 Z452 65),Z4165,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1420 u32 32),Z2594,Z3651⟩,⟨Z671,Z1799,Z2782,Z3831⟩,⟨Z924,Z2055,Z2998,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3984 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z314 15),Z4099,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1247,(R u110 Z2356 110),Z3495⟩,⟨(R u15 Z529 15),Z1510,Z2665,Z3729⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1877,(R Z2881 u55 55),Z3875⟩⟩,⟨⟨⟨Z146,Z4011,Z146,Z146⟩,Z1048,(R u98 Z2151 98),(R u110 Z3222 110)⟩,⟨⟨Z380,Z4130,Z380,Z380⟩,(R u18 Z1299 18),(R u110 Z2376 110),Z3553⟩,⟨Z593,(R u96 (R u95 Z1638 95) 96),(R Z2699 u114 114),Z3771⟩,⟨(R u96 Z817 96),(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4031 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),(R (R Z2220 u108 108) u123 123),Z3325⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1349,Z2499,Z3602⟩,⟨Z626,(R u39 Z1751 39),Z2753,Z3808⟩,⟨(R u18 Z891 18),(R u39 Z2017 39),Z2969,(R Z3923 u91 91)⟩⟩,⟨⟨⟨Z261,(R Z4054 u93 93),Z261,Z261⟩,Z1189,Z2241,Z3424⟩,⟨Z486,(R u96 Z1438 96),(R (R Z2615 u55 55) u59 59),Z3670⟩,⟨(R Z694 u46 46),(R u34 Z1811 34),Z2793,Z3837⟩,⟨Z936,(R Z2060 u103 103),Z3007,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),Z2103,Z3177⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4116,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1259,(R u110 Z2361 110),Z3517⟩,⟨Z536,(R Z1526 u32 32),Z2678,Z3738⟩,⟨Z777,(R (R Z1900 u97 97) u103 103),Z2897,Z3882⟩⟩,⟨⟨⟨Z174,Z4015,Z174,Z174⟩,(R u18 Z1081 18),Z2170,(R u63 Z3265 63)⟩,⟨⟨Z391,Z4135,Z391,Z391⟩,(R u82 Z1319 82),(R u110 Z2380 110),Z3575⟩,⟨Z612,(R u96 Z1649 96),Z2719,Z3786⟩,⟨Z821,(R u39 Z1962 39),Z2946,Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4036 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,Z2226,Z3333⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1366 u31 31) u59 59),Z2525,Z3620⟩,⟨(R u15 Z632 15),(R u39 Z1765 39),Z2762,Z3816⟩,⟨(R u82 Z902 82),(R u39 Z2021 39),Z2978,Z3930⟩⟩,⟨⟨⟨Z281,(R Z4059 u93 93),Z281,Z281⟩,(R u96 Z1222 96),Z2247,Z3456⟩,⟨(R Z509 u66 66),Z1453,Z2623,Z3684⟩,⟨(R u110 Z706 110),(R u98 Z1829 98),(R Z2802 u114 114),Z3847⟩,⟨Z941,Z2065,(R Z3017 u114 114),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
