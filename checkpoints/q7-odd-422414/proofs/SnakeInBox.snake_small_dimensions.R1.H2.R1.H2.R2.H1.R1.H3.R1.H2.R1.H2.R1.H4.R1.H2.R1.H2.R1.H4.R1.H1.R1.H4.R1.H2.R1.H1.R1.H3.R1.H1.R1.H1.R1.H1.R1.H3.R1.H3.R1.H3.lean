import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2441588 : Store4 := (node (node (node (node (node (lf 548871) (lf 11584834534455803985946) (lf 14832803997) (lf 3547567)) (node (lf 12282175639) (lf 118211393167559) (lf 8121032777) (lf 3473779)) (node (lf 319523) (lf 114912858300615) (lf 1666395090623021106) (lf 113260167282716)) (node (lf 133602945179827) (lf 119311441748119) (lf 1153060609204125884) (lf 15704342595))) (node (node (lf 1269901) (lf 8389107741) (lf 17248755921) (lf 3457359)) (node (lf 50029725442067) (lf 15638012103) (lf 131407546245291) (lf 3441021)) (node (lf 100617059377319) (lf 14027448465) (lf 68727597867093) (lf 1876003)) (node (lf 16443154611) (lf 14564384981) (lf 3285391) (lf 126458199326806))) (node (node (lf 11745239183) (lf 4228358201) (lf 128658297356515) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 120410416455883) (lf 130307900154029) (lf 1179715)) (node (lf 163834346430498) (lf 133605361377491) (lf 2039929) (lf 16241770610)) (node (lf 101717107957911) (lf 52233044189259) (lf 3309861) (lf 16241279077))) (node (node (lf 1812127763) (lf 1745097) (lf 13208364209366475784230) (lf 3359083)) (node (lf 10738679958) (lf 14832738507) (lf 16040714415) (lf 10201096216)) (node (lf 131403384971431) (lf 14832836821) (lf 1153058409375531192) (lf 113262180548666)) (node (lf 8120639541) (lf 1810525) (lf 3408183) (lf 8120639541)))) (node (node (node (lf 2617368583) (lf 103366643826858) (lf 139103053717661) (lf 3293509)) (node (lf 117659959230615) (lf 117661570236615) (lf 136904835670185) (lf 3342709)) (node (lf 160535408967714) (lf 113813078204559) (lf 133605898215603) (lf 15369207836)) (node (lf 133053122248883) (lf 118761685926038) (lf 909407) (lf 117661569302606))) (node (node (lf 1400975) (lf 139100906021037) (lf 140752254075088) (lf 3342675)) (node (lf 1286299) (lf 14027399305) (lf 131407411765419) (lf 3383707)) (node (lf 100067236446375) (lf 1728595) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 12685058197) (lf 16711885015) (lf 3416479) (lf 138552827412566))) (node (node (lf 113811198713999) (lf 499769) (lf 827491) (lf 3514795)) (node (lf 121508719763613) (lf 14698520779) (lf 1957999) (lf 1179749)) (node (lf 12550774955) (lf 133055538446547) (lf 1693419988130267224) (lf 12214362166)) (node (lf 101167352135830) (lf 12765570287955625000986) (lf 3227943) (lf 16912449637))) (node (node (lf 5570256915) (lf 1876181) (lf 131407143526567) (lf 3506539)) (node (lf 1318945) (lf 14027432077) (lf 7315726417) (lf 10201374744)) (node (lf 130853629149326) (lf 14832803989) (lf 68727329366077) (lf 15369453626)) (node (lf 136901614297257) (lf 68725718605853) (lf 3391803) (lf 136901614297257)))) (node (node (node (lf 4765048839) (lf 1548349) (lf 6376054863) (lf 3342663)) (node (lf 101715094462601) (lf 5436416071) (lf 59930564976683) (lf 3424633)) (node (lf 1482925) (lf 1071971074416623758) (lf 1099011914909499570) (lf 136349911810076)) (node (lf 4094074931) (lf 66526426882133) (lf 2105583) (lf 126457662455886))) (node (node (lf 1663147) (lf 851282596235411612) (lf 140751985574048) (lf 3473751)) (node (lf 14698127515) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3506559)) (node (lf 11342766217) (lf 63228026216531) (lf 139104664576213) (lf 1425475)) (node (lf 31339772796951) (lf 16711885013) (lf 3383707) (lf 128657491050586))) (node (node (lf 13892968591) (lf 1441185969646010400) (lf 1876195) (lf 3342691)) (node (lf 8117414155484147122316) (lf 15772278987) (lf 7449960551) (lf 16241524850)) (node (lf 15772016811) (lf 7852433491) (lf 136905641238745) (lf 12214640694)) (node (lf 1515577) (lf 121510733439131) (lf 3162411) (lf 136354877866086))) (node (node (lf 1237015) (lf 56630151028807) (lf 1071984270166999206) (lf 3408241)) (node (lf 1319069) (lf 8707854109071898132620) (lf 1657385143260479568) (lf 133051108442136)) (node (lf 32439284441139) (lf 52232775720983) (lf 1711436585662906428) (lf 136351925076026)) (node (lf 833265998702641304) (lf 14832853205) (lf 3522875) (lf 833265998702641304)))) (node (node (node (lf 109961364504713) (lf 68723570860085) (lf 14832836769) (lf 3342667)) (node (lf 7969822190145161576596) (lf 7047094345) (lf 13355938164705535279146) (lf 3219847)) (node (lf 1368103) (lf 5436465225) (lf 66528306159701) (lf 12482723875)) (node (lf 7852204085) (lf 66526426882073) (lf 2105593) (lf 138552290541646))) (node (node (lf 95118293082253) (lf 1135011022027194524) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 14698373275) (lf 58829979639883) (lf 7315742797) (lf 1179683)) (node (lf 15637749897) (lf 102158438002440724053245970) (lf 9298276040563618513108) (lf 1425509)) (node (lf 11437260579666835947542) (lf 16711884953) (lf 3178789) (lf 15435874405))) (node (node (lf 7674566190327676371080) (lf 811075) (lf 1892455) (lf 3457383)) (node (lf 10805764239) (lf 6241755211) (lf 16040943823) (lf 10200834072)) (node (lf 15906218155) (lf 14564368595) (lf 136904835801273) (lf 133053121708086)) (node (lf 3825655833) (lf 990912328639266970) (lf 3162419) (lf 138554169589866))) (node (node (lf 47830433718279) (lf 56630151012359) (lf 1908841) (lf 3539313)) (node (lf 88521223381137) (lf 100949364644900102929465414) (lf 64329148424243) (lf 11678220316)) (node (lf 92484965266054652776169490) (lf 12617996333166656897046) (lf 141304224653501) (lf 14630469699)) (node (lf 33539064487963) (lf 139103053766869) (lf 3440961) (lf 33539064487963))))) (node (node (node (node (lf 548883) (lf 11584834533905444192282) (lf 16980353229) (lf 3178821)) (node (lf 14429659287) (lf 127007486189767) (lf 13282196222757368004680) (lf 3506547)) (node (lf 352291) (lf 131405666967755) (lf 134706483716307) (lf 117658213859356)) (node (lf 133603213615283) (lf 119311441649815) (lf 1153060608667254972) (lf 16241279043))) (node (node (lf 1400973) (lf 103916399665309) (lf 14564335777) (lf 3490127)) (node (lf 50031738724379) (lf 13490512009) (lf 130307900334283) (lf 3473789)) (node (lf 127005338443943) (lf 14027432081) (lf 68727597867061) (lf 15435874339)) (node (lf 12685090997) (lf 136903762043093) (lf 3293443) (lf 128657222615126))) (node (node (lf 13892722831) (lf 516157) (lf 133056343867619) (lf 3244381)) (node (lf 121506840682651) (lf 129206509478091) (lf 1135037413930598604) (lf 13825605710)) (node (lf 102816082665643) (lf 119861130461395) (lf 66528306077785) (lf 16644423800)) (node (lf 101717107859607) (lf 51133398278219) (lf 3326245) (lf 16242221170))) (node (node (lf 3422740499) (lf 1876169) (lf 128108608643271) (lf 3391851)) (node (lf 10738679950) (lf 15906480331) (lf 1076488969238724782) (lf 113259898847256)) (node (lf 96218677297294) (lf 16443449557) (lf 9445854496202495295672) (lf 117660227125306)) (node (lf 8120639513) (lf 68725718605909) (lf 3424567) (lf 8120639513)))) (node (node (node (lf 4764852231) (lf 103366643826842) (lf 9298154428528259072156) (lf 3342661)) (node (lf 1253401) (lf 126457663258823) (lf 1049465172316979368) (lf 3252619)) (node (lf 1417385) (lf 1071971074416656582) (lf 134156727894226) (lf 126454307012636)) (node (lf 133053390684339) (lf 118761685827734) (lf 909375) (lf 119860592590926))) (node (node (lf 1663119) (lf 139100906021021) (lf 120960776274080) (lf 3359063)) (node (lf 12550643867) (lf 15638143177) (lf 1071986469458690250) (lf 3408255)) (node (lf 126455515512999) (lf 50033618231379) (lf 139104933028083) (lf 16912449571)) (node (lf 16443220149) (lf 14564384921) (lf 3449251) (lf 14630559834))) (node (node (lf 1433743) (lf 4094107681) (lf 860261) (lf 3162467)) (node (lf 8117288054694580748428) (lf 15772262603) (lf 909419) (lf 1876112)) (node (lf 129205167038635) (lf 1744981) (lf 1693419988130267192) (lf 113261912113206)) (node (lf 828762948696850582) (lf 12765570287955624935450) (lf 3260711) (lf 16913309820))) (node (node (lf 5570453523) (lf 125358554317000) (lf 127008828350631) (lf 3539307)) (node (lf 2214830105) (lf 15906611405) (lf 893033) (lf 15369175064)) (node (lf 130853629116558) (lf 16443416725) (lf 68727329235005) (lf 126456320278586)) (node (lf 136901614297241) (lf 68725718556701) (lf 3440955) (lf 136901614297241)))) (node (node (node (lf 92919001391241) (lf 4094124085) (lf 1576312102422495310) (lf 3162443)) (node (lf 119307280507017) (lf 5973286983) (lf 58830516477995) (lf 3449251)) (node (lf 1876141) (lf 1071970524325265550) (lf 133605831098546) (lf 138548935098396)) (node (lf 3557187605) (lf 48934106603545) (lf 2097390) (lf 128656685744206))) (node (node (lf 909820593553129612) (lf 1135011022429913260) (lf 1153042465383121056) (lf 3490135)) (node (lf 120409073885339) (lf 1663051) (lf 1071985919098699946) (lf 3539327)) (node (lf 15637749927) (lf 50033618214931) (lf 139104664576181) (lf 13825851470)) (node (lf 34638441930775) (lf 14564368537) (lf 3244315) (lf 133055537627226))) (node (node (lf 114908697059465) (lf 581699) (lf 1908965) (lf 3359079)) (node (lf 8117414157133615890572) (lf 15772377291) (lf 7449960527) (lf 16644178040)) (node (lf 15772115115) (lf 6241853525) (lf 136905641238713) (lf 15369420854)) (node (lf 3825655861) (lf 121510733373595) (lf 3244331) (lf 138553901154406))) (node (node (lf 30238247673875) (lf 56630687899719) (lf 1044962122311188646) (lf 3441009)) (node (lf 10805780625) (lf 1695823) (lf 1990771) (lf 136349643374616)) (node (lf 63225610018867) (lf 48934106488855) (lf 1711436585126035516) (lf 138550948364346)) (node (lf 1116994424628740264) (lf 14832853197) (lf 3350935) (lf 1116994424628740264)))) (node (node (node (lf 109962438246537) (lf 68723570860061) (lf 17248788689) (lf 3359055)) (node (lf 7969822190145161576584) (lf 7047159881) (lf 13355938164155175485482) (lf 3375485)) (node (lf 56628540137479) (lf 14027448525) (lf 66528306159669) (lf 13825064995)) (node (lf 7852236853) (lf 66526426865689) (lf 3162371) (lf 119861129461846))) (node (node (lf 112710479126669) (lf 516155) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 14698373275) (lf 12175256455500821782594) (lf 8389501005) (lf 1425552)) (node (lf 1044936279962468488) (lf 120410953392339) (lf 9150688575524852891828) (lf 1876142)) (node (lf 11437260579666835849238) (lf 9150562459341049888920) (lf 3195173) (lf 15436914790))) (node (node (lf 936836693155233932) (lf 630857) (lf 13208364209916567371846) (lf 3506535)) (node (lf 10403111055) (lf 6241787981) (lf 16040943791) (lf 11678187544)) (node (lf 15906349229) (lf 14832804051) (lf 1153058410180968664) (lf 136351656640566)) (node (lf 8120639543) (lf 120960977617050) (lf 3195187) (lf 136355683172466))) (node (node (lf 47832447000599) (lf 56630687883271) (lf 8121032807) (lf 3359091)) (node (lf 10805813401) (lf 100949364644900102929465358) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 139104664395965) (lf 827459)) (node (lf 33539064422427) (lf 139103053766861) (lf 3473729) (lf 33539064422427))))) (node (node (node (node (lf 1161964990027153414) (lf 103916399648939) (lf 14832738461) (lf 3195205)) (node (lf 118209782161559) (lf 127008023060679) (lf 136904835915977) (lf 3539315)) (node (lf 417827) (lf 131405666967751) (lf 134706483716275) (lf 119857237147676)) (node (lf 133603213631667) (lf 118211661586583) (lf 1139544861982818492) (lf 16643981379))) (node (node (lf 1663117) (lf 139100906021045) (lf 17248755873) (lf 3162451)) (node (lf 50031738707987) (lf 14564335817) (lf 131407411962059) (lf 3539325)) (node (lf 127005875314855) (lf 14027399313) (lf 112434528969722038816768052) (lf 15704342563)) (node (lf 12416622741) (lf 119311441764505) (lf 3326211) (lf 133055269191766))) (node (node (lf 11745239183) (lf 516153) (lf 133056612303075) (lf 3211615)) (node (lf 121506572230805) (lf 13893214411) (lf 1067481769849749676) (lf 14362476630)) (node (lf 11745468587) (lf 133055269994707) (lf 66528306077753) (lf 16912859260)) (node (lf 100617327796375) (lf 51133398278171) (lf 3162407) (lf 16643981413))) (node (node (lf 5570224147) (lf 1745101) (lf 131407277777095) (lf 3441003)) (node (lf 10738647182) (lf 14832771277) (lf 7449976937) (lf 117657945423896)) (node (lf 130853629149350) (lf 14564368533) (lf 2072701) (lf 119859250413626)) (node (lf 136901614297269) (lf 51133398294557) (lf 3522871) (lf 136901614297269)))) (node (node (node (lf 2617434119) (lf 103366643761306) (lf 6376087639) (lf 3211591)) (node (lf 48929945346069) (lf 126458200129735) (lf 1117020815994978472) (lf 3375481)) (node (lf 1482921) (lf 936862535504150670) (lf 134156727894194) (lf 128653330300956)) (node (lf 1482805) (lf 118211594469526) (lf 778303) (lf 13825253454))) (node (node (lf 1400987) (lf 139100905971869) (lf 140752254075040) (lf 3408215)) (node (lf 14698127515) (lf 14564270217) (lf 1071986469458690218) (lf 3441023)) (node (lf 126456052383911) (lf 63227757764691) (lf 136905641320661) (lf 12215238710)) (node (lf 16443154581) (lf 136903762043081) (lf 3482023) (lf 15369715802))) (node (node (lf 1695887) (lf 499745) (lf 893029) (lf 3228003)) (node (lf 8117414157133615939732) (lf 129207314800843) (lf 909415) (lf 15436218470)) (node (lf 12550791339) (lf 5973385299) (lf 1693419988130136120) (lf 117659958689846)) (node (lf 101167352037526) (lf 12765570287405265141786) (lf 3309863) (lf 128658296356966))) (node (node (lf 116560313385109) (lf 1630279) (lf 131407143297191) (lf 3285391)) (node (lf 10805813401) (lf 14832738445) (lf 893009) (lf 126454038577176)) (node (lf 1071952929991475342) (lf 1761367) (lf 1711436585663037532) (lf 128655343566906)) (node (lf 136901614280857) (lf 68725718491165) (lf 3473723) (lf 136901614280857)))) (node (node (node (lf 110511187435657) (lf 4094124061) (lf 14832836817) (lf 3244363)) (node (lf 101715631349897) (lf 7047028807) (lf 13355938164705535475786) (lf 3539321)) (node (lf 1876149) (lf 1712209) (lf 2007157) (lf 1425443)) (node (lf 7852171315) (lf 66526426882121) (lf 17249050873) (lf 133054732320846))) (node (node (lf 13758505101) (lf 1135011022429913244) (lf 1859683) (lf 3178841)) (node (lf 1532059) (lf 50033081294923) (lf 1941613) (lf 10201727000)) (node (lf 12416524425) (lf 63228026183699) (lf 139104933028053) (lf 14362722390)) (node (lf 30239992635415) (lf 16711885001) (lf 3326235) (lf 136354072559706))) (node (node (lf 114909770817679) (lf 614467) (lf 1941733) (lf 3408231)) (node (lf 10805797015) (lf 1679437) (lf 7449927759) (lf 16912613500)) (node (lf 1053944579064430763) (lf 7852466261) (lf 136905641107641) (lf 126456051843126)) (node (lf 31339772813337) (lf 120410684874907) (lf 3309867) (lf 133056611369066))) (node (node (lf 47830433718291) (lf 56630687948871) (lf 1071984270166769830) (lf 3457393)) (node (lf 1319065) (lf 44535523139655) (lf 64329148555347) (lf 138548666662936)) (node (lf 63225878454323) (lf 52232641470487) (lf 141304224719037) (lf 13825065027)) (node (lf 1116994424494424216) (lf 16980353243) (lf 3375425) (lf 1116994424494424216)))) (node (node (node (lf 109962438312073) (lf 4094074909) (lf 14832771233) (lf 3408207)) (node (lf 7969822190145161560200) (lf 14027399367) (lf 131407546245347) (lf 3391869)) (node (lf 1324087979878400006) (lf 114912858316945) (lf 68727329415253) (lf 14362001443)) (node (lf 12416622771) (lf 66526426767385) (lf 3187075) (lf 14362124374))) (node (node (lf 1171471) (lf 516151) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 1286173) (lf 12175328513094859710530) (lf 139104127639757) (lf 12214992950)) (node (lf 1400875) (lf 133605092925651) (lf 9298262528114529304756) (lf 15436464230)) (node (lf 11437260579116744491030) (lf 1794139) (lf 3227941) (lf 15704342629))) (node (node (lf 936836693155233928) (lf 11953940565911115726914) (lf 13208364209916567371814) (lf 3539303)) (node (lf 87971266216078) (lf 7315628109) (lf 16040911055) (lf 100065759117336)) (node (lf 15906218125) (lf 16443416787) (lf 1153058410180968632) (lf 138550679928886)) (node (lf 66524279136281) (lf 120960977551514) (lf 3277107) (lf 138554706460786))) (node (node (lf 47832446984211) (lf 98530627489893313900199942) (lf 7047274569) (lf 3391859)) (node (lf 10805813393) (lf 100949364644900102929432590) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 1153060609204256988) (lf 1876035)) (node (lf 11584834534455804051498) (lf 139103053766813) (lf 3506497) (lf 11584834534455804051498))))) (node (node (node (node (lf 1543626759) (lf 103916399648923) (lf 16980353181) (lf 3227973)) (node (lf 14429905047) (lf 127008023109831) (lf 136904835915945) (lf 3277173)) (node (lf 811043) (lf 114912858267791) (lf 134706483585203) (lf 10469810204)) (node (lf 102266796671155) (lf 118761685926086) (lf 9445872510601273245884) (lf 16912449603))) (node (node (lf 1269903) (lf 103916399599773) (lf 17248690337) (lf 3195219)) (node (lf 1270046982634954770) (lf 15638077641) (lf 131407411962027) (lf 3359103)) (node (lf 127005875364007) (lf 941365585509941392) (lf 112434676543674628493180980) (lf 16241279011)) (node (lf 16443187381) (lf 14564384969) (lf 3350935) (lf 136353804124246))) (node (node (lf 13892722831) (lf 516129) (lf 1876069) (lf 3318163)) (node (lf 121508719730843) (lf 129207314784459) (lf 1135037413527748780) (lf 14630912090)) (node (lf 129204361732267) (lf 133055538430163) (lf 66527500640313) (lf 102266795671606)) (node (lf 101167352135846) (lf 12765570287955625001034) (lf 3211559) (lf 16644874360))) (node (node (lf 3422773267) (lf 1876173) (lf 131407143526599) (lf 3457387)) (node (lf 10335993998) (lf 15906513101) (lf 909421) (lf 119856968712216)) (node (lf 1071952929991475342) (lf 16443482325) (lf 68727329366109) (lf 12483076154)) (node (lf 101717107875993) (lf 68725718605901) (lf 3359035) (lf 101717107875993)))) (node (node (node (lf 4764917767) (lf 102816283967642) (lf 6376087631) (lf 3293511)) (node (lf 101715631349911) (lf 1646665) (lf 1925227) (lf 3408249)) (node (lf 1876137) (lf 1071971074416656526) (lf 134156727763122) (lf 133051376877596)) (node (lf 3825639475) (lf 1777753) (lf 210014103650366) (lf 15369617486))) (node (node (lf 1663131) (lf 139100905906333) (lf 140752254009504) (lf 3424599)) (node (lf 12550643867) (lf 15638012041) (lf 1071986469458493610) (lf 3473791)) (node (lf 12416524455) (lf 63228026200147) (lf 136905641320629) (lf 12483674170)) (node (lf 1499191) (lf 119311441666201) (lf 3547567) (lf 126458467762266))) (node (node (lf 13892968591) (lf 466977) (lf 958565) (lf 3309923)) (node (lf 8117414157133615939724) (lf 14698537163) (lf 909391) (lf 15704653930)) (node (lf 129205167055019) (lf 6241820755) (lf 1693419987324829752) (lf 119858981978166)) (node (lf 100617260679318) (lf 121510733439179) (lf 3326247) (lf 133056342933606))) (node (node (lf 116560313417877) (lf 47834058006599) (lf 1071984270166999238) (lf 3375473)) (node (lf 10805813393) (lf 15906480269) (lf 860241) (lf 128653061865496)) (node (lf 1466419) (lf 52232775721043) (lf 1711436585663037500) (lf 133053390143546)) (node (lf 136901614182553) (lf 12839352759550854397980) (lf 3506491) (lf 136901614182553)))) (node (node (node (lf 110512261243017) (lf 8389107771) (lf 17248788697) (lf 3293515)) (node (lf 7969714099905612644488) (lf 5973352521) (lf 13355938164705535475754) (lf 3187075)) (node (lf 125356406571176) (lf 5436465229) (lf 68727597867123) (lf 12214255651)) (node (lf 4094107701) (lf 48934106505241) (lf 2105597) (lf 136353267253326))) (node (node (lf 13758603405) (lf 1135011022429847708) (lf 63229100089443) (lf 3359067)) (node (lf 1794203) (lf 58829979623499) (lf 8389501035) (lf 10470162460)) (node (lf 15637881001) (lf 102157552558725185994768402) (lf 139104933028021) (lf 14631157850)) (node (lf 11437260579666835947558) (lf 14564270233) (lf 3522845) (lf 138553095848026))) (node (node (lf 720655664502898824) (lf 680003) (lf 2007269) (lf 3424615)) (node (lf 10805797007) (lf 5436448843) (lf 16040943847) (lf 85772107743256)) (node (lf 12684992683) (lf 7852499029) (lf 141303956185305) (lf 128655075131446)) (node (lf 66524279136309) (lf 120960977617098) (lf 3326251) (lf 136355146301546))) (node (node (lf 30238247673863) (lf 47834057990151) (lf 1071983720075411622) (lf 3482023)) (node (lf 1319057) (lf 52232238784583) (lf 64329148555315) (lf 10469269532)) (node (lf 63225878470707) (lf 12617996333166656897094) (lf 141304224653533) (lf 14362001475)) (node (lf 1531963) (lf 14832853149) (lf 3408193) (lf 1531963)))) (node (node (node (lf 1171597) (lf 8389107765) (lf 17248788641) (lf 3440975)) (node (lf 1269787) (lf 14564270279) (lf 131407546245323) (lf 3416479)) (node (lf 1324114368157466630) (lf 14027448521) (lf 68727329415221) (lf 14630469667)) (node (lf 12685058227) (lf 12691900403601361141784) (lf 3227907) (lf 15369683030))) (node (node (lf 1187983) (lf 4228341815) (lf 133606435250403) (lf 3490139)) (node (lf 51129505521691) (lf 12175328519691929477186) (lf 139104127639725) (lf 12483428410)) (node (lf 163831125205026) (lf 133605361361107) (lf 9298276040562678857908) (lf 15704899690)) (node (lf 101717107957927) (lf 52233044189267) (lf 3260709) (lf 15705350250))) (node (node (lf 3422724115) (lf 1679561) (lf 13208364209916567142438) (lf 3342697)) (node (lf 87971266216078) (lf 14027432139) (lf 16040911023) (lf 102264782405656)) (node (lf 96218744414351) (lf 14295916693) (lf 1153058410180837560) (lf 12482797626)) (node (lf 3825639449) (lf 120410617757850) (lf 3359031) (lf 138555109113976))) (node (node (lf 47832446984199) (lf 98531217821732469624815622) (lf 66527500755017) (lf 3424627)) (node (lf 10805780625) (lf 100949364644899552838074382) (lf 1666395641519685682) (lf 10469531676)) (node (lf 102816619602099) (lf 119311441748167) (lf 1153060609204256956) (lf 15435874371)) (node (lf 11584834534455804051482) (lf 16980353237) (lf 3522881) (lf 11584834534455804051482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e423f0c341070d 0x116a3f1c4cd099e 0xe223f2c25304b2 0x11723f3c1c90a0e) (w 0x9aa3f4c101020e 0x133439e47eb854a 0x1fbe35486528fdb 0x12418ec31d061d)) (q (w 0x17fe2d785fe8fe3 0x1a423f9c09f0415 0x1fde2fc87f58d26 0x1fe634886930ce5) (w 0x9aa3fdc43f08dd 0x8f439643af875e 0x1ffe23d85488ffb 0x20062d886a70b1d))) (q (q (w 0x1aa434648038d1a 0x201e0f1854c900b 0x76c2d586910a99 0x202e35486a69013) (w 0x116c406c7ef0d19 0x203e266847b0ffe 0x19622f3c6a90bcd 0x204e23088118b5a)) (q (w 0x200a405c80b0d19 0x152a40ac7ff099a 0x20142ef48178d1a 0x1b9404081c8900b) (w 0x206e16683d69033 0x123240ec1d10391 0xd041eb481f8266 0x208e16f87ea9043)))) (q (q (q (w 0x1aa433748258622 0xf72414c6a7104f 0x5b2415c2cf016e 0x614104482d829e) (w 0x20c640187fe905f 0x1aca419c6b10b1d 0x1d0a41ac58f0b5e 0x854388483780a2)) (q (w 0x20ee13683769073 0x73a41ec05102d1 0x1440b5483f8232 0x8ec11e87469083) (w 0x209641283129087 0x4dc0e348458b22 0x212611d872e908f 0x212e2c883210621))) (q (q (w 0x1762426c0f701c9 0x4240bd85b90d2e 0x176604380e682f7 0x142a427c1db036d) (w 0x214619e838906c6 0x15ba429c1a70a7d 0xe2a42ac5230432 0x194a42bc29d054a)) (q (w 0xe2a42cc4f1104e 0x1fca236c59308da 0x5642bf47f38422 0x179c2fa485b82ae) (w 0x10bc1ac882290bb 0x217e1ee83db085a 0x974321868b0c0d 0x49c23843ef87de))))) (q (q (q (q (w 0x2186295850e8c87 0x392431c3b70861 0x14407148658106 0x21a6025872c90cf) (w 0x1882435c5b10d35 0xee42b1486d8cee 0x188e324862290df 0x17da2f1c5ab0bc5)) (q (w 0x18da438c69d0d3e 0x1a7c2f448738d52 0x21de439869a90eb 0x21e63db840d0f51) (w 0x170c12e85a70c15 0x21f618f826a90f7 0x10b4218840307fe 0xa1c185487f8b2e))) (q (q (w 0x21f61f9887c9103 0x16ac441c6ad0b1d 0x100c18d842e910b 0x21fc1db83b304d6) (w 0x20d42f248878b2e 0x100c1ff826a906b 0xfec16083dc9113 0xe961d283ae9117)) (q (w 0xebe3d688870f15 0x223639b80510f15 0x223e20784110f35 0x1e7c448c8870f11) (w 0x15fa449c40d081e 0x45422a84570462 0x14439a48958226 0x226618d826a912f)))) (q (q (q (w 0x226e3a6840d0e9d 0x22763cf840d0f59 0x103c20880b70f35 0x177e35485de913f) (w 0x17d2450c7f70a99 0x22960dd88a38bbe 0x229e22a84570af9 0x18aa454c6930c5d)) (q (w 0x22b634688ab8d52 0x1e9a457c8a90c3d 0x22ce3a688b183b6 0x1a7245ac3fb04d5) (w 0x13407148b78d3e 0xeba45dc0b51173 0x16842ee43af87ea 0x45a0bec5bf02fa))) (q (q (w 0x180c12e45a18f3e 0x115422b857e917b 0x23063e58116917f 0x169e08485a70b85) (w 0x164a2e1c04f02d9 0x12c07148c38b2e 0x231e295855e918b 0x1144464c4570a19)) (q (w 0x82c01682089197 0x233e014820e919b 0x1cca468c0b901cd 0x39a469c04d0096) (w 0x235e05a88d58096 0x39a46cc14f095d 0x13842c948db80a2 0x237e43a85e091bb)))))) (q (q (q (q (q (w 0x1432470c1bd03fe 0x10fc25648e38a56 0x239e34f863891cb 0x23ae1e488e98c5a) (w 0x156a476c2870621 0xb3c1eb48ef8a56 0x23ce093816c91e3 0xc44187828d0062)) (q (w 0x1eba47ac04f09c2 0x23e63e788f78662 0x23ee10b82150e25 0x23f63b582150e15) (w 0x23fe38782150edd 0x1d12480c14d02d9 0x117a481c6f90442 0x13543d0490588f6))) (q (q (w 0x115c28549078f12 0x5340b4490988a2 0x1ac2486c04f1217 0x115c2ae490f8c92) (w 0x16b433a491188a6 0x244e265873e8b5b 0x24560ab815b095d 0x245e22a82e7098d)) (q (w 0x1a34330c6a90cc1 0x19fe349867e9233 0x1aa433d491b8bd6 0x247e25b8572923b) (w 0x24862fb85a90d3a 0x21c4128492384a2 0x884492c57110e3 0x24a6330869a924f)))) (q (q (q (w 0x19ea495c91d0cdd 0x16ac350486b90d6 0x82a2d5c6910ae2 0x1a3a496c19d0346) (w 0x152c2b6892f916e 0x24ce05c80e29263 0x24d6128885d03fd 0x16e449bc6970b35)) (q (w 0x153249cc109000a 0x1a7c33e493b8a32 0x15341b881b8927b 0x16c42d4868d0bc2) (w 0xdc62c6867b0cfa 0xdbc0dc88050a99 0x16341b884ff06ea 0x19f434f865486df))) (q (q (w 0xdd6280846106e3 0x122d4c1db0fad 0xa322cdc59d0b36 0x22dc338459d853a) (w 0x19c628a856e8bc3 0xc3a33dc51709fd 0x15ba2cec3130b3a 0x201610b867d896e)) (q (w 0x94249fc69b123d 0x76c37949418422 0x2174100494383b2 0x21762c6821704a2) (w 0xf6a4a2c1db0e59 0x12dc2b649478172 0x252e25b84949293 0x15c22d7c5af0be1))))) (q (q (q (q (w 0x76c3cb494d8a2e 0x254603880e6929f 0x1a6a221c4510885 0x85c0ff49538bce) (w 0xb401784b292ab 0xa401584b292af 0x5dc28b836e92b3 0x256e23d854e86df)) (q (w 0x24d2413c8270c35 0x160249ac58d042a 0x24d24aec5150422 0x237c0db495f82ee) (w 0x25860bb850091bf 0x22d61eb83f91169 0x6e24b1c3630a75 0x15f24b2c2511146))) (q (q (w 0x14542c04967898a 0x25ae33b866692d3 0x6ac29d496d8bda 0x7fa4b7c5830afa) (w 0x1a7c331497182ee 0x8044b684968cc7 0x25ce2d781fc92db 0x180c312c6970c49)) (q (w 0x25de12e833712eb 0x1444bcc0470d75 0x180c34b861292f7 0x1e62309c25d0576) (w 0xfc443e497d8a2e 0x25fe216843110fb 0x9aa4c0c41d07b9 0xe341c482810742)))) (q (q (q (w 0xe9c140838a9307 0x261e1a083de930b 0xc4a4c4c6930cad 0x22024c5c4dd050e) (w 0xfcc135488189ba 0x5a401680e2931b 0x26461b0826a931f 0x264e17288570712)) (q (w 0x265602884e1061d 0x9aa4cbc36304d5 0x10ba4ccc3a1074e 0xed4135499b81e2) (w 0x267e21280e0933b 0xe2a4d0c10b03e9 0xd6c13549a39332 0x15840d3853c934b))) (q (q (w 0x67c11849a78ab6 0x26ae1f8898c9353 0x164a4d6c3990a99 0x16244b649af884e) (w 0x107c071496d8b1a 0xc0618083869363 0x26c44d9c02f061d 0x11e42b049b58b22)) (q (w 0x6740f849b783a2 0x157c09b848a9373 0x5440b649bb8ab6 0x226618f8898937b) (w 0x26fe27080510625 0x7244e0c12f0255 0x1eb24e2c1cf1387 0x15ca4e3c78f081e))))))) (q (q (q (q (q (q (w 0x180a2d8c5b10d36 0x24de12e8005126e 0x272626f84db0881 0x272e2bd81ab0a7d) (w 0x27363cb840f0f69 0x273e2ad8457134d 0xfc07149d18b22 0x1d3c207874a93a7)) (q (w 0x1b8c20786e693ab 0x276621a850c93af 0x10b24edc185039d 0xeec4eec43105ca) (w 0x1e224efc25f04ca 0x2786447878b081a 0x1644135836312cd 0x1e7c208878e92cf))) (q (q (w 0x10bc411842c93c7 0x279e0c2820e93cb 0x148443dc87b0211 0x10b24f5c52313d3) (w 0xfd44f6c42f054a 0x27c61b1857c93df 0x27ce3c984110f45 0x27d636284110d85)) (q (w 0x27de39984110e69 0x27e63cd80a30e05 0x27ee3d0840d0f5d 0x27f639a840d0e6d) (w 0x27fe372840d0dcd 0x280639681d90db5 0x38a501c58d0372 0x281e01f8a0581ee)))) (q (q (q (w 0x28262bd81ab0471 0x222220c4510881 0xa7c1444a0b930e 0x283e02680e4941b) (w 0x68c0a5812f022d 0x82c10781c9039e 0xd041c44a11830a 0x285607b86ba9427)) (q (w 0xf6c50bc3670a15 0x281c35d4a19867e 0x1364166830a9437 0x9d43998899143b) (w 0x9b439d843f0e7a 0x28861fa8580943f 0x288e24483ad0ab5 0x4de2ad81370abd))) (q (q (w 0x23920bec17d0211 0x5a435d48e589ae 0xb841ed4a258b22 0x6142894a2787be) (w 0x28ae23584429453 0x28b62c7880b0a99 0x239c3554a2f8a2e 0x28ce2c783c71463)) (q (w 0x142a51ac2b5126d 0xbc1eb4a37887e 0x8841284a3987b6 0x228645082509477) (w 0x10a421680fd064d 0x163a51ec26504c2 0x16c431b4a3f8ffa 0x132c4a545b1878e))))) (q (q (q (q (w 0x252e2c8896e8c6f 0x24da4b7c59113c9 0x9aa4f2c3330656 0x2672520c3b70766) (w 0x90c2c7499d8762 0x16c431f86490d62 0x19dc31e4a43878e 0x199e24d83c70cce)) (q (w 0x6ac1044a458572 0x13840b44a478342 0xbc013830e9493 0x16942f986189497) (w 0x153a15ec005057a 0x293e36d8a4d83c6 0xc72528c0f301c9 0x42218ec5910582))) (q (q (w 0x66c43d45c18b82 0x1a6c2b6857306aa 0x29560c2850c94a7 0x1d0452bc7fd1092) (w 0x14540cc851f04a2 0x296610f856f043e 0x123252dc0ad01c5 0x20d40dc4a5d8a5a)) (q (w 0xfc07980dc906b 0x2986105872e94bf 0x256a531c0ff0d75 0x18ac3548a658d1a) (w 0x11ec22d4a6786f6 0x29ae0a989e694d3 0x163a536c03f0d75 0x191c2e64a6f9092)))) (q (q (q (w 0x29c6002811d0b46 0x1ab4349865714d1 0x34437c4a738b1e 0x15b42b783e90422) (w 0x163c487863281a3 0x29de355858e94eb 0x29e634e869f0d55 0x29f62b68a7b8b1e)) (q (w 0x12ca305c60b04b9 0x1fb45394a7f886a 0x1cec043898294e7 0x2a0e04286da9503) (w 0x26ea540c2651501 0x2a1629683a30b32 0x131c407815914fd 0x25142a54a7f8e76))) (q (q (w 0x116c32986a90d1a 0x11ec0ac84b3086a 0xe1c13687ed098e 0x1cec28a83630a62) (w 0x2a1e39e84d904ca 0x11ec22d880d0a9d 0x116a406c73d0fda 0x1fb423d885990b2)) (q (w 0x9b4026830f062a 0x142c21a8999070e 0x2a045428743150e 0x1cf413284b50e76) (w 0xec44dd4a8189b2 0x85c3974a878b32 0x15bc120858e9513 0x1454298854b0e8a)))))) (q (q (q (q (q (w 0x2a2e19086ba8483 0x1364540828d0616 0x1cec4cc83869503 0x14b45434a8d84ca) (w 0x19243194a878e76 0x163c53c8572951f 0x2a4e07b83269523 0x164454ac42d0852)) (q (w 0x2a661f486f8952f 0x14c41b38a9714fd 0x29fe132851506c6 0x1abc54dc2450b1d) (w 0x11ec22d86590cee 0x142c21a873d101a 0x9d420784d514fe 0x2a3439a8a870e86))) (q (q (w 0x1cdc54087330516 0x3fc1934a7f8e7a 0x2a762c88429085a 0x1a3434d86af0481) (w 0x194c32c86a90cee 0x564259843508b6 0x12d439d84c708f6 0xd9c54e853104ca)) (q (w 0x1ccc20784d504ca 0xffc52987448483 0x1aec07f842b07c2 0x19bc2788315062e) (w 0x11ec22d86530d52 0x135439c87150e62 0x142c21a8a9d871e 0xe541cc86db0482)))) (q (q (q (w 0x9d425a8a7f071e 0x2a3439a8a870e86 0x1cdc54087330516 0x3d404442418e7a) (w 0x2a0618a82f894ff 0x163c10185af0d65 0x90405b83de951b 0xe1c168828a8483)) (q (w 0x240c3fe88a0953f 0x38c4a280e901e2 0xf9c00389e49543 0xdec1bb82ff08fe) (w 0x18bc31085490ada 0x1a4c33b868d0d36 0x1a9c35686af0d52 0x614537827509aa))) (q (q (w 0x1354015802f1542 0x1c5439882d10e66 0x144c15984b50e72 0x1cf429687430a2a) (w 0x142c29887450e6e 0x3d4215447f8946 0x1a7c30e82f9062a 0x9401780d10d3a)) (q (w 0xb4439984d504ea 0x27f423f83990db6 0x145415984b50e6e 0x1d141b3836b06c6) (w 0x142c29687430a62 0xb4c39a873d0946 0x128c2858363153e 0x1fe427840d18482))))) (q (q (q (q (w 0x17fc51d42418ffe 0x11fe07480e286d7 0x38a3fcc6010bc9 0x86c37c4aa18056) (w 0x2a9613a87329547 0x15ba553c5950b25 0x1ab4350858f0486 0x1fb43ff86910d26)) (q (w 0x14b43a185150e7a 0x152a554c5310e8a 0x202e4a28a3f1016 0x29e62c78a790add) (w 0x163a555c21b03fd 0x2abe33b8aad8d5e 0x1cba558c0f50db5 0x84410d8ab38412))) (q (q (w 0x11c40e28128956b 0x2ade26b843f14ba 0xe2455b810b098d 0x144c1b1873b04ca) (w 0x34421f850b0a62 0x11bc1688288956f 0x56452e8ab98966 0x131c26b843f0216)) (q (w 0x14c439d8265156e 0x346068843f0a16 0x29ba52ec28b070d 0x1a7c3558a3f030a) (w 0x25e4187469d8d3a 0x2ade1c7838694df 0x28fa55dc28d0615 0x26ea55ec6490d62)))) (q (q (q (w 0x10a255fc5990752 0x29ba560c5990752 0x2af43194ac389b2 0x2af6396807b06f6) (w 0xfa4562c0f10df1 0x1aa434d856d158f 0x614424858f0d4e 0xee413a86db157a)) (q (w 0x10a42178735071e 0x68429f85991582 0x103c3a2873b0a2a 0x2b2e2cc85929593) (w 0xe3c13a83890e69 0x1a3432b854f08b6 0x1ab403886a90d26 0x1ff451f88350d4e))) (q (q (w 0x2b3623d872d128a 0x27c37c80ef019d 0x15cc0ff86bb07d2 0x1aa4300869b0be2) (w 0x85c2c786a70d66 0x61439782330476 0x2b2c3a18acd0302 0x2b242858435093a)) (q (w 0x1fb439e82ef02de 0x2b0c399840f0e8a 0x12f417582e70982 0x34439d826b05c6) (w 0x145440542ef896a 0x4ac0e3480b88f6 0x14fc086880b1593 0x1274565874310a6)))))))) (q (q (q (q (q (q (q (w 0x103c177850f0a26 0xb9c1718ac30e66 0x9ac25e87ed0e7a 0x4aa177c73b01a2) (w 0x1cda405c1c7021a 0xbac17182ef07ae 0xbbe39d80d104d6 0x11c40928153030d)) (q (w 0x68408b853f090e 0x135c28585130966 0x12f426082ef087e 0x1cec068826b05c6) (w 0x84410b8ab281a3 0x13060c2884885df 0x2aea559c0ad0df1 0xb9c2144ac389b2))) (q (q (w 0xea41358acd85d6 0xd0a567c599067a 0x2ad43384ad1877a 0x2cc0c286f90a1a) (w 0xf7455e858f1092 0x1a6c3588ad10e6e 0x18ac31986a90c92 0xe3c1dc83770db6)) (q (w 0xbac17387450852 0xca425a8265097a 0x127c24e87350b32 0x127e26c89f70942) (w 0x9ac4ce835d1375 0x2a9424f46718b32 0x19c42c9873509b2 0x34456785990fda)))) (q (q (q (w 0x221224fc73d0e76 0x1ffc52386911092 0x1d0c39d85150a7e 0x1a4c3568a3e910b) (w 0x1cb40ee854f0d22 0x1aa43468a4c954b 0x2124526c58f0d4e 0x143455ecaa5030a)) (q (w 0x1cdc36d840f110a 0x1d0c23d83410756 0xeea442c38f04ca 0x1ccc4428acf94c6) (w 0x1364250842f0852 0x9940688591093a 0x128617382eb097a 0x267a414c8290b1d))) (q (q (w 0x1ab42c78849016a 0x78c2a786910d26 0xe041d586db0b26 0x3fc36d4ad3871e) (w 0x2b5e35d81e315ab 0xe2a56cc68d0a9e 0x2b760438adb8516 0x2a6256fc7ed147e)) (q (w 0xa5c35d8a5301fa 0x1aa43378ad909e2 0x2b4c2158adf0d4e 0x1cdc5378733081e) (w 0x1ce438a87310682 0xb5439e847b0fda 0x192c34b860294df 0x148421e8a9984ba))))) (q (q (q (q (w 0x13c43ff845b0632 0x1924337868d0cb6 0xddc31586330d52 0x10aa569c27508f6) (w 0x2b4c1c783991562 0x1cd455d873313ee 0xb9c3a284a114de 0xb5417184bd05d6)) (q (w 0x13cc39c87150e62 0x34419484b5091e 0x1cf424f87430fda 0x29be26c8a968943) (w 0x2aec1598ac71485 0x1fb419e89fd14de 0x1d1421584b50652 0x10a42cb833f0e6e))) (q (q (w 0x344135835906b6 0x2b62521c73b0942 0x16c2563c3771156 0x12cc1f48ad38566) (w 0x3ec21a86f91206 0xe541cc86db153a 0x290c3998275158e 0x165c3a284c702b2)) (q (w 0x29bc23d84290856 0x1cdc19e89fd0e6a 0x9ac1ac835b067e 0x127c3a184a10e76) (w 0x12d406883290e7a 0x10f41ca8a989487 0xbe442c8377056a 0x186c545873304ea)))) (q (q (q (w 0x19bc33b86a90c62 0x290c18a84f10cea 0xcf439b89fd0e6a 0x1284135834b067e) (w 0x1c5439887ed08f6 0x123c279873b0e72 0x1d0c0688329096a 0x12ca24fc73d093e)) (q (w 0x4bc2b044a18566 0x11c233ac48708e2 0x143242cc487024a 0xf72521c52f0302) (w 0xbac2598a9d805a 0x2b1e19f826b05c6 0x2b2a303c60704b9 0x2b8e24f8ae189ae))) (q (q (w 0x178627885e10ad9 0x42c0ac848d1571 0xa242374ab989ae 0x11da573c47915cb) (w 0x13c240fc46f103e 0x1a7c53b4ae988f2 0x2bae10085e98bd2 0x12cc014802d01cd)) (q (w 0xcf41c2826b05c6 0x135c21f80d10e76 0x2bbe0d5820a95db 0x2bb41de834301a1) (w 0x1cec21f84d7103e 0x1cca578cae3093e 0x131a579c4cf1516 0x2bc41328ab91186)))))) (q (q (q (q (q (w 0x10fc26b881f15da 0x2ae6571849f0e76 0x1cec55c8ac70e6d 0x127c26b843f01a2) (w 0x127e1cc8ab081a3 0x15f255cc90304a1 0x164a563c5950a56 0xea452e8ae389b2)) (q (w 0xb0c55d4aed8b32 0x2bc613584d91132 0x28d4070809f0795 0xcac038807f01ee) (w 0x1cc41bb837b0666 0x1a7c31c87390e2a 0x1ab4349862f0d56 0x2bde481857095eb))) (q (q (w 0x10a44dd84050a2a 0x159439d8af5071e 0x1a6c39e82750b32 0xc6418a86a70d52) (w 0xec37c4af58d76 0x2bd41f083e905e2 0x39257cc3150d76 0xdec038807b1562)) (q (w 0x10a420289029563 0x10b4078890295f7 0x10b257dcafb05ca 0x15c41f083e9158a) (w 0xe3c4dd851515f6 0x1cec17e803d1562 0x1a6c13a85990aca 0x1a4c31786a70d52)))) (q (q (q (w 0x1abc33b86210d5a 0x2ac63f6873d0b1e 0xfa44b780fd0df1 0x2bd457c86bb07c2) (w 0x1cec135858f1562 0x2d40704ab18fda 0x2be605a80e295eb 0x2ac257ec6bb007e)) (q (w 0x1cb439a85930ffa 0x2bc44fb87330b32 0x2ac60688aed0e76 0x2bfe16383f307ad) (w 0x9ac5588b018e6e 0x100c5634ab18e76 0x9ac5588b038e8a 0x2122558c0d10e76))) (q (q (w 0x28d41e54b058172 0xccc19580790146 0xddc1bd86db0df2 0x1cbc1c783b9080a) (w 0x3dc57e8431085e 0x1cc418a83190d76 0x18e42cc87390e2a 0x1a4c31786ab0d3e)) (q (w 0x28540724afd8d5a 0x1a4c317837b00e2 0x188417e803d0d5a 0x2c1e13a86af0cee) (w 0x26ec584c5150ae1 0x2bf4583838f15f6 0x9d42cc85650e76 0x163c35386a90d36))))) (q (q (q (q (w 0x1aea57ec7ed0e7a 0xc542178b0781fa 0x2c3619186ba9617 0x2c461c78b0f8852) (w 0xbe41e18b1386ee 0xf841f486f91616 0x19dc317862115fa 0x163c35686af0d26)) (q (w 0x1cf413a85990fda 0x2bf605a820e8c5f 0x21245148185094e 0x9ac31785990b26) (w 0x2bc439989f71562 0x2c0457687350e76 0x9ac581873b04d6 0x10ca317c0d10e76))) (q (q (w 0x972219c315160e 0x78c36d4ab18c12 0x12bc014830e95db 0x2c0e26c82c30636) (w 0x1454585c4350a15 0x1a3432b87ff08b6 0x1a9c35686a90d26 0x68429f4b1588f6)) (q (w 0x203258bc50b0a26 0x2c5c21a874303c6 0x2a9258cc73b0aca 0x2c64136838d010e) (w 0x1d0c23d87ed081e 0xeac36d8b010e7a 0x2c0c3998a5d071e 0x18bc39d826b01a2)))) (q (q (q (w 0x214c405853e9607 0x1ff442481850a1e 0x196433b86af0b1e 0x2bc4399827508b6) (w 0x1d0c23d87ed081a 0x159458b84350e7a 0x2c0c39a873b0c5e 0x202e39d826b1602)) (q (w 0x28fc043828b0719 0x78c07582509603 0x1a4c3568b009607 0x103c1c785490d22) (w 0x1454571873314ba 0x34444485970afa 0x1d0c23d87ed0e76 0x202c3a2873d0c5e))) (q (q (w 0x22d616388b49603 0x28fc21a8a291091 0x1d0c58a880f0b1e 0x9d428a85971622) (w 0x22242cb87330afa 0x2c0439a89fd15e2 0x202c3a288b50e6e 0x1cec135873d01a2)) (q (w 0x942317c62f0fda 0xea452e480b928a 0x25d64ba825c916b 0x1ff251fc6490c7d) (w 0x2a1c3174b018982 0x2c4605d83de950f 0x26ea557caaf0c41 0x13642554b198e76))))))) (q (q (q (q (q (q (w 0x20c258dca5d153e 0x29cc39e48318fda 0x20c6418873c94e7 0xe640f189031141) (w 0x28f419380ff0db6 0x10b4074842904ca 0x9945378592963b 0x29be317836706c6)) (q (w 0x1cb258fc3a10c5d 0x1b6c0ee84c18982 0x203458a83b30b1e 0x132426c873304ea) (w 0x142c21a850f0e7a 0x2c7c39a8593071e 0x29bc54387430c5e 0xdec0d984c0962b))) (q (q (w 0x196433b8631101a 0x132439e847b08b6 0x1cb411f872e8367 0x3940718081016a) (w 0x10c418a82fd007a 0x6cc1cc86db01ea 0x196433b86af0b1e 0x116c32b86930c3e)) (q (w 0x1cf439a827508f6 0x15f20d9c4c90e86 0x6cc28744c187fe 0x1364399850b086a) (w 0x29bc54384d914ba 0x9d453941b3962a 0x6ce0d985928c3f 0x27dc406c3a114b9)))) (q (q (q (w 0x18bc0d98ae314df 0x2c565808a728367 0x1cd439e874304ea 0x6e41b9854e963f) (w 0x12ba1b9c72d128a 0x85c0fe813d05a2 0x17c41b981850e5e 0x1aa4300868d0bca)) (q (w 0x2c042c786a70d66 0x1cf458a87ed08f6 0x1ccc1b9c16f0b22 0x143c2858435163e) (w 0x3443a181b30e6a 0x165c3a245e5950e 0x12aa2f2c1b30bca 0x2c7e25685f18062))) (q (q (w 0x2c8604080f515e9 0xe6442487fd0db6 0x2c7c21a880f14e6 0x2c8e39e873304ea) (w 0x2c9625d83e70ad9 0x1a5c34d860304ba 0xe54353864b0d52 0xdcc418858f087a)) (q (w 0x1ce438a87311602 0xdce3f6848f09e6 0x180e4248b210ff9 0x7444a28119038d) (w 0x1a3432b854b08ba 0x1a9c35686a90d26 0x11742e6811c8caf 0x1aa430486530c8e))))) (q (q (q (q (w 0x1a34139827b04ba 0x2aa42a4880f0976 0x8f430186db0732 0x144c21a86570b1e) (w 0x1fb423d8b2306e6 0x34439c87150e62 0x1cf454387430696 0x1d1428a81b30b22)) (q (w 0x1cd42f2862f0a62 0xdce2f481fe84f7 0x142c28784351629 0x14162828b1a8b9b) (w 0x29cc2f4c0870ff9 0x17342828513086a 0xe841c4838704da 0x2a1c3a1862f01a2))) (q (q (w 0x1cf43f68a688a0b 0x9ee282827a8c13 0x14164a281e31505 0x206c39982750b99) (w 0x152a2e6c73d07e2 0x19dc34686af1536 0xbe430d86210d52 0x186e39e847b09aa)) (q (w 0xc54310ca150855 0x1ccc39e82750c36 0xd9c1eb881b0566 0x1d0c31785e50a2a) (w 0x1cd413d8737150e 0x17941b185cc8bcb 0x2a1c3a1862f0e6a 0x29722e6c27b0e6e)))) (q (q (q (w 0x17341d083f11036 0x9ee317827b0e6e 0x27f42e6c3f11035 0xc3c21380e28bcb) (w 0x2a7c257802d0052 0x29bc2f285910742 0x18bc06881b304f6 0x9ee04f83c88367)) (q (w 0x17962c78a310791 0xd84218461b8146 0x29cc3a1462f885e 0x1ab6444857c8caf) (w 0x160a357c27505f1 0x135c2f84a318b2e 0x6cc2f8c8e5087e 0xa1c1c341b381a2))) (q (q (w 0xd641ad8a969507 0x2a1e0d984d904ca 0xf2431f890f15bd 0x1ccc39b840f013e) (w 0x243e04f80e08c7f 0x28d254bcafd1091 0xf1c1e485210142 0x1a7c34d86390ae2)) (q (w 0x9e435386ab0d52 0x1cc4539858f04e2 0x103c39e87390e2a 0x2a7e01380e49537) (w 0x2a5c54d4aa981c2 0x101439b86f9156a 0x132419483e107e6 0x142421a84d90e66)))))) (q (q (q (q (q (w 0x140c3568745094e 0x9ac06885910366 0x2c3a54bc73b150e 0x2d45084a9b8b22) (w 0x132439d8aa51092 0x2a960e4872c9423 0x1a342a781d103ba 0x28442c786a70d52)) (q (w 0xe3c1c083ab0db6 0x1cdc20783431536 0x142426c87330992 0x9ac39e847b0366) (w 0x284654b873b150e 0x196433b86311625 0x1cd44fb82750c12 0x9ac54b8a110682))) (q (q (w 0x1ccc39e8329150e 0x16440d9843509b2 0x2b4439b46598e76 0xf74582858e8cef) (w 0x1924358867707e6 0x27dc13a83770c66 0x19c41c783590e6a 0x19643a189bb157e)) (q (w 0xca439d8503094a 0x1644264873d0366 0xbe2319c4d90e66 0x2a1c1a14649955e) (w 0x282410546598366 0x19de20288490296 0x2212358c8ad06ed 0x83a442c73d0aca)))) (q (q (q (w 0x22b642483cd013e 0x22b4508c1e31141 0x1ffc34886930c76 0x28c428a85070422) (w 0x1b6c44287450d5a 0x3a43a1838f0756 0xb7c4b78ac10852 0x34425882b305c2)) (q (w 0x1644264873d0652 0x1ccc39b840f0c66 0x196419e826b09b2 0x202a348c73b0366) (w 0x28c3978afb030a 0x1a7c2fa86390792 0x163c35386ab0d52 0x132421880e91602))) (q (q (w 0x1be417283e10b22 0x2aa231cc403080a 0x1d0c31c83810832 0x9ac1948507157e) (w 0x18e639b873b067a 0xf84194863f0ced 0x103c34886390a1a 0x18cc26c87330e6e)) (q (w 0x6cc32c833d04d6 0x2bec2b8463f8e76 0x164435386a90d36 0x1a6c57b46778e8a) (w 0x18fc33b858e8d27 0x9ac20183e10992 0x143428a873b067a 0x1cdc20786590c72))))) (q (q (q (q (w 0x18cc0d984d90e66 0x20c40e487fc8c7f 0xe041d4874310a6 0x143428a863f071e) (w 0x103c31984030c72 0x9ac26c87330e6e 0x1cec0d98659067a 0xeac55e86da8c73)) (q (w 0x1d0c23d8b0f071e 0x132439e8507157e 0x9ac39b840f0b22 0x10ba31fc73b067a) (w 0x54c4244677961a 0xe3c1d487431062 0x18fc28685151536 0xcf413586910c72))) (q (q (w 0x1cec39b840f0cb2 0x18cc26c87330366 0x18fe1f98b0e8c73 0x12c232cca7506ed) (w 0x9ac16383f3153a 0x34439d8639067e 0x20fa319c6330366 0x194c1bc845d00e2)) (q (w 0x153c34686a90c56 0x180c36d839903c6 0x16643a1847b0ffa 0x143421a858b0b26) (w 0x18cc39e83291602 0x6cc39d826b06ba 0x3442848b1e8c07 0x1ab2315c1b30c66)))) (q (q (q (w 0x166432b46398b2e 0x1cf413a86538b26 0x1a4654584288caf 0x2a2c561802b0621) (w 0x19c43a18a7304da 0x27f439a86570e66 0x18ac28684350e76 0x1cec135835d0c06)) (q (w 0x27f439a86330366 0x4c6098801c8c07 0x14ea29cc4570a71 0x115c29e453b88ae) (w 0x18ae22b88528a7b 0x131229fc4570a7d 0x114c24544c588aa 0x1236229848c8917))) (q (q (w 0x130a263c455098d 0x115c4b144c388aa 0x1a7e1b389ca8caf 0x149a0a0c1030281) (w 0x94c13f4527889e 0xafe12a82be84ff 0x120a15dc2550575 0x113c29444838896)) (q (w 0x149622785248a53 0x4720bcc10502f1 0x95c19b411d8202 0xce612b8338866f) (w 0x47a09fc103027d 0x94c13e411f8202 0x10ee083843a84fb 0x10f221cc1070871))))))))) (q (q (q (q (q (q (q (q (w 0x1384486443d820e 0x1aa627087f08d4f 0x213a355c04b1379 0x4140bd47f1847a) (w 0x5ee2008a3c820b 0xaf2405c04d1369 0x8fc47042bd84aa 0x213e12a8a34907f)) (q (w 0x12429c25713c9 0x169400245a38b46 0x162cf80048b4b 0x4222cfc5b90211) (w 0x16f408445b98b76 0x4262df81088b77 0x104a12ec60504b9 0x1acc2c744138c8a))) (q (q (w 0x16de30085b68b1f 0x17122dec6970c95 0x1a5c2e845bf8d2e 0x174634c85da8b8b) (w 0x16e22edc6990c4d 0x1a6412e45b98d32 0x1806345864c84bb 0x122e4c68b0b91)) (q (w 0x1a2c2dd40058d16 0x181634586068b77 0x4222e5c66d0b95 0x191c30741098cda) (w 0x183e32386168c0f 0x2ac22d1c6470b45 0x17cc2da46178c8e 0x173e2f985ce8b6b)))) (q (q (q (w 0x16922ebc5f30bad 0x96421d45a58be6 0x10e612c84388877 0x10ea21ec2590879) (w 0x112421c443b8892 0x10f6224843c8873 0x2722222c4510889 0x115c34f45f388a2)) (q (w 0x19162cb8a208c4f 0x180a323c4db0d55 0x6cc135833d067e 0x17a44e246038e76) (w 0x192e58087fd0686 0xfcc1638b0507b9 0x164a326c2650c96 0xe4430b466d8c66))) (q (q (w 0x1a5e1bb868b872a 0x220c21e88a90c9e 0x19b42cc874314e6 0x123c27987310e72) (w 0x180c32682d50652 0x1ccc26a82750366 0x1cec4fe873515e2 0x1a6630182650e7a)) (q (w 0x1cb234fc8e714ed 0x13418741cb8396 0x1ccc18d82c30d57 0xb2c25546b3881e) (w 0x28442742cb8a12 0x10141e383c90df2 0x221638a873907c2 0x9442b4856b14a5))))) (q (q (q (q (w 0xd54442842b01d2 0xe2c282854f0a96 0x29cc136827104f2 0x1ce4165850d086a) (w 0xb5419487150e62 0x29dc473880108f6 0x220c3fa858f0bfe 0x1acc32687ed161a)) (q (w 0xeac52745698e7a 0x9b41854885871e 0x10d41618a73115b 0xb2c2b4850d0e66) (w 0x11ec44187f5110a 0x19343f6873d161a 0x1f9c4a242cb8d66 0x1454315854b0a0a))) (q (q (w 0x220c3fa88850596 0x16643a2874308f6 0x99439e866d0b2e 0x1acc06887ed0c9a) (w 0x1a6430186330366 0x1ac43ff42cb8e6e 0x12ac21a86528ad3 0x12ac50f89f7058e)) (q (w 0xd04163873515e2 0x1cec319864d0596 0x180c13281b301a2 0x180e26b85928597) (w 0x10fc255803111c9 0xb2e16584d701a2 0x1aba319ca8b09c5 0x18cc214464d8572)))) (q (q (q (w 0x1104285836306ce 0x1d12319c5910596 0x13c425a84b70c72 0x1cfc268873b08f6) (w 0x134432646538596 0x19c432987428c9b 0x1cfc2688aad0b5a 0x1cec135835d0596)) (q (w 0xc54580866d8e7a 0xd744fe84290a1a 0x18cc1ad833d06b2 0x9ac16584410b22) (w 0x239c30e46338e76 0x1a6632687328ce3 0x142a357c0a31555 0x164a358c2cb0882))) (q (q (w 0x9242a546338c66 0x22dc346856f0d67 0x280a3f3ca771002 0x152c39686950ff2) (w 0x1c428280870106 0x12dc3f389fd10a2 0x5bc28a8b0108f6 0x144c28587450e86)) (q (w 0x110431985970b32 0x1cec135873d09a2 0x19b2428c2cb0e7e 0x127c56c466d862a) (w 0x11ec33688010856 0x166428687431602 0xd7439a89fd0c66 0x21441ad833d06b2)))))) (q (q (q (q (q (w 0x1cfc39e84d10882 0x18ce39d826b0596 0x23ec0ff89530add 0x2c0405c80ad0e5e) (w 0x14542988745096e 0x144c285809f02de 0x9ac319833f1432 0xb2c39f84410e76)) (q (w 0x19b658085108c67 0x2146165844114ad 0x101421783150ca5 0x16b443a86af0df2) (w 0x1cfc2688aad14ee 0x200453246538596 0x7744ee838f110b 0x103c507873291c3))) (q (q (w 0x2384396490d8e6e 0xb9c21748e1830a 0x194c3a284030d5a 0x1b6c48688e10e5e) (w 0x1cec4ee83ab0702 0xb2c39f873709a2 0x194e132834302de 0x194a356c21504a1)) (q (w 0xb2c220850d142a 0x1ac439e88510c66 0x21460f18a3a8ca7 0x1a62329c6530e85) (w 0x3c421783150636 0x21d435786f9080a 0x13445568a7710da 0x23861d483428d33)))) (q (q (q (w 0x99432986b11632 0x100c58746538c66 0x1ac6132873b162e 0x1ac24a9c29710f5) (w 0x1ac616586330882 0xc6c418840f0e65 0x25be50a842e92c7 0x2c5c2018b0112c6)) (q (w 0x994220873b0a26 0x1d0c28a82cb0c66 0x1cdc32986b1071e 0x1c40418a028d63) (w 0x1cb440089fd0712 0x16bc357872f030a 0x1344352869b0ff2 0x1d1439f87370e7a))) (q (q (w 0x144c580816f0a56 0xb2c32986b10882 0xf8420286f91292 0x14ac3a285150e7e) (w 0x18cc16586530d62 0x1cd4557864c936b 0xc6c3998a5d081e 0x13444da8429062a)) (q (w 0x2c0439f87370e7a 0xb2c31984410a26 0x26f6139887a936b 0x20d41bd832b03aa) (w 0x614396807b06f2 0x1a64419872f151e 0xee439a89fd0db6 0x2c044da838f0752))))) (q (q (q (q (w 0x1cc439c851302de 0x1cf426884410e2a 0x1cfc39b863305aa 0x1ac429587450596) (w 0x2a8c2b841d58ca6 0x233234cc3e1080a 0x55c11c46b18c4e 0x754132864a936b)) (q (w 0x20042fa49c98c66 0x15c43f983c89397 0x29dc34d88e713cb 0x28544ee4a039002) (w 0x28c60fd84989443 0x1ac251aca210c65 0x258c0ea896f0a0e 0x28d41c789c90e86))) (q (q (w 0x18cc39b86530a2a 0x27f41c0890c947b 0x1d1434c869b1002 0x25bc39d84191112) (w 0x1d0c4b18a3d0e5e 0x1cdc319873d09a2 0x75428a82cb0e7e 0x28d41c789c90ca6)) (q (w 0x9940ea8a3511c2 0x4640e641d58c66 0x117c0e889450a0a 0x182c14b82910a9e) (w 0x148427885a70686 0x19bc34688110a46 0x1ce44008aad0fce 0xa5e23d87150e62)))) (q (q (q (w 0xc6c02682c5061d 0x192c14b840f0e66 0x1d143a18b17096e 0x7542c885970b32) (w 0x1344220873b0e6e 0x994165873f0e7a 0x1b6a0eac63305aa 0x160c10880f51422)) (q (w 0x145439d8743162e 0x1cba14bc0e90a16 0x29dc43a80b912aa 0x14ac560874513ee) (w 0x10bc214838f052e 0x2c0416082e305be 0x144c1eb809f02de 0x13442208a270a16))) (q (q (w 0xfcc132873f0e7a 0x192e16483dc852f 0x1a6642486538172 0x75431988e187e6) (w 0x251607a83ba921b 0xc6c39982750cb1 0x134186465989a2 0x9d439982c112ab)) (q (w 0x196453a837704da 0xc6c4b7465989a2 0x18fc1c7865913ee 0xca41a08735121a) (w 0xb2c39e873f052e 0xa5e31981d507e6 0x2b64291868b0b81 0x1cc439c88010fce))))))) (q (q (q (q (q (q (w 0xb0455d463f8e2a 0x10ac1c783768cb3 0x9d4419863f151e 0x1a6432c873313ee) (w 0xd0423d8735161a 0x2c5c3a184b70652 0x16442cb85990e8a 0xb540ea83f3052e)) (q (w 0x110439d863304ca 0xb2c39f873d09a2 0xa5e3fa854e83ab 0x285a319c7f90371) (w 0xd74289465986b6 0x27c07146998a1a 0x28fc17d83cb007a 0x134c556883310da))) (q (q (w 0x25ac31b490d8572 0x134c15c8963955a 0xc44015830a9393 0x285e26e85929423) (w 0x1d144e48a358e66 0x2c0439f8737086a 0x2a0c39949c98a1e 0x272451ec40f13fa)) (q (w 0xd6c1b386590e6e 0x27261b083f107fe 0x2c0428783631529 0x1cec13589c905e6) (w 0x1d12527c2cb03aa 0x125425a84c10c6e 0x134c21a8aad12d6 0xbcc58e4a538572)))) (q (q (q (w 0x1874331863694af 0xe1c13682f914cb 0x1d0c18a8a570e6a 0x14c429684290e8a) (w 0x293c529851506c6 0x134c51c87370572 0x1cec13589c90e7e 0x293e21a82cb03aa)) (q (w 0x1604529c15b0989 0x258a260c4c1150f 0x28d24b1c73f1226 0x1922527c1d5149e) (w 0x295c39a838704da 0x28e426987370572 0x14b43a185150e66 0xd8c5808429062a))) (q (q (w 0x142c29886991392 0x1cec13581d5149e 0x10a454582cb0e7e 0x2724527850b06c6) (w 0xb2c0ea873b04d6 0x19241ac8a948c93 0x75439d826b1392 0xd642148a8b0596)) (q (w 0x1cec13589c90c92 0x1cda324c2cb03aa 0x27dc207833d1472 0xcf44fe4a4f8e66) (w 0x285c5274a57867e 0x75416589c90c92 0x18da324c73b04d6 0x10d415c85731252))))) (q (q (q (q (w 0x100432c87371206 0x1d1425b83e107e2 0x240c055820a9393 0x143c28a856f0422) (w 0x25ac58088490d46 0x1d1425b863712c6 0x11e43f346a38e7e 0x142c5728b010a2a)) (q (w 0x244c35184350d32 0x1cfc3a284b70e86 0x165c4b18744952b 0x7142384a978bd2) (w 0x20d43f3872d08f2 0x142c28a816f00e2 0x141454b84350d32 0xae454a83890bd2))) (q (q (w 0x244c2c88a390e6e 0x1d1425b85990e86 0x19242cb87331392 0x1cfc0ea873b04d6) (w 0x8c0654a978596 0xfa410786f901e2 0x28fc1e683c7013e 0x18dc4b186691092)) (q (w 0xca439f84350a12 0x8c144881e8047 0xcf41af87370572 0x16642c8873b067e) (w 0x165c39989c90e8a 0x2a6e165873f03aa 0x1cdc1d082b91529 0x272454d8a39152e)))) (q (q (q (w 0x754165873f0e66 0x165c2c8873b04d6 0x15ca54ac6490b32 0xd9c481850f0d3a) (w 0x1a763a283e10802 0xc3c23580d9039d 0xacc545842b0616 0x1ff428984350d46)) (q (w 0xacc355446b9602 0x2a6e5458591152f 0x296454ec5a70ca1 0x1c5439c84350876) (w 0x200434d85f509e6 0x296454d86a294b3 0x11ac545842b01d2 0x12dc34e859108b2))) (q (q (w 0x165c489873f0e8a 0x10d454b86a28d3b 0x1a7421083630a16 0x2be234ec5970b22) (w 0x8c159830f084e 0x2c044248699009a 0xd6c2cb87450b22 0x1a7419f873706be)) (q (w 0x15bc2a2825094b3 0xadc09e863f05de 0x10d42848023092e 0x200434d85f5096e) (w 0x244c39f8aad12d6 0x127c1bb402381d2 0x10ac011881f04da 0x296444188a91516)))))) (q (q (q (q (q (w 0xd641af87370e6a 0xca419f835b067a 0x9ac0ea8a950d3a 0x1d0c48985910e76) (w 0xb2c2cb87450b32 0x272452740238c92 0x27f21afc73f0e66 0x18fe1b083f11506)) (q (w 0x2a0a34ec8f113f9 0xd7c31f869d0742 0x19242cb802314ae 0x1cec13581d50596) (w 0xd7e439893e8047 0x28c2b988770795 0x207a31fc21b07d2 0x188c21a82f904da))) (q (q (w 0x134c39d883312c6 0xcf454146498e7e 0x24fe240887a8d3b 0x2c2a414c82909e1) (w 0xca42d849c98652 0x101435889030a1e 0x1ac62b2802307c2 0xae43588b0d0c41)) (q (w 0x12dc42485991602 0xb2c39f80231442 0xc6c17086aa8d63 0x23b602688ec949f) (w 0xc6c527846b0686 0x28842c886b10e66 0x8c13281d50596 0x15ca235c565077a)))) (q (q (q (w 0x1ac6439869b0442 0x2c5c33084350929 0x16c42b983290d36 0x1cec1f084051206) (w 0x1884527c56504ca 0x28842cc84b7161a 0x1cfc01184d30572 0x240c54846218596)) (q (w 0x295e2b283e1080a 0x1be448183e91521 0x295c2158b070aca 0x1ccc18d8913096e) (w 0x1cfc011846b0c42 0x10cc37c446b8596 0x295e21a8ae68c43 0x19b252cc4b7149d))) (q (q (w 0x18dc2b684350a2a 0x19b625b8663116e 0xbfc18c827710a5 0xf4336861d05f6) (w 0xf2c194809f01c6 0xae438a8739078e 0x2a561a1850a8cdb 0x15b421a8a978a2a)) (q (w 0x21cc4b5869b0c6e 0x1cd43368a9b8c7a 0x12dc1de82d504ca 0x19b620c83e10572) (w 0x8c33683a9149d 0xae425b891308d6 0x7542c984dd0e66 0x1a8a336c2cb0e7e))))) (q (q (q (q (w 0x1cec1a18b17086a 0x159401182650596 0x1a8c21a8512949f 0x15941e38b010652) (w 0x2a6c1f4873f0572 0xfa401183bd04ca 0x164c26e87330572 0xb2c39f84b703aa)) (q (w 0x143c31581c88d47 0x1ff45808329010e 0xfa42b28265078e 0xfa435183a90d62) (w 0x1ccc15c84b708d6 0x8c0ea859309ba 0x1b2351c2cb0e7e 0x1ac606580cf0352))) (q (q (w 0x2a6e35880ab1091 0x2a6a551c0f10772 0xba45518a4f0756 0x1a8c37c80f1085e) (w 0x137439982b90cda 0x9940ea873f0b26 0xb2c23583bd0046 0x17a454f899e8cdb)) (q (w 0x2332351c4250686 0x1a8c287853f0356 0x19b42cc88491602 0x15941de802304ca) (w 0x3f4217466d88d6 0x1aec351c4050646 0x4f44f348cd8df2 0xf2c24c8a01013e)))) (q (q (q (w 0x17fc43986611476 0x3ac2b986a50d36 0x29641dc86db0442 0x12dc31f872f07d2) (w 0x11ac01186770e7e 0x2854165866d1226 0x2334165873f0572 0x23360ea8a350046)) (q (w 0x28061f482211521 0x1cbc09e8a4b0419 0x10d41088217092e 0xca41e18b170ae6) (w 0x1ccc185826d06ee 0x159439d82b30572 0x207c194883a946b 0x18dc41dc435162e))) (q (q (w 0x198c45b8a8f146a 0x1cec39a8a771066 0x1ac251ac4b70aca 0x10941328037806e) (w 0x28d405483ab082e 0x16642108a010df2 0x9940ea88cd0b22 0x244c235838f0046)) (q (w 0x19b4165873f096e 0x19b6194850e88d7 0x9b423c811908e9 0x2336586802288eb) (w 0x165c011840312de 0x2762235c46b0e8a 0x12dc54849d982de 0x2072500c73f1226)))))))) (q (q (q (q (q (q (w 0x198c24a481d82de 0x10bc1328ace946b 0x1cdc46683f30852 0x1be2527c02308d6) (w 0x18dc583866b06d6 0x1d1458b843501d2 0x2282335c73f0e76 0x18e42c185150422)) (q (w 0x78c15982e30cd6 0xeac1a086db07ae 0x10a4074838f149e 0x994165873b085e) (w 0x11ac39b88e107e6 0x19ae46687430046 0x10ec18c82bb0929 0x169c32886190c16))) (q (q (w 0x7841f5854509e2 0x240c51d85730ade 0x1c5439887390df2 0x15ba2a2c745096e) (w 0x125c09e82ef13d6 0x1ccc21a850904de 0xddc136830b103e 0x1ce439d83d70652)) (q (w 0x12dc3a187150e62 0xacc41d896293d7 0x198c39a873b13d6 0x20cc5478a77116e) (w 0x20ee489873f0e8a 0x1b6c07480fb0a89 0x20ec1c783990856 0x198c45b85f50cde)))) (q (q (q (w 0x13cc39a8a771002 0xb5413281d508b2 0x11ac39b88e107e6 0x164446687430046) (w 0x1cfc33585971226 0x2cc39745458596 0x28ec12886f9042e 0x23360758ab29077)) (q (w 0x258a41dc1e31076 0x2c5c15989eb886a 0x1d142a2834107ae 0xb2c39d866b0b2e) (w 0x1cdc47083f304ca 0xf6a165c02308d6 0xfcc4b745458652 0x1cdc1658599161a))) (q (q (w 0x23b2165c02308d6 0x103c39984dd0636 0x27da235c73713fa 0xb7c18d83d70682) (w 0xb04355466b87e6 0xf5a470c9f709ba 0x2384527c3410592 0xb2c23583f30cd6)) (q (w 0x2002011c1d50046 0x2a2c2a58a6f048a 0x15c434d86a10fea 0xd6c20083e11206) (w 0x1d1401187410a2e 0x1fb439d826b07fe 0x213a0eac73d08f6 0x19c41e34245866a))))) (q (q (q (q (w 0x11ae13682f88597 0x152a0eac1d50e85 0x1a843fa80f515da 0xf8421889030ae2) (w 0x1d0428b840106c2 0x9ac1ff87450046 0x19ae39e847b0e76 0x78c36d80810131)) (q (w 0x1fd43fe854b03a2 0x15c434d86a11002 0x1d141f0841f1206 0x10041b483610cd6) (w 0xffc3a287410a2e 0x1fb4011873b04d6 0x2ae2335c73d08f6 0x152c07486950bfe))) (q (q (w 0x1cb440581dd0862 0x260c04180870db6 0x19ac2c68a6f13fa 0xfc41ad840106c2) (w 0x1d1401187410a2e 0x11ec39d826b07fe 0x17fc128466b8e7a 0x238643b83c88ce3)) (q (w 0x29662f4850504a1 0x7563a181d50cd5 0xae42b68877078d 0x137439f8733096e) (w 0x1a6c2b8466b89ae 0x29be335859290ef 0x17a4548c4cf1001 0x2a0c4c98a9b8e66)))) (q (q (q (w 0x1a6c53783310e6a 0xf8439d89030ae2 0x10041b0841b0e8a 0x145c1f8873706b6) (w 0x1d1401187410e86 0x75439d826b07fe 0x1cd452c83889547 0x1a942ff8a6f0662)) (q (w 0x10c407489030ae2 0xdf252cc7450a2e 0x207c070826d00e2 0xf2427d809f086a) (w 0xe22537c73b0662 0x29bc39a8a831536 0x1a6c4558873123a 0x164420f89030ae2))) (q (q (w 0x1d0c28b83e114b2 0x2a8c3a280230e82 0x1cdc200835b06c2 0x1cec13583ff07e2) (w 0x28f439b4a5983aa 0x10d425a8b1e947b 0x19fc34d84fb0ada 0x2a6e1e4863b10e6)) (q (w 0xd840ea8a3d14b1 0x1cec13583f106b6 0xae451a861c83ab 0x1cfc21b84b70c9a) (w 0x28d639b8733163e 0x9ac1b383611375 0x29660ea85990e76 0x16c625b82b90b61)))))) (q (q (q (q (q (w 0x135c26e873f0e66 0x2a8e19889030b26 0xe1c232c4650b25 0x2a8c3a24aab8e6a) (w 0x156c2cc8aab0b32 0xffc1b083e114b2 0x1cdc200836706b6 0x1d0439d826b07e2)) (q (w 0x29660ea85990046 0x29644fe8a3d157d 0xd9c1ad83f106c2 0x7560ea873b04d6) (w 0x15c252cc9cb04a1 0x238610d80a311c2 0x22ac439891d14dd 0xa341884a6f8d36))) (q (q (w 0x13e41e44aa38056 0xbe2357c5710d5e 0x209e26784f1104e 0x280c49e816f09fd) (w 0x12844134a0394ee 0x2c7c25a84c702b2 0x1cf4221847b04ea 0x9b434b44a18e66)) (q (w 0x10d421c881f0c9e 0x20cc49e8a8f09f6 0x2a4a34bc45914ee 0x754214842d1516) (w 0x8845378570904f 0x29be3a1851707d2 0x2a4e42480ab140d 0x200434b869b1649)))) (q (q (q (w 0x133c53786f91526 0x1cec39983270942 0xcc424787310e72 0x165c3a285170b22) (w 0xc543a180230e82 0x209c0ea842b1516 0x27c54d44a1942a 0x17a41c480e10652)) (q (w 0x8842b8869b1002 0x11ac1c3469787d2 0x2a6e19483c308d7 0x131c0ac82ef0add) (w 0x5bc21a8b1f096a 0xbbe3a284ff09f6 0x87c25d893f0a95 0xe242b8856d0a0a))) (q (q (w 0x188c17783291536 0x20cc346869b127a 0x1be4549880114ee 0x1ccc19384cf0d2e) (w 0xd2c38a87310e72 0x145c2c8873b04d6 0x8c3a085970e8a 0x1a5e0ea842b062a)) (q (w 0x17a41c5830701c9 0x2a6e0ac84c6927f 0x2abe2558aab8966 0x7542158a8b0d2d) (w 0x1d0c41384a10e6a 0x1a5e51d8ac48943 0x3fc2ff88510db5 0x8842b886bb0d4a))))) (q (q (q (q (w 0x2146074851707d2 0x28542504ab1958a 0x2ace40f873c8943 0x1be255ac1d50859) (w 0x28d4549873d14de 0xef40118741064e 0xc542cb87450b22 0x2b9439e4a359516)) (q (w 0x11e423d8a8b14df 0x164439a8a350fce 0x1d042cb87450a2e 0xc9a51ac7430046) (w 0x17a449f80e5007e 0x1ccc15c8648927f 0x1f9c23d8a8b0e7a 0x10ac18a8a35127e))) (q (q (w 0x1644489844503aa 0x8c3a085170986 0x165c3a284b70e86 0x2854250873f104e) (w 0x15f425a84f08943 0x145c31887450b5a 0x11ec13a856906ee 0xde40388aa88987)) (q (w 0x19262a6868d1156 0x136439e84c30e65 0x15f40ad896709ae 0x192428b87450b02) (w 0x10bc2c9831503c6 0xd8c1c781d50b16 0x1cd419883b30db6 0x1d0439d826b0742)))) (q (q (q (w 0x1e449c44c38046 0x2a3c28d837900ea 0x1cc439c8833145a 0x2bcc0f183310e2a) (w 0x1b6c1c781d5085e 0x9ac1d087350766 0x130c01187410e76 0x73c40f89c08987)) (q (w 0x5bc21a872d0392 0x13ec038807b04da 0x24741bc837709fe 0x145c2a6868d1156) (w 0x16442cb874503c6 0x1b6c1c787430986 0xe8439a83310766 0x1d0439d826b0942))) (q (q (w 0x16ac2a644a18046 0x130e28b83e90442 0x12822d5c4c90b25 0x145427d44a1942a) (w 0x13ec52b85488c93 0x12544b58630927f 0xae413a843706ee 0x2a841ee49678662)) (w 0x75450a8b051383 0x1ffc48c8636946b 0x1cda48cc517086e 0x51ac4a1146a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652358),(17,16309092526),(27,66498742421617752537251992),(104,1094505017351143598),(130,4206308038458818846738),(132,220458792681506),(142,161631833481222),(143,161635054706694),(152,109962371203209),(155,1153058410180837545),(159,19998916651),(160,19999309867),(188,11289668611578937106450),(189,1153040266158522525),(190,34458075469069042502090770),(217,1094503916161794222),(229,6789203555527439859766),(234,121509726716078),(288,299616552414600992929029488720),(290,19109680905699008494701080303833989126),(302,14499591248083033849922),(317,12765845008632473411666),(318,12027664488512367419398),(319,12027736550504451858438),(331,1896081970556502072),(349,1486237360290627659),(350,32039412254177977467813894),(351,1486246157188956235),(357,12359741918334014865482),(375,63145834915330574637974969464115847250),(384,7969961829225159319755),(398,9482612856018315649166),(411,12470404365078758055954),(412,12470512451469814947858),(431,1562817797355700284),(437,15975443351874511831069),(439,309521584070567438007828676663),(440,3039591),(441,33248928306544325905760282),(442,284759458296147542561427701798),(466,1026940026482163865),(471,9335047884785880612942),(503,247616118703174372530829410332),(521,1765463286772056142),(537,9445723876416245964881),(540,194620672491619),(541,194621209362531),(542,194621209395299),(544,15705358563),(545,16242229475),(546,16242262243),(562,140753126613191),(565,6774859662704140138122055929946186),(566,9445773416014898585750),(570,1071983711954198567),(575,10335928353),(577,1621361843598311496),(581,128108541313192),(582,136355079848104),(591,783714853969403991),(592,9150503904846761672795),(608,77380587606844530918858956),(609,37783396492986990253768733),(610,130307833036972),(611,138554371571884),(642,968369587530702905),(658,13724918087124272185396),(659,13724936101522781667380),(660,13724936103172250435636),(668,1135043461982863572),(669,1117027414004367540),(670,1135041812513849524),(671,1135043461982617780),(674,120960977158227),(692,299616552156283516705145765958),(711,237501894344766),(717,1751936541212688390),(718,8781686124661679145102),(719,213311967100962),(720,963869287847886934),(721,1823994135250616326),(722,1842008533760098310),(723,224856839192610),(724,1117021357562339383),(725,2097263),(726,3481969),(727,3547451),(728,309517352055422027111600873532),(730,3350811),(731,3547421),(732,216060746170402),(733,218259769425954),(734,3187043),(735,3186983),(736,222108060123170),(737,1071970522513096870),(738,3186987),(740,3252519),(741,3285287),(742,1058466323251216591),(743,3350823),(744,3219763),(747,3350827),(748,118209782169742),(749,3219795),(751,3383607),(752,37783212003037601944272976),(753,3449143),(754,33248928441669358700707866),(755,3383611),(756,118209178165311),(760,133606502392039),(761,16040878255),(767,3547457),(768,3252579),(769,17181794535),(770,14647165200672710262850),(771,3318087),(772,13208904680355966763078),(773,15052993570294320398402),(775,3318091),(777,247615211787421711076870914114),(779,14942313105852063088706),(781,272375221794155386476199108637),(783,4665385048547362023869695761440830),(784,9445723876416245342236),(785,3514703),(786,3187027),(787,136355885326525),(789,1135043461982617785),(791,140751784247456),(793,15975159621799385645078),(795,1630371791766306890),(796,1139544861982884040),(799,37782916783065480691146781),(801,8781695141208057634991),(802,139104597270716),(803,15772016806),(804,1666466560019808338),(805,120960977576090),(806,826976288808761382545797021775),(809,120960977576123),(811,1117027414004408500),(812,133605831188693),(816,3383659),(817,3416427),(819,2231330005192241800838497230733354),(821,4848067876163784438734432936616018),(822,134156727500883),(824,1950092727538876448),(826,77380440005868694613459113),(827,1153042464644645024),(829,13651153631026661179442),(830,1711436585663029308),(831,3449203),(837,122408203798455938494070850),(840,1153042465383112878),(841,124528657363032060067741788),(843,96720485761256248545050656),(844,133605831123122),(846,8966158070098450620623),(847,190772650164286),(849,140751246958737),(851,13893066927),(852,932357836364963985),(853,130855844045002),(854,11806195462790361382941),(855,34714522342943714477983714832764706862653981827098),(856,66498742218954119836795020),(857,1693419988130267197),(1008,1094495120471548102),(1009,15436726383),(1010,1612349146718330947),(1011,309521584107528491697550639166),(1012,1612349146718330915),(1013,1026940026280878284),(1014,15436464239),(1015,3383655),(1016,1396182408629731366),(1017,102816283074587),(1018,3449209),(1019,3088705),(1020,3547447),(1021,8966189605742343676102),(1022,12215238719),(1023,1693419988130259032),(1024,227056533880894),(1025,207265324580926),(1026,1711436585663029307),(1027,1693419988130136089),(1028,1896081971361808439),(1029,141302076932303),(1030,8486470664938361307336),(1031,4464634540025912688710),(1032,3481959),(1033,15680227915243555700774),(1034,4464634540025644253246),(1035,1855549574715605048),(1036,7896035226496384286744),(1037,1058466873409683663),(1038,100615380738099),(1039,74962182506742967994745030),(1040,1094495670428688586),(1041,1026940026280878283),(1042,71939498959765728715653262),(1043,1153040265554493614),(1044,4058770142156770902078),(1045,14765744335),(1046,8781708627814261244046),(1047,1094478076094898346),(1048,69519654639778161364762686),(1049,235302871089214),(1050,33248928306542126614069270),(1051,136353334550648),(1052,1116978477548412987),(1053,792347820251432341203518472217),(1054,130855776673962),(1055,18136064257745605194104854),(1056,130855776673958),(1057,12483739711),(1058,77681896602935217295507598),(1059,1049439330438029478),(1060,12483674175),(1061,1157538916976435342),(1062,10067517582),(1063,2028466290842674116885172300431366),(1064,430851797547782841699502899229),(1065,247615514129579597174357114886),(1066,14020088512500382261301),(1067,118211527385238),(1068,9187550532427431993513),(1069,1153060609203740843),(1070,37782437010074333683646490),(1071,9445759907415308107930),(1072,1139547611231568050),(1073,1153035867306328217),(1074,118208238657678),(1075,113811198836890),(1076,12214984758),(1077,3121523),(1078,3481935),(1079,9445854496202495033497),(1080,1715905546915610656),(1081,3383643),(1082,3416379),(1083,1855551773738762300),(1084,1135026967227105375),(1085,30226244885683271100694562),(1086,1026942225773895887),(1087,1139536064547512480),(1088,1040449725382910154),(1089,230904824578110),(1090,36574064790961193207971896),(1091,1139536063943147673),(1092,139103523545288),(1093,1139531116141191322),(1094,119856364732494),(1095,119861129502799),(1096,76472970769781198311571534),(1097,9335016359588489060443),(1098,1153060608197214364),(1099,117661636878422),(1100,125358554357967),(1101,981902378725531702),(1102,125908712865887),(1103,117658146824271),(1104,36574286084318489246892064),(1105,2629943),(1106,11843088949288445984790),(1107,140754468774108),(1108,3449175),(1109,3383639),(1110,1071971074416656455),(1111,2810191),(1112,1117010361103884343),(1113,1117010367546572857),(1114,9187514494833246453960),(1115,3416445),(1116,13892845722),(1117,13893066912),(1118,14315123807345938333762),(1119,140754468774076),(1120,1135006073687965820),(1121,2072814),(1122,11745362074),(1123,9445872513350522044600),(1124,133606032556210),(1125,16309330098),(1126,986383986307899417),(1127,102816283836559),(1128,120409073827982),(1129,1171534),(1130,11745312918),(1131,12550791318),(1132,8781713157803979792559),(1133,113811198787734),(1134,17181565103),(1135,11621728020403931463718),(1136,309520072138516160027243798557),(1137,1139547611231699122),(1138,1094504467595583658),(1139,3416411),(1140,2842967),(1141,12654889823513367691290),(1142,1071983719337296079),(1143,9445872513350522175704),(1144,120960977617103),(1145,8781690611216728539278),(1146,7896143326083057901743),(1147,8486484121853924925523),(1148,8929260079443331440723),(1149,138548934582331),(1150,1035930179346415677),(1151,1089973374874959933),(1152,1071959527396786318),(1153,138550143320125),(1154,13208413752811003101222),(1155,1035945575864721494),(1156,16309330130),(1157,130854434496654),(1158,396173154805398646354405351486),(1159,10738647067),(1160,140754200338616),(1161,15704899695),(1162,1071985917487980717),(1163,138554371612844),(1164,37783396492995787353686090),(1165,3039547),(1166,3383667),(1167,1711436585058926652),(1168,1445724207044067388),(1169,37782879880554190159151136),(1170,37783211921947516931080224),(1171,37783211921947516662448157),(1172,3121515),(1173,3039601),(1174,102816753819802),(1175,3121529),(1176,37783396497499936804012088),(1177,120409073909902),(1178,28714165183877209697525786),(1179,247613398103517356855681761286),(1180,3689646080906900946950),(1181,13872496542212319518776),(1182,3416435),(1183,4193043754776018780654935457528622715912257618),(1184,1441255788768591904),(1185,136349642858551),(1186,9150562459341049888929),(1187,120960977617083),(1188,1711436585663029340),(1189,626472622208519147851827871956),(1190,14020088512500852293692),(1191,1117005962520502327),(1192,10335928343),(1193,247614909555980318217855205410),(1194,114363102478534),(1195,130857656139931),(1196,130857656139919),(1197,1693419987257720888),(1198,1153060607592669245),(1199,284754923200821343185275166746),(1200,13651108582383788974135),(1201,70728580477397293444186174),(1202,18740564065547416412356630),(1203,19109883771891958408508358980631453775),(1204,1153060607593250933),(1205,3481963),(1206,267427390867306544109615136794),(1207,140752254009518),(1208,94904919870141509616984090),(1209,15975159623998677336106),(1210,12507342888122402275394),(1211,2028463815567242959403672777801746),(1212,13892960399),(1213,1695887),(1214,9298086821201158496334),(1215,9445759906865351352480),(1216,986403230916550810),(1217,8412683686994054316182),(1218,118211393167510),(1219,1094495120404332698),(1220,3449191),(1221,1040449725315760270),(1222,1026942225773920456),(1223,130853629067406),(1224,1026942225639637192),(1225,8412710711340798976150),(1226,114363102478511),(1227,1103507267595632840),(1228,125358889951436),(1229,140752254009501),(1230,136904500256972),(1231,141301808054422),(1232,1116994424494465176),(1233,1026938926232289430),(1234,1026942225236984008),(1235,633901471628318969762189869268),(1236,851282596168302748),(1237,125359158419656),(1238,13872496542762007986201),(1239,15973621921),(1240,141302076489870),(1241,1071971074416271502),(1242,1135011022027186332),(1243,1153058408300879929),(1244,833265998635532440),(1245,77380440032889742756085960),(1246,2089335803481215101656723234390050),(1247,113813011087535),(1248,120960977207450),(1249,8486326530506415726742),(1250,1035928531555958934),(1251,125908712800351),(1252,134156726853715),(1253,176478999003198),(1254,1117012568180719711),(1255,77380550735878780488450260),(1256,76171514204272862397399252),(1257,10738679953),(1258,981897980679020598),(1259,981897978665754648),(1260,134156726853683),(1261,1094477526070509718),(1262,140751985549472),(1263,9445849976108381110424),(1264,119861130412127),(1265,125908444364895),(1266,63145347976549743944811082590192361554),(1267,1094477526070542490),(1268,2535600817310735779875735797661730),(1269,70730536052960331804786750),(1270,140752253952160),(1271,1153060607526248608),(1272,9445872506202152968405),(1273,1053959974374162527),(1274,117661569777759),(1275,117661570023519),(1276,8043744272225300602907),(1277,1035947775424774239),(1278,119861130149983),(1279,981902376712265752),(1280,70728580477395094286614588),(1281,31073239989909714778158712970550067262),(1282,10335953038),(1283,1261713),(1284,1103503417425625244),(1285,73450324125320197769986199),(1286,119311374598343),(1287,13892845718),(1288,130855844044998),(1289,1094495120471548054),(1290,1425569),(1291,17181761743),(1292,1094498968963555482),(1293,1425562),(1294,1058466322915647686),(1295,601709891860405387407429132359),(1296,140751985549486),(1297,9445854496201354322089),(1298,141298653855886),(1299,120410617782426),(1300,1094498968359362743),(1301,133056142303399),(1302,36574286183415275114184760),(1303,309521584070634995852476137528),(1304,896301837887633367096686501915),(1305,33248928441669358700806206),(1306,9150503904846761672767),(1307,1099011915513651410),(1308,14765744338),(1309,11806479191216153165853),(1310,8523377665533929701471),(1311,3514715),(1312,125358889861273),(1313,1121529913046130869),(1314,2231330005192241800838497230774314),(1315,134702725243050),(1316,113811198918798),(1317,130855844044955),(1318,36574064795464792835342361),(1319,1094495670428688589),(1320,84122707042446),(1321,130307833036989),(1322,1099011914909311159),(1324,4058707068669961633824),(1325,120407261945998),(1326,8486475169637500305608),(1327,84672664223889),(1328,846774598158729274),(1329,11678261401),(1330,1508774601827303498),(1331,299612622815301353684894941206),(1332,13208413752811003330630),(1333,1094503914618151066),(1334,1425551),(1335,589329584736270864244211564646),(1336,2435213433552297410566),(1337,69519654639768265759965246),(1338,188573626908734),(1339,228705801322558),(1340,37783212003037601272938556),(1341,209464347836478),(1342,37783212003037601273184318),(1343,117659959304343),(1344,100953017172291988040007750),(1345,1040450275608510671),(1346,75264598424583762018476232),(1347,77380587606846181125882060),(1348,102266259349565),(1349,14027448494),(1350,33248928306543775545901082),(1351,3514711),(1352,227055460016190),(1354,9003105606939157643476),(1355,8966135553199758278773),(1356,13097638698481107927106),(1357,138554371571883),(1358,195170025242658),(1359,10738688150),(1361,71939572733229025648533704),(1362,828760199649214518),(1363,16980582638),(1364,1310870),(1365,76171108353383043224404170),(1366,233103847833662),(1367,9298230999068712730826),(1368,52594213567844585168396350),(1369,614090198984548907877653659750),(1370,9445705855422411686048),(1371,118211594469465),(1373,71939572733229025648525512),(1376,136903963369680),(1379,1139547611231781084),(1380,8486331036855090659496),(1381,2040046),(1382,140753394925773),(1385,502641438866647457640632434748),(1386,95668317331480),(1387,95668317134905),(1388,15200900831590640058456),(1389,8486475169637231820950),(1390,8486475169637231820983),(1392,16712032487),(1393,17181794511),(1394,71939646596776410226475208),(1396,1657452763359838288),(1397,33248928306544325905694746),(1398,95667713155129),(1399,1103484725191131290),(1400,71032878431571747421151432),(1402,12550668438),(1403,114857250806115026670092380),(1404,12550668430),(1406,12550815914),(1407,129207314825421),(1409,11806461176817912094745),(1411,11678261405),(1412,1711502556964552764),(1414,14027432110),(1415,1153042465383096494),(1416,120410617757883),(1419,76171477315282266889027794),(1423,130857723322594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441588,get4 s2441588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a52bc9cb1075 0xcec51c4a93805e 0x12dc255873e9543 0x2c4481856f096a) (w 0x2aca058c74507aa 0x2ace39d826d04ea 0xbe415980b107b9 0xca427d84351566)) (q (w 0x1a6c33f86231472 0x133c40088831066 0x1d0c3a285170e66 0x165c2c88a8b062a) (w 0x8c3a08a35104e 0x128439b81d50856 0x1be456b8a3a8163 0x133c40085f5160e))) (q (q (w 0x29e2559c0e90e86 0x29e639f8913096e 0x240c52583dd059a 0x109c5598733160e) (w 0x145c55087350162 0x209c2c885970e8a 0x1d0c0ea873b04d6 0x128439b80230e82)) (q (w 0x233452c40b1946a 0x295c3a286450422 0xc54217482783c6 0x1ccc2678826919b) (w 0x244c4134ab387b6 0x209e1ed8ab31036 0xd641d983630db6 0x128439b8a350162)))) (q (q (q (w 0x1d0c0ea873b04d6 0x103c34887328163 0xc3c168873e8943 0x1fbc3048a8b086e) (w 0x145c026854b0d1a 0xe243a2826d0a0a 0x12842c88597070e 0x27f451e873d08f6)) (q (w 0x141639b840f0e66 0x2192250c4a10e6d 0xbc189460981ea 0x13407180e5070a) (w 0x16442cb87451562 0x103c39985050942 0x12862c6873713fa 0x12845458aa113ed))) (q (q (w 0x38a282c4290e82 0x21960268691816e 0x219421382cf061d 0x164455089f7009a) (w 0x12863a084a10a0a 0xd644fe88f113ed 0x8c05884a10742 0x1d0c0ea873b04d6)) (q (w 0x7561f488e08163 0x2282250c4bb10f5 0x13c2282c1e3042e 0x166455a4865896e) (w 0x1cec13580b10762 0x28d6193842891c3 0x238251ec3310e69 0x2a1c2be48e1942a))))) (q (q (q (q (w 0x2aba545c535150f 0x28c3574aa1859a 0x288447046af87d2 0x2abe58688e09443) (w 0x15a2559c1ab0a75 0xcc4335873d04ea 0x22dc57b45698a2e 0x135c39e87ff0d1e)) (q (w 0xf8420285170aca 0x19ae3a087430b26 0x15b435087f5100d 0x1b6c335873f096e) (w 0x1ccc2b487350756 0x1d0c3a08517071e 0x1cdc33b83e10b26 0x15a6510802311c2))) (q (q (w 0x164c21782e71295 0x1cec2b487450806 0x15a647082650046 0x24fa335c1e3145d) (w 0x133c441867f0fea 0x160a33bc7331062 0x45a403c57d1566 0x25d419c493f8e76)) (q (w 0x134c15c8a328673 0x2e005827e92eb 0x13ea13fc51b0b81 0x20c1c44a338786) (w 0x2ad619483c69567 0x27c2472c13d11c9 0x28c53049f186c2 0x27c44034ab9813e)))) (q (q (q (w 0x2afe1a38386957b 0xe2a561c28508dd 0x2c17c4ac58106 0x135c3fd400b85f6) (w 0x2b4621f8b16959f 0x9dc1bd800705fd 0x2b9e21f84aa95bf 0x6060c085330a19)) (q (w 0x2bce16d82d905f1 0x2bee17e80070b49 0x13fc0b781b11549 0xcda0d8c1d100e2) (w 0x2a9627e84fb00d6 0xafc17c4b01923a 0xb7416c8494857f 0x2c2e1a08a38960b))) (q (q (w 0x197a0d8c1b106f1 0xa141c3465f8b4e 0x2b4413081b29627 0x145c4a44b158e76) (w 0x2c6605c80e09293 0x131a58dc2d307b9 0x12cc068815904be 0x34626b843f15ce)) (q (w 0x2c7623b82a108e1 0x834590c19f0311 0x60c2864b23841e 0x2bc10645338a66) (w 0xd1457f4b2582a6 0xc9435d4b2784ca 0xf5a595c4291653 0x2a4434d4b2d85a6)))))) (q (q (q (q (q (w 0x1be410d8a918ae2 0x1d0c28b83e107ee 0x2cbc1a28b2c965f 0x1d0459380b104c2) (w 0x2c342154b2d8e8a 0x15a42c88677071e 0x145c17988e1160e 0x1cd439b83310e86)) (q (w 0x27b42c882ee8cef 0x220c53b867f116e 0x145c33b825f099e 0x1cdc1988b070e8a) (w 0xbbe37c87430e6a 0xcc43a2851703aa 0x7563a187350e6e 0x13fc1e481f90ae1))) (q (q (w 0x29dc33f88e7116e 0x7541f084cf1106 0x1cd459687370662 0x1d0c3a287410a2e) (w 0x1d0428b880483ab 0x134c53b88b70e86 0x1cbc3a281d50e7e 0x85c56b825083ab)) (q (w 0x11ba33bc74301d2 0xddc21f847904da 0xe441a788310a92 0x15bc2b884bb07de) (w 0x8c14787310e72 0x11e4237873c900b 0x9b450f8ad784ea 0xfbc18b8af309e2)))) (q (q (q (w 0x98439887390ace 0x133c1de8023051e 0x2cb6275854a87df 0xfac30585a703c2) (w 0x15bc2b888050976 0xa3c38a87310e72 0xfb443d48058046 0x1484250857307de)) (q (w 0x164410b88050a46 0x188c2d6867713da 0x17fc45487f5116e 0x220c53b8833155a) (w 0x1cc439c84cf0b1e 0xa3c39a87430e2a 0x2b5a1f7c3bd0046 0x2bcc278843504da))) (q (q (w 0x21ec2698317160a 0x85c500856f06ae 0x12dc4f688550b22 0x22dc31185ad0cee) (w 0x20cc55685ff0cc6 0x1cfc269858f14ee 0x1c54398873907de 0x8c14787350e86)) (q (w 0x187e30f873c87df 0x19de29185210941 0x22dc402c5730ae2 0x1be410d84cf14ee) (w 0x1ce41f783e107ee 0x1d143a187150e62 0x754011828f0e5e 0x2b5e1948b1687df))))) (q (q (q (q (w 0x2c5455ac2b31569 0xad43454af381a2 0x2c5c1948377078e 0x9d421a843d0c9e) (w 0x123c579873d0c3e 0x1d0c39887390e76 0x8c13084f30e6a 0x22a41f7873703aa)) (q (w 0x133c53b88e71106 0x12dc51883ca8d17 0x1a2c39f8a010572 0xfbc39b872f0e8a) (w 0x133c53b866311ce 0x187c1a18b148d17 0x1cd43a1848f087a 0x185c327826109e6))) (q (q (w 0xf9c398873907c6 0xfbc39b87450d16 0x28c60ea8023051e 0x1cfc25b88550b81) (w 0x1cbc3a187151462 0x185c2678a77116e 0xf9c398873907c6 0xfbc39b87450d16)) (q (w 0x7560ea8023051e 0xdda1f7c43515ad 0x3ec481468b84ea 0x28c621784290776) (w 0xb7c56bc34507ad 0x1cfc25b856f1462 0x1d0428b83f3164e 0x238413287430e8a)))) (q (q (q (w 0x15a44a28a209463 0xbcc47082651462 0x15a62678a77116e 0x28c61f083f715ed) (w 0x1b6c0d88329104d 0x10a41c783b7145e 0x145c441867f1152 0x145c53b88b71462)) (q (w 0x1d0439a8b290e8a 0x209e55887428363 0x209c4f683e113c9 0x1cdc19884ff02de) (w 0x15a413085390362 0x220c33f81d50e6a 0x133c53b88b711ce 0x1d0c3a287410a2e))) (q (q (w 0x11e423d8a6e8363 0x1cfc22284b70fce 0xbba29cc7410a2e 0xcc450183e107d2) (w 0x238429c8b270e6e 0x133c0ea873505e6 0x1d0c3a287410a2e 0x28ba0d8c1b10b22)) (q (w 0xe3c1db82ef95da 0x15a61cc866a8a73 0x14e4335cb290855 0x1cd42b486db14c6) (w 0x22dc51884cf0e86 0x1d0428b84cf14ee 0x209e0d887430e8a 0xcc450183e10cd5))))))) (q (q (q (q (q (q (w 0x1b6c53188270e6e 0x145c0d885390ad2 0x1cd43a287430e82 0x1a5a0d8c4cf03aa) (w 0x163c2ff874303c6 0xedc36d80e9099e 0x8c3a289ed1656 0x240c58145398362)) (q (w 0xedc36d85698df2 0x163c2ff87430862 0xfdc0d88023099e 0x6c40118b290a72) (w 0x1aec2b48ad48d2f 0x1d0c1fb8697104f 0x14e4267858f0bfe 0x258c2de843a8d2f))) (q (q (w 0x2bcc39f82b90b3e 0x28b423d85230e7a 0xedc36d81e30a9e 0x1d0c38a8739071e) (w 0x239c44187f50e8a 0x8c27984cf14ee 0x280e594843093cb 0x1cf2518c02313ca)) (q (w 0xf845184a6f959e 0x1a5c39b81b10a72 0x14e434b840b160e 0x6c4011826104be) (w 0x2b3c4f5846e8a73 0xf7423d82b30e7a 0x1b6c0f1883b0a9e 0xe3c1db829f0556)))) (q (q (q (w 0x2ca401146978046 0xf8c291887a9077 0x78c4f28a2d07ce 0xedc34b86db0e6e) (w 0x1cc439c842b071e 0x17fc3a287430e2a 0x133c44187f50b1e 0x18da1f3c023051e)) (q (w 0x198c15c897507de 0x1cfa1f7c4cf14ee 0xfdc39b83ef164a 0xf8440282111206) (w 0x1c5439887390e76 0x29dc45b87450e86 0xa3c13081d5099e 0x209a0eac1b10046))) (q (q (w 0x7541f38697960e 0x6c429c85911076 0x133c2c785ff0e86 0x3441e78ad08363) (w 0x12ec27841d58e76 0x295c36d43e7862e 0x1cec216885f0756 0x12ac173842a8a73)) (q (w 0x13ec36d84350756 0x2bfc1ee832914ae 0x220c33f8517058e 0x13ea29cc5390b22) (w 0x26643354827886a 0x17fc34b85390162 0x6c439d84cf0b1e 0x14e63a187450e82))))) (q (q (q (q (w 0xbbe1c783ab05dd 0x181c1ee82b30015 0xc5439785c10166 0x240c10f847b0902) (w 0x15bc3f3842b042e 0x188c17784b70d2e 0x29dc41985ff116e 0x14e439f84d30b1e)) (q (w 0x6c41b687150e72 0x1d0c3a287410a2e 0xfdc4818a908a73 0x1d0428b853907c2) (w 0x2afa29cc7430e8a 0x2abc303c261053a 0xbbc2ff86970856 0x1d040d884cf0b1e))) (q (q (w 0x19ae29c87430e8a 0x27961308285157d 0x16444f5c6070861 0x2c44f28443163e) (w 0x1cfc48184b5080a 0x1a5c4a485710ada 0x29dc17785ff116e 0x19ac1f084cf0b1e)) (q (w 0x1d0c3a085170a72 0x1a5a058c1b10e8a 0x133c41d842b1396 0x2c401183a70e86) (w 0x10d453945398362 0x1f8458b826d050a 0x9843a1873b0682 0x1cba335c023074e)))) (q (q (q (w 0x20141088217164a 0x29dc1f788b70e7e 0x1c5439887390e76 0x98420583e1051e) (w 0x133c335873704be 0x2c429c80230e86 0x102a058c7450362 0xca427f41b1960e)) (q (w 0x14e621c84fa87df 0x23841738265100d 0x19ae2cb89ed085e 0xdf41c88277109d) (w 0x284070807106f2 0x239c1e483c7013e 0x133c4418a771152 0x1d0c38a87390662))) (q (q (w 0xe9c4f5483b851e 0x1be439b883b0e6a 0xf84444840707ea 0x2c42cb873b0cd6) (w 0x185c13f466b8e82 0x78c240893b145a 0x1c54398873915b2 0xe3c44187f51002)) (q (w 0x28e213fc3ab0db6 0x844322483b868a 0x2854335493b8a2a 0x8c2cb8a028cd7) (w 0x4724e5c0b10cd6 0x19440ee80790b9e 0x10f42a7845f06f6 0x1cf430f847b04ea)))))) (q (q (q (q (q (w 0x13cc3a1848f159e 0x1fd44c488a90cd6 0x214a2e7c4cf1106 0x25d44868adf062e) (w 0x1b6c2e7873f0572 0xedc14f82ab0e6a 0x21b44e5838f074e 0x1ce44418aad1152)) (q (w 0x1cdc1f0828f0e2a 0x8c2cb89ed07ea 0x2c626780b10cd6 0x2722e7c185038d) (w 0x2574128461f80de 0x2854058466b945a 0x24362d386888163 0x2a6a4aec13d03f9))) (q (q (w 0x272e25584b305d6 0x27ae2dd85d30281 0x180a501c2a1134d 0x4a42384a318b2a) (w 0x7340ce818a94af 0xe8c1354a91839e 0x121456143a3875a 0x11bc14f8ae49537)) (q (w 0x2b0e1b389a69563 0x1fae1b082e50fd5 0x11ae15983cf08d5 0x4a256ac21704a1) (w 0xe2c239812f0386 0x12fc11485828387 0x6260c4820895b3 0x269a576c4d70885)))) (q (q (q (w 0x2abc57bc261054e 0x2c42cc84290e76 0x2c0e50a8430955f 0x23842cc873b15ee) (w 0x2c439b8aaf07e6 0x167c2e2813e955f 0x2c42cc8b0e960f 0x1cdc55783f5161f)) (q (w 0x2c5459488e0962b 0xfd405885990852 0x13ea557c737155e 0x25ba58ac8830cfe) (w 0x2b5c41180b10b32 0x1cec4ce83f30762 0x2c455783a90e6e 0x2ca60d5853c955f))) (q (q (w 0x2cbe25f822f0b05 0x13ec49f84350ce9 0x19d62ca85150a6e 0x2cc624381e90ac1) (w 0x2382599c1410401 0x2bea59ac26104ca 0x185c137837d00c6 0x29c257dc64f0ca2)) (q (w 0x117c031800d036a 0x2bec21c827506fa 0x13c42b384fb09fe 0xf8c1f486f90866) (w 0x1c54398873907c2 0x10ce26783e70662 0x1b6a538cae10161 0x10c43058a630726))))) (q (q (q (q (w 0x1cc439c83150632 0xbf401e80e694c7 0x1c404f84cf14c6 0x117c030800d0b4a) (w 0x1cf413a837706fa 0xf9c21983c914e2 0x2a3c51f89890cfe 0x20cc441866f0c46)) (q (w 0x269c23c84cf1002 0x123c38a87310e76 0x1d1459a80b10b32 0x18655787410662) (w 0x10ce16f82e11581 0xef455f82a11441 0x2cd439d89a7155e 0x2c42cc80610e6a))) (q (q (w 0x122c086853c80c3 0x55c21a84ac8917 0x15f428a867509f6 0x238444484bd0b06) (w 0x288626b85990e76 0x13ec25f8435163d 0x12142ad85150cea 0x133c441867f1442)) (q (w 0x184058859909ae 0x19d655787410662 0x288636d807b0e59 0x14dc2af81ed03ca) (w 0x2384244893e94c7 0x72a538c4bd097e 0x154c27f816f036a 0x72e08c80710a2a)))) (q (q (q (w 0xf1c42d82b30961 0x15f409b83e1127e 0x16645318a710396 0x72e23c845f0662) (w 0x154e0f481ef1441 0x12c405182b30799 0x2b640ab86f90e5e 0x216e25f8583165e)) (q (w 0x15ec1e48ab90df1 0x24fc42d83e1080e 0x145427f816f0aa6 0x1664531855b0ac2) (w 0x19fc1be81cb0662 0x220c5478a3f1312 0x110c26a82751066 0x2abc19886750e7a))) (q (q (w 0x72e03080b10e82 0x23844448b0d1581 0x2afc030873b0542 0x1cd459a8aaf077a) (w 0x25022a9c0b10396 0x12f44ee858301d2 0x74439d88e11112 0x19d43038b028ceb)) (q (w 0x2abc1de88010bea 0x72c39a85990ac2 0x1842a984cf0162 0xf841f4862080c3) (w 0x25d427a856c8397 0x19bc34d84f10396 0x134c3a0880112c6 0x2c42cc8aaf0572)))))))) (q (q (q (q (q (q (q (w 0x11e4030873f096e 0x2c42cc873b134e 0x1cd20e5c745166a 0x154e1368275157e) (w 0x72c4448b0f11c1 0x188605884850e76 0x94410881f914c1 0x27c0b7842d01d2)) (q (w 0x25d41e684ff07c2 0x7442ad85150662 0x28fc40085f50ac2 0x1d0441988830cfe) (w 0x2abc15c85990c42 0x2c4030873f09a6 0x9b45408ac083f3 0x1cd44f281c31112))) (q (q (w 0x1cec419862303f2 0xae42698445077a 0x72c55780610e7e 0x2c42cc86210ac2) (w 0x116c27484948397 0x188c4c4866305f2 0x154c419888314ee 0x2cd40e5873d086e)) (q (w 0x18439f84d30572 0x1863a08aaf077a 0x213a0e5c32f0489 0x13ec280851d00ce) (w 0xcc434541cb8396 0x10e428e8a9883f3 0x7240b7850109fe 0x1c403d826f0e5a)))) (q (q (q (w 0x19fc0fc837906ee 0x133c4198883151e 0xe3c39887390ab2 0x1b6c39d899d05aa) (w 0xea439a83310772 0x2abc3a080610162 0x1e413781ca848b 0xde41bb83c70792)) (q (w 0x220c5478a3f0cfe 0x243a0e5c3311066 0x213c1e6855381e2 0x1c403a807904de) (w 0xfa41bc83770df2 0x72c5478a3f07c6 0x2ac421a84cf1066 0xbcc38a873909ae))) (q (q (w 0xcc41dc86db071e 0x18405883a90e6a 0x123c1228aaf0e82 0x135453a81f88397) (w 0x10d42678b1483f3 0x15f428a85511562 0x72c3a284bd1112 0xed42cc82f309ae)) (q (w 0x1cf4198873b133a 0xe3c1d4873503f2 0x2c43a08aaf00c2 0x1be41f289368397) (w 0x9bc04f80e101e2 0xddc1e6807100ea 0x2a3c51f8adf06f2 0xae44ba88330c46))))) (q (q (q (q (w 0xcc40e5873f09a6 0xee416a87350db6 0x1841c7899d0752 0x1ce439d8741155e) (w 0x18605887150e62 0x72e0d982a1070d 0xf5a122c15b0b01 0x2b1a1f2c2eb05c6)) (q (w 0xf941d143fb87f6 0xb9413545598682 0x19d60c2820a8c43 0x10d4345c81108b5) (w 0xe8c2ac83fa909f 0x156605c820c87f7 0x1c40e088350e59 0x9d4537485b82de))) (q (q (w 0x87c2d3490f84da 0x3e401c80569283 0x1aec49f8903002a 0x6c42144a2183de) (w 0x6c42184a618862 0x2a520d8c5991582 0x1cd413a845b086a 0xef444189890362)) (q (w 0x11e4267825f166a 0xed4242873d054e 0x298e05880610046 0x1be440085f51475) (w 0x10c421480e907ee 0x133c3a28a630e6e 0x16642af81d1054e 0x2c40308023076a)))) (q (q (q (w 0x16641de8a6094c7 0xa9c1da825f166a 0x29be05880610046 0x10a41fb88010d25) (w 0x298c28a8a6f0e6e 0x133c3a283b50b32 0x2c40308023054e 0x298e0c28ac88d27)) (q (w 0x29be21f84d71535 0x2a220d8c29d0361 0x141c1e4809f0416 0x8c1da83870652) (w 0x20cc51f87370162 0x200434d85710422 0x2cd40d880610a2a 0x1a4c2ad84cf04be))) (q (q (w 0x16640308023076a 0x168a0d8c7450162 0x214c327837d00ea 0x2884004843d0db6) (w 0x1cc439c845f08b6 0x13ac01e828f0e2a 0x6c439a890f05fa 0x12dc39f85f10e7a)) (q (w 0x15b42b884b50976 0x1a6c3118a8f1312 0x1cdc40088331106 0x1454267874509e6) (w 0x1a4c2b0855b0a5e 0x1842cc8023076a 0x86c39741b18162 0xf7c1fb80bb0df2)))))) (q (q (q (q (q (w 0x11ae1a08b0b08d6 0x16940c8807d1069 0x118400485bb023a 0x18042e4873d087a) (w 0xacc30a861901a2 0x243c17c82fd057e 0x12dc39f846b0e6a 0x26242b685710976)) (q (w 0x20cc441869b0c46 0x1ce40d883bd1002 0x1d1427987150e62 0x7442ad8515099e) (w 0x8c1da86930ac2 0x2605880610b32 0x200434d84ed0ad9 0x156c28a84cf0e8a))) (q (q (w 0x166401183b50d26 0x2600480b100c2 0x2caa068c98101c5 0xed400483e10b32) (w 0x2605880610046 0x156c15080870715 0xed42cc80090a56 0x6c605880610046)) (q (w 0x1cbc2c984a7041d 0xf24286809f0146 0x20cc41a8a3f02de 0xca403881b10e5a) (w 0xa8426781cb0716 0x101c37c855f03a2 0xa9c21483f50e6e 0xed42cc852b0ab6)))) (q (q (q (w 0x2405880610046 0x72e54e843c8363 0x2624128845b043a 0x9d440088830bea) (w 0x1c5439c81b10e6a 0x744267847909e6 0x3a4242873d0abe 0x10a420386f90862)) (q (w 0x1664295855b054e 0x2c40308023076a 0x25d20d8c48f0012 0x1cfc220850b0652) (w 0x10a41fa87370362 0x14ac2ad8485054e 0x8c2cc83b50012 0x10a41f080b100c2))) (q (q (w 0x24295855b054e 0x1842cc8023076a 0xacc45640098162 0x2c610d86ae80c3) (w 0x6c602380ef01c5 0x21cc1bb8061078d 0x99456b421d9156 0x2b5a235caa11396)) (q (w 0x11ba253c81b06b2 0x184a2d2c4dd050e 0x2aea2e4c56d0a3a 0x2b5a300c30b053e) (w 0x206c52946138582 0xd8c1ac89f10b02 0x147c43d461584ca 0x98429a89ba8a3f))))) (q (q (q (q (w 0x1a4e545826a8a6b 0x1722357c2650c25 0x1cc439c8963096e 0x1cfc400869b0012) (w 0xb5e16b8ae88b93 0x201a235c2cd08d5 0xf7225ec26b097a 0x206e16684d91496)) (q (w 0x1832456c2ab103d 0xcc410e425d84ba 0x18361708990843b 0xc3a487c90d0a49) (w 0x14b4285498185a2 0x2886268880093e3 0x6ca538c2c30615 0x6ce39d826b067a))) (q (q (w 0x269253ac02f01c5 0x200c2a749a585c2 0x200457987ec9007 0xa6422d4a8190e6) (w 0x2a260bb89648533 0x11ba545c359068d 0x2a3c34148ad915a 0x15f41738a529533)) (q (w 0x4742304a538b02 0x14ac4188742955f 0xdcc3974ab18a2a 0x1314445809f040e) (w 0x1434108815b02de 0x24399857d0b02 0xcc41bc472f9562 0xa1c51e83cc9117)))) (q (q (q (w 0x28f618783110566 0xa1c1e283770e69 0x2a3c1888a3d04da 0xe9456243c5947e) (w 0x2ae61988376947b 0x1cfa562c5171061 0x874161869b1292 0xa1c14f873511c2)) (q (w 0x2cd444c884b061e 0x16643a1838f0e76 0x20c41e288329593 0x1d0416185171226) (w 0xc3c14f802311c2 0x1ccc59a88991096 0x16643a1873b0012 0x145c45043c5871e))) (q (q (w 0xc7414f88e095b3 0x2b24418431d9096 0xa7c01187410a2e 0x24399884b078a) (w 0x11c1c785990e86 0x1cec59a88990856 0xf16004873301fa 0xf1439b80430639)) (q (w 0x1ccc59a88990856 0x3f43a2873b0012 0xa8c02e431d8b26 0x1ccc59a88991096) (w 0x2012151c73b0012 0x11c15143c58d36 0x164c18e840511c2 0xa8e004873301fa))))))) (q (q (q (q (q (q (w 0xc761e388e906f9 0xbbc44082c31225 0x1ccc59a88991332 0x16643a1873b0012) (w 0xa8e15186ba85df 0x1cd2425cac50e85 0x22641c782ef043a 0x1cec0048733166a)) (q (w 0x272a10ec8010fda 0x1cd41708331104e 0x87421588ed0816 0x1a6c48e88010fda) (w 0xfa442885711402 0x1ccc59a88990e6e 0x240c37c873b0012 0x16643a185170546))) (q (q (w 0x110a10ec7450b26 0xc2c4e588e10506 0x29e440d82cd07e6 0x1d0c4818517043a) (w 0x226427985930b32 0x1cec0048733166a 0x29ca10ec2a30e8a 0x7545508435143e)) (q (w 0x1fb43fd891283ab 0x1b6c2b485f51002 0xa8c15583b7053e 0x1d0c10e87410046) (w 0x1cfa177c5930b32 0x22dc2b984b71502 0x10ac34b85f50bee 0x226439b840b07d2)))) (q (q (q (w 0x1cec0048733166a 0x8c12f86f90e8a 0x16643a1821d0e82 0xbbc15185931206) (w 0x1fb614087e08ad3 0x2cd444c81d51035 0x16643a1825f0e76 0xbbc2b487ed0e6a)) (q (w 0x8743a080230b26 0x10aa0eac0090e66 0x163c1f085ff0d2e 0xbbc0ea89131402) (w 0x243998b351132 0x16643a187450e76 0x75615185931206 0x9cc28e8075126d))) (q (q (w 0x2ae427d8379001e 0xee439a86db0662 0x1cc439c838f0752 0xa4443d421d8e2a) (w 0x13c422d819b0a3a 0xf8423c8a010ada 0xadc10e842913a2 0x262433f88b70b5a)) (q (w 0x29dc5568963151e 0x1d0421b88331106 0x226438a87310e72 0x1644264873b166a) (w 0x1cfc25b84dd0e7a 0x2439981d509b2 0xed4530421d8e8a 0x226410e802304be))))) (q (q (q (q (w 0x7542c8873b166a 0x87639b80090e66 0x145c4a48a3312c5 0x220c33f8737086e) (w 0x8743a18a77116e 0x136439f84dd0e7a 0x13243a280090e66 0x2a5c418427383aa)) (q (w 0x110459a838f074e 0x1ccc0ea84d909ba 0x8c10e87430012 0x97c53082730e82) (w 0x226413987410046 0x7542c8873b166a 0x2b5a10ec0090e66 0x212c4ce83a907e6))) (q (q (w 0x87459a873b071e 0x1d0421b89630566 0x136439f84dd0e7a 0x2439981d50e8a) (w 0x274416b85c884e7 0x25244708743051e 0x9cc21483e107e6 0x2ab44b188b70b5a)) (q (w 0x22643a0843714ee 0x1644264873b166a 0x1cfc25b84dd0e7a 0x2439981d509b2) (w 0x9ce10e83bd0e8a 0x1d0c36d847b1499 0x13241c783b5076e 0x1ccc0ea84dd0e7a)))) (q (q (q (w 0x9ce13980230012 0x2802151c3990e85 0x10a41f083f71206 0x164426c821d04e6) (w 0x2cd444c874503aa 0x75639d80090e66 0x7542cb888912dd 0x1ccc39d8b351132)) (q (w 0x12f210ec3b50012 0x752139c5971112 0x9fc1dd42d79186 0x238416a874301ea) (w 0x7542cb8889085e 0x1ccc39d8b351132 0xa7c508427f8012 0x1d04264827e85df))) (q (q (w 0x1cb40b781c684ff 0x1b6c19881dd0a02 0x9fc1d383b70e6a 0x11742a7811903a2) (w 0x19fc3fa843708f6 0x220c39f873d1312 0xb5c26484d909ba 0x24399821d0e86)) (q (w 0x2c0c1c787370e82 0x1ccc39d8b351132 0x8760ea85970012 0x1ccc59a88991421) (w 0x8c14f873b0012 0x2ac454a427f843a 0x9fc26c84dd0882 0x24399838f074e)))))) (q (q (q (q (q (w 0x87401181d5166a 0x12f62cb8ae284ff 0x14340e8885b1309 0x2cd4295855f152a) (w 0x87401181d50b2e 0x137422084c904fe 0x2439982d709b2 0xf1c15989548a3b)) (q (w 0x15a614083870652 0x1cd454a849f1561 0x1d0c4198a3f0ad2 0x136426e84410a3a) (w 0x10a41f082d70992 0x2cd444c827f0862 0x165c39d80090e66 0x87401181d50e6e))) (q (q (w 0x56c29d8644843b 0x9fe40384c50222 0x127e1fa8597133a 0x2b5c1eb837f12a9) (w 0x165c214849f0582 0x75410e83f51036 0x1ccc39d8b351132 0x206c489449f8012)) (q (w 0x1374220872e8a3b 0xe3c24f851d05ae 0x8741fa84291036 0x2cd444c81d50b2e) (w 0x2639d80090e66 0x9aa0eac5370abd 0xed4444421d86ce 0x267216bc431085e)))) (q (q (q (w 0xd8c29e449f8636 0x204072451d8aba 0x172609e84968ad3 0x207a34bc0a30791) (w 0x1143964715887e 0x1cb443481688e5f 0xc40b447398b22 0x206e0a6820c8ff7)) (q (w 0x1d6a413c3ab0715 0x53c107483183c6 0x2146110875c9097 0x15ca39cc02d0e71) (w 0x1204250485b8436 0x255607b86bc9227 0x83a4b1c5911301 0x2554071496f82a6))) (q (q (w 0x45a39cc8690e72 0x9424e8c2270446 0x15c2500c1e1043e 0x287e10f82510332) (w 0x28ce202840104d5 0x77e10981df04a1 0x83a354c2c30d51 0x45a526c20d033e)) (q (w 0x214437d4a618ea6 0x13ea428c4050806 0xd642854a738a2e 0x53c1064a7986c6) (w 0x2a5e39c85aa9503 0x1602558c3590685 0xcc44754ac5833e 0xb0c4ca48eb9572))))) (q (q (q (q (w 0x1ae03581049593 0x2632253c2cd094d 0x3c4071498d86c2 0xc42574c0ab15bf) (w 0x27b41dd4af380a2 0xf34474837695f7 0x2c360288a4891d3 0x5aa14bc47b052d)) (q (w 0x4cc0964b0f8092 0x2b9c21f8aaa9657 0x27264e486369557 0x18ca573c12302c9) (w 0x4640b3463380e2 0x2b0e561855a82cf 0x26ea597c17709f9 0x13c2245c9a70916))) (q (q (w 0xdc427d492b9256 0x9ac1b083da86e3 0x16340ec8964966f 0x2ce60cf823892cb) (w 0x83a59dc21512c9 0x5bc4b24b3d838a 0xf741ad862092cb 0x61a310c29d07be)) (q (w 0x2cfe289850b0342 0x8540ec88a504a1 0xe2414f828a914b 0x1fd42a54b41871a) (w 0x142c0d085129687 0x61c2894b458682 0x2c8a5a2c341168a 0x5340b14b47829a)))) (q (q (q (w 0x2cde5138b369693 0x7325a5c15102d1 0xa1c4df4b4d824e 0x5a40978031025a) (w 0x2d3e270805102d6 0xc3c5a8c0311491 0x4cc0944b5389c2 0x7fa5aac46f08ee)) (q (w 0xbac26348df91be 0x2d66143847696af 0xc4e1898621061d 0x2d52310c28504d5) (w 0x62c0e44b55850e 0x2a44095810d025e 0x2d7621b84fa96b7 0x13fa48dc91b09fd))) (q (q (w 0x24443e34b5f82ee 0x94c12e827c96c3 0x9f649e84fe84bb 0x1eea5b1c177036d) (w 0x2d9622884530b4a 0x2d9e1ac837f1049 0x24e612c84491271 0x2da615582a10715)) (q (w 0x7c25b5c4670881 0x2db62af81370346 0xca5b7c57b1651 0xf72019c15902ba) (w 0xf720aec0ad07fa 0x2c441fec34506b6 0x2dce497856e96e3 0x8fc0b8821903f9))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc28b87b68433 0x2dd60bb8b3a847f 0x26725bbc2a10519 0xa325bcc30f058a) (w 0xc843634b7b853e 0x38c525840d13c2 0x1384447840d111a 0x1b1a446c9e113fa)) (q (w 0x2236206888d01ee 0x12ca447c52b14a9 0x225bec4ad05c6 0x2e0626d8b7f8ffa) (w 0x2e0e16383f307b9 0x3825c0cb810b25 0x30c2054b858156 0x163a5c3c4290862))) (q (q (w 0x17524b9c21712e6 0x45a2eac13f0b46 0x1da408b4b898f86 0x2e3605c820e9717) (w 0x5a40b184df0259 0x2e460138168971f 0x8325c9c0b50419 0xd6c1a34b959722)) (q (w 0x2dcc2a54b9787a2 0x2d0e23d8b4296e7 0x2e6625b847b16e5 0x18ae28686990c55) (w 0x822144cb1d0511 0x4bc0b24b9b8346 0x6261148188973b 0x13125cfc35b0685)))) (q (q (q (w 0x2e862c0857f05d6 0x1afa122c2450af9 0x12fc2564ba3808a 0x235452f86ba897f) (w 0x23c43480e294bf 0x297e11e8a5f0102 0x58a0cec19d1735 0x2d43a34b9b825e)) (q (w 0x2e9652f823d0476 0x39407980b50d7d 0x2e9e07a80e481e7 0x20452f823b01e5) (w 0x2122079c04b174a 0x297c0798ba5816a 0x297e0408ba681e7 0x14325d4c3a903e9))) (q (q (w 0x23bc2054bab8be6 0x2e425d6cac10b32 0x2eb40fa81a71756 0x98414e8b69068e) (w 0x3cc1c5828b04be 0x2d0409780a9005a 0x21c0df8849024e 0x2eac2c94baf816e)) (q (w 0x10945d481a71763 0x2d045d78359068e 0x9c07280b701e6 0x2124093812f010e) (w 0x13845c84ba9837e 0xb44248ba9175f 0x2ea40b188489753 0x17625d4c027005a))))) (q (q (q (q (w 0x212411d8ba91746 0x169c328843a9747 0x2ece15c82f89753 0x2ed6216838f0a9d) (w 0x210a5dbcb9b171d 0x5345db4ba39746 0x2ee60258ba3010e 0x39a5ddc23d12a9)) (q (w 0x12c5dc8bbd816a 0x8f435e4bb99746 0x2f0611e8756977f 0x2be657c823d10d1) (w 0x1ff45d181bf15f9 0x29b40734afd9772 0x21c0e782071787 0x81e5dc87fd1746))) (q (q (w 0x9941ac835b1469 0x35c1064a3584c2 0x2bd45d18afd040e 0x2e8c5dc87fd010e) (w 0x2bf605a85d8840f 0x2ee43fe8ba3040e 0x2f160148afc840f 0x39a5e3c91d09fd)) (q (w 0x81a5e4c0870052 0x2e8c5dc87fd178a 0x2e8e23984e2840f 0x16342c582cb05fd) (w 0x25f64be87948597 0x1b545dcc5170da1 0x2f2e28b87b2978b 0x2d407180290419)))) (q (q (q (w 0x10b44ee840a979b 0x2f4621b8754979f 0x20b25e9c23d14c1 0x1454336482d89b6) (w 0x2f5611e874e8cdb 0x102a5ebc23d0eb9 0x27b45ecc25f04c2 0xc8c192826a97b7)) (q (w 0x65c16d895297bb 0x254e2b7856d09e2 0xbe25efc591163d 0x160a457c377115e) (w 0xae41e545839112 0x2f8e05983da97c3 0x20a21b8c37108b5 0x121c2384829896e))) (q (q (w 0x2aae26b8aaa97cb 0xc3a5f3c48504d5 0x8da5f4c3210092 0x2ab211ac2350222) (w 0xc7211bc4371026 0xe6436f48138662 0xa9c2464beb8ee2 0x10b4153821c891b)) (q (w 0x62a10ec43113ba 0xc9a5f6c1a10a0e 0x1f625f7c26104ca 0x21ac2b74bf18572) (w 0xe1c1508a5c90d7 0x2fd6014816497e7 0x161a0c5c18b038d 0x161e13283ff098a)))))) (q (q (q (q (q (w 0x6a5fbc4db0b25 0x13c5a94bf98552 0x2fd65fa816a96a7 0xcc44458a990a01) (w 0xe1c15085609533 0x2ff6025890a97f7 0x2ffe270823d0e95 0x164a600c23d0e99)) (q (w 0xfdc42f4c0389be 0x301e4cc8430980b 0x1d34604c3a71319 0x1d4c179841113aa) (w 0x22361b6888c9817 0x2dba606c3811561 0x136c46c4b6f86ce 0x2fa62708be891b3))) (q (q (w 0x29c2405c41b1015 0x10344454a7189b2 0x2b9e26f8ae69117 0x19325acc4dd16b1) (w 0x133c1f3464d881e 0x181e152860687cf 0x24e20efc23b03bd 0xeb45fd4939820e)) (q (w 0x2c5e4848b16875b 0x14d219cc2570671 0x103c0fc453584d2 0xb5e2ca82d683f3) (w 0x2dd22eac1030ba9 0x13745aa4b7581d6 0x2cee0758b3a96ab 0x161a10ec4530439)))) (q (q (q (w 0x103c52245878b2e 0x128622684a0948b 0xc72474c40d11d1 0x112c489431d881a) (w 0x11ae26c846a9227 0x25ca33bc44d0ced 0x132c41449738476 0x8de26882369053)) (q (w 0x1a4a457c411115d 0x103455c46938b2a 0x2a8626c8aa09573 0x23b229ac5950a69) (w 0x134c52248ed89ba 0x25d62078974948b 0x1c52475c40d11d5 0x1034409471589ae))) (q (q (w 0x13062cb84c09027 0x2eb24b3c41112cd 0x14fc2864bad8752 0x137c479453f8d32) (w 0x2fee1668be891e7 0x2542607c9270ee5 0x10dc22e4951807a 0x304e008811c9823)) (q (w 0x30563cc82750fa5 0x2e4260bc0310b39 0xb40b14c19805a 0x163413a8a669837) (w 0x23361f088cc94cf 0x30763e9847b0fbd 0x263a60fc0a901c5 0x308e2c88c218096))))) (q (q (q (q (w 0x472612c08101c1 0x197c2414c278b8e 0x11a6234850c8907 0x73232fc02100b1) (w 0xcc44744c298256 0x30b6022884c9857 0x131e2568b7d098d 0x30be3e7847b0fb5)) (q (w 0x11da618c7c7022d 0xb442ce42898512 0x1e9428b87a89867 0x30de15c849a986b) (w 0x7261cc2070391 0x61431542af855e 0x30f620289989877 0x1f1c3e185170f95))) (q (q (w 0x45a620c117187f 0x5fc08b4c4388a2 0x311e1ae853c988b 0x312638783e90f65) (w 0x122a625c5170eb5 0x11ec2a54c4d86ce 0x53c26d8b94989f 0x314e1a0850a98a3)) (q (w 0x2c4262ac221123d 0x2c242af4b1185a6 0x8341138c4498af 0x2bb42584c59841e) (w 0xa7c4c84aed895e 0x8224c8c389071a 0xa942b042098422 0x5fc29e4c5b854e)))) (q (q (q (w 0x49c5fa453d830a 0x317e26d84b298bb 0x3112630c127038d 0x318e0e481cd024a) (w 0x15c2632ca7b1299 0x28fc34d83c90cda 0x21da336c8331002 0xe542a448779002)) (q (w 0x2d32633c4a11226 0x5dc0dc4c69810e 0x21ae43584fc98d7 0x6760ce8b9d1885) (w 0x2e760f281e91885 0x31b610b817710d5 0x2952637c2250415 0xc44c34aef95de))) (q (q (w 0x265436d4c71805a 0x27fc1d3860d18e7 0x27fe20a86eb13ae 0x1b6a63ac4e10db5) (w 0x10443718c7515e6 0x14436d4c778dca 0x10c407b86b498f3 0xf4c63c89b118f7)) (q (w 0xa7c63b4c7398e6 0x1bac1f8826b18e6 0xf3c1854c7387e6 0xa044cc8c77870e) (w 0x1bac1f8826b18e6 0x31ea639cc7507e6 0x27fe63989ff1016 0x27fe4ff83210d69))))))) (q (q (q (q (q (q (w 0x31ce11089431249 0x1bac1f88bdd0d69 0x1ad263ac9ff13ae 0x3a46394c79807e) (w 0xf4450386b498e7 0x249a63dc9ff13ae 0x10c428a81d101d2 0x31f62cc855b0ac2)) (q (w 0x164c62985f30db5 0x31cc28a85170de2 0x31ce379858d0862 0x31cc4d8802b07bd) (w 0x21c36e80b718fa 0x31ec1c383890542 0x9ac4cc86f518ea 0xfcc1fa86e50dae))) (q (q (w 0x275c20883f707e2 0x1bac2c689ff0dc6 0x246c10149ff87c2 0xf741eb809f0652) (w 0x1efc08b42038476 0x31ce42480089237 0x259a63ac52b0ab9 0x4f40b2496789a2)) (q (w 0x2d8a63ec11918f7 0x134c5d94b638476 0x31fe3dd81169767 0x1f82640c2b30931) (w 0x1f82155c2a10556 0x2fca641c29d054a 0x19643f08463059e 0x261c155826b0c1a)))) (q (q (q (w 0xaae1a083db144e 0xdca642c23b1559 0x14544ec43738476 0x26242a587f108ba) (w 0x2e524ecc7f50bc6 0x52c25f4c87829e 0x8ec0a081fc897f 0x2d7e1988b5e9913)) (q (w 0x157c645c21d0ac1 0x14c00d4c8d8772 0x114c2ad40538552 0x6142874c8f88ae) (w 0x218e07a88629923 0x72a4d0c1111341 0x1d8a0e5c5170a46 0x16441088217190e))) (q (q (w 0x324e0228c1e990f 0x17fc12880e91845 0x1e740e5854b0d2a 0x1ea264ac7a70e3a) (w 0x325664a8c978b2e 0x78c37280ff1845 0x1cd43628c951933 0x325a64ac7a708f6)) (q (w 0x1cd43d18c95190e 0x12b42bc8b94990f 0x2e522bcc591029e 0x325625684c702b6) (w 0x30d264dc591029e 0x1cd264ec51514aa 0x8ec64fc7631936 0x32842bc87349943))))) (q (q (q (q (w 0x1e8c643823b0ec6 0xe3c2154579886a 0x153c0748c8787c2 0x22dc3fa82510ae6) (w 0x163c53b88830bfe 0x5a42d7895c9943 0x1e2448f80430d4a 0x10e2c8831705b6)) (q (w 0xc643c48aa317d1 0x5bc0218617051e 0x148c290850d0b82 0x1d8c10b8b730a2a) (w 0x164438e879d0eee 0xc5425b847b08b2 0x3dc02289328087 0x1a9e65086a713c2))) (q (q (w 0x8442c8814d1729 0x134418a80430d4e 0x5a2021c4b708f6 0x24ce09e86a7808a) (w 0x25762c8821703fa 0x1fc4551c11917e9 0x25743b18c9d0e9a 0x152c28a850d02de)) (q (w 0x19cc3fc85af0fea 0x164402184f10cf2 0x1ea425b847b09a2 0x1cd43d386c51932) (w 0x15e421b87a5086a 0xc3c09e8c808087 0x1644024867382d2 0x10e2cb80428cf3)))) (q (q (q (w 0x320610580b90685 0x32042ba81ab0a7d 0x29540c28a290d32 0x15d611d87631802) (w 0x15e421b87a50086 0x6644874043886a 0x10e2cc80428af3 0x61429f8153148d)) (q (w 0x4442634a2994aa 0x5bc0fe8187027a 0x1d32263c5910a1a 0x864238816f108e) (w 0x16842d781231912 0x152c09e81470d2a 0x164425a84eb095a 0x175c3d187a1086a))) (q (q (w 0x1cd402184390ca2 0x5c43a6418d831a 0x11e42d786431912 0x63442a8b730d4a) (w 0x1e742d381cb03c2 0x1e8421a85910e3a 0x16643d382170bae 0x1cd402184390ca2)) (q (w 0x1e8c2b28435193e 0x72e279818a831b 0x175e28b85231751 0x2fd2423c4b70ade) (w 0x5c454e4c818b22 0x22cc5b187f10876 0x320408c81270e9a 0x1e9c42386a50ff2)))))) (q (q (q (q (q (w 0x1c743ce87350b32 0x85c0c680430f42 0x164462e4a9d8ec6 0x32760388c2c9903) (w 0x11c408c8c9f8376 0x1d344598b7308f2 0x175c35287f91902 0x12dc42387350d8a)) (q (w 0x10d42c8871d0f3a 0x16643d380430f42 0xc54643418d831a 0x32860228ae8908f) (w 0x88438187350d8a 0x47a0c6c18d153a 0x63464b400d801a 0x6e42df800c823f))) (q (q (w 0x320439a418d8fe2 0x47c02187a11802 0x14542638c348087 0x5442e1411f8ec6) (w 0x2bcc3c444c78b22 0x9b42c8831505ee 0x1e9461a8b2e85ef 0xefc1a789768b87)) (q (w 0x1a9e0a786a6869f 0x133c3c480491695 0x1e8c36287350b22 0x247427588168093) (w 0x1d3445985c318da 0x30d43d287a90086 0x12d45ef45c38f4e 0x32643d487a716e6)))) (q (q (q (w 0x32043d0847b102f 0x1b1439a8c350b86 0x25de3d482170f4e 0x27c54ec04501c5) (w 0x5bc0c64b2f81d2 0x1454291850d0b3e 0x6363fa85e30a96 0x15bc10084b511c9)) (q (w 0x1a84128811f165e 0x1e740c685f90bd6 0x1d8c10b87350e3a 0x6363a684590f52) (w 0x17ac0b785e30fe1 0x85c28a811f0a1a 0x47e3a687a90ec6 0x15bc35287f9193d))) (q (q (w 0x13ac2388119023e 0x1d34459818d08f2 0x1b1439a85911902 0x25dc3d482170f4e) (w 0x304c22e418d8ec6 0x17b440885eb94d2 0x5bc2e985bf1912 0x148c28685bb0b3e)) (q (w 0x17aa2f6c47b0a2a 0x17b440b45eb88f6 0x10c38e879d035e 0x1ea410b86c50e6a) (w 0x11ec3d1804912ee 0x47a2f6c5990f4e 0x80208fc5911546 0x16bc09e8251165e))))) (q (q (q (q (w 0x12d434a84ad0bfe 0x22cc08f8b730a96 0x6343d0847b0bda 0x1b1439a859112ee) (w 0x85c2cc87a70f46 0x5aa08fc7a90ec6 0x1644093818d808a 0x4140338b328bdb)) (q (w 0x17ac32e85af12ba 0x16ec2cf85d30b7e 0x12410b86c50e6a 0x1c7402185990f4e) (w 0x31ec10040678f3a 0x94422e8b2f0232 0x1a342ff85af0fde 0x19c291854b0d2a))) (q (q (w 0x1b1439a80430b22 0x1e9c23d82170092 0x110c2798c990b32 0x1cd40d785ed0f42) (w 0x1d8c2cc87a70d8a 0x13c2033c11f0f52 0x19dc402860b05b6 0x148c29082930b4e)) (q (w 0x1fd4534854b0a9e 0x220c2d68811116e 0x11ec10b8c8514ee 0xa4c33b84f085b7) (w 0x16b4534895b05ee 0x17e42fd87ef0fea 0x10c38e87770bea 0x2c3c3c4429388f6)))) (q (q (q (w 0x29a422e82710232 0xbde23d80430b22 0xbdc32e85af1665 0x148c2dd85d30cee) (w 0x85c1498251165e 0x16643d3804905b6 0x1ddc3ce871d0086 0x63217bc7350d8a)) (q (w 0x10c2c8845d0232 0x211c4ad418d88f6 0x19bc346857309e2 0x63432a87ef116e) (w 0xa4c12880e905ee 0x11ec10b86c50e6a 0x170c21f87a105b6 0x19c459811f0f46))) (q (q (w 0x1e9c02487a90ec6 0x1e7438e80430b32 0x1fbc0c642938eee 0x11ec149854b0d1a) (w 0x22cc2e1843f0f42 0x1cd43b1811f00ce 0x16643d387a30d8a 0x2cb42b740498092)) (q (w 0x1644353804880cf 0x1263d186c50e6a 0x47e2c889591695 0x125a024c5970091) (w 0x1644642896b1266 0x132c36287350086 0x28120c6c049096e 0x5a409e896d013e)))))))) (q (q (q (q (q (q (w 0x12dc10b818d008a 0x1b1439a80430b22 0x242a024cc970092 0x1b1439a8591008a) (w 0x125a024c0490ec6 0x54441e418d92d6 0xb6e05489d28527 0x30040e881e31031)) (q (w 0x2d442542f78092 0x300411d8763030a 0x191a2ddc0490e6a 0x1cd460085c3824e) (w 0x110c64d45ed8092 0x8ec3b185bb0bda 0x6722ddc0490e6a 0x173c04089a1029a))) (q (q (w 0x15d4220812713b6 0x300411d87630b22 0x2e622bac0490e6a 0x21ac3d0816f05ee) (w 0x12dc3d28c351902 0x1e8c2cc87a70aea 0x10c60087350b76 0x83a021c5650092)) (q (w 0x1d8c2c8814d1722 0xbde02487350476 0x8ec3b1814d0e69 0x12c0b645758092) (w 0x2e4a2ddc5910242 0x15d42dd8c450452 0x1e7c600873505ee 0xbde024823b0ec6)))) (q (q (q (w 0x1c0c2bac0ab1035 0x12411d87630442 0xbdc3d480430422 0xee42af40438e6a) (w 0xbde0918be48093 0x32122ddc4db087e 0x17b626584b7031a 0x10c232ecba9092d)) (q (w 0x10045ee46a78642 0x1a8c5208431085a 0x206619086c4902f 0x236a423c6890a49) (w 0x7fc038886b813e 0x8ec2ef85e718d6 0x10c2c948e582ee 0x1b12499c4c91217))) (q (q (w 0x10c5fb495d808a 0x22dc28a867c92db 0x94448585f71756 0x1e8c3b182170476) (w 0x2dc1a1467d92da 0x257407185130d32 0x25b4220867d01d2 0x3d41dc8c8a8cfb)) (q (w 0x1b942c980431756 0x19f40e888b303b2 0xd0a33ec74d0086 0x19f24b6c5130d32) (w 0x235233ec0431806 0x31ac0ff8071013e 0x9442fa85df0bce 0x1e940bb82170476))))) (q (q (q (q (w 0x145402449778e9a 0x1e8c25b843718da 0x1b94485804309b6 0x25dc0e888b303b2) (w 0x1e843b1874d0f4a 0x27c44f837292ef 0x13844ae878901c6 0x85c4bb80e91216)) (q (w 0x1d8c3a687a502ee 0x25dc26f890a92ef 0xf2a33ec9330cfa 0x184a248c5730922) (w 0x58a309c26507e6 0x1e824bbc03d0232 0x10c2668a059806 0x464038883e9547))) (q (q (w 0x1fc608c87f0907f 0x2e3a587cbdd0861 0x61c086804b005a 0x2cb633e80f5118a) (w 0x6e4597c07111a9 0x2cce04f816f0476 0x7fa5ccc08901c1 0x17d42ef85e71666)) (q (w 0x2cb437281d904a2 0x19f40b7874d0476 0xdca596c763042e 0xbc05b8be913c2) (w 0x1b140b780e3013e 0x19f459680e912ba 0x19f65518763042e 0x2cb6116822f0b41)))) (q (q (q (w 0x7bc63a813317e9 0x2ea611d88009667 0x14a25f2c2e71481 0x16fc2cf452986a2) (w 0x300601e816897d3 0x281602184371409 0xfba4d4c15b1351 0x19141ed83ef8a2a)) (q (w 0x2eac5998b2c9827 0x2cb6021852b0b02 0x3b40ae802b14b5 0x8ec551858e82bb) (w 0x5743cd88930ec6 0x2cce33e87a901da 0x17fc1288b2d1165 0x19f43d4823b1666))) (q (q (w 0x1d340bb87a502de 0x14ac5d84b2d8ec6 0x1e844ad87a69667 0x10b46018b33071e) (w 0x9442fc87f501e2 0x1e9459686e503b2 0x8ec021816f02ee 0x19f43d4874d0ec6)) (q (w 0xdcc04f88c4965b 0x3b40ae879b1126 0x1ea43b18b2d1546 0x12c0b4415d8cfa) (w 0x8ec2a981fe9547 0x1d8c11d81b900e2 0x17d42ef85e70e9a 0x57437281d904a2)))))) (q (q (q (q (q (w 0x1d343b1823b165a 0x154e64986c482bb 0x154a0aec15d01d2 0x2bec216455381da) (w 0x1604295853101e2 0x2bee33e87a90086 0x20d2596c0ef0d89 0x263c03884e113c2)) (q (w 0x2cb40258a5b01ca 0x2bec3d281771266 0x8ec2a986e503b2 0x1d8c0ae82110e9a) (w 0x34e1b280d282bb 0x2f722a9c23b12e1 0x25c6216842f0766 0x2b1a4c7c09f1731))) (q (q (w 0x1b124d4cb331352 0x1fd45da4a5b81ee 0x22cc23d82510bf2 0x300c3d089a90f4e) (w 0x19f43d4823b0086 0x1d8c0ae8703042a 0x227c44849a994b6 0x1e7c462809f06e6)) (q (w 0x7644af83729123 0x5dc44886e5131e 0x296c4d487a51266 0x85433e87a90e9a) (w 0x263e3b1815d0e06 0x22cc1288b430bf1 0x1e8428a852b0f4e 0x8ec0218c030b02)))) (q (q (q (w 0x1c0c10a867d0f52 0x22ce4c7876302ba 0x154c4f0809f1825 0x179c48e880111ca) (w 0x5dc11d82510bea 0x1b9407a889091cb 0x5dc49988e503b2 0x1d344c788b30f4a)) (q (w 0x1c0c10a867d0f52 0x1602448c76302ba 0x25c437248b38a56 0x224407480eb0d8a) (w 0x57438180430f3e 0xc94431808882bb 0x10c3cf8889185a 0x5760ae867d0f52))) (q (q (w 0x19f64f089071001 0x154a0aec15d0d89 0x122448c5f50bce 0xfcc4ce48e59916) (w 0x237e11d88de920f 0x2672499c99d0861 0x263e2178431080a 0x14020aec15d0e69)) (q (w 0x13f2294c4fd0a52 0x193c2e084390a36 0x99432c86929353 0x14c42c04afb84c2) (w 0x10b45f28abc965b 0x10b2599c3f5085e 0x18ac0e44b439112 0x2e6621b85008c57))))) (q (q (q (q (w 0x152c2a783550a4d 0x29dc331849a8a4f 0x68c0e34bb1886e 0x63c0354bb5833e) (w 0x1e82035c23b03fe 0x2bec54a4a219442 0x62a57dc52b0f3e 0x3d44494be58242)) (q (w 0x304e27087349127 0x278261ac4df0e69 0x3fc4664c6d9826 0x1e8c372891f1052) (w 0x1b1412884db03c6 0x20042fa869b0e6a 0x10c61a87a108f6 0x85c48584c90476))) (q (q (w 0x38a466c7a70ec6 0x1b1402280f7113e 0x1cd44858c130f12 0x2f72466c7a9119a) (w 0x263c4ce8c1382f6 0x1c0c36280fd0d46 0x1e8c15c84b70c7e 0x1e7c27084db0f12)) (q (w 0x2674216463f8086 0x1e6c31f8734986b 0x23343b187a91216 0x10bc48384308c7f) (w 0x26741f8842c920f 0x241e483832317ba 0x241a63dc3231339 0x18fc483c6c501ee)))) (q (q (q (w 0x18fe46680430f3e 0x233431f890718d9 0x18fe48580430f3e 0x27e421b806b0799) (w 0x3fc2df88170bd6 0x78c0f086e50b3e 0x1c743cf879d04a2 0x1b140ae81af0086)) (q (w 0x20cc51f858f0b5e 0x242c26488831312 0x1ae3b1823b0f36 0x1c0c2a5840712d1) (w 0x1ac10882150492 0x11ec15c85f50d1a 0x1e843c4867d0f46 0x10c26f84e109b6))) (q (q (w 0x1e6c31f890b0476 0x1ae39a87a70ec6 0x13ac17d897708b9 0x262409e849509da) (w 0x220c5d886230cc6 0xae4502883314ee 0x1e843c487a30f4a 0x137c27084db15f6)) (w 0x1cd43cd84c90be6 0x242c3b1823b00d6 0x6b8c7e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231652358),(4,11677712446),(5,55501881161928667857851224503502848072),(6,161635054706711),(17,16309092526),(25,1067464173972308110),(27,66498742421617752537251992),(33,17248731222),(36,1153058410180575385),(41,114910240563337),(48,1071971074415616071),(51,114861825377949682839814200),(53,8043744288718512111648),(88,63145348290970495287153816260730904605),(104,986403230916493454),(105,66498926925102680015872140),(121,12416393279),(130,4206308038458818846738),(132,220458792681506),(142,161631833481222),(143,141303016603823),(152,109962371203209),(155,1153058410180837545),(159,19998916651),(160,19999309867),(174,117660227911766),(179,1071952929991278631),(188,11289668611578937106450),(189,1153040266158522525),(190,34458075469069042502090770),(192,1139544311555612853),(196,76473487157030168680571050),(197,8929061902373466046630),(198,15680227917992938979370),(206,71939461931154746920763562),(216,113809990828177),(217,8966176083946465984686),(225,574474002033400409435051335854),(229,6863017558368784269427),(234,9445872513348709843125),(239,1441184319908610073),(252,34760417753075723381891134),(257,544759813427198308464242081834),(259,14429921343),(260,102816283967549),(268,11585118260682304167978),(270,1153056210419384480),(282,138551150198940),(283,34760565381074805980643366),(287,9298249004114326233178),(288,299616552414600992929029488720),(290,1153060609204125869),(302,247614002861602096447494873094),(313,76473708765686172980248776),(317,12765845008632473411666),(318,1878064824006098994),(319,5192923331157036125151553323172044),(324,8781690634858846077094),(329,130857655984303),(331,1896081970489393208),(332,108202919603130170362896454),(337,1116988371072901145),(341,8966167083895043580058),(343,128104380170377),(349,1486237360290627659),(350,32039412254177977467813894),(351,55501962291568291390370549320192196678),(357,227808473316528056540720521230),(363,1139547610224918688),(365,10738704529),(375,1071976022286131401),(379,9187550532427431927977),(384,7969961829225159319755),(393,71939498968770178855420046),(398,27808651550416138681237526),(411,12470404365078758055954),(412,282280555275775397087943393298),(423,2028476197083329784508317662986258),(431,1562817797355700284),(437,15975443351874511831069),(439,309521584070567438007828676663),(440,287236849790274271574143680582),(441,4058707067570382848026),(442,284759458296147542561427701798),(465,1121521666105204940),(466,1026940026482163865),(470,9445854480258100175032),(471,9335047884785880612942),(482,8356662278288005366263019322441762),(498,130306826453197),(499,1657393389329047629),(503,1666466566462398514),(509,76473745663674071132086487),(510,8929210537655722918042),(521,1765463286772056142),(537,136903627743435),(540,194620672491619),(541,194621209362531),(542,194621209395299),(544,15705358563),(545,16242229475),(546,16242262243),(562,140753126613191),(564,9003105614086855344295),(565,76171255918323485374070991),(566,9445773416014898585750),(570,1071983711954198567),(575,10335928353),(577,36271648864116496652468258),(581,5192920855579188991284660154302664),(582,136355079921832),(584,63145347823023719496319548222385512474),(591,1121521666105155791),(592,37782953631507185939152930),(595,73148683047312037668110543),(606,16980467919),(607,9335124487216131694765),(608,9335151508263737663692),(609,37783396492986990253768733),(610,130307833036972),(611,1157554310743449766),(642,309521584107429387213960642585),(654,633901471628318969761451409588),(655,2535590913185958623057218462302242),(658,13724918087124272185396),(659,931043344219167655751412285492),(660,921139219441970303187357696050),(665,1139544311555645621),(666,1139547610359202005),(668,111838699131638170830815314),(669,1117027414004367540),(670,9298262511619103187123),(671,9298276039463032750258),(674,120960977158227),(681,11585073225236054728730),(684,120409141239978),(692,100616052613262),(698,103366643802269),(700,36272091640017462015500322),(705,9445872506202689700028),(707,9335151508263267696812),(711,237501894344766),(717,1751936541212688390),(718,8781686124661679145102),(719,213311967100962),(720,963869287847886934),(721,1823994135250616326),(722,1044962122311327951),(723,224856839192610),(724,1117021357562339383),(725,2097263),(726,3481969),(727,3547451),(728,309517352055422027111600873532),(730,3350811),(731,3547421),(732,216060746170402),(733,9187573052624927580329),(734,3187043),(736,222108060123170),(737,129208119910575),(738,3186987),(740,13356212885382383886434),(741,3285287),(742,1058466323251216591),(743,1094477526137757862),(744,3219763),(746,297269464129486854),(747,37783396502000237628121122),(748,118209782169742),(749,3219795),(751,3383607),(752,37783212003037601944272976),(753,3449143),(754,33248928441669358700707866),(755,3383611),(756,118209178165311),(758,4612167957469895024682),(760,133606502392039),(761,16040878255),(767,3547457),(768,71939572746743123132670154),(769,17181794535),(770,14647165200672710262850),(771,1089990971021205705),(772,14429659278),(773,15052993570294320398402),(774,1026942225639629000),(775,3318091),(777,1089991520709894349),(778,77380587498749893323432143),(779,14942313105852063088706),(781,272375221794155386476199108637),(783,534854176828936409132123234440),(784,8523422700980582056135),(785,3514703),(786,3187027),(787,136355885326525),(789,76171477315281164491440278),(791,140751784247456),(793,15975560445464823652402),(795,1630371791766306890),(796,1139544861982884040),(799,1135024766324490272),(801,8781695141208057634991),(802,139104597270716),(803,15772016806),(804,1666466560019808338),(805,120960977576090),(806,100949254004974105169363023),(809,120960977576123),(811,1117027414004408500),(812,133605831188693),(814,60149879276341713127301508844763824162),(815,7674566195825435852936),(816,3383659),(817,3416427),(819,2231330005192241800838497230733354),(821,435603970086660710456275354343698753585184),(822,40378910950394528386575340148883947546),(824,1950092727538876448),(825,7342821598852384894694997286027371),(826,1094478076094898330),(827,37783396502004084039499810),(828,7342868640573877739147092720189547),(829,13651153631026661179442),(831,3449203),(837,15680227915793647288390),(840,14698152078),(841,76473745623141674552754376),(843,104575551798932480008347677),(844,133605831123122),(846,8966158070098450620623),(847,190772650164286),(849,140751246958737),(851,1153040265755492497),(852,1058459725644292241),(853,130855844045002),(854,11806195462790361382941),(855,8929215044004330725581),(856,66498742218954119836795020),(857,1693419988130267197),(906,74962366992199753001402566),(919,100065290084406),(924,17248469046),(1008,1094495120471548102),(1009,15436726383),(1010,1612349146718330947),(1011,309521584107528491697550639166),(1012,1612349146718330915),(1013,125359158403281),(1014,8966104026902922125513),(1015,3383655),(1016,1396207701826396210),(1017,102816283074587),(1018,3449209),(1019,3088705),(1020,3547447),(1021,130855508238478),(1022,12215238719),(1023,1693419988130259032),(1024,227056533880894),(1025,36574064795464792835342392),(1026,7707625170971151912696707281289250),(1027,77380587624863328548651220),(1028,1896081971361808439),(1029,17248788687),(1030,8486470664938361307336),(1031,4464634540025912688710),(1032,3481959),(1033,34760011924705551143452694),(1034,4464634540025644253246),(1035,9445759874425798467729),(1036,117661771620438),(1037,103366643802266),(1038,100615380738099),(1039,74962182506742967994745030),(1040,1094495670428688586),(1041,1026940026280878283),(1042,71939498959765728715653262),(1043,118210788794518),(1044,4612167960768430080062),(1045,14765744335),(1046,1058448728514674830),(1047,1094478076094898346),(1048,1116992766971658265),(1049,235302871089214),(1050,33248928306542126614069270),(1051,136353334550648),(1052,1116978477548412987),(1053,1089992070801309908),(1054,130855776673962),(1055,50478224155869445255217178),(1056,130855776673958),(1057,12483739711),(1058,77681896602935217295507598),(1059,15053083660431359901748),(1060,12483674175),(1061,1058448728716075162),(1062,10067517582),(1063,15680754840248651669574),(1064,995408229805039670),(1065,247615514129579597174357114886),(1066,14020088512500382261301),(1067,118211527385238),(1068,9187550532427431993513),(1069,14020088505352482938909),(1070,37782437010074333683646490),(1071,9445759907415308107930),(1072,1139547611231568050),(1073,140751448645785),(1074,13577366648683972329552),(1075,113811198836890),(1076,12214984758),(1077,113811198754843),(1078,3481935),(1079,9445854496202495033497),(1080,1715905546915610656),(1081,3383643),(1082,3416379),(1083,37783212003029904557326396),(1084,1135026967227105375),(1085,30226244885683271100694562),(1086,1026942225773895887),(1087,1139536064547512480),(1088,1040449725382910154),(1089,230904824578110),(1090,36574064790961193207971896),(1091,1139536063943147673),(1092,139103523545288),(1093,12618090910408166268950),(1094,14630510679),(1095,9335174031210079281335),(1096,11843327642267988451354),(1097,1139528363737342043),(1098,1153060608197214364),(1099,117661636878422),(1100,125358554357967),(1101,981902378725531702),(1102,125908712865887),(1103,117658146824271),(1104,36574286084318489246892064),(1105,2629943),(1106,153522398556539472355841482774),(1107,140754468774108),(1108,3449175),(1109,3383639),(1110,74962182506742967994884294),(1111,272373408220917990300324544582),(1112,1117010361103884343),(1113,9445872513350522077372),(1114,9187514494833246453960),(1115,3416445),(1116,13892845722),(1117,13893066912),(1118,14315123807345938333762),(1119,140754468774076),(1120,1135006073687965820),(1121,2072814),(1122,11745362074),(1123,9445872513350522044600),(1124,133606032556210),(1125,16309330098),(1127,102816283836559),(1128,120409073827982),(1129,1171534),(1130,11745312918),(1131,12550791318),(1132,1062978718233223343),(1133,113811198787734),(1134,17181565103),(1135,18136064262251954405949466),(1136,13691846830),(1137,1139547611231699122),(1138,9445854480806110822553),(1139,3416411),(1140,27506309415048039130251290),(1141,34760011924706101771681818),(1142,127008023118031),(1143,9445872513350522175704),(1144,120960977617103),(1145,1040432130981970062),(1146,7896143326083057901743),(1147,8486484121853924925523),(1148,8929260079443331440723),(1149,138548934582331),(1150,1035930179346415677),(1151,1089973374874959933),(1152,1071959527396786318),(1153,138550143320125),(1154,13208413752811003101222),(1155,9445854487405529841750),(1156,16309330130),(1157,15973662806),(1158,205065629892642),(1159,36272091640017462015459362),(1160,140754200338616),(1161,309521583849251543470790049826),(1162,1071985917487980717),(1163,138554371612844),(1164,37783396492995787353686090),(1165,1053941280395296874),(1166,3383667),(1167,1711436585058926652),(1168,1445724207044067388),(1169,37782879880554190159151136),(1170,37783211921947516931080224),(1171,37783211921947516662448157),(1172,3121515),(1173,1670895942142591056),(1174,102816753819802),(1175,3121529),(1176,37783396497499936804012088),(1177,9445854487404791562400),(1178,28714165183877209697525786),(1179,247613398103517356855681761286),(1180,54429315383302),(1181,139102918713405),(1182,3416435),(1183,98967724851368),(1184,1842040973782655010),(1185,136349642858551),(1186,9150562459341049888929),(1187,120960977617083),(1188,14020088512500852416604),(1189,626472622208519147851827871956),(1190,14020088512500852293692),(1191,1117005962520502327),(1192,10334953487),(1193,34714767393885933439736153246948746368830727987234),(1194,12215132214),(1195,130857656139931),(1196,130857656139919),(1197,1693419987257720888),(1198,117659489394774),(1199,284754923200821343185275166746),(1200,13651108582383788974135),(1201,1157554310810820750),(1202,54102935579374876742590486),(1203,284758853980834210783664201807),(1205,3481963),(1206,1094498968896454834),(1207,129205167079578),(1208,9445759907411348627601),(1209,4612181466067404996650),(1210,3948017612972844769342),(1212,13892960399),(1213,1695887),(1214,9298248997517256466510),(1215,9445759906865351352480),(1216,1071985917890781326),(1217,8412683686994054316182),(1218,118211393167510),(1219,1094495120404332698),(1220,3449191),(1221,1040449725315760270),(1222,1026942225773961416),(1223,9445854487404791201949),(1224,8412710711340798935190),(1225,8412710711340798976150),(1226,114363102478511),(1227,1103507267595632840),(1228,125358889951436),(1229,140752254009501),(1230,136904500256972),(1231,141301808054422),(1232,136351858401432),(1233,1026938926232289430),(1234,1026942225236975816),(1235,633901471628318969762189869268),(1236,8195009592078595304595242908794914),(1237,125359158419656),(1238,13872496542762007986201),(1239,15973621921),(1240,141302076489870),(1241,1071971074416271502),(1242,1135011022027186332),(1243,1153058408300879929),(1244,833265998635532440),(1245,77380440032889742756085960),(1246,2089335803481215101656723234390050),(1247,113813011087535),(1248,120960977207450),(1249,8486326530506415726742),(1250,1035928531555958934),(1251,125908712800351),(1252,109416789780675346681192522),(1253,9298230999068712870090),(1254,1117012568180719711),(1255,77380550735878780488450260),(1256,1026924631440031901),(1257,10738679953),(1258,981897980679020598),(1259,981897978665754648),(1260,8539496118570510738765132255911974),(1261,1094477526070509718),(1262,140751985549472),(1263,9445849976108381110424),(1264,119861130412127),(1265,125908444364895),(1266,8929264583050610270409),(1267,1094477526070542490),(1268,2535600817310735779875735797661730),(1269,477436539572674594),(1270,140752253952160),(1271,1153060607526248608),(1272,1121529913046376658),(1273,1053959974374162527),(1274,117661569777759),(1275,117661570023519),(1277,1035947775424774239),(1278,119861130149983),(1279,121506236194840),(1280,11806479223652149010464),(1281,5192920855579188982270863561269447),(1283,1261713),(1284,1103503417425625244),(1285,73450324125320197769986199),(1286,119311374598343),(1287,13892845718),(1288,130855844044998),(1289,1094495120471548054),(1290,1425569),(1291,17181761743),(1292,1094498968963555482),(1293,1425562),(1294,1058466322915647686),(1295,114859759342597480827494432),(1296,124830077341313519120465982),(1297,9445854496201354322089),(1298,141298653855886),(1299,120410617782426),(1300,76171477315286115179520183),(1301,133056142303399),(1302,36574286183415275114184760),(1303,309521584070634995852476137528),(1304,139104932946151),(1305,125359158263965),(1306,1153038616756863120),(1307,1099011915513651410),(1308,14765744338),(1309,11806479191216153165853),(1310,1026938926232289433),(1311,3514715),(1312,125358889861273),(1313,1121529913046130869),(1314,32342381650910976496230442),(1315,134702725243050),(1316,113811198918798),(1317,130855844044955),(1318,102816485294234),(1319,1094495670428688589),(1320,84122707042446),(1321,9445872510601139028177),(1322,1099011914909311159),(1323,71939646596776408078729384),(1324,4058707068669961633824),(1325,14362615894),(1326,8486475169637500305608),(1327,12282175630),(1328,819754099772031030),(1329,73450729886136926427529384),(1330,1508774601827303498),(1331,299612622593935916802236678166),(1332,13208413752811003330630),(1333,1094503914618151066),(1334,1425551),(1335,9187573052624927908041),(1336,1058460275534569670),(1337,13651153631026661310546),(1338,13624410254),(1339,228705801322558),(1340,133605831155925),(1341,209464347836478),(1342,37783212003037601273184318),(1343,117659959304343),(1344,1058449279075868826),(1345,1040450275608510671),(1346,75264598424583762018476232),(1347,9445872510601139028172),(1348,284744949599716521992184397846),(1349,133055538471123),(1350,33248928306543775545901082),(1351,3514711),(1352,1089973376687325334),(1353,120960977617099),(1354,9003105606939157643476),(1355,12214722614),(1356,284755831186615783449415794710),(1357,9187550532427432255689),(1358,96218006110353),(1359,10738688150),(1360,9298217483321558556876),(1361,15973343402),(1362,916177787583101432530488442964),(1363,16980582638),(1364,1310870),(1365,9298253517067185127626),(1366,233103847833662),(1367,886453928234821572930602188806),(1368,119861331804371),(1369,118761685926041),(1370,12766097270135124099163),(1371,118211594469465),(1372,12618090910408166268998),(1373,71939572733229025648525512),(1374,77380587624863328548651225),(1375,8929206035155875692742),(1376,136903963369680),(1377,633901471628318969762189910232),(1378,9445872510600199184563),(1379,1139547611231781084),(1380,1058460275534569647),(1381,2040046),(1382,140753394925773),(1383,1094503917638443206),(1384,623996742166823858302160109778),(1385,502641438866647457640632434748),(1386,11806479191216354689056),(1387,8929215044004330766538),(1388,309521584070535899066608844832),(1389,8486475169637231820950),(1390,8486475169637231820983),(1391,10537353358),(1392,16712032487),(1393,17181794511),(1394,71939646596776410226475208),(1395,127005338452137),(1396,12550643854),(1397,33248928306544325905694746),(1398,1090000867967975594),(1399,73450582312183786861117594),(1400,71032878431571747421151432),(1401,1071971074416623791),(1402,12550668438),(1403,633901471628318967562361249993),(1404,102816552321087),(1406,118210050842766),(1407,129207314825421),(1408,1022640630961644136171813126228),(1409,140751985574062),(1410,13355938164155175641165),(1411,450391852064268322),(1412,1711502556964552764),(1413,133605428519127),(1414,13892968618),(1415,9445759905215815090321),(1416,129207314825403),(1417,1040450275608510665),(1418,35063092015411040652771390),(1419,9298276039463033012434),(1420,120409073909910),(1421,129207382007962),(1422,1071983720075436198),(1423,130857723322594),(1424,133053592027315),(1425,1089973926376063130),(1426,129205234262173),(1427,1090000317138518221),(1428,1135041812513849533),(1429,128108541165735),(1430,9445872510050443632828),(1431,11745312791),(1432,9445854489054595702953),(1433,633901773822880383072436748441),(1434,1745070),(1435,8412701705241055789210),(1436,1135011021960085660),(1437,28714165179373609868795926),(1438,6899906535768877908119),(1439,1094498968359354550),(1440,1035946125889749142),(1441,9445872501803837882528),(1442,8966135553749580988598),(1443,1089973926376104090),(1444,102816082608270),(1445,130857655722126),(1446,1040432681274695830),(1447,968387731754762415),(1448,113813078007950),(1449,13960339631),(1450,8523413693780991590574),(1451,138554371711148),(1452,1040455773166624934),(1453,8929260061856581927062),(1454,13651113095330943262802),(1455,111829918476942290041921591),(1456,140752857792632),(1457,11437499272096421175334),(1458,125908511481958),(1459,71939498959767378251604110),(1460,128107534688406),(1461,131407344853191),(1462,77380440032882043557167256),(1463,134706416558269),(1464,8929210537655118815386),(1465,37783396497499936803749944),(1466,34760122461037210118594582),(1467,128108541427911),(1468,75264413948129777884455054),(1469,126458401571015),(1470,1071985919098724522),(1471,12215238750),(1472,140753260429406),(1473,129207314784410),(1474,102815075901590),(1475,633901470484503732605427482779),(1476,1089970077414260850),(1477,837768498281513018),(1478,120409074057386),(1479,819751350858743950),(1480,130853629149339),(1481,12617998506),(1482,1071960077957980330),(1483,133055739748507),(1484,13651108587333000773682),(1485,833262149740863630),(1486,1121521114201645228),(1487,121510666354899),(1488,9445872510601138765996),(1489,591806069499166404188506013862),(1490,11678212159),(1491,10268885134),(1492,227056533880891),(1493,1099011915781652655),(1494,5050921700294099916831578119569564),(1495,113811198918811),(1497,100949253964441708053258310),(1498,103916131229862),(1499,833265998367113358),(1500,1089950283050459253),(1501,12215132223),(1502,12550586510),(1503,12214992959),(1504,128655075131455),(1505,11678204054),(1506,1135040156668993653),(1507,1860050425496617010),(1508,118209782309018),(1509,8929205985121787617370),(1510,12617998496),(1511,77380550596252897046167708),(1512,8486321992267675230262),(1513,819754099772031039),(1514,119858981978175),(1515,138550679928895),(1516,1135028616763613340),(1517,9445867992705645412508),(1518,125358554357905),(1519,141303083786466),(1520,104576031423286146071388186),(1521,990912328639144093),(1522,73146875104243433854066857),(1523,9187528014429429596364),(1524,162184676409378),(1525,9150422813659485626426),(1526,134704335896755),(1527,117112015798416),(1528,9298212923638247186507),(1529,8597218685024632193230),(1530,15973343398),(1531,17181794479),(1532,114910240571529),(1533,1058466322848276625),(1534,15973441711),(1535,1076460378244366399),(1536,130853629149199),(1537,17181761711),(1538,9445759906861592846490),(1539,9445759904665791201440),(1540,1026942225773961431),(1541,8154438261760695328822),(1542,119861331779735),(1543,5111627768877078357285844914798621),(1544,108203104102101054196080678),(1545,77379665143526311039574161),(1546,9298194954321929101383),(1547,8781686124661678891150),(1548,15973343387),(1549,96218408771726),(1550,1135043460975263849),(1551,10738704526),(1552,15973343392),(1553,17248411808),(1554,100616052621465),(1555,215507903242246),(1556,8486331036854822174870),(1557,34759975017706604842237978),(1558,11745280145),(1559,1117025763930816617),(1560,1116991675178483832),(1561,8781708651456378822798),(1562,9445854487405596868768),(1563,109411845440759198718222378),(1564,968374537145204799),(1565,76171477315281164759933111),(1566,1026942225639727261),(1567,1135043461781430389),(1568,76171477310752275358351477),(1569,124806650757288),(1570,8412557571359201657000),(1571,1135041812513841332),(1572,8929206002164486258781),(1573,9150404784419448447030),(1574,42540407648905623353699518521886310600),(1575,1693419988130259000),(1576,129205234262191),(1577,1099011914909573335),(1578,1711436585058926621),(1579,940911810296795772580843454524),(1580,68915671624569631903293594),(1581,1153058407831904440),(1582,130857387352239),(1583,1058470170803429546),(1584,1040432681274720431),(1585,69823878640316744065187990),(1586,309521584070634995852744572988),(1587,62476251402708054862894843431422951458),(1588,1040449723772100783),(1589,93695994050526330485137430),(1591,1139513522210095258),(1592,133605361377451),(1593,12483674206),(1594,9445872513350522175672),(1595,589326259932021519129641607366),(1596,10201718808),(1597,1121521666105155729),(1598,130853628108839),(1599,1035926881885814886),(1601,1094495120404390089),(1602,233103847833659),(1603,114359947468889),(1604,11585897409256698110002),(1606,1153058406153846937),(1607,140754200338648),(1608,1099011913835569335),(1610,76171108344370893549854890),(1614,11745239063),(1616,102816082534545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a17dc0ff12e1 0x1b940f182511276 0x1b142fa868d05f6 0x1e843d1847b1442) (w 0x10c3cf84df09b6 0x1cd43d383f50476 0x18fc035890b0ec6 0x10c3cf806b120e)) (q (w 0xfd444f885e80d7 0x13843c489e101ee 0x18fc03586c50e6a 0x1ae021879f1216) (w 0x1b9405480eb0e05 0x257436280e305f6 0x1cd407480430f3e 0x1b145ee886289db))) (q (q (w 0x1c0c13580eb0dca 0x1e7c1fb83f107e6 0x24c02c45bf8086 0x20444b8ba68bd7) (w 0x18fe27685bf13c2 0x1cd233ec4ed00d5 0x5740408ba712ba 0x2c5c2f987348e3b)) (q (w 0x263c3d38c650f4a 0x1ea41a18bdd042e 0x1b1438184070802 0x16fc38e86e501d6) (w 0x10c3cf867d07c2 0x132407487630476 0x6c233ec06b1216 0x3ac36287030152)))) (q (q (q (w 0x18fc2df86e513c2 0x574035867d09da 0x1c3c28b871280d7 0x132c26687cc8363) (w 0x16fe0ed825089db 0x13fa31fc1db0df5 0x26d410744ff8662 0xfac633467d8416)) (q (w 0x95c1be471d8ade 0x5a4004479d84a6 0x2b9426a87ba8f3f 0x114413184530f1e) (w 0x147628e8560912f 0x1b7244fcb6f0abd 0x1af2418c9431062 0x12ba466c6d303b6))) (q (q (w 0x25d43c0490785a6 0xdca485c2570ef2 0x4940c5493b82de 0x257603780988317) (w 0x31ba104c13d0411 0x1ada4b4c117188a 0x5dc1b94971842a 0x142d980a692ef)) (q (w 0x16ce13a8460800b 0x1c424dac4b70f25 0x253c3a5463f8c7e 0x29840ed8c30929f) (w 0x8bc1168b8a93f3 0x5dc1988500845b 0x1c7c3bc887a845f 0x1c40dd4a058f56))))) (q (q (q (q (w 0x10dc1ba4a218232 0x56c256437584ea 0x178625b85e094c3 0x2b963b58c4f0ee1) (w 0x75257dc7ad022d 0x1b2c08b4b6f83ca 0x1e644da85729763 0x28a621f8a289863)) (q (w 0x12344f282cf1101 0x2d942d288ad103e 0x62a246c459050e 0x114c237418b821a) (w 0x2a0c1ae8abe98db 0xa1c1c54abf850e 0x231c606850a98df 0x13744124c818a56))) (q (q (w 0x12dc53e4c8b850e 0x325e16786aa9927 0x258a64cc0a91171 0x11a42c94963809a) (w 0x327e01f86909937 0x39253ac03f14e9 0x72651c03f010e 0x7602b805b0552)) (q (w 0x39a652c0871551 0x4e41574ca7809a 0xabe0438c388273 0x31d25ffcbff0ff9) (w 0x114c1554c398b2a 0x22ce2ca88b28557 0x225a463c595118d 0x8ac11648978992)))) (q (q (q (w 0x7fe11d81fe8457 0x7f2100c23b0401 0x137c32141fd8476 0x190e2078bb2845b) (w 0xb6a024c5990091 0x136461942db81de 0x2bbe0bf8aee9767 0x31720cec5f30339)) (q (w 0xffc2604c3389be 0x2bde1318af68983 0x2c1a241c44b0905 0x41c2eb4b078206) (w 0xd3e12b834e8baf 0x205a4c7c599131d 0x8ec54640f981f2 0x2a3611d8aea902f))) (q (q (w 0x2bca058c23b0161 0x13345344aeb89c2 0x2bce11d8c6a94d3 0x13025f0c40f17c1) (w 0xa9457b44c18a62 0x175e22785d695ef 0x2a62635c5951901 0x13541ba440d881a)) (q (w 0x2a662cb8b3286eb 0x2bf2599c02b16e1 0x56408b4c7581ae 0x32061fa842882b3) (w 0xeea654c4370819 0xc9c655c4310c5e 0x2fac3b14cad93be 0x2fae05187128ec7)))))) (q (q (q (q (q (w 0x32be3b283e90df9 0x34e20080d30859 0x32c6217882315ad 0x281c01f8bdd0cbd) (w 0x222c13a87ae8cbf 0xbbc6554cb386f6 0x1e743bb4cb58862 0x1e8c1cc86ee996f)) (q (w 0x1c2c05187ae8f47 0x32ee1fa842e9973 0x1e863d083990dd9 0x152a65ec5170de9) (w 0xfa40d84cbf92a6 0x15bc5e585730ade 0x2ece0278bb28363 0x2f2e2188bf90139))) (q (q (w 0x2212256c4db0959 0x4412e4885899a 0x12c57e425d88ba 0x2fe6020816288bb) (w 0x31042a5847b18fd 0x2c141ab851e9983 0x147e10d885b0ade 0x29720a3c14702d1)) (q (w 0x216e1a08aff1332 0x254a5f2c10d17c9 0x4cc24649538942 0x4ce26e85a516b2) (w 0x9aa246c0a901c1 0xc142144b139626 0x330e26686cc96b3 0x3316391877f10f5)))) (q (q (q (w 0x58a663c0411695 0x291a664c20f038a 0x30ec29f85cf02c2 0x5860c285f31756) (w 0x29ac2208aef0a7d 0x270c4ed453f830a 0xb3c27149c3830a 0x136c1494a4785a6)) (q (w 0x2bbe5fb8c728527 0xf72528c04514a1 0xc452a896d0af6 0x29ac105820f0882) (w 0x83411489689997 0x332e0c28cca999b 0x25a6666814912d1 0x149a666c18512d9))) (q (q (w 0x77c2d34527921a 0x333e42b828a921b 0x1762668c0450da5 0x136c6634cd38096) (w 0x335626d8168998f 0x309266bc02d175d 0x9d43ca4cd981da 0x9841ac8ada99b7)) (q (w 0xcc45cc4cdd868e 0xdec66d87ce9733 0x33745a04cdb9116 0x20042fa866a99bb) (w 0x15640188b708cd7 0x33861698b7099bf 0x338e3b584d50ec1 0x16720d0c1a11589))))) (q (q (q (q (w 0x1562562c02f004e 0x16725e4ccdf1792 0x337e167804f130e 0x17bc128881d03fd) (w 0x237435d45ef8bfa 0x339607b85990bfb 0x9ac2458acd0b05 0x3c407245838b32)) (q (w 0x28d651a834499cf 0x2b62674c22115b1 0x33ae3a087451206 0x33b63d7840f0f21) (w 0x8fa677c40f0d8d 0x337a11fc97d081e 0x1bf266fc4e1158a 0x286a607c58d181e))) (q (q (w 0x3441864cf1816e 0xa3405b82cf009a 0x337c67840d184c6 0x337e05b8ca6851b) (w 0x27d2678c14d041d 0xa34679c0b7140e 0x281c46a86ba851b 0xfcc4784cf5816e)) (q (w 0xd0448480871306 0x33de0438b4091e3 0x2492478c34111e2 0xa32607cc0f11f6) (w 0x3334035428d91e2 0x10c4f08ae30882 0x226418548f1911a 0xe846068b1699f3)))) (q (q (q (w 0x2d642c94cfb8752 0xcf41c28cf896b3 0xa3404388f099f3 0x165c444842899fb) (w 0x226419e898299ff 0x2d641c549838636 0x2d66213841d0846 0xbc5ac89950045)) (q (w 0x261402685d901ca 0x2d6614688f119fa 0x1afa4b1c96315c5 0x3c44b8c25112e2) (w 0x2aa461688d701d2 0x2a7a680c58d09c6 0x34042c9899f084a 0x78c4ad86950bfe))) (q (q (w 0xea41d589cd13ae 0x33f44788ced071e 0x7d234ac28d16b2 0x241408c81cd1736) (w 0x78c68085f50fde 0x2eb40168181139a 0x3c402588d517b2 0x10c443184e313fe)) (q (w 0x33b42c485930852 0x97c1368b41067a 0x1a541c5828b16d2 0x33f414688f116b2) (w 0x21340168a248d2b 0x12c35d499f8bb2 0x267c5d6c03f153f 0xa3467e88f10d2a))))))) (q (q (q (q (q (q (w 0x2fdc50a8aa88d2b 0x255c2ec499f99fa 0x1a544cf859112b2 0x2aa234ac28d11e2) (w 0x215c145838b0846 0x2d6467e88f10d2a 0x12c5a54695851a 0x140c4e28bab12b3)) (q (w 0x2d0434a84410a12 0xa345ac8cfd11e2 0x19bc34d8cbe851b 0xe6c33286610fea) (w 0x11ec2c489190c6e 0x2dc234ac437096e 0x23745ad48f18176 0xf7e1fe83de933f))) (q (q (w 0x226421485910615 0xf5c19d8381070a 0x9b41948ab687fb 0x1fd45348b5d0a92) (w 0x1a6c35087ef123a 0xf5a55bc47b086e 0x267a180c33b0602 0xb3c1fe83dd0176)) (q (w 0xff62cb83f5114e 0x165c51c833b04fd 0x333c1c5427f87ea 0x2d663658898933f) (w 0x2adc4a44b718642 0x1f2c61f87c7197f 0x333e3dd87c30f7e 0x30fc3e38ab70ad9)))) (q (q (q (w 0x2ade3e584b70f86 0x33f62cc83a9191d 0x303a65fc517197d 0x152a607c58d03c6) (w 0x340623d81e3178a 0x340e1c383050b25 0x10dc48c8061101d 0x1863e187bf187e)) (q (w 0x1f2c61f84b70481 0x90623d85890f7e 0x162425b892b16b9 0x56c32b8644901f) (w 0xfd42cb8abd0222 0x191425384c48c8b 0x184c1fa8597157a 0x25fc07b85fc894f))) (q (q (w 0x165c453828d094e 0xa341fe45fd87ea 0x2b5a2fec5fd07fb 0x164c29a84290606) (w 0xff430985fd133a 0x165c1fa88a7051a 0x9941718ad68607 0x17f605b83de87fb)) (q (w 0x131232bc0f713e9 0x2af432283fd05a6 0xa341fa85fd0b2e 0xff432b842c87fb) (w 0xc0e1fa83030b2e 0xff63d384110f2d 0x2dc073802b07b9 0x2672495c0870c8b))))) (q (q (q (q (w 0x17f42cb88a70592 0x14d441d42c987ea 0xfd449583030592 0xb3c1ef42c9851a) (w 0x337a181c28d016e 0x33cc181c303010e 0x42c4d08c288bfb 0x2d6c4e28bc91672)) (q (w 0x38407a80f119a6 0xa342fe8087016e 0x280c145497f8592 0x2d04647838b0676) (w 0xc0c2fe80870752 0xa34164897f0b32 0x10c46e89fc8593 0x2b62181c2c9111a))) (q (q (w 0x17f63e987cf11fa 0x2bf40168baf16b5 0xc0c043804d0bb2 0x16344b84303851a) (w 0x25fe0438cdc92e3 0xa34164830313c2 0xb2605b864a851b 0x1d92181c2211141)) (q (w 0x1e62501c761081e 0x22b25adc7b7081e 0x285c14648ad98da 0x296a5aec82b1016) (w 0x1444fe4baf911a 0x137465a8081174e 0x2234021828d175e 0x18343554c2996ba)))) (q (q (q (w 0x10c42178c29076a 0x10c44e84dd175e 0x1aae1468b5d111a 0x164c14684df13ed) (w 0x270605b89c093ef 0x33cc4f04b5d93c2 0xa32355c6ab175f 0x207a614c6ab11da)) (q (w 0x1aaa40fc37f088a 0x43c0fa4c6d9256 0x11b413581cd022a 0x106420f838b050a) (w 0x3d463683f307e2 0xa3404380b701c2 0x1f8456141f58d56 0xfc41358285090a))) (q (q (w 0x323c56083f507e6 0xa340fa85990752 0x137c35d41f58d56 0x1cda636c0f708db) (w 0x1b0a65ac733081e 0x33be07b8cdf99de 0x7d46774cf3885e 0x7d63558ca51852)) (q (w 0x2bf40c280b5119d 0x1c0420787048d57 0x30a651d86b6919f 0x2af2282c58d0a09) (w 0x34161d4899905ce 0x266434e4d07885a 0x334c35d469d9132 0x2dc2ec80e100aa)))))) (q (q (q (q (q (w 0x329202ac08703ea 0x2aa2684c1f50846 0x156043805519de 0xc6c5b282871345) (w 0xa3422c808700aa 0x2fbc41d405583ea 0x27840fa8b5d01ee 0xac1ef49a380aa)) (q (w 0x268c20e80b701c6 0x268e02a81f513c2 0x106c50b4bef9056 0x7d44d1828d17de) (w 0x2fbc44686c497df 0x7d402a89a30642 0x2d7421389f680ab 0x268e02a81f51616))) (q (q (w 0x278c4fbcbdd13e9 0x10741f88ca516bb 0x20aa4d1c1f51346 0xa344d18a170836) (w 0x33bc21649a383ea 0x21c5b2898297df 0x34365ee8cde9a17 0x34240438389067a)) (q (w 0x1540fa89c713c2 0x342c0214d099346 0x7d422c8d09142e 0xa344d1888d00aa) (w 0x7d62c68a8880ab 0xa3627d84351159 0x21c62c688710add 0x2bfc3468329178d)))) (q (q (q (w 0x268e1c789990a9a 0xe2448e83290cf5 0x7d412880710bea 0x85c4d1842b01d2) (w 0x76c28b858d02ee 0x201c566827e9513 0x201e04f855284ff 0x2b34101813d15d9)) (q (w 0x18cc42b420385be 0x80c33d826b0d0a 0x80e28b858d02ee 0x1eea160c2c11331) (w 0xb3c47842418482 0x1a1616189988c67 0x2b364dd835d1a05 0xe1a5e3c4450265))) (q (q (w 0x340e1828a8706ba 0x4cc22282d11101 0xe9c3e3826a9a13 0x2a846674d0b8752) (w 0x3424140844304d6 0x16442cc841718ee 0xfc41f983f507c2 0x3304497894898ef)) (q (w 0x1f2c3e187c70f7e 0x24be08a810f0226 0x24244cc87ed04d5 0x11ec2f047ed8682) (w 0x1f1c61f87bb0f7e 0x7c22f0c5890f96 0x156c0d38095026a 0xa0c24282b10ac2))))) (q (q (q (q (w 0x2562cc843100aa 0x2c5a09ac3cf0619 0x26944e542b18882 0x26ea684c659162e) (w 0x231c5ec4c4d989a 0x1f42047c0fb011e 0x15435e40fb8bfa 0x33a43e945fd81ee)) (q (w 0x25c2674c7cf0e16 0x3c4074895b0fee 0x257c3b847f781ee 0x34463ed87111a1f) (w 0x1af44a180fb0fee 0x1542c6809f0172 0x192c07b80f101d2 0xeac1c78a1509be))) (q (q (w 0xe0406a8b368c97 0x1c2c4af876a9a27 0x345607880e90f9e 0x1fd468a895b1a21) (w 0x17f44a189710bf2 0x27c05c8a1509be 0x192c4a582e307ba 0xeac1c789990b26)) (q (w 0x3dc07880e90742 0x192e21780f70d96 0x164c1c68b6b167d 0x242459b8d130172) (w 0x10bc02a864b0682 0x2d6c11f83028c97 0xfa450243038b1a 0x337a59bc4b50ae6)))) (q (q (q (w 0x192e21780f70c96 0x23ec1108bcd0ee5 0x2f144504b6b8422 0x3ac35a4d118b1a) (w 0xe3c35b8b6b1a22 0xe045134d138756 0xe0668980ad01c2 0xe04689c6cb1331)) (q (w 0xb246854381993e 0x2c2c1c04d158742 0x3ac18143819a2a 0x345e16d88ce9a2b) (w 0xbc201bc0a9006d 0x120459b8a75006a 0x17e445b87f50a9e 0x94429085230bee))) (q (q (w 0x163411080eb1142 0x2d6c1d589d7071e 0x165c4e3899905aa 0x337c68b842519be) (w 0x10944a18381139a 0x15432585970e72 0x1fdc67442f18756 0x99c5c1885b0172)) (q (w 0x238407880e90b1a 0xe3c2c984d709b6 0x26641a08afe8703 0x192e1d088a704e6) (w 0x1f6a1c0c381085d 0xd0404f80b91a1e 0x1d6c3888aff1706 0x3c432583811a16)))))))) (q (q (q (q (q (q (q (w 0x20c41d0842f01d2 0xe0602a83ab05e2 0x2664228845517bd 0xe0617883810592) (w 0xc0c568837f159d 0x7744e383a1071e 0x1544ea83ab13ae 0xe046794303939a)) (q (w 0x11e41818cec8c97 0x17e43fa854f12b6 0xe3c2c680eb1476 0x27541d589d703ba) (w 0xc0e5ad89cd00aa 0x10941818037119d 0x271c4cc864b0b2e 0xe841d582f10702))) (q (q (w 0x154605874a806f 0x88407588a085e3 0x16343e58c3f0e12 0xfd41c7898d0703) (w 0x24244c6464b87ee 0x27fc0ee864b0682 0xe841f98d0b0756 0x2b3e20787b08c97)) (q (w 0x1dd259bc9b5096e 0x1c92605c58d1216 0x14846058913123e 0x22dc2b988a10a46) (w 0x153c11083e10bee 0x3ac51d85f90fea 0x266420288cf0b1a 0xe3c4e3888916b6)))) (q (q (q (w 0x27fc32589cd03ba 0xc0c01b82f10756 0x266420288cf1112 0xdc178864b138e) (w 0xbc65678792806f 0x76c07a87390861 0x3442567c0551062 0x302e07b80e90442)) (q (w 0x1f52676c0f70daa 0x189425b8439154a 0x11ec45e88710b7a 0x152a225c44b0a86) (w 0x1e0422546259772 0x21c425b84bb0897 0x24743fa86250a86 0x28ec11085f50bf2))) (q (q (w 0x1b541de836d0b1a 0x3a4676839b073a 0x145c438454381ee 0x1bd437884b70442) (w 0x3d407485430dde 0x22f606a83da8a87 0x1adc2a183411426 0x2b3c21580f101ee)) (q (w 0xf440704543806e 0x3ac37580831566 0x88461f892501d2 0x115c3e5870918a6) (w 0xfc41fb826b08a2 0x16342a183e107e6 0x33fa2a1c037159e 0x150c2cb83f5114e))))) (q (q (q (q (w 0x3dc3694543806e 0x1f1c4d5842b1427 0x150e01b8543154b 0x3dc0748bc510e1) (w 0x22f645e83889773 0xb24135845117bd 0x2b3c1108bb9096a 0x10a421588bd0676)) (q (w 0x1bf2676c0370a86 0x9ac5448b830172 0x1ce467687090e1e 0x22f419d80f100aa) (w 0xdc2a1842b0852 0x2e44af87729513 0x1c4c1358b83013e 0x2b3c54487cb0fba))) (q (q (w 0x3c407480550e72 0x10ac21488bd0676 0x22f41a080370a86 0x10c2544c0370856) (w 0x88449280e917be 0x11543e58709187e 0x2f7e135858d08a2 0xd044848ad114b9)) (q (w 0xfcc1f883f717be 0x2b3c2a18a8907c2 0x165c6404543806e 0x2a242a18aa49513) (w 0x33bc2154543806e 0x2b3e2a18037154b 0x337c011808314a1 0x17fc51d80eb13ae)))) (q (q (q (w 0x1634110891f0d4a 0x20c5288cb497bf 0x249407589d719be 0x16341788bdf047e) (w 0x273402a89d503b6 0x28cc467822107c2 0xdc67f8b5b159e 0x10c2640c543138e)) (q (w 0x150c01b8ced99de 0xbac0a884ae99e7 0xcf44d2826b0046 0x1644684843f14ba) (w 0x2b3c01b8cff19e6 0x32066408543138e 0x20c5598b9701c1 0x3a407589d7172f))) (q (q (w 0x884640823f124a 0x2b3c1f08a33119e 0x27340ed8cff16b6 0xdc2a189d5138e) (w 0x10ba01bc0550b1a 0xb241354543928a 0xdc4f089e31356 0x2b3e2088798928b)) (q (w 0x251421583591471 0x278c4f089ab0cae 0xe643714037806e 0x320607586b6928b) (w 0x22042208cfb141d 0x3d44188a3a99e7 0x342602a858d01d2 0x343e01b88dd0045)))))) (q (q (q (q (q (w 0x1c2c25b847b1261 0x2f1449282210e1a 0x4cc36a89318b1a 0x3c4074844507c2) (w 0x15407a883101ee 0x1b5448c86d09a23 0x33ac4ca82b30d9e 0x10a41c78bc719d2)) (q (w 0x3d407b88311a22 0x1542c680e901e2 0x16a48ccd0f006e 0x32044984ce9808e) (w 0xf8420582ed19d2 0x154418874513fe 0x2f1c3068a33132a 0x10c4317842f0756))) (q (q (w 0x246668780371232 0x26543a14a139426 0x284c218842f0c1a 0x1b2a48cc0371232) (w 0x7744974a1381ee 0x10bc1d583e113fe 0x1d4c4768a130862 0xdc02a89190f8e)) (q (w 0x2d4c35d49199a1e 0xdc444842f01ee 0x2d4c39d49199232 0x8a48cc0371232) (w 0x24c2497c03716a6 0x88435b493187d2 0x1b5425b8bc516e6 0x2dce2cb86cd08f6)))) (q (q (q (w 0x1c343ec89310f61 0x1b4c498c59716e6 0x3dc4a188ed125e 0xdc07480f101ea) (w 0x24be48c80550e72 0x33ca5b9c80b0855 0xdc5b98999058a 0x2f1e49789190b2e)) (q (w 0x1ce40ed8c811261 0x26cc071493180aa 0x11c49886d29367 0x28cc5cb89ff1366) (w 0x4cc49785910856 0x2f1c2228919006e 0x3941c188449263 0x24c45a989790742))) (q (q (w 0x21164978919006e 0x24c65b9837f1211 0x24c46678c8700c1 0x1f2c5b288ed1422) (w 0x165c49788450f8e 0x211601b89190b22 0x2f1436a89270d6d 0x3a41f088ed8b1a)) (q (w 0x15441880f701e2 0x10a421880f51233 0x3dc3698cff1a1e 0x10c407b86cb0862) (w 0xdc4b18844924f 0xdfc06b830c908b 0x263421783d707ba 0x249c42280370582))))) (q (q (q (q (w 0x192c509842e81af 0x15449380d70ea6 0x26ac41540d7908a 0x192e01b88450583) (w 0x1a341a984371601 0x2adc03087c3187e 0x314c48d85a51982 0x2d943e58aa113f2)) (q (w 0x44c13384530f8e 0x454228810f08ae 0xef420985db00aa 0x165c325836d05e6) (w 0xdc42280d70b22 0x35e14b85f880c3 0x3c445887031a12 0x15444d8927071e))) (q (q (w 0x1844fd888d0f4e 0x2bc455882b0852f 0x249c43c82970c5e 0xdc0308a17113a) (w 0x84406b8250852f 0x3a445885310b02 0x2224449842f0776 0x163450b89fb052e)) (q (w 0x226c493838f006e 0x22343d3879b113a 0x1c0a06bc05500c2 0x1e9c07888b10986) (w 0x18344ca89fc852f 0xe3c01b8297085e 0x1e6c44e889b124e 0x223406b87a500aa)))) (q (q (q (w 0x296c21740d780c2 0x227406b88791112 0x150a06bc061111a 0x249c0308a791356) (w 0x136426e844101ae 0x1b4a14bc0370b26 0xf6c05c80fb0fee 0x10641dd883106b2)) (q (w 0x3a407880f501ee 0x3ee1c780550b1a 0x184c07d8a411955 0xdc2c984dd052e) (w 0x3ee06b892700c2 0x10bc07a86150775 0x18401b80fb07ea 0x295a07dc0d7124e))) (q (q (w 0x242214bc05511ba 0x114414b8601079e 0x3d42178453021e 0x252440486a0852f) (w 0x1efc14b87c3187e 0x99c228838f1542 0xf8402a87530f8e 0xdc17983af0f96)) (q (w 0x9a41dd80f5085e 0x35c1de892700c2 0x1374068429781f6 0xdc06b80fb052e) (w 0xb0401b40d180c2 0x1840688043111a 0x295c167899481af 0x223401b859100aa))))))) (q (q (q (q (q (q (w 0x114403080d10086 0x35e06b8453021e 0x223406b82cf1575 0x18406885910086) (w 0x103c3d94037806e 0xe9c67640618f2a 0x337a068c03713c2 0x165c5ec80d785b6)) (q (w 0xdc4f083a7154a 0x2bac50a40d181a2 0x3441d382810862 0x223452d80fb806e) (w 0xa7c57589fc852f 0xdc07d82970862 0xa0450840fb81a2 0x223401b80fb0086))) (q (q (w 0xe9c58140fb81a2 0x3ec2c880d109c2 0x3ec27089fd006e 0x23b436940d181a2) (w 0xf740188a2481f7 0x107c07b80d501b2 0x2c6a14bc41f0c8a 0xa5c2c942b1816e)) (q (w 0x327c54f429781a2 0x1aea1a9c0b71362 0xebe05b8c9f118a 0xa5c21883530855) (w 0xa5e0688037074e 0x1c021a9cacf0f51 0x195a1ddc7030822 0x248451d440f852e)))) (q (q (q (w 0x218c41889ff01d6 0xd4c01b80550b1a 0xfdc1dd83e113e6 0x197a209c29701a2) (w 0x564ff89f5002a 0x1a942ff825101d6 0x104c39c81db123e 0xf841fb83bb16d6)) (q (w 0x98c13080550b1a 0x27cc1a983fd006e 0x104e20780d1052e 0x10ac156865f13e9) (w 0x98c13084130987 0x104e2078297006e 0x15cc4ad84bb1989 0x17dc2fc88b70fea))) (q (q (w 0x28ec22785210a46 0x27fc1c780eb1142 0x218c21886031062 0xdc14780550b1a) (w 0xeec1f0840f07fa 0x14c614b80d107ee 0x1fd42b989130a9d 0x148c2fb85f9116e)) (q (w 0x3ac4508a3b0a42 0x1c6c00a858d0732 0x1ce420881db0eea 0xeec5b585310086) (w 0x98402a83e107ee 0x103c1fe803704c6 0x344209829706a6 0xdc13182610986))))) (q (q (q (q (w 0x1e5200ac40f052e 0xf6a021c7a50822 0x27ba14bc0b9068a 0xdc20780150b2e) (w 0x1294505401581a2 0x2c5c14280b70882 0x1541a087e11322 0xe9c131826104be)) (q (w 0xe9c54484291232 0x34400a859110c6 0x27d407b86d3006e 0x13ac2a7440f81ee) (w 0x17e445b87f50ae6 0x3ac5b58a3b0bee 0x27fc1fe83bb06a6 0xe9c1f083f507ee))) (q (q (w 0x103c21889ed071e 0x542c888631062 0x34401b80550b1a 0xc4406c8984802b) (w 0x103e01b80150502 0xe1c21480d90269 0x3442078591130a 0xdc00a8281074e)) (q (w 0x10c463b842a826b 0x97c1d387ed026a 0x54068803704c2 0x1aec46e8014826b) (w 0x107c415428181ee 0xa0600a828101a2 0x2a22207c22110e1 0xa0c5084413894e)))) (q (q (q (w 0x129600a84dd006e 0xbbe00a82ef006d 0x54177880b0861 0x13441242ef8502) (w 0x98c130842b053e 0xbbc1408015006e 0x29045b9886285df 0xf3c50580e0894f)) (q (w 0x11041fa8b1707a2 0x164426c886313da 0x5401b826100aa 0xbbc25280d10502) (w 0x11c64088ec85df 0xbbc14080151366 0xf3e06883f707c2 0x1dc405c883701c5))) (q (q (w 0x1f6c388807b16ea 0x20c41e787a70eb6 0xa0409a801500aa 0x27fc06883f705de) (w 0xf3e00a80d11056 0x34407183d30619 0x10c414f89ed002a 0x25e401b82810b22)) (q (w 0xa7e00a83cf09c2 0x4d400a841301a1 0x129c14f40d185de 0x98c00a828101a2) (w 0x2cda00ac03704be 0x15cc4dd84b50be2 0x17dc49288b70a2a 0x2b0412883e117b2)))))) (q (q (q (q (q (w 0x278411081d90752 0x233c4eb8b5b13aa 0x166402a858d138e 0x5407a80f101d2) (w 0x34656089f4806f 0x2cfa09ac6210fc1 0x8e42208c710ab2 0x14bc0f8810b05a6)) (q (w 0xeb406a855b1416 0xd0445a899117e6 0x31b407a80f100aa 0x10641f98599191e) (w 0x1d2a140c0f713ea 0xa7e02a874d0822 0xbbe37184110dc9 0xdc2c9828101a1))) (q (q (w 0xde00a80f70b32 0xdc140cce50029 0x4dc4dc850c806f 0x7c448843ad8abe) (w 0x13121e7c115021e 0x15fc0888593093a 0x4dc5b683ad03e2 0x3d420c8403118e)) (q (w 0x34429580550b32 0x34601b801501ee 0x110426c84a30615 0x15fc44480950542) (w 0x10642ad8b6d075a 0x1542cc80f5079e 0x34401b80150a56 0x2b8c50b8440812b)))) (q (q (q (w 0x10a41d8882b152a 0x14ac06880951582 0xde00a8599006e 0x3dc110891f0d9d) (w 0x25c42fb88b70daa 0x3c407b86b701d2 0x3465948b6c812b 0x206c35e81d90129)) (q (w 0x2da406a859309c6 0xf8407b89ab090a 0x3441e78ac313fe 0x106467783f507e2) (w 0x25602a859901ea 0x27cc11081d91245 0x2541dd8353053e 0xf8407880e90b1a))) (q (q (w 0x3d467783f513fe 0x164c26d86ba812b 0x2542cc80d181ee 0x1d8204ac037002a) (w 0x574208807b16ea 0xa5c150c29f00aa 0xeec17780430762 0x254560842913c2)) (q (w 0x3d407880150b32 0x1dca01bc281006e 0x25637e876d18aa 0x26741768ce90d89) (w 0xea444689e1113a 0x166401b8431085e 0xf3c4d54281802a 0xee41da842f00aa))))) (q (q (q (q (w 0x542cc80370862 0x106c2c940158502 0x137c65a4037802a 0x2784135835b14ba) (w 0x541728415138e 0xa5e1928cde8503 0xde00a80370502 0x16b427884811409)) (q (w 0xfa41f683eb0a46 0x28ec5ef88710bf6 0x16242c680eb0442 0x7744f08015062a) (w 0x337c68b805513aa 0xa061788b37139a 0x20c304802701c1 0xa041e9c9d705e3))) (q (q (w 0xa065ad8cef13c2 0x345c207c0eb081d 0xe84686441399be 0x27540ee8412893b) (w 0xa0411f83d300aa 0x27845ad8b3719de 0x12742164281939a 0x271c4f0801519de)) (q (w 0xa041e9c597006e 0x104e07a842c8503 0xea45f7449d8756 0x278414084a38b32) (w 0xde00a8297006e 0x2d9450789a519f1 0xc7c22c84dd1506 0xa0600a8415083a)))) (q (q (q (w 0x1c4288822112c9 0xd6c1b38c810d6e 0x1b5444c8a331306 0xc8402a86bd0d96) (w 0xa042208015063e 0x320407d4281806e 0x154252c83101f7 0x22c00a80370642)) (q (w 0x111409985e11466 0xf8418f83150502 0x2f2a045c037002a 0x45408780c503e6) (w 0xc1c44c840b01be 0x20c559882706b6 0xc6c02a808b13fe 0x105420d841d0642))) (q (q (w 0x21fa045c037002a 0x107420a808b0d96 0x22e01b80150642 0xc6c22c8b650d39) (w 0x26bc00a40c5802a 0x38c05a8b3e8503 0xc14183828100aa 0x22644cc833d070e)) (q (w 0x31422080150636 0xdc19086cb006e 0xf0434a4281802a 0x1b445e286cd197e) (w 0x1b3c36386c90daa 0xc8436986b90d82 0xdc14084450266 0x9046854305802a))))))))) (q (q (q (q (q (q (q (q (w 0xc541c783a11332 0x5422281330636 0xc8407a86b48483 0x203a1e0c015006e) (w 0x11ec28b8cbf077e 0x1bb437386ef0de2 0x4cc18a86f30dea 0xa041828015088a)) (q (w 0xc1c30443bf806e 0x5418d83bf147a 0x20c04d4307806e 0x43c37581f30036) (w 0xc141e08307022a 0xc8402a82810482 0x6e01b8015063e 0xdc18d8d031185))) (q (q (w 0x108c045801b0b2e 0x541908b59002a 0x344c2164241806e 0x54190831b0482) (w 0x22c00d8597006e 0x223440c80368037 0x6e00d808b802a 0x2afc5aa8b4f0abd)) (q (w 0xdc02a80c5088a 0x2b3400d83a90b32 0x16646478899063e 0x5401b801b0752) (w 0x26ac51c401b8116 0x6c00a8c830682 0x22e14e8386806f 0x12ec25b83eb0895)))) (q (q (q (w 0x302c5dc894d0902 0x3a400d83bd0c4a 0x3dc07886b70442 0x17d448e86d10da6) (w 0x17e43fa85f7116e 0x15441886b71a12 0xdb407b80f501e2 0x28f425289fe818b)) (q (w 0xfdc4d58bdd053a 0x1541f082e507e2 0x90601b801b002a 0x904140c9c10035) (w 0x1b5201bc037018a 0x541f880c597ba 0xcec06242418036 0x90400d80151472))) (q (q (w 0x3dc64f4037806e 0x98c1338327018b 0xde00d8015006e 0xd0419d8d0504fd) (w 0x165c1fa88a71472 0xde00d8015006e 0xc02120c87d0029 0xc7c18d826b1332)) (q (w 0x6c120c241002a 0xdc19086cb006e 0x320c57b4037802a 0x323c00a83f51356) (w 0xc9a13fc3a90b32 0xe2406a83d90866 0x3dc6478241002a 0xea42cc827f085a))))) (q (q (q (q (w 0x10b406a83dc8603 0xc0419d826b05be 0x1664647801515ee 0x6c13f8b0b0752) (w 0x11941c542df806e 0x323c24589a705be 0x166457b83010676 0x6c13f8b0b002a)) (q (w 0x2e8a16fc0370752 0x14dc0f8812f1736 0xc9c54382a718b6 0x230c1ee84330062) (w 0x15406a80d9070a 0x10b407b8b0b088a 0x5416f8a39093a 0x16641d48c8f0482))) (q (q (w 0x7c600d803704fe 0x7c442b82c90d25 0xea4647827f05be 0x6c00a80370b32) (w 0xfc400a8b5d006f 0x1b2c43e41f18036 0x5400d81f10642 0x9061b7876083e3)) (q (w 0xdc0f886570501 0x6e0f8801b1056 0xde2168c7b13e9 0xd6c1b38a3714b9) (w 0x107400d8bdb0816 0x54172841b082a 0xa5c51941f193c2 0x271c00a81f10503)))) (q (q (q (w 0x3ac14088ce83e3 0x85c0f8823f124a 0x2d6c1f080150b1a 0x27540ee8a03138e) (w 0x27d2140c9cd00aa 0x544d58bdd1906 0x314c4f1429787e2 0xa5e14b845108ae)) (q (w 0xa861dd82a10085 0xf8400a8bdd01f5 0xfdc02a883113fe 0x3ac60740fb87e2) (w 0x1f1c3e58c3f0e12 0xfdc1f0829701f6 0x90207dc9ff0502 0xff4021841103ba))) (q (q (w 0x15414f835302ba 0x264c0388b748087 0x28cc13588cf06b6 0x280c0f880610c0e) (w 0x1544f089c713aa 0x2d720f8c01505ca 0x3ec0f883f104fe 0x10b207dc01513fe)) (q (w 0x278400d8cef0606 0x10fc59f41f1919e 0x2f74192833d14ba 0x1540f8842119be) (w 0x278400d89c7002a 0xd3c33d41f181ae 0xe7422683ed123a 0x103c60785f500e6)))))) (q (q (q (q (q (w 0x3ac51d8b751a2a 0x2d6c446858d119e 0x1840bb823f03ba 0x35c501805513aa) (w 0x3ec4eb81f1139a 0x18607d89e10946 0x35e00d82d31041 0x143421f895b0f21)) (q (w 0x17e40b785150fea 0x3ac51d8b3b0a0a 0x1ec208801b0b1a 0xff41cc829f03ba) (w 0x6c0568b1a83e3 0x8fc0f883ba847f 0x574208876106a6 0x15407d806101ae))) (q (q (w 0x18407d80d705de 0x8fe301801a83e3 0x3dc68082030f9d 0x85c12885f90fea) (w 0xcec19480e90b1a 0x5421188bd047e 0x1842fe86d30036 0x3dc0f8804301f6)) (q (w 0x3dc35f80551062 0x2b62101c0f70daa 0x1dc437e876f16d6 0x1f72120c58d10ba) (w 0x1d74389877312be 0x2bb4640813d0482 0x26644118bdd05ce 0x27c056838f0742)))) (q (q (q (w 0x54101885f085a 0x10c07d80610036 0x10e02a883103e2 0x80e00a84271381) (w 0xb740398077126d 0x21c40fa839b073a 0x16340748505124a 0x85c3be8721088e)) (q (w 0x332039c0550ea6 0xe3c1c080ad00da 0x1f0c1198073085a 0x1f1c3e58c3f0ed2) (w 0x10c08a811304d2 0x7c410180551062 0x19ea021c0fb00c2 0x24d448e809f0a8a))) (q (q (w 0x3c412886d70bea 0x85c4d1842d01d2 0x1bac00d858d1062 0x1b740bb86f30a2e) (w 0x1b7c378820300aa 0x7c402182ef0dea 0x10b2021c0fb00c2 0x16641a083a9117a)) (q (w 0x5401b865700db 0x1541e7806d0b32 0x10c2cc806101f6 0x8d419d8582806f) (w 0x2bdc07888bd047e 0x166400a83a9085a 0x10b407882a080db 0x6c0368b27133a))))) (q (q (q (q (w 0x342c2ad40738b32 0x99c134845313c6 0x1de2cc854108ae 0x1dc036807305dd) (w 0x3ec0308043006e 0x10e05a8a06806f 0x2972030c03719be 0x22400a8c830682)) (q (w 0x105420d80e10c06 0x2e400a8055083a 0xcfc4fb406d8036 0x1b406b83db13c6) (w 0xdc00a80610172 0x154590896e80db 0x10745e680738036 0x156203bc0b9002a))) (q (q (w 0x2e42c984a900e6 0x2e41ee82030036 0xdc036806100ee 0x186571801a806f) (w 0xc7c18d82930365 0x1b601b801b002a 0x1144578833f0b99 0x22341668aa11556)) (q (w 0x6c02a806d02ba 0x5401b831f0636 0x186030803680db 0x38c4c5844312ad) (w 0x6c26c804d05a2 0x5740308015084e 0x1b401b8055111a 0x2a8422882c080c3)))) (q (q (q (w 0xc7c18d801b00c2 0x2b8a030c015006e 0x6c01b8015084e 0xdc45d806080db) (w 0x9c5d3403780da 0xbc44f0406181c2 0x182036c03701ea 0x18601b808301ea)) (q (w 0xdc039c0f5075d 0x22ec0ae406d80da 0xdc07a805500c2 0x21f4415403780da) (w 0xdc4468aa108a2 0x6c00a806d0636 0x5202ac3d3006f 0x18601b85971a0e))) (q (q (w 0x229c00a8c8310b5 0x165c00d805507ea 0x6c3018baf006e 0x18200ac0370b2e) (w 0x1541fa88a701a2 0x5401b85970036 0x2e451a83da80c3 0x165c07880f70542)) (q (w 0x1b601b805507ea 0x217c05c80ad0541 0x1541fa88a700da 0x18417780370b2e) (w 0x2c9c4ce4061802a 0x3d424e8a99085a 0xfd4453801500c2 0x6c01b859700aa))))))) (q (q (q (q (q (q (w 0x13644618036802b 0x1e7c00ac0150036 0xde64086b48037 0x15636f80eb0df9) (w 0x1f643cc8be10f6d 0x1b65f587b680c3 0x1afa03bc91f0f61 0x8ec56a40cd81fa)) (q (w 0x35e1af8be081a3 0x3ee37380eb0e09 0x12645f081fb123d 0x20044b58a3f0d36) (w 0x12dc11d8c851066 0x85c03b415d802a 0x8ec49d866c8367 0x196420541f1802a))) (q (q (w 0x7d62f8843f05d6 0x315a0fdc32912e9 0x85c618420383a2 0x8fe10b81f0846b) (w 0x37a0aec2b902b9 0x5743864241807e 0xb6c0ae86ce84ff 0x8d411f80a304fe)) (q (w 0xf8411d8a77116e 0x2424589415d802a 0xa0600a85b0847f 0xa5e519828f1009) (w 0x123214fcbd915b9 0xa7e043829f01e2 0xf840ae8a7b0365 0x1e4a0aec0150476)))) (q (q (q (w 0x5740d9c4cb099e 0x86c05181f082bb 0x22dc14b87008543 0x8ec1f08a770542) (w 0x1e3c38d87750f1a 0x2b4a14bc015042e 0x196458b89cb0652 0x1f8c2f8843f096a)) (q (w 0xa5c00a83e10992 0x24e214bc797042e 0x116c22f86fb0236 0x2942918271053e) (w 0x7c42b8880508f6 0x1bdc37f82170e16 0x57414b81f50e0e 0x29dc45b83e10542))) (q (q (w 0x5411d88831312 0x28cc14784a083e3 0xb063dd877f0e46 0x9c4328843d14d1) (w 0x1fa43f288050b4e 0x11341f082c108f6 0x12d429185210be2 0x13cc1f085730ae2)) (q (w 0x262453b88b7091e 0xb0600a823b1106 0x545688ab51555 0xa5c10b82c0859b) (w 0x1b4a0f8c1f102ba 0xa840f8871105b6 0x57414b84cf07c2 0x183c13882be83e3))))) (q (q (q (q (w 0x148c2f885c10f5e 0x15c412d8319096a 0x22dc31188050ae6 0x8ec1f08a771066) (w 0x1c7c3d58779091e 0x5410b878b099e 0x5760ae81f10f6a 0x10146478be70ab5)) (q (w 0x14540f8c5990802 0x8d413f82170ae2 0x6cc53b82a1116e 0x540ae823b07c2) (w 0x7d422a8a32846b 0x57411a85f114de 0x26ec10b8b08846b 0x9fe64783e117b2))) (q (q (w 0xa9c06880e9131d 0x14542af855b03a2 0x22dc2c785ff0ae2 0x1664647823b14ee) (w 0x9fc5198217002a 0x22dc1f08599191e 0x1f8c00a823b14ee 0x31ca11ac15d046a)) (q (w 0xa5e0fb827f9806 0x142a150cc8f1375 0xa5a15fc55b08c6 0xafc1c34297802a) (w 0xafe2cc835b06ce 0xb060ae8599052d 0x2f64150851510ed 0x1e2c267823b07c2)))) (q (q (q (w 0x166411a82c1042e 0x1b1a160c01502ba 0x2f7436342dd81fa 0xb0420082dd0862) (w 0x8d43d6815d0b32 0x8d626d84ae82bb 0x7d4036869f00c1 0x1e64267823b07c2)) (q (w 0x1f62030c01502ba 0x29dc4ba88e7059a 0x1b600a84cf0f96 0x15840e184df1535) (w 0x7c424285030387 0xa14194806d0b32 0x10042028a33047e 0x1f2c11d83e100c2))) (q (q (w 0x1860ae87b70f32 0x1c4c52e83290c35 0x1edc11d83e117b2 0x5740308799099e) (w 0xb6c36a4061802a 0x9fa030c15d00c2 0x540fb8061082e 0x110467d8aa882bb)) (q (w 0x540fb8aee84ff 0x18420b841904fe 0x30c072406182ba 0x18da061c0870bb2) (w 0x7ec58b415d8572 0x1c3213fc7d90882 0x5411d89750d2e 0xe240438b3e8583)))))) (q (q (q (q (q (w 0x29dc47382c085bb 0xb0636380150476 0xa5c22082dd0652 0x165c0fb80f70d86) (w 0xb0436142978366 0x2f7414e83870652 0x165c44a82970862 0xffc1f081b303ee)) (q (w 0x165c20388951112 0x10c214bc06103ee 0x2bba14ec32501fe 0xa5c0fb82c18b2e) (w 0xeb214bc01500c2 0xb5c047850d0382 0x12141538b690882 0x156c64788c71112))) (q (q (w 0x1102047c5950a56 0x222216bcb3f047e 0x7ec3df42dd874e 0xb720fdc78f1212) (w 0x7dc16fc417112a 0x184203829700c2 0x2c5c21a815c80c3 0x1a6c19482978cc2)) (q (w 0x1bf411080950502 0x2563b0876d0ee6 0xb9600a883114b1 0xb9e5ec8c030045) (w 0x3ac177c0430d69 0x2d45038c808603 0x2f5a180c3010dae 0xb945ff8bc10502)))) (q (q (q (w 0x17fc61486d48607 0xc0c428823d0b1e 0x58400a83e11062 0x6cc07b859309c6) (w 0x2f3c67d88d68607 0xc140748302860b 0x2c5c194859309c6 0x25420582e70882)) (q (w 0x2f32181c3e100c2 0x329457c82e50422 0x18404a81b305cb 0xc04181841f07c2) (w 0xc0e1f08061012a 0xc1607a808315e9 0x540d98a7b1861 0x198c28a89c8860f))) (q (q (w 0xae453b8c9312ea 0x25418283028637 0x315204ac06107c2 0x1dcc37e815d1252) (w 0x164a181c7610eda 0xc14172431f883e 0x2acc18042e58366 0x119c181831f05ca)) (q (w 0xe841c38a5d086a 0xf8404a835b0cb2 0x2bba04acbd900c2 0xdaa172c41f002a) (w 0x210c3a3858f03b6 0xc0637e8ca5002a 0x154041828b104d 0x1843b98bd90602))))) (q (q (q (q (w 0xc061ad880c8517 0x1843b882e50515 0xa2e04a81f50fc6 0xa2c172c8d90045) (w 0xc0420582eb05c2 0x2565ec809503ea 0x164c0b08bd514ed 0x545ec841f0046)) (q (w 0x29dc22e8af882c3 0x1dc45b81610046 0x2f641f087b109a6 0x88403087650f16) (w 0x5404a87b70e0a 0xbac17082e48047 0x8c0fa83010816 0x2f6403080950eca))) (q (q (w 0x25600a831a8047 0x586011859905cd 0x2b6a0fac01514ed 0x3dc35f867d01aa) (w 0xa84283852f0752 0x58445a85990752 0x5860118bd900c2 0xea464782bf1509)) (q (w 0x5845e7428b8b32 0xea42cc8bd90516 0x50c08b40238046 0x50e106820b0306) (w 0x30ec4d0814d0339 0x49c0e785cf010a 0xb433a4161830a 0x175c2b64183905e)))) (q (q (q (w 0x21cc4b5869b02ba 0x12dc15c83c70c7a 0x30f411f419d802a 0xca4145c401080a) (w 0x1db43b98771033a 0x11641f087690ec2 0x82c473827a857f 0x6cc183821114ee)) (q (w 0x25ac0ae420b802a 0x5415c83c70c7a 0xf243f9880484f7 0x1f5c53b88e7116e) (w 0x9ec3c087250f7a 0x28cc147820b00da 0xf8421a84510a12 0xca420284010366))) (q (q (w 0x178c3f8427b802a 0x28cc441816f163a 0x1e3c3cb874b0416 0x82e00a81b307c2) (w 0x2c7409189d10ae9 0x1f1a172c4df1466 0x1b417287bf033a 0x8fc194827b0416)) (q (w 0x58420f841715f2 0x11641f084df1806 0x2dfa036c4050802 0xe2c043819d802a) (w 0x114461e8a33050a 0x1b45bf420b80da 0x189c0c1406d802a 0xafc105806d14aa)))))))) (q (q (q (q (q (q (w 0x70a036c0610046 0x140c5198485050a 0xea40f8823f191e 0x70e20084050b32) (w 0x31ca0f8c4df05ed 0x54004420b802a 0x8c0e1806c847f 0x125c104807680db)) (q (w 0x142453b8663116e 0x5841728bd5086a 0x1edc3d884b707c2 0x1cdc00a87ad0516) (w 0x10d42e441618eca 0x48c0f8866102ca 0x89c03b8afb0d36 0x137c2ba82110446))) (q (q (w 0x58439b87b1096e 0xf8403687b70eca 0x1b60d9802300c2 0x1dcc140824312e9) (w 0x48e1f087610eda 0x1f5a0b0c0f11799 0x15cc2b887250cee 0x28cc45b8975051e)) (q (w 0x29dc183827f1216 0x189c52a8af903f6 0x6cc1f082110192 0x110432c8b170652) (w 0xca40918161002a 0x1b42208659162e 0x2002091c02300c2 0x1dc52a869b17aa)))) (q (q (q (w 0x541f082110c4e 0x1d943db844102c2 0x6cc01180610246 0x210c04a412380da) (w 0x25402580c2812b 0x1db40d983e10416 0x231204ac7730ec2 0x70e07880c38156)) (q (w 0x2dfa0f8c8e703e9 0x8c03080950386 0x5344f341c3802a 0x164c0c184e3018e) (w 0x2542cc81c30413 0x8c03680610246 0x50c1538b86812b 0x1dc511855b0422))) (q (q (w 0x29dc64988b70a2a 0xea4519820917aa 0x6cc1f084050b32 0x1eb43db87b10cb2) (w 0x2543b2806d0882 0x54011812300c2 0x182a036c0950e6e 0x148423d85a707ce)) (q (w 0x2014572876b0336 0x22dc337868d059a 0x76c53b880111ce 0x1c643b487471086) (w 0x1dcc3b8875f0ece 0xa7a03bc015099e 0x1dc5fb811f087e 0x101461e8a33051e))))) (q (q (q (q (w 0x1da401183e10802 0x31cc030876100da 0x8445ca4077802a 0x107c061409584a2) (w 0x1b426d80230b26 0x276208fc0770187 0x47c5bf412383b6 0x2bc29f411f802a)) (q (w 0x1b4011811f1452 0x2f7435f407780ee 0xea464780cd131e 0x8c20080610b32) (w 0x2bc0618b7e815f 0x1b2057c01500ee 0x5403b859915de 0x60c0638a6a80ef))) (q (q (w 0x1b401180af00ee 0x1b61b382a08047 0x1843b280c30e6d 0x210c4ba40238046) (w 0xca43b6876507c2 0xb7420183ff05ae 0x165c5fb40778ed2 0x1dc00a82c0815f)) (q (w 0x1de03080230ec2 0x5411e8c030011 0x28415b89368187 0x142c19483c9078e) (w 0x152c08d851506aa 0x1e44442847b0246 0x1fd447380c30882 0xa3c0d9888314ee)))) (q (q (q (w 0x253c3a58889047a 0x1e2c3cb87010f26 0x1e343ba871b0f1e 0x54011859707c2) (w 0x31e0fd87ac8187 0x8c2cb8c0316fd 0x2d440d40cd802a 0x10c208fc50b0c4e)) (q (w 0x1b1a091c32501ee 0xca409186cf12ea 0x165c2c984e3023e 0x31c16e88890882) (w 0x30c03b802307c2 0x2eec57c40c3819a 0x1de03b80c3018f 0x30e39c8c030e59))) (q (q (w 0x1dc2cb8bf70011 0x2fdc3fe80150046 0x101c03b80230b2e 0x542f240098046) (w 0x241d4808e80ef 0x16545c0408f8046 0x540118009011e 0x165c09186be8013)) (q (w 0x8c3b482df1112 0x8e011840700c2 0x2601186ab0011 0x2452e8301068d) (w 0x1864be87968047 0x23e5198c3d13c9 0xf2a066c01506ed 0x541e4411f802a)))))) (q (q (q (q (q (w 0x66e00a83c68287 0xdf20e1c01506f5 0x541bc41fb802a 0x88e00a83cc8413) (w 0xbe2121c01505f9 0x5417f427b802a 0xa2e00a8a2e84ff 0x200214fc0151069)) (q (w 0x5451642b7802a 0xb0600a87e6857f 0x220a166c0150b1d 0x5441942d7802a) (w 0xb7e00a8aac85bb 0x205a005c0150015 0x5405842e5802a 0xb9e00a8ba88163))) (q (q (w 0x25ca17bc0150ccd 0x5441442f9802a 0x8de00a823685fb 0x205217fc0151629) (w 0x5453e4301802a 0xc1600a8c648607 0x3212183c01506e5 0x542f6431b802a)) (q (w 0xcee00a8490863f 0x1e7219fc0151519 0x544bb434f802a 0xd7e00a888486a7) (w 0x32ca1b5c0151925 0x54401436f802a 0xdde00a8cb686e7 0x19aa1bcc01519b5)))) (q (q (q (w 0x27c1114015802a 0x8e4d5802286f7 0x10a21beca8f0385 0xacc0cd4381913e) (w 0x23e1fb808e870f 0x1dba1c4c0fd0da1 0x137c11f43ad81a2 0x76010801c875f)) (q (w 0x1d621ddcc33047d 0xc9436843bf9866 0xf1e5ee86d08783 0x1d021e4c0f70da1) (w 0x283423943cb985a 0x1b421e6c4871662 0x14dc5d043cb8796 0x53405d8cc887a7))) (q (q (w 0xfc6110870e87b3 0x2cc62c43fd8fba 0x103e02286d08817 0x104611d8af90edd) (w 0x1a6c29089130ae5 0xadc1b982bf02e2 0x2d44b74415853e 0xedc14e86d08833)) (q (w 0x106e3e185971112 0x8ec10b82b70789 0x76c1ca8414878b 0xcac2b8890f078a) (w 0x5c415b80770d36 0x1dbc3ac8411060e 0x1ecc3d280710102 0x1824072809f016a))))) (q (q (q (w 0x1f0401f8a07193e 0x8841f087270f06 0x3a436882db0e1e 0xf16267841b0fba) (w 0x202c01085eb0d4d 0x11c19080e301ca 0x1b4407483c50f2a 0x104645b81f4878b)) (q (w 0xbec11f85911831 0x2a7412387c3078a 0x1b440748247047e 0x3ac16d870e848f) (w 0x91e12386f10da2 0x235a1e2c5971335 0x3c45c244158102 0x10761948c908837))) (w 0x8e2211c81114d1 0x3241ee443387ee 0x1104665896d0472 0x21ec675030a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,19949415999091713996111878),(4,1094496220117393614),(5,6775131977774495552084508932653128),(6,161635054706711),(10,5192923322690090717264379289993248),(13,130853293375550),(14,6198826669929141510286),(17,69521647338553068435914952),(25,1067464173972308110),(27,85772108693537),(33,1532049),(36,136905573728409),(41,114910240563337),(42,837755302798901281),(48,9298276038911934242894),(51,114861825377949682839814200),(53,14362820694),(54,77380439969834399365243080),(57,1794201),(59,4058698077415101939738),(69,972895731106586825),(71,8929264588548503953565),(74,792353563128780953336146231328),(87,16980467887),(88,940939013525403965817992208413),(97,15503638582),(98,1794193),(99,12550848575),(102,1540279456911474758),(104,1441220604195176480),(105,9445692335824752058508),(107,37782879880570134352855066),(121,12416393279),(124,1153046859469758609),(125,981870490875019297),(130,4206308038458818846738),(132,220458792681506),(142,161631833481222),(143,1558296054712582170),(145,140751985516689),(152,109962371203209),(153,9150675058678522634447),(154,601708682971479263127449272524),(155,1153058410180837545),(156,15637610633),(159,19998916651),(160,19999309867),(161,1558296054712647706),(163,1071985915675910286),(172,1067478468093370536),(174,13356005718149586182223),(176,12617998493),(179,1071952929991278631),(188,11289668611578937106450),(189,1153040266158522525),(190,34458075469069042502090770),(192,1139544311555612853),(193,133603280773303),(196,76473487157030168680571050),(197,8929264565456276480169),(198,15680227917992938979370),(205,1558296054712647754),(206,1491118),(208,1153060607593193651),(216,7707939644315490162489976549113916),(217,15705161839),(225,1540279456911376406),(229,6863017558368784269427),(234,9445872513348709843125),(239,1441184319908610073),(248,23287676990),(250,27918188606),(252,34760417753075723381891134),(253,1540278906820018198),(254,1414163272303001642),(255,1414163272303001626),(256,1414163272302936090),(257,940911810296795740143035580473),(259,14429921343),(260,1540279456911474710),(261,1523886),(268,11585118260682304167978),(270,1153056210419384480),(273,1558295504352788506),(277,1139514620849135674),(278,1044962122311065775),(279,111829881506892948957519927),(282,1062978718233125034),(283,4243233078742872473638),(287,1425470),(288,87971266216081),(289,12322920481182758518798),(290,1153060609204125869),(291,16241279009),(302,3991983132060480036269529638309424365511966791),(313,76473708765686172980248776),(317,12322920481182758551622),(318,1878064824006098994),(319,12322920480632667160590),(320,37782879880570134554337340),(324,8781690634858846077094),(325,37783396492997435614281784),(326,7505105643550213245699301225422930),(329,15772278959),(331,68626507063708111711061391167881699407),(332,108202919603130170362896454),(334,1153040265352781969),(335,4058562950183015301142),(336,9445854496202361077960),(337,1116988371072901145),(341,1094502817254269082),(343,118209782366271),(344,15772385499),(347,27716862014),(349,1486237360290627659),(350,32039412254177977467813894),(351,4464634543873532084280),(352,37783396497501036584173630),(356,14765744333),(357,227808473316528056540720521230),(358,28991930430),(363,28186624062),(365,1286289),(366,28723494974),(367,28455059518),(370,495428397959561242),(371,27716862011),(375,12550602776),(376,14429716633),(379,272379151024434571454303518762),(380,563010430520672298),(381,1153046863697617041),(382,563008784273375294),(383,4280162599537480450110),(384,544999333499174974),(385,4612208496464550920254),(386,37783396492997435882717244),(387,495428948319420442),(393,71939498968770178855420046),(397,28455059515),(398,27808651550416138681237526),(399,563008783870550058),(411,12470404365078758055954),(412,282280555275775397087943393298),(413,7708172341677700124820318760296474),(415,495428948319354906),(423,188022327369750),(425,4243246565901516333082),(431,544992185666748472),(437,4612208496464483811390),(439,846820508149126327687409426454),(440,287236849790274271574143680582),(441,4464607518977232977976),(442,284758551601733291994249576486),(443,188030850195478),(444,846824135369716858559388114966),(445,1558330689328922698),(446,1932092624492609558),(448,77380440023874845577552056),(451,1558357077675171922),(452,133051712774258),(465,1121521666105204940),(466,1026940026482163865),(470,96722994631040267217993760),(471,16040910910),(477,15503646782),(479,1089998115161653302),(480,133054934360178),(482,139102986567837),(483,1089996468378017906),(484,16241664114),(485,16241574002),(486,5192913422498196722857129886949542),(487,1153058409173926040),(489,77380587629362526907965612),(492,8080516178032161120398),(495,1089991520709853338),(498,130306826453197),(499,1657393389329047629),(503,1666466566462398514),(504,1089956880120168509),(509,76473745663674071132086487),(510,1135040157474242621),(517,68916852234211894783967389),(518,34760233285634986286137366),(519,133052652183666),(520,25569378366),(521,140752254075033),(522,102816619552921),(524,15772115122),(525,12550643862),(526,1099011912292032595),(529,1914096368998957126),(537,9298154429076471185580),(540,194620672491619),(541,194621209362531),(542,330793345231513003510034692125756616876186),(544,15705358563),(545,16242229475),(546,16242262243),(558,118210050842799),(564,9003105614086855344295),(565,76171255918323485374070991),(566,16040910992),(570,1071983711954198567),(575,10335928353),(577,4427691511731091570722),(591,1121521666105155791),(598,1062978719843737770),(606,16980467919),(607,9335124487216131694765),(608,1139544312092729548),(611,1157554310743449766),(630,15705358447),(639,13651113095329869389874),(654,77380550735878780488188084),(655,284382826427598206520256564690978575848531006396317725),(658,13724918087124272185396),(659,7626493056676983223133020365422626),(660,921139219441970303187357696050),(665,1139544311555645621),(666,1139547610359202005),(668,111838699131638170830815314),(669,1117027414004367540),(670,9298262511619103187123),(681,11585073225236054728730),(684,120409141239978),(692,100616052613262),(700,36272091640017462015500322),(707,9335151508263267696812),(717,1751936541212688390),(718,8781686124661679145102),(719,213311967100962),(720,963869287847886934),(721,1823994135250616326),(723,224856839192610),(724,1117021357562339383),(725,2097263),(726,3481969),(727,3547451),(729,108202919603130170765598758),(730,3350811),(731,3547421),(732,216060746170402),(733,9187573052624927580329),(734,3187043),(735,11806461176817912307744),(736,222108060123170),(737,129208119910575),(738,3186987),(741,3285287),(742,1058466323251216591),(743,1094477526137757862),(744,3219763),(746,297269464129486854),(748,118209782169742),(751,3383607),(753,3449143),(755,3383611),(756,118209178165311),(759,1059731987518835362877464117274),(761,16040878255),(767,3547457),(769,17181794535),(770,14647165200672710262850),(773,15052993570294320398402),(777,1089991520709894349),(779,14942313105852063088706),(783,534854176828936409132123234440),(785,3514703),(789,76171477315281164491440278),(791,140751784247456),(793,1089991520709894331),(795,1630371791766306890),(796,1139544861982884040),(799,1116992773615460380),(801,12322906976431257542726),(803,15772016806),(804,1666466560019808338),(806,100949254004974105169363023),(809,120960977576123),(812,133605831188693),(814,60149879276341713127301508844763824162),(817,3416427),(824,1950092727538876448),(825,7342821598852384894694997286027371),(826,1094478076094898330),(828,7342868640573877739147092720189547),(829,13651153631026661179442),(830,9298001285247925452954),(831,3449203),(834,8670996654669971448011),(837,15680227915793647288390),(840,14698152078),(841,76473745623141674552754376),(844,133605831123122),(849,140751246958737),(851,1153040265755492497),(852,1058459725644292241),(854,11806195462790361382941),(855,8929215044004330725581),(856,66498742218954119836795020),(857,1693419988130267197),(906,74962366992199753001402566),(910,4237653393172309381272387603001052294428246045),(919,100065290084406),(924,17248469046),(945,9150548933144977547322),(976,8486466127797655748697),(977,8634040080387332194393),(1008,1094495120471548102),(1009,15436726383),(1010,1612349146718330947),(1013,125359158403281),(1015,3383655),(1018,3449209),(1020,3547447),(1021,130855508238478),(1022,12215238719),(1023,1693419988130259032),(1027,11585253399457786454071),(1032,3481959),(1033,34760011924705551143452694),(1037,103366643802266),(1038,100615380738099),(1039,41210976801786665147971782842500407496),(1040,1094495670428688586),(1042,71939498959765728715653262),(1045,14765744335),(1046,1058448728514674830),(1048,136351656902713),(1052,1116978477548412987),(1053,1089992070801309908),(1054,130855776673962),(1055,50478224155869445255217178),(1056,130855776673958),(1057,12483739711),(1059,15053083660431359901748),(1060,12483674175),(1061,1058448728716075162),(1062,10067517582),(1063,15680754840248651669574),(1065,247615514129579597174357114886),(1066,14020088512500382261301),(1068,9187550532427431993513),(1069,601709891971126388097375912136),(1071,9445759907415308107930),(1072,1139547611231568050),(1073,140751448645785),(1074,13577366648683972329552),(1075,113811198836890),(1076,12214984758),(1077,113811198754843),(1078,3481935),(1079,9445854496202495033497),(1081,3383643),(1082,3416379),(1085,30226244885683271100694562),(1088,1040449725382910154),(1091,1139536063943147673),(1092,139103523545288),(1093,12618090910408166268950),(1095,9335174031210079281335),(1096,11843327642267988451354),(1099,125908444364911),(1100,125358554357967),(1104,36574286084318489246892064),(1105,2629943),(1106,153522398556539472355841482774),(1107,140754468774108),(1108,3449175),(1109,3383639),(1110,9150657044280013168838),(1111,272373408220917990300324544582),(1113,1139547611231649980),(1115,3416445),(1116,13892845722),(1119,140754468774076),(1120,1135006073687965820),(1121,2072814),(1122,11745362074),(1123,1139547611231617208),(1124,133606032556210),(1125,16309330098),(1126,136351656837177),(1128,120409073827982),(1129,1171534),(1130,11745312918),(1131,12550791318),(1133,113811198787734),(1134,17181565103),(1135,18136064262251954405949466),(1136,13691846830),(1137,1139547611231699122),(1138,9445854480806110822553),(1139,3416411),(1140,27506309415048039130251290),(1141,34760011924706101771681818),(1143,9445872513350522175704),(1144,1089991520709853371),(1145,1040432130981970062),(1146,7896143326083057901743),(1147,8486484121853924925523),(1148,8929260079443331440723),(1149,138548934582331),(1150,1035930179346415677),(1151,1089973374874959933),(1152,1071959527396786318),(1153,138550143320125),(1154,13208413752811003101222),(1155,1071986469458632874),(1158,123624471422195407838773273),(1159,36272091640017462015459362),(1160,140754200338616),(1161,309521583849251543470790049826),(1162,1071985917487980717),(1163,138554371612844),(1166,3383667),(1167,1711436585058926652),(1170,37783211921947516931080224),(1173,120960977658039),(1174,102816753819802),(1177,9445854487404791562400),(1180,54429315383302),(1182,3416435),(1183,98967724851368),(1184,1842040973782655010),(1185,136349642858551),(1186,7600743172038122463310),(1187,120960977617083),(1189,626472622208519147851827871956),(1190,14020088512500852293692),(1192,10334953487),(1193,284383374490713566738237427853744478763299172619026466),(1194,12215132214),(1195,130857656139931),(1196,15973834927),(1198,534854176828936409132123234454),(1200,13651108582383788974135),(1203,284758853980834210783664201807),(1204,9335079424828693086362),(1205,3481963),(1206,1094498968896454834),(1210,3948017612972844769342),(1213,1695887),(1215,8929260079450915717303),(1216,1071985917890781326),(1217,8966144558749409992854),(1219,1094495120404332698),(1220,3449191),(1221,1040449725315760270),(1223,1121521665500774557),(1227,1103507267595632840),(1228,125358889951436),(1230,136904500256972),(1231,8486475169637433196694),(1236,8195009592078595304595242908794914),(1237,125359158419656),(1238,13872496542762007986201),(1240,141302076489870),(1242,1053955570891857998),(1243,1153058408300879929),(1246,2089335803481215101656723234390050),(1247,113813011087535),(1249,8966153550553756844182),(1250,1035928531555958934),(1255,77380550735878780488450260),(1256,1026924631440031901),(1257,10738679953),(1261,1094477526070509718),(1262,140751985549472),(1263,9445849976108381110424),(1267,1094477526070542490),(1268,2535600817310735779875735797661730),(1269,477436539572674594),(1270,140752253952160),(1272,1121529913046376658),(1276,9150404814659709632569),(1280,11806479223652149010464),(1283,1261713),(1284,1103503417425625244),(1290,1425569),(1292,1094498968963555482),(1293,1425562),(1294,1058466322915647686),(1295,114859759342597480827494432),(1296,11437733509854981980215),(1299,120410617782426),(1301,133056142303399),(1304,139104932946151),(1305,125359158263965),(1307,1099011915513651410),(1308,14765744338),(1309,11806479191216153165853),(1311,3514715),(1312,125358889861273),(1313,1121529913046130869),(1314,32342381650910976496230442),(1315,1076486769477247150),(1316,113811198918798),(1317,130855844044955),(1318,102816485294234),(1319,1094495670428688589),(1320,96217536315537),(1321,9445872510601139028177),(1322,1099011914909311159),(1323,71939646596776408078729384),(1326,8486475169637500305608),(1327,12282175630),(1328,8781708649255677567146),(1329,73450729886136926427529384),(1330,1508774601827303498),(1331,299612622593935916802236678166),(1332,1612355193965133894),(1333,1094503914618151066),(1334,1425551),(1336,1058460275534569670),(1337,13651153631026661310546),(1338,13624410257),(1343,117659959304343),(1344,1058449279075868826),(1345,1040450275608510671),(1347,9445872510601139028172),(1348,139102919524560),(1349,133055538471123),(1351,3514711),(1352,1089973376687325334),(1353,120960977617099),(1354,9003105606939157643476),(1355,12214722614),(1358,96218006110353),(1360,9298217483321558556876),(1361,15973343402),(1363,16980582638),(1364,1310870),(1367,886453928234821572930602188806),(1368,119861331804371),(1372,12618090910408166268998),(1374,77380587624863328548651225),(1376,136903963369680),(1378,1071983169514365083),(1379,1139547611231781084),(1380,1058460275534569647),(1381,2040046),(1384,623996742166823858302160109778),(1387,8929215044004330766538),(1391,10537353358),(1392,16712032487),(1393,17181794511),(1394,113648177664765879021682744),(1395,127005338452137),(1396,12550643854),(1397,114363102445743),(1398,1090000867967975594),(1401,11437499272096421175318),(1403,9445868009750827507913),(1404,102816552321087),(1406,118210050842766),(1407,129207314825421),(1410,13355938164155175641165),(1411,54979474128939),(1414,13892968618),(1415,9445759905215815090321),(1416,129207314825403),(1417,69823878770938177635631308),(1419,9298276039463033012434),(1420,120409073909910),(1423,130857723322594),(1424,133053592027315),(1425,1089973926376063130),(1426,129205234262173),(1427,1090000317138518221),(1429,128108541165735),(1430,9445872510050443632828),(1431,11745312791),(1433,8929210537654111912079),(1434,1745070),(1436,1135011021960085660),(1438,6899906535768877908119),(1439,1094498968359354550),(1440,1035946125889749142),(1441,9445872501803837882528),(1442,8966135553749580988598),(1443,1089973926376104090),(1444,102816082608270),(1445,130857655722126),(1446,1040432681274695830),(1448,113813078007950),(1451,138554371711148),(1455,111829918476942290041921591),(1456,140752857792632),(1457,11437499272096421175334),(1458,125908511481958),(1459,71939498959767378251604110),(1463,9445872513348709834933),(1464,14228791503),(1467,128108541427911),(1468,75264413948129777884455054),(1469,126458401571015),(1470,1071985919098724522),(1473,129207314784410),(1476,1089970077414260850),(1477,837768498281513018),(1478,120409074057386),(1479,819751350858743950),(1480,130853629149339),(1481,12617998506),(1484,111829881547431942942285874),(1485,833262149740863630),(1486,1121521114201645228),(1487,121510666354899),(1488,9445872510601138765996),(1490,11678212159),(1491,10268885134),(1493,1099011915781652655),(1494,143),(1496,98967590600848),(1497,1058472370632253615),(1498,103916131229862),(1499,833265998367113358),(1502,12550586510),(1503,12214992959),(1505,11678204054),(1508,8929210523360460988570),(1509,633890588897532402557498065040),(1511,77380550596252897046167708),(1512,8486321992267675230262),(1513,819754099772031039),(1514,119858981978175),(1515,138550679928895),(1517,9445867992705645412508),(1518,125358554357905),(1520,12765628834750780792858),(1521,990912328639144093),(1522,8929061902373466005673),(1524,162184676409378),(1526,134704335896755),(1528,9298212923638247186507),(1529,8597218685024632193230),(1530,15973343398),(1531,17181794479),(1532,96218677297297),(1533,1058466322848276625),(1534,15973441711),(1536,130853629149199),(1537,17181761711),(1538,9445759906861592846490),(1539,9445759904665791201440),(1540,1026942225773961431),(1542,119861331779735),(1544,108203104102101054196080678),(1545,77379665143526311039574161),(1546,9298194954321929101383),(1547,8781686124661678891150),(1548,15973343387),(1549,96218408771726),(1550,1135043460975263849),(1551,10738704526),(1552,15973343392),(1553,17248411808),(1554,100616052621465),(1555,215507903242246),(1557,34759975017706604842237978),(1558,11745280145),(1559,1117025763930816617),(1561,15503646895),(1562,9445854487405596868768),(1563,109411845440759198718222378),(1564,1139547611231748280),(1567,1135043461781430389),(1568,76171477310752275358351477),(1569,124806650757288),(1570,8412557571359201657000),(1571,1135041812513841332),(1572,8929206002164486258781),(1573,9150404784419448447030),(1574,5192920855579188991284660489879752),(1575,1693419988130259000),(1576,129205234262191),(1577,1099011914909573335),(1578,1711436585058926621),(1582,130857387352239),(1583,1058470170803429546),(1584,1040432681274720431),(1585,69823878640316744065187990),(1587,62476251402708054862894843431422951458),(1588,1040449723772100783),(1589,76473745663672971553079447),(1591,1040450275608486038),(1594,968376736504094875),(1596,10201718808),(1597,1121521666105155729),(1598,130853628108839),(1599,1035926881885814886),(1600,85771570913305),(1603,114359947468889),(1604,11585897409256698110002),(1605,69823878775441777262977166),(1606,1153058406153846937),(1607,140754200338648),(1608,1099011913835569335),(1610,76171108344370893549854890),(1611,130856582250703),(1612,13892845725),(1613,9445831977654535209127),(1614,11745239063),(1616,102816082534545),(1617,118209782218897),(1618,14429905056),(1619,13892796566),(1620,284758551601751309691830812694),(1621,77380403004281510008455320),(1622,633900261411065122790011240592),(1623,8043618171438351753274),(1624,5192896090430731024417472435093664),(1628,8486484144393913065499),(1629,1153060607526305952),(1630,9297843626821280489496),(1633,15436218479),(1635,15772016785),(1636,56524034363538295227605134),(1638,8966135553199758074039),(1640,136351187067000),(1641,118209782341786),(1642,129204361707662),(1643,13892968603),(1644,100615851294873),(1646,8929260079450915717270),(1648,8929282597998741119130),(1649,1035941176476033082),(1651,10537320590),(1656,102816284008602),(1658,1794198),(1659,1035946125889749175),(1662,16711983319),(1666,633901773601456399394958663889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441588 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b2225c12708ed 0x654583445f8a2e 0x11966528af888c7 0x119e59c810b171d) (w 0xfee63583fb118d 0x88a03bc33100ed 0x13c60b44738662 0x20f435d447782aa)) (q (w 0x7b60f685628917 0x20ea246c03111e1 0x2f74217449187ea 0x5dc46f449d81ee) (w 0x101c07e842c8943 0x3dc0918b428947 0x1be0378096894b 0x129e20380f10859))) (q (q (w 0x25a20aac48d02a9 0xcc40fd448d816a 0x12be2ca8b6e8953 0x1404261c67f05ad) (w 0x140e0bb829e898b 0x15ba282ca8f05b9 0x9f40fa45078822 0x143633882cc84fb)) (q (w 0x10e362804300d5 0x1be13082a500dd 0x141a152c96b05bd 0x3d44434507896e) (w 0x9ac1418a1c8a23 0xa761db829c8507 0x5f2297c2fb1112 0x6dc0dd821f00c6)))) (q (q (q (w 0xb342ff87f904a2 0x53c26d809482fb 0x14c60a78cd4812b 0xf4a29bc4cb056d) (w 0x188c16e43d38222 0xd6c1e883428a7f 0x151620885728a87 0x1d1a2bac9ab0859)) (q (w 0x19322c1c23b15f2 0xc5c30545898a7e 0xdf416e458d8632 0x163e26a827506fb) (w 0xc0a2a2c2170a89 0x132c16e43038a2e 0x16c6152849a8b4b 0x2bca2e4c1db0ee1))) (q (q (w 0x4f417c45d7849e 0xb960bb82e48bb7 0x178657988a301a1 0x95412c84950f01) (w 0x17ae19482228bcb 0x15142b783570a49 0x149615b869b042e 0x17b6168815118bd)) (q (w 0x1dbc11d85370fa9 0x17c65c8823e8a6f 0x27b22fdc59713d9 0xbc10645fd81e2) (w 0x14be2cb852e8c03 0x1e22303c1531725 0x1e543c987911732 0xd642af46098f16))))) (q (q (q (q (w 0x30d2306cc47068a 0x166451986a301fa 0x12a613a84a88c1f 0x1cda0a5c14b15d9) (w 0x1cd439f873d1952 0x23e410446158e82 0xc4300461b8b1e 0x13427089008c03)) (q (w 0x1c40b786148c43 0x61404381c50c42 0xc341c086008c2b 0x22645bb8599009a) (w 0x1cec2cc8b350ac2 0x7040c28615071e 0xe060e28621010e 0x7042af8b350a79))) (q (q (w 0x127c5bc453d8b32 0x1234310804d0a7a 0x1374238845310b2 0x7141c08185088a) (w 0x53402581628703 0x116c21b86ce8a7b 0xdbc13a86311022 0x1e2c65487928c03)) (q (w 0x180636686d10c02 0xed424680190275 0x2d450385610a3a 0x2d2200cc5991222) (w 0x87406c86bb038a 0x6405a8a070aa2 0x7040e280810b32 0x180209dc18502fe)))) (q (q (q (w 0x6cc09d855f071e 0x714040801908f2 0x166405a8a0702fe 0x61403881c10702) (w 0x11b4144401982de 0x2d450384450032 0x6140e280870702 0x2d40438a070d8a)) (q (w 0x4ee05a8a1a8033 0x660e280190c8e 0x183424289ab128d 0x291c1e6848d0a3a) (w 0x7040bf89110b26 0x2d46708445038a 0x614043863311e2 0x2ccc2cc83d90032))) (q (q (w 0x61404380b50032 0x876270823e8033 0x12b21c0c04f047d 0x323c58743cd829e) (w 0x3dc65143d98b32 0x147650f859e88db 0x1546097892d022d 0xa22300c14d047d)) (q (w 0x13c2306c12709be 0x70a148c291052a 0x10f4071461580f6 0x38a21ec0290062) (w 0x1ccc5d2804d142a 0x188439c88dc8c43 0x23ca312c23d0e96 0x1440438bb302a2)))))) (q (q (q (q (q (w 0x138460c88da8c4f 0x192e2708c5c8c8b 0x13843258b510b39 0x1894322808700a2) (w 0x23cc56246458c42 0x1882325c4e1005a 0x8ec322876111ae 0x8ec5a487608c9b)) (q (w 0x2cf4322862111a6 0x1d8432680b5029a 0x8ec31086250c8a 0xe0e1c18b7a8c43) (w 0x83a312c0190399 0x18040c286210be2 0x23222f8c5910c42 0x55c2a886019886))) (q (q (w 0x68c097818513ce 0x6140e481cf0cea 0x1546310823e82af 0x19f2322c0b502ad) (w 0x4441148227016a 0x11a40954227830a 0x4340d58bb51756 0x61420c843c88d3)) (q (w 0x18841d7443d93ce 0x10f21d7c5f10b26 0x21c23483af016a 0x164c3228227030a) (w 0x622113c1830be2 0x18940e341898222 0xd8c6828cb0875f 0x5621b1c42d1976)))) (q (q (q (w 0x180408b415988aa 0x11a6295850a887b 0x13022f8c59511dd 0xfcc16444c184ca) (w 0x129e2cb84a68593 0xf12251c5970945 0x16540ea43c5880e 0xb2e165862083ab)) (q (w 0x3382300c4cd1209 0x8ec35646258172 0xf4e2ca83d28c8b 0x27aa326ca670c41) (w 0x8ec2a246578206 0x1be154806e8a8b 0x2f22013c0270c95 0x134c2c4464b816a))) (q (q (w 0x197e6478c4c8b13 0x1a9a2f7c23b0bdd 0x39426e85910706 0x11c18680f7061e) (w 0x165c65d40478642 0xe0e2698c36861b 0x141a252c5970949 0x132c1b545078996)) (q (w 0x198605d8b3286d7 0x8fa243c4870881 0x8946214667961a 0x165c45342258452) (w 0x1f0c004857c8cd7 0x1dc2336c45708aa 0xafa338c6df03c6 0x2fc43db42bf83ba))))) (q (q (q (q (w 0x17262e487468cef 0x1a56459815b158d 0x1dca34bc1db01a1 0x1a7647d86fd0442) (w 0xaf234fc2750199 0x12ca15ec00f00c6 0x1f720acc4ab02b2 0x136c11f44ab9892)) (q (w 0x1a9601e827e8967 0x1aae4ce85990ac1 0x104a036c36100d9 0x108c31843618b32) (w 0x7f632b81fc8847 0x27232bc41118a9 0xc94307409d86d2 0x104448f460f931e))) (q (q (w 0x128c2fd89968823 0xc8460946ad880e 0x1b163518c071332 0x1db2024c1eb0091) (w 0x7c45f046e58996 0x9d421b8a6883e3 0x26c0d280968e67 0x101c3848888812f)) (q (w 0x69624288888137 0x1d82242c52b026d 0x133c3ca452b899e 0x1e264c48a688e9b) (w 0x24e23c6c1d90dcd 0x2d7c117807f0a36 0xc0438540a5814a 0x42c246422f8e22)))) (q (q (q (w 0xbcc2a8479b8226 0x1bea3cec8dd0aa3 0x19ec21a8177045a 0x97422d467b89f6) (w 0x17c0c9810484bb 0xcfa02fc5b70182 0x372082c0a3042a 0x1b5a06ec0e919a2)) (q (w 0x28c06b419383c6 0x45a3cfc22107d2 0x231c2428c8f0346 0x2cb2242c5951166) (w 0x223c11844098812 0x1e9e0c086951166 0x1eae3b684370ed5 0x329a3f3cbd10ead))) (q (q (w 0x56c25847e99496 0xa744d5415b9672 0x121634a84848fdb 0xb4614382d1137d) (w 0x155e23785571159 0x8723f8c1e306bd 0x1b3a3f9c2f30c42 0x8223fbc6cd1732)) (q (w 0x9141184801951e 0x9c11f42458b02 0xe063108380804f 0x29022c0c5910035) (w 0xbb621882fb05da 0x15d2401cc670add 0x28fc08f4575853a 0x201628281fa823f))))))) (q (q (q (q (q (q (w 0x1644018802b0035 0x1bf45fe86f88037 0x1334286402b8476 0x3a4610823e8dfb) (w 0x16642c8863f0a1a 0x13c417a84988c7f 0x11ec300813d096e 0x331c38585810e1a)) (q (w 0x1adc08c81270082 0x1664388859117ea 0x7d433182b70cde 0x1c4c26782df1022) (w 0xac11f84cf0c7e 0x16445fe402b8b22 0xae2cb802a85eb 0x1a72042c0851699))) (q (q (w 0xac37c859705ea 0xac1c087008057 0xc3c19086b68703 0xac38083810b22) (w 0xc3c310801a861f 0x198c0ae401b8056 0xc3e02286f88057 0x1c3438582d10e01)) (q (w 0xe0626584cd099e 0x12660f0854712a5 0x26a20c7c18f1351 0x152c62789130322) (w 0x12ec30b84990a2e 0xc0c337869b0cfe 0x1c1c15b82d7060a 0x145c1b586ff0dee)))) (q (q (q (w 0xe061c086f88323 0x1c0c57f83a51625 0xca4197832d0e0a 0xd2c328843905fe) (w 0xc0c0cb89130b4e 0x1bdc3838709060a 0x145c1b5870d0dfe 0x226414143a58326)) (q (w 0x10d427d83290b9a 0xa0e279861308d6 0x19ec031800f0009 0xcc44458ab90286) (w 0x1c0c141870509fe 0x22ac439891d0702 0x1be4380856d0d36 0x11e41d284cf09ca))) (q (q (w 0x1bdc384854d0a92 0xdac38685650dfe 0x2ae2007c5170602 0xcc40cd888b057a) (w 0x1c0c141870509fe 0x1c0438686f70e12 0xe8444c888080c7 0x13ec1948a830d0a)) (q (w 0x12ec0318133086a 0x22dc267856d0e02 0x22ac439891d056e 0x8bc007868d0d1e) (w 0x1c3427985650e12 0x3e388851706d6 0x6c031c6030e19 0x145c1b584cd0e16))))) (q (q (q (q (w 0x1204359422f8e22 0x2f3c2ba86b68507 0x1ada15ec01b0e12 0xe6c36b82bd01fe) (w 0x1a3414181910696 0xe3c11782b7060a 0x1c4428b8565001e 0x1c2417d86b6801f)) (q (w 0x64600783e10036 0xc8416c800b0e01 0x169c35b86110c16 0x1bfc37b87071402) (w 0xe6c16e86230bea 0xadc3468c4f073a 0xc5421680e90a2e 0xf8436b83990852))) (q (q (w 0xa2c1c7801b001e 0x2e38881910326 0x133426580630e15 0x902005c01b0016) (w 0xea4218400f8152 0x22e0458a5c80c7 0x646228804d1915 0x112a007c0ef001d)) (q (w 0x25343a1419389be 0x1ff439c8c02845f 0xa0e6198241847a 0x4f40d5841d05ed) (w 0x60c05a89e70cfa 0x188415c81850b16 0x1d041f4843f0e7e 0x10d414186f91092)))) (q (q (q (w 0x3332141c2410aca 0x21243a08185055e 0x1884179860c857b 0xbde1038c6885b3) (w 0xe0626f81270512 0xef41208283057a 0xe02141c62105e6 0xa221c0c62105e6)) (q (w 0x1cfa144c62105e6 0xe7626b839b8502 0xfa439a83310735 0xe6e2b289030df2) (w 0x181c0a98a611889 0xe6c39d81250832 0x1cd4198839d0512 0xfa442489030c42))) (q (q (w 0x159414183810df2 0xe6c5368afc8737 0xe321cdc3811092 0x734515838b1516) (w 0xe1a1cec207010e 0x181c3418915147e 0x724631816f0a02 0x6fc20c438789ae)) (q (w 0x52c5ce41bf9092 0x15cc1598743096a 0x1a3434d819b08be 0x1404341891d147e) (w 0x1b6c0df81cf02de 0x10d41c381d101e6 0x1be41f4890308a2 0xe7439a8331088a)))))) (q (q (q (q (q (w 0x1594279839b1092 0x1032079c283077a 0x10640b780190546 0x3cc03880810db6) (w 0xef4424839d0e6a 0x13cc1cd8445086a 0xe6c22285c30506 0x3ce120828309e6)) (q (w 0x210c57c80ef177d 0x11141c040ef81e6 0x66e26f8bfc8297 0x16d413b858d04f5) (w 0x28fc5f080a7000a 0xcac19986690c46 0x23cc09e8a450706 0xae416c84350096))) (q (q (w 0x1c64310858b0eda 0x1ac11d875f0ece 0x49c0cd864705ee 0x106c4244005817a) (w 0x1416d86ba814f 0x1ac2002c0ef01e6 0x2cd45748cd9003e 0x2f642480ab01e2)) (q (w 0x3c40dfc0a91189 0x141f080bd0483 0xc72002c0f301de 0x2a72077c2cb12a2) (w 0x3d461240f381ee 0x9fc015861c8507 0x10dc2c580e7007a 0xae31082b904ea)))) (q (q (q (w 0x3322151c2751025 0x235c025814d016a 0x3dc35f40c7818e 0x31c16cc23b0597) (w 0xc7602580e485ef 0x1d8c338864d00e2 0xbdc652806b0ee2 0x8ec002876b1086)) (q (w 0x2fdc3b64333818e 0x27c2cc862101ae 0x7ea06bc23b118a 0x16dc45480c1011a) (w 0x23ac0a186410c76 0x35c199408d8662 0x90434e83bd195e 0x8ec063856505ee))) (q (q (w 0x35e0408aa88183 0x31c17b80c11086 0xcc45a087348183 0x31e31082f30652) (w 0x8e41ba86070e7d 0x4ac66e810b0e6a 0x7340b7817f0232 0xbcc1de80c70392)) (q (w 0x212439e819d0c42 0x12d425840c789e6 0x1cfc45b81530ae6 0x7ec15982b90c5a) (w 0x1cd413a833101de 0x1cf431080710bd2 0xfa42b289031092 0x13cc22180c10df2))))) (q (q (q (q (w 0x56c3034143800a 0xac159873f0052 0x1cd413a833101de 0x39c06389c5040e) (w 0x188427984430286 0x2124002873d033a 0x30437c83e90aca 0x279c0a984408057)) (q (w 0x21240ce8741057a 0x141de802b018f 0x30442480b50182 0xbcc4bf87348057) (w 0x31c279819d0c42 0x6741f080bc8287 0x8ba05ec02b0182 0x2c9420c82110032))) (q (q (w 0x18b415c88b70e7e 0x67403881fb0546 0xcc4310873d04ea 0xac05580c70286) (w 0xef400280c11092 0x30401580a7017a 0xae21f8956800b 0x13dc053c6890a49)) (q (w 0x86424b82f90b4e 0x16bc18d896b096e 0x85c28384cb059a 0x169c05340ab8476) (w 0x4cc03540a78476 0x13d413d80cd0f2e 0x13cc54786230926 0x90c00381c2817b)))) (q (q (q (w 0x1a415d83370b46 0x2f428086370786 0xa5414d847d0fa2 0x1f143c287290c16) (w 0x25ac2d28a8f0c46 0xd5c0fa893d0636 0x151411d82170a0e 0x18643b884cb096e)) (q (w 0x10dc24140078c52 0x13bc003825b160a 0x169c2a2831b12d6 0x132c3b884b7014e) (w 0x1e3e287290b82 0xbf42c68b0d0f2d 0x5dc2a98445000e 0x29c11f813d09e6))) (q (q (w 0x1e1439480ab0b4e 0xd5c16685af0f8a 0x151411d82170a0e 0x1dc43eb84cb096e) (w 0x1c404f80dc800f 0x1d0c06881b9060e 0x17fc00381d302e2 0x132c11d82cd0ff2)) (q (w 0x1e3b882170fae 0x1d0c04f80f30da5 0x29e07e86c480d3 0x2ae3d984ab03e1) (w 0x1ab406980390b0d 0x165c21786a317ba 0x3440be4039880e 0x11c43ac811903b6)))))))) (q (q (q (q (q (q (q (w 0x11e46178741045a 0x11143e0872705fa 0xb342ff87db091e 0x16343ca40bd8996) (w 0x1b4416086790a42 0x1c9c27785a70e82 0x12dc26587c10f06 0x183c36840c1862a)) (q (w 0xd4419c40d38f86 0x2ac4ba836b0142 0xdb416d870f0956 0x141de84cb0f82) (w 0xcac4ba40a18fba 0x2f82055c00507c6 0x1c404f861b190e 0x9fc01e80e501c6))) (q (q (w 0x193c21d845904ea 0x2843d280ab0c2e 0xc5c18c86d101ee 0x1f043c182b902ba) (w 0x2a3c31183bd062a 0xb7c4b582dd147e 0x2863ee84cb000a 0x2ae0a784db1929)) (q (w 0x3760f183990c99 0x1d020adc40f02d5 0x8ec3b7820f029a 0x1dbc40d874082e3) (w 0x374378417d8476 0x20400c87cf0fb6 0x12c46b88f300e2 0x8143ac845d0f4a)))) (q (q (q (w 0x1dbc0be823d0e82 0x1dba0b8c1710476 0x5c60b8823b016a 0x84416d860711fd) (w 0x1aa4368417d8da2 0x1c9c124852682ff 0x1dba0f8c2130f82 0x1d0423d81f118a2)) (q (w 0x136c5fe41f18422 0x7145fc86d0840b 0x1d040a68b47041e 0x7642864219816a) (w 0x1d0401680f2845f 0x1ecc05b80f28473 0x30bc17e86d10142 0x1f543a0817109be))) (q (q (w 0x5a2120c7dd0f2a 0x1d0436880410472 0x25ac33940418482 0x13843ee84b70636) (w 0x1443a042398e82 0x5a409e865c8483 0x8e418a886508f6 0x215402084e10482)) (q (w 0x1f0439387d5096e 0x25ac2d687db0e82 0xadc34d87dd0636 0x1060b882190ede) (w 0x2d2a11cc1dd0375 0x104207874109b6 0x76c1df40418e82 0x85c3a081710a1a))))) (q (q (q (q (w 0x1852121c76f0fba 0x2904418425b8732 0x12ac1dd898f0856 0x2fec19086a907c2) (w 0x1f5436885730f9e 0x1f0c26584e7099a 0x5c42b282510e82 0x17d434d83c90e9a)) (q (w 0x85c100833f0bce 0x1f0c1c48038852b 0x23fc10c8c2c8537 0x1d040be86d10536) (w 0xa543b7429b8422 0xa563a0813d029e 0x250428381990a19 0x2541d642bb8b4e))) (q (q (w 0x76c123874102e2 0x7542448b88812b 0x1bc20eac5950ac2 0x76c0f18759010a) (w 0x190a042c1d10e82 0x165c60142bd8a7e 0x59217cc74105ef 0xe2c055814f1456)) (q (w 0xcae0208243062f 0x1f6c1688795099e 0x91c6018599082e 0xbe43d2874109be) (w 0x247c04783f08667 0x1f5426581f5116e 0x5c43e183e10666 0x23e17c87dd0f4a)))) (q (q (q (w 0x132c3ca82d10fa9 0xcce3a087a5099e 0x91c570832b0fb5 0xbe43d2874109be) (w 0x664423432b8666 0x141c04282bb07d6 0x22dc110850d18aa 0x1c3c19587d503ea)) (q (w 0x91c0b887c10e4e 0xccc17c87dd0f4a 0x34e1c480d28657 0xc5436880fd0855) (w 0x91c0b880d3017a 0xbe43ee874109be 0xc5a069c32b011e 0x10b218bc7410432))) (q (q (w 0x90c3ed83890b32 0x91c06987d5062e 0xbe43d2874109be 0x34e1958333011e) (w 0x133c16388810f29 0x1f0c4cc82430a6e 0x244c0d88c030842 0x14842fc87f50a9e)) (q (w 0x1c9c1c788a10a46 0x17dc45b82210f06 0x2143878a3b0bea 0x5c412383a90fb6) (w 0x1d043d282f90fba 0x244c0d8865301a6 0x1fd429085230a9e 0x17dc2fc88a1116e)))))) (q (q (q (q (q (w 0x1c9c3878a3b0442 0x1f7412381710f06 0x26641c7808f05f2 0xea43ed80850f86) (w 0x207a042c7a501a6 0xe9c0598be31706 0x2843ca40b38752 0x11143ea8133017a)) (q (w 0x1d0426f824702e2 0x34c1d482f90fba 0x2b9c4e840a18f4a 0x1ecc050814f18a2) (w 0x23c3a084df0166 0x1f0c3d280d31332 0x22645384085810a 0x132c3ca87d5050e))) (q (q (w 0x1f6c0428243099e 0x34c4cc83a90742 0x91c3e187a505f2 0x133c0bf8794810b) (w 0x1f6c3a082470486 0x1f0c12f826504e6 0x9dc1378852811f 0x1c9c03d837d0412)) (q (w 0xb5c45487b30f82 0xeec3ac40a182e2 0x2140b884cf0142 0x1e5444c8ac88143) (w 0x23c1dc86f10142 0x9943a087c3071e 0x2141b68b2705aa 0x2860bf8740811f)))) (q (q (q (w 0x1f0c3ed82730485 0x34e132825f048e 0x34c2cc83c913b9 0x23c0508795099e) (w 0x1e5435386d0811f 0x157c0e8850d099e 0x10c457b826b06ce 0x5c410b83c9085a)) (q (w 0x26742cc876f048e 0x23c51887dd0f86 0x1d0404f8866811f 0x49c120816c8143) (w 0x392069c74109be 0x177c120816d1442 0x1d6404a81db0bea 0xf24050829501a6))) (q (q (w 0x1f7412184cf0f2a 0x1d0426f824702e2 0x1d04057808f0fb6 0x28610c83ca811f) (w 0x30643a0408f811e 0x1c3c45286f0815f 0x2bc0718adf01ea 0x2843b783cb00e2)) (q (w 0x137c123817102be 0x137c55187410232 0x1d0426f815b0e82 0x49c420860c8143) (w 0x1d0426f80a10eb2 0x23c222808506da 0x222451983fc810b 0x76c487408f8f86))))) (q (q (q (q (w 0x287c2b8850d0696 0x27741f0808f04d6 0x1f0c3e08727085a 0xadc34d85f5048e) (w 0x166405e40a182e2 0x2be12381710b22 0x21946178c7b0da1 0x28418a80850f86)) (q (w 0x19bc18a87d5015e 0xdca050c171056e 0xecc3ed8c2f1062 0xe3c04281710762) (w 0x165c444842d078e 0x6bc3e180a10fba 0x195c3ee40a18792 0xf844448a330e1e))) (q (q (w 0x34e3ea81710f86 0x34c0adc3c9085d 0x148c06040a18142 0x25ac05e81db189e) (w 0xb7c3ee87db0d1a 0x16442cb8599056e 0x91c0b880a1017b 0x2863ea80850f9e)) (q (w 0x1f3c12381710179 0x1dba05ec7d5010a 0x28ec068870f1942 0x764286829b0fba) (w 0x91c3a0829d0de2 0xadc2fa80bd0142 0x24ca050c6d102e2 0x7c428640bd8b32)))) (q (q (q (w 0x17d434681db012a 0x1f3c1238171056e 0x1f6c04ac0850142 0x97c1e083c9017a) (w 0x3fc36840bd8f86 0x10b41b4809881a7 0x53c5be826b01a6 0x21422187c30432)) (q (w 0x2f43a080a109b6 0x2543ed83b90b32 0x4f459581648133 0x1c3c1b381050ac6) (w 0x26ac519826b0f66 0x1d043e1842d13ba 0x1dbc0698599010a 0x76437883b90132))) (q (q (w 0x28426d81af03a2 0x2543ed80bd0e82 0x2540be850c812b 0x1334050824702e2) (w 0x1bc204ac0850f9e 0x267452087db0fe2 0x2143e781710f86 0x165c46e4099871e)) (q (w 0x17c0ff40a18e82 0x1f043b788ff0146 0x25416685af048e 0x14d202fc70f02e2) (w 0x1f0c3688bdd0762 0xa6c28640bd810a 0x14bc37881e301a7 0x1f0c05e87db0da2))))))) (q (q (q (q (q (q (w 0x1e5426a8171048e 0x2f604287cf0142 0x3fe0f183990029 0x1354123817101a5) (w 0x2143e780a10f2a 0x1b4429786f081a7 0x1f6a082c7c303c6 0x34c0e8810503aa)) (q (w 0xfd43d9805f0f36 0x10a41f08889080e 0x1d6405e85970f86 0x2843ca84d5012a) (w 0x1272050c0850f9e 0x1b4404c82650806 0x28605085970f86 0xeac30089bd0f49))) (q (q (w 0x26240e686f10232 0x7440f081e30a42 0xc0416b804105aa 0x1f6c266809906be) (w 0x1f043c187270b32 0x1d6404287cf02e2 0xe3c05087dd012a 0xf343ea40bd82b6)) (q (w 0x23c3d9891f00be 0x10141f982eb0d36 0x133404c82b704be 0x1d040b880bd07c2) (w 0x1f7404284430f9e 0xc8c368405f8142 0x1c3a02fc05f0132 0x10c41f080fd18aa)))) (q (q (q (w 0x304057408f8852 0x17140b78c890133 0x3440e8859f0392 0x16bc3e08727042e) (w 0x10416f896b059a 0x1f742cc87db1402 0xadc2fa82470142 0x1d6404287cf099a)) (q (w 0x1f52020c171012a 0x1043b780ab0132 0x1d042cc87db1402 0x2843ee8443048e) (w 0xb7c4b582b70bea 0x5c404287cf099a 0x28404787dc8083 0x133415b869b00be))) (q (q (w 0x1b440b880850f9e 0x1042c984db0faa 0xfb462a408f8e82 0x5ec23e870f0c16) (w 0xc545ee82fd0696 0x1b443ea82bb011e 0x1042c984db09c2 0x17c26682b70d36)) (q (w 0x2143e780a10fba 0x1f0c0b88741048e 0x10639387830f82 0x13cc1398cbd0601) (w 0xb7a02fc6f30dd6 0x2162b28b17109e 0x10404284bd0de9 0xdfc376847b00be))))) (q (q (q (q (w 0xb0c538888104da 0x1bac4cc83a7071e 0x18841d486f30742 0x874185405f8dc6) (w 0x18e41bf82e3010b 0xe3c18085150a16 0xe8444c86211332 0x1bac37183a70882)) (q (w 0x23e37683a90de6 0x1bac4cc82c50dc5 0xe841bf8b16812b 0x23c04a80850752) (w 0x1bac37188990c42 0x252a042c4410742 0x9b4148830b096a 0x1bd412e8a691112))) (q (q (w 0x145c28c866f1022 0x11ec18082b705be 0xe9c1c7836d0dd2 0x2264310899905aa) (w 0x1bcc1d086eb0dc6 0x2af2047c0410752 0xb8417186f50b2e 0x10dc180808f0a2e)) (q (w 0x1bb426880850082 0x26641d486f3071e 0x21637786eb0c42 0x13741d481911159) (w 0x1b8c1d08085050e 0x1bb4266805e810b 0x226404282c31102 0xe8437589990dc6)))) (q (q (q (w 0x2165fb86da80bf 0x1b7c37380b91705 0x145c180823b000a 0x1bac02082730dea) (w 0x3294418408f8de6 0x109437a800506be 0x216c04286e70b2e 0x26641d3838f011e)) (q (w 0x17c17983a10dd6 0x2161d486f30dda 0x167c19785bd0a71 0x21ea047c5171226) (w 0x65c047830307c6 0x19fc37486e10db2 0x63a047c48105ae 0x15bc1f189130c2e))) (q (q (w 0x1b8436c808f0ae2 0xadc34d85170dd2 0x23e24082d70cfe 0x2bfc194837f0519) (w 0x19fc2a4808f0dce 0xa2c15b82d70d1a 0xb541c780410a2e 0x116424786eb1332)) (q (w 0xea4379808509ae 0x2b42047c05f099e 0x1594047871506fe 0xe841d383a90dd6) (w 0x230c37a408f810a 0x23e04284d7011e 0x180c04ac42508c9 0x214047823b0dbe)))))) (q (q (q (q (q (w 0x23e60186da810b 0x26611d86df012a 0x155c13686a500b5 0x21b44b5815d086a) (w 0xb7c15c859109a6 0xee37a84d30076 0x1a6c19482970081 0x88462a82810606)) (q (w 0x28625b84d307d2 0x28436b803b0d69 0x1bcc1d086eb1332 0x108404c805f0752) (w 0x23c2cb86f5084a 0x2ca01dc0850dde 0x141a050cbe30682 0x293c02080af8a2e))) (q (q (w 0x266405086df042e 0x2641d486f30dd6 0x165c37a84170b22 0x1b9c04286ef011e) (w 0xa9424a40a18076 0xd041598b17086a 0x88405780411042 0xec37380a10036)) (q (w 0x165c20b86f5096e 0x1bcc1d08099011e 0x21437784d30752 0x6644f4403b80be) (w 0xbf41b983010632 0xe3c37486e10db2 0x134c375899905aa 0x11ec042805f0dde)))) (q (q (q (w 0xec37683a90de6 0x1ad43518244811f 0x20c428a8a550302 0x22242cb83730602) (w 0xe9c1c7808f0dea 0x1bbc26986eb1332 0x11ec042844100be 0xec37683a90de6)) (q (w 0x8f422e86dc811f 0x25604a859309c6 0xbcc047823b0dbe 0x23e01d808500be) (w 0x21402f82f30129 0x9c443d40958076 0x26240cc851914d2 0x26616b83730602))) (q (q (w 0x1ba437086d9012a 0x1bac4cc82d5071e 0x1bcc23d805f09a6 0x23c02084370752) (w 0x214377803b0dda 0x1b7c11d8098812b 0x23c0208437012a 0x1ba437086d908f6)) (q (w 0x1bac4cc82d5071e 0x17c04286ef09a6 0xea4379803b0dda 0x17e26982bc8077) (w 0x1b7c36e845d0db5 0x1ad2042c23b047a 0x23e042823f01e6 0x25624281a50be1))))) (q (q (q (q (w 0x1bb411f82d10dc5 0x132c26684cf0dde 0x1bbc3cf86f48133 0x262c01588c30dc6) (w 0x1b5c37386df09be 0x10a406a899e8057 0x29242c88009085a 0x1b6c01d802b02d2)) (q (w 0x1b5c10a83530082 0x2dc017802d0152 0x1b7c36e808f013e 0xae042809905de) (w 0x31e4015846d0d69 0xee127854a8057 0x21610b820301a1 0x23742f98c530011))) (q (q (w 0x3e044800e811f 0xcc437383990f69 0x11a204cc1c303f6 0x102050cc39090e) (w 0x218402040b38a26 0x30605b88c4817b 0xbfa069c4cb0fad 0x25ac24a89750ace)) (q (w 0x41615c800505be 0x9e4302829900bd 0x16c409f85d50ba6 0x17e16b89890572) (w 0x4fe2cc83b90ae9 0x56e240824f06e5 0x200a0aec0050ee5 0xbfa0afc17507c6)))) (q (q (q (w 0x74c0fe41658a2e 0xd04020416982ee 0x5c6285804082db 0x1020bac50f0081) (w 0x13cc29d417b887e 0x5fe279844482fb 0xd1a0c7c5090081 0xcf4020419189e6)) (q (w 0x6662798344832f 0x1020d2c4f30691 0x14b40204185830a 0x7564c380408363) (w 0x1020f8c4f3139d 0x2c5c02041fb9432 0x80e535804083fb 0x10210ccac70081))) (q (q (w 0x1304020421d93b6 0x90e32c80408483 0x102122c6990081 0x13cc41d42478fc2) (w 0x9c62798ad684bb 0x102139c4f315ed 0x298c0204277952a 0xa065a2804084f3)) (q (w 0x2d1a146c4f31521 0x238c020429189e6 0xa5e6298040852b 0x310214cc4f3187d) (w 0x2954020429b89e6 0xa962e78040853b 0x10215dcc910081 0xaac02042bd967e))))))))) (q (q (q (q (q (q (q (q (w 0xb0e29980408557 0x102162ca430081 0x25b402041818302 0xb463158040858f) (w 0x4ca170c5bb0081 0x28dc020413389e6 0xbae64d804085c7 0x62a177cc6b0081)) (q (w 0x13cc5f2418b89e6 0xbf6279866085f3 0x102181c4f306f1 0x13cc66e430b9306) (w 0xc66279864a862f 0x102195c4f30c65 0x208402040098012 0x60e0c18040865f))) (q (q (w 0x102199c4f31641 0x13cc32f4135826a 0x1862798060866f 0x10219cc4f30c49) (w 0x13cc0aa433d93ce 0xd06279849082ab 0x1021a2c4690081 0xfec02043478be2)) (q (w 0xd2e33a80408693 0x1021b3c4f30d5d 0x13cc3044227844e 0xdae21e804086d3) (w 0x2c8a0abc1570081 0x13cc1b1437389e6 0xdd6465804086c7 0x1020c4c4f30311)))) (q (q (q (w 0x13cc1ef437993e2 0xe0634a804086ff 0x1021c3c9c30081 0x13cc0a543898812) (w 0xe6e24280408297 0x1021cec7a70081 0x25402043a5999a 0x23e0478040812b)) (q (w 0xbea020c0a10081 0x136c0a340a18fda 0x2f540028bd6828f 0xe0e21b8382874f) (w 0x23a1d6c0eb0a19 0x2ff423385910af6 0x12c0b689470192 0x83c6698291118a))) (q (q (w 0x23e05a814d041a 0xb5c2f181bd0d79 0x164c26481630232 0xe9c23382db05ea) (w 0x23c46b80710096 0x534106820f02de 0x2efa1d3c0b519a6 0xd24418850d01e6)) (q (w 0x6cc2f981171736 0x20c46e85930cda 0x293414888c501d2 0x12c1028211011e) (w 0xe9c1148cd311ae 0xbd405a814d041a 0x86c19d8200811f 0x2562100c0a307d2))))) (q (q (q (q (w 0x2a446a420589b6 0x320460c8a9c841b 0x6fc04180e90056 0x3a418e80e909be) (w 0xb7c21b818c8437 0x8fc0028736831b 0x5743b242f58e8a 0x8dc385415d8476)) (q (w 0x8dc3b5433b8e1a 0x11ec60843498eda 0x18c4274868a874f 0xae434f8275115e) (w 0x20c414543b392ce 0x1cb21dec75b0eba 0x1f9c1d943bf811e 0x2fdc26f87570eaa))) (q (q (w 0x188454b838f0b26 0xa421d9c74f0662 0x1d1c39c83b30172 0xefc3fe80430476) (w 0x8fa148c23b0e8e 0xefe14883b3811e 0xeac01588310759 0x8541488a970752)) (q (w 0xeb61df87470df6 0x8fa1dfc52f0d79 0x222c03886bd185a 0x10c1c782dd151e) (w 0x2a5c14883ad0e9e 0xf5c1ac82708783 0xf544aa885e84e3 0xfd413885970ea6)))) (q (q (q (w 0x9c454983ad0782 0x9c61d683c107ea 0x182c4a3890d0e8d 0x1d441b3874b04de) (w 0xadc2fa87490e2e 0x824196832906fa 0xee436e80eb05aa 0x1d3c3a9899d07e6)) (q (w 0xa4416e8a8f1116 0xeb4021838f152e 0x127435e426f8df6 0x16643a983f305ab) (w 0x166c074851c865b 0xfa403b809f01c2 0x1d403c832d0e9e 0x26741d883b90dba))) (q (q (w 0x1c5c3a8826f00e2 0x17d437d87530e92 0x9c43ae82b70d36 0xa4454b83ad0086) (w 0x78438e894c80eb 0x1bec3a487170442 0x312c15b868d0d36 0x1d6c14583ad0086)) (q (w 0xa44138875d00ea 0x1af203ac38f152e 0x1ce403a875301f2 0x9ac17486b080f3) (w 0x3c40568c0484df 0x32c00f80de84e3 0x2a3c10480710152 0xd9402182dd0662)))))) (q (q (q (q (q (w 0x160c54b838f0742 0x1ce43a982710e9e 0x222a00fc07501e2 0x7c16a40cb8a0a) (w 0xef200fc7390ea6 0x7c3f58407131e 0x2a5c1c7875300f2 0x7e03a80f10b06)) (q (w 0x101c03ac0eb0df5 0x1d4c1df40798dba 0x1cb203cc07901bf 0xd7c3aa428b953a) (w 0x37c03a86dc8523 0x904171829080eb 0x7c3ad883106b2 0x183c24e86ad071e))) (q (q (w 0x1d4c39c86a30946 0x37c03c80e90b06 0xa2a03ac6bd00ea 0x3a401f80570042) (w 0x294439640798d7a 0x1b7403c809101bf 0x1e637d86bd01d6 0x11fc0168b8f0e59)) (q (w 0x3a439c862f00a6 0x3ac36e86bd0026 0x24c06f40138df6 0x2840748013179e) (w 0x3ac36e87530d7a 0x4e03a86fb0e72 0x14e3f5809d17b9 0x21a402982ed00b1)))) (q (q (q (w 0x1ce417d80790026 0x1bec07586dd0d7a 0x7ca009c0e90ea6 0x3a460f40538346) (w 0x4e35e872f0026 0x3a03ac32902e1 0x1af43a980f9014e 0x5ec055400f8e72)) (q (w 0x246201826a80f3 0x2242049c09b0b09 0x1db40518645042a 0x2c3204ec7b10e1a) (w 0x340db40ab828a 0x3ac384400d8372 0x3ac36d40df8dd6 0x3a402e8045061e))) (q (q (w 0x37c25282ad17ba 0xffc06f8889006e 0xa407140f9880e 0x30940b8c0b506e6) (w 0x68e07c80e9016a 0x6765d086470339 0x4bc0f7817d0462 0x5c30f81a303ce)) (q (w 0x2ec40878091076e 0xffc2cb80f901d2 0x4a426b8958802f 0x2e840ce8129825a) (w 0x4a2029c10d00a6 0x6a45d0819d021a 0x4342cb80531796 0x69c0d68bca80a7))))) (q (q (q (q (w 0x204029410d821a 0x218c1548097021a 0xffc08a8091076e 0x3a407c8597002e) (w 0xa9c074810d03da 0x45404883b710c6 0x3e42cb801707fe 0x1e6c0a48188802f)) (q (w 0x12c0a28bb680a7 0x14c03780810416 0xedc43182a90c3e 0x5c08881130122) (w 0xffc2cb80f901d2 0x8841038924802f 0x1d740fe86ab03a2 0xf8400783f50df6))) (q (q (w 0xaac0fd83db144e 0xa5c28a816d0026 0x251a029c7530882 0x14a037c28102da) (w 0x289c1d181351622 0x14e3a9828102da 0x7f2048c0bb0501 0x5b4121805307ea)) (q (w 0xcba029c06f0122 0x3024037c16d1526 0xb4c0ea40918ea6 0xa144d54097816e) (w 0x24412380530882 0x14e04b806f0ea6 0x92c09e8167036d 0xb5c2f1855305ca)))) (q (q (q (w 0x1be0bb81f510ea 0x5aa048c2f70275 0x17d42df409789be 0x2bc460410d8bbe) (w 0x2d453f88c48223 0x2ba459c412991ae 0x5542ac8b8d05fa 0xce4048819b05ea)) (q (w 0x246048819b05ea 0xd4c03b856b04f9 0x1042096c1770662 0x32c3d641358996) (w 0x5161fa866a8277 0xe441ca81d712a5 0x1c842238301189e 0x22dc3fa847b0efa))) (q (q (w 0xb5c16f85ad03ea 0x974219881a82cf 0x62625b818c82fb 0x9a40a280b902f9) (w 0x114422e8457053a 0x2f4c49f823b0ed2 0x5f60898115021e 0x844077809f0119)) (q (w 0x26c07c857f07c2 0xae43e585970cd6 0x5f43d680050662 0x1efc13a84150dd6) (w 0x11741e68c7f0b42 0x24fc3b4829d045a 0x114411d862117a6 0x1154229845704c6))))))) (q (q (q (q (q (q (w 0x2360898115021e 0x23741f089750f1d 0xf343df85970cd6 0x2cba04dc45508a2) (w 0xe3c2ce813b005e 0x1e3c0f8805109c2 0x230414c81050b32 0xcc426882ff0136)) (q (w 0x1efc2d08c7f086e 0x4541e6808f045a 0x114c1348113021e 0x115c14e87ad08aa) (w 0xbe046823f08a2 0x3a4072803f1761 0x43c09d850d00e2 0x26e0468113022a))) (q (q (w 0x45406f82db1761 0x31fa077c113021e 0x2ae4136846f099a 0x3bc12885f51156) (w 0x114c228809b0992 0x44c2d087ad011a 0x115c024810f022a 0x24440e88c8f071e)) (q (w 0x24c3e540498b32 0x98c1088217042a 0x9da049c45508ae 0x9a422b84510092) (w 0x12601787690126 0x9a422b845104ed 0x229c20382308137 0x44c22b81150afe)))) (q (q (q (w 0x24c046811108aa 0x45408781130136 0xbc3b480490f8e 0x3e604684b281df) (w 0x9f43fa88b702bd 0x1c8416b81f5060a 0x416198808d0efa 0x133411f822d0f75)) (q (w 0x2342298451020a 0x164a082c8c10536 0x3be07787bf01f2 0x26c07785970209) (w 0x1eb42d080490f8e 0x43c01787690126 0x1b2a017c113022a 0x21c046823f185a))) (q (q (w 0x2442017c02f0093 0x4540e889f90b32 0x323a077c113021e 0x3e62cc83cf0772) (w 0x132426684710f75 0x5c2082c45308a2 0x44622f86eb01ea 0x5c04f80f3047d)) (q (w 0x8ac1f0850d00ee 0x165c45f88a70422 0x3bc0fb81110f96 0x3e43e382d70fea) (w 0x168404d808d005e 0x1eb408781150226 0xd4c0528af2802f 0x26c00b87690126))))) (q (q (q (q (w 0x43c07787ad0b42 0xb343fc8113022a 0x3e43e382d70cfe 0x5e046802f0ea6) (w 0x23411f80a901e5 0x165c45f40a58d96 0x143451d82110f96 0xbc16685ff01de)) (q (w 0x4460528709011a 0x37c1d5808312b9 0x29436580f70222 0x43c0f98269002e) (w 0x5e01780f9022a 0x13343dd821b14ad 0x43c017845108a6 0x1282052c0170992))) (q (q (w 0x219c3b4809f0126 0x29404d88970252 0x4643a980ef01d2 0x13343dd8a57020a) (w 0x43c017845108a6 0x2d8a052c0170992 0x4a43b48093021a 0x3bc3a9808d0136)) (q (w 0x41408c80f90f8e 0x114c26687bb14ae 0x1324087802f08a2 0x2d8a017c0a5002e) (w 0x2c7c3df409b8bbe 0xbc5b2878f09a6 0x114400b84c9099a 0x46404d401788aa)))) (q (q (q (w 0x14342df81050bea 0xa5c04687690126 0x76c228801708ae 0x2341d98cfd0f8e) (w 0xbc0248752805f 0xf3426587be805f 0xdd2024c45508a2 0x177c5b181b702de)) (q (w 0x1da404985bf0bea 0x1eec08c8a570092 0x114426484cd020a 0x43c077808d08a6) (w 0x1260d780f90f8e 0x2343b480930a19 0x26e02481af01de 0x1c22052c08d0a19))) (q (q (w 0x294108822102c2 0x12404d81451182 0x44c00b81af01de 0x662024c10f022a) (w 0xfdc5f1409b84d2 0xa7404d8a38814b 0x1efa06fc45108ae 0xf8411f83cd026a)) (q (w 0x294384822101be 0xa740a288c10136 0x23422a845708a2 0x454089802f002e) (w 0x26e0248753021e 0x2963e3859916c1 0x1efc13a8bfb0f1d 0x2ec405283a70c02)))))) (q (q (q (q (q (w 0x7444c481cb0232 0x31fc266850d05ae 0x2342298451045a 0x24c0248753002e) (w 0x44c01785a10ed2 0x8fc04d810f022a 0x27c079402f811a 0x31fc5d884cd060e)) (q (w 0xdd40b7823f045a 0x26c3b48093005e 0x114c22880490ea6 0x2340898115021e) (w 0x1c2401280ce805f 0x3a41f080bf07ba 0x24c2a28307013e 0xdd43b4823302de))) (q (q (w 0xbc22b8451053a 0x51446087bf096e 0x5c08a8113021e 0xfdc62a8708804b) (w 0x1efc012825d07c2 0x22dc134859309b6 0x514460808d03ea 0x5c08a8113021e)) (q (w 0x7841c88c668093 0x1c842a583010582 0x23416b87f50efa 0x176c256409388f6) (w 0xdd4012876902de 0x1f1c0498299053a 0x51446080490b32 0x5c22a845708a2)))) (q (q (q (w 0x43c08a81130b42 0x23428b8166804b 0xa7c0388b188093 0x4541ba816f030e) (w 0x1f1c02480938ea6 0x943a980ef01f2 0x230401780e9011a 0x44c2d08017028a)) (q (w 0x1da2012c10f022a 0x24c08c8b630252 0x137c3a980ef08e2 0x114401287bb045a) (w 0xbc074801708a6 0x9604682d70bc6 0x313c017821b0f75 0x23416b87f501de))) (q (q (w 0x114422b82970536 0x5c0a28113022a 0x9467e87c7021e 0x31fc23d803a8093) (w 0xa6c3e38049045a 0x1fd4012829719fa 0x114c22b845105ae 0x2340898115021e)) (q (w 0x8fc00b8145005e 0x2a843df4025811a 0x114426784cb0f1e 0x9400b814504ce) (w 0x692012c52f002f 0xbe17982270656 0x1daa01dc8f5047d 0x1fec4df40498dfa))))) (q (q (q (q (w 0x23602884e1070a 0x692049c4130111 0x22641ad808d1056 0x109c611408d802e) (w 0xd6404681970126 0x8fc00b889906b6 0x29fa046c2f30c42 0x292c18880e3070a)) (q (w 0x24e0468591009a 0x10c421789ab1561 0x5c04480f510c6 0xe1457585508137) (w 0x24c046809b011a 0xd0c130803a811b 0x18843ce8591192e 0xee046808705e6))) (q (q (w 0x109c026802701c5 0x11da013c2f30c42 0x122c0b580ab024e 0x2b8c2a8802f09c2) (w 0xd6c013842d01b2 0xec190889906b2 0x9e00b808d010e 0xd0c130835d0541)) (q (w 0x1884333402f981a 0x136018803b85e6 0x22046c0ed037d 0x5c13540938322) (w 0x29600b88868137 0x2662055c0171111 0x5c41240bf802e 0x36600b899c819f)))) (q (q (q (w 0x127a06fc0170d25 0x5c18940ef802e 0x3e600b8b6681e7 0xbea082c01717b9) (w 0x5c4c7410d802e 0x44600b8116821f 0x26aa089c0170615 0x5c2524115802e)) (q (w 0x4ee00b849c822f 0x102a011c0170045 0x5c2464145802e 0x58600b8c0682bf) (w 0xd8a0b3c0170a21 0x5c3554171802e 0x63600b860e82fb 0xe2053c017014d))) (q (q (w 0x5c04a4039802e 0x28600b80a0812b 0x9ba09fc017027d 0x5c1384191802e) (w 0x65e03d8238802f 0x4d428683570af1 0x2f20cdc4cb0a0e 0x2a3c0b782090652)) (q (w 0x2f603d82dd053e 0x67612b825914e5 0x9e541802718dd 0x188c09e8c0104fd) (w 0x95412982dd0b62 0x25820d1c4d304b2 0x88a0d2c25704b2 0x69e12b825510d6)))))))) (q (q (q (q (q (q (w 0x59612b825902c9 0x1e020d4c4c30349 0x292409e85b1040a 0x1cc412c825500a2) (w 0xbcc310877f099a 0x28fc03881a680a3 0x95c12982dd100a 0x6a20d6c2f30c42)) (q (w 0x32741bb41a98476 0x15143c341b78e62 0xea4560834707c2 0xc5427486c1036e) (w 0x116c13d878508f2 0x22a44c4886d14d2 0x95412982d705be 0x8ec028877504b2))) (q (q (w 0x1d7c3bf84cd0352 0x13a441685e4836f 0x9fc13d8119007a 0x21b44b5845b08c2) (w 0x94c16b82df1312 0x1334398825904aa 0x6dc02887750efe 0x2b9c0884051847a)) (q (w 0x1e40a782c3097e 0x2a2203cc17b09be 0x954129827b062a 0x6e617b8730836f) (w 0x72e398817b0bd9 0x1e0402884cf0eea 0xb7434181a50996 0x53c58641a5847a)))) (q (q (q (w 0x1e043ba81a50ebe 0x8f416e84cb099e 0x2ec3bc41a58e62 0x212c05dc09f0446) (w 0x2c320eac25704aa 0x1e0426585b1027a 0x8f412c825503aa 0x75639881a5147e)) (q (w 0x132c3c080bb1501 0xccc280893d03ea 0x96412a81d502de 0x8f439881af04ae) (w 0x1cc205dc1a5147e 0x75626587810526 0x2ee05d875f0352 0x137c11e81a30f01))) (q (q (w 0x2ec3ba873100a2 0x6a401e875f0a62 0x2ec3ba84cf04fe 0x188c398825504a6) (w 0x2b7c37f40bb834a 0x954111809f0146 0x2e9c37041a384ae 0x1ddc1bb807100f6)) (q (w 0x2a3c0d187790502 0x1d7c0bd81a5147e 0x1cc402880bb00f2 0x2ec0e54079835e) (w 0xf403c40bb80a2 0x2ec3ba84cf04fe 0x694311825504a6 0x18dc17b878680f3))))) (q (q (q (q (w 0x1e0426582df12d6 0x96412a805100f2 0x1d22028c23d0e62 0x1e639880511866) (w 0x153c01281e30dc1 0x1dd40db838f0d82 0x18dc3c3859711ba 0x1fbc31186630d1a)) (q (w 0x29a423d865b0caa 0x133412c825504a6 0x86425a85e48177 0x95431b878707ea) (w 0x1e043bf84cd04b2 0x13bc22d41a380f2 0x9ec266825904a6 0x199433489890c46))) (q (q (w 0x166446e87750346 0x94c3c080bb0f0a 0x1e43bf84cd04aa 0x53c5c8833c8177) (w 0x29a4408831b0ebe 0x2ec26d8acb0f0a 0x1d2412c8253099a 0x1cc403c877f00a2)) (q (w 0x2ee1fc80de80f3 0xc543c38a6504f5 0x94c1d48ac10736 0xbcc004825904aa) (w 0x1e0411384c900f2 0x1cc2004c0510e92 0x1e400483a50be6 0x1cc2004c0510e92)))) (q (q (q (w 0x26565800909b6 0x1c4473837b02ad 0x89c267880503ea 0x1d2412b825504a6) (w 0x1e43bc800500a2 0x1dfc0bd878081bf 0x20444b58a690c6e 0xb4404f82230c7a)) (q (w 0x96412a825302ae 0x1443a4818504ae 0x1de43c380090f0a 0x37c3bb808700f2) (w 0x37e02887490f0e 0x53e02880870e91 0xd3a0abc1b901bd 0x964129877f0846))) (q (q (w 0x53c0ab87770f0a 0x60a004c00900e2 0x6140e4812f044a 0x8a40c1414f843a) (w 0x37c0a781810222 0x8740c281c9025e 0x2602887490012 0x1bfc07888670e61)) (q (w 0x94c474809f0146 0x243af825704aa 0xa0a06fc0790ef2 0x7540fa88e706f6) (w 0x95406f83990dc2 0x8ec028874904ae 0x1e43bc80090ebe 0x6b410540df8eea)))))) (q (q (q (q (w 0x4be03c87790012 0xb140ac830902d5 0x5ec17081270326 0x132c3bf87310f02) (w 0x1443a484c9099a 0x37c3c28777025e 0x17ba06fc7750eee 0x3a451f86ff042a)) (q (w 0x3940d3820d013e 0x243af808719a6 0x37c3ba80790ef2 0x13c39880510e92) (w 0x1b02027c7750e62 0x1d2404380e501ee 0xdec07340df80a2 0x20140fa807111ce))) (q (q (w 0x95412980df0eee 0x243af823b04ae 0x13c26780790ef2 0x1d7c11d853e80f3) (w 0x1e401e827f0012 0x954129804f099e 0x95c12c84c48013 0x13343bf404f8012)) (q (w 0x9c1d080ce80f3 0xb5a013c4dd050e 0x33e12c82530f12 0xa0c06683990dc1) (w 0x1de434180b9151e 0x95c1298005033a 0x1d7c22e87770012 0x1443a487310476)))) (q (q (q (w 0x1d7c20a8730800b 0x2e602887490476 0x146c2e385d102f1 0x118427d8501023a) (w 0x18c43168811127a 0x2e43708399019a 0x8ec3af845d0eee 0x94c3bf8079019e)) (q (w 0x95c001800104b2 0x1e1439880510e92 0x2fdc0a540798012 0x1443a487310012) (w 0x33e60187308173 0x1e63988c0300f1 0x134411b8c7d0b61 0x94c2708ae30f02))) (w 0x8ec398825904aa 0x24067877f0ebe 0x1bf 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,68727597457471),(3,9150639005135713271863),(4,933955),(5,9150287690829002162204),(6,93702598165050352866877490),(7,12215099446),(9,12214255649),(10,5192923322690090717264379289993248),(11,17181663389),(12,1121499123834839191),(13,17248256028),(14,6198826669929141510286),(15,119309226369078),(17,8486497688185728516296),(18,16979796113),(19,127008023109774),(21,14429650968),(23,77380439969832749963567255),(25,1067464173972308110),(27,85772108693537),(28,9335106446974669529233),(29,1695914),(32,76473745623131776531898482),(33,1753174),(35,13893189777),(36,69520097095892763637383200),(38,1695947),(39,60477636329522),(40,548919),(41,986406528108871734),(42,837755302798901281),(47,10049016986731031460263835416544448835197883334674),(48,9298276019114752237646),(49,1153058408234614944),(51,114861825377949682839814200),(52,16643981339),(53,14362820694),(54,9445854488505175679176),(55,39548082647891618094137321304721989658),(57,1794201),(58,134155586125907),(59,34760676011998004210286618),(60,17181900867),(66,7708108008393217311207110629351456),(69,8486475169637500330190),(70,11745337497),(71,14429937839),(72,1040449174217523315),(73,8154442783510117376206),(74,1139547610426310770),(75,127005338419342),(76,846825948315481241548315213846),(77,14228750536),(78,4746623645332425819207001845456928),(80,140752186450065),(82,139102113759385),(83,140751918047377),(85,16980353224),(87,4612231017211399487548),(88,940939013525403965817992208413),(89,124258908258418),(92,140752991051839),(93,76473745623136726280667336),(94,42041885968972851410643370355322183705),(95,14564384972),(96,14698274976),(97,15503638582),(98,1794193),(99,8486484154293007827007),(101,34760676007492755315474454),(102,1540279456911474758),(103,17181761603),(104,1441220604195176480),(105,136355146301551),(107,12282232985),(108,16711885004),(110,4464575984432314523670),(111,140751381413955),(119,136903761993935),(121,8781636581217151434894),(124,8781627578416547618958),(125,981870490875019297),(127,5192923322690090717263829533982745),(130,14228791441),(132,220458792681506),(134,140752253558929),(135,136903157612701),(136,12081004712),(137,968388832742522994),(138,14832853192),(139,16980312209),(143,1932094823784333338),(145,140751985516689),(148,117660295020719),(150,2535585959914312179127607053705242),(152,109962371203209),(153,9150625516333104226419),(154,563008783467921468),(155,1153058410180837545),(156,15637610633),(157,140752254042257),(159,1121516714477166737),(160,19999309867),(161,8486484154293007597631),(162,8080516178031825715357),(163,129204361732238),(165,8634116658627051675711),(170,70730241085226080816947315),(173,4464607510180133322785),(174,138553096355903),(175,139100771770536),(176,1153039716067147936),(178,4612231017211600855102),(179,16980238489),(180,777461105199692869803893530679),(182,120410953375858),(184,77380587611340433897291891),(186,134154512908402),(188,11289668611578937106450),(190,136904768585912),(191,15705333875),(193,103366643867762),(194,102816619585650),(196,37783175109548904702001194),(197,8523233532751855820915),(198,136899936362641),(199,124808731189362),(200,544757698065646727009408336024),(203,93696215524046854884212761),(204,117661972979827),(205,2535598340524221206902139148058656),(208,1153060607593193651),(216,136905641074802),(217,15705161839),(223,11745362077),(225,1540279456911376406),(239,1441184319908610073),(250,27918188606),(252,34760417753075723381891134),(255,1414163272303001626),(256,940939013525403961419945697309),(257,1058448729051447410),(258,1925295),(260,1540279456911474710),(261,1523886),(269,127008022847521),(273,1558295504352788506),(279,4058562952382038409241),(282,1062978718233125034),(283,4243233078742872473638),(287,1425470),(288,139103926132850),(290,124259109585010),(301,12618117929805699014681),(313,9445868009748612849779),(316,69520134538887693346340978),(317,12322920481182758551622),(319,12322920480632667160590),(321,12282183833),(324,8781690634858845749311),(326,837770147146154099),(330,1139547610090455154),(334,1099002566443196530),(335,4058562950183015301142),(336,9445854496202361077960),(337,284757342270103324890753482774),(338,842274297670320242),(343,118209782366271),(344,15772385499),(347,27716862014),(349,1098993770350174322),(350,1017928976990388338),(351,36574286183411974834413593),(352,37783396497501036584173630),(355,1017933376915914866),(356,1794253),(357,12483567674),(358,28991930430),(363,28186624062),(364,12483567679),(365,1286289),(366,28723494974),(367,28455059518),(370,4243246565351491977242),(371,27716862011),(373,9445831971053908582514),(375,76473745587107377559298162),(376,14429716633),(378,16913219758),(380,6863017558368448749683),(382,986405978688839795),(383,4280162599537480450110),(385,846820507706404471567714803734),(387,495428948319420442),(390,139102919458976),(395,8486484176836486152307),(396,986391685038006387),(398,11745362070),(399,563008783870550058),(411,633901471628264920518542033011),(412,1058466323318136947),(413,579425457376087913271931486236),(414,842273747041992818),(415,495428948319354906),(416,1139531116611010675),(418,1139547610090717298),(420,579425458482892557694504747046),(421,846779546565034098),(425,4243246565901516333082),(431,544992185666748472),(432,136903963377817),(436,7505070978810781986970028349177906),(437,810745801005662322),(439,846820508149126327687409426454),(440,287236849790274271574143680582),(443,188030850195478),(444,1121520566325100658),(447,986405979695562867),(448,1139547609687761010),(449,109412029908202684592807978),(451,8486344547653704138866),(452,9445872493555621273714),(462,76473745587108477003858034),(467,108203325485549586316320806),(471,1121499123901980838),(477,15503646782),(482,16980246685),(489,1139547610627408053),(492,1121515068699443345),(498,130306826453197),(499,1657393389329047629),(503,1666466566462398514),(524,15772115122),(544,15705358563),(558,118210050842799),(559,113643639274792352479641625),(561,526976135876468779),(569,12765664862997775466522),(570,1071983711954198567),(595,16980312221),(596,103367400792108542871592982),(599,1139547609419407541),(606,16980467919),(611,1157554310743449766),(630,15705358447),(641,34760675876872421122695190),(643,563013732276879420),(646,495430047898206240),(655,284382826427598206520256564690978575848531006396317725),(659,7626493056676983223133020365422626),(660,921139219441970303187357696050),(661,113262180819002),(670,12550791334),(673,121510397894811),(692,100616052613262),(704,141298653839422),(705,100066296062006),(708,32342566113845914806902846),(711,3800425643785434152982),(717,1751936541212688390),(718,8781686124661679145102),(719,213311967100962),(724,1117021357562339383),(725,2097263),(727,3547451),(729,108202919603130170765598758),(732,216060746170402),(735,11806461176817912307744),(738,3186987),(740,1116994974383554617),(741,3285287),(747,11437499272096353886230),(748,118209782169742),(751,3383607),(752,37783174879837282938126358),(753,3449143),(754,1630431715351429187),(755,3383611),(757,1558361475654434842),(761,16040878255),(765,139102986510496),(766,140752253952157),(767,3547457),(768,1612355193964904486),(784,639039),(785,3514703),(787,1058459724167897239),(802,1441184320109936669),(803,15772016806),(804,1666466560019808338),(806,36573806468986316895223830),(817,3416427),(824,1116994972370288697),(827,9298212975317508284491),(831,3449203),(840,14698152078),(843,11806479223651947700256),(846,138550948626493),(847,12618036865563303231567),(851,1153040265755492497),(882,128655343607866),(894,463904850506612768),(921,108203325485547936780312655),(924,17248469046),(945,9150548933144977547322),(966,981868287690743863),(974,2097359),(976,8486466127797655748697),(977,8634040080387332194393),(981,8634112156672665083962),(1009,15436726383),(1010,1612349146718330947),(1011,8634112154473641828406),(1012,130855844044950),(1017,1958095),(1018,3449209),(1019,916146359717779714712833548338),(1020,3547447),(1023,1693419988130259032),(1024,1932092624492707862),(1026,4058675554468357455894),(1027,11585253399457786454071),(1032,3481959),(1038,100615380738099),(1048,136351656902713),(1052,1116978477548412987),(1055,50478224155869445255217178),(1060,12483674175),(1062,10067517582),(1073,140751448645785),(1075,113811198836890),(1078,3481935),(1079,9445854496202495033497),(1082,3416379),(1085,30226244885683271100694562),(1108,3449175),(1109,3383639),(1115,3416445),(1116,13892845722),(1122,11745362074),(1126,136351656837177),(1128,120409073827982),(1131,12550791318),(1134,17181565103),(1136,13691846830),(1138,9445854480806110822553),(1145,1040432130981970062),(1147,8486484121853924925523),(1150,1035930179346415677),(1155,1071986469458632874),(1163,138554371612844),(1173,120960977658039),(1182,3416435),(1185,136349642858551),(1186,7600743172038122463310),(1190,14020088512500852293692),(1205,3481963),(1210,3948017612972844769342),(1213,1695887),(1216,1071985917890781326),(1220,3449191),(1240,141302076489870),(1242,1053955570891857998),(1243,1153058408300879929),(1257,10738679953),(1263,9445849976108381110424),(1270,140752253952160),(1283,1261713),(1284,1103503417425625244),(1293,1425562),(1299,120410617782426),(1308,14765744338),(1311,3514715),(1320,96217536315537),(1321,9445872510601139028177),(1326,8486475169637500305608),(1327,12282175630),(1332,1612355193965133894),(1334,1425551),(1338,13624410257),(1347,9445872510601139028172),(1351,3514711),(1363,16980582638),(1367,886453928234821572930602188806),(1378,1071983169514365083),(1381,2040046),(1393,17181794511),(1394,113648177664765879021682744),(1401,11437499272096421175318),(1411,54979474128939),(1436,1135011021960085660),(1438,6899906535768877908119),(1451,138554371711148),(1455,111829918476942290041921591),(1457,11437499272096421175334),(1464,14228791503),(1477,837768498281513018),(1478,120409074057386),(1484,111829881547431942942285874),(1487,121510666354899),(1491,10268885134),(1494,143),(1497,1058472370632253615),(1502,12550586510),(1503,12214992959),(1505,11678204054),(1517,9445867992705645412508),(1524,162184676409378),(1526,134704335896755),(1529,8597218685024632193230),(1530,15973343398),(1531,17181794479),(1537,17181761711),(1546,9298194954321929101383),(1548,15973343387),(1549,96218408771726),(1550,1135043460975263849),(1555,215507903242246),(1557,34759975017706604842237978),(1558,11745280145),(1561,15503646895),(1575,1693419988130259000),(1578,1711436585058926621),(1584,1040432681274720431),(1588,1040449723772100783),(1594,968376736504094875),(1606,1153058406153846937),(1612,13892845725),(1618,14429905056),(1619,13892796566),(1621,77380403004281510008455320),(1622,633900261411065122790011240592),(1628,8486484144393913065499),(1633,15436218479),(1643,13892968603),(1649,1035941176476033082),(1651,10537320590),(1656,102816284008602),(1658,1794198),(1659,1035946125889749175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441588 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x156c03883a906ed 0x1f9408c8479039e 0x5bc28a898908c2 0x13c17f82d7151e) (w 0x37c3ba84d505ba 0x1d7c11d80cf0efe 0x2412b825904a6 0x33e028874900f2)) (q (w 0x412c8253155d 0x49c04b400180a2 0x17742e580010efe 0x262413f8179007a) (w 0xbfc16b8623032a 0x95412982dd009e 0x1d2412b800304b2 0x7dc398800900a2))) (q (q (w 0x13a42f24001819e 0x1a04436896b04f6 0x954129837109f6 0xe004825704b2) (w 0x24f424d84630a01 0x954318862d12d6 0x2412b877b04b2 0xf45de404f8f02)) (q (w 0x116c32d862304fe 0x1c41c7855b08f2 0x14540278377019a 0x1dfc3bb8bf70006) (w 0x94c00080b908ba 0x1cc412b825904aa 0x133c0fb80510e92 0x63ba8079019e)))) (q (q (q (w 0x600088dd0e61 0x1dd43bf8127098d 0x132c26784cd0f02 0x1e143c3800502ca) (w 0x1d2400085990b2e 0x6398800900a2 0x82a001c0eb0c89 0xd12002c15102a6)) (q (w 0x306a004c3810a86 0x118408c828d01b6 0x1db42208009086e 0x21242c588c517ee) (w 0x1ac13a84590b2a 0x8f411d8747194a 0x70c31888110c42 0x1d1c652806b04ea))) (q (q (w 0x26310823d0476 0xd143b282b90545 0x150c1fa876d0882 0x10b44628bf707c2) (w 0x21243108009071e 0x8ec3a38ca500d6 0x2622c8595047a 0x24038831d1091)) (q (w 0x212426f8aa68013 0xf4004876a807b 0x30aa004c23b1716 0x1d9417782750572) (w 0x2dc3b684410ed6 0x2fdc01e80e5013e 0x1ac4248621118a 0x8f411d8747194a))))) (q (q (q (q (w 0x7941c7804b0b2a 0x1d1c4248009095e 0x2122004c23d0476 0x19343b5403d8182) (w 0x1d8c038802d11e6 0x1ac2b480e50ce2 0x1d1c4628771194a 0x12c11d8849047a)) (q (w 0x574004804f9092 0x2fdc2204009807a 0xb64004403d8b2a 0x26c244817c8013) (w 0x57405b8a2706f2 0xbe432384410082 0x1d1c004812103d2 0x10611d8849047a))) (q (q (w 0x19c403587630c99 0x7340388081010e 0x8f43a380090242 0x14611d87711092) (w 0x1d1c0f482d9009d 0x13e11d8009047a 0x8f411d8c330e8d 0x10402840799092)) (q (w 0x8ec02780790ed6 0x14602780508083 0x4dc01782c901b1 0x71c5f680870b32) (w 0x4843b58051039a 0x8ec3a388490012 0x146020804f047a 0x31a40c5818f0511)))) (q (q (q (w 0x13c02884df18c2 0x212400481210082 0x2611e823b0e8e 0xbac348841f07b9) (w 0xc40af81ab05ea 0x494014814906d6 0x614152833d18c2 0x10600480b50696)) (q (w 0x9841328c3311c1 0x117a020c0410332 0x1b6c3a187f503c6 0x315404080190d42) (w 0x1cfc1f086f911a2 0xce451c814505fa 0x5240af82f50e8a 0x24048810b0082))) (q (q (w 0x2e3417a40198e6a 0x42c00c814902be 0x52a00cc0090122 0x6600c81270c8e) (w 0x6ac59e81490221 0x7240928183016a 0x6415d8185054a 0x176200cc0090082)) (q (w 0x32940478c7514da 0x2ce200cc0090032 0xc6408580c907ea 0x31d40a1812b1256) (w 0xabc04781cd070e 0x241b68087194a 0x2d45e140418032 0x5545c6404f8012)))))) (q (q (q (q (q (w 0x196c54784a90e6e 0x106439f843708c2 0x42c0278071038a 0x9d4004858b0256) (w 0x6439e80410e6a 0x1b6a027c1190c42 0x1d0c038808101ba 0x2402783af039a)) (q (w 0x6439e80410e6a 0xf740648a088083 0xa4018829d01c6 0x80c063833d0882) (w 0x9e40c1810b016a 0x6602080190012 0x22014c00911ae 0xa40e2801919e2))) (q (q (w 0x2429e8009016a 0x2d400440198032 0xc60a680088053 0xc601880291435) (w 0xc410781c11785 0x10600c80090052 0x6410781c111ad 0x10401480090062)) (q (w 0x8f407b85828013 0x260048bbf0012 0x41cf859b0c69 0x41c2d987228033) (w 0x2411740298202 0x1060ec80028063 0x10c4216840116e1 0x584201842e809f)))) (q (q (q (w 0x240dd40518b2e 0x246004825080f3 0xa7a04bc0090379 0x2415b40b98012) (w 0x31e00482c08183 0xb5a064c0090599 0x240fa40cd8012 0x36600482dc819f)) (q (w 0x25d206dc00905bd 0x42cd40dd8012 0x39e00481f881bf 0x8da085c009047d) (w 0x241af41118012 0x486000851e823b 0x1da00ac0090029 0x241dd40778012))) (q (q (w 0x4ae004858e824b 0x1622097c0090a0d 0x2428641378012 0x51600482be8287) (w 0x16020a4c0090df9 0x24005414b8012 0x3fe00480fe8017 0x17e000800900bd)) (q (w 0x2ba000c00110f5 0x240ad40af8012 0x54e004833a829f 0x6220aac0090b7d) (w 0x2440241578012 0x56e004850282b3 0x1ba065c0090195 0x2409a406f8012))))) (q (q (q (q (w 0x5760048348826b 0x122006c0090019 0x2409640498012 0x57e0048196825b) (w 0x2f20b0c0090335 0x24c5cf40098012 0x2f626681568127 0x4a20abc4cb074d)) (q (w 0x1fcc079408f811e 0x42a079c97b059e 0x242079c0f319ae 0x24606485ff119a) (w 0x52a094c1350eb9 0x534085414b805a 0x36427c8800829b 0x77403d81450172))) (q (q (w 0x2d4054869c828b 0xaf451f85ea82cb 0x1dcc3ae835301b2 0x71408882c682f3) (w 0x1ea460a81630232 0x1f4c33b8179010e 0x17cc26f87990fb2 0x27c26484e109b6)) (q (w 0x2dc3db8165005a 0x44602580e5016a 0x44406a8c2d0da9 0x132c3ec40d59832) (w 0x5965fb810a8223 0x1d20b5c16b0215 0x1d63ff869f0a2a 0x42a06fc0df0b3d)))) (q (q (q (w 0x544483417989be 0xcc2bb8b5682a3 0x54416980b70096 0x51c08540338562) (w 0x2e00587128097 0x42a0a3ca510215 0x1a741a94151837e 0x5f6074815082f7)) (q (w 0x3a40be82f1006d 0x606616810a82fb 0x10b2022c0450215 0x86c075801b0046) (w 0xac19180bf064a 0x5f408580e905b6 0x6c041884c8037 0x16a00dc17d007e))) (q (q (w 0x10c421589b10042 0xd402d4023807e 0x3a401f8023017e 0x8c190801a8047) (w 0x1c3ef401b82fa 0xd4c125815a800f 0xd60b1810a8047 0x42a041cbf50215)) (q (w 0x166403140eb89b6 0xe2c07c838c80c7 0x56e10b803081f3 0x1e2093c1270215) (w 0x76400441638232 0x5f645480cc8013 0x17d4068824902d1 0x5a606788750182))))))) (q (q (q (q (q (q (w 0x1d5c0c1c21702c1 0x6163a887170e8e 0xa006cbe90019 0x84c006400383c6) (w 0x165c0b2418982aa 0x50c08688308317 0x1bec10a84cf0122 0x42a0c7c00f021b)) (q (w 0x6562cb81939806 0x165c0b88a530619 0x2bc3b9417187ea 0x1a057c7710eda) (w 0x76c0c4419783b6 0x1ee4391875502ee 0x3342f180c10bea 0x460088c268313))) (q (q (w 0x29a201cc0fd0071 0x10dc0ab85b90022 0x1bbc37486d90dda 0x4142fd8caa8023) (w 0x165c01280a701fa 0xe3c00a40a7880e 0x113c226856e802b 0x1364089898081fb)) (q (w 0x1f4425487b482af 0x10c1ca814e8333 0x148c033414f8036 0x7a417c406783c2) (w 0xf601e83448337 0x116a0cecbf30ab5 0x5a43ec41a3936e 0xca432441698f7a)))) (q (q (q (w 0x69e52e82a1034b 0xca454383e50af9 0x6a627e85010a2a 0x41c392831f0e55) (w 0x25143cb41078206 0x5160a286de8357 0x6b621789ed064d 0x1dac3b284a90ec1)) (q (w 0x219a0becce302fa 0xb4c1bf41b799ae 0x61c14a41b9816e 0x1adc10086c6830f) (w 0x96c37741bb8daa 0x2c43da41bd8fae 0x1dc20dfc7710fbe 0x1ac0a2c763028a))) (q (q (w 0x71e2f9810a8387 0x42a0e4c6470215 0x2ecc08541cb918a 0x73e46b810a839b) (w 0x42a0eac6270215 0x8d4085408d811a 0x1be037810a83af 0x42a0eec2050215)) (q (w 0x354085408f811e 0xce019810a81ab 0x42a0cdc19b0215 0x6dc085403d807a) (w 0x6de00d80428217 0x5aa0afc47502bd 0x3b464c41e592f6 0x1a34109852681db))))) (q (q (q (q (w 0x79e0ed80c10286 0x1afa0f4c5230001 0x47608e838f022e 0x165c25384070029) (w 0x7b616d86be802b 0x2b920f4c3e703d1 0x1b4a0f7c7730a2e 0x8441e28389020a)) (q (w 0x17d432281490e22 0x2fca0a4c5970182 0x7c62b0855f07de 0x7ce227844909f9) (w 0x1a720fac3a903e1 0x201c65340ed81da 0x17842fa80710bce 0x1ba0fbc21701a2))) (q (q (w 0x1be4bd88b9013e 0x18c2168273066d 0xaa031c3a90b32 0x3c407a869d0062) (w 0x63435f406380c6 0x13c077810e83f3 0x1afa027c59901e2 0x3a402a83b90d4e)) (q (w 0x1a7401840ef8b32 0x3d407886f50063 0xce019816483f7 0x50c0f6c1ed0d39) (w 0x7f60d785c90a56 0x42a100c0f102a1 0x40400642038596 0x1fe40a18b630426)))) (q (q (q (w 0x33433f81f30192 0x3a4037400d82ee 0x81604f8a0680df 0x6c01b80890301) (w 0x81e50386be8113 0x64a027c04f01dd 0x98405d40ef8b32 0x74e0e98b068177)) (q (w 0x1c404b81190105 0x4f4172809f194e 0x3243fc87f30076 0xee0bb81dd09da) (w 0x37a041c1890fa1 0x40408d80650426 0x1fe45b18af30286 0x19fc0bb81f30192))) (q (q (w 0x2b40bd4065819a 0x1c40114097813e 0x3a407280e3013e 0x77416581708047) (w 0x38e10f8b0681bf 0x2f407181d30091 0x1dac3b680df0ee6 0x1c32024c1dd0ece)) (q (w 0x1bb2020c6ef0082 0x10421b800d03b2 0x165c0d480f501e2 0x3042fa817107ea) (w 0x77427680cd0cfe 0x192020c04902ee 0x19fc21b8501032e 0x5dc0ee84ed019a)))))) (q (q (q (q (q (w 0x1bd40ec8064817b 0x33433f84370a02 0x56c35a40df82ee 0x5a4366807301be) (w 0x13b40208097140e 0x17a020c04903ba 0x140427e8351066a 0x125425c80cd0cfe)) (q (w 0x12606786630572 0xe0c0248173160d 0x33c33182030ec2 0x1db43d5876b0ece) (w 0x77427680410eca 0x67201dc03b0093 0x84401c405f8752 0x16a40a1809d0d9e))) (q (q (w 0x74404e403983ba 0x7741d481f1094e 0xa3c055409d8b2e 0xd54377801906c2) (w 0x1ec03e807f071e 0x10c2548b5f01ce 0x1ec401c8541013a 0x2a3c39287930f9a)) (q (w 0x33433f817701b2 0x2fa00cc1dd09da 0x3dc08b80510646 0x14a40ed80648073) (w 0x14040f981090d0e 0x5dc066867f086e 0xe0c38d40518426 0xd4a03dc1030e3e)))) (q (q (q (w 0x3042fa815500d2 0x20c03d805100d3 0x13b40678663035e 0x11e4437405183ba) (w 0x19422d81d10f1a 0x10c1b48b9904ea 0x13f4194851500be 0x19fc4c484370a02)) (q (w 0x37202fc177019a 0xee41b088f707c2 0x7640fa86ed0086 0x343c887af03a2) (w 0x19fc00c805100be 0x15940bb84ed019a 0x104024803b0b2e 0x2f4041401983ba))) (q (q (w 0x1460ee84ed035e 0x1ebc36682050259 0x18c02f80430fa6 0xec0b480510b32) (w 0x77427680190082 0x2940a240198092 0x6dc00d80e9009e 0x57201dc7f300de)) (q (w 0x1d8413a8b99036a 0x1dac3b6876502fa 0x1fdc363404183ba 0x5dc024c023008a) (w 0x19fc0b8803b0082 0x3a40ee84ed019a 0x7ba01dc019036e 0x152028c7710b92))))) (q (q (q (q (w 0x10435f813f031a 0x1a340d78051009e 0x13b4066867f0182 0x640db80e903ba) (w 0x1c42eb40418076 0x3243fc809701c2 0x6401d804101d2 0x5dc02481dd09da)) (q (w 0x19fc00c81b70082 0x660ee84ed019a 0x250c10a808d0e21 0x116400681db00d2) (w 0xee0ca8018801b 0x7f409980ed0385 0x640ee817f015e 0x10600c80ef0076))) (q (q (w 0x6402080ef0019 0x7dc0778196801b 0x340d981110dca 0x3601d801903ba) (w 0x2ba020c18d0da9 0xec0ee800d049a 0x8a024c01901de 0x8e024800d175a)) (q (w 0x39404f883f02d5 0x85c0bb897b1172 0x8c0d981110dca 0x5e401d800d01d2) (w 0x10c2006c01903ba 0x43c2cc80550772 0x67c1e9401981d2 0x7740d78295030e)))) (q (q (q (w 0x71c2c94023801a 0x1daa01dc5950046 0x1dc42e48193023a 0x1b7a024c1af0b2e) (w 0xea41dc80430012 0x8c2208095071e 0x774372800d0092 0x1dc40f681548013)) (q (w 0x7e2024c0c10bea 0x15040b0869d01e2 0x1d9c38c800d0092 0x1db400487730dca) (w 0x53c0f4404983ba 0x1dc42e4847b189e 0x1a3433787670e32 0x1b4216404f8182))) (q (q (w 0x642cc8105064a 0x5641c7834d009e 0x1afc0c080710256 0x1dac085876104ea) (w 0x243b980e9035e 0x1240db81dd0dca 0x1c40b1816a8013 0x1afc0c080450033)) (q (w 0x3bc0bc81af0b92 0x1b9406487f90012 0x11ec0f3400983ba 0x1b3436486b90093) (w 0x1f2460e81e6809f 0x340cb800701a2 0x13b406085f5020e 0x242028c00903ba)))))))) (q (q (q (q (q (q (q (w 0x940d7804f1072 0x64c2768565011a 0x77400685970012 0x17e0a487d0809f) (w 0x23f438386f70091 0x50c322805f002a 0x3042fa804f1062 0x1594004819309da)) (q (w 0x6bc0ee8597001a 0x8c0ca8440802b 0x1a7200ac1dd002a 0x540cb81430402) (w 0x645d3402383ba 0x57c2a7401992f6 0x10c3d186ef037a 0x22ac3fa80190996))) (q (q (w 0x9c2fa85f90bbe 0x444069897b0d2e 0x5e40cb80230366 0x77400a800900a2) (w 0x1bbc36c81828033 0x8e10b815b01fa 0x1a740a181d111c9 0x16641dc80f5011a)) (q (w 0x30434d8022804f 0x1bd402080308047 0x24013802303f6 0x642a081dd002a) (w 0x13245654015801a 0x22200ac019002a 0x1b0a00cc025014e 0x8e0db86cd026e)))) (q (q (q (w 0xc5443180ab085d 0x1cc36386cf0046 0x8e2cb819301d2 0xdc65684070bf9) (w 0x8c2cb801b01d2 0x42c01d82410032 0x5407481dd001a 0x50419f4019835e)) (q (w 0x167c50385c5013e 0x1f6410b86cf00ce 0x1a6c34681070f7a 0x28416340238182) (w 0x4640b58591038e 0x1c405c807902de 0x6c0068181008a 0x9600a80c90ff2))) (q (q (w 0x1adc0a783ed0001 0x4bc03380fd06ae 0x23434e86d5026a 0x41c0cb8023004a) (w 0x1a6c34680070012 0x77400c80150182 0xb1c1e8813a800f 0x16440e382450166)) (q (w 0x1e40b7811902d6 0x281c02280710172 0x1fe400d800d0302 0xda006c0150192) (w 0x1c006802382a2 0x6400a819701d2 0x29d4023400783ba 0x1c0d984cb0d9e))))) (q (q (q (q (w 0x1e00a80e903ba 0x3600a824f0019 0x1b5410b81350d9d 0x3a41dc842d07c2) (w 0x2400680230b32 0x6400a800701d2 0x1c2cc85ab03ba 0x262cc8c8c800f)) (q (w 0x592006c1a1030d 0x1ce457140158e72 0x1c39c879c8033 0x96026859c8047) (w 0x2ea013c0070185 0x49c0f2403184ca 0x1fcc56281ca8077 0x62020c01b01d2))) (q (q (w 0x1fcc5654019800e 0x2c00181be8087 0x1c12023c02b097a 0x11cc3da86e70006) (w 0x11c035859d0566 0x17fc2d78a3f0d36 0x1fcc06480d90182 0x329c04f8ce701e6)) (q (w 0x7545d381810d7e 0x604661801912f6 0x11e021801903aa 0x75402381570399) (w 0x1b4a00cc01912f6 0x46413681530006 0xac0f280f90d7e 0x8043f980870072)))) (q (q (q (w 0x25ec02180c90bfe 0x59c011801909da 0xe4bd87f3004a 0x7840f18a5f0021) (w 0x1a740058143037e 0x28fc34d89890006 0x36406080cd0b5e 0x80407980430192)) (q (w 0x8c276800712f6 0x44c3f440038032 0x25ec01287f3010e 0x1043f980230006) (w 0x1fcc01d80228007 0x2a402a40038006 0x260f580088023 0x51a00cc08719e9))) (q (q (w 0x6418b40238102 0xc043828d024e 0x253408b875c8033 0x1a6c1f082150d7a) (w 0x1d6c173818f0df6 0x1ce4007801f0e96 0xc3f180070e8e 0xae07f86b4804b)) (q (w 0xe601280190371 0x5c407a802b0da5 0xae3f1859707ea 0x1843cc89b5018d) (w 0x36c408847b0e66 0xac36686cf0da6 0x1ac00187e30072 0xae06280250032)))))) (q (q (q (q (q (w 0xac0128087062d 0x4640e440398006 0x204436182750c02 0xc361403b81b6) (w 0x10439986ce8083 0x36c40880030076 0x60436681810da6 0x1e2c0d583028077)) (q (w 0x6643d0836e8087 0x20404c804304ea 0xe4035803b00e2 0x1f8c01580d9151e) (w 0x2a1a012c0250006 0x10a4139808b034a 0x16641d481a704be 0xae3f180cd0cfe))) (q (q (w 0xf841fa80850eb9 0xb9c01585f50d36 0x640b287470fce 0xc3f180070752) (w 0x81a015c0250b32 0x1f9c0d14039816e 0x1bec13a81650c8a 0x1c007801f0e96)) (q (w 0x36c40885990006 0x64201dc0c90bfe 0x17f4217828304ca 0x3c41fb80ad035a) (w 0x5940188340808f 0x13ac09040318b32 0x1b2435b86d508fa 0xc4367843708b6)))) (q (q (q (w 0x1040148275008e 0xe401d8165018a 0x25ac408806b0b32 0xac060869b01b6) (w 0xa600187e3004a 0xa601480c50d99 0x2c43ae81170d79 0x3c00f874f0df6)) (q (w 0x30434d80070e8e 0x36451f80c90b5e 0x3dc011801c803f 0x940cd8a07008a) (w 0x191440e8306803b 0x1b1c35b82150146 0x1afc06085f5004b 0x1c425486c68057))) (q (q (w 0x1ac10080410056 0x2a3c00f801d0032 0xa400187e301b2 0x1c00c8754803b) (w 0xe5c15a80008033 0x82411181df0726 0x8c038809f0dda 0x1c3aa8181140e)) (q (w 0x1e443dc87230ed6 0x2a3c06485ff0006 0x23dc36680d9147e 0x743d7801900d6) (w 0x600187e30052 0x60a00cc3f50739 0x1b3c08386d50d92 0x5b467b401d8d7e))))) (q (q (q (q (w 0x7e001800700a6 0x8541f083f50251 0x5437d810d0eae 0x1d1c39c800f0e96) (w 0xca014c003000e 0x297c35a402b81d6 0x1b4c03a8399175a 0x364020868d151e)) (q (w 0x1f8c018c4410182 0xac062806b0006 0x1b34000801f0052 0xfd4006401f818a) (w 0x1c0c2875d052a 0x72006c5990a82 0x5c00c80b7140e 0x71c2cc81650a82))) (q (q (w 0x5940e3800d1596 0x400f85991596 0x28c1f0811e801b 0x1bec08680d90572) (w 0x1d2c00a874f0eae 0x1c3a38739001e 0x5e00680030fc6 0x21c3b186710a9d)) (q (w 0x1afc23d81810046 0x17200cc7710ed6 0x45c082809b055a 0x7607b80450482) (w 0xc1c00fc16f058d 0x27c4ef801d0d3a 0x281c07b8023010e 0xa610081dd0302)))) (q (q (q (w 0x3242ff80870049 0x34060868d0032 0x9600b80030fc6 0x5bc47e8cb9060d) (w 0x9403582c70062 0x30434680190882 0x1f8c006800103ba 0x1b3a012c0170006)) (q (w 0x1a6c06485af0376 0xae06c8a3f0182 0x80422080290049 0x774060868d0032) (w 0xc3f1800d0002 0x1140a54025802e 0x942cb802b140e 0x774060868d0032))) (q (q (w 0x80400680030fc6 0x5bc14a4017802e 0x15040c283070eba 0x1d1c00786fb042a) (w 0x1bec22080a3000e 0x1d1c00780150e9e 0x400187e3000e 0xe72007c017001a)) (q (w 0x110401e82410126 0xd200ac59902ca 0xb45ed80570262 0x281c07b80230042) (w 0xac35f4025975a 0x5941008015004a 0x3c00680010b32 0x600b80030fc6))))))) (q (q (q (q (w 0x1140b5400d804e 0x2007c12702f2 0x10b2000c00d024a 0x3607b8123022a) (w 0xec41da81150275 0x16a006c599001a 0x840eb818b122e 0x281c0258a75000a)) (q (w 0xdbc0214005808a 0x3a408b8171071e 0x2c406a4015836e 0x5400c800b01f6) (w 0x28fc3fa8875116e 0x36406680cf151e 0x1c401180030fc6 0x3a400280c50402))) (q (q (w 0x40098181140e 0x277c00e400b800e 0x7fa00ac0230b2e 0x21d400a869d003e) (w 0x31400580cf0022 0x27c00284410402 0xc3f18a070046 0x400980e90036)) (q (w 0x35c01b4005800e 0x1c00980e90402 0x4c09280050002 0x10b2002c0070002) (w 0x32c03b838f07c2 0x39404f807101f6 0x16640db803f13a6 0x1406b818d001a)))) (q (q (q (w 0x407480070026 0x162001c0030fc6 0x157c09c83b1020a 0x16a005c5990aba) (w 0x8400581b1020a 0x2e06b803f13a6 0x460d8855507b1 0x60401781c102e9)) (q (w 0x6c001800b0022 0x1c009800d0b32 0x3c00080e9000a 0xe00080070026) (w 0xc0048201006d 0x400980e9000a 0xe05a8001800e 0x2002c20f0001))) (q (w 0x73c0004007829a 0x604780008013 0xd2002c0070009 0x140048bad038a) (w 0x18001000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h69 h79 h95 h97 h111 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2441588 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1471 u61 61),(R u112 Z2368 112),Z3620⟩,⟨(R u79 Z544 79),Z1777,(R u56 Z2664 56),Z3839⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,(R (R Z2938 u59 59) u61 61),Z3949⟩,⟨Z1265,Z2200,(R Z3226 u125 125),Z4093⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R u32 Z1516 32),(R u112 Z2478 112),Z3684⟩,⟨Z625,(R u98 Z1828 98),Z2730,Z3876⟩,⟨Z948,(R u112 Z2046 112),Z2977,Z4002⟩,⟨(R u82 Z1323 82),(R u112 Z2250 112),Z3324,Z4118⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1607 32),(R (R Z2537 u81 81) u97 97),Z3741⟩,⟨Z694,Z1880,Z2789,(R Z3904 u8 8)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),Z2102,Z3071,(R Z4031 u23 23)⟩,⟨Z1370,Z2278,Z3495,Z4147⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1736 98),(R Z2620 u59 59),Z3801⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1936 98),(R u127 Z2852 127),Z3926⟩,⟨Z1168,(R u98 Z2154 98),(R Z3122 u123 123),Z4053⟩,⟨(R u32 Z1407 32),Z2329,Z3574,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1495 u95 95) u125 125),Z2374,Z3639⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1794 u67 67) u97 97),Z2693,Z3849⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1997,Z2958,Z3954⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2219 u111 111) u123 123),(R u63 Z3244 63),Z4103⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1535,(R u112 (R Z2482 u111 111) 112),Z3706⟩,⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1838 98),Z2742,Z3881⟩,⟨(R (R Z964 u67 67) u81 81),Z2064,Z2991,Z4013⟩,⟨(R u82 Z1331 82),(R u112 Z2255 112),Z3331,Z4123⟩⟩,⟨⟨Z336,(R u32 (R u24 Z1617 24) 32),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z713,(R u69 Z1887 69),Z2806,(R Z3910 u8 8)⟩,⟨(R u69 Z1057 69),(R (R Z2116 u73 73) u97 97),(R (R Z3092 u59 59) u64 64),Z4036⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2299 u61 61),Z3501,Z4151⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1742 98),Z2633,Z3808⟩,⟨Z777,(R u98 Z1944 98),(R u56 Z2871 56),Z3932⟩,⟨(R (R Z1179 u88 88) u95 95),(R u98 Z2161 98),Z3195,Z4058⟩,⟨Z1429,Z2339,Z3591,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1500,(R u63 Z2399 63),Z3651⟩,⟨Z599,(R u34 Z1800 34),Z2710,Z3860⟩,⟨(R u82 Z910 82),(R Z2009 u111 111),(R Z2962 u123 123),Z3959⟩,⟨(R u18 Z1293 18),Z2226,(R u127 Z3250 127),Z4108⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R Z1547 u96 96),(R u112 (R Z2486 u111 111) 112),Z3721⟩,⟨(R u69 Z653 69),Z1850,(R Z2751 u125 125),Z3885⟩,⟨(R u82 Z999 82),Z2076,Z2997,(R Z4020 u23 23)⟩,⟨Z1344,(R u112 Z2261 112),Z3341,Z4128⟩⟩,⟨⟨(R u79 Z346 79),(R (R u32 Z1629 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨Z722,(R u69 Z1894 69),(R u63 Z2817 63),(R Z3915 u8 8)⟩,⟨(R u69 Z1065 69),(R u34 Z2125 34),Z3111,Z4042⟩,⟨Z1394,Z2309,Z3517,Z4156⟩⟩,⟨⟨Z512,Z1752,(R Z2642 u123 123),Z3827⟩,⟨(R u112 (R u79 Z807 79) 112),Z1955,(R (R u56 Z2880 56) u64 64),Z3937⟩,⟨Z1236,Z2177,(R (R Z3200 u61 61) u64 64),Z4063⟩,⟨(R Z1441 u96 96),(R u112 Z2356 112),Z3596,(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1507,(R u112 Z2474 112),Z3670⟩,⟨Z614,(R u34 Z1811 34),(R Z2724 u61 61),Z3868⟩,⟨Z917,(R u56 Z2017 56),Z2968,Z3985⟩,⟨(R u18 Z1303 18),Z2233,(R u127 (R u112 Z3296 112) 127),Z4113⟩⟩,⟨⟨Z287,(R Z1552 u96 96),Z2511,Z3735⟩,⟨(R u79 Z660 79),Z1866,(R u56 Z2756 56),(R Z3898 u8 8)⟩,⟨(R u82 Z1012 82),Z2088,Z3012,(R Z4026 u23 23)⟩,⟨(R Z1364 u59 59),(R u112 Z2268 112),Z3488,Z4141⟩⟩,⟨⟨Z401,(R u34 (R u1 Z1669 1) 34),Z2594,Z3789⟩,⟨(R u79 Z755 79),(R u34 Z1910 34),(R u127 Z2846 127),Z3920⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3117,Z4047⟩,⟨(R u32 Z1400 32),(R Z2324 u111 111),Z3553,Z4161⟩⟩,⟨⟨Z521,Z1765,Z2647,Z3832⟩,⟨Z814,Z1979,Z2922,(R Z3943 u23 23)⟩,⟨Z1256,(R Z2193 u59 59),Z3218,Z4083⟩,⟨Z1453,Z2361,Z3616,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1473 u61 61),(R u112 Z2369 112),Z3632⟩,⟨(R u79 Z545 79),Z1778,(R Z2671 u20 20),Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),Z1987,Z2946,Z3950⟩,⟨Z1268,Z2205,(R Z3227 u125 125),Z4097⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1532,(R u112 Z2479 112),Z3686⟩,⟨Z628,(R u98 Z1829 98),Z2732,Z3877⟩,⟨Z950,(R u112 Z2052 112),Z2978,Z4005⟩,⟨(R u82 Z1325 82),Z2252,Z3325,Z4119⟩⟩,⟨⟨(R u69 Z330 69),(R u32 (R u24 Z1608 24) 32),(R (R Z2538 u81 81) u97 97),Z3745⟩,⟨Z701,Z1881,(R Z2800 u120 120),(R Z3906 u8 8)⟩,⟨Z1051,(R (R Z2112 u73 73) u97 97),Z3085,(R Z4032 u23 23)⟩,⟨Z1375,Z2281,Z3496,Z4148⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1737 98),Z2623,Z3803⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1937 98),(R Z2855 u120 120),Z3928⟩,⟨(R (R Z1176 u88 88) u95 95),(R u98 Z2157 98),Z3123,Z4054⟩,⟨(R u32 Z1413 32),Z2335,Z3575,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1496 u95 95) u125 125),Z2380,Z3641⟩,⟨Z565,(R (R Z1795 u67 67) u97 97),(R Z2696 u120 120),Z3854⟩,⟨(R u82 Z906 82),(R Z2005 u111 111),(R (R Z2959 u123 123) u125 125),Z3955⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),(R u63 Z3245 63),Z4104⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1536,(R u112 (R Z2483 u111 111) 112),Z3716⟩,⟨(R u79 Z647 79),(R u98 Z1839 98),(R Z2747 u125 125),Z3882⟩,⟨(R (R Z966 u67 67) u81 81),Z2065,Z2992,Z4015⟩,⟨(R u82 Z1332 82),(R u112 Z2256 112),Z3333,Z4125⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R u32 Z1618 32),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z719,(R u69 Z1888 69),(R u63 (R u56 Z2808 56) 63),(R Z3911 u8 8)⟩,⟨Z1058,Z2117,(R (R Z3093 u59 59) u64 64),Z4038⟩,⟨(R Z1391 u123 123),(R Z2300 u61 61),Z3503,Z4152⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2636,Z3809⟩,⟨(R u32 Z789 32),(R u98 Z1948 98),(R u56 (R u24 Z2872 24) 56),Z3933⟩,⟨(R (R Z1180 u88 88) u95 95),(R u98 Z2163 98),Z3196,Z4059⟩,⟨Z1430,Z2348,Z3593,Z1430⟩⟩⟩,⟨⟨⟨Z184,(R u32 Z1501 32),(R (R Z2404 u15 15) u48 48),Z3661⟩,⟨Z600,(R u34 Z1801 34),Z2719,Z3861⟩,⟨(R u82 Z912 82),(R Z2010 u111 111),(R (R Z2964 u123 123) u125 125),Z3960⟩,⟨(R u18 Z1296 18),Z2227,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z4109⟩⟩,⟨⟨(R u69 Z244 69),(R Z1548 u96 96),(R u112 Z2487 112),Z3722⟩,⟨Z654,Z1852,(R Z2752 u125 125),Z3886⟩,⟨(R u82 Z1000 82),Z2077,Z2998,(R Z4022 u23 23)⟩,⟨Z1347,(R u112 Z2262 112),Z3445,Z4130⟩⟩,⟨⟨Z386,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z723,(R u69 Z1898 69),(R u63 Z2820 63),(R Z3916 u8 8)⟩,⟨(R u69 Z1069 69),(R u34 Z2128 34),Z3112,Z4043⟩,⟨(R u32 Z1395 32),Z2311,Z3521,Z4157⟩⟩,⟨⟨Z515,Z1754,(R Z2644 u123 123),Z3828⟩,⟨(R u79 Z808 79),Z1958,Z2912,Z3938⟩,⟨Z1239,Z2179,(R (R Z3201 u61 61) u64 64),Z4064⟩,⟨(R Z1442 u96 96),(R u112 Z2357 112),Z3613,(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1510,(R u112 Z2475 112),Z3680⟩,⟨Z616,(R u34 Z1813 34),(R Z2726 u61 61),Z3873⟩,⟨Z937,(R u112 Z2039 112),Z2969,Z3993⟩,⟨(R u18 Z1306 18),Z2239,Z3317,Z4114⟩⟩,⟨⟨Z288,(R u63 (R u32 Z1557 32) 63),Z2512,Z3737⟩,⟨(R u69 Z664 69),(R Z1874 u5 5),(R u56 Z2767 56),(R (R Z3900 u8 8) u23 23)⟩,⟨(R Z1021 u88 88),Z2091,Z3015,(R Z4027 u23 23)⟩,⟨(R Z1366 u59 59),Z2273,Z3489,Z4142⟩⟩,⟨⟨(R Z403 u88 88),(R u34 Z1719 34),(R Z2615 u59 59),Z3791⟩,⟨(R u79 Z761 79),(R u34 Z1916 34),(R u127 Z2847 127),(R Z3922 u23 23)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),(R Z3118 u123 123),Z4048⟩,⟨(R u32 Z1401 32),(R (R Z2325 u111 111) u125 125),Z3555,Z4165⟩⟩,⟨⟨Z522,Z1766,(R u56 Z2652 56),Z3833⟩,⟨(R u112 Z816 112),Z1982,(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨Z1259,(R Z2195 u59 59),Z3222,Z4087⟩,⟨Z1455,Z2363,Z3617,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1478,(R u112 Z2370 112),Z3633⟩,⟨Z548,Z1780,Z2681,Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),Z1990,Z2947,Z3951⟩,⟨Z1274,Z2211,(R Z3228 u125 125),Z4099⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1533,(R u112 Z2480 112),Z3697⟩,⟨Z637,(R u98 Z1836 98),Z2738,Z3879⟩,⟨Z952,(R u112 Z2055 112),Z2989,Z4007⟩,⟨(R u82 Z1328 82),Z2253,Z3327,Z4121⟩⟩,⟨⟨(R u79 Z334 79),(R u32 (R u24 Z1611 24) 32),(R (R Z2539 u81 81) u97 97),Z3752⟩,⟨Z704,(R u69 Z1882 69),(R Z2802 u120 120),(R Z3907 u8 8)⟩,⟨(R u69 Z1052 69),(R (R Z2114 u73 73) u97 97),Z3086,(R Z4033 u23 23)⟩,⟨Z1381,Z2283,Z3498,Z4149⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1739 98),Z2626,Z3805⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1942 98),(R u56 Z2860 56),Z3929⟩,⟨(R (R Z1177 u88 88) u95 95),(R u98 Z2158 98),Z3177,Z4055⟩,⟨Z1424,Z2336,Z3579,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3644⟩,⟨Z569,(R (R Z1796 u67 67) u97 97),(R Z2699 u120 120),Z3858⟩,⟨(R u82 Z907 82),(R Z2006 u111 111),(R (R Z2960 u123 123) u125 125),Z3956⟩,⟨Z1288,(R (R Z2222 u111 111) u123 123),(R u63 Z3246 63),Z4106⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1545,(R u112 (R Z2484 u111 111) 112),Z3718⟩,⟨(R u79 Z648 79),(R u98 Z1840 98),(R Z2748 u125 125),Z3883⟩,⟨(R (R Z967 u67 67) u81 81),Z2067,Z2994,(R Z4017 u23 23)⟩,⟨(R u82 Z1334 82),Z2257,Z3335,Z4126⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2560 18) 34),Z3769⟩,⟨Z720,Z1892,(R u63 (R u56 Z2811 56) 63),(R Z3912 u8 8)⟩,⟨(R u69 Z1063 69),(R u34 Z2119 34),(R (R Z3094 u59 59) u64 64),Z4039⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3505,Z4153⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1746,Z2639,Z3823⟩,⟨(R u79 Z804 79),(R u98 Z1949 98),(R u56 (R u24 Z2875 24) 56),Z3934⟩,⟨(R Z1181 u95 95),Z2170,(R (R Z3198 u61 61) u64 64),Z4060⟩,⟨Z1436,Z2349,Z3594,Z1436⟩⟩⟩,⟨⟨⟨Z185,(R u32 Z1503 32),(R u112 Z2472 112),Z3665⟩,⟨Z608,(R u34 Z1802 34),(R Z2721 u61 61),Z3864⟩,⟨(R u82 Z914 82),Z2011,Z2965,(R Z3981 u23 23)⟩,⟨(R u18 Z1297 18),Z2231,(R u127 Z3291 127),Z4111⟩⟩,⟨⟨(R u69 Z277 69),(R Z1549 u96 96),Z2488,Z3725⟩,⟨(R u79 (R u69 Z658 69) 79),Z1854,Z2753,(R Z3895 u8 8)⟩,⟨(R u82 Z1010 82),Z2083,Z3003,(R Z4023 u23 23)⟩,⟨Z1355,(R u112 Z2266 112),Z3449,Z4131⟩⟩,⟨⟨Z388,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨(R u79 Z751 79),Z1905,(R u63 Z2823 63),(R Z3917 u8 8)⟩,⟨(R Z1071 u81 81),(R u34 Z2131 34),Z3113,Z4044⟩,⟨Z1397,Z2320,Z3524,Z4159⟩⟩,⟨⟨Z516,Z1763,(R Z2645 u123 123),Z3829⟩,⟨(R u112 (R u79 Z810 79) 112),Z1959,Z2920,Z3939⟩,⟨Z1242,Z2183,Z3216,Z4079⟩,⟨(R Z1446 u96 96),(R u112 Z2358 112),Z3614,(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1512 32),(R u112 Z2476 112),Z3682⟩,⟨Z617,(R u98 Z1826 98),Z2727,Z3874⟩,⟨(R (R Z938 u20 20) u23 23),Z2041,Z2971,Z3995⟩,⟨(R u82 Z1316 82),Z2243,Z3318,Z4116⟩⟩,⟨⟨Z300,(R u63 (R u32 Z1560 32) 63),Z2513,Z3738⟩,⟨Z671,(R Z1875 u5 5),Z2787,(R Z3901 u8 8)⟩,⟨Z1023,Z2093,Z3016,(R Z4028 u23 23)⟩,⟨(R Z1367 u59 59),Z2276,Z3491,Z4143⟩⟩,⟨⟨(R Z404 u88 88),(R u34 (R Z1729 u2 2) 34),(R Z2616 u59 59),Z3792⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z1922 34),(R u127 Z2849 127),Z3923⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),(R Z3119 u123 123),Z4049⟩,⟨Z1404,(R (R Z2326 u111 111) u125 125),Z3559,Z4166⟩⟩,⟨⟨Z528,Z1768,(R u56 Z2653 56),Z3835⟩,⟨(R u112 Z818 112),Z1983,(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨Z1260,(R Z2196 u59 59),(R Z3224 u125 125),Z4088⟩,⟨(R Z1469 u61 61),Z2365,Z3618,(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1479,(R u112 Z2371 112),Z3635⟩,⟨(R u79 Z557 79),Z1789,Z2682,Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),Z1991,Z2948,Z3953⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3229,Z4101⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1534,(R u112 Z2481 112),Z3699⟩,⟨(R (R Z639 u5 5) u15 15),(R u98 Z1837 98),Z2739,Z3880⟩,⟨Z961,(R Z2060 u120 120),Z2990,Z4011⟩,⟨(R u82 Z1329 82),(R u112 Z2254 112),Z3328,Z4122⟩⟩,⟨⟨(R u79 Z335 79),(R u32 (R u24 Z1614 24) 32),Z2541,Z3756⟩,⟨Z707,Z1886,(R Z2805 u120 120),(R Z3908 u8 8)⟩,⟨Z1053,(R (R Z2115 u73 73) u97 97),Z3091,Z4034⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2297 u61 61),Z3500,Z4150⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1740 98),Z2632,Z3806⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1943 98),(R u56 (R u24 Z2863 24) 56),Z3930⟩,⟨(R Z1178 u88 88),(R u98 Z2160 98),Z3194,Z4057⟩,⟨Z1428,Z2337,Z3589,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3649⟩,⟨Z597,Z1799,Z2700,Z3859⟩,⟨(R u82 Z909 82),(R Z2008 u111 111),(R (R Z2961 u123 123) u125 125),Z3958⟩,⟨(R u18 Z1290 18),Z2223,(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64),Z4107⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1546,(R u112 (R Z2485 u111 111) 112),Z3719⟩,⟨(R u69 Z652 69),(R u98 Z1841 98),(R Z2750 u125 125),Z3884⟩,⟨(R u82 Z998 82),Z2070,Z2995,(R Z4018 u23 23)⟩,⟨Z1341,Z2258,Z3339,Z4127⟩⟩,⟨⟨(R u69 Z342 69),(R u32 (R u24 Z1623 24) 32),(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z721,(R u69 Z1893 69),(R u63 (R u56 Z2814 56) 63),(R Z3913 u8 8)⟩,⟨Z1064,(R u34 Z2122 34),(R (R Z3096 u59 59) u64 64),Z4040⟩,⟨(R (R Z1393 u95 95) u123 123),Z2307,Z3506,Z4155⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1751,(R Z2641 u123 123),Z3826⟩,⟨(R u79 Z805 79),(R u98 Z1950 98),(R u56 (R u24 Z2878 24) 56),Z3935⟩,⟨Z1235,Z2171,(R (R Z3199 u61 61) u64 64),Z4062⟩,⟨Z1440,(R Z2351 u48 48),Z3595,Z1440⟩⟩⟩,⟨⟨⟨Z187,(R u32 Z1504 32),(R u112 Z2473 112),Z3668⟩,⟨Z613,(R u34 Z1810 34),(R Z2722 u61 61),Z3866⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u56 Z2014 56),Z2966,Z3983⟩,⟨(R u18 Z1299 18),Z2232,(R u127 (R u112 Z3293 112) 127),Z4112⟩⟩,⟨⟨(R u69 Z282 69),(R Z1550 u96 96),Z2499,Z3733⟩,⟨(R u79 (R u69 Z659 69) 79),Z1860,(R u56 Z2755 56),(R Z3896 u8 8)⟩,⟨(R u82 Z1011 82),Z2086,Z3004,(R Z4024 u23 23)⟩,⟨(R Z1363 u59 59),(R u112 Z2267 112),Z3458,Z4132⟩⟩,⟨⟨(R Z400 u88 88),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨(R u79 Z752 79),(R u34 Z1906 34),(R u127 Z2843 127),Z3918⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3114,Z4045⟩,⟨Z1398,(R (R Z2323 u111 111) u125 125),Z3525,Z4160⟩⟩,⟨⟨Z520,Z1764,(R Z2646 u123 123),Z3830⟩,⟨(R u112 (R u79 Z812 79) 112),Z1963,Z2921,Z3941⟩,⟨Z1248,(R Z2191 u59 59),Z3217,Z4081⟩,⟨Z1447,(R u112 Z2359 112),Z3615,Z1447⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u32 Z1513 32),(R u112 Z2477 112),Z3683⟩,⟨Z618,(R u98 Z1827 98),Z2729,Z3875⟩,⟨(R (R Z940 u20 20) u23 23),(R u112 Z2042 112),Z2972,Z3997⟩,⟨(R u82 Z1319 82),(R Z2249 u48 48),Z3321,Z4117⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u63 Z1566 63),Z2525,Z3739⟩,⟨Z675,(R Z1877 u5 5),Z2788,(R Z3902 u8 8)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),Z2096,Z3017,(R Z4029 u23 23)⟩,⟨Z1369,Z2277,Z3493,Z4144⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1735 98),(R Z2619 u59 59),Z3800⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1932 98),(R u127 Z2850 127),Z3924⟩,⟨Z1167,(R u98 Z2152 98),(R Z3120 u123 123),Z4051⟩,⟨(R u32 Z1406 32),(R (R Z2328 u111 111) u125 125),Z3572,Z4167⟩⟩,⟨⟨Z532,Z1770,Z2655,Z3837⟩,⟨(R u112 Z821 112),Z1984,(R (R Z2935 u59 59) u61 61),Z3947⟩,⟨Z1262,Z2198,(R Z3225 u125 125),Z4091⟩,⟨(R Z1470 u61 61),(R u112 Z2367 112),Z3619,(R Z1470 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
