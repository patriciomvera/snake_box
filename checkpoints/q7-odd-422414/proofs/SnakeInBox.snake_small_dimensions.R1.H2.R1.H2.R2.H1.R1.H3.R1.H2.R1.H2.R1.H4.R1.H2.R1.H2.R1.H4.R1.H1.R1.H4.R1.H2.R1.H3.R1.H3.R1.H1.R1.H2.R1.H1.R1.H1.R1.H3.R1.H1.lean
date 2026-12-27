import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2084422 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138549069316126) (lf 155655) (lf 155655)) (lf 1482915) (lf 15906480331) (lf 1666395641519685682)) (node (node (lf 17043571204103) (lf 138550948364346) (lf 17043571204103) (lf 17043571204103)) (lf 26941189349391) (lf 1761367) (lf 3350935)) (node (node (lf 47830836371475) (lf 138555109113976) (lf 47830836371475) (lf 47830836371475)) (lf 101167352135846) (lf 68725718605901) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 1441187618913386528) (lf 7047274595) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 1335397) (lf 4765048839) (lf 4765048839)) (lf 819747502366670982) (lf 53331750412365) (lf 112434676557187076642734132)) (node (node (lf 82209907429036952849072140) (lf 16643981379) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879653521) (lf 1777753) (lf 3490077)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 123709890928797) (lf 3408225)) (node (lf 1288047087694594070) (lf 47834058006599) (lf 136904835915945) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 14630469678) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 63228026200147) (lf 1693419988130267224)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 136903762043081) (lf 3309875)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 1761439) (lf 3482023)) (node (lf 53328528793625) (lf 5973286921) (lf 1062978719843958954) (lf 10469359644))) (node (node (node (lf 10403045515) (lf 12214640694) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 1744981) (lf 1711436585662906428)) (node (node (lf 46731190542357) (lf 15435874405) (lf 46731190542357) (lf 46731190542357)) (lf 12416622741) (lf 1558296054712582170) (lf 3522881)) (node (lf 120407060603027) (lf 103916399599773) (lf 1013430876934635680) (lf 3539321)) (node (lf 123705863938201) (lf 99740291179273090748661770) (lf 876591) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 15906611405) (lf 134706483585203)) (node (node (lf 43433863553039) (lf 15033172032) (lf 43433863553039) (lf 43433863553039)) (lf 3288719375) (lf 1540279456911474710) (lf 3383707)) (node (lf 87421443301523) (lf 100617260679318) (lf 68725987057741) (lf 3408215)) (node (lf 121506840682651) (lf 680003) (lf 128108608643239) (lf 9664315408))) (node (node (node (lf 11208351879) (lf 16241279011) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 53331750363153) (lf 139104664576213)) (node (node (lf 114909770817673) (lf 15033172046) (lf 114909770817673) (lf 114909770817673)) (lf 92484965266054652776169490) (lf 66526963769431) (lf 3473695)) (node (lf 88520954929289) (lf 136901614182553) (lf 139103053717661) (lf 3539297)) (node (lf 10805829787) (lf 127008023060679) (lf 9150634525732254580904) (lf 117657945423896))) (node (node (node (lf 1138699) (lf 15435874350) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 5570453523) (lf 14630559834) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 123709622493337) (lf 3506487)) (node (lf 32437673631771) (lf 1548349) (lf 53332555735073) (lf 3473779)) (node (lf 35736342732817) (lf 15638012103) (lf 16980484331) (lf 10469531676))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 5973385237) (lf 139104664395965)) (node (node (lf 99516071190675) (lf 16242221170) (lf 99516071190675) (lf 99516071190675)) (lf 16443154581) (lf 121510733439179) (lf 3227973)) (node (lf 102815008776339) (lf 139100905906333) (lf 1053968771944571042) (lf 3391869)) (node (lf 1008894837821505680) (lf 119860459298954) (lf 15906709713) (lf 10603724830)))) (node (node (node (node (lf 89070240874630) (lf 1335363) (lf 89070240874630) (lf 89070240874630)) (lf 1368103) (lf 5436465227) (lf 133605831098546)) (node (node (lf 43432789794823) (lf 15704342592) (lf 43432789794823) (lf 43432789794823)) (lf 11142049619144025096206) (lf 119311441748167) (lf 3178773)) (node (lf 100615985504407) (lf 35737953558553) (lf 123709890978005) (lf 3359067)) (node (lf 6936696433977169445004) (lf 1679561) (lf 127558852591782) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 15101206729) (lf 139104933028021)) (node (node (lf 7674638247921714299016) (lf 15704342606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617462112403) (lf 66526963769429) (lf 3195173)) (node (lf 119307817394325) (lf 1531963) (lf 9298167940976811344028) (lf 3228009)) (node (lf 720663361889681550) (lf 126457260597382) (lf 7181262891) (lf 126454038577176))) (node (node (node (lf 2885804043) (lf 16912449582) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 133605361361107) (lf 136905573990584)) (node (node (lf 14161191059) (lf 133055537627226) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 136904298930329) (lf 3440955)) (node (lf 32437673615379) (lf 68723839311925) (lf 1585320401323032608) (lf 3342709)) (node (lf 53328528744465) (lf 14027399305) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 112710479093899) (lf 117660227125306) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 16443416787) (lf 139104597278908)) (node (node (lf 1237015) (lf 16913309820) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 14698504347) (lf 3162439)) (node (lf 120409073868939) (lf 1135011022429847708) (lf 860261) (lf 3539325)) (node (lf 811043) (lf 6241755211) (lf 15839592656) (lf 119857371365406)))) (node (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 100616656707719) (lf 5302214671) (lf 68727597867093)) (node (node (lf 86871083442310) (lf 639043) (lf 86871083442310) (lf 86871083442310)) (lf 35737416622097) (lf 14430134471) (lf 3522841)) (node (lf 100615985488019) (lf 66524816023593) (lf 139103053766861) (lf 3539291)) (node (lf 8117414155484147122316) (lf 1876173) (lf 16712016103) (lf 138548129792016))) (node (node (node (lf 40133852274697) (lf 524334) (lf 40133852274697) (lf 40133852274697)) (lf 15637749927) (lf 1008921229187940496) (lf 9150688575524852891828)) (node (node (lf 1543675923) (lf 119861129461846) (lf 1543675923) (lf 1543675923)) (lf 102816619585683) (lf 136903762043093) (lf 3326251)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 1843415) (lf 3244397)) (node (lf 35736342749213) (lf 5973352521) (lf 130307900137643) (lf 138548666662936))) (node (node (node (lf 9597722763) (lf 12214452278) (lf 9597722763) (lf 9597722763)) (lf 837764100167843978) (lf 981902380739747986) (lf 68727329366077)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 9150593986187708924056) (lf 3375425)) (node (lf 50031738740763) (lf 68723570810909) (lf 15101304993) (lf 3424633)) (node (lf 123705863954589) (lf 1663051) (lf 139104127393965) (lf 128653330300956))) (node (node (node (lf 918828892453707914) (lf 126456320278586) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 16443482325) (lf 3227907)) (node (node (lf 47830836387863) (lf 133056611369066) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 53332555817037) (lf 3162443)) (node (lf 8043618172539877081226) (lf 35738221944865) (lf 1908965) (lf 86871082516496)) (node (lf 1859747) (lf 5436448781) (lf 1990771) (lf 126454441230366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 376867) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 13758980237) (lf 1666395090623021106)) (node (node (lf 43431850270727) (lf 639040) (lf 43431850270727) (lf 43431850270727)) (lf 3288719403) (lf 48934106587159) (lf 3449251)) (node (lf 30238650327047) (lf 101167352135830) (lf 68725718605853) (lf 3277139)) (node (lf 85837127663781805736280076) (lf 1441187618644951072) (lf 7047274567) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 1035920284480454790) (lf 53331750412361) (lf 139104933028083)) (node (node (lf 82209907429036952849072136) (lf 16912449603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318323159184) (lf 53332287348821) (lf 3359007)) (node (lf 1253401) (lf 136901614297257) (lf 139103322218701) (lf 3440993)) (node (lf 1288047087694594062) (lf 47833655336967) (lf 16712016073) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 15033172014) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 8929043885775664726162) (lf 119311441666201) (lf 3359031)) (node (lf 1269787) (lf 103366643826842) (lf 123159933796510) (lf 3359091)) (node (lf 35736342749201) (lf 99135754527527676485877768) (lf 129207784521898) (lf 100066027552796))) (node (node (node (lf 11476787339) (lf 15369420854) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 6241820755) (lf 1711436585126035516)) (node (node (lf 10182981059645284720658) (lf 15436914790) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443187381) (lf 1558295504352788506) (lf 3547567)) (node (lf 102814874558603) (lf 139100906021037) (lf 1859683) (lf 3187075)) (node (lf 123705863938193) (lf 129207314784459) (lf 843855) (lf 10603577374)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 14832738445) (lf 134156727894226)) (node (node (lf 25840603750411) (lf 827456) (lf 25840603750411) (lf 25840603750411)) (lf 3154468903) (lf 1540279456911376406) (lf 3260681)) (node (lf 100615582834835) (lf 1515577) (lf 53332555702301) (lf 3424599)) (node (lf 121506572230805) (lf 811075) (lf 128108608413863) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 16241680498) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 15101206733) (lf 139104664576181)) (node (node (lf 114910844690577) (lf 827470) (lf 114910844690577) (lf 114910844690577)) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3490079)) (node (lf 101715631349911) (lf 833265998702641304) (lf 139103053652125) (lf 3162467)) (node (lf 10805829783) (lf 127007083520135) (lf 1925227) (lf 119856968712216))) (node (node (node (lf 1006739467) (lf 15704342574) (lf 1006739467) (lf 1006739467)) (lf 32438747504683) (lf 102158438002440724053245970) (lf 136905641238713)) (node (node (lf 10134659219) (lf 15369715802) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 136903762026649) (lf 3522871)) (node (lf 50029859676187) (lf 35738222026781) (lf 53332287299617) (lf 3506547)) (node (lf 53328528777233) (lf 13490512009) (lf 15906726093) (lf 10469621788))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 6241820693) (lf 139104127525053)) (node (node (lf 99516339658901) (lf 16643981413) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759956) (lf 121510733439131) (lf 3260741)) (node (lf 102815008776331) (lf 851282596235411612) (lf 1089997568963535010) (lf 3416479)) (node (lf 319523) (lf 128656552321162) (lf 15906709681) (lf 10603749406)))) (node (node (node (node (lf 1006706695) (lf 639011) (lf 1006706695) (lf 1006706695)) (lf 30239724199943) (lf 5436465223) (lf 2007157)) (node (node (lf 43433863667727) (lf 16241279040) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 119311441748119) (lf 3277077)) (node (lf 100615582834823) (lf 66524816023607) (lf 139103322218715) (lf 3391835)) (node (lf 8117288054694580748428) (lf 1745097) (lf 127008761233574) (lf 128652524994576))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 123709085524113) (lf 136905641074869)) (node (node (lf 7674638256168252850312) (lf 16241279054) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602945179827) (lf 66526963769417) (lf 3309861)) (node (lf 119307817394313) (lf 33539064487963) (lf 9298167940976811278492) (lf 3309929)) (node (lf 1318945) (lf 1646665) (lf 13355929156955920744490) (lf 128653061865496))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 133605361377491) (lf 136904768684216)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 4094074901) (lf 136903761928345) (lf 3506491)) (node (lf 50029859659795) (lf 35738221912093) (lf 1585320401054597152) (lf 3252619)) (node (lf 53330676293657) (lf 15638143177) (lf 16980484301) (lf 10469810204))) (node (node (node (lf 95118293082253) (lf 119859250413626) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 14832836821) (lf 139104060407996)) (node (node (lf 17044108140563) (lf 128658296356966) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3211591)) (node (lf 8043492070650799079562) (lf 1135011022027194524) (lf 893029) (lf 3383707)) (node (lf 1368227) (lf 7315497035) (lf 15839592624) (lf 123155906297886)))) (node (node (node (node (lf 2617368583) (lf 14630469667) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 5302181903) (lf 68727597867061)) (node (node (lf 86871016292486) (lf 14362001475) (lf 86871016292486) (lf 86871016292486)) (lf 35737416605713) (lf 14430134423) (lf 3244315)) (node (lf 118209782145171) (lf 66524816023577) (lf 121510733389981) (lf 3244381)) (node (lf 8117414157133615890572) (lf 1876181) (lf 15638257865) (lf 85772107743256))) (node (node (node (lf 9740205152083120300038) (lf 548910) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416589993) (lf 1728595) (lf 9298262528114529304756)) (node (node (lf 1812111379) (lf 123159664394326) (lf 1812111379) (lf 1812111379)) (lf 133603213631667) (lf 119311441764505) (lf 3522863)) (node (lf 7969822190145161576596) (lf 1414162721943142426) (lf 1843359) (lf 3309933)) (node (lf 53328528793629) (lf 7047094345) (lf 129758144512202) (lf 86871887822876))) (node (node (node (lf 10403029131) (lf 117659958689846) (lf 10403029131) (lf 10403029131)) (lf 1053936882281627786) (lf 1089988771796639890) (lf 68727329235005)) (node (node (lf 14161240211) (lf 128657893703776) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 1794139) (lf 3408193)) (node (lf 85232590957988797898440714) (lf 68723570745373) (lf 15101272273) (lf 3449251)) (node (lf 88521357598865) (lf 50033081294923) (lf 9298226494919463764140) (lf 133051376877596))) (node (node (node (lf 1171471) (lf 128655343566906) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 14832803989) (lf 3260675)) (node (node (lf 47830433718279) (lf 136355146301546) (lf 47830433718279) (lf 47830433718279)) (lf 101717107957911) (lf 68725987057755) (lf 3342667)) (node (lf 1286173) (lf 35737953509409) (lf 1941733) (lf 9663963152)) (node (lf 10773348927599370633250) (lf 6241755149) (lf 64329148424243) (lf 128653464518686))))) (node (node (node (node (node (lf 1138823) (lf 1335342) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 14832771277) (lf 134706483716307)) (node (node (lf 25840603766799) (lf 14362001472) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 48934106488855) (lf 3514795)) (node (lf 47830836371463) (lf 828762948696850582) (lf 68725987057749) (lf 3342675)) (node (lf 88521223397525) (lf 581699) (lf 6913024071) (lf 9664200720))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 53331750412305) (lf 136905641320661)) (node (node (lf 97316511015053) (lf 14362001486) (lf 97316511015053) (lf 97316511015053)) (lf 1466419) (lf 66526426882133) (lf 3408159)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 123709890863261) (lf 3490145)) (node (lf 1288047087694561294) (lf 47834057990151) (lf 16712016041) (lf 10201071640))) (node (node (node (lf 110512261243017) (lf 827438) (lf 110512261243017) (lf 110512261243017)) (lf 15637749897) (lf 50033618214931) (lf 1693419988130136120)) (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 136903762043033) (lf 3408183)) (node (lf 17044376608787) (lf 103366643761306) (lf 1843297) (lf 3391859)) (node (lf 53330676293663) (lf 14027399367) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 4094009357) (lf 7852433491) (lf 139104664527069)) (node (node (lf 10182981059645553156114) (lf 15705350250) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058197) (lf 14832853203) (lf 3178821)) (node (lf 120407060603019) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 123705863905425) (lf 129206375243915) (lf 843823) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 524323) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 15906480269) (lf 134156727894194)) (node (node (lf 43432789794827) (lf 1876032) (lf 43432789794827) (lf 43432789794827)) (lf 3154468879) (lf 1540278906820018198) (lf 3457297)) (node (lf 118207768879251) (lf 35737953558581) (lf 68725987057693) (lf 3490135)) (node (lf 121508719763613) (lf 630857) (lf 127558852821190) (lf 119856431841296))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 123709085556881) (lf 134706483601589)) (node (node (lf 6493974569610265067656) (lf 1876046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3522847)) (node (lf 119307817394327) (lf 1116994424628740264) (lf 9298167940976811344076) (lf 3309923)) (node (lf 10671579287) (lf 127008023044231) (lf 7315742819) (lf 123155503644696))) (node (node (node (lf 1812045835) (lf 16241279022) (lf 1812045835) (lf 1812045835)) (lf 58827831894059) (lf 102158438020455122562727954) (lf 136905574121688)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 3557187605) (lf 136904298930377) (lf 3359035)) (node (lf 50029725442067) (lf 68723839311931) (lf 1585320401323098192) (lf 3539315)) (node (lf 53330676293661) (lf 14564335817) (lf 15906726061) (lf 117658213859356))) (node (node (node (lf 7453250302387237781643) (lf 12482773050) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234445) (lf 14564368595) (lf 139104597410012)) (node (node (lf 117108525703317) (lf 16644874360) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 14698569931) (lf 3293509)) (node (lf 120409073901723) (lf 1135011022429913260) (lf 1089999767986790562) (lf 3441021)) (node (lf 352291) (lf 1679437) (lf 15906513073) (lf 10603839518)))) (node (node (node (node (lf 2617319431) (lf 1335374) (lf 2617319431) (lf 2617319431)) (lf 56628540203047) (lf 5436465167) (lf 68727597867123)) (node (node (lf 87420906365067) (lf 16643981376) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622125) (lf 14564384967) (lf 3424537)) (node (lf 118207768879239) (lf 66524279136281) (lf 139103053766869) (lf 3440987)) (node (lf 8117414157133615939732) (lf 1876169) (lf 1908841) (lf 133050571571216))) (node (node (node (lf 1122313) (lf 12214255662) (lf 1122313) (lf 1122313)) (lf 12416524455) (lf 14027399313) (lf 139104664330421)) (node (node (lf 7674638256168252833928) (lf 16643981390) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816485367955) (lf 66526963769369) (lf 3326245)) (node (lf 119309428072601) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3342697)) (node (lf 18144022470681) (lf 5436416071) (lf 130307900334283) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 12214337590) (lf 5033385995) (lf 5033385995)) (lf 129204227498123) (lf 133605092909203) (lf 1121530463204868280)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (lf 7852171285) (lf 9150593986187843240136) (lf 3522875)) (node (lf 32437673615371) (lf 68723839311917) (lf 15101305049) (lf 3375481)) (node (lf 53330676293649) (lf 14564270217) (lf 16980484269) (lf 15369207836))) (node (node (node (lf 112710479126669) (lf 123157785346106) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 16443449557) (lf 3162371)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 1396146674501730326) (lf 1810525) (lf 3342663)) (node (lf 8043618172539944263826) (lf 35738222010417) (lf 958565) (lf 83572547584016)) (node (lf 1400995) (lf 6241787981) (lf 15839396016) (lf 10604027934)))) (node (node (node (node (lf 4764852231) (lf 14631067738) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 12322785372643846045710) (lf 112434528969722038816768052)) (node (node (lf 44533509398543) (lf 14630469699) (lf 44533509398543) (lf 44533509398543)) (lf 35737416572945) (lf 14430036119) (lf 3326235)) (node (lf 118209782145159) (lf 101717107974297) (lf 139103053766813) (lf 3318163)) (node (lf 1302559) (lf 125358554317000) (lf 15638257833) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 639022) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 50033618231379) (lf 9298276040562678857908)) (node (node (lf 5570207763) (lf 14362124374) (lf 5570207763) (lf 5570207763)) (lf 133602945163411) (lf 136904298930391) (lf 3162419)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 1794263) (lf 3342701)) (node (lf 18144022437905) (lf 5436416009) (lf 129758144512170) (lf 10469269532))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 1089990970819895442) (lf 1711436585663037532)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 1558296054712647754) (lf 3440961)) (node (lf 102815008792731) (lf 103916399665309) (lf 15101272225) (lf 3473785)) (node (lf 123705863954585) (lf 58829979639883) (lf 876647) (lf 136349911810076))) (node (node (node (lf 17043571204107) (lf 133053390143546) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 16443416725) (lf 3293443)) (node (node (lf 47832447000599) (lf 138554169589866) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 53332555816989) (lf 3359055)) (node (lf 51129237069845) (lf 1441187618913452080) (lf 2007269) (lf 10939924496)) (node (lf 1384611) (lf 14027432139) (lf 1666395641519816786) (lf 133051511095326))))) (node (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 1876137) (lf 15906513101) (lf 134706483716275)) (node (node (lf 43432789811215) (lf 14630469696) (lf 43432789811215) (lf 43432789811215)) (lf 3288719399) (lf 1540279456911474758) (lf 3547567)) (node (lf 47832447049751) (lf 101167352037526) (lf 53332555767837) (lf 3359063)) (node (lf 103914654638235) (lf 614467) (lf 6912794663) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 53331750395921) (lf 136905641320629)) (node (node (lf 97317584773257) (lf 14630469710) (lf 97317584773257) (lf 97317584773257)) (lf 63225878470707) (lf 53332287348809) (lf 3440927)) (node (lf 84628054252200188107210760) (lf 136901614280857) (lf 139103322218653) (lf 3514795)) (node (lf 1288046537603203086) (lf 98531217785703672605851654) (lf 136904835670185) (lf 10201186328))) (node (node (node (lf 900812294115631238) (lf 1876014) (lf 900812294115631238) (lf 900812294115631238)) (lf 8560118009301034123400) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 5570256915) (lf 123159932829786) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 136904298930389) (lf 3424567)) (node (lf 17044376608779) (lf 102816283967642) (lf 53332555800609) (lf 3424627)) (node (lf 35736342732825) (lf 14564270279) (lf 13429720636300764741676) (lf 10469507100))) (node (node (node (lf 11476885643) (lf 128655075131446) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 5704933397) (lf 139104664527037)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 14832853147) (lf 3195205)) (node (lf 120409073885339) (lf 139100905971869) (lf 133606435250403) (lf 3375485)) (node (lf 1008894837821505688) (lf 129207314768011) (lf 647215) (lf 102265185058846)))) (node (node (node (node (lf 1335443) (lf 1335360) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 8707854109071898132620) (lf 134156727763122)) (node (node (lf 25840603750407) (lf 15435874368) (lf 25840603750407) (lf 25840603750407)) (lf 3154436111) (lf 14564384979) (lf 3522833)) (node (lf 87421443301511) (lf 35737953558569) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 127558852821158) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (lf 3825541129) (lf 14027432081) (lf 139104933028053)) (node (node (lf 7674566190327676371080) (lf 15435874382) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816619602099) (lf 66526426882073) (lf 3178789)) (node (lf 101715631349909) (lf 1116994424494424216) (lf 8265136760400524181660) (lf 3211625)) (node (lf 10671579279) (lf 117661167575174) (lf 7315742795) (lf 15369175064))) (node (node (node (lf 1812062219) (lf 16643981358) (lf 1812062219) (lf 1812062219)) (lf 90068884478223274941366282) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 123709622395033) (lf 3391803)) (node (lf 50031738724379) (lf 35738221977629) (lf 1585320401323098144) (lf 3309941)) (node (lf 35736342700049) (lf 15638077641) (lf 139104127639757) (lf 119857237147676))) (node (node (node (lf 24740957921293) (lf 12482887738) (lf 24740957921293) (lf 24740957921293)) (lf 15906218155) (lf 14832804051) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 16912449637) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796951) (lf 14698569883) (lf 3342661)) (node (lf 120409073868947) (lf 1135011022429913244) (lf 827491) (lf 3506557)) (node (lf 417827) (lf 5436448843) (lf 15638077617) (lf 117658348077086)))) (node (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 88859811084653856798556166) (lf 5302214727) (lf 68727329415253)) (node (node (lf 86871083442314) (lf 16912449600) (lf 86871083442314) (lf 86871083442314)) (lf 35737416622121) (lf 14564384919) (lf 3490073)) (node (lf 118209782161559) (lf 66524816023605) (lf 121510733455517) (lf 3490139)) (node (lf 8117414157133615939724) (lf 1745101) (lf 13282128667113555558440) (lf 136349106503696))) (node (node (node (lf 13745036271623) (lf 12482723886) (lf 13745036271623) (lf 13745036271623)) (lf 11342766217) (lf 15101206673) (lf 9298276040563618513076)) (node (node (lf 1204243) (lf 16912449614) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 123709622509781) (lf 3309863)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 1843419) (lf 3359083)) (node (lf 18144022470673) (lf 4899528713) (lf 130307900334251) (lf 136349643374616))) (node (node (node (lf 5033517067) (lf 12214362166) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 133605361344659) (lf 2072701)) (node (node (lf 14161207443) (lf 15369764960) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 8265118743802991411352) (lf 3350935)) (node (lf 50029859659787) (lf 68723839311901) (lf 15101305041) (lf 3408249)) (node (lf 88521357631641) (lf 15638012041) (lf 15906480301) (lf 126454307012636))) (node (node (node (lf 918828891648401546) (lf 15369453626) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 14564368533) (lf 3187075)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 53332555817045) (lf 3457353)) (node (lf 8043618172539944263818) (lf 35738222010401) (lf 1876195) (lf 85771570872336)) (node (lf 1466531) (lf 7315529805) (lf 15570960560) (lf 15369224222)))) (node (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 1712209) (lf 112434676543674628493180980)) (node (node (lf 44533509398537) (lf 16241279043) (lf 44533509398537) (lf 44533509398537)) (lf 11879686289) (lf 972895731106496662) (lf 3391773)) (node (lf 7895918115861830975622) (lf 136901614297269) (lf 139103322218709) (lf 3375457)) (node (lf 10551681742394114621454) (lf 1630279) (lf 136904835915977) (lf 10200924184))) (node (node (node (lf 110511187370119) (lf 14362001454) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 63227757764691) (lf 2039929)) (node (node (lf 1812127763) (lf 15369683030) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 123709622509721) (lf 3277107)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 1794207) (lf 3285391)) (node (lf 35736342749209) (lf 7047159881) (lf 129758144315562) (lf 10940022812))) (node (node (node (lf 13624254603) (lf 123157516910646) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 1089990970954113170) (lf 1711436585663037500)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 12685090997) (lf 1558296054712647706) (lf 3506497)) (node (lf 102814874558611) (lf 139100906021045) (lf 15101206689) (lf 3506553)) (node (lf 88521223381137) (lf 50033081278475) (lf 876623) (lf 138548935098396))) (node (node (node (lf 43431850270731) (lf 136351925076026) (lf 43431850270731) (lf 43431850270731)) (lf 26941189349415) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 30238650327059) (lf 136355683172466) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 68725718605909) (lf 3457359)) (node (lf 51131384569883) (lf 1441187618913452064) (lf 1892455) (lf 9664053264)) (node (lf 1417379) (lf 14832738507) (lf 1666395641519816754) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a481c3cd0739 0x241636c86a38ee6 0x5640d049078702 0x1b8634386e09213) (w 0x1a1436f490b8706 0xd0a486c6ab0706 0x1d6c3ac490f8286 0x190c489c6dd1223)) (q (w 0xf3426c49158706 0x24662b3858c922f 0x1c8a48dc4c30739 0x247e3ac891d8eb6) (w 0x154a490c6450aa6 0x1a8c38f4923838a 0x249e3b98754924b 0x1b32494c7730e3d))) (q (q (w 0x24ae38f86cd8ee6 0x1c74359492d8672 0x24be1c781fb0dda 0x1b0a498c1d50aa5) (w 0xc2c1814927924e 0x24d61fe89029267 0x1ab249bc91f0c89 0xd2c3e746ad8d0e)) (q (w 0x5640d1493986fe 0x1f3249ec1c51277 0x22e43d484fd03ae 0x154c2a884a9096a) (w 0xafc008493f8366 0x1d8c35e42bf83ee 0x7ec15586af0d7b 0x25061a6837c8557)))) (q (q (q (w 0x243a4a1c2e30c79 0xb5c160490f8692 0x251e36686d8928b 0x17242f84949866a) (w 0x253626286529297 0x6924a7c6230c1d 0x1c824a8c381120a 0x19324a9c7690ed6)) (q (w 0x1c9c39249558b46 0x15444acc6df12af 0x1bfe3a086fe92b7 0xbd4363c6830d8d) (w 0x257e492855092bb 0x1dac36d419f833e 0x258e1c089618ed2 0x25960b081650021))) (q (q (w 0x1c7c4b3c7730e21 0x1b3e3b586ce92d3 0x2596405896510e5 0x58c40ec81d0021) (w 0x25964b2816702be 0xe024b5c9670ecd 0x20cc008496d92b6 0x203e407801092df)) (q (w 0x4240fc81f0021 0x147c1ce480b9016 0x12ec48d49718a46 0x25ce4ac83809237) (w 0x5d60bb800b02e9 0x19120bbc7730d85 0x1b841c049759226 0x25e60bb86d892ef))))) (q (q (q (q (w 0x25ee2bd857d0cd9 0x1a9c4bec75b0e15 0x1c1a4c0c48b12ff 0x260e3aa87078ee6) (w 0x424c2c6c70d4d 0x1a1c35d48099012 0x216c18988c28d77 0x14641ce4987910a)) (q (w 0x216c25488689313 0x1c1c38f498b90be 0x263e3b58768931b 0x2372355c6850d55) (w 0x264642f88890626 0x1a1634287250aa1 0x1c9645f8819041d 0x19ba40cc6e5071d))) (q (q (w 0x83a4c9c57b0afa 0x165a419c8f11066 0x1a0435a49958bca 0x188c328468183f6) (w 0x265e2be860c8d6b 0x26661a180670681 0x5b40b581691039 0x1b1636786c482db)) (q (w 0x16f24cdc6230c19 0x1dcc37e499d8ace 0x267e3b587128dfb 0x137a4d0c59911ed) (w 0x188c32649a38886 0x269e2e985f4934b 0x20fc4d4c9810349 0x177c42549ab8fc6)))) (q (q (q (w 0x1fb24d7c83d135b 0x1fea4d8c7f90bc6 0x1f7a4d9c7ed0bbe 0x21f24dac34d0696) (w 0x21424dbc7db0696 0x220a4dcc7c106ae 0x26f641c89bb8bce 0x424dfc90d0349)) (q (w 0x62c07749c1900a 0x223a0c5c0cd08f6 0x23024e1c8830bc6 0x42460c8a50bc6) (w 0xb6c0774815902a 0x1f440a588c685b7 0x15dc2be860a938b 0x88e0f98222938f))) (q (q (w 0x17d42f983cf0b51 0x15e42be864e9393 0x42c15c83029397 0xf341e985f6939b) (w 0x1a42df856c939f 0x20fc254884e93a3 0x210c2f088da93a7 0x237c28188c693ab)) (q (w 0x9e42df49d78fa2 0x1dcc39b49d984d6 0x276e14c83828e6f 0x1d0a3a3c75b0e8d) (w 0x17142f949dd8ee6 0x80c104832c93bf 0x278e11d82a293c3 0x2796330896106fd)))))) (q (q (q (q (q (w 0x1d6433086830ed9 0x279e2bd85da8d07 0x27a616b82df0685 0x19d24f5c6d906fd) (w 0xc35789ed8ec6 0x18543ff49ef83f6 0x27ce1a4834293e3 0x1d523a2c76b0e89)) (q (w 0xa4c2fa49f593ba 0x1a243a185fe93ef 0x27c44004743854a 0x19dc33a800293e3) (w 0x1a2436182f28ceb 0xbd449386468cef 0xc4418987b68d13 0x251e4a38338924f))) (q (q (w 0x93643f824d109d 0x27e641a83131071 0x1982343c6870da9 0x249c44146d58c2a) (w 0x7e42bb856a93f7 0x27f636687668ad7 0x170a4ffc50d0cb9 0x170a500c06700d2)) (q (w 0xe0a501c06300ca 0x17242de4a058626 0x184c1a48670940f 0x282e2e4866c9413) (w 0x18e24c4c5151311 0x25e41794a0d88ea 0x184c3384a0f86fe 0x1b1419a4a1189ea)))) (q (q (q (w 0x19cc173866c8d8b 0x285615383369427 0x17c250bc47108b5 0x11e43394a198b36) (w 0x1b943b187009437 0x1be63b186f88e03 0x225250ec615116d 0x11cc1ce4a1f862a)) (q (w 0x17d411f85a89443 0x9c41b545a98be2 0x2896266839c9447 0x1802513c203065d) (w 0x28a630a864513ea 0x18ea515c46f0739 0x28b6326865305c6 0x1854517c4af0c89))) (q (q (w 0x28ce30986429463 0x28d618182350445 0xe3c00189ed0dc9 0x7f60fe80108dcb) (w 0x28b24f6c4310739 0xc2251bc64d0afa 0xaec1a34a398576 0x28f61a486729477)) (q (w 0xdca51fc4750cd9 0x15a2334c66905ce 0xf1c1d745698aee 0x290e4b9854e9483) (w 0x14c629883970a65 0xb7c1298235041d 0xd0c1a383030612 0x11e430545338576))))) (q (q (q (q (w 0x169c260864c948b 0x19341218650948f 0x101420580b09493 0x2936492854e9497) (w 0x1842527c0f90341 0xac41814a518576 0x294e3b586a48563 0x29561ed83df0dc9)) (q (w 0x295e1e783c50b21 0x69252cc2790cd9 0xdfa52dc2f3130a 0x182431c4a5d86ae) (w 0x25d41bf4a5f85ba 0x176e20485da92eb 0x154a530c5990bed 0x1c4a531c48b131a))) (q (q (w 0x1384484871394a6 0x10f43724a5382b2 0x13241ce4445888a 0x16542fb4a65899e) (w 0xe0c323829314cf 0x2892535c31b14d3 0x10ac4f64a25898e 0xf740a584e093db)) (q (w 0x17c413a85da94db 0xb9c1a045db8bee 0x24942a94a6f85ba 0x682539c1a314e3) (w 0x12ac4c04a758292 0x138253bca4f01f2 0x1c9c3a54a7989f6 0x1bea53dc7170bfa)))) (q (q (q (w 0xc1f0867f0dae 0x29f615d860c8df7 0x29fe11082330bed 0x83c32985d10c79) (w 0xb7453f821b05f2 0x11642c7860b0c22 0x29041c983c9078a 0x29fe2b385bd075e)) (q (w 0x18b4540c5cd041d 0x18341598a809507 0x166c11c839d1506 0x16342c982390442) (w 0x2a062b38847100a 0x20e44fc81b306fd 0x14cc1a281930692 0x5640a588370f82))) (q (q (w 0x1dcc36d871114f2 0x19743b487670ed6 0x11e4427885109f6 0x184c312862908fa) (w 0x1f8c3058843073a 0x126429c83a9093a 0x21045408a7f0a82 0xf9402f80690b8a)) (q (w 0x170c2de83d907ce 0x2c2b38847100a 0x95c31682c08a67 0x159c299860b0c22) (w 0x20e23b4c00b100a 0x76c0d84a7f838a 0xd0c41b4095812a 0x2a162f188489503))))))) (q (q (q (q (q (q (w 0x20f24c2c98505e5 0x20e2543c8490bc6 0x24742a74a89839a 0x161c17b470b8e16) (w 0x12244bf81a4923b 0x2a3653881a09517 0x26040d04a8f94fe 0x1da45434981820e)) (q (w 0x2a462ce858e8ed3 0x18b41078a938436 0x159c299860b04aa 0x1da45438847100a) (w 0x1da607c8a8c8a67 0x96254ac567150d 0x18442e182bf04de 0x2a661d8849e952f))) (q (q (w 0x20142998a95152d 0x164c11c8a82952b 0x2a1c29e83af0b1a 0x2a542da860b07d2) (w 0xe5c42388050a66 0x2a561b287c08a67 0x2a5e27d84fd10a2 0xc1a54dc1d31071)) (q (w 0x1f8a54ec2190642 0xe3a54fc54114fe 0x4ec3cf46ef8dde 0x83c10e8a909543) (w 0x8741018a82843b 0x2a1c2b3860b0c5a 0x14ce42388050a66 0x1b0a541c1170f3d)))) (q (q (q (w 0x1b0e179854f1252 0x1972494c9610cc5 0xd3441c495392a6 0x1c36393870c92c3) (w 0x2972548c257057d 0x1b2a551c7290dc2 0x2a9617b86cb8dc6 0x24962a889250345)) (q (w 0xc04181802d0445 0x2aa62e5839c954f 0x1f02299c8470a66 0x41c0d04aab832a) (w 0x1bb438e874e955b 0x194a30fc38f0c3e 0x2abe2d0858f046a 0x1832558c2590b85))) (q (q (w 0xeba559c6270566 0xe3a55ac3e9000a 0xc41d746e98dd2 0x2ae62c68ab78b1e) (w 0x16643264abb8b2a 0x2ac61f48ab0957b 0x141d782210b25 0x83c15982b71562)) (q (w 0x18342b38ab90b3a 0xe74228844f08e2 0x211c40285cd0b96 0x14ce54385670a66) (w 0x2aae1a481431555 0x1dfa558c6230cd9 0x26e441c4abf83aa 0xacc3074ac18cc2))))) (q (q (q (q (w 0x184c32e4ac38c4e 0x2b1e0ac84e0958b 0x2b26245898d0a99 0x18f2376c6ed071d) (w 0x2b2e305861105ba 0x1534566c91f0c81 0x19cc33784f50c26 0x2b4621785f4959f)) (q (w 0x5640a58a95106d 0x2b4e13485f4952b 0x1c5a380c701071d 0x41c17947178e4e) (w 0x2b5e28a866c95ab 0x153a495c92b066d 0x1ac1f44aa39546 0x2a0a56cc5bd0b76))) (q (q (w 0x2a0e41c89f90636 0x191c56dc91306fd 0x18a428f866c95bb 0x2b86336885095bf) (w 0x2b72571c4f509f6 0x2b7641c89f9039a 0x2b9619e826b04b1 0xe5c035853707d1)) (q (w 0x2ba62cc8ab895cf 0xffc3398acb0a72 0x2b944238ae7073a 0x159c30885bb00d6) (w 0x20142998a87133a 0x274c2ca864095cf 0x154a575c84f1572 0x1c8c53f85f5083e)))) (q (q (q (w 0x1d64107875b04d2 0x274c57587e30b3a 0xfa429e853f1572 0x201403582dd108e) (w 0x184c42183970c4a 0x16ec4ce86110c16 0x2b9c54385330ace 0xcd44fe86608eb3)) (q (w 0x94c41b8839069a 0x211c40285a1041e 0xb7415286130492 0x2abc15e822093fb) (w 0x2ae401884950022 0x13ec4fe858d0b1e 0x182c33988511596 0x2674308806b15ca))) (q (q (w 0xffc5738843100a 0x1d641ce83e31082 0x14cc2b385bb108e 0x16642f84759950e) (w 0x27f618d8974900b 0x1c443b987671581 0x1f040a5871189be 0x21c0d1477390a2)) (q (w 0xc0c01683009583 0x2b9e03483e895cb 0xb6a576c0870efd 0x7e42b440cf819e) (w 0xb160fb82c485b7 0x18e2110c1f30441 0x15f431d45698afa 0x15b60fc856c8c73)))))) (q (q (q (q (q (w 0x962161c1f70585 0x7d412d425983ea 0x18de2be863684b7 0x250a160c1f70581) (w 0x15f431e463b8afa 0x250e0fb89448c7b 0x297a4a2c57d1419 0x7b41274a0d8afa)) (q (w 0x93e2b8859683db 0x18821f0c38707c1 0x15d430e45978aea 0xab60f782ac8c3b) (w 0x171a154c1ef0551 0xe2422645c78ae6 0x112e1c4844a889b 0xe9a10bc1eb042d))) (q (q (w 0x7c42b243a7870a 0x15962b8899483e3 0xaaa310c1131539 0xe1c37d42ab83de) (w 0x26560fc89d08df7 0x11124e8c38714a9 0x2410e44458712 0x19f633e8002843b)) (q (w 0xa33fc67f0005 0x19ec00146798cf2 0x19ee35781fa8007 0x7ea357c6b103f5) (w 0x1b9c1c741fb8d66 0xe3e375838e8d63 0x1a7a1e1c6f70785 0x1d6c34a469f8ed6)))) (q (q (q (w 0x1a363a0868c8d2b 0x1a5a1e1c7410785 0x1c9c35046978e4e 0x1a3e371868e8d43) (w 0x1caa34cc6e30d31 0x1d8c37846b38ec6 0x1abe3b286ae8dc7 0x1cc2358c7650d61)) (q (w 0x1d4c33c46e78ea6 0x1ba63a986e88cf3 0xa345c73f0d15 0x1cfc1c740038e7e) (w 0x19f638e867c871f 0x1a72375c71d0dd9 0x1b5c35c469d8dae 0x19fe36b867e8d73))) (q (q (w 0x420f9c1f30021 0x7e400842018402 0x7d60fa801083f3 0x420fbc1f70021) (w 0x204400841ff83fe 0x1bb641080108daf 0x42378c7e10021 0x20ac00846f7904a)) (q (w 0x1c9e3df80108e3b 0x42395c82f0021 0x1df40084731904e 0x26004820e8023) (w 0x83a006c00d041d 0xe2c0f8400f801e 0x15dc2b641f18ade 0xe2e2388a0c841f))))) (q (q (q (q (w 0x29da2b6c0671329 0x15ec10e473f8382 0x7dc1d68458843b 0x9ac007474181ba) (w 0x192c31d82e30ce6 0x164c11c82210606 0x35c06e83af0c1a 0xe5c1ff8459000e)) (q (w 0x14e429b8ab907d2 0x159c4ce85bb00d6 0x211c2998759150e 0x1d6e17d89428ea7) (w 0x1d8e006800903ed 0x17d23b2c34b06fd 0x19c12d476b8812 0x1efe13583728efb))) (q (q (w 0xd1c1a1826b04b5 0x204638981a28fc3 0x208632289830911 0x209635389110c8d) (w 0x2912413c5d30b51 0x11c4308482b88de 0x68c3f1482f8c1a 0x17dc13a89e6932b)) (q (w 0x1d4c4d74a0d8be2 0x414080867e8ea7 0xd543404a45834a 0x1116082844494ab) (w 0xe0252fc6251579 0x158c55d4a779252 0x2aee06b8458953b 0x194c577c27513c5)))) (q (q (q (w 0x2bc62cc8a610be2 0xe02579c0dd08b1 0x244c3234af58526 0x17c414985950706) (w 0x244e04af78bea 0x183a57cc00d001e 0x2bf61528afb8876 0x2bfe32785890601)) (q (w 0x24ca2edc5990bb5 0xa4c53b4933854a 0x16642f885f70b8a 0xd340b3883694ef) (w 0x2c0652e837f0f82 0x297a581c6130c15 0x263c3304a5f898e 0x2c1e22489d0960b))) (q (q (w 0x1972584c4df09c2 0x171456c4b0b8b8a 0x1d9c2fe865d0ac6 0x137c38a89670e8e) (w 0x2c1658286a4961b 0x26b2410c0fd1041 0x1f8c221814b161a 0x14e429d883f107a)) (q (w 0x214427a884f0c2a 0x210429087c10a3e 0x2134423839d0a22 0x2af454345118ea6) (w 0x211c1ce847908e6 0x1c4c26f45118a22 0x2c362e285f4950f 0x19c43e0847d0329)))))))) (q (q (q (q (q (q (q (w 0x2c3e0a18a950296 0xd5c4b1c9630cc1 0x724588c6150a06 0x2a0c18d8aa09627) (w 0x1222541c8390616 0xc544104aa181fa 0x1a0e34186449043 0x54c1d285010dc9)) (q (w 0x69c246866102ae 0x1d1c356870d0eda 0xe96221874d0e96 0x140656c85e91571) (w 0x121408089d10839 0x1d241d286ff020a 0x212c28085630bfa 0x18542f185df1092))) (q (q (w 0x1184401883b108a 0x107c26d8847073a 0x21c3a9884d0886 0x12b441e84370efe) (w 0x184c2fe43a5907e 0x1724280866d0ac6 0x1a94424884b0e8a 0x12160d185e30bbe)) (q (w 0x12bc07c81bd1515 0x11fc1048636837b 0x57c0b1845f00ee 0x3b441b81950336) (w 0xe941a489b9069a 0x6f43cf84db0cae 0x20f40438847073a 0x158421b877f0886)))) (q (q (q (w 0x14e441f853b0fc6 0x20e43a9884d0a22 0x2c3c24243a5909e 0x20f426d8847073a) (w 0x1cd2242c83f0886 0xe8418c824f0cfe 0x1904082810102ae 0x6940d184870c8a)) (q (w 0x1d14356870d0eae 0x158c2fe874d0e96 0x177c424884b0a02 0x214430a83a50bc6) (w 0x21c41c81c3090a 0x20fc3f1877f0886 0x20f429c853b086e 0x1444401883b0ac2))) (q (q (w 0x1d4c42684db109e 0x17f454e8640874b 0x18545058850890b 0x177c424884b090a) (w 0x1c1c3a287550bc6 0x1f8c07c84890e12 0x110c250853b107a 0x12163a9884d107e)) (q (w 0x1e7a37fc5c91359 0x12dc2648475090a 0x1444423839d074a 0x172456c43a5909e) (w 0x41408089d0890b 0x25f42718417091a 0x68c35286a7133e 0x1f8c3e080870296))))) (q (q (q (q (w 0x7940ee81e10efe 0x211425784ad0f3e 0x121a256c1b31006 0x267c4be84e3082e) (w 0x52c0d186a50d4e 0x1dfc3f187c1010e 0x6cc0f281dd03c2 0x3e424441dd895a)) (q (w 0x14ec38387e3096f 0xc6c30a86450eaa 0xdfc50486448993 0x1c3c38386e10eaa) (w 0x3e429d87e28e93 0x132442887490912 0x12b40ee879f0636 0x20f40d984431072))) (q (q (w 0x171c375873a83bb 0x20fa264c267095b 0x144423081dd0a72 0x211c1ce8753109a) (w 0x1cee04381a483bb 0x1abc3a4c72f049d 0x213c0ee83a49413 0xe9604381bc83bb)) (q (w 0x7760ee85371081 0x1a8c48886d914d5 0x2aac5604a8b8d4e 0x1b843568a5d06fe) (w 0x158c18585fd0e9a 0x1404309847d0ca6 0x178c4248abd0b32 0x20e421b877f0386)))) (q (q (q (w 0x110c3f1883d0ac2 0x14e441f85371082 0x144429d8753109a 0x211c1ce81dd098e) (w 0x21443178a0a8a03 0xe740ee85110a02 0x140641e89ad108e 0x19c42e882df15f1)) (q (w 0x18bc52486510cda 0x29dc5424a9d908e 0x21443e089b90a06 0x2bbe57785f09557) (w 0x78c2f18af11091 0x2a742af88391556 0xe740ee84c70a22 0x210428081b3108e))) (q (q (w 0x77641e89ad107a 0x772280c1430341 0x17342f941dd8a6e 0x52c30a87108a23) (w 0x14944b887c110a2 0x110c0ee884709ea 0x137a388c753109a 0x2b8254ec14b0a06)) (q (w 0x1582555c6130c2a 0x20fc3f187110856 0x213c0ee85390a76 0xa4c58888388e23) (w 0x1f0442881b30bea 0x10242928971080a 0x213442081dd108e 0xb9c3394ae18ea6)))))) (q (q (q (q (q (w 0x1dfc1d2879e95e3 0x1dca0f1c1e303c2 0x1f0432b86150a06 0x1dce1738568874b) (w 0x212c2e986731416 0x78c1d288510bbe 0x14ec41f87e30886 0x7741cb8ae10a72)) (q (w 0x1d4c426884f107a 0xd0a388c8410e22 0x1d1c38a4ae1854a 0x29ee53d84dc961f) (w 0x244432085950be1 0x13fc3754b158e2a 0xe840f884dd0e5a 0x277424385fd082e))) (q (q (w 0x15fc32087550e0e 0x2c542f885a90b2a 0x18541f685ab0b96 0x156c41f89ad0886) (w 0x20ec42288470a72 0x2134250883d03ba 0x137227fc84f0ea6 0x174c0ee4b17962a)) (q (w 0x19b43b986729633 0x1d4c1cb8b190ee7 0x13fc42881dd0a46 0x1f8a27fc7111082) (w 0xffc2dd47118a82 0x10bc55f83809633 0x2afe2f985f10526 0x2a5c1b482590b79)))) (q (q (q (w 0x2b8c33987c10c0a 0x2c5a302c4f509fa 0x2a1254bc3d907fa 0x181454b4b178ace) (w 0x2c5c56c85bb07ca 0x26bc29987590876 0x2134420883d109e 0x282c58c8ad88c0b)) (q (w 0x177c4258533162e 0x214441e86050c26 0x255c4984605909a 0x2afc21786df0efe) (w 0x211c57c49318be2 0x17c420f8930935f 0xda441c89af0b3a 0x2b8c339862b0692))) (q (q (w 0x13f43e084f50ba6 0x2afe0e68a42952f 0x26ba225c7010895 0x17c4505859d0c56) (w 0xff41ff82530b52 0x211c56c85bb0b7a 0xa8421c4af98a66 0x2c6e2ce85f30be2)) (q (w 0xda44d785e31092 0x19cc3e08635072e 0x13d427e8ae30ee6 0x210c41e86ff0bf2) (w 0x121c209854c963b 0x1c544cf897d0e42 0x15344c68486963f 0x2c7c26e8411082e))))) (q (q (q (q (w 0x20fc2218b1d131b 0x26ba58fc83d1086 0x18d41cb83691636 0x2c86118824e9637) (w 0x26bc32382e51505 0xa8414f85950cde 0x17d42f8877f0c26 0x153420f8425162a)) (q (w 0x1c544cf89110e42 0x19bc54a87109647 0x27742fe8b258c26 0x16ec2a685630e3e) (w 0x137426f83d90822 0x2a0a593c5df1096 0x213c505877308fa 0x11ec5414b298b92))) (q (q (w 0x17c45948405073a 0x211c32086450b2a 0x2c94594c5c9109e 0x17242fc87231222) (w 0x2cae54f854e964b 0x20e42a081cd1329 0xcec41b83650f82 0x17ec2df866f0492)) (q (w 0x2ca41ec84190c26 0x1ab4343891109c2 0x2cac3948723164a 0x212c2e48b23164e) (w 0x210c58f8b1d0bbe 0x213c2fc8851107a 0x2656221898c8677 0x2104421833b0c09)))) (q (q (q (w 0x2a0c1bf88388677 0x1dcc339847d0692 0x181627a884f15c6 0x2444112824f0c85) (w 0xda436e89af1506 0x19cc302847d0c6a 0x172450587731556 0x1cbc2f185df1096)) (q (w 0x151c27e86b10f82 0x20ec42284f509f2 0x17e425884b313a6 0x14ac1ce4547909e) (w 0x2aae33986058a52 0xd2454182e90cdd 0x26bc41c83810706 0x1dfc14982a1053e))) (q (q (w 0x154420f84250bea 0x2a5455587c09507 0x68a571c8470296 0x2b8c2708b1d8832) (w 0x1ab42ef884b0b92 0x2c7e38f89670e52 0x2b8c3884b238e22 0x1b64208896709c2)) (q (w 0x2a7c5918a830aa2 0x151c2ef884b0b92 0x213c4e98841107a 0x16ec1ec84dc8a8f) (w 0x2a0e3ac85670876 0x17d4571c2710ce5 0xf941fe83ff04b2 0x2b6457c85bd0b76))))))) (q (q (q (q (q (q (w 0x212442585670a66 0x2be641e85e30bbe 0xcec2a38b25909a 0x214219dc8511086) (w 0x11cc51f45478dfe 0x2b7408b8304947f 0xc161a482df05b2 0x13840a1814f1501)) (q (w 0x184c16e8411162a 0x17c42ca866f159e 0x2b7418284d495bb 0x9a42ca859d135e) (w 0x16fc2fa85f10b12 0xffc20287c10b76 0xe743b984d90a56 0x177c424884b147e))) (q (q (w 0x211c2fc85470bc6 0x1284428884f1086 0x151e14f89ae860b 0xc145924add8542) (w 0x210419d8851107a 0x2ca651f8772860b 0x13d459285f90dfe 0x214441e833b060a)) (q (w 0xcee0e9837e860b 0x171a37fca9f13a5 0x2c9632e866104ce 0x660d180191611) (w 0xea4584c59b0b19 0x2cb616e83429657 0x50c33788370ad2 0x1f8c5608a9502b2)))) (q (q (q (w 0x1ab421a877f0a82 0xe4c2cd87290be2 0x151437f83050aa2 0x21442e489d309b6) (w 0xa8c10485688dff 0x2ac119818d0cde 0x17cc2f885910a5e 0xe4c1d4859b0ee6)) (q (w 0x6cc2a88b230722 0x17e426d85450dfe 0x17242f1884913a6 0x1bfe2ef884b10a2) (w 0x1f8c0a5881109c1 0xc140ef81db0f82 0x10942f8877f0b36 0x107c2a58411082a))) (q (q (w 0x151442885c90dfe 0x212c2f1884909b6 0x213c25a879f0bbe 0x2a562b185fe8dff) (w 0x660ac80191211 0x1baa58ecb1d14f1 0x7c456c872d07da 0xd0c15285ff0ac6)) (q (w 0x6441b8b1d0286 0x17141a485410fc6 0x27744c7865d0cc2 0x1c7c39086ad12ce) (w 0x211454f85510e52 0x212c26d88031076 0x2a7e30a85e30bbe 0xb1c1b08321135d))))) (q (q (q (q (w 0x20d415483430606 0xa943e0867f0206 0x52c0ab80f1106e 0x69400c85ff0286) (w 0x1ab44b389dd0346 0x1f8c59287710ece 0x7c453d84490a82 0x1bbc39c86bf0e5a)) (q (w 0x1084374838f0dd6 0x21142a58411082a 0x178c2ef88031076 0x12cc37f8615153e) (w 0x12d43cf89d30962 0x45c1104019909e 0x295c24f8233005a 0x17c453f8b230752))) (q (q (w 0x177c42585c90be6 0x178c42485410fc6 0x166c53f8b228a97 0x21242a087e30a96) (w 0x76c151454b8bc6 0x16fc3f1823f04d2 0xffc58f85f50be2 0xc143b981b3080a)) (q (w 0x152c261891b0976 0x17e426d8545108e 0x1c7c4b38b270876 0x177c42580190b92) (w 0x2bb40d244bb90a2 0x150407884350fc6 0xea42cd849f0be2 0x172459185e31092)))) (q (q (q (w 0x1ab42ef884b10a2 0x245c50c44c38e52 0x2a6c2618a3f09b2 0x2c9c21d84bb0f3e) (w 0x642a2871f12ce 0x177c42588510b92 0xc1225dc5e31092 0x107c0d985f10b36)) (q (w 0x17242a2854d0a9e 0x212426d88510976 0x20fc2ef884b0bc6 0x1d22182c019132a) (w 0x191422082310d62 0x259c48884dd0c82 0x137225dc7670eda 0x1ce458a86e90882))) (q (q (w 0x12ec32e8b250b8a 0x107c20884230842 0x12ee30a85df0bc6 0x1cf4127838d1649) (w 0x8c416786810e6a 0x1984320864504ce 0x1c8c4c789110cba 0x12ec261c54d0e42)) (q (w 0x20ec42283050c2a 0x177c2f1884f1006 0xe4c58d40198032 0x17243b9866d0ce6) (w 0x178c2ef88491096 0x13ec27e88510f82 0x15142fc801909ea 0xc162b38b2a8033)))))) (q (q (q (q (q (w 0x213429984bb950a 0x17c226cc5df1096 0x21222a5c3c9078a 0x21442f18af9060a) (w 0x274c2ef884b09b6 0x17ca37fc019109a 0x7ea3a4c5f5079e 0xba409e476d86aa)) (q (w 0x8c15b860d0c76 0x16742c98259135e 0x17c41d6811504d2 0xff422a89c10bea) (w 0x2b643ac83e5072e 0x26742b383050b76 0x1bfc32b85e31092 0x136c2ef884b09b2))) (q (q (w 0x6442689d30942 0x1bfe42784b50f3e 0xa4c48bc3831071 0xa401180ae9237) (w 0x10940d985930efe 0x27042a6854f075a 0xf9420183fd0e42 0x159c54185bb133e)) (q (w 0x11541ce85e31092 0x13644238759089e 0x12ec00c884d0dfe 0x12ee4d68019109a) (w 0x2a1426cc5671595 0x211c2e485330726 0x263421d8019109a 0x26b437f84bb107e)))) (q (q (q (w 0xe4458b8ad894f7 0x10ec42684db0eb2 0x20fc53d89ad131a 0x12ee37f80190976) (w 0x182a4c6c5670b75 0x121253dc629089e 0x2a5c2ef884b0ace 0x1bfc42684db1092)) (q (w 0x12ec27d88510032 0x18ac30640198bc6 0x17cc56e84388977 0x1dcc1c983970be2) (w 0x184c17386410b2a 0x1bfe42786730cda 0xb1c1a9831903f5 0x20e44d783810706))) (q (q (w 0x200c42282930542 0x122c061844c9507 0x14fc3f140c3890e 0x14cc2cd8918952f) (w 0xdde1bb8838953f 0x24621f5c40107d5 0x26bc1ce859d0a96 0x9ac173862907c6)) (q (w 0x19cc336899d131a 0x291256ec8470b92 0x1f8c53f8553082a 0x12435687230a7e) (w 0x121c4e0870f12fa 0x2b2c377843b08ae 0xe4c1d9839f0756 0x21144238533153e))))) (q (q (q (q (w 0x274c41f88031076 0x177c4258add0ace 0x108c38080c295db 0x11443ac47018826) (w 0x270257cc847073a 0x2b2c48c84570756 0xf8c57c83930b36 0x2bb44ce898d00d6)) (q (w 0x159c56e88510a12 0x177c42584f5108e 0x1dfc14f8a8295db 0x107c21285490bea) (w 0x2a0c54485529507 0x1ba4375871b0a1e 0x17ca287c83b108a 0xf0c4d7859504e2))) (q (q (w 0x4e409d80350482 0x1e7c1d0848b01e2 0x108c2a981b31536 0x90653f8a96806b) (w 0x143c1fa83c38aa6 0x1b843838957006a 0x1d843aa875d0ebe 0x1bfc173847508fa)) (q (w 0x1724339866d0ee6 0x13d42a2884f10a2 0xd642089d3107e 0x143e3208b210c89) (w 0xd341c182ef0551 0x1c6e16582931072 0xb2c17789610551 0xd345808a808597)))) (q (q (q (w 0xa9416588390692 0x1524243848b088e 0x17fc32f83c30826 0x1c1c4ee898f12ae) (w 0x1d543ab875f0dc2 0x1b040f8850f0ec2 0x1ac4375872f0e5a 0x1854284883b108a)) (q (w 0x13ca165c5df0b8a 0x2bac0b382ef8b6a 0x197c41c834d106e 0x1c84391898f1222) (w 0x10ec4e983c30b8a 0x1d764e9883f090e 0x197c2a983770c89 0x1c1c4c787230eaa))) (q (q (w 0xe843ae870912fa 0x171416583b30846 0x18544e9883f09ea 0x14343e0884f109a) (w 0x212c4208aed006a 0x642f188490bbe 0xe0438d85fe8597 0x1d843aa86e113ba)) (q (w 0x1b0432081f11072 0x165414984470e5a 0x17d4243848b0dd6 0x104c21185490be2) (w 0x177c41d8845083e 0xf0a1bbc6150a12 0x1cbc287875f12ae 0x185441d88450d62))))))))) (q (q (q (q (q (q (q (q (w 0x2bac1528a948a93 0xc2c07889f90606 0x213c30a89d30c8a 0x1c7c39189dd1222) (w 0x122c12089d30aa6 0xddc2a483b30742 0x213428489d3107e 0x21045768035109e)) (q (w 0x178c42485df1096 0x143a1bbc2cb0032 0xf0a1d0c6b10e5e 0x19042ca85f1083e) (w 0x25f438387230eaa 0xd430a82cb06ee 0x274c4278aed109a 0x177c42585e31092))) (q (q (w 0x1dca01ac0191082 0x141442885c915ba 0x177c425803508c2 0x6442085e31092) (w 0x158c2c6403589ea 0xc143ac42cb8bfa 0xf8c2dd437788a6 0x14f442043c38b96)) (q (w 0xd601a80190a93 0xd5432f82630701 0x1d5c4c78b248d83 0x185437483a10e72) (w 0x143c37387388e37 0x1c1c4c78755164a 0x1c6c21f84870e12 0x178c20984230842)))) (q (q (q (w 0x185426186150bbe 0x151a21fc5df0bc6 0x252c2fa877f0b3a 0x255c2a6841f084a) (w 0x1bfc3b986350ebe 0x10fc42885c91416 0x178c2ef88491096 0x213c401883b108a)) (q (w 0xd441f85f90a8a 0xd2452188388987 0x1fc33f46e78526 0x1bc22380a10106) (w 0x8c439a86810596 0x15a4322850f058e 0x1b9c567866f0c26 0x72c34789dd1222))) (q (q (w 0x1dfc394871f0e46 0xa4c20f84350a9a 0x152c3a487c11296 0x262428e83b30b36) (w 0x212c42885c90a2a 0x178c2ef843f1092 0x200c41d8845108e 0x20fc00c8841109e)) (q (w 0x1be26185f9006a 0x178c1d089830e01 0x1cd203fc4210846 0x99c16782310d02) (w 0x198432086450a1e 0x1c1c4c787550cba 0x136421d84870e12 0x104c2f1807f08c2))))) (q (q (q (q (w 0x904420407f8846 0x25f4391854f0032 0x108403f86190e02 0x200c41d8845108e) (w 0x2b74428883f109e 0x213401a85df1096 0x21042f1884900de 0xecc504407f8032)) (q (w 0x2bac13382cf0462 0x197433086410c8a 0x21244278803108a 0x26341f18af88107) (w 0x90648c8a9f0b36 0x121c041843b1605 0x1c8c383898f1222 0x21442a6871f0e42))) (q (q (w 0x159c41f8add00fe 0x177c4258241073e 0x1bc42685e31092 0x1fe00c8841006a) (w 0x17403180af0efd 0x153c4e084250366 0xf2c1e283ab0a9a 0x170c4be85330e46)) (q (w 0x115c2748487131a 0x18e1cf85670876 0x13643ac85c90a95 0x90403f882b00c6) (w 0x177c424884b0ace 0xd441f88470bc6 0x64420806f109a 0x153a01ac0190a92)))) (q (q (q (w 0x1d62031c37f12b2 0x1be42384d90726 0x64420853d13a5 0x248c41c4019806a) (w 0x1fe0208246806b 0x163a041c6b7042d 0x20a10bc5930792 0xd2c55f40838cfa)) (q (w 0x99e20f85f08483 0x159c4c683ff15b1 0xe864af81a08597 0xf2e1e683d31295) (w 0x10fe12b81630689 0x7660ec81e30fc5 0xc0a0f1c58d1091 0x3c110860d05c6))) (q (q (w 0xc42e680d701ba 0x2b6422c85f70466 0x1bc2cd82171232 0xe4c1c888470ace) (w 0x118629b84fe80df 0x17f42f1856303c5 0x3e424487090e8a 0x133c1e383d30f3e)) (q (w 0x7641d241e38942 0x110c00c8843109e 0x4144e841d9907e 0x121c24684a50182) (w 0x277426e8601082e 0x19743b3870712ce 0x21242cd85f10b8a 0x7642b084f50bc6)))))) (q (q (q (q (q (w 0x11841d9843103c6 0x14dc3f188410886 0x211442686150a76 0x20fc428884f1006) (w 0x2832060c0191086 0x14dc542859b00de 0x3043a983910862 0xd12037c0191086)) (q (w 0x14e403740c184a6 0x2832037c0191086 0x15aa0ecc3910b36 0x17244a58ad90b36) (w 0x10c42ef884b03c7 0x14dc03784610722 0xc021d2c0191086 0x166c4a544618576))) (q (q (w 0x178c2ef88491096 0xe943a98431094b 0x6603780191086 0x4fc0a080cb01dd) (w 0x198c14989de80df 0x1c84370898f0702 0x29dc20f85510e52 0x146c28b839c8197)) (q (w 0x32e2cc80ca874b 0x130e20f85a31295 0x882267ca971081 0x13fe2c7858d0062) (w 0xc2418382d70589 0x14ce25086508a2b 0x10e22a4c30b0705 0x17cc2f8823b0a8e)))) (q (q (q (w 0x1ade185864e8a8f 0xe72373c5a30739 0x1cfa37fc4c10972 0x50c3cf8591073e) (w 0x26bc2798329046a 0x2ae42a385cd0b6a 0x18cc1c9839708e2 0x166455e8a2d0ca6)) (q (w 0x133c41f8843108e 0x1c06420853d0032 0x1c262c683c71571 0x193c41c86e10a91) (w 0x24d42a984750e52 0x17c41498a7f083e 0x6442385b50be6 0xe722a4c4a11086))) (q (q (w 0x1e7c38dc4d30996 0x29fc2e589ab01f2 0x107c20984150be2 0x128441f819d108e) (w 0x7043b4472d8b32 0x132c279879f0286 0x18e239ac4a108da 0x193c181873985ba)) (q (w 0x41c3cf8835064a 0x2a3a39fc0f101f2 0xd23abc4f30286 0x10ec244897d0e46) (w 0x20fc39a873f0eae 0x1cb42cc84a10a7a 0x210c2cc87090a92 0x2104380853d0032))))) (q (q (q (q (w 0x26aa01aca85099e 0x20fc07c8413082a 0x134c25086ff0f3e 0x26e428b83a5145a) (w 0x102453f88390196 0x674423841f0be2 0x642cc84f510a2 0x2af423c8a2c874b)) (q (w 0xc2c48b45498b32 0x184c4e7864f0526 0x1714204865d073a 0x1c0623984f5108e) (w 0x1cb623984051205 0x1cb42f88a7f0e01 0x1ca439086e1131e 0xe942a484a10a9a))) (q (q (w 0x13d442888470b32 0x168c51643a58032 0xe9454247018726 0x1cd62e585f0874b) (w 0x133c01a83a51085 0x8ec4d740359082 0x18c43298271074b 0x282c2cc86730be6)) (q (w 0x2764339473f8b92 0x1d7639f80188eaf 0x154c39489771071 0x29fc1a48293083e) (w 0x166433985f30be2 0x1d743afc4a10b92 0x133c4218a850032 0x246c3a4475d806a)))) (q (q (q (w 0x194c33287698616 0x211c4c4859f0c9a 0x1cb4252484f8032 0x213c5424903908e) (w 0x154439486e11206 0x147426187c10376 0xd43ae84f51312 0x210c4208019108e)) (q (w 0xd341bf4035899e 0x133e1a683808987 0x1d76318831f0c9d 0x19ca01ac0351359) (w 0x19c2427c5d106c6 0xb0a481c63106be 0xd0448bc34501b2 0x70407c8a629237))) (q (q (w 0x210429b803492c3 0xca42e689ae806b 0x28b432986330a8e 0x21242cc8abd0e02) (w 0x28b24d5c8470bc6 0x26ac42483970b32 0x644d5c8470bc6 0x13ec4ca84ab0f3e)) (q (w 0x210c426803510a2 0xe5c58585469373 0x28b432986130c66 0x21444238599157a) (w 0x8ec20f8a6093bf 0x17344ab89af0aa2 0x277c1cb85470ede 0x70451686530c66))))))) (q (q (q (q (q (q (w 0x1e7c2cc8abd0e02 0x211c2f189ab1092 0x162c24f49ab9086 0x194c328830708e2) (w 0x19424efc325022e 0xd8406049f9863e 0xd7415783429413 0x15044d587e294ef)) (q (w 0x13ec00c89b9107e 0x26ae421803510a2 0x17444dcc3690ce5 0x15444ac876894ff) (w 0x10d43bf883903aa 0x18c420f84050a8e 0x2af42f884f50ca6 0x210c2e4873f0b32))) (q (q (w 0x194a2a3c9ab0032 0x16942f9873f8476 0x16544a547698b92 0x151e2a38a849357) (w 0x2a12540c2690545 0xe5c5168a838b32 0x151c423870103ba 0xe5c0ee4a2d8032)) (q (w 0x2a0c00c41dd8726 0x2a3e4f6894a9513 0x151c0ee8a2d1512 0x107c3424547908e) (w 0x151e2a389ac8d0b 0xdc1db804d0dc9 0x136051841d0142 0x112402680870e21)))) (q (q (q (w 0x211453c84dd0882 0x1bfc1f688031076 0x13143cf81d1108e 0x644268995107e) (w 0x259c37e87290d1e 0xd427d854d0e3e 0x2c1a026c5470942 0x24d42dd43b78882)) (q (w 0x3144e843ed908e 0xedc2fe86030c2e 0x10742b183ec883b 0xdc01c83b709be) (w 0x277402684190146 0x1c7c0e8868f12ce 0xa4c2a6877f0e52 0x17c42f9841f085e))) (q (q (w 0x21142ef884b0b96 0x211c37f85991006 0x20fc262879f0972 0xd427d84a1132a) (w 0xde2a38019109a 0x1d7a026c34d1485 0x64423894b0e5a 0xdc4288a890a8e)) (q (w 0xfb620f894a876f 0x290220ec41f0bed 0x24c441c4441805e 0x19cc51f8349073a) (w 0x128442383cb0b92 0x150441f899509ea 0xd41db83ed0fc6 0x21442a384a1109a))))) (q (q (q (q (w 0x163201aca89006e 0xd41078709092a 0x2a1442185471512 0xde4f68734806b) (w 0xd44238a2503ba 0x26b454485470032 0x1c242488758806b 0xede48c8567078e)) (q (w 0xd02224c62713f1 0x20dc2a3c2bb04a6 0x74c4f28349069a 0xc9441c89af0f3e) (w 0x13fa30bc30b0646 0x9542e1468f955e 0x184422b84ed1382 0x194c22482f9135e))) (q (q (w 0xbe61a680ca84ab 0x68237ec9590aa5 0xaec1a1471181ee 0x2a0c1db8a848e6b) (w 0xede01a8019135a 0x1d6631382b70c1d 0x1a3c30986270c2d 0x212c2b38abd0ca6)) (q (w 0x2a242f185df1092 0x210c00c803509f6 0x95230bc851076e 0x2abc2c784ff0756) (w 0x24642b383771572 0x177c54188491096 0xedc30b88410bc6 0xe9212ac019006a)))) (q (q (q (w 0xdde2f885f70b9a 0x2ac433783650a5d 0x2a0c32643a58c46 0xd41db83ab8c46) (w 0x19ba12ac01904aa 0x2bcc30643b78baa 0xddc50646178c16 0x168c32686530c4e)) (q (w 0xe440ee884713da 0x95401a8753099a 0x13341d541dd8032 0x95400c80350ea6) (w 0xe341d3401983ba 0x2fc33f86fb0dea 0x137426f801f00aa 0x96201ac489090e))) (q (q (w 0x1be41f040bf84de 0x166411141dd9032 0xa7c2fa42558b4a 0x2a821c6c5cd06ef) (w 0xc9434743ab8956 0x3541a143e18ca6 0x68c0a38a448d1f 0xd622180348deb)) (q (w 0x14ba37cc91f0a9d 0x41c0d247538726 0xaae16482aa8ebf 0xb26375874f0c39) (w 0x17241e58a3f0739 0x1e7e48587288e9f 0x28aa401c23b0bed 0x259c01a483787fe)))))) (q (q (q (q (q (w 0xd62a7871f0e0e 0xaa2408c81109bd 0x16641f048398d7e 0x12a42a943e18ace) (w 0xd341538a0e908b 0x212631b847e908f 0x154a425c2330b21 0xca4329490b959a)) (q (w 0x110c244491f8b42 0x121e22184869263 0x20f249ac61512e9 0x18c432840198032) (w 0x26be3188670935b 0x2706336872d0c99 0x17c24e8c0f714b5 0x27e62e9866d0c92))) (q (q (w 0x193c506c4750c71 0x28ae2018076941f 0x7ca516c14f09bd 0x258a520c02d01ae) (w 0x95c1a249638c2a 0x219c2ef88589507 0x2a162f3885890cf 0x20d2026c4fb0099)) (q (w 0x2a8a41ac8590bce 0x14345214a898a1a 0xc6c4344a9586ae 0x2a7e2b385c2952f) (w 0x2192550c42510b1 0x38a55fc8590bc6 0x133a071c6750d22 0xc6c0314acd9252)))) (q (q (q (w 0x55433f4acf896a 0xd441bf4add82a2 0xb443304aeb862e 0x19ea168c35106fe) (w 0x133a576c295052e 0x19f2579c34d128e 0xe720a9c15302ae 0x902292c5250a42)) (q (w 0x10bc4d3424189fa 0xa5414b81fa934f 0x3c006880895f3 0x59c1a2480990c6) (w 0x202600488089603 0x2c0e23a846d0c15 0x2c0a4cac4fb1329 0xb643384b078ace))) (q (q (w 0x153627d854c9617 0x28924d4c0f91351 0x2aea263c4c7006e 0x25a426e4abb88da) (w 0x10041f449698a9e 0x202258ac5c30b7a 0x9d4339480990c6 0xf4c1ce486384e2)) (q (w 0xadc313860c962f 0xd1406c83409637 0x2c7e13885f4963b 0x68a590c71f0a9d) (w 0xa9c2ff4b238296 0x16541088688964b 0xe02593c58d0b26 0x3540fb4947928e))))) (q (q (q (q (w 0x164c11c82209657 0x7241c04b2f8b1a 0x2fc2dd4b318696 0x14743e540bf8b86) (w 0x19bc204852e9667 0xa9c3004b358ce2 0x2ce64e588ec966f 0xbc259dc2a705e1)) (q (w 0x164a59ec6d902ee 0x133a015c0290056 0x16642c74b3f8532 0x2d0e1aa892e9683) (w 0x88a554c9cf1551 0x2bbc2fb4b458b16 0x53406f818095df 0x5363118a7c81bf))) (q (q (w 0x193a53ec5a30be1 0xb044a1820d162e 0x170419e82c0962f 0x19b433783ff05b2) (w 0xcf42e04b478b9e 0x13a6336866f09d2 0x170c19e84e50ce1 0x185c327894309da)) (q (w 0x2d1c1ce86ff07a6 0x188c306860b01ba 0x12fc19545c19606 0xb042748617074a) (w 0x834103857b1672 0x2d1c31f8b030b82 0x188c306860b01ba 0x17441b1866e874b)))) (q (q (q (w 0x250c16b85790ec6 0xe943288a490c9a 0x188c306860b01ba 0x16f420085c2874b) (w 0x22404987788803 0x1fb404287888113 0x41c24440898112 0x1fb40a487ca897f)) (q (w 0x14342a744e990de 0x273c11d864e8b83 0x15ec3b1839d0b4e 0x16ec2e18b1b04a6) (w 0x185c1e184ed162e 0x182c06e8b03091e 0x17342de4b038c1a 0x2b9e5738344962f))) (q (q (w 0x11442de82790b86 0x1d8c1298401073a 0x19444a18a4905ae 0x19342bc860d01ba) (w 0x296a58dc60b1606 0x13b430b4b47820e 0x114c57344ed8c16 0x9e458d839309da)) (q (w 0x94c20085c30b7a 0x194416b87631286 0x2c0c32685791492 0x13b6306860b01ba) (w 0x250e44180930fd1 0x23a400680090e39 0x34004880a95cf 0x1bc2405c00f10ee)))))))) (q (q (q (q (q (q (q (w 0x3c3fb8009001a 0x11e42b44b038fee 0x3c4074b1b8cde 0x203e4468009001a) (w 0x18ee306882f0c75 0x17cc2fb840713cd 0x1be637c864493cf 0x164a5a4c217075d)) (q (w 0x159c2c74b4b8ace 0x2d3e16f8340969b 0xd8c2e88b1b109d 0x2c6e1b1891a909f) (w 0x16f250dca1b0ad1 0xb5c5a74b518ba2 0x18de50d8636969f 0x286e27d84fd0fbd))) (q (q (w 0x17ca5a9c9ed0bed 0x10942a94b558b92 0x143446a4b578942 0x22ca5acca1b0f9e) (w 0x18543ca4b5b943a 0x188c3374b5d8f32 0x1c2e385893096bf 0x4260b481090361)) (q (w 0x2ae20b4c61315f5 0x224a57dc3950af2 0x2d644eb4b618c1e 0x14dc29c845893af) (w 0x2cf659e837c96c7 0x10b621684330739 0x10144b889890a5d 0x26c2219c4790c0a)))) (q (q (q (w 0xe5c21c4b65843e 0x2da611d85f296cf 0xb9c53780670685 0xa845814b6b85ba) (w 0xd945804b6d853e 0xe4c4f681d89603 0x17541198b0283b3 0xe725b7c5f10bee)) (q (w 0x2bc45054b71905e 0x10cc3394af18b92 0x16642f944338cde 0x1fb42f387e296e7) (w 0x2dd62f387ec8fc7 0x19ba485c4a91215 0x1fe25bbc63106be 0x2dee55e8b798bba))) (q (q (w 0x1fec26d852f08e6 0x1fca5bec17b0a8a 0x1fc43dd8b7d12e2 0x17dc2d189890c0a) (w 0x240c20486310fee 0x2dea5becb770b92 0x153a5bdc7f70e5a 0x1e743f481d30f3e)) (q (w 0x193c250871b0616 0x13d431887f70c9a 0x25c4266864c8f3f 0xa4c2f5879f0fe6) (w 0x17243fd8b7b16fa 0x18c44818b770812 0x19945b444cd8fee 0x17ae2d28a490ca6))))) (q (q (q (q (w 0x1fdc39685a51005 0x193c33285f096d3 0x1fdc2f5872d16d2 0x17743fd45eb8b4a) (w 0x255c133855296d3 0xa4c2f942678dbe 0x1eec0e682670702 0x99e339834906ca)) (q (w 0x128413385c91365 0x99e3f485a50bd6 0x1fcc512842b13f1 0x99e2f587f704ce) (w 0x8d4107858f1361 0x1da452486530c46 0x2c0c2d2826713f3 0x163c5bc4267899a))) (q (q (w 0x27e62d289f8899b 0x19c25bcc6310c99 0x282c5b44b7b92e2 0xee4255844a96d3) (w 0x153c15383f901c2 0x37c0c181810aa2 0x1a7c4ab8337145a 0x1b6c36f86cd12ce)) (q (w 0xd2c0a7837f0db2 0x262430287f10f76 0x1fcc0e98b6909ea 0x1fa43ce87e516f6) (w 0xc2c16f8327063e 0x1fe43fa87eb0fee 0x37e2d18631157a 0x1942070c5c90cdd)))) (q (q (q (w 0x2c0c3188b7901be 0x37e13387e713f2 0x112e3fb897116d1 0x16643fc864916d1) (w 0x1fa44fb82408fd7 0x1fc43dd839d0ba6 0x2624302872d08e6 0x1fe422587f30fd6)) (q (w 0x1fdc2d185990c92 0x37c25082670fce 0x17dc149879e84cf 0x1cb42e98a250fe6) (w 0x1fdc39685f10fee 0x112c2f58b028897 0x193a225c26701be 0x2dbc26645eb9006))) (q (q (w 0x1fec2f58623041e 0x25cc2a944cd9296 0xd244f687f303aa 0x12843fb8433147e) (w 0x1fea2f5c3cd083e 0x17ac3f4479f8bc2 0xa4c5b685ed0ef2 0x1adc1bf45eb899a)) (q (w 0x74c2a987290dc2 0x18bc33883490fd2 0x28941ce879d0fe6 0x17ac2f985d30e36) (w 0xf3420f84a10fee 0x99c06f8b03099a 0xb7c32740df8896 0x112c06f86310ce2)))))) (q (q (q (q (q (w 0xf7427040df84ce 0x112e21a839c84cf 0x2462266c3670ce1 0x9621e3c3d3078e) (w 0x1c22c45eb80d6 0x12bc41046b7875e 0x172c2cd839c8fd7 0x20862cf839c8feb)) (q (w 0xdbe1b7820906e1 0x1eb21b8c9d31085 0x23724b9c4a9095e 0x23764b987b70956) (w 0x274e45d84b50f51 0xb7430480dd0589 0x23744e988c281bb 0x1e9c25588a491bb))) (q (q (w 0x27e616e830093ef 0xc1c18080d50589 0x16c2068076858b 0x28fe0ca819b0ce6) (w 0x2aa25b4c4370111 0x194c4f3864f08ea 0x1c460da87109553 0x5025b7c6330739)) (q (w 0x7344b64b7981d6 0xc9c5bc4b7b8696 0xe5c26b4b7d8e36 0x2aea5c0c39116ff) (w 0x17c51544938926 0x25ce4b989d29457 0x12924e9c62915ad 0x3c3b144a58bce)))) (q (q (q (w 0x15b62bb856c8ec7 0x213a380c3950e01 0x15ec3fa484f8412 0x2aee4e38aca8feb) (w 0x2582164c5750591 0xe1c0ee49618956 0x2a560e68a9483bb 0x277a565c20d16f9)) (q (w 0x1404c49df8972 0xe440f14097812e 0x78e0e98ace8133 0x1832405c8771015) (w 0x2ada31ec82f0c7a 0x1e6255bc9190ace 0x1f2a567c8b7084a 0xac256bc777084a))) (q (q (w 0xff41f441198232 0x10e65bf843896fb 0xe645bfc57b15b1 0x17ca5c2c5771707) (w 0x3a5c3c5790af6 0x17ac2dd41198232 0x9a412c45eb8b7a 0x2e264ce898d00d6)) (q (w 0x193a5c5c5990c9d 0xb741814b8d85ce 0x1caa5c8c64f171f 0x23b4004800d001e) (w 0x164e5a485929727 0x25ae54e896b0cc1 0xd0a5a4c40d00f1 0x45c1814b9581a6))))) (q (q (q (q (w 0x2e662ea8672972f 0xeda5cdc4430bf9 0xd025cec5d50c6e 0x3c0fc4b9f84de) (w 0x2e862bb8009001a 0x7ca5d1c2af0ec5 0x1a40b94ba5801e 0x24c25d3cb1d068a)) (q (w 0x15ac2de4ba981f2 0x2eb610d856a9757 0xd1c1a283611745 0x2ec615d8340975f) (w 0xaec230802d0605 0x8645d183029767 0x18dc3374bb5805a 0x2ee62578930976f))) (q (q (w 0x2eee16f83631605 0x9e0148027060d 0xa61e783cd0ca5 0xf3615d82af0c71) (w 0x2e8a5dec11b0605 0x2efe18183070436 0x5a626f81690cc1 0x1a225e0ca0d0ca5)) (q (w 0x1a2618a84af01fa 0xb8c11a82fd0655 0x12743298abd0b22 0x2e8217ec599092e) (w 0xd0a24bc31f0646 0x2964338449d86be 0xf04251892e94b3 0x15441fd8265045e)))) (q (q (q (w 0x28c1c083831246 0x1a3436c871f0142 0x1cc2050c6a90d46 0x2394007800d0012) (w 0x3c00481f48147 0x99629e88a6845f 0x3c00680091029 0x199c2f943c1915a)) (q (w 0x178447943fb8c9e 0x5243e746678bca 0x1aa60d1893b0d1b 0x1a325e1c59909fd) (w 0xf74529468d82b2 0x41c07b87a8978b 0x65402d80768f53 0x5643dd4bc78336))) (q (q (w 0x52c3e24bc9829e 0x1f9c07c88709797 0x3e442d48718f46 0x1bda3d4c7a90f42) (w 0x238c006800f0012 0x2f3e08382f4979b 0x12ea595c1131655 0x94c5a844bb856e)) (q (w 0x2f465da830696a3 0x2f4e086811503e9 0x210c5eac5e71151 0x2dac5ca81f297af) (w 0xc04181802d05ce 0x14b2016c2dd05c6 0x2e560ca819100ea 0x2f6614c8085137d))))))) (q (q (q (q (q (q (w 0x171a59bc443166d 0x7b60f686b90e7a 0x19842a786130a65 0x15f42bc864c8b8f) (w 0x1cf649489408d73 0x179c494c5e11161 0xd5c281896a9283 0xc9c19483c08a07)) (q (w 0x2f6e15d860e92d7 0x68a513c209144d 0xcea5eec159010a 0x14143754bdf8dc2) (w 0xcee18d833a97c3 0xdf252ac35114a9 0x1bba489c6471226 0x2f825f1c5090a0a))) (q (q (w 0x179c4524be18a12 0xc1a41fc83f17cb 0x2caa5f3c21f0226 0x19fc5f14b2b87ce) (w 0x2dc61528b7097d3 0x17d25f5c4d10ca1 0xfbc3774bed886e 0x1844417845897df)) (q (w 0x2fce52f89ec97e3 0x5a64c7899f02d1 0x1b925fac31105e5 0x16745aa43b98772) (w 0xf5c1e885f697ef 0x2fe63898a6c87a3 0x26225fdc9ed0be9 0x11942cb4bfd8e92)))) (q (q (q (w 0x169438d86528b2f 0x2dea5ffc3290ba6 0x188c3384b7b89fa 0x1ca43438a149803) (w 0x171420f88049807 0x172c2178804980b 0x273c204839c980f 0x1b141784c098bea)) (q (w 0x19ec35981f085e3 0x190c1df85648d8b 0xefe4ee87550c8a 0x159659e828305e1) (w 0xa1c145894906f9 0x17fc2cb86028517 0x1a04359875103e2 0x159c1d245978cf6))) (q (q (w 0x2cf652b8a189293 0x302e047808b0cf9 0x1fba606c5c90be9 0x11cc6044c0f8f52) (w 0x304631d83029813 0x304e13482750b7d 0x17d42fb85d70dcd 0x10be217844a8baf)) (q (w 0xa7c392444b8bae 0x31415546e78542 0x19ba155c339066a 0x286260ac2e305be) (w 0x10d42fb4c17886a 0x305c55544358b36 0x167c26986529557 0x3ac1b6459f864a))))) (q (q (q (q (w 0x2aa655485f29833 0x306e3ed86150fbd 0xa643e58a95116d 0x307600c89bd0bce) (w 0x307e47d85df1169 0x308647c85df1165 0x308e44185df1121 0xdc2612c3130f85)) (q (w 0x307425488b50bce 0x179c45b4c278902 0x30ae2f388b49853 0x150a616c0230279) (w 0x109445a4c2f8902 0x1a8c38f85531863 0x30ce43487ff0ebe 0x7ea61ac4fb1499))) (q (q (w 0xe04186830f0536 0xa74050429b86fe 0xa6c1aa83510d02 0x1b642a88be317c2) (w 0xa6e3af86a30e3e 0xa645024c379862 0x154c21287ec940b 0x1b7c35189570ebe)) (q (w 0x10945384c398db2 0x28143f488830ebe 0x2a14538c0891872 0x1ffc0428c329877) (w 0xc3c5a14c3d9876 0x26fc4a88427061a 0x21414dc1070536 0x225448087ff0532)))) (q (q (q (w 0x262c45088eb105a 0x30f425484a70946 0x75c0d984810032 0x110c3004b43984e) (w 0x30ee61d8018987f 0x1ffc61980871169 0x8441484c339876 0x3c41a283070492)) (q (w 0x68c0d283490286 0x1b8435d86ad0702 0x7c2f283a68523 0x185432d80c312a2) (w 0x165438186f30c82 0x1cc200fc38f0d62 0x226400f40c38bba 0x109421485f71156))) (q (q (w 0x154c2848505083e 0x1c3c39487610a9e 0x136c00c82990522 0xe3e2f38018803f) (w 0x6200fc01f0fc5 0x30bc00f86b18112 0xa64148401f937a 0x154c39480190d77)) (q (w 0x1ffc45a8425010e 0x154a00fc01f112a 0x1c0e1488729159e 0x200400c80850532) (w 0x199a00fc01f112e 0x87c13482751756 0x44c31083070546 0x1db2398c0191766)))))) (q (w 0xe0c1c08aeb0632 0x12452286a30db2 0x2f8c5f08731103a 0x232444e881b11a6) (w 0x12627d8293139a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,46),(15,188591443028299071135387062607148897360837285553373201),(19,101167351849095),(20,136903225057464),(21,127008760782983),(22,134702725259445),(26,1282437145588709876344517400990511179273355296),(27,8671014675116466012365),(36,102032230965785655416693555888480796710839356487384969525407768590),(38,309514329630174497402702397472),(49,29319845722916825407619104),(55,534854176828936409132123234440),(63,70124486732194071539032209),(65,2068969201561778894192116961984518),(68,86871082655759),(74,5866758253904959512715),(75,10604380303),(76,9335142501614104477897),(80,214768032062890090241803503869556212477074084810858510),(81,1053941280395296874),(95,1058470170803519626),(96,1058449279075852442),(97,1053922586415644775),(101,616563959642325039907743432736),(103,116560246309013),(110,134704335896755),(111,1139547606466412574),(112,139104597401788),(113,1703885830509216127492984450138118),(132,6899802946929194852494),(140,68915560944106289157628051),(166,9335174031210079281335),(169,122407096840658888262115334),(180,1032515441575152628765896966170),(182,842260551895662682),(186,981886983952629915),(187,3383607),(197,121508115734677),(207,240188175866838093827227697166),(222,36573216146123571549315086),(236,9298212982471314383049),(238,262473514573395310948597170186),(241,4464548965583463874585),(246,32947139636541134836424714),(248,194620672491619),(249,91819019944070),(250,94018043199622),(251,98416089710726),(252,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,16242262243),(267,127008761258150),(270,8744797146709144993927),(272,100066833784966),(273,126455112851590),(279,8412526040113959207050),(288,29319808829428677921341469),(294,1116994970223206443),(295,1621353597059530792),(298,136904835391622),(300,102266125508746),(301,128654404575370),(306,14429143118),(307,12765628834750780792858),(325,19647258443769736931434535),(328,71948258538071699694848073926311141390),(333,766322608178099644490160242152456404755712004308582146062),(340,11289668611578937106450),(341,52174511276858908223245567086349860904),(342,11289920815357093109778),(344,828762948898046099),(351,1094477525801844870),(352,837769598330101906),(353,1089971177462849682),(354,8929061902373466046630),(356,297140974714950986839901093940),(357,8966180598543021744346),(360,114859759342597481028821024),(365,15705358563),(375,71637525804319498481320090),(376,18136064262251954405982246),(380,616563959642325039907743424544),(382,1121523315237912727),(386,1094503917571203273),(413,11806461196059701379097),(439,138551150198940),(440,1117015867252219950),(443,129756332138641),(453,136355885244595),(454,129206576324753),(455,79),(464,29319845686869884500394006),(466,9335174031210683580598),(467,12027736546106405347334),(469,12618009843415447429145),(475,139104597016749),(476,16617155289764583561958757454873444358),(479,112141151969989257175883816),(480,98967590600782),(481,129207784661197),(483,1094503917571219657),(485,139103993274569),(486,9298262511619103187123),(488,13490323593),(496,9187573052624927916185),(501,130307833028746),(502,139103993397329),(509,9335174025160282276016),(512,129207784546474),(526,15570698321),(534,1026944424327389329),(535,125358554357905),(537,9335115476167445512380),(538,127007083331729),(540,67707852749232456374354064),(543,1058449279075721355),(544,119311374540951),(546,16617195862012035563948715911994859530),(548,1121529912375042229),(549,9187505485982442299537),(550,12470512453668838203410),(560,1094477526137757862),(578,1139539913509388492),(579,12618090910408166268998),(585,119861331779735),(587,1121521114201645228),(590,1139513522210095258),(594,139102181204047),(598,269902968788159846498022473772),(603,12617969311018800898073),(605,1139544311555645621),(607,12617969311018801094687),(609,11806479192865622130720),(611,9187537022178440257753),(612,269902968788159846498022473789),(614,1139544860908757149),(615,11806479192865622065184),(620,623996742166823858302160109778),(628,837756402579128347),(630,9187577560622870315190),(639,1044962122311057576),(640,1288114707726852118),(641,37783211917454912755327005),(647,113652309244507546731610184),(648,129208186962093),(650,8929061901822569136274),(658,1026944424931295389),(664,1135030266232520860),(665,136905573728345),(675,8966176069101918019757),(676,76171514204268464082493656),(677,15839338695),(678,12987070831177367224400),(690,160950341171361687691292172326),(692,1117027414004367540),(693,16242229475),(694,1090000867430719627),(713,1040455773099180166),(715,4125806661722910743014263376384913609589063714),(719,1121523314298642585),(724,9150648036531136757960),(736,12987070831177165439005),(739,7708187234437712904646561622360096),(747,9187505485984589807789),(749,76171514168239667063529680),(757,1062978719843827884),(770,1139536064882999453),(779,9003105606939157643476),(782,13724918087124272185396),(783,2515308503280075497729613917339700),(784,100616656593031),(795,9150688575525389566132),(796,1135041812513849524),(797,9298276039463032791218),(798,9298276039463032750258),(819,15705358383),(820,1103503417425625244),(826,14351864145614343323654),(827,1860017436120989718),(828,14647012050793696149510),(829,14315123789751604543522),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,37783396497491139636985912),(834,1932159145617358880),(835,3547451),(836,4464580488031405129753),(837,3285257),(838,981870484633411611),(839,846779544618852499),(842,3449113),(843,3514649),(844,3547417),(846,3350811),(847,3416349),(848,3514653),(849,3383583),(852,86446239585456102966550542),(853,3514655),(854,3547423),(855,14499591230488700059682),(856,10604380175),(857,3187043),(858,1139547611231617208),(859,8043744303020015943879),(860,16711983320),(861,71948258538071699694843562080279339022),(862,3186995),(864,114859759342610675168288800),(865,240188176162094098593387642902),(866,262474119626695491017844785186),(867,3449143),(869,3547447),(870,3383611),(871,3416379),(874,14020088512500852293692),(875,80273610948675),(880,3547457),(881,3187015),(882,2028448957264014187361744988487686),(883,963869288183242838),(884,14647165200672710262850),(885,14942313105852063088706),(886,80273610948709),(887,15052993570294320398402),(888,711649014735487006),(890,8296213655892576140887563882962958),(891,1035908187906162790),(892,36574286124867380446691360),(893,262466865186225991416331452422),(894,1445708812606111776),(895,1121521666105204940),(896,1135044011537137865),(897,188585870607286391932191376505714250271488503523303438),(899,3383639),(900,1044962122311344342),(901,284755528881373903497283764246),(902,3514711),(904,10551785325185745502233),(905,2842911),(907,3514715),(909,1121521666105114777),(910,1089951383434608754),(914,963869287847886934),(915,702641815480746012),(917,1116972981198831736),(918,125359158403281),(922,1094478076094898330),(923,3383659),(924,1135041812513849523),(925,10551893412126692392977),(926,309517654212968340240143417392),(927,1121523865061040297),(928,69823509818040105039192202),(929,1860085060180271202),(930,3416435),(931,3449203),(932,15839338672),(935,1139539913643598028),(937,8265136760399987286172),(939,9335115480016474423469),(940,1121529911972421813),(941,837771247530205330),(942,1139547610493149365),(943,10551929453568162258958),(945,1026919683100868776),(946,11806208973589243494429),(948,1139547610694746281),(949,121509995192496),(953,9335169527061367455956),(958,128654404575387),(975,128653464035358),(980,963870386016215063),(991,1135011022027186332),(1008,1053945129088532618),(1009,1294366),(1013,4464634531228745654297),(1018,1067482319941329108),(1025,127557308981417),(1026,136905037242576),(1028,819754099772031030),(1029,837768498281513018),(1031,98967590600768),(1032,27808651527870649867649038),(1034,80273610948686),(1036,14315123807345938333762),(1038,981864992377716826),(1039,1008886590141939808),(1040,9187528014429429596364),(1042,1292599620488855608),(1043,76473708711639127818870984),(1045,133605831188693),(1047,133605831123122),(1049,1135006073687965820),(1050,1490998),(1051,1026942225236975816),(1052,14757656497436332810258),(1055,1753174),(1058,12987052816778589241376),(1059,309519768837001462063827255318),(1060,5111781311527836122423186156847252),(1061,1044962120431968425),(1063,9335169527061300076717),(1073,139102986313901),(1075,15704965174),(1080,7896044219949998620695),(1120,15436791894),(1134,1117015867252736089),(1153,1139547609687875765),(1154,2629919),(1155,1292568831210160160),(1156,10551947470165694996502),(1157,36574286156395326550442016),(1158,1292568830941724704),(1159,102816283074587),(1160,3449209),(1161,36573843362462369485094960),(1162,36574286156377732283760672),(1163,73146948904729977818603690),(1164,1094503917638443206),(1165,8929070911221921120426),(1166,11437445235497895346198),(1167,1121523315305160857),(1168,36574286124865180886564896),(1169,12986944725439260139551),(1170,29319845686869884500393998),(1171,1116976274834137143),(1172,15704113199),(1173,1589803657770450970),(1174,1589803657770385434),(1175,2028448957264014187371642338213922),(1176,12618090910408166268950),(1177,100615380738099),(1178,309521584070535900715876286496),(1179,1589837196700614712),(1180,792347517355601883927392223264),(1181,10551947470165694996494),(1182,86441775180659589822799886),(1183,871575682010008341325995057232),(1184,1916975),(1185,86865713946639),(1186,1117027414004408500),(1187,19647258443765338347929626),(1188,9335174031210683621558),(1189,139103993397456),(1190,1121523864993988761),(1191,1139547611231568050),(1192,19647258394216945615552526),(1193,1589839395724034140),(1194,136905573990601),(1195,3514721),(1196,2892097),(1197,1445708812874547232),(1198,1896046233139855382),(1199,1292586425543950368),(1200,3579060207452397232153),(1201,309521584070553915114385702944),(1202,707150362641645626),(1203,3383643),(1204,29319845736440270149992480),(1205,1121498023584800846),(1206,29319845686888028388589600),(1207,1134987379708313724),(1208,1139536065151606984),(1209,1008923974476701785),(1210,36574286084320138514333728),(1211,1950094376806252576),(1212,2629943),(1213,16980418780),(1214,3449175),(1215,2810143),(1216,26599578080272879938953242),(1217,3088727),(1218,1292563883072307222),(1219,1117010367546572857),(1220,1139536064883155144),(1221,9150593984536427307062),(1222,1094504467595583690),(1223,3416445),(1224,1117015865104793657),(1225,16980418748),(1226,37783175050993312446734415),(1227,133606032556210),(1228,103366643826827),(1229,1139547611231699122),(1230,1094504467595583658),(1231,3416411),(1232,1135044010932404326),(1233,12765664863547799822362),(1234,1139547611231748312),(1235,139101979672721),(1236,26599578080260235488075790),(1237,139103993200745),(1238,1139547609419415733),(1239,1139547609687883957),(1240,15436333086),(1241,15704768542),(1242,1134992872366907451),(1243,8929061886975671803965),(1244,1139540462862180509),(1245,524335),(1246,64),(1247,19647110820264355939139598),(1248,76473745668182069678473425),(1249,1884224),(1250,8265123215508995563547),(1251,16309330130),(1252,9150648036531136495784),(1253,16711983288),(1254,842274297670213779),(1255,14564270256),(1256,16926990841650492131713038),(1257,1139544312226996437),(1258,15705309280),(1259,1135030266030686301),(1260,129206173802669),(1261,11806208971939372072977),(1262,3383667),(1263,9187518998433074962585),(1264,136351858475181),(1265,101716705247376),(1266,37783211921949166198521888),(1267,1135035764528513196),(1268,102816753819802),(1269,1855518784631537696),(1270,125359426797777),(1271,2028404384168011861222355525255174),(1272,9298275992726473170974),(1273,102816283836477),(1274,3088755),(1275,963853889651286094),(1276,1103483076057931942),(1277,1116976275706552375),(1278,36574286084320138514137113),(1279,14020088509751603503133),(1280,129207784136843),(1281,129207784038539),(1282,96718529974000387191210001),(1283,139103993348266),(1284,1058448728380383386),(1285,139104597401820),(1286,1135041812513890484),(1287,76171514204269013099806900),(1288,139100838338653),(1289,139104060407989),(1290,11585073225236054728730),(1291,1103514963975757970),(1292,129757875929289),(1293,1134992874514653275),(1294,1134973634403524686),(1295,1116927895785627673),(1296,1026942225639637192),(1297,851282596235452572),(1298,1121521666642092236),(1299,136351858401432),(1300,37783396492985340583673906),(1301,111611974123661),(1302,12765561280206010277917),(1303,13872496542762007986201),(1304,113643639274792352479641625),(1305,1693488158186733624),(1306,8486326530505945825414),(1307,9298280542513307254996),(1308,1094477526070509718),(1309,1094477526070542490),(1310,139104060407869),(1311,626464157735231702525732356240),(1312,116009685147786),(1313,29319845722916825407553568),(1315,1121530462063894697),(1316,136905573990569),(1317,8154384215269987958920),(1318,1292586425544015904),(1319,10551929440923711389721),(1320,1094498968359362743),(1321,27808651491856696322809878),(1322,123617277192009961460531234),(1323,127007620407462),(1324,139104597278893),(1325,16926990841650492131688462),(1326,11806479192865420607517),(1327,1121529913382019285),(1328,136904701509808),(1329,29319698144468883111936022),(1330,1026944424662892697),(1331,13960085609),(1332,931027631282565655659077369888),(1333,931027631282565655659077173273),(1334,104576031414278396255133725),(1335,134702725243050),(1336,26255173883345823535597719507983138833),(1337,29319698112917294823981070),(1338,10551803340134145040406),(1339,842273747780214938),(1340,12765709902292852490266),(1341,1139544311555875029),(1342,136905037054153),(1343,1139539913106366621),(1344,97318256050320),(1345,1058449279075696779),(1346,12214255663),(1347,1292583676697788442),(1348,37782510927659966457446429),(1349,86748101947868244244430873),(1350,29319698112917294823981078),(1351,9335110974768116670676),(1352,8966176068551625236614),(1353,127008761110697),(1354,4612122915974116933661),(1355,9150404751430072582169),(1356,69521204589670402100478086),(1357,53329401225241),(1358,12765709898993713274909),(1359,1094503917571096746),(1360,819708463931637777),(1361,309514329667067985549920043037),(1362,1950088878576943126),(1363,1035929081647349928),(1364,76171514159230815588188332),(1365,76473265994284957074432145),(1366,10551929453568162258970),(1367,1121523315976634537),(1368,1139547611231781084),(1369,1121529913046130869),(1370,8043744298621432561863),(1371,8966176093294126874824),(1372,1044962122311319752),(1373,9298276039463033012434),(1374,136905574113496),(1375,15436529718),(1376,10551893412126692425745),(1377,1121529911972389045),(1378,1711502556964683868),(1379,12765561280205473407007),(1380,29319845722928921377816598),(1381,75263159357832243644145800),(1382,309517654212968340240143351840),(1383,1134986279256858705),(1384,129756130836625),(1385,129756332138667),(1386,11437373169657520209951),(1387,702640713217220636),(1388,1062978719844090060),(1389,1697892797673570336),(1390,123615100291544634567647238),(1391,1139544312227045589),(1392,103366643630131),(1393,1139540462862213293),(1394,101167352135815),(1395,8929034874177625145458),(1396,1121523315976618184),(1397,11806479223652350337056),(1398,117269494144196338226946082),(1399,127557308981392),(1400,139103993299125),(1401,37781330205425513064038426),(1402,1441249191900184608),(1403,71334297747781722267123744),(1404,122105197422654854925770786),(1405,127008962789590),(1406,134156726722611),(1407,75264635322574957228515506),(1408,1139531114798727325),(1409,810742502202261534),(1410,1292601820317450300),(1411,1094503917571219669),(1412,127008761258182),(1413,1139544860908757171),(1414,13960085613),(1415,3039579),(1416,309521584070549411513952895005),(1417,309521584070549411513952870417),(1418,1058470171877130378),(1419,129207784284330),(1420,1062978719844114637),(1421,76473487157030168680571050),(1422,103366643761299),(1423,129756332269741),(1424,1855536378965327904),(1425,10551947455322220896270),(1426,13651113095330338922551),(1427,571996609764109550677930729494),(1428,9335169527061367455961),(1429,71032472490595090481488023),(1430,1103485275349622938),(1431,1040455772025569414),(1432,11806208973588706598929),(1433,1139532216457084956),(1434,76473561110659443088392348),(1435,111829918476942290041921591),(1436,15369437304),(1437,11437499272096421175334),(1438,129757875871910),(1439,96718677547955175890878481),(1440,136904701657254),(1441,41875712459458705275918611748217348113),(1442,1049448125859946630),(1443,26296202859679909463449614),(1444,1067447680156934282),(1445,1094503917571063974),(1446,1094503917638443174),(1447,102816753819818),(1448,1139539913509134509),(1449,1044960472976752816),(1450,139103993397424),(1451,12987485162342279544849),(1452,1135026963334570077),(1453,1135040155125456974),(1454,9298248963432396005392),(1455,1139547611231781052),(1456,1098993769745629248),(1457,123709286932626),(1458,824250551634026526),(1459,1008923428546740368),(1460,1013424825727049743),(1461,134702725243019),(1462,810745250310135838),(1463,9187582055974079889589),(1464,8966144564796388343859),(1465,136905037242544),(1466,10603585566),(1467,1139547610761617589),(1468,65288783476248604570755208),(1469,29319808793399880902377501),(1470,119860794843274),(1471,1058471821681836236),(1472,1008925627905581208),(1473,129207986045146),(1474,15772459226),(1475,1876144),(1476,8966180598543021457585),(1477,136905574113464),(1478,1121523863249158325),(1479,1103483076057931926),(1480,9187523484988258820246),(1481,1116991675178483832),(1482,41875225666782005104206695762565955729),(1483,968375087236792473),(1484,139102986404013),(1485,13651113095330339184727),(1486,9335169527058145902765),(1487,1067456478330634413),(1488,124806650757288),(1489,8412557571359201657000),(1490,68915413320611904489603206),(1491,65893947393870761792094364),(1492,103367400738063698075312153),(1494,1089995916675719335),(1495,68915671624569631903293594),(1496,1094478076094898346),(1497,1094477526137757831),(1498,68915671629080378624761991),(1499,9335169527061367193780),(1500,103367622207080622914215958),(1501,76471531802160003930112030),(1502,968375087236792467),(1503,69823878640316744065187990),(1504,76171514217785310546690228),(1505,1121523315976356008),(1506,264946977058585753522872246294),(1507,544755279439118145865691332752),(1508,711654509138894875),(1509,6862891406993494630427),(1510,1035926881885814886),(1511,11437373169657520111647),(1512,68915671629080378624622727),(1513,968367938397724810),(1514,15033172015),(1515,1835104),(1516,19647110815760756311769105),(1517,1099011913835569335),(1518,86441553675605619815735313),(1519,15975317252734481530905),(1520,122408351372412926619615298),(1521,123315045737123898500644930),(1522,14362001455),(1523,1040432681274515591),(1524,20771215915288153484462596383238602758),(1525,1121530462734844057),(1526,129757473013905),(1527,123314123327853821684154434),(1528,8966135553199758000274),(1529,9187573050425703407825),(1530,11437274089915626496022),(1531,1139539913844588713),(1532,86744375574962615928217629),(1533,1062974871486234800),(1534,9335115476168250974384),(1535,9335174027911678468249),(1536,1139547611231649980),(1537,13023919262985399754778),(1538,136904700698705),(1539,1121525515335344273),(1540,1026942225639669936),(1541,122406174417886809864421391),(1542,139103993200816),(1543,7896026205551489368087),(1544,76171477315281164491440278),(1545,129206173704365),(1546,139104060121269),(1547,129757875871889),(1548,76169300342745599445246101),(1549,9298248970029465772060),(1550,1134992874514612241),(1551,16644915320),(1552,16242262130),(1553,1916992),(1554,6715317470896962609180),(1555,76171477229674282892320785),(1556,16912449583),(1557,16643981359),(1558,65288783413194361027068039),(1559,123159933337687),(1560,1116958684795772945),(1561,5030488239637797117527610557202449),(1562,10588994101595125514272),(1563,1520329123606128374563958884722317562635783285992805507086),(1564,6511044701144298530709072452395022),(1566,41209759659112833986786185685609218065),(1567,13651113095329869389874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084422,get4 s2084422 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084422 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc61518269175d 0x122c28785850bfd 0x22cc15280f10c2a 0x8cc2308301060e) (w 0x22645f087330e62 0x59c45a88ad1156 0x154c21284290092 0x1ca43a687610a9e)) (q (w 0xa4c04282910e1e 0x7c00c8b750032 0x200404287028093 0x7c00c82930092) (w 0x1540ee401f937a 0x77661580188093 0x75c5a1801f0952 0x153a287c1b3184e))) (q (q (w 0x196e322837f0cb6 0x1a8c48886d90e3e 0x1d5432d47038d4e 0x1b240bb89570db2) (w 0x1ddc4eb8aa28cb7 0x1e640d981d70a7e 0x25d430d82ac8e67 0xc1a486bf126a)) (q (w 0x6c15280c50686 0x2f3c1798143009e 0x1de4083875f155a 0xc4c381865b0e66) (w 0x1e1c0d983310f02 0x12a43c287990ef6 0x1e242f3877e855b 0x30da287c50f0d7f)))) (q (q (q (w 0x1db641688eb1142 0x2d0c156c2ad0f2d 0x165420f8aee8ef7 0x24444ab86470aa6) (w 0xa641c186dd0dbe 0x1dfe18581b30032 0x2400681f30611 0x1dfa3c3cba3001e)) (q (w 0x9b40cc477f8952 0x50c522cbaf113b 0xe0c36c86a30346 0xd8400c8299010a) (w 0x1dfc47687ff1726 0x23b60f4830b0366 0x221a522c3611489 0x50c0b381a3186a))) (q (q (w 0x12a400c8085148a 0x1fa444b8895101e 0x6cc0f488ed111a 0x15442548c3091db) (w 0x12a460e4aa38a9e 0x1ca437089db112a 0x14fc4eb80191546 0xc2c0d988ed03ae)) (q (w 0x1dec18e8321025e 0x59c61748ed8a1e 0x1ccc0f48a4515df 0x1e5c3c287870952) (w 0xc8418e88ed0f22 0xc2c095812f0ef6 0x5fc1bf450f8a1e 0x255c36c8aad0a9e))))) (q (q (q (q (w 0x5fe36481770d56 0x1cce1a187bf068d 0x107c48886d914d1 0x68454686a70d46) (w 0x122c20d88828ef7 0x1c7c35687070ebe 0x1434083854f0e52 0x22543e388550952)) (q (w 0x19f23dfc7e9112e 0x68c0828101028e 0x1ab442c8093034a 0xa5418b872903f6) (w 0x2a54544854f052e 0x201c42b87c30a1a 0x56a403c4a910c2 0x69242bc6790d36))) (q (q (w 0x1c0c32d8bcf051e 0x201c32dc313020e 0xc4c54448078952 0x12a440387e50f76) (w 0x2be404989be90c3 0x19f439982c7116e 0x51c0a28213054a 0x1dec5e782f30286)) (q (w 0x2004189810702fe 0x23bc43588310fbe 0x84e25488611146 0x1d7c55681451815) (w 0xc343948af90d5a 0x143454a8a890a9e 0x1d7c04988b491db 0x1bac1fb866294d3)))) (q (q (q (w 0x154452e830d15f2 0x263c36c871f0702 0x128c53486a50d46 0x14341ab88ed094e) (w 0x24043ee88690ffe 0x84c45088eb105a 0x77c0d987bf0032 0x1402416c50f03b6)) (q (w 0x179c3e5450181e2 0x27ba475c0191143 0xe24307882911ce 0x22c04781450876) (w 0xb9c0d281a10912 0xc0c399834301e2 0xdcc541871c9687 0xc1a38ec2030c42))) (q (q (w 0x17cc2c485431656 0x94c58b85bf1392 0x23e438e8ba30b9a 0x273415d82af11d2) (w 0x1bc412b87fa8e3b 0xc0c1a38b430226 0x1c764e684810e3a 0x239c44f867d15f1)) (q (w 0x40418182bb1052 0x684045808f01e2 0x2ecc37848298346 0x20a461787fd02e2) (w 0x1b542f0871d0286 0x1c843568707131e 0xa5418b87290e3e 0x2a242a78293052e)))))) (q (q (q (q (q (w 0x23ac2868357152a 0x1c762548019139a 0x9e4414c26f0689 0x27641f38542913f) (w 0xf9e12b834506e6 0x1c74474cc290031 0x23e62f088fa8e3b 0xd1c08981f304ae)) (q (w 0x2a0e4e683010606 0xc1c10f85e511e9 0xf9c47c4b2b8226 0x2a0c1578b2b0e56) (w 0x1c7400c89cd0902 0xf9e0d981df03b6 0x68446981690d49 0xc0c0f980f102e2))) (q (q (w 0x50c15d84611766 0x1b6457a80b082d3 0x1a8c20f806100b6 0x44c0d083a10e56) (w 0x1ffc0d980f10252 0x23ea058c14303b6 0x23d42b585c30bba 0x1cac0b9821f09e2)) (q (w 0xe0414481a28253 0x2a7438c86e10d5a 0x4a40b888d30886 0x2c41818307067e) (w 0xf9c0a1816911fe 0x1f743ff850d06ae 0x6cc00c871d1202 0x2c64e681db03be)))) (q (q (q (w 0x122436a843b16c1 0xd0c07882e70692 0x4a644b83030e66 0x16b411885810d89) (w 0x17fc320835b06b2 0x185436a89ff0c8a 0x222c15282bb1126 0x263c38f89dd101a)) (q (w 0x153c39189110e42 0x140409441698a1a 0x1ca435681690606 0x1c844c7871f0e0e) (w 0x1f1c28684a90a9e 0x1fa4094c895112e 0x77c0d9882d0162 0x1f02118c50f03b6))) (q (q (w 0xc2c2548a8910c2 0xd141378af686b3 0x24d44908349083e 0x1ccc15d87db1836) (w 0x14c2d9435b9512 0x1f6433e85630492 0x7ec15d863b1762 0x19641168c1b0a8e)) (q (w 0x2bac32386450692 0x1cdc488837f0706 0x1ca438f87230dc2 0x1ef43e987c90616) (w 0x108c5f4405384ba 0x153c2a987cb011a 0x68c082810100a6 0x1e1c1ad81430342))))) (q (q (q (q (w 0x1eec1ac8321063a 0x1f243e987bd0faa 0x12a41858a890e06 0x13bc54e888680a7) (w 0x18544498bdb0876 0x259c48886450c26 0x153c399871f0e46 0x1efc2868169063a)) (q (w 0xc2c02987e90f8e 0x27a439940538952 0xbcc0a182a502d3 0xc2c083817f0ef6) (w 0x5fe3ef88970952 0xd6600c85e111f9 0xdfc1a4834504a6 0x17d21adc7290dc2))) (q (q (w 0x154c20f829f113e 0x21421adc89706b6 0xd3c11681fb1816 0xdfc1c181a30c8e) (w 0x1c8c37086ad1222 0x20c447788a30e52 0x20940d1422d84ba 0xa7c2fb808d0b2a)) (q (w 0x22dc21186ef0cfe 0x154c283850b083e 0x414080822d0a9e 0x1e1c1ad81430ef6) (w 0x5fc4358321063a 0x23c441887df1002 0x14c45188ef112e 0xdc2029c30b0952)))) (q (q (q (w 0x5fe240886914d2 0x107c33185c506ed 0xc8418e8b93045b 0x263c4ab855102fe) (w 0x1b6436d86df0d46 0x297428683571512 0x225448087dd0ffe 0x8c4185812b00a6)) (q (w 0x6cc28781df03b6 0x8c6042801882ff 0x2f5a1adc9050345 0x12c071417f82fe) (w 0x60c0c0861b0c32 0x1b6c34f835713ca 0xa2400c404b94ba 0x290c1b8c75f01c7))) (q (q (w 0xdde32884a1106a 0xdc61b885a51011 0x153c1f3c4a10ca6 0x1dbc37089570702) (w 0xddc30986610ee2 0x56c34e870486ef 0x2472211c0c7089a 0x1b8c0ad83a7018a)) (q (w 0x15cc37788190d3a 0xe0436d898f0cbe 0x106c00e82c901c6 0x12fc24684a7070a) (w 0x1d7c556804f0846 0x13ec41a8107061a 0x1c1c1bb85090a0a 0x1e02211c63f02ee))))))) (q (q (q (q (q (q (w 0x10543c444619542 0x154c230875f013a 0x1c7c1c083e708c3 0x171a1f3c4230db2) (w 0x1a8c38f86a5131e 0x13c6586865e8847 0x107c1c483b50592 0xa4c2a984bf0916)) (q (w 0x140608385050a12 0xe161c283890919 0x17740fd85991045 0x98c1c284ad17c2) (w 0x194c309865f0ae6 0x140425084a70ca2 0x141441a8107061a 0xe0411484230a12))) (q (q (w 0x263c4be86d90e3e 0xf9c35286a70d46 0x7ac17b43898c7e 0x56c34d867903de) (w 0x122c027801d088e 0x1d7c55684bf070a 0x5dc3838835020e 0x1c7c230838087cf)) (q (w 0x18021f3c3e70db2 0x1a6c0ad8447018a 0x263c32f85730dd2 0x13c07183810db6) (w 0x41c3af8aad070a 0x56e38389dd106a 0x56c36c83710701 0x129c32886530c26)))) (q (q (q (w 0x141427d83e70942 0x56e1c483770a12 0x1b8c0108587074d 0x15d42fd881905ee) (w 0x107c20983b509e2 0x14242a984bf0916 0x41c1c282930a0a 0x16b40f785fe86e3)) (q (w 0x98c5f184ad0d02 0x1944309865f0ae6 0xe141b884a1094e 0x20d41148107061a) (w 0x1c7c28485050702 0x263c363897d0db2 0x1a9c35184230e8a 0x56e1c4815b0d4a))) (q (q (w 0x7ac00d80c510ad 0x2f3c1798385009e 0x20d4083875f155a 0x5dc383837709f6) (w 0x56c1bf86d90d46 0xa16142801882b7 0x56a1b8c2990031 0xd0c1a4835d06c2)) (q (w 0x199a1c4c17b0662 0x111e30383e79786 0x4c407686510c72 0x94c13680190332) (w 0x56c1018361068a 0x77c1c4817b0662 0x13cc2a1415b8366 0x194451584cb08b6))))) (q (q (q (q (w 0xadc16e82b50332 0x8241ae845b81d6 0x77c1c4848102b6 0x56e0d9817f03ae) (w 0x1aba230c5a50ca5 0xe9c27986f31192 0x842c3843b1456 0x154c0cc8413076a)) (q (w 0x1284098848b0912 0x1c7c17b81eb08c2 0x1a9c35186c712fa 0x41c0ef81b30ebe) (w 0x75c0ef86b1044a 0x864e58763054a 0x118435184a11641 0x136c2a144f18ebe))) (q (q (w 0x75c24080210a03 0x232414d402182fe 0xed428284fb0f1a 0x122c2a7855303d6) (w 0x25f438f82f7070a 0x1d7c35386a30d8e 0x116c010429b820e 0x75c0ef817f0902)) (q (w 0x861a4835106aa 0x39c32884470585 0x9b400c81990262 0x84104820304a6) (w 0x6cc0bf81df0712 0x860ad8349068a 0x20d20adc25310cd 0xdc43c640218042)))) (q (q (q (w 0x1b64211838109f6 0x10a45f143898d46 0x1284223c54f0aa6 0x2411284610d02) (w 0x25943c688c91036 0x8960b389cb0662 0x11845738ba117e1 0x153c26f84a10886)) (q (w 0x50c240822509f6 0x199a112c16702be 0x9a4129801916e6 0xd541a8822504de) (w 0x267c0b383410712 0xe14351871f0d4a 0x50c55686a712fa 0xa1c00c4225820e))) (q (q (w 0x15441fb865c8713 0x129c2518be30dde 0x111c251861d08b7 0x1e3446486810ea2) (w 0x19742b9892e8a13 0xfbc25384a30592 0x13ec53c854f0aa2 0xe241c083550a12)) (q (w 0x17e40f58227061a 0xa9416182f705e6 0x59c0af863f044a 0x1b1c352898f133e) (w 0xe14351871f0db2 0x50c55686a712fa 0xcc4b24225820e 0xa6c27d839f00f6)))))) (q (q (q (q (q (w 0x4b4099854f0916 0x194410883890942 0xcc415282dd05ee 0x1b1c083816703be) (w 0x1a8c38f86a712fa 0xce0d98143155a 0x89e187829d0705 0x89c340845b088d)) (q (w 0xa6e3c688c91036 0x15cc14ec5af0959 0x19741f784a70946 0x13ec53c854f0aa2) (w 0xbac30986c10536 0x6140b381df0066 0x1a944c7899f030e 0xe14351871f0db2))) (q (q (w 0x50c55686a712fa 0x89416381070366 0xce0c381df0366 0x137c32e843d0539) (w 0x10a44cf898f14f2 0x6841d086a5084e 0x179400c422589f6 0x8941aa84228537)) (q (w 0x20d2112c4fb0342 0x860bf80210066 0x2bba019c2531365 0x178400c429d83ae) (w 0x75c01087e285d7 0x41c4c28aac8043 0x137c241854e8a13 0x259c4ab81a10a1f)))) (q (q (q (w 0xe0c36c86df0d46 0x1e0442e84fb06e2 0x16060a182a50a12 0xe0a0adc15b1011) (w 0x1b1c36c8bcf0712 0x56c55686a70d46 0x61c0a185810682 0x19da1c4c1b302ce)) (q (w 0xdfc40486d9020e 0x1da2c0c34906c2 0x9b402e87630732 0xa942c083450332) (w 0x31428088568b5b 0xe1400d8aad009e 0x5dc383875f179e 0x7bc36c81070d46))) (q (q (w 0xd842c0837f1012 0xe242d683430692 0x5ec0d983310902 0x255c28782f28037) (w 0x1b6436f817712ce 0xd041b882a50706 0x59c3f884fb0066 0xd12062c3610286)) (q (w 0x2c0c1b080c5113a 0x4bc00d87790fca 0x8418583270652 0x77c0eb817f0366) (w 0x12844d086528037 0x1a8c38f85e30aa6 0x22dc56780870ebe 0x77c3cc817f0366))))) (q (q (q (q (w 0x6c43581d71002 0x20cc1b083428043 0xc9c194812f0b5a 0x200414e80210616) (w 0x77c0bf81b30036 0x1794466401b83ae 0x44c1838019043e 0x892010c9cd103a)) (q (w 0x129c21388e70592 0xe1c21e84430906 0x29e426f854f0aa2 0x108c4cf871f06a2) (w 0x13ec31f86a50d46 0x50c11881a2818b 0xc940628020825f 0x1afc09782bb0286))) (q (q (w 0x184c11240218366 0x444b286d70dda 0x3c409681130ca2 0x58c0b380210606) (w 0x77c0d983310286 0x199a010c325139a 0x2ebc00c8253043e 0x44c3108009060e)) (q (w 0x8e45228ba2818b 0x193c0968131060e 0x4be19289cb0ca2 0x4c63108a450011) (w 0x1761a2805d0331 0x1741b085a51745 0x194c09881f703df 0x4bc1e68a0d01da)))) (q (q (q (w 0x27344e582bb055e 0x340fa4225864a 0x4b408986530472 0xc0c180835d06c2) (w 0x8411283470686 0x5fc19289cd1396 0x2d9418340218036 0x27340b186f10226)) (q (w 0xd842d28b02844b 0x194c09886f100ba 0x4bc1e68a0d01da 0x272c0eb82bb055e) (w 0x194a02ec325139a 0x4b458182318472 0xc0c180835d06c2 0x84112805d0686))) (q (q (w 0x5fc00d832503ae 0x87c2f288f68043 0x25bc08983070032 0x17619289cd02c6) (w 0x25ba112c08512a1 0x3b4329813103de 0xabc09783cd141a 0xc944e689cb0576)) (q (w 0x4b41188832825f 0xc0c180835d06c2 0x8402e812f0686 0x6e0bf801b064a) (w 0x8610183e70031 0xdda02ec3570f95 0x1694554412f8846 0x12b456241318542)))))))) (q (q (q (q (q (q (q (w 0x128c2ef84210ca2 0x1f4c3e584a1094e 0xd5c1aa83850a9e 0x108c4c7897d0e3e) (w 0xe8435286a70d46 0x112a0f7c107155a 0x1a0422d423184e2 0x108c32e83550ae6)) (q (w 0x194430986a5131e 0x1a8c38f854f0942 0x1b1c18782f2853b 0x1f6214ec6a7053a) (w 0xd5612982c985d6 0x2794187830d0cf5 0x128433a86510c26 0x97400c88ed011e))) (q (q (w 0xdc61ab84230ebe 0x290c39482851549 0xb7432884a10a9e 0x24c00c4285854a) (w 0xa741c3c75f06ef 0x1f24152810706a2 0x108c1c343898f7a 0xdc21c3c7cb0712)) (q (w 0x24c44c88131156 0x4bc1b8c75f0032 0xd5c0a381450846 0x215a1c3c1ef070e) (w 0xa72046c08d0122 0x2340d28a5b061a 0x1ccc16182a5016e 0x1ef43e481070662)))) (q (q (q (w 0x1c7c38384be8123 0x1284046854f018e 0xb7414e86510ebe 0x2361638107054a) (w 0x105420d84a11591 0xb9c21186510ebe 0x24404683430692 0xcc43e487bd0f96)) (q (w 0xdc2046c1ef020e 0x290a048c3570846 0xb9c32884a101c6 0x24409782850686) (w 0x51c0a284230ebe 0x41c0f7808d06ae 0x178c0658864811b 0xd5c286809190b2))) (q (q (w 0xd541a240b78f86 0xdfc3ea83490ec6 0xbcc0bb86d914ba 0x242071c2a5020e) (w 0x32c457409186ae 0xd5c00c812f8bca 0x1fe20f7c1b3071e 0x23aa142c5e50196)) (q (w 0x179c09741ef83de 0xa762cc88ae825f 0x1f3a163c12f0031 0x14341aac7bb0a7e) (w 0x9c45b943719436 0xddc45b438984f2 0x29343af443d968e 0xd5c28682c688b7))))) (q (q (q (q (w 0x1942163c1b311d6 0xd0c18182e7025a 0x23a2241c3250e66 0x26f40bf801b058e) (w 0x5fe14c82248037 0x1e5a00dc01b17ad 0x2a8c2a782258952 0x1f7456b8844895b)) (q (w 0x240456788448a1f 0x15ce256850f0a1a 0x179c2c0c5e5115d 0x2ae42f188e28b5b) (w 0x15dc1ca8579115a 0x199c3038b8a8b5f 0x641f3820f07ce 0x20d21f3c20304a6))) (q (q (w 0x64278c08509e2 0xf9c4e582b70ec6 0x128422d88348b67 0x13c43b182dd0ca2) (w 0x20a22dc9cb010a 0x1f406381eb0b0e 0x12fc1c2848b0102 0x89c3af8aad05ee)) (q (w 0x1b8435686cb0e0e 0x153c08387290e3e 0x1ce203ec4a1106a 0x116c03e865108f2) (w 0x13d41f382a50b66 0xd140d989bd0d7e 0x6c0f4818d0312 0x262c3b6889480fb)))) (q (q (q (w 0x21461e84a9094e 0x6cc03e84810032 0x20e4c58c328103 0x1b0a063c4270dc9) (w 0x240408384a90626 0x2040f5c89710d6 0x6c27a82a500fa 0x1f603e82ad0366)) (q (w 0x26f404682b7070d 0x2152040c1df0366 0x6cc040808d816e 0x139c26d84f503be) (w 0x6c03e81df0a62 0x2184615408191d2 0x1f40ef87bf0032 0x13d4152808103d6))) (q (q (w 0x6203ec1b30036 0x1f8a040c7bf100e 0x29c400c407d80fa 0x75c29f8530816f) (w 0x6340c4834283d7 0xa4c52189bc844f 0x1ab43af807b1496 0x13d40d9854f0e52)) (q (w 0x14d447481b3011a 0x194425084730266 0xd0c334834903d2 0x14c427387330412) (w 0x6c0f5807d044e 0x20604081dc811b 0x20448082130031 0x89c0d9808d0f7e)))))) (q (q (q (q (q (w 0x20600d81eb00fa 0x1ffc4f8831313c9 0x20043f487e503de 0x19a430780810ffa) (w 0x1ccc1a182090692 0x89c29884e509ce 0x7ac27a81b300fa 0x9bc2fa407d8036)) (q (w 0xa4c04e87910ec6 0x1b642a88383083e 0xbcc364817712ae 0x56c1528107168e) (w 0x26f40c68189068a 0x7ac27a81b303d2 0xca4193830b0036 0xddc441408180fa))) (q (q (w 0x23615280e3168e 0x23442a80910f85 0x23421e886a811b 0x2040ef853109ce) (w 0x6c27a81b3054a 0x1f419483270616 0x1ccc27385308103 0x6c1938081044e)) (q (w 0x214112408180fa 0x1b244ab80190a9e 0x2360838b4705e6 0x77c04680830f01) (w 0x7ac27a81b30902 0x204152830b0036 0xddc5a3408380fa 0x7a40298869116a)))) (q (q (q (w 0x7ac0d982a50106 0x1f4095830b0036 0x139c0b440818102 0x2da041c2270a62) (w 0x2c0c19487ff0952 0x6241a287790066 0xce0d9818d03be 0x2a2425481ef0ffd)) (q (w 0x1fa43f280330f76 0x20c16b80811002 0x13d40d9807d0616 0xf32019c01b03d6) (w 0x1aec448407d88f2 0x1ca435f85e1010a 0x2e8c12980190a9e 0x128409683070472))) (q (q (w 0xc9459c86510c9e 0x1f427a81b30c7e 0x6341a281df0066 0x12b203ec01b0312) (w 0x21414c82910e52 0x1afa040c4a90f2e 0x6c0f581b3003e 0x2252046c1df0066)) (q (w 0x13d404684a90102 0x6c01981df0032 0x94c60f40818366 0x24da046c2af1726) (w 0x12a43bf854f16ba 0x77c27a81b3011a 0x6c0c4818d068a 0xaec04083210616))))) (q (q (q (q (w 0x308a046c03300fa 0xabc046880f04a6 0x6c0c4818d068a 0xcc03e80810642) (w 0x23a416389bc80fb 0x2c4094408180fa 0x7a401981b3011b 0x20400d81eb00fa)) (q (w 0x255c11685508123 0x297436d86df131e 0x225448087dd06ae 0x4ac19080531726) (w 0x13d40d980910616 0x1f40f48033055e 0x1f6040801b03d6 0x7a427384830119))) (q (q (w 0x1f411380830a62 0xcc00d81eb0366 0x6c0f587e28067 0xb745c5401b8066) (w 0x6e00d8bd68067 0x229a03ec5ad0031 0x153c2a984fb084a 0x11cc1e984d68103)) (q (w 0x62041c6510c9e 0xa842fb408d9282 0x94c4a040918b4a 0x2c64ac893e813b) (w 0x2de4938a970f41 0x38e4938a1f0f49 0x12043d480fd0f39 0x4ae2f387a68253)))) (q (q (q (w 0xf32099c253162d 0x16645c5865308ea 0xf041298bae82b7 0x1794457815b0646) (w 0x5a60b382af1282 0x13ec2f085e50069 0x226440988a71166 0x63604981a482ef)) (q (w 0x3411741eb81f2 0x18c4193865083df 0x6642e780768427 0x9bc00580e704b6) (w 0x39e60086730586 0x896007800d02e5 0x32113c9a31125 0x153a116c99906c6))) (q (q (w 0x24444ab86451422 0x1d8a117c6dd0dbe 0x276a156c29f0542 0xa6437082910616) (w 0xc8418e87868523 0xbce1b18b9e858f 0xe161af802d0cdd 0x1be2163c2c70605)) (q (w 0x19bc339861309ea 0x12c425980c6870f 0x68c2a7855102ae 0x40c07f86a312ae) (w 0x28145ec86d90dbe 0x39c1a140c7810a 0x14741b281671206 0x2d52073c1e91602))))))) (q (q (q (q (q (q (w 0x16642e485f10156 0x179c4a085e5115e 0x824137891682af 0xd044cc825a87cf) (w 0x19cc2738342887b 0x169415085f288b7 0x2e840f785bc8907 0x3061b180c0894f)) (q (w 0x12042a1815701cd 0x20a2073c0190036 0x17244a044bf86c6 0x2502298c01909e3) (w 0x252445745358182 0x16ce2f389410bca 0x171e27e84a10069 0x229c3e588b30ed2))) (q (q (w 0x17843b188991026 0x16bc2f389410bca 0x14d42d985cf8902 0x177600c853116ee) (w 0x118230cc5b30031 0x1f2c4b588b30b8e 0x7bc44c8813114e 0x16bc2f385e50bc2)) (q (w 0xd8c30c85c78902 0x17741a1849d068e 0x75c00c801b0366 0x2f5407381a90a7e) (w 0xd8c5cc40e78032 0x17765ff8482893b 0x240c10984d31311 0x14d629a80188c33)))) (q (q (q (w 0x12b625684fd0a1d 0x12a421286fd1409 0x143e469885d0f1a 0x18763cb83130f01) (w 0x1e2425689591409 0x18ee42c88b5114e 0x10142d4859d1571 0x14bc3b186070722)) (q (w 0x19bc23c82dd0ad2 0x19664c983430ce6 0xe041bf82990c39 0x1ca437086590692) (w 0x14c431d850f095a 0x14d44de80190902 0x75c0d481db17aa 0x6c24081b30a86))) (q (q (w 0x96a29ac0e70032 0x12fc279806b0b72 0x19c41a186730716 0x2c0428e836502ce) (w 0x1876049875e8717 0xa842a985950839 0x17dc30e8b6c883b 0x191c2a98595083e)) (q (w 0x1b7c351891112ae 0xc4c1bf86d90dba 0x2fdc1e0461d8952 0x2bdc1b1835f0156) (w 0x22bc18984a9070e 0x25042f28859116a 0x6429881b30bce 0x96a055c0191376))))) (q (q (q (q (w 0xd044cc85c905e6 0x1b641bf834908b6 0x296c3af82a50d46 0x217c4c88093020e) (w 0x2ac3f988891152 0x14d429f838b03d2 0x6400d81b301ce 0x1ac2dc83ea8157)) (q (w 0x30043398a1709e6 0x14741b281670ce2 0x7cc18040e79602 0x116e004800d07d7) (w 0xc944e5811317a1 0x39c0ab81e889e7 0x150c0558325139a 0x14d600d80190902))) (q (q (w 0xd144a080c10b8d 0x171e15782bb0032 0x642e383630b9d 0x645ea82af0576) (w 0x14fc0d481ab0606 0x6cc192853503ae 0x2eda29ac0ab0036 0xaec00c85c789e2)) (q (w 0x22ba2e7c303055e 0x16bc2f385e5177e 0x12042e783630cb3 0x12fc5db45cf8032) (w 0x264c1a187630576 0xe6c297897a897f 0xd8c25f465f8732 0xc8418e87870cd3)))) (q (q (q (w 0x6a40d5865f0b9e 0x6c240854303ae 0x19ca2e7c5350156 0x19e6273867789e2) (w 0xd0c15d82af0b8d 0x2fda2e3c0190cf2 0x17941e088af0542 0xd7c34dc5e71282)) (q (w 0x171c34fc3630d3b 0xe2c0f4801b0032 0x173c29f801b0a6a 0x19e425f401b8156) (w 0x12fe10186688157 0x18e4304809d0681 0x11c012849f08e2 0x80c104813d07ae))) (q (q (w 0x150c2628651129a 0x13ec212819e804b 0x207c3788011102a 0x3c408a896f12ca) (w 0x57c0c28543004a 0x2240b3836102c6 0x50c19881b303d2 0x11f407740118352)) (q (w 0xd5c0974025819a 0x33645b88830f96 0x2e9c16186070b85 0x17d208ac341163a) (w 0x43409e80a9014e 0x276413c806902e6 0x940d48253022a 0x1944046820903be)))))) (q (q (q (q (q (w 0x440d48543098a 0x108c0d140258032 0x1f341ab850d0126 0x221445288c50fde) (w 0x77c012853d1176 0x6cc0a181a90022 0xa72008c0190036 0x2741a240258bca)) (q (w 0x46008801906c2 0xd5c212829912d9 0x23143c587cd13ae 0x14fc45d8885114a) (w 0x44034c1e90a82 0x4600c801b0366 0x33204ec47d019d 0x640d980a98bce))) (q (q (w 0x2c1459140cd83be 0x22a43e8809306ae 0x237c3f98889118e 0x13143288613019a) (w 0x640d9854313ae 0x17d2066c1db03be 0x14f45f2410d8dce 0x6c00880cd022b)) (q (w 0x30142a840118032 0x263c4ab86130cba 0x1b6c36f88af157a 0x1e2427d89db0bca) (w 0x33613288b71106 0x616212895b13b5 0x642a1838f0199 0x67c29e883e833f)))) (q (q (q (w 0x6c0d981d717aa 0x4409a830b0032 0x1e2c4eb8184826b 0x14fc45d8885114a) (w 0x6cc09a81e90a82 0x4418580190036 0x107c44f810c826b 0x255c0d185510286)) (q (w 0x297436c86df0d46 0x1fbc3e6850d0126 0x82444288a5118a 0x1860308172821b) (w 0x14f4054c9d70151 0x43600c81b3021a 0x2714049835b14b9 0x222445487d10a7a))) (q (q (w 0x43445d88df0fe6 0xc2c09a81df03b6 0x6400d81b30022 0x4361ae8b2c8023) (w 0x4d63b181ef068d 0x2534012c5e70049 0x61c1a341858032 0xca43b181ef0682)) (q (w 0x131435c8185064e 0x4540eb80110a86 0x6cc03480190036 0x2a2008c0190036) (w 0x440ef8bd5022a 0x4600c801b0366 0x13ec034c313018d 0x226440988ab0f12))))) (q (q (q (q (w 0x1fb442c8883116a 0x179c2a08265116e 0x2a60d98be517aa 0x51c08184210dc9) (w 0x68c0d28551028a 0x12c425986a312ae 0x143454486d90dbe 0x261c3e6809314ba)) (q (w 0x216c46287ef1186 0x22f440b8885114a 0x3fc02540c79136 0x1a8c0d181a1011e) (w 0xc4c0a58a5d0db2 0x22d444c88130f96 0x22dc3f688591106 0x14f44eb85e704ca))) (q (q (w 0x77c0ed8bd7018e 0x6cc09180110152 0x2f92008c0190036 0xa8a025c0190036) (w 0x2dcc3b481890182 0x179427888af0ce6 0x64054c3651282 0x13142a081e9071e)) (q (w 0x19da063c0110096 0x22ac3c4806909ea 0x220c45a88991026 0x1a613287ed10b2) (w 0xd941c585430bce 0x3fe00c81b303d2 0x230c21280b11409 0x2214452885b0f16)))) (q (q (q (w 0x31c07f85410a7e 0x4400c801b0366 0x2dca058c01917aa 0x13c434d88af053e) (w 0x131410980c78bca 0x4565fc8b2281ff 0x5160f78225068d 0x3fe5f285e701fd)) (q (w 0x1bba0a3cbfd0ce5 0x4f20c2c50b0a0e 0x29bc17480a717a6 0x2edc2fa8c1516d6) (w 0x305c25082cb0866 0x22bc1c386730cde 0x6cc4a085e509e2 0x14f432f88b50a7a))) (q (q (w 0xc4c34f81df1152 0x179c42c8883116a 0x4405880ff107e 0x88a008c01b0032) (w 0x13144ef80ed185a 0x253408b83070472 0x2a41e640a7864a 0x13140f48651014e)) (q (w 0x6c4528541172e 0xe3c00c8011064a 0x162c22e849e8037 0x4f401e822313be) (w 0x19441838239013a 0x131408b894d0576 0x77c025853d172e 0x4419289cd0036))))))))) (q (q (q (q (q (q (q (q (w 0xaec2b38c108037 0xd4406482a8813b 0x18544b185ff0bfa 0x22bc0f8809d1166) (w 0xcc44a085e50bc2 0x1af445b88b505da 0x12cc21388190d66 0x1d3404085510962)) (q (w 0xa6427d82910e52 0x1e2413287ed116e 0x14f445a88991156 0x45c2f385410112) (w 0x20600c8bd50032 0xe1433982cb176d 0x25042f284f1115e 0x179c00c853d014f))) (q (q (w 0x440d9808106ca 0x12c2a081e90036 0x2c8a040c9bd0032 0x1b5414487710d5a) (w 0x22bc04e88b31622 0x22dc1ab89410bca 0x22d413287ed0f96 0x2a629e89d70a82)) (q (w 0x1a6a058c1170bce 0x13c4053838506c6 0x4f629e801901ff 0x4f20c3cba3058d) (w 0x640d980b10bce 0x77c008804b0036 0x5fa008c9bd0102 0x118200dc34d020e)))) (q (q (q (w 0xa0c1c0404b8652 0x1a8c36786d90672 0x6c45b40818d4a 0x6e42c886f0f12) (w 0x21ba058c83f0bce 0xdc417c413d8bce 0x1fb445b88af03ae 0x6260d985e70bca)) (q (w 0x6cc058813d17aa 0x41c1a4817e833f 0x13c442c87890ce6 0x88e28e81a98bce) (w 0x674112c54303d2 0xa760cf883f0366 0x107c3e58b7b114d 0x20140eb853f0532))) (q (q (w 0x13c43f18789115e 0x4f4161c5e70bca 0x4400c819f053a 0x4ba0cfc01917aa) (w 0x179c45b87cb0a1a 0x55c09e89b5053b 0x2f540ef80190366 0x55e008819f0032)) (q (w 0x6cc0ce82250161 0x30e450240b1907e 0x1ffc3bc87f30952 0x179c31d419f8112) (w 0x67c0eb853f17aa 0x90442e42258366 0x75c29f82990f86 0x214c3f287811316))))) (q (q (q (q (w 0x64058822510be 0x2c60ab8011107e 0x1f2c274808114e9 0x4f42f387cb0696) (w 0x55e41f8a85020e 0x2c40ef81db16ea 0x26f400880190366 0x89609e80188163)) (q (w 0x2040d143478022 0x86c3ab8762870f 0x18e428c85d307c6 0x1c6c18383031722) (w 0x194c55b812d0996 0x22bc2cf85991716 0x272c2f389410bca 0x640ce8543064a))) (q (q (w 0x76c161412d8162 0x6262f381890fda 0xb0e453814f0f95 0x641a3812d0311) (w 0x8fc151412d97ae 0xc042c48b548313 0x82416e85eb0546 0xd1e3378637040a)) (q (w 0xd9c253821b0589 0xce21a3c34706d2 0x2bca1f1c6cd051a 0x20449d8289051a) (w 0x111a210c34d02b2 0x1a8c4ab81a315ba 0x5fc36c86df020a 0xd1a211c34d167e)))) (q (q (q (w 0xf042f583210ace 0x13c428e8af114fe 0x2243c48423116e 0x6742a181b303d2) (w 0x25042d780b1027a 0x22bc45588131132 0x179c45a84a90bca 0x4441f812d0032)) (q (w 0xa2414689468163 0x13a41a580810346 0x179c05881df0f96 0x6409e819d0366) (w 0x303445840b18022 0x15d42b88640888f 0x640588bd488bb 0x1e2414c82408163))) (q (q (w 0x14fc0ed87cb114e 0x1fb443784a903ae 0x20fc00c85e7116a 0x2f54058812d0022) (w 0xb12058c9bd0032 0x2ac42f584a7175a 0x4b62e48a7f15e2 0x184c45987451649)) (q (w 0x2af41f085630d4a 0x9944578bc3127a 0x25042f2804b10b2 0x150404484c50bce) (w 0x127c0188b4483af 0x194418380dd0472 0x45c1928b97129a 0x37600c84c503ae)))))) (q (q (q (q (q (w 0x1e2450289051279 0x22442c88b504ca 0x76e2f381d78a82 0x276c165830b068d) (w 0xd2427886d90ce6 0x24f404088b70d46 0x1e2445781590842 0x25042f288ad04ca)) (q (w 0x1504044853d0bce 0x4f406e81db068f 0x7a400880190366 0x645ea80b10a82) (w 0x22dc31880c683b7 0x9944578421157a 0xce20f4c5e70bca 0x1b7c36983810502))) (q (q (w 0x2e41fc83b88503 0x24242a8854f08d2 0x1aac4ab81810306 0xd2c27e82810d42) (w 0x22ac13282c30f96 0x24c04588991026 0x992045c53d011e 0xd2c04040b98bce)) (q (w 0x22c35487cb0303 0x5642f3808b8a7a 0x640d9813d0172 0x76c0ef80b10022) (w 0x645ba801917aa 0x464de80b10a82 0xbdc1c082a513e5 0x1a9c35186c70db2)))) (q (q (q (w 0x60e2cc86528163 0x314479843f0ded 0x17941a182af02b6 0x272c4e680190bc2) (w 0x41c42e40c5864a 0x16dc2c741db9172 0x107c40285991282 0xd1405088b5115e)) (q (w 0xb3c1898211042a 0x5fc5ec80b10692 0x71442c81070ebe 0x22445588131132) (w 0x2c63c48299033a 0xd84180821b0781 0x3140b488af06ba 0x59c45680190bca))) (q (q (w 0xc944e680e7064a 0x191c3988a66818b 0x248c1858321083e 0x22d41c584a9003e) (w 0xa443948761018a 0x2243c481670162 0x6742a188a5115a 0x153a00fc1c50032)) (q (w 0x10a40c286eb0946 0x28434081fb084e 0x1c7c1a78353061e 0x41c351817f17b2) (w 0x1f2c42c875f0532 0x204c45580890f12 0x7140ce88a51132 0x248a050c01f0032))))) (q (q (q (q (w 0xb42508a0d07da 0x16645c58653156e 0x25042f288af0b3e 0x641488729064a) (w 0x13c451e40b1838a 0x1bd435186d90702 0x13d44918429030a 0x22d455185730952)) (q (w 0xa6414887290162 0x22ac04487890f96 0x28445288991026 0x71400c819d003e) (w 0x19841fb84c8803f 0xbcc0f740a18cba 0xf9c3b140b18682 0x2f3a058c9930162))) (q (q (w 0x26fc35382870d8e 0x3160e281070ebe 0x246a073c979179d 0x252405884a704a6) (w 0x264c48f82130163 0x1944205871a82d3 0xd7408681950322 0xe0a086c0eb064e)) (q (w 0x2572073c1c501ce 0x6944df86a7050e 0x2adc5064185838a 0x16645c5865309a6) (w 0x644504896a8323 0x22b40b3810d018e 0x4362f288af1282 0x1f2c14e8357116d)))) (q (q (q (w 0x77c30c80c683bf 0x39a086c8ad021a 0xc4c0628289051e 0x22940e2810d116a) (w 0x674008854310b2 0xd12062c01f0032 0x33a073c36304a2 0x84609f813708ee)) (q (w 0x84e01e811315ca 0x2b20a2c7630289 0x8565d7807304d2 0x22b45d782510781) (w 0x854004428194ee 0x29dc01e8621004e 0x167410d8246804f 0x1042f288af0542))) (q (q (w 0x273401388150502 0x24a2013c167115a 0xc845d783c104a6 0x59c53b88ad004e) (w 0xd8c05540278032 0xc9418e88b500a6 0x44c3108213030e 0x5bc40a4053915a)) (q (w 0x4342a140ab82e2 0x67400c81c5003e 0x39c34e410d8022 0x43445a871d0b8e) (w 0x14c05589cd102a 0x7c06288a5004e 0x150c0088019038a 0x2a2445b40e7833a))))))) (q (q (q (q (q (q (w 0x22d41e084a9097e 0xc2c1928321063a 0x1f2c02980ab01ce 0x3142a188a5004e) (w 0x640ce8011003e 0x186c4ba401f838a 0xe3c00f4027862e 0xd7c1b18134803f)) (q (w 0x2ae16e876280a7 0x2b9418380230421 0x6c00c40238226 0x204556401b838a) (w 0x21bc42c88b7069a 0x7c41f8019038a 0x2f0c37b40c58286 0x240078ba1001a))) (q (q (w 0x10c5b7865081cf 0x1442086cacb0e36 0xb9c0ca4135853e 0x25ac0c88b8b01d6) (w 0x4bc2cc84f5026a 0x22dc4a088af069a 0x442f2801b10de 0x7c41f81c50032)) (q (w 0x2bc4063401b818a 0x150c4a0851d0446 0x20fc0e28019033a 0x194a00dc38f0036) (w 0x31638d839d0b46 0x4be0cb8c190325 0x5be2fa81890be1 0x167c2d38763154d)))) (q (q (q (w 0x6520b8c3251396 0x5c41ce80ed08f2 0x1c6c1b686530ca2 0x5c619289cb021a) (w 0x108c25080250ca5 0x640ce80890f12 0x22ac4098899038a 0x16020c4c8b710de)) (q (w 0x5940b0881517ce 0x3b40c94213864a 0x272c06241938a2e 0x8c40cb4215864a) (w 0x84c0c982150a36 0xc944e5801900e6 0x58431081fc8327 0x4340b883c102ca))) (q (q (w 0x4da0b8c3251396 0x188401e800901d6 0x5940b088150226 0x5c428d8075025e) (w 0x442a181890326 0x272c00f883f033a 0x19ca01ec01b064a 0x4be1b4852b0bb2)) (q (w 0x25020b0c76308b5 0x150c28e89cb025a 0x7c00c819d007a 0xfaa00dc01b064a) (w 0x8dc183403d83ee 0x6e1c7801a825b 0x21643e581811559 0x7140ce886f09d2))))) (q (q (q (q (w 0x7c41f80190bce 0x7140ef41658036 0x68a0b8c0190bce 0x21bc27487cb0302) (w 0x6060e2819d0bce 0x62600c819d0112 0x31c45786311715 0x6240c9c5e70bca)) (q (w 0x6c0b2832502e2 0x196a00dc01f0032 0x216445b88b50952 0x20fc00c81c50bce) (w 0x5c627a8af082cb 0x250453f8af10d35 0x150c28e81c50352 0x59441f8019033a))) (q (q (w 0x71400c819d02ae 0xaac2fd833482af 0x191c320848906ea 0x1b3c488897d08ba) (w 0x7140d286a50d4e 0x7141c341658952 0x6a611783828313 0xe040c483e30db1)) (q (w 0x93447d41fd838a 0xed456e8be28427 0x290c4a8848b011e 0x255c49186d90e0e) (w 0xd340e283810dbe 0x7ec1258334811f 0xc5c18c8303054a 0xeec48941fb8616)))) (q (q (q (w 0x19f456e8be303f6 0x248c04780f1020a 0x5540a886cd12ae 0x290c0fe86d90dbe) (w 0xd3425481c50702 0x25f41d1848a811f 0x6940b286a7049e 0x1abc33e872f020a)) (q (w 0x12a42f281c515f2 0xa0c1448297052a 0x6240aa8151004e 0x7141a6808f0512) (w 0x19ca013c4a905da 0x23e1a4834b1666 0x248c34d841f02dd 0x13a44ab8a7f15e2))) (q (q (w 0x290c0fe86df09ea 0x25040e2819d0702 0x6427885e710de 0xda41b383c082cb) (w 0xa240a38bf70302 0x13c404781650526 0x22bc2548027116e 0x226440988ab116a)) (q (w 0x17944a085af10de 0x150c41f80190bce 0x67400f801b02ae 0x33413880b08037) (w 0x25ac2e681350be6 0x25341858325064e 0x250426285990096 0x179c2f288af115a)))))) (q (q (q (q (q (w 0xfbc024401f8032 0x182c21d84dd09be 0x184c30a88b30ace 0x154425984b10142) (w 0x22ac44c84fb0a9e 0x1b6c4c786d912ce 0x190a013c6df12ae 0x305c30984331356)) (q (w 0x22d445680690cde 0x1a6c0448b228093 0xd941af83630f96 0x9c45b84f10092) (w 0x1b6436e86a31222 0x9944a085e1033a 0x179c45a85e5115e 0x13845f785508093))) (q (q (w 0x267c38f84b30962 0x68c35286a30e06 0xd4452a8af902a6 0x1a614b81c509f6) (w 0x22dc2788433088d 0x10d40c2810300d2 0xd2414982890f12 0x1241bf838313b6)) (q (w 0x17840e288590626 0x22ac409889904ca 0x22d42f288af115a 0x2f9c40a40498bce) (w 0x9c1c1830b139a 0x29c05488b7087e 0x9944a085e10a7a 0x179c45a85e5115e)))) (q (q (q (w 0x1f2a047c1170032 0x3fc1b280891646 0x1b6401386a3116e 0x67404783490702) (w 0x25042f0853d038a 0x22d42f288af04ca 0x17fa047c0190bce 0x1a41df80010552)) (q (w 0x2bb435e861506ea 0xa5414b86af0e5e 0x1d9c3a18b968003 0x41bf86610616) (w 0x2bb430a86b303e2 0x13ec0138aeb1166 0x1e2407f88b7013a 0x45c04782990512))) (q (q (w 0x7c45a804905da 0x226440988ab115e 0x17942f0894104ca 0x14f40e280190bce) (w 0xec2000c3310036 0x7e1f4849f000a 0x2efa013c59d0bed 0xb1a024c1870642)) (q (w 0x7a406e40698576 0x179c43788b5098a 0x2d7a047c1c50032 0x6a050c5d106d2) (w 0x2aaa047c001011e 0x1794053c8af09e2 0x5641a6808b116e 0x71443788ad03ae))))) (q (q (q (q (w 0x179c1a480b90c7e 0x62414481fc8153 0x2c62f3886f02b2 0x2a600c80b90152) (w 0x7142f280a7068d 0x71404588b7115a 0x2e40ac83490c7e 0x8942f3834d0032)) (q (w 0x6c000808f0152 0x6405c80b10032 0x645ea801b0002 0x94c2e6827c8003) (w 0x8d42c7401b80e6 0xb2c33940738486 0x1fb429f88a68117 0x64053c5e7011f))) (q (q (w 0x2052058c0010153 0x57421f81b1021e 0x7340ef40b98212 0x250443780b90f96) (w 0x2a543e540cd8bce 0x22dc45a80b90952 0x3762f38941114a 0x94c4b580330321)) (q (w 0xd142f38941115e 0x179406681af0686 0x159c0158a908067 0x22cc2218a288057) (w 0x22d425483130056 0x25044528859115e 0xd1415285e70bca 0xcc06e81af0686)))) (q (q (q (w 0x2c400880190a02 0x6409e80191852 0xce0e681a88057 0x3fe3f2853f10b9) (w 0x40e0e681d50eed 0x2014339872d02d1 0x179c2f284f1115e 0x42600c89411326)) (q (w 0x1794278808b115d 0xcc3e5408b8bce 0x22d405c84a90626 0x22c4a04033914a) (w 0x6405884db0173 0x25042f380328163 0x2edc16e866e8067 0xcc0d7834309e2))) (q (q (w 0x643f181090162 0x6454280110002 0xae00c802b027a 0xce2a184db014d) (w 0x179c2f2815b115d 0x8c0fc8b148163 0x44405883028047 0x42619280330163)) (q (w 0x94c0fa86211745 0x59c1a183450572 0x1eec3cf843f0a86 0x20043ff84a9152a) (w 0x43e08487ef0fee 0xf0206ec1af01b9 0x4442f386590642 0xd141578253022f)))))))) (q (q (q (q (w 0x250406e81478686 0x8a06ec109021e 0x14fc0ae816b067e 0x51c0888303139a) (w 0x400c87e3064a 0x1a2011c08d0022 0x81408b40698a8e 0x8c034884f030e)) (q (w 0x264c3f18111011a 0x44000801901ba 0x8e00c802b027a 0x8c015c54116e9) (w 0x1f8a011c0010032 0x172c56840dd8002 0xc4c25486468213 0xd142db8ab8821f))) (q (q (w 0x6bc2cc8b73086a 0x17940668789115e 0xa6414980cd8bce 0x173415b8762828f) (w 0x159c2ce8ad9105e 0xde43414153956e 0x54c45981770c2a 0x12a40848435073a)) (q (w 0x1e2445784fb0626 0x229442c88b7116a 0x2e1c14c85e70bca 0x54c1ce41578526) (w 0x56e0ab80a682a7 0x4245c3843502a5 0x8c0a3815a82a7 0x14fc00880010032)))) (q (q (w 0x10ca0a3c08d01ba 0x2d5460685c9079e 0xa4c0a3899302b7 0x6409e808d0046) (w 0xde41bd8682828f 0x13ec30a84a9006a 0x204c45b88b3116a 0x179445288a71132)) (q (w 0x1a42d581658bce 0x14fc1498b870222 0x4f41498299019a 0x640118033011a) (w 0x3360a380110002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123155570499615),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,15033704601),(12,46),(13,71031328720401077758042257),(15,4665494015986939928317479913848982),(16,1121524965243797677),(17,67706782563295022239137840),(18,16712015919),(19,127007553093801),(20,136903225057464),(21,14428790814),(22,134702725259445),(25,1008923974878748702),(26,1282437145588709876344517400990511179273355296),(27,8671014675116466012365),(30,828762946549137542),(36,69823878640316193571020950),(37,136903694557337),(38,309514329630174497402702397472),(41,9335079425928473149594),(46,702630266581557309),(48,8043492070650799079567),(49,29319845722916825407619104),(52,601709891897159250223108923542),(55,534854176828936409132123234440),(57,127008761127081),(62,230),(63,70124486732194071539032209),(64,86742825904327641916506138),(65,75264635291046463315312792),(68,86871082655759),(69,9335147005213731684399),(70,234),(71,6040436766),(72,136903157686417),(74,5866758253904959512715),(75,10604380303),(76,9335142501614104477897),(78,623996742166823858299408408726),(80,9335174031210683146397),(81,1053941280395296874),(83,6040182814),(84,737310),(85,1103507265045233832),(88,623997042332013715730078048303),(91,1116992773347090489),(92,1139544311018782767),(95,1058470170803519626),(96,1139539910891774106),(97,1053922586415644775),(98,9187505485984321437849),(99,9335173996570026295343),(101,616563959642325039907743432736),(102,623989487541783302179725516858),(103,116560246309013),(110,123155906764865),(111,1139547606466412574),(112,139104597401788),(113,136349642858551),(115,75264044806062377453027430),(127,100061598367774),(129,702640713217089569),(132,129206375022737),(134,5050884553629186086372936617500817),(135,113643491624268673533354039),(138,264946977058585738679398146062),(139,529894860848528815050036813871),(140,68915560944106289157628051),(148,6715326495140123959319),(149,10200932376),(150,828762948092739721),(151,139101979648157),(152,76171514141192227017531537),(153,129207784399021),(154,129208186937489),(158,12482723887),(162,564566551271195428713596698780),(166,9335174031210079281335),(169,601709892007974837497862946961),(171,2810231494173338558159616811927502357350719535),(173,1139539913643360432),(176,68915560944110687472648338),(178,41875712504035428977712010097213186095),(182,842260551895662682),(184,139103992979549),(186,981886983952629915),(191,19647258389713345988182033),(193,136904701575352),(195,68915671624570731414888598),(197,121508115734677),(198,10551893420373096783894),(200,623997044103112833032789590169),(201,1139547607271612463),(207,41210611520316186987905509612356632606),(222,36573216146123571549315086),(236,9298212982471314383049),(237,8043744286519219970071),(238,2031736),(241,4464548965583463874585),(245,86441406191725022686732313),(246,32947139636541134836424714),(247,1026919682631098536),(249,91819019944070),(250,94018043199622),(251,98416089710726),(252,124804368777350),(255,95117554827398),(256,99515601338502),(263,16242262243),(264,55617192357313042611093640),(265,1117021362931564587),(267,127008761258150),(270,8744797146709144993927),(272,100066833784966),(274,1523770),(275,104581012035178298371211290),(278,76472970648195005167239307),(288,29319808829428677921341469),(298,136904835391622),(300,102266125508746),(301,128654404575370),(306,14429143118),(307,12765628834750780792858),(322,41375426299037213175022378426036387870),(325,19647258443769736931434535),(333,103),(334,623997041187923705114673930272),(342,1026919683100909713),(344,828762948898046099),(351,1094477525801844870),(352,837769598330101906),(353,981870485908709403),(354,8929061902373466046630),(355,68915671624574030218207382),(356,15704752156),(357,8966180598543021744346),(360,114859759342597481028821024),(365,15705358563),(373,107),(375,71637525804319498481320090),(376,18136064262251954405982246),(380,616563959642325039907743424544),(382,1121523315237912727),(386,1094503917571203273),(413,11806461196059701379097),(426,85767947010076),(428,16913350780),(429,1445673074652561422),(439,138551150198940),(440,9297861643417470869534),(443,5301854223),(450,1139540460647669941),(452,136904701354157),(454,129206576324753),(455,79),(464,29319845686869884500394006),(466,9335174031210683580598),(467,12027736546106405347334),(469,12618009843415447429145),(475,139104597016749),(480,98967590600782),(481,129207784661197),(483,1094503917571219657),(485,139103993274569),(486,9298262511619103187123),(488,13490323593),(509,9335174025160282276016),(512,129207784546474),(526,106391707778663958042050592),(528,37782289463144991374442527),(534,1026944424327389329),(535,125358554357905),(537,9335115476167445512380),(538,127007083331729),(540,67707852749232456374354064),(542,1053945679448522924),(544,119311374540951),(546,16617195862012035563948715911994859530),(548,1121529912375042229),(549,9187505485982442299537),(550,12470512453668838203410),(558,206716307021912),(577,136905036734609),(578,1139539913509388492),(579,12618090910408166268998),(585,119861331779735),(587,1121521114201645228),(590,139102986395821),(594,139102181204047),(595,8707921674059747000488),(598,871584746813756543213958258720),(603,12617969311018800898073),(605,1139544311555645621),(609,11806479192865622130720),(611,9187537022178440257753),(614,1139544860908757149),(615,11806479192865622065184),(620,623996742166823858302160109778),(628,837756402579128347),(630,9187577560622870315190),(632,16980484143),(633,9187320822454532907143),(639,1044962122311057576),(641,37783211917454912755327005),(644,26296202859679909463449626),(647,337596333140211198628894377436905245892640),(650,8929061901822569136274),(658,1026944424931295389),(664,2072813),(665,136905573728345),(675,8966176069101918019757),(676,76171514204268464082493656),(677,15839338695),(678,12987070831177367224400),(690,160950341171361687691292172326),(692,1117027414004367540),(693,16242229475),(694,1090000867430719627),(713,1040455773099180166),(715,4125806661722910743014263376384913609589063714),(719,1121523314298642585),(724,9150648036531136757960),(726,1884207),(727,1876182),(729,1139547611231338543),(736,12987070831177165439005),(747,9187505485984589807789),(749,76171514168239667063529680),(750,9335174022959916589201),(757,1062978719843827884),(770,1139536064882999453),(779,9003105606939157643476),(782,2007282150418361951197430218611772123943133216),(783,2515308503280075497729613917339700),(784,100616656593031),(795,9150688575525389566132),(798,9298276039463032750258),(815,1139536614840287388),(819,15705358383),(826,14351864145614343323654),(829,14315123789751604543522),(831,15089733908562725388294),(834,1932159145617358880),(835,3547451),(836,4464580488031405129753),(837,3285257),(838,981870484633411611),(839,846779544618852499),(842,3449113),(843,3514649),(844,3547417),(845,1139509673315147823),(849,3383583),(852,86446239585456102966550542),(853,3514655),(854,3547423),(856,10604380175),(858,1139547611231617208),(859,8043744303020015943879),(860,16711983320),(863,1179664),(867,3449143),(869,3547447),(870,3383611),(874,14020088512500852293692),(880,3547457),(881,3187015),(882,2028448957264014187361744988487686),(892,36574286124867380446691360),(893,262466865186225991416331452422),(895,1121521666105204940),(896,1135044011537137865),(899,3383639),(900,1044962122311344342),(901,284755528881373903497283764246),(902,3514711),(904,10551785325185745502233),(905,2842911),(907,3514715),(914,963869287847886934),(915,702641815480746012),(918,125359158403281),(922,1094478076094898330),(925,10551893412126692392977),(926,309517654212968340240143417392),(927,1121523865061040297),(928,69823509818040105039192202),(931,3449203),(932,15839338672),(935,1139539913643598028),(937,8265136760399987286172),(940,1121529911972421813),(941,837771247530205330),(942,1139547610493149365),(943,10551929453568162258958),(945,1026919683100868776),(946,11806208973589243494429),(948,1139547610694746281),(949,121509995192496),(953,9335169527061367455956),(958,128654404575387),(963,68915671624575129729958038),(980,963870386016215063),(1008,1053945129088532618),(1009,1294366),(1013,4464634531228745654297),(1018,1067482319941329108),(1025,127557308981417),(1026,136905037242576),(1029,837768498281513018),(1032,27808651527870649867649038),(1034,80273610948686),(1040,9187528014429429596364),(1043,76473708711639127818870984),(1045,133605831188693),(1047,133605831123122),(1050,1490998),(1051,1026942225236975816),(1052,14757656497436332810258),(1055,1753174),(1059,309519768837001462063827255318),(1060,5111781311527836122423186156847252),(1061,1044962120431968425),(1067,1825580289944514897476308764278790),(1073,139102986313901),(1075,15704965174),(1080,7896044219949998620695),(1104,10469367836),(1120,15436791894),(1134,1117015867252736089),(1140,2064508),(1153,1139547609687875765),(1154,2629919),(1155,1292568831210160160),(1156,10551947470165694996502),(1157,36574286156395326550442016),(1158,1292568830941724704),(1159,102816283074587),(1160,3449209),(1161,36573843362462369485094960),(1162,36574286156377732283760672),(1164,1094503917638443206),(1165,8929070911221921120426),(1168,36574286124865180886564896),(1169,12986944725439260139551),(1170,29319845686869884500393998),(1173,1589803657770450970),(1174,1589803657770385434),(1176,12618090910408166268950),(1177,100615380738099),(1178,309521584070535900715876286496),(1180,792347517355601883927392223264),(1184,1916975),(1185,86865713946639),(1186,1117027414004408500),(1187,19647258443765338347929626),(1189,139103993397456),(1191,1139547611231568050),(1193,1589839395724034140),(1194,136905573990601),(1195,3514721),(1199,1292586425543950368),(1200,3579060207452397232153),(1203,3383643),(1204,29319845736440270149992480),(1205,1121498023584800846),(1206,29319845686888028388589600),(1208,1139536065151606984),(1209,1008923974476701785),(1211,1950094376806252576),(1213,16980418780),(1214,3449175),(1215,2810143),(1216,26599578080272879938953242),(1217,3088727),(1219,1117010367546572857),(1220,1139536064883155144),(1222,1094504467595583690),(1223,3416445),(1224,1117015865104793657),(1225,16980418748),(1226,37783175050993312446734415),(1227,133606032556210),(1228,103366643826827),(1229,1139547611231699122),(1230,1094504467595583658),(1231,3416411),(1233,12765664863547799822362),(1234,1139547611231748312),(1235,139101979672721),(1236,26599578080260235488075790),(1238,1139547609419415733),(1239,1139547609687883957),(1240,15436333086),(1241,15704768542),(1242,1134992872366907451),(1243,8929061886975671803965),(1244,1139540462862180509),(1245,524335),(1246,64),(1248,76473745668182069678473425),(1249,1884224),(1251,16309330130),(1252,9150648036531136495784),(1253,16711983288),(1255,14564270256),(1256,16926990841650492131713038),(1257,1139544312226996437),(1258,15705309280),(1260,129206173802669),(1261,11806208971939372072977),(1262,3383667),(1264,136351858475181),(1265,101716705247376),(1267,1135035764528513196),(1268,102816753819802),(1269,1855518784631537696),(1270,125359426797777),(1271,2028404384168011861222355525255174),(1274,3088755),(1275,963853889651286094),(1276,1103483076057931942),(1277,1116976275706552375),(1278,36574286084320138514137113),(1280,129207784136843),(1281,129207784038539),(1282,96718529974000387191210001),(1283,139103993348266),(1285,139104597401820),(1286,1135041812513890484),(1287,76171514204269013099806900),(1289,139104060407989),(1290,11585073225236054728730),(1292,129757875929289),(1294,1134973634403524686),(1296,1026942225639637192),(1297,851282596235452572),(1298,1121521666642092236),(1299,136351858401432),(1302,12765561280206010277917),(1303,13872496542762007986201),(1304,113643639274792352479641625),(1305,1693488158186733624),(1306,8486326530505945825414),(1307,9298280542513307254996),(1308,1094477526070509718),(1309,1094477526070542490),(1311,626464157735231702525732356240),(1312,116009685147786),(1313,29319845722916825407553568),(1315,1121530462063894697),(1316,136905573990569),(1319,10551929440923711389721),(1320,1094498968359362743),(1321,27808651491856696322809878),(1323,127007620407462),(1324,139104597278893),(1327,1121529913382019285),(1328,136904701509808),(1329,29319698144468883111936022),(1330,1026944424662892697),(1333,931027631282565655659077173273),(1334,104576031414278396255133725),(1335,134702725243050),(1337,29319698112917294823981070),(1338,10551803340134145040406),(1339,842273747780214938),(1341,1139544311555875029),(1342,136905037054153),(1343,1139539913106366621),(1344,97318256050320),(1346,12214255663),(1347,1292583676697788442),(1348,37782510927659966457446429),(1349,86748101947868244244430873),(1350,29319698112917294823981078),(1351,9335110974768116670676),(1353,127008761110697),(1354,4612122915974116933661),(1356,69521204589670402100478086),(1357,53329401225241),(1358,12765709898993713274909),(1359,1094503917571096746),(1363,1035929081647349928),(1364,76171514159230815588188332),(1365,76473265994284957074432145),(1367,1121523315976634537),(1368,1139547611231781084),(1369,1121529913046130869),(1370,8043744298621432561863),(1371,8966176093294126874824),(1372,1044962122311319752),(1373,9298276039463033012434),(1374,136905574113496),(1375,15436529718),(1376,10551893412126692425745),(1377,1121529911972389045),(1379,12765561280205473407007),(1382,309517654212968340240143351840),(1385,129756332138667),(1386,11437373169657520209951),(1388,1062978719844090060),(1389,1697892797673570336),(1391,1139544312227045589),(1392,103366643630131),(1393,1139540462862213293),(1396,1121523315976618184),(1400,139103993299125),(1401,37781330205425513064038426),(1403,71334297747781722267123744),(1405,127008962789590),(1406,134156726722611),(1407,75264635322574957228515506),(1409,810742502202261534),(1411,1094503917571219669),(1412,127008761258182),(1413,1139544860908757171),(1415,3039579),(1417,309521584070549411513952870417),(1418,1058470171877130378),(1419,129207784284330),(1420,1062978719844114637),(1421,76473487157030168680571050),(1422,103366643761299),(1423,129756332269741),(1425,10551947455322220896270),(1427,571996609764109550677930729494),(1428,9335169527061367455961),(1431,1040455772025569414),(1432,11806208973588706598929),(1434,76473561110659443088392348),(1435,111829918476942290041921591),(1437,11437499272096421175334),(1438,129757875871910),(1440,136904701657254),(1444,1067447680156934282),(1445,1094503917571063974),(1446,1094503917638443174),(1447,102816753819818),(1448,1139539913509134509),(1449,1044960472976752816),(1450,139103993397424),(1451,12987485162342279544849),(1452,1135026963334570077),(1453,1135040155125456974),(1455,1139547611231781052),(1457,123709286932626),(1459,1008923428546740368),(1460,1013424825727049743),(1464,8966144564796388343859),(1465,136905037242544),(1468,65288783476248604570755208),(1470,119860794843274),(1471,1058471821681836236),(1472,1008925627905581208),(1473,129207986045146),(1474,15772459226),(1475,1876144),(1476,8966180598543021457585),(1477,136905574113464),(1478,1121523863249158325),(1479,1103483076057931926),(1480,9187523484988258820246),(1482,41875225666782005104206695762565955729),(1485,13651113095330339184727),(1486,9335169527058145902765),(1488,124806650757288),(1489,8412557571359201657000),(1490,68915413320611904489603206),(1492,103367400738063698075312153),(1495,68915671624569631903293594),(1496,1094478076094898346),(1497,1094477526137757831),(1498,68915671629080378624761991),(1499,9335169527061367193780),(1500,103367622207080622914215958),(1501,76471531802160003930112030),(1502,968375087236792467),(1503,69823878640316744065187990),(1504,76171514217785310546690228),(1505,1121523315976356008),(1506,264946977058585753522872246294),(1507,544755279439118145865691332752),(1508,711654509138894875),(1509,6862891406993494630427),(1510,1035926881885814886),(1514,15033172015),(1515,1835104),(1516,19647110815760756311769105),(1517,1099011913835569335),(1518,86441553675605619815735313),(1519,15975317252734481530905),(1522,14362001455),(1523,1040432681274515591),(1525,1121530462734844057),(1526,129757473013905),(1528,8966135553199758000274),(1529,9187573050425703407825),(1530,11437274089915626496022),(1531,1139539913844588713),(1533,1062974871486234800),(1534,9335115476168250974384),(1536,1139547611231649980),(1537,13023919262985399754778),(1539,1121525515335344273),(1540,1026942225639669936),(1542,139103993200816),(1543,7896026205551489368087),(1544,76171477315281164491440278),(1545,129206173704365),(1546,139104060121269),(1547,129757875871889),(1551,16644915320),(1552,16242262130),(1553,1916992),(1554,6715317470896962609180),(1556,16912449583),(1557,16643981359),(1567,13651113095329869389874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084422 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3345c3815b0119 0x6401580230526 0xd7458140238002 0x2e8458a40cd86c2) (w 0xd744b58190828f 0x32c0e687cb06c2 0x250445388af09f6 0x5a61a485e70bca)) (q (w 0x5ae3e5835d0781 0x5a6614853f02d1 0x17d40e6841f12d9 0x7bc006814682df) (w 0x5bc3ef41478a7e 0xd84138827916b2 0x5a400c416f8692 0x5de61287dc82d3))) (q (q (w 0x60642c83131169 0x1f2c45a84a91529 0x22ca0c2c5e7114a 0x1e2436a82a102a6) (w 0x290c36d81d5131e 0x22bc27d84a906fa 0x229c1e088b50302 0x179c2f28941114a)) (q (w 0x6141b0835d0a7e 0x25020a9cc290692 0x3b40a0415782ae 0x54c0ab80a68313) (w 0x8c000801902d2 0x6409e80dd0a7e 0x14c004816c82a7 0x1e320abc36306be)))) (q (q (q (w 0x55c2ee804b16ae 0x7341c086df12ae 0xd941a4808f06aa 0x5a61b180df0a7e) (w 0x34004800f0185 0x2282061c0e7028e 0x12c06140e786ca 0x73427e8a430942)) (q (w 0xd8c1af834901ce 0x37c29f865f02d2 0x67a06fc36506c6 0x1fb43ff81cd0c3a) (w 0x39e3f787e50f76 0x143c254841d021d 0x23c07f88d302ae 0x1a6c25640ff8a7e))) (q (q (w 0x1b7c488895701fe 0x22840e683810dba 0xd8c1b2835f0692 0x39c29f865f17ca) (w 0xd24000801901be 0x18a06fc36506be 0xca41fd40638952 0x2e1c3f180c30b4a)) (q (w 0x73403140c38526 0x1f2c45a818109fa 0x3c3934063914e 0x2d2207fc00d0012) (w 0x17d405a80b300b2 0x14fc2f38062821f 0xd241af836501ce 0x1b7c342810e80c7))))) (q (q (q (q (w 0x73427e837f0082 0x1f344c387250f16 0x39c29f80631172 0x37c14982990186) (w 0x641af836506c6 0x4f41a480110002 0x18e0a980230032 0x4061c02b0031)) (q (w 0x734142406380c6 0xd241b087bb06e2 0xf3418040df9002 0x2aa432784cb0466) (w 0xc944e585a50096 0x8c06f80cd01cf 0x33600080630032 0xdcc54a802d0a65))) (q (q (w 0x37c40080cd0f76 0x640118063064a 0x95418040cd8002 0xa4c0738aa91746) (w 0x6406f84f3019a 0xc944e580230002 0x6419280b100c6 0xd7408b40b180c6)) (q (w 0x6140b740cd86c2 0x61c106837281bf 0x44429f80cd01be 0x8141018116819b) (w 0x2740b240cd819a 0x9e44e485e11282 0x44429f8b87030e 0x280c58a409d8526)))) (q (q (q (w 0x8e42b581b113ce 0x2efc0ae82bb067a 0xc841b982c7060e 0x2741028203040e) (w 0x14fc08880cd0526 0x400c80b10066 0xce03180230022 0xc8418382370421)) (q (w 0x44432f8787058e 0xd941b187e30a7e 0x44000803306be 0x202a011c0630046) (w 0x4f2019c36906ce 0x6401580190046 0x301c08640238002 0x1e2409a896b0322))) (q (q (w 0x13ec2cc82f903aa 0x250445388b7115e 0x14fc2f385e50b5e 0x2764e5813080c7) (w 0x37400880630031 0x7343e540b18046 0x26d42f3829d019b 0x2c601180190162)) (q (w 0x17c44ab841f0a99 0x1cf42ca86df0b8a 0xd3427d891306fa 0x42421a8b7081bf) (w 0xa1c3c4856705e2 0xa4c14c81650506 0x22bc1a684a901be 0x216445b88b50302)))))) (q (q (q (q (q (w 0x17842d78941114e 0x2c4073c5e70bca 0x14fc011883f0032 0x7544ed40b181ba) (w 0x1d343c4830b0dc2 0x101459b80c7018a 0x201430986310c5e 0x22bc459866f0ce6)) (q (w 0x16cc27888a710b2 0x642f385e50b5e 0x37429f8023107e 0x27d459b40c58162) (w 0x12a430988b30c8a 0x22d40c0866f0116 0x13c44a088a710b2 0x14fc05880c50bce))) (q (q (w 0x8c41f801901ba 0x6442cc8b908163 0x1fb44a088af0222 0x6419285e70bca) (w 0x17d2062c0b10002 0x107c2e288b31712 0x1d9c2a686630daa 0x13ec36986cd12ae)) (q (w 0x162409a81188213 0x92404a8b1503ee 0xa9419b83350286 0xc1c1818be70436) (w 0x37c0ea830b0f12 0xd34088853f009a 0xcd41528c10809b 0x1340b282830ace)))) (q (q (q (w 0x22bc254834d0212 0x250404788b5116e 0x179c2f285e10b5e 0x13629f81110662) (w 0x400c80c50fc6 0x2560588023107e 0x316402859f0865 0x31431b831d171d)) (q (w 0x2504457866f0116 0x179c2f285af09e2 0x25406e853f0222 0x39a045c0190162) (w 0x37429f8063009a 0x44000801906de 0x22c0118331107e 0xa9c14585648023))) (q (q (w 0x25dc3a6404d8626 0x110c3c485fd03aa 0x22cc0c985630c26 0x2e244b585eb1382) (w 0xe242cc88050526 0x13c41a4833116e6 0x179c2f288af1282 0xb14026885880c7)) (q (w 0x2fdc11988b313c6 0x17ac34d83c10ace 0xd24198836906ce 0x1794457894109e2) (w 0x24b42a7404d8bce 0x73412084fd0506 0x12a402687cb0586 0x16bc0478063116a))))) (q (q (q (q (w 0x1361a4883f0bce 0x18e2de826b0bd5 0x4406e853f0099 0x8c00080190116) (w 0x600080190056 0x46190812d027d 0x64de800117ad 0x16642e489c11295)) (q (w 0xae0dd87c68047 0x8fc026c26903dd 0x1fb45ee87888117 0x13f44af8b22812b) (w 0x3163b18bf08163 0x37616c82e70c19 0x37e0a2853d0e49 0x1f9a073c00f02c1))) (q (q (w 0x17aa084c86f0126 0x2e0c0a2410d8af6 0x2e0c0f7410f9742 0x5ca088cba1162a) (w 0x1e9208bc3431332 0x1e7208cc1c50382 0x312096c1c503a6 0x22d2062c00f1742)) (q (w 0x21fa098c7a7096a 0xc7c4d6413d896a 0x4f609e87a2828f 0x293a0a9c2651149) (w 0x22da0abc7a709d2 0x1ec20aec7cb0a1a 0x59c53b41618956 0x68c389826682cb)))) (q (q (q (w 0x5b63b1899a82d3 0x6940d0809309d1 0x22040ac88d482df 0x46c08e81f882e7) (w 0x21bc04a88a68237 0x340048ba4812b 0x1f140a58872830b 0x64e08582b08323)) (q (w 0xacc5d0810d0ec5 0x24243e7410d954e 0x1f5407f419f94ea 0x4a6176812881ff) (w 0x762019c3650065 0xe6401b41a9872a 0x6be18f8b90806f 0x6a063c5e7018d))) (q (q (w 0x2e1c4e4401b853e 0x75e1048b9c8363 0x2f620bfc1c302fd 0x80c04e41d98386) (w 0x77e10585d6813b 0x2aa20f4c20b0895 0x159c30541f1970e 0x6e1b0801a83f7)) (q (w 0x7a20fecb871811 0x73454441e9853e 0x2c60dd80b0840f 0x7ba0ddc39316cd) (w 0x144c30b421184de 0x3c0f98592842b 0x2e840f9c009001a 0x1f5c0a788cc8447))))))) (q (q (q (q (q (q (w 0xe6c10a897a845f 0xae40fb42158afa 0xe001883883ef 0x8c646c85e31151) (w 0x11a11bc5e3116d 0x13ec466424787a2 0xcdc57e8a2c8497 0x23da126c6cd12ce)) (q (w 0x55c3f64237846e 0x93e1cf896082af 0x1fa212ac2bd1779 0x1e12096c119025a) (w 0x28d451c41d183a2 0xc6c3da42658576 0x7460e887a484fb 0x183a015c02b0fd1))) (q (q (w 0x7143dd4281889e 0xae0158283839a 0x2102142c6670031 0xe72143c8cd0bca) (w 0x178c437428b904e 0xffc1f4428f90f2 0xa563358bfc8523 0x184214bc2dd1615)) (q (w 0x1dd214ec0d901b6 0x1fb2154c1d503a6 0x14b2155c7fb04ce 0x72c3c242b19056) (w 0x22d2081c1030f8e 0xcda0e5c8f50bc6 0x1b7c369837f1266 0xb0e0df87a68573)))) (q (q (q (w 0x17c2140c6290501 0x303a162c5790af6 0x9cc03c41298252 0x4fc17080ee858f) (w 0x178446742cf8272 0x21bc2ef887a85cf 0x38e071885485e3 0xbce0e181b90eed)) (q (w 0x137a17bc5df0fb1 0xd340f1431782b2 0x220c0ea87888633 0x1c5c15c41d59152) (w 0x1fc40dc87ce867f 0x1e940da87e8868f 0x6fc3cd41b58f8e 0x22440e987b2869f))) (q (q (w 0xd562bb8b7e86a7 0x1e3a1aec6271579 0x73e15487ad039e 0xaa646785df114d) (w 0xb2c2b384090561 0x10944af8ac08563 0xdbe202876a86db 0x14e404682b100f9)) (q (w 0x101420485a88563 0x1c06a8a9886e3 0x35606a875a86e7 0x1e221a7c1b9069d) (w 0x70e44187ed0386 0x27aa1a9c35311b5 0x6e43f943758696 0xae01588890fa2))))) (q (q (q (q (w 0x1d221bcc0010259 0x29ec297437b8b92 0xe1e16585670812 0x8c21c5c2b10462) (w 0x235c1c58605060a 0xe2e04682b10a72 0x24aa1ccc3910ea5 0xa042a88349054a)) (q (w 0x16a4297841f0866 0xe6427a85c906e2 0x15141c38bc90a8a 0x197c2a082870562) (w 0xe6e2a282b1070e 0xd5429483050739 0x2341c5839b0a56 0x2de21cdc07d0562))) (q (q (w 0xde41c543a38086 0xde61cd85390a82 0x73e0e781d11111 0x35624d80d5129d) (w 0xdba0e8c6231579 0x2cd416b876304e2 0xb6c53d860d0a5e 0x292435c86b503a2)) (q (w 0x18120e8c5390c46 0x1ae40e8836f8b46 0xac41bc86230c9a 0xffc41b801e83a3) (w 0x2d7c60a84a713b2 0x1ad41cc83870b92 0x14e43118a490d72 0x193406a81d106de)))) (q (q (q (w 0xde431186b50d72 0x183a00fc2b10662 0x2f2419b40d58cca 0x336066888283a3) (w 0xcde1cc838706e1 0xb641b5827103f9 0xcc440282db1336 0x10141588623166a)) (q (w 0x12f4239852f0812 0x9320fec01f06f2 0x2f7c38c424d829e 0xf741a484dd111a) (w 0x1ebc4c9843b0616 0x22b44e389cb11ca 0x7f430288d71196 0x131425e82b109ea))) (q (q (w 0x7f600f83790982 0x2e8416c848f0c1d 0x252c2d285bb13b2 0x101420483ff0c46) (w 0x188c2398b350a5e 0xde425e82b103fa 0xd54302436f803e 0x13040fe836f0a56)) (q (w 0x7e158801f06f2 0xd3c3ce81c70f75 0x17445b41b5836a 0x7f618d87aa80bb) (w 0xd3e3e58a9d0fd9 0x176a1b7c01f05e1 0xafc3f04371858a 0x87c08e8a38857f)))))) (q (q (q (q (q (w 0x19c0af81f486f3 0x7e21c5cbb10e6a 0xc021cdc16302be 0xec615d84970436) (w 0x58e0b1815f1029 0xed6237847917b5 0x1ca41a4831117bd 0x13142a78b350f46)) (q (w 0x73427a84a108e6 0xcda1dcc8750f8a 0xeee00f82b110ee 0xdcc16082d901c1) (w 0x11bc23c828108e6 0xe641c383bb0a5e 0xb661b785390562 0x255c2a780010279))) (q (q (w 0xdec14983830dbe 0x15043f381c510ea 0x21b418982d90c0a 0xdbc43b82b109ea) (w 0x14e443a887f10a6 0x1a14606413d803e 0xdac1bf82710dbe 0x17245af8c150692)) (q (w 0xee40e686b50616 0x188c43a84f50f8a 0x1bfc4aa41c590da 0x7142958605039b) (w 0x4f4311885310ee 0xac400f853906de 0x1f1c08a8890827b 0xac429c8386838b)))) (q (q (q (w 0x1eec0e4877885b3 0x17c03280ac86d7 0x16fc0f3824507d2 0x43c19e800116aa) (w 0xd7c1b18281055a 0x16a4219852f0376 0x15041cc85c9066e 0xb6409e82b10cbe)) (q (w 0x22a202fc539011a 0x2e400c4065819a 0xac402f813d06ca 0xffc20485ba80bf) (w 0x3052056ca7b0a5e 0x5b205cc4bb0b6e 0x123c4a740cd9742 0x16fc06f833d1492))) (q (q (w 0x19ac1af836307fe 0x188c2408b350a5e 0xeda087c5410a72 0x1d64524814506c6) (w 0x1504087846f08e6 0x4f404683a50aee 0x43e158805f0c46 0x1814311852b0399)) (q (w 0x17c08783651326 0x2ec202fc2b1027a 0x7fa033c73500ce 0x37c116832f04aa) (w 0xde42ce8001070a 0xaec240828b0be2 0x10142a08539076a 0x197c1cc852f0812))))) (q (q (q (q (w 0xdbc1da82b10a72 0x4513410f80be 0x2ec40338bb304b6 0x43c29383650716) (w 0x43e02f82b106de 0x43c1588387051d 0xa3a09ec01f0a72 0x21dc09e8605060a)) (q (w 0x4f608782b1003e 0x9920b6c3630a8d 0x37c08d8a390432 0xffc2df838504ae) (w 0x2b41c3852f0812 0x5b41da84810cbe 0x150429c82b100be 0x86405c832e81bf))) (q (q (w 0x4745d98a3900d2 0xd941aa838b1762 0x43c09e80df0a56 0x202a034c05f0562) (w 0x181437f8a470892 0x21dc311852b0142 0xe3424b810c8143 0x6408480b1083e)) (q (w 0x1f1443985c90906 0x14e41c38875015a 0xac402f80690142 0x1e0c00f85410fce) (w 0x1f9c141814b06da 0x1f1429c854110ea 0x21bc436836f0142 0x17c00f84f510e6)))) (q (q (q (w 0x2e8200fc2b100d2 0x19c1af83630762 0x11540a6837903f2 0xc0a033c62317b6) (w 0x5b424b86b50926 0xaec5ed806705b6 0x1a400f8623029a 0xdaa00fc2b100be)) (q (w 0x2d6c45a405f85e6 0x1064208892480cf 0x68c20a855080d3 0x1c644b386ad0e3e) (w 0x2f02034c06909c2 0x2dcc5c585990baa 0x1ea409487e48143 0x2c62bb89ec815b))) (q (q (w 0x1f1205cc97f0919 0x21cc437887b022a 0x10ac2f48ad881bf 0x229c221834e8213) (w 0x2f2a086c8a5116e 0xcaa087c1a11212 0xd6c598411585c6 0x27e45c5411b8292)) (q (w 0x2c08f411d863e 0x2ec3724129800a 0x175458f413d88d6 0x1674190807e829b) (w 0x18bc55e407f8436 0x201413a8a6082db 0x49405d81a0839b 0x179c45940bb81e6)))))))) (q (q (q (q (q (q (q (w 0x29942b040f3909a 0x10ec5ed41e783ca 0x18544c18a2e845b 0x184c11642459772) (w 0x17d42b58108845b 0x42629b8b730be6 0x4329802909ad 0x9562d285f30476)) (q (w 0x52615381490a11 0x1cfa12dc2df0ce1 0x16942f885f30ab6 0xa062cc870884cb) (w 0x193a141cb4f1235 0x2dc071428b87a6 0xab60df81ea81c7 0x50c3008b0f09bd))) (q (q (w 0x15f44f642b1854a 0x17544dc42d9900a 0x2abc3b4820e85b7 0xb62179c5a5134a) (w 0x19ca16ccabd02da 0x1b7c4ab855109ea 0x22a40ea883d13b6 0xe2416c841f0f12)) (q (w 0xf042ea81cd03d2 0x18c4179816d1106 0x5b60c1830b157a 0x222443a87650fa1) (w 0x67c087887283d3 0x67e2e48432821f 0xbce2dd83fd15b1 0x5b4190c5ad1079)))) (q (q (q (w 0x2ae41e2858c82db 0xcde18d8882865f 0x185a085c10b0091 0x14dc165851f0cca) (w 0x220a165c5670a72 0x12bc25b41818302 0xd3e1528340867b 0x1e9a1aac1bf149d)) (q (w 0x243c1aa435b81f2 0x6fc37086ad06fe 0xdb60dc87ca86d7 0xdbe18384410ca5) (w 0x153a1b9c53b0001 0x24340d1437989f6 0x3be23d80ee86f7 0xde21c2c2df1719))) (q (q (w 0x454329438792a6 0x13bc22c41158c9a 0xd0c308882f01b6 0xa0a06ec2b701ba) (w 0xa0e134827516be 0x25c428f859b16a5 0xa4c2ca89148717 0x60a1d2c5f50be2)) (q (w 0x1df21d8cb8b141a 0x30545a789e90b92 0x13ac06d8458876b 0x24e444343b788de) (w 0x1b643aa8a6a8773 0xefe25585528777 0x4c13082d313dd 0xe0c05d81250456))))) (q (q (q (q (w 0x9861bf81a5024e 0x221a169ca0f0ca5 0xc4c4364347868e 0x2b1c3e243cd90fe) (w 0xee21e7c7bb0f9e 0x22221dcc873068e 0x17540d841198232 0x17ec24441b18406)) (q (w 0x1a9c488897d0c8a 0x12bc07b85090e22 0xee115803a87a3 0x122a115c74f02d9) (w 0x8842c843dd8836 0x16602c807887c3 0x252a03cc0d30d1d 0x1821f1cc0d047e))) (q (q (w 0xf54510406181b2 0x1d7a06cc1370276 0x46205cc1070172 0x4b43d687f3037e) (w 0x1f42cc85908233 0x4b60fb802f05fe 0xaec1078b410509 0x1d3c0c1413785fe)) (q (w 0x17242df856b07ca 0xaec09b8257140e 0x4de17d89cb025a 0x94400c8b170ccd) (w 0xec42d2856b0ec6 0xabc15d813705a6 0x4b609682fb1396 0x47a09bca070509)))) (q (q (q (w 0x7a0fbc0010a7a 0x2fcc0e6401f8a7a 0x27a40f742578416 0x134432942d3846a) (w 0x27b426b42ff864a 0x60c5308475139e 0x12041d8cb871716 0x77418582930246)) (q (w 0x3f424543d58636 0x4b418343e78956 0x5fe0bf8018825b 0x265a161c2c30fd9) (w 0x28ec13582d31742 0xb4e16f82350576 0xdfc44a8a2f0f49 0x1a9c35189110db2))) (q (q (w 0xc24169873485bf 0xd52169c2bb0606 0x82458d4303921a 0x4b609683008613) (w 0x7da10cc2190646 0x8420fbc53f0a6e 0x114c08f42118af6 0x6dc3c2411f88ae)) (q (w 0x17e02f87c70fd2 0x64a01bc397006d 0xa8403f4193863a 0x6de2bb821480ff) (w 0x5ba10ac9930865 0x6e408d416f833a 0xc0610483b48237 0x952141c2710505)))))) (q (q (q (q (q (w 0x824050425584ca 0xa6448381a28143 0x13c3af4085810a 0x12a437c426590ae) (w 0xed620f89208533 0x321f5c14f0fa1 0x229a088c111170a 0x7f446943ed8bce)) (q (w 0xa5e14b876283fb 0x126c18a8c1110b1 0x22d40988abb0df2 0x184c313862d05ba) (w 0x1f8c00087a70382 0x13ec2d685670a82 0x23400c8af1116e 0x22a429e88a7003e))) (q (q (w 0x17aa00fc539071e 0x113c15b89190fea 0x7c0fd860d0932 0x642d685670412) (w 0xbcc569401f811a 0x16743fa84010782 0x12642278919073a 0x159c1c788ad0a7a)) (q (w 0x6404685ad060a 0x22c2f843ef803e 0x10042e582f30bea 0x13ec09883868117) (w 0xe742e288b70c4a 0x184c0458ad9090a 0xc1400f83ef0c16 0x1e9c2d681c10ace)))) (q (q (q (w 0x22b404680010032 0x1f8c1c788a71152 0x7e29c85410a7a 0xc1658a8a010689) (w 0x5e40ba805b0335 0x229c0ac886e80b7 0x100c2dd41758fda 0x6440d14179881a)) (q (w 0xf3442941918d52 0x22e0458484879b 0x9e660082791561 0xfbe2fa823f0be1) (w 0x22021fbc4fb116d 0xd5e4da87c506ae 0x6521fcc62b0999 0xfdc453405b80b6))) (q (q (w 0xfee1a68acc87ef 0xff62dd82110b85 0xffe2c185870d11 0x1e3a201c04500dd) (w 0x40c3e888890392 0x72651286528207 0x10163138ab309d9 0x198c16882630cf5)) (q (w 0x8a61c0837f0452 0x7463dd834b03a1 0x2082131c4430fd5 0x218c291851f0416) (w 0xb6403e440980fa 0xc0c3f842d984ea 0x71c0a1853b110e 0x21cc3d58887068a))))) (q (q (q (q (w 0x218c28982690526 0x194c18582ff04e2 0xd143f341c78812 0x21b2181c1430296) (w 0x1d1c1c18c3f069e 0x137c38c87150dc2 0x110c29d81b50606 0x13d41348293038e)) (q (w 0x218c33786130a4e 0xc2c17f827104ea 0xac20e3c4090ca6 0x1f3c1a283410886) (w 0x13d413481c70f8a 0x19bc30985130a4e 0x71e138827510c6 0x77a158c4030189))) (q (q (w 0x61c46881d7038e 0x50c00882d300a6 0x6940d180f103b6 0x147c29381910d52) (w 0x1fc42aa85590aae 0x232c29c88b90a76 0x3a408b41878a6e 0x71e0378141019e)) (q (w 0x71c1eb894b0551 0xe04439830b0692 0x21c149811b0706 0x229c3e78887068e) (w 0xe2c03e41db8fe2 0x61c35186d903b6 0x15642ab851f010e 0xd1c45387f10aaa)))) (q (q (q (w 0x232c4b8853b0a4e 0x175402c41db8a6e 0x1665f680b3016a 0xd241a581c710e5) (w 0xa4c1c183810616 0x61c35186d900b2 0x15642ab85230a3e 0xd1c44387cf0aaa)) (q (w 0x1e34021853b0a4e 0x14dc465897103b6 0x61c0498840830f 0x14ec29b87f1114e) (w 0x4fc17081388127 0x92406a85be830f 0xce415283d90ffa 0x138421d84430556))) (q (q (w 0x28b40a7834b03a2 0x13d43dd87e70fd2 0x69a06ac9670d9a 0xf7c1ed83b3088a) (w 0xf3c4b883171792 0x1ef43ea87cb0f8a 0x13d429b853b0fa6 0x20fc4b386a30a4e)) (q (w 0xb2c03e41d18a72 0x29b4448822703b7 0x1f1c44288830296 0x24c29384f50a72) (w 0x89e04c897083bf 0x14e42d785570a6e 0x110c20c88b28493 0x6e426f84e11646))))))) (q (q (q (q (q (q (w 0xaae4b386a30296 0xaac3e5824905ed 0xb22124c52709ea 0x8ec00742e18a4e) (w 0x4fc0c382cf04e6 0x1ec07880af0166 0x52c0dc8b230342 0xbdc0ed82e085ef)) (q (w 0x149c29c8249036e 0x15542ac85570a3e 0x259c0ef86a30126 0x22fc17b87cc836f) (w 0x149c29c81df036e 0x15542ac85570a3e 0x1f8c4b386a30126 0x2ec44f041b78a76))) (q (q (w 0xb64138826900de 0x8ec15841df8412 0x1e408b42b1828a 0xb8629d87e285b3) (w 0x148c29380a500b1 0xd1202cc5590aae 0x1f144f48053009a 0x8ec0a1814b1792)) (q (w 0xd14030834080a7 0x1c005809a80c3 0xf641e7409b859e 0x13407f80611826) (w 0x1842e48c1480c3 0x1a944cf82670fb2 0xd2404d80f1034e 0x13d43e587c706fa)))) (q (q (q (w 0x8ec149807b0616 0x6e41c1405380a6 0x184252888280c3 0x16405a829300a6) (w 0x155c28f85270a6e 0x24c29d85550ab2 0xe5417081b70db2 0xc7409040538616)) (q (w 0x14005800d059e 0x2cc11d8273058e 0x14e429d8053015e 0x155c291851f0a4e) (w 0x361ca85550ab2 0xba4029c5310cdd 0x340a0806f05ca 0x15542ac851f0a4e))) (q (q (w 0x1662d78970801b 0x262006c539001a 0x220c04381c503b6 0x155c27a85370f0a) (w 0x25c4293853b00be 0xba407080de80f7 0xd2c0a0806f038e 0x1841c0830b0692)) (q (w 0x1ac459186a30db2 0x147c27a853700f6 0x17c04985550ab2 0xb1414985270a76) (w 0x1f62030c557001a 0x3c43e280e1178a 0x4fc03781c705d2 0xe0418583490282))))) (q (q (q (q (w 0x3c40c3409b8706 0x74439d81df0562 0x147c29b86a30492 0x17c04985550ab2) (w 0x1f1c29c87cd0a76 0x21c2ab82c512e2 0x149c3e5800d0eee 0x29436c809a814b)) (q (w 0x14dc03087cb0f8e 0x15542ac851f09ea 0x149c29d805f0126 0x2cc2030c00d0526) (w 0x1eec3f380d50db2 0xb940e3409b8fd2 0xcb2037c14100de 0xb5c17d8b030506))) (q (q (w 0x8ec5dd82d90476 0xb3c0268b1c814b 0x8ec5dd80a5030e 0x1fbc3bc809b00de) (w 0x14ec14982c500c2 0x147c29385370a72 0x24c2aa85590aae 0x155c2fa400d801a)) (q (w 0x36006801909e2 0x175418082430289 0x276c3c885f50bee 0x18600c830b00be) (w 0x50c12482d30f85 0x68c3e680f1020e 0x1b643518b23034a 0x6404489bd00c2)))) (q (q (q (w 0x17c2ab85370a72 0xf02030c5270a76 0x1be08880a30bbe 0x1fa43f380d506e9) (w 0xa4c12340a38f76 0x2be36c8383014b 0x2ce0438a8f01bd 0x2d60a58bc90f89)) (q (w 0x25c206ac24906e9 0x1f544b840df911a 0x21dc4b8413f8a4e 0x10c0598782830f) (w 0x21bc3f3818707ae 0x149c27a853710ee 0x2ce006853b0a3e 0x252c149811b0fb1))) (q (q (w 0x21e04381690bee 0x110c03e82cb0f29 0x13d40b488110f26 0x46e293853b1792) (w 0x3c408382b90f01 0x10642708a530e2e 0x21c3bb834b0236 0x24c5e4855709ea)) (q (w 0x10c1eb85270a76 0x9341244087801a 0xa4c3328b310db2 0x1e241a585f70be2) (w 0x149c27a80870f96 0x10c1eb80930aae 0x29404d4087801a 0x10c01f80870ef2)))))) (q (q (q (q (q (w 0x24c293853b008a 0x2cc29c883f001a 0x1ea02cc53900b2 0x22343f480df0086) (w 0x34049853b00b2 0x37c0dc813e80b3 0x149c02f80430fc6 0x25c429c85ae80bf)) (q (w 0x8040ff8144810f 0x2edc0c582be8137 0x84412980d90ca6 0x1e458e8a8100c2) (w 0x1564291814506c6 0x10c1eb80930aaa 0xe54022803f0136 0x3402f8059010e))) (q (q (w 0x18629d85370a4e 0xedc3078249015d 0x4ec1a1830b05c6 0x3a415a8079107e) (w 0x14e404d806106be 0x15542ac85270a6e 0x14ec02f80590126 0xfc0218045072a)) (q (w 0x362030c00d010e 0x33c5d182d70242 0x1e6104835f022e 0x194c0908bb103ad) (w 0x3bc1eb855501b2 0x1e40a2825106c6 0x148c2ac803f0016 0x11429b85390a3e)))) (q (q (q (w 0x16404383950a4e 0x26e29d800d00be 0xd8c1928bb11739 0x149c0228537028a) (w 0x17c02c8087072a 0xcb2052c00d0a76 0x26c0528309134a 0x2c03c814504a2)) (q (w 0x149c29b853900c2 0x15542ac85230a3e 0xe5429d805f00b2 0x21c01f83d7008a) (w 0x2a3c3fd403f801a 0xf5c1ca851f0bbe 0x21c01f853b0fda 0x1ec3f4403f801a))) (q (q (w 0x21c1ca8043007e 0x3629d8093001a 0xfe34680b510e5 0xe02021c97f0679) (w 0x21f43b289b707aa 0x110c44987b50fb6 0x267c36c807d09be 0x2d408786a50d46)) (q (w 0x6d427a8539107e 0x14dc293800d0a76 0x16654381a0808b 0x3fc2ef80c10fb1) (w 0x1640a1814b0f96 0x11441f80f30886 0x14ec0da84f50a72 0x20fa02fc527001a))))) (q (q (q (q (w 0x2643d940618a72 0x1ebc3d389710bbe 0x155c02f806101f2 0x14ec3f18537001a) (w 0x25c404c82a880bf 0x14dc2ab805f1196 0x641f1894080bf 0x292202fc05f0aae)) (q (w 0xb2c02f40618c46 0x89a02fc07d011a 0x155c29b80e10c56 0x17c1af805f041a) (w 0x1640a582c880f3 0xaa44d98c210886 0x1660da883f015a 0x14e402c82af0879))) (q (q (w 0x3429d84f50a6e 0x17c1af82090a4e 0xadc21e405980f2 0x8241af807900b2) (w 0x28c3f8405980be 0x1ee0ed808c80f3 0x234442e814910e5 0xc2c03c80450f9e)) (q (w 0x14dc0a389ad015a 0x3429d81b50aaa 0x16441f805f0a4e 0x217202fc07b0a72) (w 0x1eac46888d307a2 0x1e401f80450f9e 0x6d429b80ad01c6 0x20fc293800d0a76)))) (q (q (q (w 0x17c03d853900b2 0x43c48283b8810f 0x14ec0da8537008a 0x1ec02c8527001a) (w 0x1e9406a879a8127 0x24c07c88710f56 0x3429d81b50a6e 0x14e402c883f0a4e)) (q (w 0xd2c19f409380f6 0x1e943cd844309be 0x3c407c88710f56 0x26601f883f036a) (w 0x26402281fd110d 0x13d429c853b0126 0x1ec02c800d0a4e 0x116043805f0a6e))) (q (q (w 0x1fa43ff831b00f1 0x224a03cc1b50f3a 0x24c02288ff04fa 0x20fc03d805f00f2) (w 0x14ec293800d00b2 0x22d2006c5370a72 0x1234250841702da 0x110c4988bb909c6)) (q (w 0x1661c788a6808b 0x2bc40454045808a 0x1e61c787a680bf 0x3403dc5310ce5) (w 0x1442d886fa810f 0x138c1f881050202 0xaac08781910672 0x204c35186cd12ce))))))))) (q (q (q (q (q (q (q (q (w 0x22cc22187cb0372 0x2fb404a4051914e 0x14dc29d84f10102 0xa142b5805e8103) (w 0x20400c405f92f6 0x14436c83810526 0x14e441f87cb0372 0xe3c29d8537007e)) (q (w 0x26f411280870692 0x14621681e6807f 0x2fea040c43703cd 0x19cc5098adf1446) (w 0x344bd803f0a62 0x21e25783ba807f 0xfe29d803f0fc5 0x20fc29b804501e5))) (q (q (w 0x25f4352899f0a72 0xe3c0ba40458d4e 0x14dc29d80450127 0x221c1568018808b) (w 0x20fc29b817502b2 0x6204cc53b0a72 0x2641aa81a71286 0x14ec29c883f008a)) (q (w 0x5641bb81a6808b 0x105c24640998f56 0x1a9c4cf897d09c6 0x56422180990d4a) (w 0x1143d387ab0f6a 0x11629c883f0a6e 0x20fc02280f900f1 0x11629d87e30a72)))) (q (q (q (w 0x18a404580b107c5 0xfe44bd85371416 0x266046800d007e 0x26e04c82db0189) (w 0x14dc29c804507f2 0x11601f800d12f6 0xa1204cc0990189 0x892051c20f15d2)) (q (w 0x1040074045808a 0x34c13d80770272 0x16c0ca819b0016 0x15a44a2839701da) (w 0x28fc03a8050801f 0x784006897b0336 0x26a020c03f008a 0x784339800f0a72))) (q (q (w 0x14dc4bd803f008a 0x3e00686710a76 0x344bd85370131 0xfc00783690a72) (w 0x8ec11e818880a3 0x17245fb8a8f1652 0x17c037808d0b3a 0x784006897b0a6e)) (q (w 0xfc0078369008a 0x35c22f400f80a2 0x146076813908fe 0x3ac33886350081) (w 0x114006820906ce 0x25ec4f64041807e 0x1140f084d10ac2 0x34338862f007e))))) (q (q (q (q (w 0x14202dc041001e 0x10c4004862f008e 0x14e402589ed086e 0x13442b0897b0a6e) (w 0x7840068041001e 0xfc02d8369008a 0x11c03080cc808f 0x3c268805b06d2)) (q (w 0x25ec01f80450082 0xcc1a0400f801a 0x25ec0a2829703de 0x21400c40338662) (w 0x52c0dc84370f12 0xcc44187cb07de 0x19cc509834906ca 0x14ec45387ed0a62))) (q (q (w 0xe3c007800d0a6e 0xd0430383048067 0x3c24e8032807f 0x1b8c348400d801a) (w 0xb3401c80e5074e 0x1a54092812708ce 0x6940de86a70192 0x1a54093400f895e)) (q (w 0x69400786a7002e 0xc5425780f713a2 0xce1618882801f 0x2ec201cc32517cd) (w 0x96a020c27704da 0x104c491404585c6 0x1c7c353897d0916 0x17e438040478d46)))) (q (q (q (w 0x2dcc2038a6080a3 0x17e1de813c80b7 0x1d660683e30545 0x1de2e48b190909) (w 0x21658383c70739 0x22f204cc19f1295 0x15bc46488e71736 0x2ea43ff409b8aea)) (q (w 0x230c47f88d30f6e 0x20040b98a4e814b 0x35c16940af8f72 0xaec5288bf101b6) (w 0x2ce4b989fc8163 0x2d60c28ba11681 0x3062d288030ca5 0x2fc2064c16111b1))) (q (q (w 0x14dc00040cd8566 0x3560c78140819f 0x17246068ae300e9 0x35e14a8a0a80eb) (w 0x3660e68599065d 0x7b206fc23f1095 0x138412f805707e6 0x133c36c896707f6)) (q (w 0x38e0a787c680af 0x163a074c2650341 0x3ca075c5f10b6a 0x9fc19a40ef9696) (w 0x2aa07fc2a71676 0x184407940ab8afa 0x17d43a482148203 0x43e37f89ac820b)))))) (q (q (q (q (q (w 0x2d208bc01f01e5 0x220a08dc1cd06ba 0x1f8c1c7812186da 0x1c1c1ee875e8273) (w 0x41c394871f0d5a 0x229c210886e8277 0x6409ec5e7116e 0x31209fc537001a)) (q (w 0x7c06e81330b3a 0x8cc01341418ace 0x5040628b4d065e 0x7c09f80dd0266) (w 0x1f42b38537170a 0x26f409c808d0fc6 0xc9c3198bea803f 0xe4c29c80a281bb))) (q (q (w 0x28c52f82848147 0x645b985ac8147 0x14dc05181110b9a 0x28e2ad804b01ba) (w 0x14dc2b582f30509 0x141d783e081bb 0x2ba41078c1307d2 0x17b429b82a301ba)) (q (w 0x193431285390bde 0x12c05185ef05fe 0x12e2ad8393072e 0x28e2ad86b913d9) (w 0x7a025c4370096 0x94c01f853b06c2 0x14e4111403f8a6e 0x426084828481bb)))) (q (q (q (w 0x1fb4088c1d90f11 0x83a09cc9bd0bce 0x4fe5748b730b9a 0x20fc09c835b0fd9) (w 0x14ec29c80190bce 0x12e21b830b0096 0x194405186250211 0x194c2f785e90306)) (q (w 0x62025c04b0ab6 0x229c0e188830842 0xb8429d8537071e 0x28e00688e9044a) (w 0x1a8c36c8a051105 0x12c45a86bf0ebe 0x1fb429c883f10b2 0x14ec1c7801916d2))) (q (q (w 0x42629d838f0386 0x5ac00880f102fd 0x155c0768bc70692 0x1fb4051855f0ab6) (w 0x42444187890a76 0x5ec45689ed0856 0xcf41168a2e8023 0xaec1b5870f0ec2)) (q (w 0xc6c12280f181e6 0x110c281413981f2 0x7c3e580f300ce 0x3445b853b0fda) (w 0x14e44528537114e 0x117c42441459106 0x6540cd815f0082 0x44076820906c2))))) (q (q (q (q (w 0x27b409c87a7028a 0x229c45288b51106 0x14ec45687ed116e 0x155c29c800d0a6e) (w 0x28c025855f0ab6 0x4621b838f0212 0x10626c862d03f5 0x69420d841514c5)) (q (w 0x11e07c84ab008e 0x1012025c99d01e5 0xfdc37c40a38ace 0x184c07040ed80ce) (w 0x19c0ae86f881c3 0x51615980f28213 0x3ca0a3c62701e5 0x182c07941498c56))) (q (q (w 0x57e30780f282bb 0x83a0b0c56701e5 0x113c07941698bf2 0x5ce22880f282d7) (w 0x3ca0bdc45501e5 0xaf4079417f8c4a 0x6262fc856c830f 0x28da0c5c5f90ad5)) (q (w 0x2b0c079418f8bf2 0x65626c80f28323 0x3ca0cdc5f90ee5 0x2464079419f94be) (w 0x69e4e980f28347 0x3ca0dac5f90a91 0x185c07941b7931a 0x6f622480f28373)))) (q (q (q (w 0x3ca0e2c5f90a29 0x2adc07941c78c7a 0x75e2fc81d683a3 0x2eda0edcb5f01e5) (w 0x1d6407941df8bf2 0x7b655980f283cf 0x3ca0f7cbf101e5 0x304407941fd953e)) (q (w 0x7ee0fd80f283ff 0x19a106c29d01e5 0x17e405040678bf2 0x31606280f28143) (w 0x3ca107cb4d01e5 0x47c079422384ae 0x89e13c80f2823f 0x3ca116c3f901e5))) (q (q (w 0x1840794243880a 0x33606680f280c3 0x26a042c08501e5 0x17e4052409b8bf2) (w 0x2c605880f2814b 0x3ca08dc11b01e5 0x7c07941418282 0xfe01f80f2803f)) (q (w 0x3ca09fc5f9027d 0x28c07940418082 0x3b62fc80ec8147 0xa12079c5f90211) (w 0x91e2d581098b32 0x10e52784430085 0x35653280d50ac1 0xa5206dc0db16c5))))))) (q (q (q (q (q (q (w 0x89e11381db04e2 0x40c14c83131379 0x14f441f8c2b17aa 0x9c400c866f0c26) (w 0x13d42ea8749053e 0x82c4c485130a3a 0x19cc13881b08493 0x307a126c5d50492)) (q (w 0x14f441f89d51216 0x10bc4f685950206 0x12c0a685f3083e 0x9c41358613049a) (w 0x92433982db14b2 0x89c2ea81a70416 0x5b2113c5d50416 0x17c439680190bce))) (q (q (w 0x175410589890b46 0x9ac0c581368493 0x175412486730712 0x3fc1be4137844e) (w 0x1b8400c82130626 0xa9c34383350d96 0xc4c5198a5881ff 0xbac3b088fb052a)) (q (w 0xd8c1a4820b01fe 0x9c42ea85f30b2a 0x308c113813703ae 0x4dc0eb836305e2) (w 0x33c16f40ff844e 0xd243f1810702de 0x35c309836906c6 0x75c138820b01fe)))) (q (q (q (w 0x14fc1138019026e 0x179c0c040d7907e 0x19207fc2ed0032 0x35c00680658bce) (w 0xda400c853d01fe 0x35e113813703ae 0x77a07fc36903ad 0x6209bc20906c6)) (q (w 0x340eb836900ca 0xdcc175835280cb 0x9ac01581b10096 0x342ea836904e2) (w 0x175414f81048057 0x4141c781d4820b 0xae032800d0056 0x3408180c70031))) (q (q (w 0x19601583690412 0x29f4000832b0051 0x80c104812f073a 0x1754337862f0416) (w 0x14bc14f89a6820b 0x19bc31781050206 0x35c2ea82ed0ce6 0xae00680650056)) (q (w 0x82032c2031785 0x76c1768a7f02d2 0xa12010c3690baa 0x734081c18b00ee) (w 0x35c1b485d503b6 0x40c0ed41058042 0x2df2081c3690baa 0x2cf46098221000a))))) (q (q (q (q (w 0x2dcc032860502d2 0x80c17681050206 0x17540ed80d70416 0x2c22010c02106d2) (w 0x8407f41038a96 0x6402585ac8043 0x824046815b009a 0xda4010820b0406)) (q (w 0x2d4414240218baa 0x3fe0c5829b10f2 0x165c47a82470be5 0xc3418783130526) (w 0x1d1c36c87650702 0xd2c50a86d10d9a 0x1f5c447882311c2 0x97432b829b045e))) (q (q (w 0x35c010802b0baa 0x221a07fc0ff054e 0x10c41cc40e381c6 0xe240b480990ce6) (w 0x82c0328599100a 0x154443a40658baa 0x184c33684f50716 0x1b7c48889570c86)) (q (w 0xf34436837f0dba 0x4162f9859510fe 0x28542a883eb118d 0x1b6436f86cd12ae) (w 0x15440a78c02825f 0xdfc0f488870f8e 0x53c469412f825e 0x285407181770626)))) (q (q (q (w 0x26442a887290d0e 0x13d41c582ed025e 0x9c40a6841f020a 0x19409b81d70692) (w 0xac07f80d70042 0x38e176820b0baa 0x22d44418adb0c85 0x184c1c781058302)) (q (w 0x17cc2ca80e314b2 0x1940eb834904e2 0x35c2ea82ed01fe 0x402010c0210056) (w 0x40c1ce402b81a2 0x5841e185c9034e 0x34607988b480cb 0x229c45a806704c5))) (q (q (w 0x4ac54280d78bce 0xdcc03c40e3907e 0x3fe2bb8afa81e7 0x40e26a805b0739) (w 0x40a097c9f71151 0x3fc4e78a610376 0x66c12a80b48207 0x1f2c27881bb05b6)) (q (w 0x13f41fb807515e2 0x204c44c803509ea 0x15fc17585e71282 0x2f540e780a701fe) (w 0x4de2a08be480eb 0x4dc03a85e7025d 0xdcc29f8541033a 0x8a03ac0190a76)))))) (q (q (q (q (q (w 0x8e4a080c70c62 0x26f40e983f70e15 0x179c45489f70046 0x20fc07f80fd014e) (w 0x14ec0ce812b0032 0x150403a83730a7e 0x8e00c8a850032 0x284c0e984f50e15)) (q (w 0x13c434d88a71152 0x8407e89bd0bce 0x237400c883f150a 0x6401180e301e6) (w 0xdcc29f853b0a82 0xda434d402180ea 0x13f410a8a130f96 0xc6c01a8af709ea))) (q (q (w 0x22a445a8c1703a6 0x13c445388131132 0x23742bf82eb0bce 0xfdc18d82988047) (w 0x22a445a806703a6 0x8e5f280230bce 0x4fa01ac29f0761 0xdcc03a8023086a)) (q (w 0x14fc29d89bd0a82 0x290a053c075053e 0xba45ca835716b2 0x6ac0d68475005a) (w 0x6bc1c281831716 0x12ac0e9831f0eba 0x16641508bd7016a 0x26f401180ff0526)))) (q (q (q (w 0x14ec1b980750042 0x29c09b853f0a82 0x10d424b8ae881c7 0x125c0f940f38762) (w 0x3fe07f8323063e 0x8c05380e301e5 0x1d41b9853f0a82 0x4ac29d8021137a)) (q (w 0x142010c3730032 0x22b2011cae90502 0x13d42b04051871e 0x12244c1864680eb) (w 0x38e1888846814f 0x2892079c0510739 0x144532412b80a2 0x4fe0288194826f))) (q (q (w 0x6d2004c0510011 0x14437f414d80a2 0x56e028874e829f 0x2d4a0b7c051098d) (w 0x1445d7417780a2 0x66e0288bb4832b 0x39a0d3c0511555 0x14402440e780a2)) (q (w 0x6ae02885248093 0x3120d6c051085d 0x14404040c580a2 0x42e028810a8103) (w 0x8aa026c0510099 0x1440c241b180a2 0x6d602881c8830b 0x212045c0510115))))) (q (q (q (q (w 0x14404c408580a2 0x2d602880b48133 0x3720a0c0510281 0x14402040dd80a2) (w 0x46e028811a8083 0x352087c051021d 0x14403240d580a2 0x49402f812680a3)) (q (w 0x2d3c32a405f87ea 0x66c096406594de 0x20ea096c209063e 0xb020cdc8990bce) (w 0x6ee16e80ab007e 0xfa40a0c141017d 0x7bc0dd81b9072e 0x68c11c8161022e))) (q (q (w 0x1400380ef043e 0x6ec0b08b2e8377 0x83401581988393 0x7d40bc8063030e) (w 0x2c541f482910b72 0xae08b80b1017e 0xff40c2806b162d 0x7c015800b019a)) (q (w 0x8e40b081170a76 0x3bc0e481bb0346 0x4fc557811a8057 0xfa40058459001a) (w 0x7f407983c50752 0xac0b08401010a 0x2ad205fc19f00c7 0xac20081fd02d6)))) (q (q (q (w 0x3360b080630726 0x2c5c10e8117075d 0x18c1c9802b0096 0x2fc066804102c2) (w 0x124435b404b801a 0x14e432481d080c7 0x584031815d027e 0xb02031c00d0056)) (q (w 0xc4017864b060e 0x74401f8101000e 0x3140dc86b7075e 0x5841218aaf0a72) (w 0x802017c0630056 0x1adc0e383ad02f6 0xe44017813f0e82 0x34015816115b2))) (q (q (w 0xbe02581b700d6 0x584017839715b1 0x7440028140805f 0xe4c0158117075e) (w 0x584025802f0b72 0x8140a284fe800b 0x172c079403182c2 0x96201fc005005e)) (q (w 0x13fc0f780b10016 0x5dc0dc82330156 0x58410b83c90752 0x12c017826f0056) (w 0x7a002c03f000a 0x864004400b8a76 0xae08b85428013 0x1694008816f0181)))))))) (q (q (q (q (q (q (w 0x5843848aae805f 0xb9c01fc5a5022e 0x6aa025c841050e 0x134432985610b4e) (w 0x18e194853b003e 0xca035c0010022 0x2fe00c853b0bce 0x16b2062ca9b1085)) (q (w 0x31401fc08d007e 0x1aa062c0bf00f2 0x18a035c0c50366 0x14ec008801f03c2) (w 0xdbc2c8401f8002 0x18e2d083230436 0x234062c00500f9 0x2e040ad808c819b))) (q (q (w 0x33400f811700c2 0x2e04042807c80c3 0x23408b801f019a 0x3042038254810b) (w 0x8c427d838681df 0x4bc2f180c88203 0x295c11b883f0202 0x95407982350b8a)) (q (w 0x169406080ef0ca6 0x29240bf8613022e 0x7c0668061010a 0x187a00fc04b00d6) (w 0x12e0cd84f909ee 0x22030c07715e1 0x5240fd4009825a 0x8411840418082)))) (q (q (q (w 0x186030808a80d7 0x211a03bc1e10ac1 0x19fa042c0f7037e 0x66c33a408b8336) (w 0x3260cd88568183 0xa077c19b04c1 0x66c07440038336 0x17e0cd805e81d3)) (q (w 0x712023c1c1008d 0x93c2c84101843e 0x17e18a805e822f 0xca096c00d11d1) (w 0x1409e81010226 0x642f38941137a 0x14ec29b800d000e 0x642d6853b0fc6))) (q (q (w 0x6c0e183a4800f 0x140c4a087cb0b9a 0x179c45a87ed143a 0x110c008853b001a) (w 0x1245f3830b1852 0x1c00680390226 0x734004401b937a 0x1fb43d38139116a)) (q (w 0x3400d8c290bce 0x26f400380110a76 0x14dc1f6853917ca 0x1404640078032) (w 0x1e29b80070013 0x229c3d381391169 0x26f40c688b7114a 0x6400385ac8037))))) (q (q (q (q (w 0x122c00b80e8800f 0x1aac38681270176 0x3dc56a86c90d2e 0x2ec00980c88067) (w 0xea009c04f024e 0x26f201cc3bd013e 0x19c490403b83a6 0x26bc295810e8093)) (q (w 0x53c55e404f86ce 0x2840f8409f80b6 0x150429e802b0b32 0x28603e86570a72) (w 0x2ee02d814f0305 0xa140c58061046d 0x14f401580a10176 0x23a2050c5390a82))) (q (q (w 0x61205dc59916aa 0xd645a080730baa 0x263c32e80bb02d2 0x184c17185510e42) (w 0x2dcc04f841f0b8a 0xac050807d14c2 0x1ce29e85390a82 0xfdc3e58045009d)) (q (w 0x92a022c4f50a7a 0x13e1fb82370bc6 0x16b41fb805b0361 0x1cc00c85e71282) (w 0x1284032405b8a7a 0x1c7c2f8854f0b6e 0x6841d086a3083e 0x6bc5e1885901ee)))) (q (q (q (w 0x16b42cc894100de 0x12540c140658032 0x2df2039c23b01be 0x4cc0e683450312) (w 0x9a413882751826 0x1e9c17e807300ca 0x6400089410b5a 0x150429e802b00d2)) (q (w 0x19602d80c30a72 0x1ce13482710689 0x220c03e80cb116d 0x27e3e5834906ca) (w 0x1f40c184950b21 0x28611d8233047e 0xd0c0558b8b00f9 0x28403789e9013e))) (q (q (w 0xe3c02d80730a7a 0x30c03281430296 0x150429e809280cb 0x1ab40d6809480e7) (w 0x153c2e58729100a 0x150425084b9029e 0x4f444140938a7a 0x644a0809302da)) (q (w 0x30c29e807300d2 0x15c579407380ca 0x56411b80691106 0x16b414785ab00c2) (w 0x19403982850316 0x14e42a0853d0056 0x15e02d82930186 0x1ba032c53d00b1)))))) (q (q (q (q (q (w 0xfdc02287cb14fe 0x13d429e85e71282 0x19402b84fd0032 0x14e45eb805b0142) (w 0x15e29c8bd6808b 0x2240d38349128d 0x13c41bd87cb051a 0x16b409e831b0482)) (q (w 0x16e19885e702ea 0x4c40a988b5137a 0x6400085e70f4e 0x150429e84810526) (w 0x15c02280c30a72 0xa2420f8a7280cb 0x26ec09e805b181a 0x4c40a988b502ea))) (q (q (w 0x42f389410f4e 0x120403283310032 0x30c29c85410a7a 0x3b202dc057008a) (w 0xc6c37c834901c2 0x25043d3813103c6 0x14f401580190002 0x22d402b85390a82)) (q (w 0xae1c78883008a 0xfdc3e5836500f5 0x13d402c84fd071e 0x15c02d82250056) (w 0x564436402b8a7a 0x8440ca4045910e 0x15e53b80270bea 0x14e42a080010231)))) (q (q (q (w 0xb5c0af402b8056 0xec5ea405b85c6 0x104c20a89a880cb 0x1702034c13b077e) (w 0x5c403340738e3e 0x1e9c45480b303c6 0x305c04c407b916a 0x59443740938b92)) (q (w 0x24c45b80d1069a 0x4bc454807b0692 0x22d418d85370056 0x47c0ff407b8f4e) (w 0x1440208161043e 0x33c03d820f0062 0x9c03383b48063 0xf0454982a102c2))) (q (q (w 0x1e2409a80310d36 0x16b445a831b03b2 0xac097819d1282 0x26ec06787a70382) (w 0xbba018c5371152 0x6b417c8a1909ea 0x18cc069886f01e6 0x7dc5208b81005a)) (q (w 0x60c327821f0252 0x26ec07f811d035e 0x250409a85ad0056 0xb629b88a9019e) (w 0x1f2c019816715c1 0xc44423820710de 0x22a40e084db1026 0xac45280f90a6e))))) (q (q (q (q (w 0xb442c8033937a 0x16b405183850046 0x4bc0ce88b71282 0x1e9c29b88a90382) (w 0x45a011c02b019e 0x2740488235083e 0xac45280230782 0x22a44a081350b5a)) (q (w 0x8e06787a70a6e 0x10d420f804903a1 0x4d41e082a1004e 0xac45288b50952) (w 0x1a8c039800e804f 0x2243c481a51352 0xc442c89fb004e 0x67445b857f1282))) (q (q (w 0x70409188b50952 0x229407c85371152 0xcdc122400f8056 0x3c4538543000a) (w 0x3e40ce88b71282 0x3e45a802b114a 0x3541cd806d03f1 0x21bc085862103c2)) (q (w 0x10843d387cb10b2 0x3c58980b90b6e 0x3ac44181c3116a 0x1e2404b839f0b1e) (w 0xbc01b80190112 0x37c119823d0476 0xf04046807d0542 0x14ec3f6800d116e)))) (w 0x229429b88a70886 0x17dc13a82930056 0x7c0110be2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835161),(1,143617366974359995321851920390),(2,1058472921126355058),(3,15100993671),(4,127008694288498),(5,15100772466),(6,2072801),(7,1044958820688617550),(8,1843409),(9,214036185039945389884543622185169514101459907418177551),(12,46),(13,3189349609226225379731627767166091819653259286),(15,136903828775026),(16,15503450227),(17,623997043992378287454738047007),(18,16712015919),(20,136903225057464),(21,215),(25,4442313206437662136281576862113817),(26,75264155630644206876426385),(27,129208187363533),(28,1188994835135143942),(29,6509830169),(30,828762946549137542),(31,136900539990063),(33,299616249482075199291347124249),(34,981886977643372571),(35,3579060206902305873945),(37,2515308503280075556285756197109812),(38,98967926169768),(39,1135033564565086301),(41,16980541628),(43,69823140770553245457424538),(44,1785946),(45,115461137539186),(46,1134992873239355453),(47,209531928449054416897175884165599798392596960473333766),(48,139103993348314),(49,1121523315171057833),(50,123148456697881),(51,1135043453391888462),(52,240186967199484578607015387161),(53,123155973562464),(55,119858848432296),(58,1013428677374115933),(59,8302025743848535466137),(60,1245208),(62,230),(63,1040432130579177617),(64,1013430876128878737),(65,75264635291046463315312792),(66,309519768837001462063827247129),(67,124527033810824856198184985),(69,1841990940500246534),(70,234),(71,6040436766),(76,1139539913911894204),(77,1666451723256750181),(81,1121525515335147634),(82,6937198168602709920719459677266008),(83,36573843362474465589395478),(84,737310),(86,963870386419859479),(87,5801393134317497642352485331558432),(88,8338910223695779127410),(90,1121523312889266344),(91,1116992773347090489),(95,15100739617),(96,1751918947952836614),(98,129207717544050),(99,1139547607003177007),(102,15101280370),(107,623996741243946143484949684249),(108,1121523315976618157),(109,123709286932635),(110,1040455221061714088),(113,309519768837001461512527880214),(115,828762948831117480),(119,29233222134314316329594321042099601097795785900042),(120,3793263718511453111298992850067481),(121,14228750536),(127,9187518997881440100524),(129,75264155675698347843649680),(130,74960115953424575723175968),(132,16712024297),(134,856730677555863145197710762062),(136,43524207490966914238504982),(138,9187523502580377649304),(140,123155906756641),(141,9187518998982495109234),(144,85767141728287),(149,136904298930380),(150,1843324),(151,1008923974476439630),(154,129208186937489),(155,123709622419609),(158,76170370253843043344187423),(162,100617462112370),(163,136905640812658),(166,9298280536465255104627),(171,708157923351723369901733822496),(175,134154512908402),(176,129208120270962),(177,842259452384034894),(180,15705333875),(185,120410819158130),(186,981886983951990811),(192,136351656296505),(193,136904701575352),(197,15436898419),(199,9298280537014675341427),(200,1121511768218574962),(201,100617461899411),(202,6899906535768945041562),(207,1121523315909501042),(212,1135035764461805769),(213,123709890822301),(218,1121523865665241272),(222,1121515066753458290),(225,86871082909729),(229,16644882552),(230,136904701509805),(236,2398328957001978265617),(238,2031736),(243,1121511768487010418),(245,86441406191725022686732313),(246,1121520564311597170),(248,9298280537012527562924),(259,4612122915974116999197),(273,1121523315909173362),(276,64475265903537215234865257122017591328),(278,1139531664151781490),(283,16913318012),(290,309521584070549423609117614102),(322,1917158),(325,1121530462198112440),(332,36574286124867380379582496),(360,114859759342597481028821024),(376,15704997946),(396,37783396411922745173434393),(400,1884238),(413,11806461196059701379097),(414,12618117929806504124441),(440,9298280538115193675984),(444,12987070831177367224352),(450,136904768463029),(454,129206576324753),(455,79),(465,534850852282936972501587271825),(466,71334297747797115429912608),(469,12618009843415447429145),(477,124527033810825405953998873),(479,12986944724889504055321),(480,98967590600782),(485,139103993274569),(494,12617969311018599497743),(499,12618009843414642122777),(507,1135026959375114318),(511,4464575984432851640345),(540,67707852749232456374354064),(550,12470512453668838203410),(558,206716307021912),(579,12618090910408166268998),(609,11806479192865622130720),(639,1044962122311057576),(641,37783211917454912755327005),(664,2072813),(726,1884207),(837,3285257),(844,3547417),(854,3547423),(867,3449143),(869,3547447),(880,3547457),(892,36574286124867380446691360),(899,3383639),(907,3514715),(942,1139547610493149365),(1009,1294366),(1018,1067482319941329108),(1026,136905037242576),(1050,1490998),(1055,1753174),(1075,15704965174),(1120,15436791894),(1140,2064508),(1153,1139547609687875765),(1168,36574286124865180886564896),(1176,12618090910408166268950),(1178,309521584070535900715876286496),(1184,1916975),(1200,3579060207452397232153),(1203,3383643),(1204,29319845736440270149992480),(1214,3449175),(1216,26599578080272879938953242),(1223,3416445),(1226,37783175050993312446734415),(1233,12765664863547799822362),(1236,26599578080260235488075790),(1240,15436333086),(1246,64),(1249,1884224),(1255,14564270256),(1258,15705309280),(1262,3383667),(1268,102816753819802),(1303,13872496542762007986201),(1304,113643639274792352479641625),(1319,10551929440923711389721),(1329,29319698144468883111936022),(1339,842273747780214938),(1349,86748101947868244244430873),(1350,29319698112917294823981078),(1372,1044962122311319752),(1375,15436529718),(1403,71334297747781722267123744),(1407,75264635322574957228515506),(1427,571996609764109550677930729494),(1472,1008925627905581208),(1510,1035926881885814886),(1515,1835104),(1530,11437274089915626496022),(1553,1916992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084422 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2043e583a30355 0x220c151850303ca 0x9e09b8205063a 0x43432e81e100e9) (w 0x1d2c4ee87170ece 0x9c27f85630bfa 0x22dc4a08037026e 0x110c29d87ed001a)) (q (w 0xac4528537114e 0x17c42e285f704ea 0x9e00782050022 0x5a414281a91571) (w 0x26f2016c00d0056 0x3e4122802f8636 0x642d680270f4e 0x3445b88b500ce))) (q (q (w 0x14dc453853b0fda 0x1932013c02b114a 0x9c09581b505c6 0x3e007802d006e) (w 0x9e3268633031d 0x81400c80230545 0xac41f402d8412 0x13bc4f486508063)) (q (w 0x4ba01bc1e7028e 0x1e2020c02b071e 0x12601881dd095e 0xe3c00785990641) (w 0x62024c0490082 0x332012c027004a 0x9e02480410a6e 0x150a020c1eb0031)))) (q (q (q (w 0x1a6407740498056 0x1ca40aa86e10d5a 0x1f2028c3bf151a 0x1ffa036c0490042) (w 0x1ce44a88b5008e 0x1d618d853115ed 0x1b8419d834900a5 0xefc49087290c26)) (q (w 0x1cc18d8075083e 0x1a2c34940538a7e 0x2f407280170072 0x49409384890916) (w 0x1a6438385050706 0x1be449083510dc2 0x24d410387610eaa 0x14c4748a310c2a))) (q (q (w 0x5e29f80730636 0x136c00b80f90151 0x2f5c013803100da 0x1140214017937a) (w 0x1a445a4039910e 0x462021c8690ffe 0x5e00b803b00d6 0x1f201dc31b01e1)) (q (w 0x234030804582c2 0x22dc1fb831880a7 0x14e029838f10de 0x14c05880450119) (w 0x5c01581dd137a 0x14e03988c2808b 0x113423184650531 0x122c00e808b0e0a))))) (q (q (q (q (w 0x1c1c0aa8151067a 0x2a2c0438a4f034a 0x204c4378051083e 0x3e4023803b1156) (w 0x1f8c029831b0062 0x11426d853f137a 0x2f5c00b80270056 0x1160328018803b)) (q (w 0x584593401d803a 0x153c00a805e80a3 0x1b2c38f812705ea 0x1c3c38381550d32) (w 0x561f3898112c2 0x28bc16a83bd0095 0x49c2a7837908ba 0x1a6438f8755024a))) (q (q (w 0xf9c531870f0e0e 0x1444e1404b81fa 0x1f2029c04b073e 0x9c025839f00a2) (w 0x20d407e81dd016e 0xac00e883f002e 0x2152025c08d00b2 0x14a02fc04b003a)) (q (w 0x225402f80fd062a 0xac41f8017004e 0x221c0258c230096 0x2152025cbd70096) (w 0xac41f8859008e 0x22ba029c53f0fc6 0xc541cf805107fe 0x4c0be854e80a3)))) (q (q (q (w 0x1ab434c871f024a 0x26a400a870f0e0e 0x4e18a83e71302 0x204c00980510119) (w 0x10c02980691156 0x20fc00b80270fc6 0x12c29f80ad09b6 0x1145eb801d0056)) (q (w 0x1c3c35680408027 0x5605287ff116a 0x235200bc0390fd1 0x1c3c3b089311462) (w 0xd341228872803b 0x5e00b837f015e 0xac2f3801b0fd9 0x6429d800d0a6e))) (q (q (w 0x7437086ad002e 0xc400a800d005e 0x9c00985370a76 0x3e43f140158056) (w 0x14ec41a8015002f 0x5d200ac0130062 0x293c0d2870707ba 0x1f8c54583bb0076)) (q (w 0x440138abf1386 0x5c29b80050a76 0x14dc00a80050396 0x5600980310a76) (w 0x3429b80d70031 0x560098031002a 0x4c00a85370189 0x5405f8012802b)))))) (q (q (q (q (q (w 0x20a009c079011a 0x240c31884e713d2 0x5629b80130056 0x51c0f6814515fd) (w 0x5e01580ff01ce 0x193c0b983d301e5 0x51c0c8831f1702 0xac00b8bcd037a)) (q (w 0x10e200dc5370026 0x73401a81830052 0xa2a00ec0130056 0x11b427784d713d2) (w 0xac0a3803703ce 0x122014c5370026 0x4f44de402f833a 0xbc00680358032))) (q (q (w 0xe61e58098806f 0x57c1528bf51069 0x1b1c4be84890876 0xee0098147004e) (w 0x642f38599001d 0x10603e802f0026 0xe140cb80db03cd 0x1574095840d00de)) (q (w 0xdc4111819f0b32 0x7c002811b100a 0x2c03e800d0022 0x4c01b8041005e) (w 0x22240718874800b 0x20d4474803300d2 0x16641c281150072 0x1429b8013004e)))) (q (q (q (w 0x814015883f01f2 0x1d7401681f08017 0xac104800b01fe 0x642cc85e71282) (w 0x442005c013000a 0x166400e81350616 0x31c474402d8026 0xc440ec80850f12)) (q (w 0xb405a806310b2 0x179c4a0886f0016 0x20fc07c8019137a 0x1429b80130056) (w 0x8c15181028017 0x9400c85e70b32 0xac1028209002a 0x8a00ac5370026))) (q (q (w 0xc440ec8789018e 0xb405a806310b2 0x2504452859901f2 0x5400c89bd0bce) (w 0x14dc009802b0016 0x23a2005c07d000a 0x13942618157045a 0xc4402d86dd0d4e)) (q (w 0x219c327803b008e 0x42461182f113aa 0x8240a380a30036 0x14dc0ce8013040a) (w 0x3e42bf800b000a 0xf0200ac02b107e 0x179c4a0803f005a 0x3e400a8019137a))))) (q (q (q (q (w 0x14dc009802b107e 0x36200ac00b000a 0x250401f83c102c2 0x5401480190bce) (w 0x2c00280130056 0x843f1400580fa 0x2654466400b800a 0xccc11440158bc6)) (q (w 0x15430180c10006 0xeac07a80fb0b0a 0x24c424389691346 0x204c04788af0886) (w 0x263c168809b002a 0x1b84383896713ba 0x153c394871f0e42 0x1ac030804f046e))) (q (q (w 0xa144e1853b0a7e 0x1401389b11182 0xe015800b0316 0x362005c1610119) (w 0x2c00f80170056 0x2e00987e30a7e 0x135c1c18293139d 0x16c01d846d0dba)) (q (w 0x45432780fd0622 0x28c0848c2310ce 0x14ec018802b028e 0x4c3f1853f003e) (w 0x5600280030016 0x54037832b0039 0x14ec29f801f0016 0xc00280130fc6)))) (q (q (q (w 0x2fc022800380fa 0x4001c0790006 0x1625085608003 0x2e268814d0ac1) (w 0x15a009c12d0001 0x58c0ca8a77009a 0x166403385030f96 0xd42f3800f0b3a)) (q (w 0x4429b8019137a 0x4c0188443001a 0x1da009c001000e 0x1fd4250805d0a42) (w 0x22d41d280a7020a 0x1664083818100ce 0x220c00788590b2a 0x340088003071e))) (q (q (w 0x4c01884430002 0x14dc02c807d011a 0x1c420740138002 0x20401e85cb07ca) (w 0x3740d5831d0326 0x4841c6807f0b36 0x642f381c3001e 0x4c29d80110006)) (q (w 0x1f40468001000e 0x29c0d58004800f 0x16542cd8181116a 0x179c00781210016) (w 0x400680110006 0x1c41a81070366 0x110c00c80310026 0x14dc02c807d0062))))))) (w 0x429d87e30002 0x429b80088007 0x7d0006 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h87 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2084422 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3980,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z903 82),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z305,Z4064,Z305,Z305⟩,Z1132,Z2170,Z3328⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3697⟩,⟨Z694,(R (R Z1630 u31 31) u64 64),(R u55 Z2595 55),Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z964 u87 87),Z2013,Z2991⟩,⟨⟨Z377,Z4099,Z377,Z377⟩,(R u120 Z1227 120),Z2223,Z3456⟩,⟨Z564,Z1428,Z2368,Z3759⟩,⟨(R (R Z747 u31 31) u47 47),Z1751,Z2682,Z3923⟩⟩,⟨⟨⟨Z184,(R Z4024 u87 87),Z184,Z184⟩,(R u82 Z1010 82),Z2070,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4118,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,Z2257,Z3560⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),(R u127 (R u111 Z2427 111) 127),Z3830⟩,⟨Z784,(R u34 Z1814 34),(R Z2751 u125 125),(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4042,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),Z2117,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z472,Z4141,Z472,Z472⟩,(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z651,Z1534,(R Z2487 u128 128),Z3864⟩,⟨Z816,Z1875,(R u63 (R u55 Z2821 55) 63),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R u98 Z1948 98),Z2948⟩,⟨⟨Z310,(R Z4070 u96 96),Z310,Z310⟩,(R u55 Z1139 55),(R (R Z2193 u47 47) u59 59),Z3341⟩,⟨Z539,(R (R Z1393 u95 95) u123 123),Z2343,Z3718⟩,⟨Z701,(R u34 (R u1 Z1668 1) 34),Z2624,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),Z2029,Z2997⟩,⟨⟨Z397,(R Z4105 u103 103),Z397,Z397⟩,Z1256,Z2229,Z3464⟩,⟨Z596,Z1440,Z2374,Z3764⟩,⟨(R u111 Z754 111),Z1780,Z2697,Z3929⟩⟩,⟨⟨⟨Z194,(R Z4028 u87 87),Z194,Z194⟩,Z1023,Z2083,Z3111⟩,⟨⟨(R u1 Z426 1),Z4125,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2262,Z3578⟩,⟨Z621,Z1500,Z2450,Z3839⟩,⟨Z791,(R u98 Z1828 98),(R u120 Z2781 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),(R u34 Z2132 34),Z3222⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R u82 Z1334 82),Z2307,Z3635⟩,⟨Z656,Z1546,(R Z2537 u97 97),Z3874⟩,⟨(R Z827 u96 96),(R (R Z1900 u97 97) u103 103),(R u120 Z2897 120),(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3991,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z917,(R u55 Z1961 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z318,(R Z4074 u96 96),Z318,Z318⟩,(R Z1150 u31 31),Z2198,Z3412⟩,⟨Z544,Z1400,Z2356,Z3733⟩,⟨Z718,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u120 Z2054 120),Z3004⟩,⟨⟨Z402,(R Z4109 u103 103),Z402,Z402⟩,Z1264,Z2235,Z3489⟩,⟨Z604,Z1447,Z2378,Z3795⟩,⟨(R Z771 u95 95),(R (R Z1795 u97 97) u103 103),(R u55 Z2716 55),Z3934⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4033 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2268,Z3593⟩,⟨Z630,Z1513,(R (R Z2459 u47 47) u64 64),Z3849⟩,⟨Z795,(R u98 Z1838 98),Z2788,Z3952⟩⟩,⟨⟨⟨Z282,Z4054,Z282,Z282⟩,(R u82 Z1113 82),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),(R u111 Z2317 111),Z3642⟩,⟨Z664,(R Z1550 u96 96),(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3996,(R u1 Z99 1),(R u1 Z99 1)⟩,Z951,(R u55 Z1974 55),Z2977⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4079 u103 103),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,Z1190,(R u111 Z2207 111),Z3439⟩,⟨Z550,Z1412,Z2363,Z3741⟩,⟨Z722,(R u98 Z1740 98),(R u120 Z2678 120),Z3917⟩⟩,⟨⟨⟨Z159,(R (R Z4019 u87 87) u96 96),Z159,Z159⟩,(R u82 Z1000 82),(R Z2059 u103 103),Z3015⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1273,Z2252,Z3525⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),(R u127 (R u111 Z2414 111) 127),Z3813⟩,⟨Z780,(R u34 Z1810 34),Z2736,Z3939⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4038 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1070 u87 87),(R Z2112 u97 97),Z3195⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2275,Z3614⟩,⟨Z634,Z1519,(R u111 Z2465 111),Z3860⟩,⟨Z807,Z1852,Z2799,Z3956⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4059,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),(R u98 Z2160 98),Z3321⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,Z1369,Z2331,Z3661⟩,⟨Z670,Z1620,(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z2912,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3981 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z307,(R (R Z4067 u96 96) u103 103),Z307,Z307⟩,(R u55 Z1133 55),Z2174,Z3333⟩,⟨Z529,(R (R Z1390 u95 95) u123 123),Z2339,Z3703⟩,⟨Z695,(R (R Z1631 u31 31) u64 64),(R u55 Z2600 55),Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z966 u87 87),Z2016,Z2992⟩,⟨⟨Z378,Z4101,Z378,Z378⟩,(R (R Z1229 u87 87) u96 96),Z2224,Z3460⟩,⟨Z565,Z1429,Z2369,Z3760⟩,⟨(R (R Z748 u31 31) u47 47),Z1755,(R u120 Z2690 120),Z3924⟩⟩,⟨⟨⟨Z185,(R Z4025 u87 87),Z185,Z185⟩,(R u82 Z1011 82),Z2076,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1285,Z2258,Z3572⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R u111 (R Z2430 u103 103) 111),Z3833⟩,⟨Z785,Z1824,(R (R Z2752 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4043,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R u34 Z2122 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4142,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z652,Z1535,Z2488,Z3866⟩,⟨Z818,Z1886,(R u63 (R u55 Z2823 55) 63),(R Z3963 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z314,(R Z4071 u96 96),Z314,Z314⟩,(R u55 Z1142 55),(R (R Z2195 u47 47) u59 59),Z3355⟩,⟨Z541,Z1394,Z2344,Z3719⟩,⟨Z704,(R u34 (R u1 Z1669 1) 34),Z2630,Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),(R u120 Z2051 120),Z2998⟩,⟨⟨Z399,(R Z4106 u103 103),Z399,Z399⟩,Z1259,Z2230,Z3465⟩,⟨Z597,(R Z1441 u96 96),Z2375,Z3765⟩,⟨(R u111 Z757 111),Z1782,Z2700,Z3930⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4029 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1025,Z2088,Z3112⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),Z2265,Z3579⟩,⟨Z622,Z1503,Z2453,Z3840⟩,⟨Z792,(R u98 Z1829 98),(R u120 Z2782 120),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),(R u34 Z2135 34),Z3223⟩,⟨⟨Z497,Z4149,Z497,Z497⟩,Z1337,Z2309,Z3637⟩,⟨Z658,(R Z1547 u96 96),(R Z2538 u97 97),Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1901 u97 97) u103 103),(R u120 Z2898 120),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3993 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,(R u55 Z1964 55),Z2965⟩,⟨⟨Z320,(R Z4076 u96 96),Z320,Z320⟩,Z1182,Z2200,Z3417⟩,⟨Z546,Z1401,Z2358,Z3735⟩,⟨Z719,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3913⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,(R u82 Z997 82),Z2055,Z3007⟩,⟨⟨Z404,(R Z4111 u103 103),Z404,Z404⟩,Z1265,Z2240,Z3495⟩,⟨Z609,Z1453,Z2379,Z3799⟩,⟨Z777,Z1799,(R Z2725 u61 61),Z3935⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,Z2102,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1305 18),Z2269,Z3595⟩,⟨Z631,Z1514,(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨Z796,(R u98 Z1839 98),(R u120 Z2793 120),Z3953⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,(R u82 Z1114 82),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z513,Z4153,Z513,Z513⟩,(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3644⟩,⟨Z666,(R Z1552 u96 96),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,Z952,(R u55 Z1977 55),Z2978⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4081,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1196,(R u111 Z2209 111),Z3445⟩,⟨Z554,Z1413,Z2364,Z3745⟩,⟨Z723,(R u98 Z1742 98),(R u120 Z2679 120),Z3918⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4020 u87 87),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1007 82),Z2064,Z3016⟩,⟨⟨(R u1 Z411 1),Z4115,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1274,Z2253,Z3543⟩,⟨Z614,(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2418 111) 127),Z3816⟩,⟨Z781,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3940⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4039,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1072 u87 87),(R Z2114 u97 97),Z3196⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),Z2276,Z3615⟩,⟨Z643,Z1520,(R u111 Z2466 111),Z3861⟩,⟨Z808,Z1854,Z2804,Z3958⟩⟩,⟨⟨⟨Z300,Z4060,Z300,Z300⟩,(R u82 Z1121 82),(R u98 Z2161 98),Z3323⟩,⟨⟨Z521,Z4160,Z521,Z521⟩,Z1370,Z2332,Z3670⟩,⟨Z671,Z1623,(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),Z2922,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),(R u98 Z1942 98),Z2946⟩,⟨⟨Z308,(R Z4068 u96 96),Z308,Z308⟩,Z1135,Z2179,Z3337⟩,⟨Z530,(R Z1391 u123 123),Z2341,Z3706⟩,⟨Z698,(R u34 (R u1 Z1663 1) 34),(R u55 Z2606 55),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z2020,Z2994⟩,⟨⟨Z382,(R Z4103 u103 103),Z382,Z382⟩,Z1235,Z2226,Z3462⟩,⟨Z588,Z1430,Z2370,Z3762⟩,⟨(R (R Z749 u31 31) u47 47),Z1764,(R u120 Z2691 120),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z187,(R Z4026 u87 87),Z187,Z187⟩,(R u82 Z1012 82),Z2077,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4123,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,Z2259,Z3574⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),Z2435,Z3835⟩,⟨Z787,(R u98 Z1826 98),Z2753,Z3945⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1093 18),(R u34 Z2125 34),Z3220⟩,⟨⟨(R Z484 u2 2),Z4144,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1331 82),(R u111 Z2303 111),Z3632⟩,⟨Z653,Z1536,Z2511,Z3868⟩,⟨Z821,Z1888,(R u63 (R u55 Z2824 55) 63),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3987 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z315,(R Z4072 u96 96),Z315,Z315⟩,(R u55 Z1145 55),(R (R Z2196 u47 47) u59 59),Z3395⟩,⟨Z542,Z1395,Z2345,Z3722⟩,⟨Z713,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),Z2052,Z3001⟩,⟨⟨Z400,(R Z4107 u103 103),Z400,Z400⟩,Z1260,Z2231,Z3467⟩,⟨Z598,(R Z1442 u96 96),Z2376,Z3773⟩,⟨(R u111 Z763 111),Z1792,(R u55 Z2701 55),Z3931⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4031 u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1038,Z2089,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1296 18),Z2266,Z3589⟩,⟨Z625,Z1504,(R (R Z2456 u47 47) u64 64),Z3841⟩,⟨Z793,(R u98 Z1836 98),(R u120 Z2783 120),Z3950⟩⟩,⟨⟨⟨Z244,(R Z4050 u96 96),Z244,Z244⟩,(R u82 Z1108 82),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z498,Z4150,Z498,Z498⟩,Z1341,(R u111 Z2313 111),Z3639⟩,⟨Z660,(R Z1548 u96 96),(R Z2539 u97 97),Z3876⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R u120 Z2901 120),(R Z3969 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3994 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,Z935,(R u55 Z1968 55),Z2966⟩,⟨⟨Z328,(R Z4077 u96 96),Z328,Z328⟩,Z1184,(R u111 Z2201 111),Z3434⟩,⟨Z547,Z1404,Z2361,Z3737⟩,⟨Z720,(R u98 Z1737 98),Z2647,Z3915⟩⟩,⟨⟨⟨Z141,(R Z4017 u87 87),Z141,Z141⟩,(R u82 Z998 82),(R u120 Z2056 120),Z3010⟩,⟨⟨Z405,(R Z4112 u103 103),Z405,Z405⟩,Z1267,Z2242,Z3496⟩,⟨Z610,(R (R Z1469 u31 31) u61 61),Z2381,Z3800⟩,⟨Z778,(R u34 Z1800 34),Z2732,Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4035 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1059,Z2106,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1308 18),Z2270,Z3596⟩,⟨Z632,Z1515,(R u111 Z2462 111),Z3858⟩,⟨Z797,(R u98 Z1840 98),(R u120 Z2794 120),Z3954⟩⟩,⟨⟨⟨Z288,Z4056,Z288,Z288⟩,(R u82 Z1115 82),(R u98 Z2157 98),Z3317⟩,⟨⟨Z516,Z4156,Z516,Z516⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3651⟩,⟨Z667,Z1617,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,Z953,(R Z1980 u47 47),Z2989⟩,⟨⟨Z363,Z4083,Z363,Z363⟩,Z1199,(R u111 Z2214 111),Z3449⟩,⟨Z558,Z1423,Z2365,Z3756⟩,⟨Z724,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 Z2680 120),Z3919⟩⟩,⟨⟨⟨Z172,(R (R Z4022 u87 87) u103 103),Z172,Z172⟩,(R u82 Z1008 82),Z2065,Z3017⟩,⟨⟨(R u1 Z415 1),Z4116,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1277,Z2255,Z3553⟩,⟨Z615,Z1478,(R u127 (R u111 Z2420 111) 127),Z3817⟩,⟨Z782,(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125),Z3941⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,(R Z2115 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z647,Z1532,(R u111 Z2468 111),Z3862⟩,⟨Z810,Z1866,(R u63 (R u55 Z2817 55) 63),Z3959⟩⟩,⟨⟨⟨Z302,Z4062,Z302,Z302⟩,Z1126,(R u98 Z2163 98),Z3325⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,Z1375,Z2333,Z3680⟩,⟨Z678,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z909 82),(R u98 Z1943 98),Z2947⟩,⟨⟨Z309,(R Z4069 u96 96),Z309,Z309⟩,(R u55 Z1136 55),(R (R Z2191 u47 47) u59 59),Z3339⟩,⟨Z531,(R (R Z1392 u95 95) u123 123),Z2342,Z3716⟩,⟨Z700,(R u34 (R u1 Z1666 1) 34),(R u55 Z2613 55),Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),Z2026,Z2995⟩,⟨⟨Z396,(R Z4104 u103 103),Z396,Z396⟩,Z1248,Z2228,Z3463⟩,⟨Z590,Z1436,Z2371,Z3763⟩,⟨(R (R Z750 u31 31) u47 47),Z1769,Z2693,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4027 u87 87),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1021,Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2261,Z3575⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),Z2448,Z3837⟩,⟨Z789,(R u98 Z1827 98),(R Z2776 u56 56),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4045,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u34 Z2126 34),Z3221⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R u82 Z1332 82),(R u111 Z2306 111),Z3633⟩,⟨Z654,Z1545,Z2525,Z3873⟩,⟨(R Z826 u96 96),Z1898,(R u63 (R u55 Z2826 55) 63),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3988 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),Z1955,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z317,(R Z4073 u96 96),Z317,Z317⟩,(R u55 Z1148 55),(R u111 Z2197 111),Z3399⟩,⟨Z543,Z1399,Z2354,Z3724⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z984 18),(R u120 Z2053 120),Z3003⟩,⟨⟨Z401,(R Z4108 u103 103),Z401,Z401⟩,Z1262,Z2233,Z3488⟩,⟨Z603,(R Z1446 u96 96),Z2377,Z3794⟩,⟨(R u111 Z765 111),(R (R Z1794 u97 97) u103 103),(R u55 Z2703 55),Z3933⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4032 u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1046,Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2267,Z3591⟩,⟨Z628,Z1512,(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨Z794,(R u98 Z1837 98),Z2787,Z3951⟩⟩,⟨⟨⟨Z261,(R Z4053 u103 103),Z261,Z261⟩,(R u82 Z1109 82),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4151,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1344,(R u111 Z2315 111),Z3641⟩,⟨Z663,(R Z1549 u96 96),(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R u120 Z2904 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3995,(R u1 Z92 1),(R u1 Z92 1)⟩,Z940,(R u55 Z1970 55),Z2971⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z4078 u96 96),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1187,(R u111 Z2203 111),Z3437⟩,⟨Z548,Z1407,Z2362,Z3739⟩,⟨Z721,(R u98 Z1739 98),(R Z2670 u56 56),Z3916⟩⟩,⟨⟨⟨Z146,(R Z4018 u87 87),Z146,Z146⟩,(R u82 Z999 82),(R u120 Z2057 120),Z3013⟩,⟨⟨Z406,(R Z4113 u103 103),Z406,Z406⟩,Z1268,Z2250,Z3505⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2411 111) 127),Z3801⟩,⟨Z779,(R u34 Z1803 34),Z2733,Z3938⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,Z2109,Z3177⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),Z2271,Z3613⟩,⟨Z633,Z1516,(R u111 Z2463 111),Z3859⟩,⟨Z804,(R u98 Z1841 98),(R u120 Z2795 120),Z3955⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4058,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),(R u98 Z2158 98),Z3318⟩,⟨⟨Z518,Z4157,Z518,Z518⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3656⟩,⟨Z668,Z1618,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4000,(R u1 Z103 1),(R u1 Z103 1)⟩,Z963,Z2011,Z2990⟩,⟨⟨Z372,Z4097,Z372,Z372⟩,(R u120 Z1224 120),(R Z2220 u123 123),Z3452⟩,⟨Z560,Z1424,Z2367,Z3758⟩,⟨(R Z746 u47 47),Z1746,Z2681,(R Z3922 u87 87)⟩⟩,⟨⟨⟨Z176,(R Z4023 u87 87),Z176,Z176⟩,(R u82 Z1009 82),Z2067,Z3071⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,Z2256,Z3559⟩,⟨Z616,Z1490,(R u127 (R u111 Z2424 111) 127),Z3823⟩,⟨Z783,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4041,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),(R Z2116 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z460,Z4140,Z460,Z460⟩,(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z650,Z1533,(R u111 Z2470 111),Z3863⟩,⟨Z814,Z1867,(R u63 (R u55 Z2820 55) 63),Z3960⟩⟩,⟨⟨⟨Z304,Z4063,Z304,Z304⟩,Z1130,Z2166,Z3327⟩,⟨⟨Z524,Z4165,Z524,Z524⟩,Z1381,Z2335,Z3684⟩,⟨Z681,(R (R Z1629 u31 31) u64 64),Z2594,(R Z3900 u87 87)⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
