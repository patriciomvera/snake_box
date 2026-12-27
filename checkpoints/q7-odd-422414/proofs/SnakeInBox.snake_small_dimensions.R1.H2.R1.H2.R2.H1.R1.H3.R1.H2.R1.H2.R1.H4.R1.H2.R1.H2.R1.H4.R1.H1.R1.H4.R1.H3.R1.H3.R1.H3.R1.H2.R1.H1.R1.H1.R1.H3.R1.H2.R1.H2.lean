import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123154966773776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954577) (lf 1876173) (lf 16712016041)) (node (node (lf 25839664226311) (lf 13825064995) (lf 25839664226311) (lf 25839664226311)) (lf 15637749897) (lf 5436448843) (lf 1711438235534524524)) (node (node (lf 30238650343447) (lf 13825253454) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526737) (lf 102157552558725185994768402) (lf 3277107)) (node (lf 120407060603027) (lf 8120639513) (lf 14698586269) (lf 3514795))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 368681) (lf 118210990497927) (lf 129207784521898)) (node (node (lf 96216999387271) (lf 1335420) (lf 96216999387271) (lf 96216999387271)) (lf 129205167055019) (lf 44535523106831) (lf 3260675)) (node (node (lf 118208171548823) (lf 15369715802) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 14295916693) (lf 3350935)) (node (lf 10537312397) (lf 1414163272303001642) (lf 6375989279) (lf 3359083))) (node (node (node (lf 756688309946753158) (lf 113260167282716) (lf 756688309946753158) (lf 756688309946753158)) (lf 30239724199943) (lf 7047159881) (lf 15570960560)) (node (node (lf 97316511015049) (lf 113261912113206) (lf 97316511015049) (lf 97316511015049)) (lf 11879686315) (lf 53331750412365) (lf 3244315)) (node (node (lf 84628054252200188107210772) (lf 16644874360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 14430027926) (lf 3162443)) (node (lf 10805829783) (lf 8389107741) (lf 860261) (lf 3252619))) (node (node (node (lf 11476885643) (lf 113260301500446) (lf 11476885643) (lf 11476885643)) (lf 1384489) (lf 99740291179273090748661770) (lf 136905641074869)) (node (node (lf 5570453523) (lf 15369453626) (lf 5570453523) (lf 5570453523)) (lf 1360113478899384334) (lf 15101206733) (lf 3309861)) (node (lf 50029859676187) (lf 12416639127) (lf 103972048106303450790821912) (lf 3424599)) (node (lf 6509830175) (lf 3825606689) (lf 127008828350631) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 128652524994576) (lf 1204363) (lf 1204363)) (lf 123705863905425) (lf 56630151028807) (lf 59930565173323)) (node (node (lf 25840603750411) (lf 14630469667) (lf 25840603750411) (lf 25840603750411)) (lf 58827026571307) (lf 14027432139) (lf 1056863)) (node (node (lf 47830836371475) (lf 136353267253326) (lf 47830836371475) (lf 47830836371475)) (lf 11879702673) (lf 120410953375891) (lf 3424567)) (node (lf 120407194820755) (lf 101717107875993) (lf 123159933780172) (lf 3309923))) (node (node (node (lf 11208351879) (lf 15369175064) (lf 11208351879) (lf 11208351879)) (lf 1482915) (lf 127008023044231) (lf 13429720636300764741676)) (node (node (lf 113810124955787) (lf 113261375242286) (lf 113810124955787) (lf 113810124955787)) (lf 8633913991695816810658) (lf 12322848423588720590862) (lf 3416479)) (node (node (lf 118208171532435) (lf 14630748250) (lf 118208171532435) (lf 118208171532435)) (lf 819754100241744018) (lf 1761367) (lf 3473729)) (node (lf 18144022454287) (lf 12550758555) (lf 12987084341976450662432) (lf 3178861))) (node (node (node (lf 1006739467) (lf 10469810204) (lf 1006739467) (lf 1006739467)) (lf 88858040197222780681601030) (lf 15638077641) (lf 6644457523)) (node (node (lf 7674566190327676371080) (lf 12214640694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686285) (lf 53331750363153) (lf 3490077)) (node (node (lf 101715631349911) (lf 136354877866086) (lf 101715631349911) (lf 101715631349911)) (lf 16443154581) (lf 48934106603545) (lf 3408207)) (node (lf 10671579279) (lf 103916399599773) (lf 1908965) (lf 3449251))) (node (node (node (lf 9887797121271134789642) (lf 10604027934) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3825606697) (lf 113813212455051) (lf 66528305946681)) (node (node (lf 14161207443) (lf 12483264570) (lf 14161207443) (lf 14161207443)) (lf 97318524510351) (lf 123709085524113) (lf 3309863)) (node (lf 32437673615371) (lf 1515577) (lf 1558297154224275530) (lf 3211609)) (node (lf 2214830097) (lf 1441222253529661472) (lf 127008761233574) (lf 83572547584016)))) (node (node (node (node (lf 1105927) (lf 86871619387416) (lf 1105927) (lf 1105927)) (lf 319523) (lf 56630687883271) (lf 1630361895557480490)) (node (node (lf 43432789794823) (lf 1876131) (lf 43432789794823) (lf 43432789794823)) (lf 58827026554891) (lf 1712333) (lf 1056893)) (node (node (lf 47832447049751) (lf 14362124374) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 119861130453138) (lf 3211577)) (node (lf 120409073868939) (lf 833265998702641304) (lf 6510338135) (lf 3424615))) (node (node (node (lf 13356032135) (lf 10201563160) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 1035945575462789254) (lf 15906480301)) (node (node (lf 113811198828687) (lf 11677769774) (lf 113811198828687) (lf 113811198828687)) (lf 4094009387) (lf 114912858267791) (lf 3547567)) (node (node (lf 118209782210711) (lf 128657893703776) (lf 118209782210711) (lf 118209782210711)) (lf 4094074931) (lf 12617996333166656897094) (lf 3178821)) (node (lf 52228882915351) (lf 4094124077) (lf 15101206689) (lf 3285391))) (node (node (node (lf 2885902347) (lf 136349911810076) (lf 2885902347) (lf 2885902347)) (lf 127005875314855) (lf 1663051) (lf 203416228479026)) (node (node (lf 7674638256168252833928) (lf 136351656640566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 14027448525) (lf 3440927)) (node (node (lf 720660063086346376) (lf 16644014200) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772796951) (lf 66526426882121) (lf 3244369)) (node (lf 18144022470681) (lf 1532063) (lf 57731273482279) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 136350046027806) (lf 95118293082253) (lf 95118293082253)) (lf 11879653543) (lf 129207314800843) (lf 13872528070710125068344)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 792729753094504590) (lf 1728595) (lf 3359023)) (node (lf 50031738707979) (lf 3825655833) (lf 14698569931) (lf 3473755)) (node (lf 53328528744465) (lf 680003) (lf 13282128667113555558440) (lf 10939924496)))) (node (node (node (node (lf 4764852231) (lf 100065759117336) (lf 4764852231) (lf 4764852231)) (lf 1368227) (lf 118211393167559) (lf 129758144512170)) (node (node (lf 87420906365067) (lf 15704809578) (lf 87420906365067) (lf 87420906365067)) (lf 90068884532266470469812234) (lf 15906480269) (lf 3162371)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 5973385237) (lf 3473723)) (node (lf 10478020867438799962132) (lf 33539064487963) (lf 6376087631) (lf 3178857))) (node (node (node (lf 92919001391241) (lf 95667980976156) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 5973286983) (lf 15839592656)) (node (node (lf 82209907429036952849072140) (lf 136351119769646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288702989) (lf 114363102478478) (lf 3457297)) (node (node (lf 7896026202252887867526) (lf 15436914790) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094074901) (lf 118211661586583) (lf 3342661)) (node (lf 10551960966121102950414) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3424627))) (node (node (node (lf 13624254603) (lf 95668115193886) (lf 13624254603) (lf 13624254603)) (lf 6715398561535624495238) (lf 58829979639883) (lf 8121131061)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 26941189316623) (lf 114912858284177) (lf 3178789)) (node (lf 828750302635262088) (lf 1396146674501828630) (lf 66526963769417) (lf 3293523)) (node (lf 2214846489) (lf 102266796621982) (lf 1612345848116068390) (lf 3539325))) (node (node (node (lf 918828892453707914) (lf 12214255651) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653513) (lf 981897982156300426) (lf 16712106168)) (node (node (lf 954862087519248530) (lf 1015875) (lf 954862087519248530) (lf 954862087519248530)) (lf 3288719377) (lf 6107619411) (lf 3522863)) (node (lf 87421711769747) (lf 3825639449) (lf 120410617757850) (lf 3375457)) (node (lf 88521357631633) (lf 1679561) (lf 15638257833) (lf 9664225296))))) (node (node (node (node (node (lf 1138823) (lf 9664503824) (lf 1138823) (lf 1138823)) (lf 88521223381137) (lf 125358554317000) (lf 15638012073)) (node (node (lf 25840603766799) (lf 13825761358) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123400) (lf 7315497035) (lf 14020102025498824900668)) (node (node (lf 47830836387863) (lf 15369617486) (lf 47830836387863) (lf 47830836387863)) (lf 11879702701) (lf 120410953392339) (lf 3326259)) (node (lf 102814874558603) (lf 94300641405253634983526424) (lf 14698520733) (lf 3539297))) (node (node (node (lf 11208302727) (lf 119856968712216) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 127008023109831) (lf 1941613)) (node (node (lf 113809185431687) (lf 100067235512366) (lf 113809185431687) (lf 113809185431687)) (lf 129204361715851) (lf 43435743043599) (lf 3293443)) (node (node (lf 100615582834823) (lf 126458467762266) (lf 100615582834823) (lf 100615582834823)) (lf 92484965266054652776169490) (lf 2007253) (lf 3375425)) (node (lf 6936696433977169445004) (lf 1414163272303001626) (lf 1843297) (lf 3391851))) (node (node (node (lf 900812294115631238) (lf 117658213859356) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628540203047) (lf 14027399367) (lf 129757943038128)) (node (node (lf 114908697059465) (lf 117659958689846) (lf 114908697059465) (lf 114908697059465)) (lf 12684992683) (lf 53331750412361) (lf 3277083)) (node (node (lf 84628054252200188107210760) (lf 1015909) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 118211594469526) (lf 3244363)) (node (lf 10805829775) (lf 68723570745373) (lf 893029) (lf 3375481))) (node (node (node (lf 13624369291) (lf 117658348077086) (lf 13624369291) (lf 13624369291)) (lf 3288670247) (lf 99740291233316286277107722) (lf 134705476960436)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (lf 1360112928808026126) (lf 123709085556881) (lf 3326245)) (node (lf 50031738724379) (lf 101717107859607) (lf 103972048137830297449857048) (lf 3490135)) (node (lf 18143888220177) (lf 8657510449) (lf 127558852821190) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 136349106503696) (lf 1335435) (lf 1335435)) (lf 725166411895472272) (lf 56630687948871) (lf 1630362445917470794)) (node (node (lf 43432789794827) (lf 14631067738) (lf 43432789794827) (lf 43432789794827)) (lf 58827831877675) (lf 1679563) (lf 25636634718)) (node (node (lf 47832446984211) (lf 13825441870) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 119861130461395) (lf 3473719)) (node (lf 120407194820747) (lf 136901614297241) (lf 119860996178076) (lf 3342691))) (node (node (node (lf 13355835527) (lf 126454038577176) (lf 13355835527) (lf 13355835527)) (lf 1417385) (lf 1035945575865450695) (lf 13429788191944442740780)) (node (node (lf 113811198697611) (lf 117659421818926) (lf 113811198697611) (lf 113811198697611)) (lf 8633913990596238000266) (lf 12322848423038629232654) (lf 3449251)) (node (node (lf 118209782145171) (lf 15033213024) (lf 118209782145171) (lf 118209782145171)) (lf 837768498751226002) (lf 48934106587207) (lf 3506497)) (node (lf 18144022421519) (lf 846779546229620890) (lf 12987084341976450596896) (lf 3244397))) (node (node (node (lf 1812062219) (lf 15369207836) (lf 1812062219) (lf 1812062219)) (lf 88859811084653856798556166) (lf 14027399305) (lf 203417436569682)) (node (node (lf 7674638247921714299016) (lf 15369420854) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906250925) (lf 12396644407632502292552) (lf 3522845)) (node (node (lf 101715094462601) (lf 15436054630) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759956) (lf 53332287348809) (lf 3457359)) (node (lf 10671546511) (lf 103916332548268) (lf 1941733) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 15369224222) (lf 86321394720907) (lf 86321394720907)) (lf 3288670217) (lf 129207314784459) (lf 66527500640313)) (node (node (lf 14161240211) (lf 13825065027) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 14027399313) (lf 3162411)) (node (lf 50029859659787) (lf 3825655861) (lf 1558297154224275482) (lf 3359067)) (node (lf 53328528777233) (lf 1441222253261226016) (lf 1908841) (lf 85771570872336)))) (node (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (lf 352291) (lf 98530627489893313900199942) (lf 130307900334251)) (node (node (lf 43433863536647) (lf 15435874339) (lf 43433863536647) (lf 43433863536647)) (lf 58827831861259) (lf 15906513101) (lf 8658034785)) (node (node (lf 47832446984199) (lf 15369683030) (lf 47832446984199) (lf 47832446984199)) (lf 32439284441139) (lf 1744981) (lf 3359035)) (node (lf 8043618171440365453450) (lf 1116994424628740264) (lf 6510338127) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876141) (lf 1035945575865442438) (lf 1067481769849749676)) (node (node (lf 6420178585566483398790) (lf 15369355310) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3020251149) (lf 113813078204559) (lf 3383707)) (node (node (lf 118209782145159) (lf 136354475212896) (lf 118209782145159) (lf 118209782145159)) (lf 4094107701) (lf 12617996333166656897046) (lf 3195205)) (node (lf 52228882915343) (lf 4094124061) (lf 15101198496) (lf 3482023))) (node (node (node (lf 5033385995) (lf 10469998620) (lf 5033385995) (lf 5033385995)) (lf 127005875364007) (lf 50033081294923) (lf 2007157)) (node (node (lf 1204243) (lf 12214829110) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 114912858316945) (lf 3473695)) (node (lf 828750302635278484) (lf 31339772698647) (lf 66526426882073) (lf 3260753)) (node (lf 18144022470673) (lf 1499311) (lf 56631493189671) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 10604216350) (lf 112710479126669) (lf 112710479126669)) (lf 12416524455) (lf 120410416439435) (lf 13872528070709319761976)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 5839167571) (lf 3408175)) (node (lf 85231410240267290920763402) (lf 8120639543) (lf 14698569883) (lf 3490139)) (node (lf 6509830169) (lf 811075) (lf 13282196222757233557544) (lf 95667175669776)))) (node (node (node (node (lf 2617434119) (lf 102264782405656) (lf 2617434119) (lf 2617434119)) (lf 1400995) (lf 127007486189767) (lf 1062978719843958954)) (node (node (lf 96216999387275) (lf 16643981347) (lf 96216999387275) (lf 96216999387275)) (lf 129204361732267) (lf 1695823) (lf 3187075)) (node (node (lf 118207768879251) (lf 14362312790) (lf 118207768879251) (lf 118207768879251)) (lf 32439284424723) (lf 7852433429) (lf 3506491)) (node (lf 10478020867438799962124) (lf 33539064422427) (lf 6376087583) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 7047028807) (lf 15839592624)) (node (node (lf 79724190736521) (lf 11677958190) (lf 79724190736521) (lf 79724190736521)) (lf 7315267629) (lf 114363102445710) (lf 3211543)) (node (node (lf 7896026205551422750854) (lf 15704342629) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058227) (lf 14430126278) (lf 3162439)) (node (lf 10551960965571011592206) (lf 68723570860061) (lf 126459139874978) (lf 3506547))) (node (node (node (lf 10403045515) (lf 100066161770526) (lf 10403045515) (lf 10403045515)) (lf 8486322024707362447522) (lf 50033081278475) (lf 8389566549)) (node (node (lf 3422740499) (lf 119859250413626) (lf 3422740499) (lf 3422740499)) (lf 25841409253391) (lf 15101206735) (lf 3195173)) (node (lf 1269787) (lf 1396146674501730326) (lf 53332287234073) (lf 3342675)) (node (lf 53328528793625) (lf 4094107697) (lf 1612345298024710182) (lf 3359103))) (node (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (lf 15637815465) (lf 1053955576194228362) (lf 16712007864)) (node (node (lf 1237015) (lf 117661569302606) (lf 1237015) (lf 1237015)) (lf 3288702993) (lf 50033618214931) (lf 3211569)) (node (lf 87421711769739) (lf 8120639541) (lf 15101288661) (lf 3408225)) (node (lf 123705863954589) (lf 1745097) (lf 136904835915977) (lf 113259361976336))))) (node (node (node (node (node (lf 1204359) (lf 15369109520) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 1630279) (lf 9150634525732254580904)) (node (node (lf 43432789811215) (lf 14362001443) (lf 43432789811215) (lf 43432789811215)) (lf 1400875) (lf 7315529805) (lf 1711438235534524476)) (node (node (lf 47832447000599) (lf 126457662455886) (lf 47832447000599) (lf 47832447000599)) (lf 97318524493969) (lf 118211795902611) (lf 3359031)) (node (lf 120407060603019) (lf 101717107974297) (lf 15101239453) (lf 3162467))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 1384611) (lf 118211393151111) (lf 68726792478797)) (node (node (lf 113810124972175) (lf 102266258800686) (lf 113810124972175) (lf 113810124972175)) (lf 129205167022219) (lf 12322848423588720623686) (lf 3326211)) (node (node (lf 118207768879239) (lf 128657491050586) (lf 118207768879239) (lf 118207768879239)) (lf 102816485367955) (lf 1745045) (lf 3408193)) (node (lf 1302559) (lf 1414163272302936090) (lf 53332287299617) (lf 3457387))) (node (node (node (lf 900812294652502150) (lf 119857237147676) (lf 900812294652502150) (lf 900812294652502150)) (lf 56628003266567) (lf 15638012103) (lf 7852548147)) (node (node (lf 97317584773263) (lf 119858981978166) (lf 97317584773263) (lf 97317584773263)) (lf 15906218155) (lf 53331750412305) (lf 3293467)) (node (node (lf 84122774184073) (lf 1876092) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 53332287348821) (lf 3293515)) (node (lf 87421577519247) (lf 95509714816837451367415836) (lf 958565) (lf 3408249))) (node (node (node (lf 13624500363) (lf 119857371365406) (lf 13624500363) (lf 13624500363)) (lf 3825541159) (lf 120410416455883) (lf 2039929)) (node (node (lf 14161191059) (lf 128655343566906) (lf 14161191059) (lf 14161191059)) (lf 97318524510375) (lf 14027432081) (lf 3162407)) (node (lf 32437673615379) (lf 12282290327) (lf 1794139) (lf 3539287)) (node (lf 2214830105) (lf 1441222253529727024) (lf 127558852821158) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 9664692240) (lf 1335443) (lf 1335443)) (lf 1008894837821505680) (lf 47834057990151) (lf 1630362445917470762)) (node (node (lf 43433863536651) (lf 15033172003) (lf 43433863536651) (lf 43433863536651)) (lf 32438747488267) (lf 15906480331) (lf 8658067577)) (node (node (lf 30238650327047) (lf 119861129461846) (lf 30238650327047) (lf 30238650327047)) (lf 11879653521) (lf 117661972979858) (lf 3506487)) (node (lf 120409073901723) (lf 136901614280857) (lf 123159531061404) (lf 3359079))) (node (node (node (lf 11208417415) (lf 128653061865496) (lf 11208417415) (lf 11208417415)) (lf 1482921) (lf 963883583378350214) (lf 15906726093)) (node (node (lf 113810124955783) (lf 119858445107246) (lf 113810124955783) (lf 113810124955783)) (lf 1417261) (lf 114912858300615) (lf 3482023)) (node (node (lf 100615985488007) (lf 15369764960) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 48934106587159) (lf 3522881)) (node (lf 52229017165847) (lf 1548349) (lf 106390194929471083827036192) (lf 3309933))) (node (node (node (lf 2885804043) (lf 126454307012636) (lf 2885804043) (lf 2885804043)) (lf 88859811120682653817520134) (lf 15638012041) (lf 203417436569650)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 12396576851988690042896) (lf 3359007)) (node (node (lf 101715631349897) (lf 136355146301546) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 66526963769431) (lf 3490127)) (node (lf 720663361889681550) (lf 1532087) (lf 2007269) (lf 3219847))) (node (node (node (lf 95117487743115) (lf 126454441230366) (lf 95117487743115) (lf 95117487743115)) (lf 7046832169) (lf 120410282221707) (lf 13872528070710125199448)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524477583) (lf 15101206673) (lf 3244331)) (node (lf 50031738740763) (lf 66524279136309) (lf 1558297154224209946) (lf 3391835)) (node (lf 6509830173) (lf 581699) (lf 66527500755017) (lf 86871082516496)))) (node (node (node (node (lf 1543626759) (lf 10939990040) (lf 1543626759) (lf 1543626759)) (lf 417827) (lf 98531217785703672605851654) (lf 130307900137643)) (node (node (lf 43433863667727) (lf 15436374118) (lf 43433863667727) (lf 43433863667727)) (lf 90067113590792198824411146) (lf 1941709) (lf 1056889)) (node (node (lf 84023517546404981246148614) (lf 126458199326806) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3691421747) (lf 5973385299) (lf 3391803)) (node (lf 1286173) (lf 1531963) (lf 6510338079) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 10469269532) (lf 84122371432583) (lf 84122371432583)) (lf 1876149) (lf 1646665) (lf 15906709713)) (node (node (lf 7600842263877932630150) (lf 126455514972206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315234859) (lf 114363102478534) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 15033401440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825639445) (lf 12617996333166656798742) (lf 3227973)) (node (lf 10551960966121102983190) (lf 8389107771) (lf 1859683) (lf 3359091))) (node (node (node (lf 5033517067) (lf 10603487262) (lf 5033517067) (lf 5033517067)) (lf 127005338427527) (lf 58829174317131) (lf 8389599349)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 26941189349415) (lf 123709085573321) (lf 3490079)) (node (lf 828746454143238280) (lf 30239992635415) (lf 66526963769429) (lf 3162451)) (node (lf 2214846493) (lf 1499295) (lf 1612345848116297798) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 11677319203) (lf 112711552966797) (lf 112711552966797)) (lf 15637749927) (lf 129206509461643) (lf 16712106216)) (node (node (lf 117108525703317) (lf 15704342595) (lf 117108525703317) (lf 117108525703317)) (lf 3288719405) (lf 6107603027) (lf 3440943)) (node (lf 85232590831888008332066826) (lf 66524279136297) (lf 14698504347) (lf 3539291)) (node (lf 6509830161) (lf 630857) (lf 16712016103) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 1466531) (lf 113812943986823) (lf 129758144315562)) (node (node (lf 113809185431691) (lf 16644333688) (lf 113809185431691) (lf 113809185431691)) (lf 102815948431499) (lf 44535523139655) (lf 3195139)) (node (node (lf 87421443301511) (lf 123159932829786) (lf 87421443301511) (lf 87421443301511)) (lf 3959873587) (lf 1745107) (lf 3522875)) (node (lf 86322065875085) (lf 32439015923739) (lf 6376054863) (lf 3309929))) (node (node (node (lf 110512261177481) (lf 102265050841116) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 5973352521) (lf 129757943038128)) (node (node (lf 97316511015053) (lf 102266795671606) (lf 97316511015053) (lf 97316511015053)) (lf 7315365933) (lf 113813011087502) (lf 3490073)) (node (node (lf 1253401) (lf 15705350250) (lf 1253401) (lf 1253401)) (lf 12148170901) (lf 118211594469526) (lf 3211591)) (node (lf 10805829787) (lf 8389107765) (lf 128658163130530) (lf 3277173))) (node (node (node (lf 11476787339) (lf 102265185058846) (lf 11476787339) (lf 11476787339)) (lf 8486285992611741450374) (lf 58829174300683) (lf 8389566517)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 1360113478899417126) (lf 123709085573265) (lf 3227941)) (node (lf 17044376608779) (lf 1396146124410372118) (lf 66526963769369) (lf 3359063)) (node (lf 2214846481) (lf 4094107681) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 17043571204107) (lf 12482723875) (lf 17043571204107) (lf 17043571204107)) (lf 12416524425) (lf 1053962173263995018) (lf 136905574121656)) (node (node (lf 17044108140563) (lf 119860592590926) (lf 17044108140563) (lf 17044108140563)) (lf 3288670225) (lf 5839151123) (lf 3244337)) (node (lf 120407194837147) (lf 3825541145) (lf 15101288653) (lf 3440993)) (node (lf 88521357598865) (lf 1876169) (lf 136904835915945) (lf 117657408552976))))) (node (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 47834058006599) (lf 1925227)) (node (node (lf 43433863553039) (lf 14362632278) (lf 43433863553039) (lf 43433863553039)) (lf 32438747504683) (lf 5436448781) (lf 1711438235534458940)) (node (node (lf 30238650327059) (lf 128656685744206) (lf 30238650327059) (lf 30238650327059)) (lf 11879702697) (lf 120410819158163) (lf 3408183)) (node (lf 120409073885339) (lf 136901614297269) (lf 15101173917) (lf 3228003))) (node (node (node (lf 10134610055) (lf 10201374744) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 127007486173319) (lf 68726792478765)) (node (node (lf 113811198713999) (lf 11677491246) (lf 113811198713999) (lf 113811198713999)) (lf 6862972516324592599178) (lf 12322848423588720623630) (lf 3350935)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 837769598330101922) (lf 16443416725) (lf 3440961)) (node (lf 18144022454295) (lf 1414162721943142426) (lf 12987084341976450662480) (lf 3539307))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (lf 56628540137479) (lf 13490512009) (lf 7852417075)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685025453) (lf 53331750395921) (lf 3391773)) (node (node (lf 101715094462613) (lf 128658296356966) (lf 101715094462613) (lf 101715094462613)) (lf 16443220149) (lf 66526426882133) (lf 3342667)) (node (lf 10671579287) (lf 103916399665309) (lf 1876195) (lf 3424633))) (node (node (node (lf 7453250302387237781643) (lf 123155906297886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046766631) (lf 129206509478091) (lf 66528306077785)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 15101206729) (lf 3211559)) (node (lf 50029859659795) (lf 828762948696850582) (lf 50033349713947) (lf 3178841)) (node (lf 53328528777241) (lf 1441222253529727008) (lf 127558852591782) (lf 3539327)))) (node (node (node (node (lf 89070240874630) (lf 85772107743256) (lf 89070240874630) (lf 89070240874630)) (lf 1008894837821472912) (lf 56630151012359) (lf 1630362445917274154)) (node (node (lf 25840603750407) (lf 15033720928) (lf 25840603750407) (lf 25840603750407)) (lf 58827831894059) (lf 13758980237) (lf 8658067553)) (node (node (lf 47830836371463) (lf 123159664394326) (lf 47830836371463) (lf 47830836371463)) (lf 797232803100295312) (lf 119860996235410) (lf 3522871)) (node (lf 120409073868947) (lf 136901614182553) (lf 6510338139) (lf 3408231))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 1876137) (lf 1035941177416278150) (lf 15906726061)) (node (node (lf 113811198697607) (lf 123156980039726) (lf 113811198697607) (lf 113811198697607)) (lf 3288703019) (lf 114912858300559) (lf 3514795)) (node (node (lf 118208171532423) (lf 126458870415456) (lf 118208171532423) (lf 118208171532423)) (lf 3825639475) (lf 48934106488855) (lf 3547567)) (node (lf 17044242358287) (lf 4094124085) (lf 12987084341976047943712) (lf 3342701))) (node (node (node (lf 5033287691) (lf 128653330300956) (lf 5033287691) (lf 5033287691)) (lf 100616656707719) (lf 1044949476249747592) (lf 203417436438578)) (node (node (lf 7674638256168252850312) (lf 128655075131446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 123709085573325) (lf 3408159)) (node (node (lf 6789122479188201341064) (lf 15704490090) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772796967) (lf 53332287348761) (lf 3211601)) (node (lf 1318945) (lf 1532079) (lf 1892455) (lf 3375485))) (node (node (node (lf 112709673787531) (lf 128653464518686) (lf 112709673787531) (lf 112709673787531)) (lf 7046897705) (lf 129206375243915) (lf 13872528070710125199416)) (node (node (lf 86321931657363) (lf 14630469699) (lf 86321931657363) (lf 86321931657363)) (lf 11745452175) (lf 8265082710607389065360) (lf 3309867)) (node (lf 50031738707987) (lf 3825655849) (lf 12765570287405265141786) (lf 3440987)) (node (lf 2214797329) (lf 614467) (lf 66527500754985) (lf 9663963152)))) (node (node (node (node (lf 2617368583) (lf 95667712540696) (lf 2617368583) (lf 2617368583)) (lf 811043) (lf 98531217821732469624815622) (lf 129758144512202)) (node (node (lf 81605370651179753903570950) (lf 15704342563) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 90068884478223274941366282) (lf 1679501) (lf 1056865)) (node (node (lf 87421443301523) (lf 128657222615126) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 7852433491) (lf 3440955)) (node (lf 33537319477275) (lf 33539064487979) (lf 6376087639) (lf 3539303))) (node (node (node (lf 110511187370119) (lf 10940022812) (lf 110511187370119) (lf 110511187370119)) (lf 1026919682631073954) (lf 5436416071) (lf 15638077617)) (node (node (lf 1187857) (lf 128654538260526) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 936862535504150670) (lf 3211535)) (node (node (lf 7895918115861830975622) (lf 15435874405) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852204085) (lf 12617996332616565440534) (lf 3293509)) (node (lf 10551960966121102983182) (lf 33539064504349) (lf 7181492323) (lf 3391859))) (node (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (lf 127005875298439) (lf 58829979623499) (lf 8121131093)) (node (node (lf 1812111379) (lf 113262180548666) (lf 1812111379) (lf 1812111379)) (lf 26941189349391) (lf 14027448521) (lf 3522847)) (node (lf 828750302635278472) (lf 1396146674501828646) (lf 53332287332377) (lf 3277139)) (node (lf 53328528793629) (lf 1433759) (lf 1612345848116297766) (lf 3506557))) (node (node (node (lf 918828891648401546) (lf 11678277678) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416589993) (lf 129207314768011) (lf 136905574121656)) (node (node (lf 117110136348821) (lf 16643981379) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 5704933395) (lf 3457327)) (node (lf 85232590957988797898440714) (lf 66524279136281) (lf 120410684874907) (lf 3318163)) (node (lf 88521357631641) (lf 11953940565911115726914) (lf 15638257865) (lf 102264245534736)))) (node (node (node (node (lf 4765048839) (lf 113259898847256) (lf 4765048839) (lf 4765048839)) (lf 1859747) (lf 127008023060679) (lf 1062978719843958954)) (node (node (lf 87420906365063) (lf 1015843) (lf 87420906365063) (lf 87420906365063)) (lf 129205167038635) (lf 44535523139599) (lf 3227907)) (node (node (lf 100615985504407) (lf 14630559834) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 16443416787) (lf 3277117)) (node (lf 10537361557) (lf 11584825526706189451290) (lf 6376054815) (lf 3342697))) (node (node (node (lf 110512261243017) (lf 10469531676) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 7047094345) (lf 15839396016)) (node (node (lf 88520417992841) (lf 12214362166) (lf 88520417992841) (lf 88520417992841)) (lf 7315234829) (lf 1712209) (lf 3162395)) (node (node (lf 48929945346069) (lf 16643981413) (lf 48929945346069) (lf 48929945346069)) (lf 16443154611) (lf 14430126230) (lf 3342663)) (node (lf 88521357582479) (lf 8389107757) (lf 827491) (lf 3342709))) (node (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (lf 8486322021408760414342) (lf 99739700883462732043010058) (lf 112434676557187076642734132)) (node (node (lf 3422773267) (lf 12483076154) (lf 3422773267) (lf 3422773267)) (lf 1360113478899417102) (lf 14027448465) (lf 3260709)) (node (lf 32437673631771) (lf 12416639143) (lf 66526426767385) (lf 3408215)) (node (lf 53328528793617) (lf 4094042145) (lf 128108608413863) (lf 3408255))) (node (node (node (lf 17043571204103) (lf 12483584058) (lf 17043571204103) (lf 17043571204103)) (lf 15637881001) (lf 1679437) (lf 68727329366077)) (node (node (lf 17044108140551) (lf 123159127523406) (lf 17044108140551) (lf 17044108140551)) (lf 11215841098488869093392) (lf 6107586579) (lf 3162419)) (node (lf 102814874558611) (lf 8120639529) (lf 15101288605) (lf 3490145)) (node (lf 123705863954585) (lf 1745101) (lf 16712016073) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254e1f683f30ba9 0x255625e84430971 0x1b323c6c7dd0f19 0x255e39186cd8fba) (w 0x1e444acc7c90de9 0x25763ee872292b7 0x6d24afc95707d1 0x174059496182da)) (q (w 0x259626984b892c7 0xfac396c6b10e59 0xfac357872a92cf 0x1f243e349698daa) (w 0x19bc4b6c72712d7 0x5b446e496f87d6 0x25ce3ee86f092e3 0x1f1e3e387c90ef9))) (q (q (w 0x238a4bac6710b5a 0x1de24bbc92302da 0x25ee0dc89798d9a 0x25f635987db0d15) (w 0x1f6a4bfc7dd0ef1 0x260e3bc89818fba 0x261e2d689858d16 0x1e4a4c4c7dd0e25)) (q (w 0x26362ed898b8d5a 0x19ba4c0c9810f85 0x2574378498f8f86 0x264601384ba8de3) (w 0x264e26984d90805 0x1b5a4cac4690805 0x90c16e49978d62 0x266e3f2868a9333)))) (q (q (q (w 0x1b5c34586b10fcd 0x1bdc3d986d28daf 0x267620284bc8da7 0x21124cfc4050975) (w 0x15024d0c3e70766 0x164448649a3824a 0x165c48e49a58b1e 0x6da4d2c9a5121e)) (q (w 0x165443249a782da 0x166c43349a98b1e 0xb7a4d5c9a9123a 0x216442e89ad851e) (w 0x7840ee8800935f 0x1bfe3e586fe9363 0xf924d9c37306ad 0x110c2a049b5876a))) (q (q (w 0x10bc2688402936f 0x4040dc49b98886 0x262439149bb83b6 0xed41f383a1137b) (w 0x17924dfc68f03c2 0x255c0dc425384a6 0x1f4c3bd49c187d2 0x136c2d949c38fa2)) (q (w 0x271e443800e938b 0x1dfa4e4c6b30f9d 0x272e395877f8f02 0x16ca3a5c7b30e95) (w 0x1e043a649cd89ce 0x1aae35587088e9b 0x1c924bcc9790b55 0xfa44e7c7d10fa6))))) (q (q (q (q (w 0x274e2cb886493a3 0x1c6a4eac7dd0ed5 0x1f4c38a49d78d5e 0x1dca4ecc6cf0e2b) (w 0x1a4449a49d793ae 0x222e445800e93b7 0x3a4eec8a1001d 0x21fc00749df911e)) (q (w 0x27860bc817b10ff 0x1b8c1fb86a70e71 0x279626a840293c7 0x27924f3c4230969) (w 0x1f8434549e58afa 0x22b405888fc8fc3 0x16642ce890c93d3 0x222c05488fc93d7))) (q (q (w 0x27be35686f693db 0x23fa4f8c72905c2 0x3a4f9c9df0152 0x164444388fb0152) (w 0x167448749f593e6 0x27d64fa89f78b26 0x27e647f80b1115d 0x164447d80b11155)) (q (w 0x164445749f993f2 0x133c20149fb9156 0x21cc2cf891a93fb 0x21842cf88fa93ff) (w 0x16842ce88629403 0x165c4624a019402 0x22440074a039186 0x2482502c4031123)))) (q (q (q (w 0x1c12503c92d0b1e 0x25b43384a098fba 0x283650487229417 0x1f243b04a0f86b6) (w 0x14d4508c6d10ec3 0x1d763ee875c9427 0x1aac3684a158f86 0x21ee43d800e942f)) (q (w 0x1bdc50cc7b30fc5 0x286e17086f78d16 0x246237cc6b10df1 0x287e4618a1d86e6) (w 0x2342510c31d06b9 0x288e46388c30a9a 0x1f42512c75d0ef1 0x1abc36a4a278fa6))) (q (q (w 0x231c1b989328d5f 0x1c443e686da8dab 0x221c11b47118446 0x1cc41fb48879226) (w 0x251445082369453 0x88c35386e29143 0xfdc19a87390d4f 0x1aa43db864e866b)) (q (w 0x167c2c888668dc7 0x28b629c84bc9457 0x28be46e859111b1 0xe8a518c5090a7d) (w 0x1db42b54a33863a 0x27c41f44a358d52 0x28e63e9876c946f 0x28f62b58a3b8ebe)))))) (q (q (q (q (q (w 0x21c251fc5f51229 0x552520c8670d26 0x25643844a438236 0x21642cf88aa8e13) (w 0x12d402f80b292b3 0x167c4894a458976 0x284c0dc4a4790d6 0x274e4e988629493)) (q (w 0x274c2cf859b1219 0x292e27c892293a7 0x29361da83b310a5 0x1a2c1f4895d0fb5) (w 0x2132527c3c112bb 0x22ea528c8e30766 0x249a529c8390782 0x242252ac8710b36))) (q (q (w 0x246252bc8710b42 0x6e252cc8710b3e 0x1c441c1496992d2 0x3a388c93f0707) (w 0x220c0074a5b90ee 0x243c2ca88629107 0x16544364a5d9456 0x16dc4374a5f925e)) (q (w 0x298e2db893094c3 0x3e2532ca610b2a 0x1654496433d867a 0x165442b4a6790d6) (w 0x1b4c0dc488f911e 0x26e432046d385c2 0x29ae282853e94d3 0x190212ec21904b9)))) (q (q (q (w 0x1812536c27104ea 0x29be31f863b0892 0x1f92538c33f0655 0x1b5c0dc47e58f02) (w 0x17242e6867694e7 0x18c30e85bc94eb 0x22ac2a688b894ef 0x1e863ee87a094f3)) (q (w 0xe9253dc4270975 0xfaa53ec3bb051e 0x27c41f54a7f85f2 0x1ee24f8c68905f2) (w 0x2a0638b87b98f92 0x31a541c48908f9 0x1ed2542c05700ba 0x124c31947dd8fba))) (q (q (w 0x8bc13f86410c76 0x8ac1188392950f 0x2a2e32a86849513 0xc3a354c6a90fa2) (w 0x27c43ff4a8d84ee 0x23f44f480a50486 0x27a603d85930b1e 0x1a14547c9cf07cd)) (q (w 0x248a549c3c11523 0x27c254ac8c50486 0x7b45494a978486 0x1f4c3834a938d12) (w 0x27243da4a998f6e 0x19344e4c6850f6b 0x2a6e344831d0776 0x19ca54ec27f089d))))) (q (q (q (q (w 0x4a40074a9f8f86 0x12fc25d4aa1825e 0x2a962e586329547 0xe8a553ca270f89) (w 0x27c2554c3e7137a 0x1c2417149f183ea 0x23fc2cc891c9557 0x2abe3e58698955b)) (q (w 0x2ac611180010db2 0x19ba559c2890522 0x2943fb4ab58bd6 0x21c255bc8d710ba) (w 0x1f4c3db4ab98caa 0x2aee179863e8f6f 0x253255ec28f05c5 0x2ae44394abf86e6))) (q (q (w 0x2b06228860a9573 0x1bc616f86f107d1 0x2b0e34482f9076a 0x1a6634d86990001) (w 0x16ba34dc4430861 0xbc25d45af8aba 0x2b1e18e83a0958b 0x12e2564c18913bd)) (q (w 0x184234dc4bd0d36 0x1c4c5194acb8b6e 0x1c4e1f487230d66 0x1c14566c31d06b1) (w 0x2b3e1f387230d66 0x2b461b88373105d 0x96a569c9bd0749 0xa3c45c425b8432)))) (q (q (q (w 0xdcc4514ad591ce 0x21041b98a9295af 0x2302549c6550b26 0x242256cc8c70b26) (w 0x24d256dc9330b26 0x23f256ec90b0b26 0x2ab6556858f0b26 0xe9a56fc4d70805)) (q (w 0x1ac438e4ae1863a 0x1c7631186868d63 0x2b8e34483bb0d09 0x176a572c3711041) (w 0x171c2dd4ae78486 0x26243e745bb843e 0x1ab43854ae98746 0x18403186208d5b))) (q (q (w 0x2ba6574868495d7 0x2bb602e805f0c41 0x2bbe47f859111f5 0x2bc64fb89a508e2) (w 0x2182579c37307d5 0x219a57ac5930b2a 0x2bd657a88ff0b42 0x2aa257bc9ab08e2)) (q (w 0x2aa618e86890766 0x2be640885951049 0x2bee463859510b5 0x2bba57ec31d0ca1) (w 0x223c0074aef93ee 0xf9c5068358911f 0x1d543e586d895ff 0x165442c4b018446))))))) (q (q (q (q (q (q (w 0x16544374b03915e 0x1ecc3d24b059262 0x1ab635687928f4b 0x1c1c3d1c7d30f45) (w 0x164c4414b078c22 0x147c2864b0993be 0x2c3626b84ba9617 0x27b2587c6b10741)) (q (w 0x126c05689f30b1e 0x163c46e49ed955a 0x188c31c4b1191b6 0x24bc2c789229627) (w 0x24c42c78924962b 0x24bc2c98904962f 0x2c6e1b98ada9633 0x1cc43aac7cb0ea9))) (q (q (w 0x1d063e58740963b 0x279258fc6551215 0x2c862d989e58af6 0x2c8e05680b114b5) (w 0x16ca592c4710af1 0x10642a04b278386 0x2cae28e84029653 0x2cbe5948b2d8a7e)) (q (w 0x17623c8c7c90f21 0x12f23e4c2dd12b6 0x16c25c495b8846 0x2cce2be84029663) (w 0x12d259ac0b10971 0x39c29f4b378832 0x18fc13d86049673 0x10942a14b3b8c72)))) (q (q (q (w 0xd6c38482dc967b 0x2cfe2b8853c8e13 0x19d433d83450cc5 0x2d0e2bd8b329683) (w 0x2cb25a2c1c30971 0x193a596c4190922 0x1a2418e83bb1392 0x2d1e0e085b29393)) (q (w 0x2d262ec86ad06b5 0x27f25a5c51d0a1d 0x27bc16f49fd89aa 0x2d3e26d84b4969b) (w 0x248240ac815001d 0x1a1a5a8c9030b32 0x1ace3598b538f9e 0xfdc0008aaf0e61))) (q (q (w 0xc4c18d8ab08e63 0x24242cc8926955f 0x2d5e28e853e96ab 0x100a112c225001d) (w 0x17345a04b5989ce 0x16644604b5b8cea 0x16644114b5d918a 0x12442d94b5f903e)) (q (w 0x23f42cb88fa96c3 0x278c11149eb93d6 0x23642cb88da93c7 0x24340b1884296c7) (w 0x22ac2cb88ac96cb 0x20842cb882296cf 0x228c1b8881696d3 0x8bc01e840296d7))))) (q (q (q (q (w 0x241c2c98930807b 0x22a42c988ae96db 0x73403184bc96df 0x11c425a4b718152) (w 0x19d413f867896e7 0xd6450683ea96eb 0x2de604187f496ef 0x122c2bc4b7b9146)) (q (w 0x167c08181b496fb 0x17862f085ba96ff 0x6da5c0c7d30d9d 0xed40ee83a313b2) (w 0x1a2c4c086709707 0x16a25c2c6551303 0x28e43ef4b87930a 0x2e2e34585691713))) (q (q (w 0x1cc25c6c58f0d1e 0x179a5c7c45308b6 0x6e25c8c4490886 0xf9a5c9c359142e) (w 0xf9a5cac6910782 0x18ca505c6951416 0x1acc3b54633892a 0x111c022476b8ad2)) (q (w 0x2e6613e8b97804a 0x16b25cdc5f50c81 0x1db2512c535144a 0x15b44b0876d9702) (w 0x17ac3204b8182da 0xfac3398b9d85e6 0x13845ac4b9f8702 0x11640b0856c96b3)))) (q (q (q (w 0x18e416586329743 0x57c0da4ba38c82 0x2e9e2118542974b 0x1eea598c0631661) (w 0x2ea63b9864b0f02 0x1d1a5d5c27d0085 0x423086a50e42 0x14cc50881b8975b)) (q (w 0x44450981b4975f 0x2ec603580669427 0x205a5d9c4c30b59 0x1f943b14bb583b6) (w 0x2ede29a87e58d16 0x1f7a5dcc7df0d15 0x1f4634587d10fa6 0x1ce41fb47df8d02))) (q (q (w 0x2eee2da86208e73 0x1e4e3458a190f25 0x1c1250cc127102d 0x76c1ac85a912fe) (w 0x273c34347058202 0x2efe25f85aa977b 0x229231ac6350ce9 0x25fc2d34bc1876a)) (q (w 0x1e043b1497f8fb6 0x1f6c1da86b28ec7 0x21641e8868b114a 0x1f6e0888bb68d67) (w 0xe9c5dbc6b10fcd 0x1cb45ca4bc38d16 0x1c3e397870e978b 0x2f1e34583590fce)))))) (q (q (q (q (q (w 0x2f2629d802f0a7d 0x2f2e25c802b0969 0x2cf421280270979 0x21641e88bc0979b) (w 0x2f3e1dd83a29783 0x14ea5e8c4db1795 0x21625e9cbc9085e 0x10c25eac7f3014a)) (q (w 0x21625ebc4b51796 0x4440da4bd983be 0x1794139867a97b7 0x1cd41fb4bdd8bfa) (w 0x1794018842c8e6b 0x109c2f44bdf8bc6 0x2f8e2fa867497c3 0x21625f2c0290975))) (q (q (w 0x2a8408d8bb5976a 0xe9a43bc877001e 0x7d43f943a782da 0x2f9e2338bd69543) (w 0x15b25f4c6530d09 0x1cdc1fb4beb82da 0x2fb62cd868a8e6f 0x17542ed82670be5)) (q (w 0x7840fa8bd497df 0x14fc08d881697ab 0x25fc3454bf18aba 0x2c7658e83f692ff) (w 0x15e23b9c7810ee5 0xf4442c4bf38322 0x2edc3454bf5914a 0x2fde0888358976f)))) (q (q (q (w 0x2fe60b0816317e9 0x186430b806508f1 0x2ede5db83a297f7 0x286656b83811431) (w 0x16aa5fec4510c2d 0x15aa4c1cbed1306 0x18ea5c4c68b1712 0x12925f6c2f30bd6)) (q (w 0x108c29d4bff8816 0x300e2fa86389803 0x6da602c3811415 0x38c19e4c07810a) (w 0xcae10e832a81c7 0x198a12cc21904b1 0x87c2de433d8b9a 0xca610e83288b7b))) (q (q (w 0xaa2153c21b054d 0x86c15542a98436 0x97e10c825e8557 0x1812193c21d064d) (w 0x87453846058b92 0x198e4f689aa843b 0xa5a4f6c0a91645 0x17042f842978426)) (q (w 0x105e1f684168be3 0x1182231c3ef08c5 0xfbc22f446187de 0xa66109829888bf) (w 0x197a2f9c5c10be5 0x854191465f8b8a 0x92610882488647 0x18a2315c5c30c55))))) (q (q (q (q (w 0xfc428046298b86 0xa5610982948a03 0x92a126c2110499 0xfb420a424b8422) (w 0x104e1f68412882b 0x26ea2dcc2170b71 0x27e452e49bb8b2a 0x27d64fa8a5c93f3)) (q (w 0x2582538c11b14d5 0x163c2b649618b36 0x1c4644d87109647 0x29da5d6c3ef1759) (w 0x27a44d44a77843e 0x27a61098ab29353 0x2e3a512c5911449 0x163c5c34ab387de))) (q (q (w 0x293e3488a4e971f 0x1c124c1c5951305 0x1a8c00047058b2a 0x1a9635280008d47) (w 0x234ec69d0001 0x1a84000469f8d3e 0x1a8636c82228003 0x88a36cc6db0445)) (q (w 0x1b7c11146db8dba 0x88e37082228dbb 0x1a2a1fbc73307ed 0x1f8c34546df8fce) (w 0x1b1e3e986c68d17 0x1af235cc7b30d71 0x1e0436446bd8f02 0x1b2e39786ca8d93)))) (q (q (q (w 0x1cea370c7cb0f09 0x1f2c35f472f8f96 0x1b963e586e48d7f 0x1a72375c7cb0dd5) (w 0x1f3436c469d8f9a 0xfde3e683f68db3 0x1a7a399c7c10f0d 0x1f0436d469f8f82)) (q (w 0x1cd63e087348db7 0x239dc7b10ea5 0x1ec436e40018f62 0x1b163bb86c48dbb) (w 0x1d623a2c7770e89 0x1ddc35147538eee 0x1cde3bb87368d47 0x1a92381c7210e05))) (q (q (w 0x86400746a58e42 0x8a6114800e8433 0x3a10fc21f001d 0x89c007421b8436) (w 0x1c8642b800e844f 0x3a3acc895001d 0x22740074777906e 0x1e1644c800e8f03)) (q (w 0x8da007c7f1001d 0x2c11b4007800e 0x3600682368017 0x8de2df83f30b71) (w 0x27e22dcc5c70b79 0x1a444da45bd93ee 0x1ec62cf8bda8f0f 0x29da3d9c59b1701)))))))) (q (q (q (q (q (q (q (w 0x1a3c5c747c180c2 0x1f362cf87da8f97 0x12d23e9c68f1305 0x6bc25547db880a) (w 0x1d843a5856f0a6e 0x2ee43f0868b1472 0x1f9e22c8bfe8fc7 0x22a23f8ca390e91)) (q (w 0x1f9e25f84db0fce 0xb2c11586050c81 0x215e59d8837954a 0xf9a44ac163179d) (w 0x125431f48998766 0x17b42f789e2913b 0x26d64be87229307 0x278e3388a150a65))) (q (q (w 0x21624fbc46517ad 0x17c23e49f9836e 0x2e0625d84b514ef 0x2a925c7cc011151) (w 0x2f3e31c86410596 0x6e408781090d49 0x2ffe1df86a697b7 0x302640b8553173d)) (q (w 0x1e2a605cbbd07d1 0x26d41f54c0d8d4a 0x3046352875a981f 0x2c006800714b5) (w 0x305607d81cc9827 0x190431182f31815 0x2e22605c5f50c72 0x6d260bc4f917f2)))) (q (q (q (w 0x2aca60cc99b0d5e 0x1fc42b44c1b89fe 0x11642cc84f90fce 0x1a123f3c4db1152) (w 0x307652987f18fa2 0x161426d88a90b32 0x22e432a857b115a 0x307e45984031176)) (q (w 0x14ca610c6230d01 0x154c081856b1476 0x2fe42b54c2389f2 0x14fc50c83e6984b) (w 0x275461284f91156 0x1a143ec87cf0e5a 0x73c32a851d14a6 0x22ec2c288390b66))) (q (q (w 0x100c45c857b115a 0x2e5250ccc1f1166 0x188c1c08681139e 0x73c0ff8b3b102e) (w 0x28642cd85b310b2 0x22b42c28839183e 0x22ec45c86550af6 0x22ea60fc8b30806)) (q (w 0x16645c74c25983a 0x278a5c7c8ad16ce 0x2e3c50c49e3820a 0x100c2bd851d183e) (w 0x305c41c4a199166 0x2ee43238a34971f 0xd844518bc7184a 0x22ac29f80fb17f2))))) (q (q (q (q (w 0x19e41b48839171e 0x22b42c285230a3a 0x286445984030af6 0x22ac3f388b6946b) (w 0x136c31a8bd317f6 0x22d42bd88ad0a3a 0x100c2918be30b76 0x1dcc3ca47e79166)) (q (w 0x116420585d50ad2 0x2fe64da83e6971f 0xbcc34386230c7d 0x21643f38b46982f) (w 0x28d45b3859b0a7e 0x15ec456851d1432 0x1a023f3c8b30806 0x289c2b4864b0c12))) (q (q (w 0x28d63a584aa9433 0x17c00184310975 0x15aa5b3c47d168f 0x225634288950c8e) (w 0x228a60fc6470d09 0x188c30b4c2587aa 0xf044e88684984f 0x6d442c49d18caa)) (q (w 0x30ae07d85409853 0x2aca4f1c37713c5 0x194c3254407880e 0x1cdc3ce4c2d8b6a) (w 0x18a439b87ac985f 0x1e6c2f84c31857a 0x303411b4c338db2 0x30d602f8a5a981b)))) (q (q (q (w 0x1052602c3c11809 0x19e261bc6a50e7e 0x17d45ef4c3986c2 0x30f6278853e9877) (w 0xda461fc6530cf1 0xd8e1b1853e9883 0x15aa44ac1631129 0x2d843f34c4382c2)) (q (w 0x311e17989d0988b 0x20e445d81cf0c7e 0x1f9c24a85870922 0x15a2622cc451172) (w 0x17ac31c4ba99752 0x304e4598c129893 0x169a5c5c4591715 0x1dfc2988569093a))) (q (q (w 0x2ee44cd87611472 0x105a625c4f90fc2 0x2443984c4d8032 0x314613785f0989f) (w 0xf54452831d1145 0x3156090853e98a7 0x16ac62a81a910b1 0x1dfc278856d094e)) (q (w 0x266c5c58a390e9a 0x1eba62bc4591772 0xc2c6094c598d4e 0x31760f9881698b7) (w 0x1a0262fc1f307cd 0x19543ef4c61944e 0x14ec074850e98c7 0x319e20f8c658a82)))))) (q (q (q (q (q (w 0x31a634281e11781 0x2ee451388bb0caa 0xaf43144c6b9172 0x1954636c6810d0a) (w 0x130439a87ab1176 0x229c4588c6b0b56 0x15542ac8bb9144e 0x1eac3144c6b9172)) (q (w 0x107c2fb85e298df 0x12ac04886a498e3 0x14ec42c840502d6 0x1d3443a88a718aa) (w 0x266c3b984590ada 0x1ce45c584ff09e2 0x205c6358c570982 0x29e42ac85550aba))) (q (q (w 0x266c3bf88a71162 0x17ac5894c579172 0x1954635c66d0d02 0x289c3f0896b1176) (w 0x1dfc2d384bf1772 0x22e462b8c739336 0x319e1fd8c6698af 0x2b5c3378bed07d5)) (q (w 0x2b5e1da88a5079a 0x9625f6c0fb0a7d 0x31de0168c75824e 0x178a63cc1c10a7d) (w 0x110c31c4c7b883e 0x4842a04c7d888a 0x320617983ea98ff 0x31362538c4d0949)))) (q (q (q (w 0x12aa641c4291345 0x32162068535002a 0x19c2643c41f0bcd 0xc8a628c66d18a2) (w 0x3842804c8986a2 0x185a645c64d0c96 0x118a646c62d08d6 0x323e25484a5009e)) (q (w 0x2ed2247c48f0191 0x21de43b812f024a 0x30a25dac50914b5 0x1502614c0fb0242) (w 0x324e2ea8c91880a 0x22e264ac6a70f3d 0xc745744c7398e6 0x64441c88a50776))) (q (q (w 0x228c2bc815b030a 0x2f2452d812708ee 0x157440b8bf10a7e 0x1ed46454ae98caa) (w 0x1eb43aa823718da 0x31b639b8a290f12 0x216427581df0fe5 0x1dfc090844f0b56)) (q (w 0x49c12c87bb007e 0x268c2a085e70c96 0x31c420f85f70b6a 0x31b423f84c10806) (w 0x181c57484f10a06 0x156445388b11166 0x205c45685550a9a 0xfe2e786550aba))))) (q (q (q (q (w 0x1b7c396865515ad 0x31342d287e112d6 0x1cf43aa8c8b0c12 0x188c31283f71452) (w 0x289c3a686810d0a 0x1f845dc899b0f72 0x22c42e7803f116e 0x15542a68559114e)) (q (w 0x15c4574403f8caa 0x195434086230c2e 0x189458e8c8a8c13 0x1a0430488b70b6e) (w 0x1f845dc87b9144e 0x195401f88b50b76 0x156445688a71162 0x315c53c85550a9a))) (q (q (w 0xa9a01fc8b918e6 0x38460842c38586 0x91c325864d1916 0x17542ed80470cce) (w 0x49c2028a5b1146 0x2fc429f853b1792 0x15542a68875114e 0x22ea304c55d102e)) (q (w 0x78442c403f807e 0xe414147bb8242 0x17a422285e48507 0x2ba662485d495af) (w 0x150258ec08b0e61 0x10842a04c118852 0x313621084029893 0xfaa4bcc9790369)))) (q (q (q (w 0x46c52d4c578e46 0xed44ae4c6d824a 0x325e311864298e7 0x2aca60ec57f1839) (w 0x102c2984c99821e 0x327633486849937 0x14dc2b481671931 0x30744574c998ad6)) (q (w 0x22e445d8655007e 0xfec2218c64983b 0x32864e68c44993f 0x1a0417985eb192d) (w 0x25ac51383eb0cde 0x1b7c3f08bb90e5a 0x162c10288170702 0x16c462283f907f6))) (q (q (w 0xfc4578ca1039e 0x307445c88bb0caa 0xfe42fb8bce807f 0x311607d8c3c983b) (w 0x31aa64bc4f10c9d 0x15aa635ca2712d6 0x22cc5a04ca1988a 0xf9a651c5ff07f6)) (q (w 0x329633c8bc106d2 0xe82653c5811681 0x188c18e8619050a 0xf5435988a51146) (w 0x1c5442c8bc107a2 0x16042014ca99772 0x16ec6544cab8b06 0x32ac2fd8b40995b))))))) (q (q (q (q (q (q (w 0x22cc0f688390b02 0x19de3298676995f 0x289c1f3868506d2 0x16ac3c1877b0e5a) (w 0xa5a658cc0b097e 0x3042659c6db0dda 0x4bc2a04cb5825e 0x32c62fa8cb0996f)) (q (w 0x32e601f8bc1195a 0x22ea4c2c9850b55 0x32b265cc8af1972 0xfc45d8cb9195e) (w 0xecc1d14cb9915e 0xf5445288a3063a 0x32e44564cbb87a2 0x16ac4e186869973))) (q (q (w 0xc412c49c38776 0x314e1e88c52997b 0x32f62f28cbd0bc5 0x18ec65e830d0fe5) (w 0x188c2fa8cb103ea 0x21645e083d50d66 0x3292359c8bb007e 0x1a1432986df0e5a)) (q (w 0x32fe5dc8a271782 0x17fc01d84eb089d 0x1fcc0908cab0866 0x7d40e688171072) (w 0x32fc0e781f303da 0x15e423d800300be 0x19440ad84f116fa 0xf4462988a50746)))) (q (q (q (w 0xfc24d88b31782 0x1f843dc85b710b2 0x22dc45a8bb90e2a 0x32f2219c8bb0d66) (w 0x107c2a0447b97ba 0xf9c1b486788d67 0x10ca661c6531983 0x22b44578cb90b72)) (q (w 0x14fc0948a5a8867 0xd7c65e4cb99792 0xd7e2f28bdd0cf6 0x18e413b8c5b09dd) (w 0x7842d544ef8c76 0x13f4084853698b7 0x1412e8366998b 0xcf45858601067e))) (q (q (w 0xe2c33c867b0a3e 0x3ec08888171146 0x102c29885370a9e 0xcfe27888b51156) (w 0x100a585c62d0c2d 0x130458e4cc78bfe 0x129425584f30986 0x102c6428cc50a62)) (q (w 0x321603082a6963b 0x31ea664c52b0c95 0x22c6274c7b8bf6 0x331458e84ab0a8a) (w 0x2c7626084c30816 0x7846588ca714a5 0xfc2fa88bb1166 0x313e2918b4094a7))))) (q (q (q (q (w 0x3212653c5f517c6 0x18842bc862f0752 0xcfc58e84510c2e 0x21d445388b11156) (w 0x2d0219fc5bb116a 0x2f4a642c3fb0bfe 0x22cc19f8c851656 0xfc2dd8c8d0936)) (q (w 0x1a2c3a587e10ec2 0x266c3bf8c5b14a6 0x294e0f085a8867f 0x1a1262dc62d0c71) (w 0x2294658c3b51986 0xcf433c4cc3879a 0x10cc19f88ae9997 0x140c1b1433f915a))) (q (q (w 0x2f7c33d85e5197a 0x17d46428bdd1682 0x2ed65da853a86c7 0xd8a5eec3b507cd) (w 0xd8e01f849b1166 0xd8a666c3b507d1 0x22c34c43638b72 0x333e5398c1901be)) (q (w 0x12921afc5f506bd 0x102c3b1874d163a 0x92435186e8963b 0x14d422e82670036) (w 0x17542ed8cc50f9a 0x229c458840b163a 0x9263b185b710ea 0x151439b879d17dd)))) (q (q (q (w 0x2c7412484550a96 0x21d445388b10816 0x3ec66742498b6e 0x28a4202840f0a82) (w 0x17ac23f84c30baa 0x2d0420185ab0cb6 0x14740eb864b0ca2 0x32ac5e9883909e2)) (q (w 0x1ee412488ab190a 0x266c3f087790f22 0xd8c45a85b712fa 0x21d445388b11166) (w 0x22dc01f86650936 0x22bc456833f1176 0x1e406542498866 0xeac284832884cf))) (q (q (w 0xfec2248b40867f 0x244352874686c7 0x33142548c8f0116 0x32143f344338816) (w 0xfc12488ad0afa 0x1bac14a42499166 0x16ec30f42958d42 0x1f843dc864a88ab)) (q (w 0x8dc62986508e8f 0x1e2465686070b9e 0x2e343dc84530e6e 0x13e445388b10fc2) (w 0x92462585450a96 0x59c5594b1d90b2 0x1dcc64c856b081a 0x266c5c68b1d0ec6)))))) (q (q (q (q (q (w 0x152c27c88751162 0x92445d8c4b0a8a 0x13c462a4b1d915e 0x16d40f98651102e) (w 0x21646548c53197e 0xfc625c7e10f72 0x2c7445588bb115e 0xffc61084ee98a7)) (q (w 0x19ec277c6530cc2 0x22cc2fa8be31682 0x1f3c24d8c671176 0x159458e88ab12fa) (w 0x2aca610c03f0492 0x296c3e980110986 0x100c32d850503c2 0x188c31682a50d02))) (q (q (w 0x59c30b8621114a 0x2e342b5845102da 0x22cc6428bd309e2 0x22ec24d88751162) (w 0x1dcc4be87cf007e 0x1f4e2dd82491336 0x1f4a613c451184d 0x2c744558c531842)) (q (w 0x32840da47d3915e 0x30862f585d8963b 0xd1c19e4c538cea 0x326601c8156991f) (w 0xc3a650c3f917f5 0x2ff42b44ca98582 0x17d42dd899b0ee6 0x1f9c1ff862d1682)))) (q (q (q (w 0xfc3e988b3190a 0x1f9a5fec24909f2 0x185a656c3fb07fe 0x18b42458ccf8b76) (w 0x319422287e70bea 0x22cc5fe88ab1682 0x32b401f82490aca 0x114430f47d38fa6)) (q (w 0x14431287308c3f 0x1844305840f0812 0x17d445a85b70baa 0x1dcc3c887a31646) (w 0x1f845dc84f509fe 0x229c4588b8b1336 0x22dc22c803f10ea 0x13ba204c5eb0492))) (q (q (w 0x2d0433a867b07f6 0x126c459897d0f9e 0x22bc45d8409007e 0x17d45a044098fa6) (w 0x1024656803f1166 0x102c63288aa807f 0x182c3118ae9080a 0x2ee43c887a316b2)) (q (w 0xfc45a85b70fc2 0x22dc22c85651166 0x102465682490fa6 0x92627a8c1a807f) (w 0x16b2204c4f91935 0x2d6462d44ef83e6 0x10263f2840889eb 0x19e23e9c4910805))))) (q (q (q (q (w 0x153c27747e58716 0x3172277c38b102e 0x1f6a574cc13071a 0xeec44a47db88a2) (w 0x14c43ed8568912b 0x2f5a5fec75d13aa 0x27e2609c4710bea 0x13c42bc815b0392)) (q (w 0x1de44cb875d0a62 0x2f5403d85a90f06 0x22a425a84b9080a 0x108c2f141c9807e) (w 0x15a425f87da93f3 0x1d8c3b985a70a62 0x22a44be899b0ef2 0x10523edc4f9007e))) (q (q (w 0x1a945d6873f07ea 0x15ac00e805301b2 0x2eb629985310ad2 0x21644f6812914d5) (w 0x106403d8403134e 0x306e45984b50972 0x5b42788cb910b1 0x114423a8b230ad2)) (q (w 0x1de44cb89d51836 0xfc45485a90f06 0x316e16282a69837 0x30f262ecbd50971) (w 0x114423a8b8d10ee 0x16dc2ea4c9b98ba 0x279c65cc405116a 0x32e429d4cd1896a)))) (q (q (q (w 0x2e3465cc4f11802 0x296a669ccd108a2 0x188440b82a514e2 0x1ec2dd84031376) (w 0x12e45e589e70832 0x2ac24ddc8b3096a 0xc5411f8247077e 0x2dac382835b07ce)) (q (w 0x22d407d8c6d102e 0x15a42788c010a7e 0x59c4dd845108ea 0x228c42c8b1d02d6) (w 0x1c3c4ea83cd07a2 0x1de4452872d132e 0x22c42d48c1b0f06 0xfc4548875114e))) (q (q (w 0x306e2dd8b0a8e0b 0x2f1a4ddc9e71376 0x31b42ea8b6b0c92 0x14fc45a840501f6) (w 0x2e342788c010a76 0x228c4dd845108ea 0x2c740b688a5079a 0x334c45b8c9b197e)) (q (w 0x1abc2f5803f1152 0x1f843c8899b0ee6 0x26ee3308678914b 0x1bee17f86d90df5) (w 0x264621289910a81 0x1a02452c8a51175 0x194c4be87cf1626 0x229645d88a50cea))))))))) (q (q (q (q (q (q (q (q (w 0x33442288cb90ad1 0x2dae28f8402963b 0x1de42d581e11895 0x22bc45284bf12fa) (w 0x1d9c2b04c4b9176 0x319420985130e5e 0x175400f84050872 0x17d445a85b70bae)) (q (w 0x14a42b286650bd6 0x19d43298c688e5f 0x312c39788b698d3 0x31a42d387e10f22) (w 0x1de42d581f31176 0x25f43e788a5097e 0x3192397c8af007e 0x300421188a58a3a))) (q (q (w 0x150463b85e89897 0x31a621189f90bfa 0x31de051809d14b5 0x186c01389ed12c5) (w 0x14142b48451097a 0x326e29d854109e2 0x275464d84ad0c2d 0xfc45485ab0ef2)) (q (w 0x188c6304c9b897e 0x12fc2d58c9b0ef6 0x28a43a0846098c3 0x7d403887f288c3) (w 0x20e457480f50346 0xeb40cb867916ea 0x1a0434384030ca6 0x56c45988bb06c6)))) (q (q (q (w 0x12042d58c5d039e 0x181c230847f0906 0x114445488a71162 0x44c612474180a6) (w 0x2f6c06c88590d32 0x3174202807b0a6e 0x21d445384b50972 0x11ea574c03f1152)) (q (w 0x30962fa867b09de 0x1a642f584110ba9 0x194432980df0cea 0x22d262ec5b70c96) (w 0x2ba425f8c5d184a 0x16e422b8a290e72 0x229c4588741116e 0x15142a5803f10ea))) (q (q (w 0x1abc4be87cf0ef2 0x1f843dc87910ec6 0x11443ed854f102e 0x1dcc2b4856b00a6) (w 0x2fd23a0c4f91336 0x2ba6451831d03c2 0x1944329867909de 0x1d044554bf58c96)) (q (w 0x16aa397c8af0e5e 0x1fcc42c81df12f6 0x12fc03d8c770396 0x22a423884b5097a) (w 0x33423a0c0fb007e 0x1e440f98465177e 0x205c20185eb0ef2 0x31ec4fc897d0fc2))))) (q (q (q (q (w 0x1d0445b85b918d2 0x108c28485030a82 0x22a445988ab1802 0x313c33a497b807e) (w 0x12d420d8c13177f 0x2162609c4711166 0x56c41c87b11976 0x11c445985791956)) (q (w 0x32945e08be8984b 0x1dec51387830e5a 0x14dc03d899c989f 0x13c462781110372) (w 0x11c466188a3184a 0x265c396803f1152 0x1de43ae87830d62 0xd8c657877b144e))) (q (q (w 0x14a460988b31176 0x22bc01f88a912f6 0x16aa4cec72f115a 0x304c25f899d195e) (w 0x25ec294803f1152 0x2676457872f115a 0x11ee33d838b08f5 0x153c609c8170bea)) (q (w 0x2e1c0f98c12984b 0x25ec4ce85b9184a 0x25ee39788ad115e 0xa9c28483a90af1) (w 0x264425c805d14b6 0x304e2918402933b 0x124c45983630c6a 0x1884162899d184b)))) (q (q (q (w 0x2f3a4cec4710c2e 0x313e4598b4107fe 0x175423984051769 0x2ed64c885b719a2) (w 0x22dc5da85eb189d 0x11c18f86a498bb 0x21dc39f86511146 0x150420984f1024e)) (q (w 0x101421c801f0a76 0x21d445385d50bae 0x1eec61e401f9156 0x17ac33a86530c96) (w 0x169c0f98817003e 0x31723ddc8ab0b56 0x1e443dc87bb097e 0x16dc4be87e10ef2))) (q (q (w 0x22a4455899d116e 0x2d023ddc8ad007e 0x2f5c25a83fb088a 0x148c31a499d88e2) (w 0x185c612899c98bb 0x26762dd88b308e2 0xfa45c3867f1991 0x188c31f82f317aa)) (q (w 0x12d425d84510c16 0x313c2f585d5080a 0x16dc01f88a91176 0x1ee43c8897d0e46) (w 0x22dc5dc87a30fc2 0x16ec3dd8529133a 0xfc45488ad116a 0x13bc574864c984b)))))) (q (q (q (q (q (w 0x17ac33a867b0ca6 0x169c5fa852b0baa 0x1ee461284bf0b56 0x25f43f087790f22) (w 0x14a44ce88b70b6e 0x25ec45a85bb0f76 0xfc454872f115a 0x30d425d44ef915e)) (q (w 0x1cbe21189e71322 0x10c4017802502a9 0x197418a864c8f77 0x1cbc074854092f7) (w 0x1f6a397cc010846 0x2eb24cec8ab14f2 0x21dc2a04ae989f2 0x25fe25f897e975b))) (q (q (w 0x2fd601f8c4b1151 0x30963bd8c6b0ef9 0x30d61fd841918c9 0x1884625c05d0971) (w 0x21dc3824c4f88ea 0x296c282853f17e2 0x18b420188bb189e 0x22e445989911676)) (q (w 0x1c162dd803f1152 0x7d445d865518c1 0x137c26887f30806 0x2fd42dd8c350e0a) (w 0xfc45488b91166 0x22bc456899d115a 0x14243a0470589de 0x22a42118c010a82)))) (q (q (q (w 0x7244554741807e 0x11c453c897f0393 0x22ba4cec03f1152 0x318c45d47418e82) (w 0x1d042dd86170c46 0x1c1423884ef1172 0x1c144ce803f1152 0x205a382c4ef115e)) (q (w 0x1d062ae854118da 0x22a24cec4671615 0x22ea397c03f0e5e 0x27e42f5866d0caa) (w 0x1df44b5803f1152 0x12fc45c88af0b4e 0x1c142dc872f09de 0x205c0018c748e5f))) (q (q (w 0x1d062ae87410a82 0x1cba5f8c5031801 0x27e42f482750e82 0x13bc45c88af0846) (w 0xfc45487050b72 0x1d063ed88ac8e5f 0x12ea0e4c8ab0392 0x3c407647db97aa)) (q (w 0x1a145298bc081e3 0x309433687c5144e 0x22ec5e786550bd6 0xfc45481c908ca) (w 0x29e44bf88ab0e82 0x13bc45c88af0e5e 0x1f1c2d441c98e0a 0x21dc27885428e5f))))) (q (q (q (q (w 0x12ec228805f0ad2 0x2945504741896a 0x78422888590972 0x106459d86230c16) (w 0x1d0645987410f8b 0x16dc01f88a9170e 0x2ee43d1899b0ee6 0x30a429f47c7916a)) (q (w 0x192c30584f10ace 0x2c7459d86670c46 0x157461a88170e82 0x22a445988ad0f8e) (w 0x1dcc35785b7007e 0x1f843dc87911336 0x22e445a8bb90f46 0x12d42398bac8e83))) (q (q (w 0x22a44598b870f8a 0x2ee43d185b7007e 0x199c5da47c5916a 0x1f1430484f10c96) (w 0xfc45487410aca 0x1f843dc87910b6e 0x2f62304c8b9116a 0x137c27887f318aa)) (q (w 0x205c00f86670c96 0x12fc2d385ab0aba 0xfc45485290c12 0x1e444be87790b6e) (w 0x22e445a87e10f72 0x169c25f87da803f 0x120402a87308c13 0x18e4311860b0c1a)))) (q (q (q (w 0x13f400d85eb0bda 0x14c429a85d509e6 0x12fc30484050bb6 0x22ac53c8b870b4e) (w 0x21d445388b1003e 0x1de42db803f1152 0x1e444cd876312fa 0x22d45dc87a30fc2)) (q (w 0x1c140e488b71172 0x175a00fc4ef115e 0xd6202ac5ef047e 0x4440dc41c98c8e) (w 0x182627c8bfc89df 0x1752382c4510971 0xda41ab4741880a 0x1f1e23a84b88f8b))) (q (q (w 0x18e23edc46712c9 0x119c25a47f3891a 0x21de2688ade90eb 0x100c26b85ff179d) (w 0x259626b8b369163 0x1a624bfc3f917cd 0x1902529c6a101be 0x29dc25d4a7984ee)) (q (w 0x258253bc42313ce 0x123441b4aa18222 0x1fce3f98bce906f 0x2caa41bc8371675) (w 0x27545744adf8916 0x2ba62d487790eba 0x27e258ec7010645 0x17ac5e749f98bea))))))) (q (q (q (q (q (q (w 0x101423285d51657 0x12f259bc4bb0972 0xa4c3084bad884e 0x2ed612b8be08527) (w 0x2f0612b84270bcd 0x108c2a080e91801 0x2f661c7867a97ab 0x9c412c45fd8bfa)) (q (w 0x2fd6249840297cf 0x1f125fec4f90a65 0x5e40e647c58e1e 0x30a627c8530984b) (w 0x32b4630c9fd0b65 0x318e459803f1152 0x2eba634c01f040e 0x7a5d7c10309f2))) (q (q (w 0x28ec29b4c6398c6 0x40c51dc4f90ad2 0x114420284191156 0x32b44fe84b90976) (w 0x1f9c459803f1152 0x14f2635c817003e 0x291400280270a1e 0x40c5394c6d8832)) (q (w 0x32b44fe8c6d1156 0x22cc01f88a9003e 0x205c635807b10b2 0x73c0fd820510b2) (w 0x15fc3f388ad18c6 0x31a6634801f0b0e 0x32b44fe89e7199d 0xfc45488b3003e)))) (q (q (q (w 0x22dc3c98cd098d7 0x125431c85eb18d6 0x27f4634858b0916 0xfc45488b3195a) (w 0x275c1d24793803e 0x18fc62388b898d7 0x122c3c98bd7194e 0x73c2c583f9092a)) (q (w 0x7c65689fd18c6 0x20e4459803f1152 0x14ea3c9c8bb18d2 0x106425a88398ae2) (w 0x6fc5398858988f 0x12d459f807b01f6 0x32b44fe84190976 0x73c459803f1152))) (q (q (w 0x2cfe00f857d0fce 0x7fc396896b1811 0x1a044b187d90faa 0x19043118621018a) (w 0x106c2228c7d0b76 0x11c45e584b50972 0x73c4598cad13fa 0x14ac3364c098caa)) (q (w 0x1ee44b585d50c96 0x17ac2db87e10f22 0x22dc60e8ba3116a 0x328c45c86551812) (w 0x15f43f38b3f1156 0x32b44fe87930b66 0x22cc01f88a9003e 0x1a4445d401f9176))))) (q (q (q (q (w 0x1ac41d2401f803e 0x16a4354877a807f 0x1e4e0b1856a8d53 0x1f9e01680e90431) (w 0xcd2459c4250a81 0x9a415c84870a32 0x21ea15cc19b0332 0x12cc2bc433582f2)) (q (w 0x234228cc5090a86 0x48440c48b58702 0x168c4688a230aba 0x22e64da8786916f) (w 0x2cfe25e84d308f9 0x2cf421285770979 0xcd60bd83348aef 0x231259ecbbd1999))) (q (q (w 0x19544684c0988e2 0x5940b486a498c7 0xdec1de83e698d3 0xf9c19b868498db) (w 0xbdc3504c75877a 0x2b4c6664c7785ea 0x5ac3514ad3876a 0x16142014c7b82ce)) (q (w 0xde41f345878b0e 0xbdc1114c9b875e 0xa0433d4ca385ea 0x21ea652cb971732) (w 0x32b6465800d0016 0x2f9a4b3c9670fb1 0x32b2176c02905da 0x16ec3104be7800e)))) (q (q (q (w 0x32be05584bc995b 0x28f661484f91479 0x12ea524c1031491 0x11442554cb98162) (w 0x186424684789977 0x2f9a661c621197f 0x1a5c4cd4be79196 0x33413c8b969993)) (q (w 0x9d412f4cd18192 0x5842cd81b699a7 0x26ac2848b3899ab 0x16e42f44cd794ba) (w 0x90c1e68afa99b3 0x20ca66dc9af05c2 0x137c57a4cdd83d6 0x3386073888e99bf))) (q (q (w 0x337c57a809d0971 0x109405184b699c7 0x339e2bc89aa99cb 0x29744d585091672) (w 0x2ce4671888e9673 0x337c57a8a5d19ca 0x109405184ba9673 0x1e5c1b48bc499c7)) (q (w 0x20de41b8b370cf2 0x32ac291883303ce 0x29945388af910ce 0x297c57b84650806) (w 0x12ec20c88730846 0x11cc66f8ce3111e 0x26ac52e8af51672 0x12cc29d4bc594ce)))))) (q (q (q (q (q (w 0x338c4478509178a 0x2ce42398cdf14ba 0x223a59ccaf51356 0x2f1652e812b0266) (w 0x15e266fc53b14b9 0x26ac447853f01ce 0x297457a8cdf084a 0x194c6608ab899cb)) (q (w 0x1e3c3968a2715c6 0x21cc1dd86890f2e 0x12fc2d78af899d3 0x1f5c5d181270efe) (w 0x2ae454d8ae315f6 0x17542f58bbf10e2 0x1014439868919d2 0x1064655883303d6))) (q (q (w 0x299c4d58a5d15ea 0x299459c87ed10ce 0x339c0c8853f10ba 0x339452e8cdf1356) (w 0x20cc532883683d7 0x173c4398cab0a46 0x2be40f884b3095a 0x1064232840314e2)) (q (w 0x7ac239888f14ce 0x297466f84251356 0x219c59c87ed15ea 0x16be18e864c83d7) (w 0x336a3ebc4d70969 0xbcc2ea87970df2 0x2c0c5d1863f0bd6 0x12e403d80ab092a)))) (q (q (q (w 0x223c4dc840308d2 0x299c20284250832 0x140c2848b050b9e 0x29744d581eb14ca) (w 0x2644447483795ea 0x26ac52e84b508e6 0x299c41b887715ea 0x7ac281850915ea)) (q (w 0x313a0f5ca5d1356 0x106444784030926 0x185c52e8a67084a 0x100a41bcaf715ea) (w 0x2dcc2498a9b92ca 0x140c2dd8617106e 0x2bd452e8a670a12 0x32b241bcaf71356))) (q (q (w 0x14fc073888f00c2 0x297457b8579179a 0x7ac41b89ab15ea 0x1b6c3a141eb8b9e) (w 0x14ec3f3854095c7 0x108c2dc85e90fcf 0x2bdc52e81eb10da 0x2ce657a89ab08e6)) (q (w 0x299c4f384911535 0x7ac4368a5d1672 0x7ac4368bf115ea 0x7ae4d58af514ba) (w 0x2a6e57a8c0114b9 0xe8c38c898b166d 0x23740af831d0776 0x297c53289ab15ea))))) (q (q (q (q (w 0x2bec0f58595126a 0xd6c35685da9673 0xf3c581824306e2 0x2bec52f8a651672) (w 0x2f142bc84b3095a 0x14fc42380fb01ce 0x7ac2ca84050b02 0x223c5388af91536)) (q (w 0x26ac57a8cdf084a 0xeec42346ad94ba 0x1a2457cc5810d0a 0x7ac2ca89ab126a) (w 0x17ac2ea878f144e 0x297c66f840514ca 0x2ce633d8c3f1536 0x2c0c17883d304bd))) (q (q (w 0x211a5e2c285051e 0xe925e6c15f0b02 0x1e5c358860d0cfe 0x2f1233fc78f0f46) (w 0x2c0c05584b90c6e 0x9fc2ea867f051e 0x26ac2398a5f0bd6 0x299c5df467f95ea)) (q (w 0x1e3c5138af8978b 0x2f142f5867f0baa 0x10143448b39179a 0x297c5328b05084a) (w 0x337c35689351536 0x7ac2ca89ab15ea 0x17bc580467f94ba 0x1754645828b062e)))) (q (q (q (w 0x1e343ee83a50746 0x1f643e783bb0d62 0x1a242c08af9108e 0x24ac4d585651456) (w 0x144c0f58595111a 0x2f3433f89330caa 0x11cc49a8bf311ba 0x26ac5828a650d5a)) (q (w 0x337c2028a9b14be 0x19fe0f5859515ea 0x15e429f806119c1 0x26ac33f8af70c42) (w 0x2bd452e8cdf084a 0x223a33fca9b0b76 0x10942488b3119ae 0x19fc20184650af2))) (q (q (w 0x2bd45338cdf0832 0x223a33fca5d1356 0x2aec17046ad813a 0x176c3cb86f91457) (w 0x100c58184950486 0x101420c807b0156 0x2f2c25a84b9111e 0x297c281850914ce)) (q (w 0x19fc2b88af513ce 0x1ab2447ca5d1356 0x19fc2848af50146 0x2b0a356ca5d1356) (w 0xf3446e828f03ba 0x1ec35688010b2a 0x29944478afb160a 0x2bd44f38a5f106e)))))))) (q (q (q (q (q (q (q (w 0x29744d5867f0ae2 0x2c0c0f58595126a 0x19fc2b88af50972 0x223c57d83d31356) (w 0x279c52f883714ca 0x26ac33f857115ea 0x140c43b41eb94ba 0x299c4d58a5d0cfe)) (q (w 0x2b720f5caf503d6 0x24b465588470776 0xdc457f467f955a 0x19544e446ad8d12) (w 0x223e1d986ac906f 0x277a4d5c37116ed 0x14743e94a5d825e 0x2a0c25d47d38af2))) (q (q (w 0xdc450783e694bf 0x2ac2507c6890766 0x1a244d54a658562 0x62c0c48b089357) (w 0x99a533caad03d6 0xf5c0f542678462 0x4bc094888a9507 0x17a413a82589537)) (q (w 0x108c2a042758bc6 0x2aee4d28aad0bc7 0x328c18d82410d45 0xfac64d835906b6) (w 0x18443d3872d0e1e 0x114423a8925051e 0x12f42da81f306e2 0x72c13a8823008e)))) (q (q (q (w 0x3ec09781211536 0xf4446288db1576 0x7ac344842307aa 0x22b448e89a5155a) (w 0x23bc444891f1506 0xbe426f87fe9577 0x2824615835a95eb 0x7cc1b883eb0e46)) (q (w 0x12ec57a8c7f1046 0x2bdc0e5854095ef 0xf5446282430d12 0x181414080ce95ef) (w 0xd5a57cc6410ffe 0x1c8c5048afb863a 0x2bfe121868907d6 0x32942018a711115))) (q (q (w 0x334067848d00b2 0x2bd43ff84b90c7e 0x26a457f82f305f2 0x732580c419084a) (w 0x198c44580f902f6 0x54c28f80e50692 0x19e4411812118aa 0xf54462836906e2)) (q (w 0x2aec58a8af7084a 0x269448e8a83115a 0x222a581c1eb155a 0x31540e680eb02f6) (w 0x208c42280a50242 0x7d40f981ed0ffe 0xbe457a8af8960b 0x2c044d48aff05e6))))) (q (q (q (q (w 0x2c0c49349a98832 0x109458289a906e6 0xf4446288db15ee 0x2ab450381eb07aa) (w 0x2a0c456891d134a 0x208a4d4cabb162a 0xa3c16e4abb83e6 0xecc0f483e895eb)) (q (w 0x2be6077815295ef 0x231c1b48371104a 0x1c8c57b884715f6 0xb8437a89730d56) (w 0x23741ea88c70d12 0x1ec4d2812907a2 0x2ab4052880105f2 0x26a42c788af03d6))) (q (q (w 0x2f5449746f59506 0x22bc55686f50486 0x163c1ea88c71506 0x1bd64d281eb1352) (w 0x1bd40e680eb0a7d 0x1bd60f589a50252 0x137c6718b3113bd 0x2c0e17c88011603)) (q (w 0x12ec598842513bd 0x31542908152960b 0x2bfc1b48371104a 0x277c0bd884703d2) (w 0x200426884031166 0xf544638a071602 0x22bc58183d111ba 0x73458289b71506)))) (q (q (q (w 0x163c37a866303d6 0x2c064d28aad1352 0x2dc45808423125d 0x2ab40f588b313be) (w 0x1bd44d4858f134a 0xbe40f78afe9603 0x1646684b0386e2 0x2c0c40084df0972)) (q (w 0x22bc5568423162a 0x198c1e888dd1506 0x209437a812f13be 0x231c4d28b010242) (w 0x26a42c781eb07aa 0x2c1626f880080b3 0x7bc5824b3985f2 0x18443d3872d07d6))) (q (q (w 0x90c49782750b6a 0x24c41478b390e12 0x12ec25e845108ea 0x277c412837100b2) (w 0x2c0407d812f0242 0x231c46e86f50cc6 0x163c45783d507a2 0x1a2455689a51352)) (q (w 0x2eb202cca8303d6 0x62c0c489df015a 0x24b40f584710fa6 0x1bd60c58ac88cc7) (w 0x7ac21384ad0fa6 0x277a256c92d00b2 0x12bc0e6811d022e 0x1640f587d308e6)))))) (q (q (q (q (q (w 0x12b466c4709925a 0x90c4978b910cc6 0x2a0c457823900b2 0x198e1ea81ea895b) (w 0x12b633184ad118d 0x106c24a85070805 0x11c45b9861d0af2 0x24b4142828f1262)) (q (w 0xe841da89348f4f 0x16d430849a9863a 0x1bcc38a89a89593 0xf4446e87a705be) (w 0x2b440089f305f2 0x1640f5807b014a 0x231c121892f0936 0x12b454188af0cc6))) (q (q (w 0x79418e86ac8de7 0x20946558847149a 0x11cc46e89df022e 0xf4407d84270836) (w 0x1bcc0e684bb0972 0x24bc496805903d6 0x22bc33188c70486 0x29ea379c4ad1506)) (q (w 0x12b437986f5015a 0x1640f58243125e 0x198c4638a83115e 0xb745ce85d8895b) (w 0xe9438c89ef1316 0x11c42028931051e 0x2a0c4578bcb0976 0x211c1d9815b095a)))) (q (q (q (w 0x24bc0c688dd02fa 0x16437a80ad14f6 0x1a2438946f383d6 0x1c4c0f48b048e27) (w 0x211c1d986f31672 0x56c0c6817d11ba 0x2a0c457805903d6 0x19ea0c6c663118e)) (q (w 0x209438486f38892 0x231c1b486d506e2 0x3052384c18d0cc6 0x2824170835b00f6) (w 0x1e1c49a471392e6 0x1c2438987230f4f 0x2a0c45781eb1672 0x6342568663118e))) (q (q (w 0x45c23989de8e13 0x7ac0e684b9023a 0x2be442349a980b2 0x72c40089f315ee) (w 0x20944d480a5015a 0x1a243d3836906e2 0x198c463849b03d6 0x20923d3c709031a)) (q (w 0xb841b8807b1352 0x1e9c39189730e26 0x231c54188af03d6 0x1c240c684ad0cc6) (w 0x12ec4d48b96895b 0x190405280cf0502 0x12b417982f91002 0x2a0c45781eb0e12))))) (q (q (q (q (w 0x7ac1e888dd031a 0x26451889de831b 0x7ac0e58aef013e 0x13c42da8afc895b) (w 0x2d2331c5790c42 0x24c4331805f1822 0x1f7416f8285051e 0x2a5c391892f12e6)) (q (w 0x1a241b881ef07d6 0x23741ea8ad915de 0x7ac0e5807b07a2 0x22bc256880105f2) (w 0xac4d147099506 0x634384882515de 0x2d0436a471380b2 0x2b7463f8787088a))) (q (q (w 0x1a2457b88471956 0x23741ea8aef125a 0x22bc17c81eb07a2 0xa3c5b647a79506) (w 0x1f7416f89a98cc6 0x14743d3872312e6 0x2d402f805d0af2 0xbe438488250e26)) (q (w 0x16403d84ad1002 0xf5456c8a83115e 0x7ac1e888dd031a 0xe841da8adc895b) (w 0x24c423b8663050a 0x16d413a8b190b6e 0x1c1c38a87b70ca2 0x13c429c831d06b2)))) (q (q (q (w 0x3ec1e888dd1506 0xdc409781291612 0x2b645778121104a 0x9d2331c1eb07aa) (w 0x16dc33f892f083e 0x1e9438a86110742 0xc741ac870b0e0e 0xf5456c8aef0b72)) (q (w 0x2a0c4578b6d051e 0x11dc0f583d111ba 0xdc4331857908a2 0x48409488251612) (w 0x12b40e680fb025e 0xf5456c8aef00b2 0x2bba256c1eb031a 0x10a42f446638a7e))) (q (q (w 0x1c2611c8243125e 0xd5c1b486790da9 0x193c2da86530e12 0x1c5c35587b90ca2) (w 0x198c278831d0746 0x299c0e388470766 0x2374256815b02fa 0x7ac1ea83d115b2)) (q (w 0x2bbc54188af00b2 0x316c30b418d831a 0xac2a044ad8c42 0x6342c9859111f6) (w 0x1c26561890a8cc7 0x12542dd86b30805 0xa3c5b6861d0c42 0x1743fd81f50e12))))))) (q (q (q (q (q (w 0x1424441809900be 0x240c03d80590a06 0x2a0c454859111f6 0x164c0f583d111ae) (w 0x23ec29f8663031a 0x198e0c685910b26 0x198a359c2f91355 0x2052331c1eb0396)) (q (w 0x17a2384c8210252 0x2a5c3ac870b8846 0x27d410f800f0432 0x294054807b13da) (w 0x7aa389c1eb015a 0x106402147a78396 0x1c4c1b4854102ae 0x294007818d03ea))) (q (q (w 0x2a405689f5044a 0x2b4054887b03d6 0xf543d381eb0cc6 0x198c05680a9102a) (w 0x2eec32849ab83d6 0xa1414787dd122e 0x1a246668ac30e46 0x13c418e891b05f2)) (q (w 0x230c03d84b30af2 0x12d422581508967 0x39448984030ae2 0x1f4c25a45078a0e) (w 0x246a4f6c3f908ca 0x11c448b828f1586 0x27b428349f58af2 0x7d44fa88210966)))) (q (q (q (w 0x16f448987fd145e 0x6241ea83d10a32 0x6342c880591356 0x7ac33180a500f6) (w 0xa3460644b38f4e 0xc7416f8651051e 0x90439189730fba 0x27c454b83eb09e2)) (q (w 0x7c417c8ae513ea 0x23b43fe88c3145e 0x14641e885bd110a 0x1a24069818907aa) (w 0x1ec0c6859100b2 0x1e9c0f58663014a 0x1c4a283c4b3027a 0x2a41ea887b06e2))) (q (q (w 0x3c0f881eb015a 0x29405684b30a0e 0x6340f586630152 0x54c28180f883e3) (w 0xda41b8881518aa 0x12cc0f68aa88967 0x21ec43f87770452 0x141e5548ad88967)) (q (w 0x207c2a0802502ad 0x7b4283836906e2 0x15dc56c88d71082 0xf540c685930966) (w 0x62c0be815b07a2 0x7ac0f88059039a 0x149c1a480f88967 0x287c57281530cf2))))) (q (q (q (q (w 0x1640e6817d06d2 0xf540c685911186 0x210c0f68aa903d6 0x5f425988c3145e) (w 0x7341ea83d102b6 0x6342c8805903d6 0x1e8456444b383e2 0xf9c48a87230bd2)) (q (w 0xa3c50783b30486 0x7ac34483d1145e 0x11440f38a831156 0x16425e8471122e) (w 0x7c40c6859115de 0x6342c88ae483cf 0x12ec26b8caa8a0f 0x208428381e71086))) (q (q (w 0x7ac08e802d005e 0x2bbc07d81f100b2 0xb60c685911226 0x12f425c84430fa5) (w 0x141e239818b03cf 0x271c096802d1185 0x7ac57789130a0e 0x7c40c6859100b2)) (q (w 0x16dc583402d8966 0x21fc1b8828f06b6 0x1e1443d824307a2 0x17a422884710eb2) (w 0x141c10c821f097a 0x283c6558776825b 0x90c1e8887f03e6 0x4b421184190eb2)))) (w 0x1644090870901f6 0x4bc283813110f6 0x4b6097850714b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,11677712430),(22,1008923975013777503),(30,954875282531164297),(31,1950091627960025114),(42,13208413748962376736809),(44,123159933354079),(113,116560246309013),(120,64383048328715367900954771),(150,310373910609511115306131570254141396361311),(198,123156040515679),(228,11437508292489815449622),(243,8412701699742960402574),(245,15033679967),(248,123156040900703),(268,91819019944070),(269,94018043199622),(270,134702658117778),(271,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,194620672491619),(292,247615513981987629636415406086),(293,10847144907794660253702),(294,10847144912192706764806),(297,1044962122311065775),(300,819750800968704134),(301,1035927981531660455),(302,1035923583082487942),(303,1035927981128999046),(307,4219246331805963177450369021198472),(314,8523413684433464967302),(321,70124486732194071539032209),(329,13355924648406880313355),(330,2028384577127457100133599765872650),(331,10994736874783114616842),(332,10994736881380184383498),(339,837765199746654346),(340,1053944579064430763),(341,1053944578930204810),(348,25942769221037435847080815516898551768567796441114),(353,851282595832750218),(374,100067437764751),(401,11289668611578937106450),(403,102266796671155),(404,100067639189650),(405,102266662445202),(410,6715331001493094449206),(414,16443408564),(415,4442380081194382339079256369610906),(431,136904701657262),(433,136904500191433),(449,2434136757675242939008448914014232),(467,11584965138294637936671),(507,14499591248083033849922),(515,16617195862012337906097615151594356742),(516,38689426680335716416413775),(521,12027664488512367419398),(522,12027736546106405347334),(523,12027736550504451858438),(537,31243321866693043782361397312013351685145862881311),(554,1062978720112394410),(559,12175256455500821782538),(560,2150183031385254387290908018622474),(561,12175328519691929477130),(573,9187523510829667696793),(583,62871706699349633019265160),(598,8670987639222433071242),(601,1008894287528738911),(631,86441664482175249685929998),(634,8671014675116466012365),(640,12470404365078758055954),(707,125359426699421),(727,1666395640378646583),(732,1917155),(733,1884387),(752,15235342503),(753,127008023109782),(760,1621353597059530792),(761,1621361843598065704),(766,136904701190297),(770,1117020816129196200),(772,124829265653041931481710679),(783,1062978719843696715),(788,1639370194860736556),(789,1639378441399271468),(793,130307833233580),(794,136905574162641),(815,13724936103172250435636),(827,136904768422005),(831,67707446857750310526885947),(837,28455207006),(844,14351864145614343323654),(845,8486466158039661658246),(846,14499438098204019736582),(847,14647012050793696149510),(848,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,316950433453469274220404375584),(853,3449143),(854,28714202072861757489225750),(855,3514655),(856,3547451),(857,235225232039128047529291333649),(860,3481873),(862,3514649),(863,3186971),(866,3318043),(867,3416349),(868,3514653),(869,3547421),(870,3383583),(873,232747236229651964539936358414),(874,1117015865104793657),(875,19261292638),(876,14499591230488700059682),(877,14647165183078376472610),(878,14794739135668052885538),(879,28992077918),(880,3187043),(881,229255959691314),(882,3186983),(885,3186987),(888,38687840053155602192662542),(889,136903225057464),(890,8265127720761850642528),(891,20335034462),(892,3547439),(893,247603725700719154157431570448),(895,3186995),(897,3350835),(898,114363101986891),(900,48060409819999336426815512),(901,1040455773166624934),(903,3547447),(904,614054529363309102598229131288),(906,3416379),(910,1711498159119638588),(912,711649014735487006),(918,3547457),(919,13909421545661928243232),(920,2028448957264014187361744988487686),(921,3252579),(922,14647165200672710262850),(923,14942313105852063088706),(924,15052993570294320398402),(925,3285329),(928,1612398074985767010),(930,3318091),(931,576524530555273298),(933,3481935),(934,3514703),(937,3318099),(938,3187027),(940,1035908187906162790),(942,3383639),(944,3449175),(945,3514711),(949,316950432973840415855403941948),(950,2842911),(953,3514715),(955,702641815480746012),(959,3514721),(960,1116972981198831736),(962,1053922586415644778),(963,1441220604195176496),(966,3383655),(968,3449191),(969,12765570287405265018909),(977,3416427),(978,3481963),(984,10551929453568162258970),(985,3357640720225304567830),(986,3121523),(987,3416435),(988,3449203),(989,69521130735134064464044180),(992,1062974871619985547),(994,1950160347168391206),(995,1058460275534053515),(996,31435871654537908059455526),(997,563003285842886688),(998,4722762847470307696671),(1000,25569525854),(1001,8412701700842472407194),(1003,113813011112134),(1005,1058459725644046478),(1006,3383667),(1007,576529479565672542),(1008,28186771550),(1009,2596381189501071964797173506818079),(1010,136905573720217),(1011,118210788909194),(1016,576529479565557820),(1017,128658431410379),(1034,684627416971264024),(1051,37783396402910047957868573),(1052,120410953310406),(1067,74962034928286777483034824),(1082,1058460275534569670),(1083,125358554357967),(1085,819735405792378934),(1087,837749804301860922),(1089,927821796849270862),(1091,963869287847886934),(1093,981864992377716826),(1095,235226441149428613694712127510),(1096,125903880405126),(1098,7708172398800220013483082117505053),(1100,11806492700365767835677),(1102,13960323248),(1104,98967590600828),(1106,119861197562054),(1112,9187532516378715742412),(1113,118211392749703),(1114,1116992766971658265),(1115,74960116147105199498666038),(1116,4722929484504072912944),(1193,196819561537603),(1194,113813011112078),(1195,2629919),(1196,963865988372881454),(1197,1040449725315760270),(1198,576512433376854048),(1199,1292603465826435104),(1200,10551947470165694996502),(1201,6420237140058287759494),(1202,118211393175753),(1203,1715941830530826272),(1204,316941061880069820791631560718),(1205,3449209),(1206,3088705),(1207,38690090862208706440200224),(1208,8264979067335235330075),(1209,3383599),(1210,2596448045819348736853068325781536),(1211,8486484160886587252763),(1212,316941969976531196553514401814),(1213,1666400588180938805),(1214,27717009502),(1215,8671005660219488985293),(1216,4722911482202540408888),(1217,20106703344301110340738612848971055138),(1218,576514084926259232),(1219,4722803383716452892704),(1220,3383611),(1221,3481959),(1222,1914086473058533414),(1223,15200693644017212915768),(1224,118211460325511),(1225,1026937277300465809),(1226,8412670174545636294795),(1227,3547423),(1228,11142297321521979711530),(1229,28723642462),(1230,129207784562893),(1231,114363101986887),(1232,792347517355773034457127649312),(1233,118210788794503),(1234,123159933796447),(1235,86441664500191847218667534),(1236,4125942791120721503216956229589559057460879403),(1238,11142315338119512449038),(1239,747772005199160331514836926478),(1240,123154966257695),(1241,1396182408629731366),(1242,21542994014),(1243,118211527385238),(1244,8486529211183694143622),(1245,136903493353653),(1246,2629947),(1247,37782510797050629058805791),(1248,316941062027643773381307973646),(1249,2596457946921811380661609713369117),(1250,15101190304),(1251,963850593868234838),(1252,37783211935469310862352413),(1253,2892097),(1254,15101141152),(1255,3121473),(1256,4722929499346741493789),(1257,119861130018911),(1258,3383643),(1259,2842939),(1260,2580767),(1261,15033442400),(1262,80273610948732),(1263,1008886590141939808),(1264,6862904954082770862138),(1265,2596448045819238029366478682644505),(1266,1026944424797151439),(1267,1040449725382910154),(1268,2170465435547780508135207559380998),(1269,119861130412127),(1271,3481903),(1273,67705712620638843091812430),(1275,69521315265630145689002184),(1276,1121523315976626383),(1277,1008923975952883758),(1278,1026944424327389391),(1279,117658348388447),(1280,117661569892447),(1281,981902378725531702),(1282,7822338331537795268742),(1283,125909115551839),(1284,3383607),(1285,4464634531777025081376),(1286,2629943),(1288,2810143),(1289,232759326963731764560974307354),(1290,3088727),(1291,2547999),(1292,69293514628535288417087116678217293906),(1293,4722789847626051534862),(1294,1117010361103884343),(1295,1117010367546572857),(1296,1396148323769171990),(1297,9150593984536427307062),(1298,316941969755201819257287737366),(1299,3416445),(1300,14315123807345938333762),(1301,11142896384384992329742),(1302,7933050325029493072014),(1303,1008923976758190138),(1304,120410952876179),(1305,1414163272303042586),(1306,15680155844453767626766),(1307,38687840053155601924227086),(1308,3416411),(1309,3468397761257208856598),(1310,3468397761807837085722),(1311,1121524414682021974),(1312,1117015863494451230),(1313,7932928698149116207240),(1314,62871780463815627174445190),(1315,125908443971679),(1316,232759326963731751916523429902),(1317,1035947767908458579),(1318,10469482555),(1319,563001633689305117),(1320,1035930179346415677),(1321,16616688715106468934918845048620662790),(1322,1117012564959494239),(1323,1117005967889727583),(1324,1117010365936238687),(1326,67707778714526292569571424),(1327,70730204160228680669446282),(1328,1053929181136314398),(1329,1053965465020031072),(1330,16616688737389691836617105506075492358),(1332,70126184066859675155824774),(1333,118211795402899),(1334,13960028327),(1335,9150648036531136495784),(1336,118211795427475),(1337,4722789838828884639758),(1338,16711983288),(1339,70730683825120790760251596),(1340,127557308981417),(1341,1040445877024571527),(1342,94905289007684416478355482),(1343,11806492698715896414225),(1344,3039547),(1345,15033819231),(1346,6494024117452704669832),(1347,1053944029442834601),(1348,136351858475181),(1349,1711438235534565436),(1350,833263249520951440),(1351,1715941830799327264),(1352,4722929496598767927328),(1353,62265435657320880262602807),(1354,8486484158686758821927),(1355,255044362147287244147764895758),(1356,3039543),(1357,8043748777478558138458),(1358,7674750867052342616200),(1359,15200693644016407478328),(1360,86441553801713007995387935),(1361,113812742193233),(1362,130307833036972),(1363,3121529),(1365,1400645325454360590),(1366,123159933730911),(1367,16616688732438838669006218255830958086),(1368,2028404384168011861222355525255174),(1369,2028466290842674116885172300431366),(1370,13873000952519625441336),(1371,6862832853051513225232),(1372,136350046003230),(1373,981868288160776225),(1374,11142315338119445266446),(1375,1117021357562339383),(1376,1630414672786972770),(1377,309513723986488409139785637902),(1378,936862532081139847),(1379,1414163272303042602),(1381,1630361895893024810),(1382,1396148323836420118),(1383,38687840102700146768478230),(1384,136349642858551),(1385,38690238179425330091261978),(1386,9150422825756194070571),(1387,127008761258150),(1388,1008919578443243574),(1389,1117015866715603039),(1390,123159127752799),(1391,125358487199944),(1392,1414162722278686746),(1393,12212194965348715659298),(1395,13208332681418425950255),(1396,1427391989379158931716259726904246628658724896),(1397,129207784136843),(1398,129207784038539),(1399,123159665295455),(1400,1058469072097337439),(1401,11806492734450561318944),(1402,11142315338119512449062),(1403,11806492700365230940177),(1405,1396148323836420134),(1406,1666385743700254775),(1407,255044362257972216588770074656),(1409,31133345002193323802435601),(1410,1008921229388414992),(1412,8265069166818728394847),(1413,129207784546506),(1414,113812943978638),(1415,1950091627960090666),(1416,1008926175781445690),(1417,15570960493),(1418,1035951074228093023),(1419,1053965472737607775),(1420,1035951073422786655),(1421,9150593980132542062647),(1422,14757656497436332810258),(1423,113257818792014),(1424,1026944424797135008),(1425,1558298803491651610),(1426,1058466323049865370),(1427,123709018071183),(1428,118211393167510),(1429,128656820764777),(1430,8412683686444298461334),(1431,1026938926433665174),(1432,114363102093451),(1433,1026944424797176008),(1434,936862535503962271),(1435,886435798369390499450753704034),(1436,8265082711149895884847),(1437,9150648036531136757960),(1438,38690238400108310043164704),(1439,579421832554398342737652990090),(1441,125359426855112),(1442,936862535503847583),(1443,69521130771167260804972683),(1444,31435871654542306642804758),(1445,14631461010),(1446,1914056233065988110),(1447,123708951314630),(1448,125908712800351),(1449,1855553423610314812),(1450,1117012568180719711),(1451,14430150806),(1452,125359426797777),(1453,16712007892),(1454,981897980679020598),(1455,981897978665754648),(1456,15101173920),(1457,981902378993967162),(1458,8043744272225300602907),(1459,4746653365566915466453483746058440),(1460,981902376712265752),(1461,1103507267192979656),(1462,1053965471932301407),(1463,1008919577906372654),(1465,1058466322915647686),(1466,16712106153),(1468,6715263390866586460175),(1469,6715398548333900587023),(1470,120410617782426),(1471,10551929440923711389721),(1472,8634058125577939419334),(1473,309513421755047010233657466894),(1474,4722929499349828960312),(1475,576514084926324768),(1476,576512435457507354),(1477,4722848419712927940687),(1478,563003285842837578),(1479,2170475350252355934763081817276495),(1481,232749654376493142173167042574),(1482,1441220603993653277),(1483,109412682498185),(1484,109413823348873),(1485,136904701509808),(1487,931027631282597198999954128921),(1488,104576031423285595509874717),(1489,128658431574224),(1490,86441664356061815668711446),(1491,1040449725517127830),(1492,4280086029547252367434),(1493,900821639964467334),(1495,232760233695066512229488861198),(1496,61057026490673648194666635),(1497,871548476862227118711013711904),(1498,1040455772629557383),(1499,4722789854223926706202),(1500,27918336094),(1502,1445725857519599676),(1503,16712007908),(1504,1044962121035997319),(1505,4722789853673566847002),(1507,4722789852024635015190),(1508,14430126215),(1509,114363102478471),(1511,128658431410380),(1512,123708951314567),(1513,1035946125889749192),(1514,127008023109779),(1515,8486466158589753508040),(1516,136904768299161),(1517,67962582286409492337299852447543574538),(1518,11806492736649853075488),(1519,8560329705974331457736),(1520,1040455772629418119),(1521,16712106215),(1522,936862535235461255),(1523,819754099772031030),(1524,1711502557166149692),(1525,12765570287404728147999),(1526,14430126103),(1527,891425031574011810672575840326),(1529,986403780672577675),(1530,1067478470241165512),(1531,11437373169657520209951),(1532,576512433376919584),(1533,8707921672962785788108),(1534,12617996334815991488534),(1535,123617277192007761833295906),(1536,127008023134415),(1537,136905037242576),(1538,37783396497488936855379993),(1539,86441664446133808216096785),(1540,8670902071378999722038),(1541,75264155603591819564646432),(1543,576512433108418592),(1544,127008022642823),(1545,134705476894920),(1547,14020462315118885568561),(1548,4722789838828884672534),(1549,129208052981962),(1550,128658364301513),(1551,14020102025496609914931),(1552,1612416766616059942),(1553,36573474441103786857676825),(1554,5903674262249538740366),(1555,129207783759947),(1556,12617996334815991488582),(1557,14430027799),(1558,203426094669906),(1559,13318999627365622546498),(1560,269902968788159846498022473789),(1561,259998239548003133278107533346),(1562,119861197529289),(1563,2068998919981883390543564107759622),(1564,136905573720215),(1565,9187519004480456212680),(1566,14429634643),(1567,16711614581),(1568,16711065657),(1569,12765570287405264789533),(1570,14429085719),(1571,986406529854464201),(1572,118210990096519),(1573,936862535503929483),(1574,8412683688093364576391),(1575,1058470171206344843),(1576,931039717589282765552942252104),(1577,13208990287230585585702),(1578,118211594150041),(1579,1855553418979311648),(1580,13466573562360965169186),(1582,136905104203985),(1583,11806492721256757395481),(1584,1026944424327372960),(1585,1116992771535577142),(1586,119861197570246),(1587,127008224501961),(1588,123615100291544634567647238),(1589,1562782060006162458),(1590,11806492736654013800480),(1591,1783485382936592428),(1592,127008761372873),(1593,4722929484504072847392),(1594,14020966718277151006752),(1595,14315123789751940145186),(1596,118211594166431),(1597,122407096840658888262115334),(1598,15839338695),(1599,118210788843673),(1600,1441249196128010272),(1601,127008022667399),(1602,16711975113),(1603,1044962121573015718),(1604,92484965279565451658190866),(1606,129207784661197),(1607,16443408573),(1608,14429634631),(1609,13208837113166275862626),(1610,13318999609771288756258),(1611,203423812059186),(1612,6789163015433339715729),(1613,11806492700365566509081),(1614,114852675792889121090273337),(1615,119861197545673),(1616,8707921672962785788105),(1617,14905419600110645796898),(1619,16711999716),(1620,797232803033186448),(1621,125359024046237),(1623,932356186829086859),(1624,114859759901063630058643488),(1625,2150183021712667094620374800023562),(1626,127008022716551),(1627,118210788843655),(1628,936862535235526815),(1629,12323339323644685369358),(1630,8560329705972183711912),(1631,71032730812578762820239498),(1632,11807037737630337302560),(1633,8670987648019868237962),(1634,12617996332615759814675),(1635,1121524415622447308),(1636,28723388510),(1637,136903426244788),(1638,11806492736649853009952),(1639,129758144544970),(1640,62871485144761566481203340),(1641,1049465169229701254),(1642,10551947455322220896270),(1646,5829873742162616893457),(1649,968388282986668167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc0c58a2d0af1 0x141c448812c8a0f 0xed4485412d825e 0x235c0f9831d0d5a) (w 0x4b456c881f07a2 0x3ec01681310242 0x16454181eb0966 0xb60f8818d0b26)) (q (w 0x1ab4096c3b51235 0x230c41081f3063a 0x3ec0948117145e 0x6241ea81cd07a2) (w 0x1640f581f1005a 0x9d2016c18d0b22 0x11c431040598846 0x91411e8ab0831b))) (q (q (w 0x12ce2db864a83e3 0xb2283c31d0c9d 0x15de0f585198382 0x16f625c8b2d0979) (w 0xb72327c6eb0d41 0x163c45646638df2 0x11d42dc46ad915e 0x231c2c788c48e27)) (q (w 0x1ab654186ac8f43 0xa3c17985eb0f91 0x123458b863f0c72 0x100c4dc84b908ce) (w 0x150420284190a3a 0x178c58a82430a7e 0x281c1e888b31622 0x1ab40f583d50f42)))) (q (q (q (w 0xfcc2df8ab08d5b 0xb40e086ac8f43 0x2ca450246ad83d6 0x18e23d3c53f0a06) (w 0x18ea3e4c5c90b96 0x17242e584df061e 0x16f2457c22f0466 0x1e9e3d3889108ca)) (q (w 0x11cc25c88af0b79 0x22cc29f85090f4e 0x15de54186ad0aee 0x16f648185931259) (w 0x333a356c9b70fa5 0x2b6c16082a91816 0x125c549863f00ce 0x100c56e8a4d092a))) (q (q (w 0x73c54186891956 0xb40de85bd155a 0x164c46b83d515b2 0x1502154c1eb07a2) (w 0x19ec58d42c1888a 0x2c6457f87a786d2 0x19041798541083e 0x2dbc0e782a90582)) (q (w 0x140c1ea8ad91506 0xb40de86ad0af2 0x164c46b8aad0b7a 0xaa62bb81eb07a2) (w 0x22463918a0906ad 0x32344b98af516d9 0x2c642dd87230486 0x2b6c1798c0b199a))))) (q (q (q (q (w 0x1254549863f115f 0x32ac2018add149a 0x235c1548b091892 0x2dbc0e786890b26) (w 0xf5456c83d11506 0x6f435685790a06 0x2ab42de81eb005a 0x195445742a98aee)) (q (w 0x211c24a89c90c7e 0x19fc655840315ba 0x2ab401681cf0d12 0x2b642de8a8316de) (w 0x7ac1e888dd07aa 0xb7414289a88cff 0x2dbc55689730fba 0x2b6401681bd1506))) (q (q (w 0x2b62457c1eb07aa 0x1e9e0f583d50f4e 0x90c2da85e51631 0x1f7445786510472) (w 0xbcc3d383eb0e46 0xc7433f82c10c82 0x140c35682a911ba 0x73c344857909e2)) (q (w 0x16f45418b6f155a 0x2b6401681bd07a2 0xaa60f5857707aa 0x2ab42dec5710a7d) (w 0xd5c16a83a08cff 0x15dc33f82a88d5b 0x14642bb8aad1462 0xac2f442a983d6)))) (q (q (q (w 0x195434045198052 0x19fe17c8ccc8aef 0xb40f581c30551 0xaa454189fa8553) (w 0x22be28e850c8f4f 0x2409c49a997e6 0x2bc40f349ab8006 0x26e615489a515de)) (q (w 0x1c124e4c8af0af1 0x2a9c3414705897e 0x27c6121892e93db 0xbcc50e8a3f0c75) (w 0xfa41f385b70c46 0x1e9439186110c1e 0x73c1d087191312 0x2c32096c12d063a))) (q (q (w 0xa3c096441d883a 0x79c4dc8451122e 0x1e9c34489131186 0x28bc0e183d515de) (w 0x7ac01681bd07a2 0x12ea096c2a9134a 0x27d626b8bcf088a 0x188c1798b390c7d)) (q (w 0x1e94391860f07d2 0x1a241d087191312 0x2bbc0f38451039e 0x24b44dc8931051e) (w 0x269401681bd0386 0xf44517831d0f4e 0x4b42c888c70552 0x1aca0dec1eb07aa)))))) (q (q (q (q (q (w 0x7e44128801020a 0x6f41d9884703ee 0x4b42c888c7063a 0x7ac1ea83d1145e) (w 0x1e9c154802d039e 0x4b62fa85e4805b 0x6f618983b90741 0x7ae2d9858513f9)) (q (w 0xaa608b811d1115 0xb2189c4dd0b65 0x16cc4f5859189b6 0x1d3c265460f805a) (w 0x195449444cb87ee 0x41418e888e8d67 0xf541e88a0316c6 0x165c0fd8845039e))) (q (q (w 0xb44e981ff16d2 0x1114218460f8c1e 0x1e9e4e2802c8e9f 0x18e2447c5b70c99) (w 0x123431049a58bfe 0x2543f649b98c32 0x20c3fd49fb810e 0x29ca501c9fb10c2)) (q (w 0x27c44634a07812a 0x283e088853293e3 0x235c430815f1081 0x28b60af8846943b) (w 0x2e4a517c62f0c31 0x2c3c36f4a5b8222 0x21fa541c3b514cf 0x34470800b000e)))) (q (q (q (w 0x1c00587209527 0x2a9e435800d10d6 0x2a924f6c9ed0cdd 0x124e31d86410926) (w 0xca397c72f0ce1 0x2b5c2164aa9884e 0xde01b8150885b 0x150421783fb0a1d)) (q (w 0x249c2ae8822955b 0x2b665ac86409593 0x129a56dc4590949 0x28d43b84add88b2) (w 0x20323b8c569080a 0x2d842c54a358caa 0x2bbe2db88cc95cb 0x1882578c2a11985))) (q (q (w 0xfec2c542a18542 0x22441f24af587f2 0x138c27484029123 0x2be614d8a2e89c7) (w 0x2bfe04e80a30e41 0x2c06185830d154d 0x3222583c03b02a1 0x3072584c32f01b6)) (q (w 0x18ea586c3fb16b2 0x1ee43284b0f8bea 0x29e63008a789623 0xa3c5dc87a30c19) (w 0x2c5e37c8764962b 0x1d7a58cc4eb0805 0x142174b1b944e 0x1832594c50f18ca))))) (q (q (q (q (w 0x154c4f14b2d851e 0xd961b2854093c7 0x276a5a0c4710971 0xdc460749db8d2e) (w 0x1a2a5b1c1f30d2e 0x206a4c6c5b7131a 0x20925b6c8e70aa6 0x24ca5b7c54d0aa6)) (q (w 0x2dc65b7882f0a9e 0x2dde487855d1041 0x16cc5b084491825 0x2dc45bb89189723) (w 0x2eb622c894e973b 0x2f4a3dac7b50d05 0x20b25ddc53b088a 0x143a5e2c9310a9e))) (q (q (w 0x27f425c4bcd8a3e 0x2fce093886297e3 0x302e26d84ed1405 0x124a4fac3f913e9) (w 0x172433a4c0d8c02 0xf5442e45cd8b9a 0x7d44334c15879a 0x5624d8c9b10fda)) (q (w 0x2544604c1d81e6 0x32261c68c1c98b7 0x5441a081c70345 0x21ea645c0f3183a) (w 0x183a652c117023a 0x148c647460f8a52 0x18ce2e58632991f 0x2bfa5b7cb6f16ed)))) (q (q (q (w 0x47c6524aff814a 0x32963488ccc96ef 0x26925f5c59b17d5 0x1a3454544d789ae) (w 0x283e2cf8a0e9517 0x1f025fec59717f9 0x16645d047c18b8e 0x310e2cd8c429743)) (q (w 0x269a603c5a1180d 0xff46424cad8b36 0x330e2cf8cc4990b 0x13ba636c68d18d9) (w 0x165466444ef8b3e 0x1e8610b87a0998b 0x308a62fc69718bd 0xfbc2304c238b2e))) (q (q (w 0x10262cc840888c3 0x30325c8c5c91721 0x7dc6454c0d8456 0x2e163468b849917) (w 0x27424fbc3f913ed 0x1a4454849d18d1a 0x31d63488c749523 0x7c25d7c59b175d)) (q (w 0x17044c141f18422 0x29262cf8a489307 0x2e3a5edc59f17b5 0x16843f14b8f8b3a) (w 0x2e7e34a8b9e8fc7 0x2ba2219c5a10865 0x165c6144ae98b1e 0x2b4e3488ad29853))))))) (q (q (q (q (q (q (w 0x2e2a33fc6910cfd 0x1a3c4e14b8b8b32 0x28f62cb8a3c9387 0x2a0a639c69118e5) (w 0x165c51d4a838d22 0x165e2cb86089477 0x11f2304c3b312b9 0x2a4a2bac0630aea)) (q (w 0xf045484a9391c2 0x175a666c8e91993 0x11c40f34ccf8b6e 0xc42ef8cd299af) (w 0x242c262880c8bbf 0x33661fc8aa499a7 0x11e266dc40b0bb1 0x172c31d4cdf8912))) (q (q (w 0x33643024ce18b92 0x185c03282a68c0b 0x2ac3904cd98c32 0x343c04ce5815e) (w 0x339e4a080070016 0x1a6a216c42d0bd1 0x246a2f4c00308ea 0x11643084ce98caa)) (q (w 0x33b6226804499d7 0x32a24cc49900f1 0x2fcc4084cef814e 0x33c627c864a97e7) (w 0x2512611c1611845 0x87a679c9410caa 0x171c003800b001a 0x33de006821899eb)))) (q (q (q (w 0xa5267cc51f0679 0x1b7438f4cfb8562 0x33f607f86a48e3f 0x33fe013805b0e41) (w 0x1932680c1271021 0x18142494d038f6e 0x1f463e88a8a8c0b 0x102c4304d058d1a)) (q (w 0x34262388bd69a0f 0xed418e87b50c99 0x73c2d947b58d22 0x34361eb88169a17) (w 0x2732593cb270975 0x20a4201802d0386 0x27d4410859f1022 0x20a42bd840308e2))) (q (q (w 0x1a1a687c02d0afa 0xfa43928a271626 0x16cc0e783c105f2 0x205c22280a50fd2) (w 0x343c59a84b50972 0x100c2bf880f0d12 0x20c42be88290af6 0x20842cf8811005a)) (q (w 0x20a42bd8403188e 0x2cba589c02d0afa 0x70c0e084b90916 0x2da401688290b66) (w 0x2c4c411859b1022 0x20ba589c02d09b6 0x206440d84f1106e 0xf541e8853b177e))))) (q (q (q (q (w 0x168440884430892 0x15ec201857f101e 0x167441088290afa 0x2c4c5af8831103e) (w 0x18844164837805a 0x15c4142828f0b76 0x14fc0438ac3083e 0x8040e087e90a82)) (q (w 0x16cc40b881b039e 0x168440883d707a2 0x20a42be857b0806 0x20c440f859d1042) (w 0x20dc0168b1316be 0x273e4e78a8a906f 0x1c26294812f0e11 0x2c4e00680070435))) (q (q (w 0x3400580071105 0x90c4604b2f9206 0x57c4224b69920a 0x343e0db8cad188f) (w 0x17ca65ec5f51979 0x5b46234c2f985e 0x4440808820988f 0x2d261218b489a23)) (q (w 0x344e45e828f119d 0x206c349855d170d 0x261a68ac02d11ba 0x5b44194d178d26) (w 0x166c4304d1982c6 0x58441e4d1b8b32 0x217408188d89a3b 0x40c4614d1f9036)))) (q (q (q (w 0x20aa690cd111032 0x2302691c2430202 0x3a56ec8cf15ba 0x1c3ac4d258016) (w 0x24e649c800b001a 0x1b7a693c24315f5 0x90c4a446638cc6 0x137c3204d2991a2)) (q (w 0x34b6088835a9a57 0xb8416e804d14c9 0x18f626f863c9a5f 0x34c61b881d907cd) (w 0x364699c31b06b9 0xe8c02882969a6b 0xcdc1114d378742 0x4d269cc5c504ca))) (q (q (w 0x24001838d070e 0x34f604a88fe9a77 0x17c269fc6ab1441 0xc745414d418882) (w 0x141e27c85069a87 0x7fc33c8b910cf5 0x233c12189469723 0x2ef26a2c2e1135a)) (q (w 0x22e25dec7870d22 0x76443648b98d22 0xdcc6074d479056 0x352620584a8981f) (w 0x15b26a5c1ff0b65 0x73c6524c6b98d6 0x19042d982f31a9b 0x269a6a7cb4f088a)))))) (q (q (q (q (q (w 0x1c8c43189d30d9a 0x15fc6a781fb121a 0x16cc0e784b900f6 0x353e3488686934f) (w 0x353c3ec872d1949 0x188c4d388430776 0x16cc0e782f318fa 0x2d3c20184450c82)) (q (w 0x218a4d3c91316b2 0x1eb43144d518106 0x2ffe1de8bfe8f5b 0xb74170804d0531) (w 0x2ece2ac8bb29aa7 0x92a12ac25517c1 0x2bec00d8d370442 0x26245048acd063a))) (q (q (w 0x92e00d824a8443 0xdb61ba836d0d4d 0x68a5f0c17f138d 0x33a42d74d3780d6) (w 0x355e03d84ba9aab 0x18326acc0a314f5 0x14642164d5b8f4a 0x27423984b8885b)) (q (w 0x35760b486988a33 0x24626afc47117a1 0x1b6c6374d619516 0x230c2ca8d4298df) (w 0xbbc5f84d63850a 0x28044e9852308e2 0x185425c4bf19226 0x35841c686789acb)))) (q (q (q (w 0x1f3c5ba8d609acf 0xed418e83a11312 0x359c4434d619186 0x34c441087cf1ac2) (w 0xc741d089890e46 0x34c646183b50d22 0xc746988bf11505 0x218c4618d63121e)) (q (w 0xa6e48b829b050a 0x28fc58782c50925 0xfc36f4bf18b9e 0x16540f08bf8807f) (w 0xf9c0d686de9a63 0xed43488a1f159a 0x279431f41ad9186 0x28044e9862305ce))) (q (q (w 0x16dc541860d005a 0xe8438c87a51226 0x1792173c285076a 0x245451f8bf105ca) (w 0x1c8c0d6860705ce 0x1c5c4c486b10d56 0x181c2dc831d0742 0xed446182850536)) (q (w 0x269a0d6c86311b2 0xa6e26d8bd707f6 0xb9631684670c39 0x2bea173c62f110d) (w 0x1bbc11047178e1e 0x41c02886a30dd2 0x2b341d083a30036 0xc74504898906ae))))) (q (q (q (q (w 0x18b4235861c8443 0x174438b87d888d7 0x33a44f686830f6a 0xed43488919143e) (w 0x6c41d147179186 0x26244be81b1959a 0xc741da86911412 0xed43488b530e33)) (q (w 0x11c44e947b58c46 0x1f3c4be89a79402 0xda433c86530d06 0x188431187170f6a) (w 0x230c48a85bb0c32 0x1c5e43183b50d22 0x28045db81a7178d 0x73c0ee87fd0626))) (q (q (w 0x884487872307ce 0x1a4444288ed1a62 0x230c18e8863076a 0x1ed651f867a8443) (w 0x8844f2c369143e 0xb4c48b87170b9e 0x16cc2c284e28443 0x27b618987fc8e2f)) (q (w 0x2d4e3fe87171085 0xf9c0e781dd03aa 0x1c646988723121e 0x1c661da86911226) (w 0x1b7432d87570a01 0x5940b6864d0ca2 0x2a0c5db87b70516 0x1d5e1da86911772)))) (q (q (q (w 0x27dc5f8c57b1161 0x274c6b0c91309b6 0xdac3ab802d1402 0x16dc38c8a1f06de) (w 0x218c4428911122a 0x1c66461831d0c0e 0x2f1c39181a707cd 0x6c23abc97d176e)) (q (w 0x6c618e8a091312 0xf9c0e781dd13d9 0x1d5c50081b10e46 0xed43488d31121e) (w 0x2794461831d10c6 0x6b411087190b9e 0x2d4c48741ad91b2 0x73c0f081dd03aa))) (q (q (w 0x136c6a541b19226 0x6b61eb81ac8443 0x1a6238cc4cf13ed 0xa141784757821a) (w 0x5421e873093cb 0x121c024851b01aa 0x6d42d485ab0d0a 0x1f3c0cd8199036e)) (q (w 0x262436486af0efe 0xeec0af83a30e36 0x25e2024c68f0b2a 0x356347859502da) (w 0x1a82243c5170cbd 0x194c64b451b8dca 0x1b962ff8ad88cbf 0x2eda0d6c1ad1235)))))))) (q (q (q (q (q (q (q (w 0x194c5f149ed863a 0x325e0d683d896a7 0x1f4634883b50fa1 0x350a6b1c02d1236) (w 0x24626a1c917051e 0x17ca6b1c8d91ac6 0xf846934d678986 0x1b7c3968cc09a4f)) (q (w 0x35a62028c209983 0x29426f84bb0c72 0x194c66081f50ffa 0xed434386850c46) (w 0x1f843c8897d0f9e 0x10ec2f94d6b8d22 0x32ea6b6c5d70bb6 0xb5c34c8621081e))) (q (q (w 0x2a0c69a8285051a 0x35b42da831d1466 0xdac63b86a70f3e 0x31cc1f382f705ea) (w 0x266c3a68243076a 0x1b7c358870f0e5a 0x32ee34887e10f22 0x1c3c18d8d35176d)) (q (w 0x24c558431b8dbe 0xdbc1b5828d050e 0x1be445c82dd05c2 0xed4121831b0dbe) (w 0x32ec6938d358d22 0x24444768d6b11f6 0x1c3c1218665110a 0x32ee34889150dbe)))) (q (q (q (w 0x23ec2ec85eb1a55 0x1ff434c80930032 0xbcc17c8c770096 0xb740de83a505c6) (w 0xc6c65d8917051e 0x1f8437c86b10f22 0x23b448a82430dbe 0xed434888851222)) (q (w 0xf9c1b487b49977 0x1b7c39683b51a4f 0x1ed26b5c91b0d22 0x35be45c83690b9e) (w 0x2c3c1c7838d05cd 0x20846b782f30f6a 0x32ec2e78d6b03e6 0xd3c16e42e79236))) (q (q (w 0x1a4436f86f91172 0xb9c6a148b99506 0xb44878d631236 0x6b445588c311b2) (w 0xc7444842e7992e 0x224612183b50d22 0x80465dc4ed0b65 0x1a926a1c2f90ffa)) (q (w 0x90406c878b051a 0x2b3451982370742 0x23b46aa831d15f6 0x28244c487dd110a) (w 0x350c3c388910e46 0xb9c45588c30c0e 0x6b448d83b5192e 0x355650f891911b2))))) (q (q (q (q (w 0x1e1c3918989158d 0x350c6b5c28f076a 0x230c50f8d55122e 0x246c64b82e71156) (w 0x1ff26aac8d9035a 0x88c18986a30102 0xa3414388fb05c2 0xc6c45c8d350df2)) (q (w 0x221448888ed0dbe 0x20612183b50d22 0x8845ac857b13d5 0x2040ff85b31226) (w 0xdac1b8882103fe 0x350c48d889106de 0xed456388c28103 0xc6e3c387231312))) (q (q (w 0x88c11b865d0c99 0x36435286a30f16 0x2bec56682410476 0xa341438a33063a) (w 0x28244c487dd0636 0x244447687870e46 0x181c1da88c3110a 0xdc45c888208637)) (q (w 0x20418d889186d2 0x20648d88c31a86 0x245c6a188911ad5 0x325c1738d550102) (w 0x246c0d688ab1186 0x25ac55a408191b2 0xb9e51f8d2a835b 0x1a8418dc1651ab9)))) (q (q (q (w 0x1d5e08387569123 0x194245cc28f14cd 0x1932243c64d090e 0x1e2411182370cb2) (w 0x23c04486a294cf 0x2b1e14382dc956b 0x19025c8cd2110c5 0x1a5c6984c9789b6)) (q (w 0x2bb403081e69a63 0xf4c0404d358c42 0x35761ea88629aab 0x15861fb87690ac1) (w 0x18fc3208631198d 0x1da62728b188c63 0xa3c1d04b198c62 0xc341858886998f))) (q (q (w 0x1a5c5f48cc09ad7 0x330603880cc97d3 0x35be04083d31155 0xb44be87cf17d1) (w 0x246c1da890f0d2e 0x35725f4cd6311b2 0x243c0408be903c2 0x358e2db865097d3)) (q (w 0x18aa62ccc590c55 0x57c6ae4d718906 0x35ce04088d91086 0x18426bac3690cf5) (w 0x35de2db8bb90f46 0x1a9c6bcc79f1ad9 0x35f634889b49af7 0x20846bfc2090b65)))))) (q (q (q (q (q (w 0xf9c3fe838109da 0xed434889cf0cfe 0x360e2bd84029b03 0x246c48c8d811add) (w 0x32b26c0c8d917d2 0xb5c0db4d85812a 0x1dd43968997194a 0x24340b68beb18d6)) (q (w 0x25fc14d845108e2 0x32b24bfc3b509b6 0x23ec04a86910dae 0x31cc46c46d792fe) (w 0x18b46c1497f9236 0x13b4320863f0bfe 0x25fc17982f90ffa 0x236448986d7121a))) (q (q (w 0x22ac6c0891b17d2 0x2041ea88631aaa 0x1b5e6c08913194e 0x35ca4bfc1fb03d5) (w 0x1c6414d4c6b8afe 0x194c51f86748537 0xa1430e86230d06 0x1c944c48a27074a)) (q (w 0xa6c2e78d270e46 0x269c50089d318d6 0x1a445f486d707aa 0x360446c891b076a) (w 0x188c58a429b8102 0x13b43da863f0b6e 0xf9c17987fd06d2 0x2fa46be8ca50cfe)))) (q (q (q (w 0x236448d83b50d22 0x35bc14d89171b02 0x18c62bd86308daf 0x350c4bf8b6515a5) (w 0x1ed648989d313d6 0x2b0c17982e70ff9 0x35840d985cf135a 0x1c8c4b98989074a)) (q (w 0x245c14787b5076a 0x6ce50088631236 0x18c42e787191549 0x1ff427682e70c7e) (w 0x6cc652867f05e6 0xa3c3da89131402 0x22ac1ea891b122e 0x360414d86d71aaa))) (q (q (w 0x6ce5f4808111b2 0x274a14dcab51945 0xf5450042e787aa 0x2040d88d5c8c63) (w 0x2d642d941b38366 0xdcc41d46d78b0a 0x25fe17c8af28f6b 0x5da4d6c05308c1)) (q (w 0x1a1a0bbc69f0d82 0xdac6518737090a 0x2b4e3008be69587 0x2bce1f683f10a6d) (w 0xfaa58ac4850d01 0x2fa61b78b6585fa 0x27021e2c71f0789 0x102c573471f8106))))) (q (q (q (q (w 0x31ae1b586a09383 0x349e16682c7161d 0x1c7a6a1c4f91885 0x1134021471f85f2) (w 0x18041868640889b 0x1cc2014d5589be 0x316e62d885a9abb 0x22d656888b51031)) (q (w 0x20426b0c88902ed 0x35be2948d21020a 0x35ce08180950371 0x15aa589c00b1625) (w 0x286a296c7730a5a 0x1cf420a4a1b8486 0x266c2968c189afb 0x33a4548452d970e))) (q (q (w 0x102c4c64d818782 0xdcc3fa4d878486 0xfa41f382f91016 0x362e02882989b13) (w 0x14b26c6c37f17fd 0x5b460c452d82da 0x1abc16b8cac9b1f 0xed44cd8c73007e)) (q (w 0xdcc5fc4d9182da 0x19ea5fcc87110b6 0x4444624d938bea 0x1abc66a4d95921a) (w 0x1a142428c309b2f 0xc2c6604c318d02 0x28e4240856c9983 0x2aa26cccbb9130a)))) (q (q (q (w 0xd409180a304ae 0x2f860c18be09553 0x3496003800d1a49 0xb42660c4df1981) (w 0x5b445e4d9b875a 0x367e079814e9b3b 0x26b256acad51299 0xe2464c49ad8902)) (q (w 0x45635d81149933 0xd7235dc0f302a5 0x1a446c84aab9556 0x368603580c89b23) (w 0x1c414f862f05a1 0x1a7c36081729b47 0x15b4124856a82e7 0x7b40fa87ea8493))) (q (q (w 0x369608c87208d83 0x19ca66dc24319b5 0x369e34b83730a9a 0x176a6d4c52502a1) (w 0xf1c4434dab8816 0x1ed63da88509b5b 0x36be46083731211 0x36c65f3837319cd)) (q (w 0x2c003800d0eed 0x36d607a81529b67 0x36de18e84f90ca1 0x182634b81ed0c11) (w 0x5be0b781710d45 0x1ce2279c4f30e61 0x6ac0d786a51b32 0xe9a0d5c089011e))))))) (q (q (q (q (q (q (w 0xe2c6c943a7851e 0x36e61218cce8e63 0x36ee0eb81df0fd5 0x2144438815f14f9) (w 0x21ca53ec8e712a2 0x1fb26dec8e9195a 0x217266ecdbb19ba 0x2e926ddc8d7012a)) (q (w 0x21c3fe4dbf83ae 0x74e0e988469b83 0x370e3fb815f0fd5 0x37160f081f31021) (w 0x222a6e3c54f170d 0x2484006800b000e 0x372e2ae88e69b93 0x206a692c8051a49))) (q (q (w 0x28745bf4dcb9b96 0x153c48d4dcd903e 0x25466a4dcf9062 0x12b26e8c8531216) (w 0x36f44944dd388e2 0x23a40b689289b7b 0x1b603680ca9bab 0x20c3ff816d0fed)) (q (w 0x25326ebc1b9036a 0x1244284a7d94fa 0x23dc44d893f12a2 0xa3c4a7404991ce) (w 0x147c6324dd991d2 0x18826edc4231802 0x1c67b4ddd854a 0x25f454f4cf78016)))) (q (q (q (w 0x36ec0b688fc953f 0x377e0dc81b5012a 0x378641e816111b5 0x1226f1c03104b9) (w 0x2112024c85103ae 0x36ca6f2cba512c2 0x2f1448b4db39096 0x206c2a788d8978b)) (q (w 0x345668a88e69bcf 0x33b22bac48b0ae9 0xb3c24c4ced8502 0x33960588ce48933) (w 0x1c220e2c1c519fd 0x84469c47098242 0x34e61a68d6e99ff 0x3522586c3fd1619))) (q (q (w 0x166456d4d498b3a 0x35be2ca8dbe95b7 0x2eca27ac40109e9 0xc2c6d145938b26) (w 0x29be6708a6e9767 0xa521b1c3fd06c5 0x84c67d42958426 0x296e2cf8a5a99f7)) (q (w 0x1b92637c5c318dd 0x80c38b46e587f6 0x35ce2ce8d729b47 0x3582509c59f1425) (w 0x77438f4d6191de 0x31662e18c588e3f 0x25d2534cce114d1 0x16544bc49758d26))))) (q (q (q (q (w 0x25e610a8aae8b2b 0x1fc2557c2331631 0x168450347f18d1e 0x2c662ce8d86940f) (w 0x71259bcb41166d 0x1a4c2c941c581ce 0x361e34786848b27 0x2ef25d9c3c91765)) (q (w 0x1a544bf4bbd876a 0x303e34a8c0e92ff 0x1fc2557c30b155d 0x1664124458f8b1e) (w 0x1fc63488ac28493 0x2862561c2c51625 0x21b250cca390f6e 0x40c5d24b139a0e))) (q (q (w 0x36fe5b688d89a0f 0x2d626f4c16310a5 0x1abc6874deb8af6 0x2bcc4764ded9336) (w 0x21340b189229bdf 0x23642a688dc9be3 0x2c760008b1c91b3 0x219a302c60514dd)) (q (w 0x74e66e880103a6 0x29be49a854d1235 0x12e2615c4051855 0xe8a66ec45505d2) (w 0x37d61dd8df382be 0x21ba271cb5709c5 0x373443049af935e 0x37de46c88e69b9b)))) (q (q (q (w 0x37e668c8c4710c9 0x206a6fdc12b1461 0xed45454dfd83e6 0x380604e85e89bff) (w 0x369269bc2031a6d 0x2743e3411f823e 0x3bc101814e9b4b 0x153429f81b2829f)) (q (w 0x372c4b08ac89c07 0x2b2607d81271022 0x2fce07d8c1917e5 0x20ca702c2030345) (w 0x2182703c1ed03c2 0x7844364e0983c2 0x38360f087209c17 0x80c707c03b0191))) (q (q (w 0x1dcc61e856a9c23 0x26d453f4c3d9336 0x85410b8650936b 0x1960328c4a9c27) (w 0x2e1a625c4f91ac5 0xf340d98d638a9a 0x385e0988ac89c2b 0x157470b8b4b1c05)) (q (w 0x266c3578e15170e 0x14fa70ac3cd0012 0xdfc5b24aad955a 0x253c1d3887296cb) (w 0x25746c683ea9c33 0x115c39c87371946 0x25f43918c6d171a 0x235443e88e511d2)))))) (q (q (q (q (q (w 0x36c0d5445791be 0x38644398dbd1b1e 0x1abc4a1889f11f2 0x6ae36f86b11336) (w 0x2b2470184f108ad 0x15742aa85591bee 0x1abc2d183d5170e 0x286222bc01f1336)) (q (w 0x30f40b6886f1572 0x13c41ea8bb90356 0x15640d98e171c06 0x2e1c2a6855d0aaa) (w 0x7c4cd86af08ae 0x5b443941ab879a 0x11445c6856f11d2 0x380c27883d5095a))) (q (q (w 0x266c35787731c2e 0x15742dd8d630366 0x6ac1e68e15170e 0x10042468b3a8357) (w 0x10065c084b507f2 0x24a20d5c3d30355 0xf340d588db0fa2 0x238c25988e48357)) (q (w 0x115e32a8685076a 0x1d1c2a086670e81 0x253c41885b7024e 0x15e427884571296) (w 0x1ee43c8897d0f9e 0x1f3c22b46678fc2 0x115e3f087b912fa 0x252c6ec8acb129d)))) (q (q (q (w 0x34141da8dca9593 0x115c2788e03024e 0x1e8c33384511592 0x15340d9855d1772) (w 0x49c23b881488af 0x37ec2ae8e030af2 0x15da333c54d0366 0x384466945778f9e)) (q (w 0x261425f85771062 0x188c2c681e70806 0x185c57680570b96 0x15742d184ad0c42) (w 0x277202bc97d191a 0x15a2bbc87f0fa2 0x199c281857708ee 0x15340d98dfb08ae))) (q (q (w 0xf3400f85bb170e 0x97202bc3d30356 0x111c0aa445794da 0x16361798ca48aef) (w 0xf6301803d089d 0x1a6a301c8770969 0x10c2031c06300b6 0x15cc29f46678aee)) (q (w 0x15740d983d517e6 0x15c0ad8b870a9a 0x1fa202bc1ab079a 0x36920d5c1f503e6) (w 0x7b43bb457389be 0x2b2623984b48eef 0x78442e87d110e5 0x15e02b83d5079a))))) (q (q (q (q (w 0x12ea3e8c1e110d5 0x13f42794acb89be 0x146626f851889e7 0x2f2a590cb210059) (w 0x2fc25c0c02d0b62 0x1c645908b81134e 0xf540168a01148e 0x11c43e98b729643)) (q (w 0x109c2fa85e68fa7 0x28045908b8184ae 0x10845994b2187aa 0x14fc2a085cd0a06) (w 0x2c860168b210266 0x168447e4b3385ce 0xf545f8cd1b10ca 0x4cc2a0842517e7))) (q (q (w 0x215a590cb211666 0x136c20e846514f6 0x2804523802d17a2 0x20ca53dc3d51642) (w 0x25cc3918af70afe 0x28c3f682f9135e 0xb43448a7b00f6 0xf541e989591402)) (q (w 0x357c0d9859f182a 0xf341ea8a01005a 0x25ce09988b292b3 0x16844814a7b92b2) (w 0x140c6264b2190d6 0x2412599cbc90a82 0x207a5e8c86d0b42 0x15f45994c3d83b2)))) (q (q (q (w 0x4cc0168a7b1642 0x207a4acc3d512b2 0xb9a53dc8110b42 0x166c43642e792b2) (w 0x166c4394b339246 0x22cc5f84c4d9252 0xb9e173813312b2 0x2566435859b1241)) (q (w 0x334e49185991209 0x1ffa173c3d505cd 0x16643594d1b8b32 0x333441e46b3963e) (w 0x21cc2d0890a999b 0x33345268a909ac7 0x22b42cd8858999b 0x363602f84ba90b3))) (q (q (w 0x372e411859b1021 0x1c82701c59b11b5 0x26a2708c9c70b3e 0x15ec28649a98012) (w 0x21ba70ac02d0af2 0x20da70bc9250b36 0x16844834e198412 0x140c5e94e1b90de)) (q (w 0x33361c08ccc9c3b 0x207a290c52102a1 0x16744844e1f8b3a 0x11cc5988e149c43) (w 0xb426d82e71c22 0x38640594e1193a6 0x374c55c89f5199a 0xb42bf81cf0b76))))))))) (q (q (q (q (q (q (q (q (w 0x384400482e714b2 0xf340d9859f13fe 0x136c4fb857b0806 0x321452389d3005a) (w 0x27dc523857b0806 0x1e9c4e9802d09b6 0x106441c47a787a6 0x1724708c40312ca)) (q (w 0x136c2be857b179e 0x171c6274e15805a 0x37ec2be8403140a 0x385423889650af6) (w 0x281601684db05ce 0x215e5e785c910ad 0x3052502ca050f4d 0x215a627c3cd1c06))) (q (q (w 0x100420c8b3b092a 0x148c61c853e8803 0xbcc37848578a3a 0x125425c863f00f6) (w 0x100442b88b10916 0x136c3448e17051e 0x73c1e9885912b2 0x313462783b5138a)) (q (w 0x30e601687a7140a 0xf9c09383811b95 0x1f6428e872d0a7e 0x188c31686870806) (w 0x1a2452a8c351676 0x27140e7895909b6 0x28146268c4f076a 0x313e61c802d0f4e)))) (q (q (q (w 0x106457a82071489 0x3144b14dcb805a 0xb9425c89638c7e 0x372c201848b092a) (w 0x271461c8c4f10ae 0xb9c1e98a0512b2 0xb963d3802d09b6 0x274005830b00d9)) (q (w 0x1e9e32a8ccc80db 0x3012172c3d505c9 0x242440f88410caa 0x7ec0d9859d1216) (w 0x280401681cf03fe 0x6cc2a98e208b3b 0xb94318459d8b3a 0x6cc2ce8e1e8c63))) (q (q (w 0x16760168a0103fe 0x2a342bb80e306cd 0x31f45348bcf0c5e 0x49c10485410582) (w 0xf4c22b8ccd106e 0x73c6428a570caa 0x15ec2be84030b66 0x15fc17386311642)) (q (w 0xb945f8802d1ac6 0x111421740e3879a 0x24a42cc890a88af 0x38e1ea80e28aef) (w 0x2c845f88e1d16b1 0x38c273863105ca 0x1f5a071c3d5005a 0x100c586841b134e))))) (q (q (q (q (w 0x274c523857d0af6 0xb96071802d1402 0xb92318c0a90f8d 0x87c38542e587aa) (w 0x1f1e2118bd50fce 0x108c42bc4bb00be 0xb9407182e713ce 0x73c1e68ccc85cf)) (q (w 0x29ec32a802d0b66 0x100c20f8541024e 0x15f42bd857f1ac6 0x38c0168b2114ae) (w 0xb961ea82e705ca 0x15ec20185fb177d 0xb417285cd0afa 0x166445640e381c6))) (q (q (w 0x346c3fd42e59152 0xb9c0718bf29153 0x21042cc884481c7 0x22b61b285e685cf) (w 0x13845908d8317e1 0x38c01684db09ce 0x269e10e867881c7 0x27f2224c4491159)) (q (w 0xf5407148ad8a06 0x216c2d088c081c7 0x1a2456745a181c6 0x29ee5478682940b) (w 0x1682540ca811465 0x167c46145a186e6 0x27fa547c0e310b6 0x11cc4d44acf8caa)))) (q (q (q (w 0x216c2cd88c49353 0x26443e34bd581c6 0x21725f9c9e708ea 0x2f522cdc8db0b36) (w 0xf3c2cd4c0586e6 0x2a3a61cc24310b2 0x34e45c84a8f86e6 0x29dc23487c69723)) (q (w 0x321452b4c4f93ce 0xb22d0c5a114af 0x2eec5e74d1b961a 0x19ba6c1c02d0afa) (w 0x12cc3ee87c31656 0x15f43448d8309e2 0x2f440168d630caa 0x15ec2018d1b1c36))) (q (q (w 0x295c016857d1642 0x2c842bd84030b42 0x100a259c02d0afa 0xb42bd857d0b42) (w 0x8c12c45a19642 0x179c2278a6d05d6 0x107c12cc5f70c82 0x259c34042eb81c6)) (q (w 0x31f4534862305e6 0x1a2429d8bc91776 0x32043204967839e 0x1cb44b5866f0bd6) (w 0x188c34087d90faa 0x1a244b385710c2e 0x195417585b3039e 0x2c842bd84031ac6)))))) (q (q (q (q (q (w 0xbac2dd802d0afa 0x2c842bd857d0806 0x295c01685a10966 0xb42bd857d0806) (w 0x1f2470842eb9642 0xbac016857b0afa 0x12ce6f5802c85d7 0xbac2c882eb1642)) (q (w 0x210c2cf883285d7 0x167e175802d0afe 0x27140e78a8f1991 0x2b3c2cf89ff1402) (w 0x29622cfc2eb005a 0x291c201859f190a 0xb4175857b0afa 0x279c2458a7685d7))) (q (q (w 0x274c01684db0802 0x1006175895917e2 0x122c24a89e71675 0x16861e788588b3f) (w 0x1c3c1ad8acd1871 0x3ec31186810fb2 0x14fc6028b331676 0x167c201851d17e6)) (q (w 0x2f544e9868909b6 0xb44ac8c4d0caa 0x10041758bf114aa 0xbac4e98bf1186a) (w 0x166c17085a08803 0x1edc447831d069e 0x1e3c03d82f30df2 0x175425c863f0f2e)))) (q (q (q (w 0x100c202848b092a 0x19e4329852318ca 0x16dc5f88bd506d2 0x274c2008bbf0bd6) (w 0x28aa2d0c2eb12b2 0x12e4201807b092a 0x3ec29f8adf0a3a 0x1e5c37c870f06b6)) (q (w 0x25645f882430bae 0x1e3e17589d317aa 0x1c8c07d878d1925 0x166c52683e7140a) (w 0x16843c78859079e 0x16cc0e78bd50d12 0x385c59985b70b0e 0x313c4ac8bbf0bd6))) (q (q (w 0x2fc4200802d1322 0x2c2a2cdc2eb13a6 0x168629184030916 0x125425c89630c35) (w 0x10145a4478f8916 0x147429f853b01f6 0x19e41b4878f0806 0x16cc5ea88590b42)) (q (w 0x2fcc2dd8b331322 0x2efc2f58bf10b36 0xbac4ac89d30802 0x337431f478f805a) (w 0x99a3cbc48b092a 0x82c1c880a70612 0x52409a8ced0012 0x1474291853f0cf2))))) (q (q (q (q (w 0x18043c787970806 0x161c2d980e3177e 0x166c4c88bf312b2 0x274c016840117e2) (w 0x274c5f88c3505d6 0xbac5f884db05d6 0x7a43f44267805a 0xf040f28a0a85d7)) (q (w 0x10064a28cf31096 0x166648385991249 0xb42cdcd4b1169 0x26ca3c7c26701c6) (w 0x342c5484797862a 0x212c1e08cf30fab 0x15ec2bf8403128a 0x15f63c7802d0afa))) (q (q (w 0xb9c1e086b30fa9 0x2d541b985770b0e 0xb42be8b5d16a2 0x7bc3f5457d81c6) (w 0x2a40e647d583ca 0xbae175880e8fb3 0xb41338c790b65 0x203466487ea90b3)) (q (w 0x147442c4959946a 0x1f242be859f0806 0x24646c0891a8afb 0x73c2be860f1086) (w 0x7fc07188b503f6 0x167e01682670b66 0x244c4a085530801 0x22d441b859f1686)))) (q (q (q (w 0xb42d981fb03fe 0x10062be826701c6 0x15022bec3d10101 0x167e133841f0382) (w 0x2a5c0438b0311ad 0x2d741e883d705ca 0x80445481cf01c6 0x334c172c02d04ce)) (q (w 0x352c2d98b5f0b3e 0x10044f5878f04ce 0x70c25d478f805a 0x1e3c20c8b269153) (w 0x15f4200802d04ce 0x1e3e307826701c6 0x258e13381c10581 0x259e20083fd1746))) (q (q (w 0x25244a58a511515 0x7ec0e787a693a7 0xb413381ff106e 0x22ec0438a968f4f) (w 0x25643d388d31216 0x8040fd81cf01c6 0x239a3d3c02d04ce 0x274c3d38951177a)) (q (w 0xbcc1f58725144e 0x16ec30b86230c82 0xf5c0e0853f0ae2 0x73c344896307a2) (w 0x99c0ff88b503f6 0x1004016859f01c6 0x14f22cfc78f12ce 0x167c2d9453d8842))))))) (q (q (q (q (q (q (w 0xf442ce459f805a 0xb22cec2670b3e 0x27d22cec59d0b66 0x167420082670386) (w 0x10040e18b408803 0x16cc133859d0f1e 0x109465b4401805a 0x8bc1c88a748b3b)) (q (w 0x1014632459f846a 0x2f4c2db85d50a3a 0x17ac2cc8ca719a6 0x16665a889eb177e) (w 0x334c66c85dd0a81 0xb941e883d70382 0x38c5ae837113d6 0xb413381ff106e))) (q (q (w 0xe4431182310b32 0x289c33c8b750d0e 0x1c8c39286530f1a 0x2efc1e08b951522) (w 0x73c344857715ea 0xdc40fd82e716a2 0x7fc41b80e316ba 0x2d0a172c02d04ce)) (q (w 0x38c2cf8599990a 0xb4172826703fe 0x2b7c5a242e58802 0x167c1728c3510b2) (w 0x1004071826703fe 0x99c071857d005a 0x1114454457d8c1e 0x7fc2cf8bbf1686)))) (q (q (q (w 0xb42be80e304ce 0x22c2172c40105ca 0x9c460644018f92 0x9c665e85f50bca) (w 0xb9601682e50b65 0xf440f286b31999 0xb9c28e8c5516be 0x99c2c384030aee)) (q (w 0x12440168b5113d6 0x27ac64f8b5505ca 0x2f8c5e9426785ca 0x2d44201851d0a46) (w 0x27ac13382e50922 0x99e4f582e5193e 0x99e133859105c9 0x3322173c4b305c9))) (q (q (w 0xb9c133444583d2 0x15fc222884a8967 0x13b46798805005a 0x8d411782331b62) (w 0xb94071802d0966 0x251417340e384ce 0x2d0a071c26701c6 0xb42e682e506c6)) (q (w 0x3e2016c26701c6 0x38e0a881570686 0x24a207cc7d505d5 0x9c2a042679bd2) (w 0x7543f542e58056 0x2e2c43742e783ba 0x15aa175c86510c2 0x20321b1c02d02da))))) (q (q (q (q (w 0x382447f4445810a 0x15de0f089308967 0x20222bec1f50ffd 0x784432459183ea) (w 0x15de2bb886e8b3f 0x179643281d51089 0x20b2307c1d9101d 0xfec2c4468983e6)) (q (w 0x164449843f987f2 0x20940f788008b23 0x163431f41ab8356 0x34c45138c9c8b1b) (w 0x1ace0168bb9170e 0xb412186f705c5 0x167e2cf891c8def 0x18fc300862f154d))) (q (q (w 0x124444e478d8c82 0x1e9e3008dc88f1f 0x361a307c1d50c1d 0x13a46bf47d58f9e) (w 0x216621089a2906f 0x219a344c6891261 0x2276703884703aa 0x22a6077811b02a1)) (q (w 0x383245dc1ed1089 0x34641d149598136 0x1a4434a895092c7 0x20440f2883292cf) (w 0x754429460f8c1e 0x274e34889289347 0x27ae40382430fe9 0x14fc2a084f10ee1)))) (q (q (q (w 0x14745e94771805a 0x90c691886c93ff 0x20cc0f487ec9403 0x1cce39987aa940b) (w 0x282e49981e110e1 0x28ae46381e110b5 0x281251ac02d1711 0x16cc27682e785ce)) (q (w 0x27fc5944a05839e 0x2c7c4844a4797a6 0x2956633858694a3 0x6d2397c02d0e5d) (w 0xb40dc41b5805a 0x14c601685308373 0x16a22d6c02d0b59 0xb40db45a9805a))) (q (q (w 0x6ee01681ba836f 0x15aa2b6c02d0ad9 0xb42b4456b805a 0x16ae01685aa8ad3) (w 0x14d22d3c02d0b4d 0xb429b4535805a 0x14ce01685328a6f 0x129a2b7c02d0add)) (q (w 0xb425444a7805a 0x129601684a48953 0x29ca255c02d0955 0xb43694a57805a) (w 0x25a601689688da7 0x2e4a527c02d149d 0xb43b54a59805a 0x29a60168b868ed7)))))) (q (q (q (q (q (w 0x2e12536c02d1705 0xb45d24a73805a 0x2a3e0168bc694ef 0x26024bec02d12f9) (w 0xb436f4981805a 0x1f8601687e08dbf 0x266a54bc02d1771 0xb4345499b805a)) (q (w 0x2b3e0168ba88d17 0x2f0a4f1c02d13c5 0xb460c4b03805a 0x225601688949617) (w 0x7a4e1c02d1385 0xb4639401f805a 0x261e0168986963f 0x1e4a541c02d1505))) (q (q (w 0xb44c64793805a 0x1d1e0168746931b 0x2d8a4bac02d12e9 0xb44c24b21805a) (w 0x2b760168adc930b 0x343a3efc02d0fbd 0xb46824b27805a 0x2cce0168bb69657)) (q (w 0x345a5a2c02d181d 0xb445c4b51805a 0x2576016895c9173 0x198a5aac02d1aed) (w 0xb45fc4663805a 0x14b6016852c96bb 0x366250dc02d1435 0xb401f4b5f805a)))) (q (q (q (w 0x2bce0168af2807f 0x182238fc02d0e3d 0xb46c84609805a 0x2dd60168dc696c7) (w 0x37b24f6c02d13d9 0xb46f24b83805a 0x2e1e0168dd6970b 0x2a7a5c4c02d1a0d)) (q (w 0xb46ef4a9f805a 0x2e960168dee9727 0x1aa250cc02d1431 0xb402b46a9805a) (w 0x26d601689b480af 0x266a016c02d1b1d 0x12345b34ba99b2e 0x123626d863f17ae))) (q (q (w 0x291a369c2430da5 0x1d8c29a4b679686 0x34845c8885a976f 0x2ee6348891a9723) (w 0x20c25dec69111a5 0x1a444a54bc38d22 0x2f463488944978f 0x1a4448580871019)) (q (w 0x2fc6348890a97ab 0x2f0a5f9c69110e5 0x4440818bbd0716 0x3016348894e97f3) (w 0x2d3e5a78adf0a75 0x100a508ca110a6d 0x258468e4c0f8f1e 0x1e3c2c54c19836a))))) (q (q (q (q (w 0x230c36989149873 0x35443fe46d390c6 0x313e04281b8989b 0x2952615cc2b0951) (w 0x156c39c4a558afe 0xd141c845578aae 0x319e4e585ac8ab7 0x6da639c3d3003d)) (q (w 0x2bde0af8af712ae 0x29aa63ec09d0975 0x17fc5b54c818256 0x16aa5b5c67b0cf2) (w 0x57c0db4c938982 0x32de07e86a4993b 0x33360018009026d 0x2992669c26505b9))) (q (q (w 0x364028801b04ca 0x6e40db82e105be 0x299619989970df2 0xa0a679c509174d) (w 0x94612885f90712 0xa0e60182cb1735 0x2c3a1c4cc6714fd 0x29941f44b9b8c5e)) (q (w 0x6d2532c72d07d6 0x35e07e814101ae 0x88c1b583af07c9 0x904143828d0d46) (w 0x1be417082df0476 0x1da40644c038e5a 0x34160a280f518cf 0x169a683c7691c1d)))) (q (q (q (w 0x1a4c2a6899b0efe 0x345e4cb86de9a1f 0x2746d04d1b8376 0x348e5138a969a3b) (w 0x16a26a8c28f1605 0x1d742994d638aba 0x297e52f84bc9aef 0x15ba6c0c4f91469)) (q (w 0x2a042834d8389f2 0x363e2db894c9503 0x2e3a6c8c76d0add 0x1ec5244b8f8b6e) (w 0xba46544a49880a 0x11c45a08621018a 0x259c5e88bbe85d3 0x10140818a3a9b2f))) (q (q (w 0x8245f984bb1786 0x136c4e28201018a 0x365c2ff8b4313a6 0x36664ed8bd112ce) (w 0x2fcc1058bf90f75 0x100c2928587138a 0x274c2028a3b0916 0x17fc5eb84511686)) (q (w 0x329c26d8bb91b2e 0x1eee4b389db17a2 0x2f0c08283d51779 0x101451d87bb0442) (w 0x2f5c5a1845113a6 0x276c26d8bd1194e 0x259c5dc8d970bfe 0xc3c6548a2e8f77)))))))) (q (q (q (q (q (q (q (w 0x2f4465385bb0162 0xf3441e4bf992ce 0x13bc5938cd5177a 0x1ec5fc8bf31953) (w 0x73c6cc87bb0976 0x11f42c38601138a 0x1dd44cb848b168e 0x136c5eb84510ad2)) (q (w 0x2d0c4e984f9194e 0x259c5dc8d970bfe 0x274a5fcc9db17a2 0x70c5f94ca99952) (w 0x27140e7807b1952 0x365c2ff8b430b0e 0x70e4ed8bd112ce 0x1d3c3dd80250195))) (q (q (w 0x18fc24c81c30976 0x15a43ba899717f2 0x274c2288b4709f2 0x17fc2c38b4317ae) (w 0x2f4426d8ca71b2e 0x70e5dc89db12ce 0x2fca24cc48b08f1 0x4140888bc303fe)) (q (w 0x1a44474474f93b6 0x2f446538c1a8f77 0x1f945e14b4792ce 0x28cc29b813f177a) (w 0x1b2c35887610332 0x1e4c51e87750ede 0x1a44526885304ce 0x4fe4b389d309f2)))) (q (q (q (w 0xbe416f8b170a6d 0x20345ea8bbd020a 0x7fc10083d51786 0x73c3488dd117e6) (w 0x329c5e3840b0b66 0x13e40e18bf117a2 0x265c4ed89671772 0x2ef43a785370eca)) (q (w 0x188400f8285079a 0x148c09f87bb15e2 0x73c24c8b470806 0x2f1c20585bb0b66) (w 0x70c5f88bd1194e 0x2ee44e984f915ea 0x141a0ccc9db12ce 0x37743dd813f0ca6))) (q (q (w 0x14dc228875f0f6e 0x13e40e7874f1476 0x168409f420193a6 0x8045de83cd0f76) (w 0x16cc0e78af50332 0x329c5e3840b0b76 0x2fc44b389db17a2 0x2f442cc8bb90386)) (q (w 0x161a09fc96713b6 0x276c5e8813f190a 0x2e3c602413f92ce 0x17fc5a189d309f2) (w 0x2fc45dc8ba30bd6 0x2f446538bc70386 0x4fe09f896713b6 0x148c2dd863517f5))))) (q (q (q (q (w 0x70c4b38ca71686 0x4fc5ac84e709c2 0x274a0ccc9db17a2 0x1e543a68adb1686) (w 0x2f1c20585b70baa 0x259c5e885eb0bea 0x12fc0e18bf11772 0x30144ed813f09ce)) (q (w 0x2f446f542018332 0x15a2270c9db027e 0x116456d87491472 0x2ee427089d309f2) (w 0x4fc25f81c317e2 0x2f1a270c199180a 0x804270840b17be 0x4fc27381990b72))) (q (q (w 0x70c5f88bb913b6 0x6661eb801e827f 0x136c5ac8ca713fd 0x276c09f8c8517a2) (w 0x147463c41c392ce 0x4fc4ed81c30b66 0x264434889dc8403 0x2f446428ca716ce)) (q (w 0x70c09f896713b6 0x32041c3806d09c3 0x2d3c5cc8bbf0c02 0x8041058ca716ce) (w 0x16cc28e853f0292 0x70c2c385230cf2 0x259c09f8c8517a2 0xc24677406d93b6)))) (q (q (q (w 0x8c469d801f00f2 0x1b45de83911692 0xda45cc82010416 0x14fc33c80fb0292) (w 0x16cc1ff851d0a46 0x18042f58bc70b0e 0x2d9c5a78405177e 0x4fc6428bd1194e)) (q (w 0x1b64ed81c312ce 0xe3454680b10415 0x2ca03cc0c50462 0xe4400682210606) (w 0x82a03cc0c500f2 0x8c418780b11486 0x31433c833d0692 0xe2c1ea820a8163))) (q (q (w 0x10c27080b100f2 0x100c24584b9018a 0x161c5a1806d1872 0x329c5b389910b66) (w 0x2f440e18bbf0c02 0x259c4ed813f190a 0x8c40a48cca8087 0x143c105830f0a7e)) (q (w 0x10c00480a90156 0x30e424584b9018a 0x2d9c300806d0806 0x161c6538b43177e) (w 0x4fc64281c30b66 0x10e4ed896717a2 0x19f2036ca790cf5 0xe9203cc60114f2)))))) (q (q (q (q (q (w 0x35ca058c2bd056a 0x13e429b413f83b2 0x7341eb80b48293 0x70e1e881b2816b) (w 0x8065f18bbb0ce9 0x1a6215ecb290a15 0x17fc32043498096 0xe463008bd8870f)) (q (w 0x1386395877f0b55 0x6da285c97d18ad 0x286c45e45998106 0x15aa2d0cd4511c6) (w 0x25f4391463589f2 0x1b2e021867d87ce 0x1d265c28c1911b5 0x14ca3a7c1ef1369))) (q (q (w 0x14da3afc5530206 0x75442047658ec6 0x1b8e3718a968f27 0x1e5610982170c21) (w 0x14da3ddc4f91715 0x6ee2b781bb0946 0x218a420c3cf003d 0x137c31f496787a2)) (q (w 0x19bc3cf8d4093a7 0x246c6748bff14e6 0x276e02188851222 0x210451dc2f912b9) (w 0x246c02181e90782 0x1ff448985871086 0x7844c24a3d89da 0x1a5c25f83d110c6)))) (q (q (q (w 0x10c53f88409487 0x218c62681b694f3 0x28401a80ce94ff 0x259e4b381b295b7) (w 0x10c4cd41b18362 0x6d458bc6af15e3 0x2d1e6b580d09653 0x33c0ce802702a1)) (q (w 0x1da25a4c03501a2 0x6d25a7c91301ea 0x3ec1f58b8592ae 0x67c0ac815106d2) (w 0x2f8401a815b0362 0x10c0d981c310c6 0x2e3e3b480d0833f 0xd448980f5033a))) (q (q (w 0x16525ccc2f317c2 0x5445a480fb097e 0x10c0cf82f31732 0x70c0ad88630362) (w 0x243c0d98be1006a 0x36b20cfc9131b46 0x244c6d14b498792 0x2ee6101819e9733)) (q (w 0x155432a8b150e71 0x1a9c2d485ab0ab2 0xf9c19882b7078a 0x1b3451387230ef2) (w 0x6e452c89690d9e 0xda41c780fb1232 0x2214488815902a2 0xe5446181b111da))))) (q (q (q (q (w 0x2040218261032a 0x2e3a58ac07b10c6 0x8940ab806b04ee 0x3bc07a89130276) (w 0x2e644878039162a 0x113c6ae4b8f8406 0x9dc13f876901a2 0x2e3c013802b02ae)) (q (w 0x80c4898b1501ea 0x9fe01c8b99121e 0x3422fcc5f90c81 0x294a272c07309ca) (w 0xd6c00b804b0662 0x265c38781b906b2 0xadc2d585950f06 0x1384529c3eb07ce))) (q (q (w 0x9dc07d80cf097e 0x24440ac815106d2 0x230c0d888ed110a 0x9845cc890f0406) (w 0x9fc43180430072 0x113a5a7cb4f162b 0x55c1128403005e 0x9dc13d806b00e6)) (q (w 0x3bc5a780cf0192 0x244c13f8b1501ea 0x9ee0e180390406 0x100a13fc3cf0101) (w 0xa74033848b1a0e 0x68c07a80ef138e 0x9ec5a4891300e2 0x2c56101819f0102)))) (q (q (q (w 0x142c1798a43019d 0x243c0d88c89143e 0x80c5cc88870086 0x290e58a808104f6) (w 0x14741a5814b01d9 0x290c01d84030a46 0x125c03589c7064a 0x2c5444380f30346)) (q (w 0x20413d8b491226 0x294a1a5c203033e 0x1e0c39683eb05ee 0x2544b444978b56) (w 0x33c25d82f311f6 0x24441b48497097e 0x230c0d888ed110a 0x3ec45581c310c6))) (q (q (w 0x322448c8693005e 0xd2c01a8071110e 0x80c13f819f0346 0x243c040827b1692) (w 0x1c44438c1d1732 0x20413d8b490346 0xd2c01a8203033e 0x221c0388d04819f)) (q (w 0x9ec48980cf01e6 0x1c463340cf8406 0x244c07a80f3110e 0xd406781510406) (w 0x33e101827b0696 0x1bf417f824313b5 0xd6c15b82630db6 0x246450f83eb07ce))))))) (q (q (q (q (q (w 0x221c1968c890086 0x1c8c0d180710176 0x1b34077896b0d56 0x6e45f0813b0da2) (w 0x221448880fb004e 0x80c46180b70362 0x9ec5a481c310c6 0x67e067807b0102)) (q (w 0x80c0d180bb02a1 0x33c040827b1692 0x12fc5a3419f833e 0xd2e0d8898485ff) (w 0xbfc060803b181d 0x221c03880430696 0x2ee40cf80f501e6 0x2e64487827b019e))) (q (q (w 0x8a2067c9130406 0x33c410419f81d6 0x19d42ad867a84f7 0xd2e3d2868a85ff) (w 0x35fa24bc31f06b9 0xdc413d455b89ba 0x6c4527850b1086 0xdc44b4427b9186)) (q (w 0x230c0d888211722 0x9b461946d190c6 0x1bf610286d68db7 0x199450f897d131d) (w 0x244e1a78d6c8f07 0x18e417985eb12dd 0x56c53f49698c7e 0xdcc6748a7a92df)))) (q (q (q (w 0x1a0a4c7c91b0362 0x263c48c8d2316a6 0x10c48d85bb0c46 0x2a346c9498f875a) (w 0x24645878d271ad6 0x290e1b9867c93b7 0x6c41d6898f13b6 0x25fa4c7c0430b76)) (q (w 0x2dbc06787fd09c2 0x22ac0d8890f12ea 0x230c1b9804304fe 0x1ff2067c84319d2) (w 0x13860d884ed136a 0x12fc2708cc9019d 0x246c13f88ab0362 0x33a446183730086))) (q (q (w 0x17e41798b44819f 0x33c4b4862f110e 0x16ec0d8837319d2 0x138646180430b72) (w 0x2041d583d112dd 0x210e13f88ab0362 0xa7c3098a8d161d 0x1f7432683111086)) (q (w 0x1ff453c87230d9a 0x263c2dc85b50362 0x364c04088c304fe 0x210e2dd84e11232) (w 0x35ac58786230fbd 0x10c48d85bb1086 0xda45a984e11232 0x16ec27089191b26))))) (q (q (q (q (w 0xf4462686d089c3 0x16ec2fa867b071a 0xbe427080430102 0x1b4613f88ab0ffa) (w 0x25fc32081ad0e4d 0x246450f8ce9019e 0x6c43fe830f0da2 0x10c13f88ab1186)) (q (w 0x6b62708231045a 0x1b4602185eb0f05 0x1b4432082f304f5 0x246c48c8ce9019e) (w 0x2f8a067c1ad0086 0x6b62fa867b068a 0x33e2dd84e1019e 0x28f2270c985121d))) (q (q (w 0x6c404084e109ce 0x370416f44e1897e 0x1b46674878289cf 0x3ec41080350065) (w 0x271c1ab835d06e2 0x1ff43d080d3063e 0x24c04382f705ea 0xb742eb807b011a)) (q (w 0x1bdc215825b065a 0x17d42ff88870486 0x1b4448c8601147e 0x1c3c37c88c30bd6) (w 0x23ec345898b0dbe 0x139a019c27f1156 0xcc32082f304f6 0x20414282a5053e)))) (q (q (q (w 0x22ac36f86f91236 0xce27088fb04fe 0x1a1c32283db06ad 0x1c3c4be87cf0fbe) (w 0x370450d425b8dbe 0x90c2eb825b04f6 0x17ac3688919147e 0x22ac345898b1186)) (q (w 0x259a12dc91b04fe 0x9ec3fe808714ca 0x96c043c64105e6 0x6c447688851222) (w 0x9fc45586df1236 0x186431184e111f6 0x2462019c0cf0066 0x17ac3688db9147e))) (q (q (w 0x1a2c4c588ab1186 0x1b7c48d808704fe 0x244447d8033122e 0x22ac0d888ed110a) (w 0x1e2019c4e104fe 0x2464187822d067a 0x230c0d88b4504f6 0xbcc31c82cb04fe)) (w 0xffc48d84e10c82 0x1e630384e1179e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,1425454),(22,4722776342873476685846),(25,963883582169808982),(27,7416311777694326096007),(30,64080743203954847624011921),(31,576493741612023834),(33,129),(36,74960263707529947862417439),(42,13208413748962376736809),(43,74961887142613322904313953),(44,69823804979453883109982342),(49,8486466158036507517062),(50,114363102224523),(54,136904768618665),(60,8560253120585638174806),(64,117660227911766),(88,1414190210337841178),(90,510079659085119510680716787846),(103,124808932540502),(106,309514329630138465305336471574),(107,708186330525489717430808944659),(113,64078972100324597892792456),(120,64383048328715367900954771),(124,85772108693537),(138,118477903405421912725274630),(143,6752197464743073595422),(150,136904701657254),(159,10551929466763308425241),(164,1540281106178818070),(167,55616380669045303061651592),(183,122407096840672632358789126),(185,1338782645162543749576811622776838),(187,1825580289944514897476308764278790),(198,1058470171944542378),(204,1302574),(207,950359037580492934),(213,123155504037921),(214,16711999669),(216,14362001441),(217,14362820694),(218,1288047087694594070),(219,1288047087694594062),(220,1288047087694561294),(221,57496048109911269118111202800784588822),(222,11585118260682304167978),(225,14362599510),(226,85222285762590),(228,11437508292489815449622),(233,1008893188419747873),(243,8412701699742960402574),(245,1026944423991443613),(248,2089335797133173826439968242941962),(256,1121530462063968462),(268,91819019944070),(269,94018043199622),(270,134702658117778),(271,124804368777350),(272,123708950962329),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,194620672491619),(292,856684733688636761329962795014),(293,10847144907794660253719),(294,10847144912192706764806),(296,8523220017553987543185),(297,1044962122311065775),(298,1040455772629491847),(300,1040445876622377142),(302,1035923583082487942),(303,1035927981128999046),(307,981870488995717147),(312,9187532518028922503342),(314,8523413684433464967302),(317,64684246617317814225780784),(319,117659959418966),(321,136904701509805),(329,13355924648406880313355),(330,247605539200129040543652315146),(331,10994736874783114616842),(332,10994736881380184383498),(333,2028404384168196360188290884845583),(336,1058470170803527855),(339,837765199746654346),(340,8043496572600890507354),(341,1053944578930204810),(348,25942769221037435847080815516898551768567796441114),(350,8486484175187554713800),(352,128107534688406),(353,851282595832750218),(370,14429577351),(371,86871888756769),(372,581900130853547722569569075361),(373,70730204155700337332338718),(374,100067437764751),(383,1121523862779265176),(393,123708950970513),(397,117570471193471488694116358),(401,11289668611578937106450),(403,102266796671155),(404,100067639189650),(405,102266662445202),(410,6715331001493094449206),(415,4442380081194382339079256369610906),(420,117570471080877648846643206),(421,2973824),(431,136904701657262),(433,1558295504352665631),(434,118210789040295),(438,123617129618052973334986786),(449,2434136757675242939008448914014232),(451,136903157948592),(452,316941969755170280864213106705),(456,16711491737),(467,94904624852840169098043423),(482,2515266397298923014271456770277404),(507,14499591248083033849922),(508,15034171593),(512,9187532507582354284748),(515,16617195862012337906097615151594356742),(516,4722830403664949731407),(521,12027664488512367419398),(522,12027736546106405347334),(523,12027736550504451858438),(526,113812943519879),(534,8523413693231168536719),(537,3813882063805303186184610490907454391804248095),(546,648586521364127759),(548,8523364150886153109687),(550,1049431081818857606),(554,1062978720112394410),(555,1049465170840576134),(559,12175256455500821782538),(560,262473514573395310948597170186),(561,12175328519691929477130),(565,129207314784426),(573,9187523510829667696793),(579,112443752373287389384572978),(582,579425459922202545380038082736),(583,62871706699349633019265160),(585,128658431148204),(587,1396146123604934675),(588,119860593516682),(594,1504246261309063238),(595,1504246261309063182),(596,1504246261309030414),(597,1504245711217672206),(598,8670987639222433071242),(601,1008919576832491553),(613,247617025176164644919093821506),(619,136905037045961),(624,963885231437250646),(625,8412728725739240865937),(626,7563957791726800871560),(631,10551929453568162258958),(633,2028456387020017684960776139390982),(634,1058473470882119885),(640,12470404365078758055954),(643,13651113082135461191735),(645,70372502667296),(652,120410415964299),(653,10884029392041627942946),(656,7859263322892843270280),(662,38689205305893832049819679),(664,1540279456911474758),(665,1540279456911474710),(666,1540279456911376406),(667,1540278906820018198),(670,968389382095683719),(683,123314123386405014953541657),(685,123708950913169),(688,2434136767347830231678982132613144),(692,190221619183690),(693,190221619183642),(694,190221619118106),(695,1558295504352788506),(697,129206508986507),(698,15705137307),(699,1053965468711075873),(702,981863890114265121),(707,125359426699421),(710,11806979171043770851360),(711,563013731606028348),(712,1053965467771551777),(713,12987052816778052313120),(714,38689205256323997699883030),(715,15237947467412143800407),(716,10551749296938616569873),(717,9150598484837520367673),(718,118211392823431),(719,1008926173902356513),(720,6125867125761287662362824324538382),(723,1585337444088873040),(724,1585337444088872992),(725,1585337444088807456),(726,12987084341976047943712),(727,1666395640378646583),(732,1917155),(733,1884387),(734,120410953310358),(742,2040037),(751,128106460790951),(752,15235342503),(753,127008023109782),(754,981871590655082529),(756,8671005660219421343883),(760,1621353597059530792),(761,1621361843598065704),(764,127007553093801),(766,136904701190297),(769,1026937277166207174),(770,9150639029328392061096),(772,53330273763357),(775,86871888822305),(783,1062978719843696715),(788,1639370194860736556),(789,1639378441399271468),(792,1058460275534192779),(793,15906717868),(794,190221619224602),(798,1062977069301235857),(807,11031603344631304355874),(815,203426094538802),(817,576487143736950822),(819,569517102945257196904988704902),(827,136904768422005),(830,70372771168288),(831,11806479189566281744401),(836,1053965468308422689),(837,3473536),(844,14351864145614343323654),(845,8486466158039661658246),(846,14499438098204019736582),(847,14647012050793696149510),(848,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,38690238458675448110350368),(853,3449143),(854,6369444156507045711141828766867503),(855,3514655),(856,3547451),(857,38690238458675446231072799),(860,3481873),(861,6789217058629136621718),(862,3514649),(863,3186971),(864,85771571437601),(866,3318043),(867,3416349),(868,3514653),(869,4026990624),(870,3383583),(872,7896026189056734724182),(873,38219645765129442846264554911344803854),(874,1117015865104793657),(875,125359426371741),(876,14499591230488700059682),(877,259998239548003133278443110434),(878,14794739135668052885538),(879,3539072),(880,3187043),(881,70376529477682),(882,1121521666641961136),(885,3186987),(888,38687840053155602192662542),(889,136903225057464),(890,8265127720761850642528),(891,4722830383870988599310),(892,3547439),(893,247603725700719154157431570448),(894,125359426347161),(895,3186995),(897,3350835),(898,113808983597131),(900,968361341193633816),(901,1040455773166624934),(903,3547447),(904,614054529363309102598229131288),(905,124808462950539),(906,3416379),(907,1026944420837302417),(908,8486515704233438339277),(910,1711498159119638588),(911,4722636724687891251217),(912,711649014735487006),(918,3547457),(919,38690090862204860297052192),(920,136904701304985),(921,2990435),(922,14647165200672710262850),(923,14942313105852063088706),(924,15052993570294320398402),(925,3285329),(928,1612398074985767010),(930,3318091),(931,70376529608786),(932,86446239720617418101612566),(933,3481935),(934,3514703),(935,576491541783322641),(937,3318099),(938,3187027),(939,117570471175457090184601610),(940,1035908187906162790),(942,3383639),(943,12618117929806504124441),(944,3449175),(945,3514711),(946,1932092074401251350),(948,125358554357905),(949,38690238400125354017112124),(950,2842911),(952,7932775541672294039566),(953,3514715),(955,5756041752418271895585),(959,3514721),(960,1116972981198831736),(962,1053922586415644778),(963,1441220604195176496),(966,75264303177572999966736414),(967,1679536),(968,3449191),(969,927827290380050463),(970,199018785882147),(971,1396182408629755942),(976,29922832695026112912244742),(977,3416427),(978,3481963),(979,9187528007279382462554),(982,1819514179955556396),(984,10551929453568162258970),(985,3357640720225304567830),(986,1116992773615460380),(987,3416435),(988,3449203),(989,576519582283128911),(992,129757607059595),(994,1950160347168391206),(995,1040449725315235974),(996,1876176),(997,563003285842886688),(998,4722762847470307696671),(1000,125904685375521),(1001,71032804604059206840533146),(1002,1855551773738803260),(1003,113813011112134),(1004,7637672709877644050571),(1005,1058459725644046478),(1006,3383667),(1007,70377133736044),(1008,3440768),(1009,316940156329556390618482655263),(1010,136905573720217),(1011,118210788909194),(1016,34712057819310757776668448972351383951220725375010),(1017,128658431410379),(1034,684627416971264024),(1051,123708548259985),(1052,120410953310406),(1056,1531950),(1067,69823399119559065517736070),(1068,118210990121095),(1082,1058460275534569670),(1083,125358554357967),(1085,819735405792378934),(1087,837749804301860922),(1089,927821796849270862),(1091,963869287847886934),(1093,981864992377716826),(1095,1666395640982986802),(1096,16616688732437931716369072554770653190),(1098,940939013525417482114432458781),(1100,11806492700365767835677),(1102,123155906789409),(1104,98967590600828),(1106,119861197562054),(1108,7932820613957418115208),(1110,68917073739273562312286415),(1111,14363025554),(1112,9187532516378715742412),(1113,118211392749703),(1114,136351656902713),(1115,74960116147105199498666038),(1116,4722848401019082522671),(1117,981870487184031777),(1132,8265105217604838694970),(1161,7302553858654304744000000899833896),(1180,1035926881885814886),(1193,196819561537603),(1194,113813011112078),(1195,2629919),(1196,433326771706860244160326934561),(1197,1040449725315760270),(1198,70372771102752),(1199,1292603465826435104),(1200,10551947470165694996502),(1201,94906506713487256108621874),(1202,118211393175753),(1204,71334297779325065023127584),(1205,3449209),(1206,3088705),(1208,8264979067335235330075),(1209,118211393020039),(1211,8486484160886587252763),(1212,2028404386284037923462673126735878),(1213,1666400588180938805),(1214,3383424),(1215,11806461172968749006865),(1216,576527280542253112),(1217,2454431560583041301546289728946210),(1218,70375254392864),(1219,576514084523606048),(1220,3383611),(1221,3481959),(1222,576519583088295974),(1224,118211460325511),(1225,1026937277300465809),(1226,8412670174545636294795),(1227,3547423),(1228,11142297321521979711530),(1229,3506304),(1230,129207784562893),(1231,114363101986887),(1232,792347517355773034457127649312),(1233,85770228736031),(1234,136905037054153),(1235,1121498574146134162),(1236,986405980031377547),(1237,963870386017198219),(1238,262473514573408822846990909467),(1239,747786512751789650465547075598),(1240,123155906691105),(1241,1396182408629731366),(1242,576491541783379985),(1243,118211527385238),(1244,129207784546474),(1245,136903493353653),(1246,2629947),(1247,37782510797050629058805791),(1248,108202661326189092844003375),(1249,37782916796570231252451357),(1250,15101190304),(1252,986405979695562898),(1253,2892097),(1254,15101141152),(1255,176480005857340),(1256,563016477096280093),(1257,129756265054353),(1258,3383643),(1259,2842939),(1260,2580767),(1262,80273610948732),(1263,1008886590141939808),(1264,6862904954082770862138),(1265,38690090862199362336251929),(1266,792729752825872427),(1267,1040449725382910154),(1268,2170465435547780508135207559380998),(1269,8486322008206566809616),(1270,576493741612130330),(1271,3481903),(1272,8486511180284925698087),(1273,67705712620638843091812430),(1274,128656753631374),(1275,8486488679886492393677),(1276,1121523315976626383),(1277,711647911263723535),(1278,1026944424327389391),(1279,1035946126091075784),(1280,69519064483545852848431127),(1281,927828394320977935),(1282,123705662603297),(1283,4722722293080878473238),(1284,3383607),(1285,1117015863494377505),(1286,2629943),(1287,12617969311018801094687),(1288,1292580927314640918),(1289,26599578080272879938953242),(1290,3088727),(1291,2547999),(1292,126035239624321693385449554),(1293,4722830383871055749134),(1294,7600896314770914394139),(1296,1396148323769171990),(1297,9150593984536427307062),(1298,316941969755201819257287737366),(1299,3416445),(1300,14315123807345938333762),(1301,1008906382692761633),(1302,8264843959344266731547),(1303,129207784284330),(1304,120410952876179),(1305,1414163272303042586),(1306,70374851756058),(1307,38687840053155601924227086),(1308,3416411),(1309,576493740806635537),(1312,1117015863494451230),(1313,576527276783886368),(1314,62871780463815627174445190),(1315,1035947775492735176),(1316,60149335690997480485543961),(1317,1035947767908458579),(1318,10469482555),(1319,68722698223645),(1320,136353267228750),(1322,1040456873349406877),(1323,576478346570022926),(1324,16926990841650492131688462),(1325,26296202859679909463449614),(1326,67707778714526292569571424),(1327,8634058125027579117706),(1328,1053929181136314398),(1329,1053965465020031072),(1330,71947061667895795938931637699494535182),(1331,67133518578305132504567109716080394274),(1332,70375254458400),(1333,118211795402899),(1334,37781108803954884980383758),(1335,1008923972597653593),(1336,118211795427475),(1337,68727597629496),(1338,16711983288),(1339,10551803340134145040406),(1342,777501306705948902544131424303),(1344,35062206468091818094813210),(1345,68723436568618),(1346,6494024117452704669832),(1347,1053944029442834601),(1348,136351858475181),(1349,208915598876732),(1350,833263249520951440),(1351,576491542320398358),(1352,563013729122713632),(1353,837768498281513018),(1354,8486484158686758821927),(1355,3408000),(1356,3039543),(1357,8043748777478558138458),(1358,7674750867052342616200),(1359,576527279736946744),(1360,86441553801713007995387935),(1361,113812742193233),(1362,130307833036972),(1363,810742502202261534),(1364,8523328107792261324935),(1365,16624574905800796888285198),(1366,69521278376644494559953030),(1367,136903426154641),(1368,2028404384168011861222355525255174),(1369,2028466290842674116885172300431366),(1370,122406174417886809864421391),(1371,6862832853051513225232),(1372,136350046003230),(1373,981868288160776225),(1374,11142315338119445266446),(1375,1117021357562339383),(1376,1630414672786972770),(1377,1067478468093370536),(1378,936862532081139847),(1379,11142099159290017587238),(1380,986402681496584331),(1381,113812742217870),(1382,1396148323836420118),(1383,522471438952317002),(1384,136349642858551),(1385,9187527987488173162550),(1386,9150639005139001606187),(1387,127008761258150),(1388,1044960472976752816),(1389,62870636662092568835793031),(1390,827014676003959742973000204302),(1391,125358487199944),(1392,1414162722278686746),(1393,12212194965348715659298),(1394,1013429777154179228),(1395,13208332681418425950255),(1396,174242186203510610874964936510403669934112),(1397,129207784136843),(1398,129207784038539),(1399,1035927977034801206),(1400,428),(1401,188022327369750),(1402,14631379100),(1403,316930483483928229463072055310),(1404,129207784300717),(1405,1396148323836420134),(1406,1666385743700254775),(1407,932325396946477086),(1408,810745250310135838),(1409,576493191252230170),(1410,1008921229388414992),(1411,7416311777694326096017),(1412,1378133375638200343),(1413,576478346570055702),(1414,128658364440777),(1415,136905037242544),(1416,231453774987314),(1417,8486430102296889712670),(1419,287),(1420,38689574294818503111663663),(1421,3121495),(1422,1338782651207984607975840436797446),(1423,68723436552224),(1424,53330005327897),(1425,1558298803491651610),(1426,1058466323049865370),(1427,86446239585456102966550542),(1428,17594266632214),(1429,8389599292),(1430,13355929156955920621615),(1431,927840490828922958),(1432,114363102093451),(1433,576493741612089370),(1434,936862535503962271),(1435,108206941466276127396651106),(1436,8265082711149895884847),(1437,9150648036531136757960),(1438,38690238400108310043164704),(1439,579421832554398342737652990090),(1440,1058466322915647630),(1441,125359426855112),(1442,66524144861216),(1445,14631461010),(1446,1914056233065988110),(1448,544988887132012576),(1449,16711999605),(1450,576519583088328746),(1451,14430150806),(1452,125359426797777),(1453,16712007892),(1454,74960116142588953004081182),(1455,4722803382066446860314),(1456,15101173920),(1457,4612095878432226017311),(1458,11806492734449621663761),(1459,8486529218330922434760),(1460,8486430115490425069607),(1461,1121521665702461624),(1462,9150422813659485626426),(1464,1117015863091470423),(1465,1058466322915647686),(1466,576514084456103961),(1467,716156463526002742),(1468,6715263390866586460175),(1469,6715398548333900587023),(1470,120410617782426),(1471,10551929440923711389721),(1472,1121523314701295751),(1473,65892213129641477445771278),(1474,1445673074652561430),(1475,708167595791243854139286085654),(1476,86441406101644783734988825),(1477,576519582283087951),(1478,563003285842837578),(1480,963870386419859479),(1481,5801308950768048777592174132060182),(1482,1441220603993653277),(1483,109412682498185),(1485,1121525515335106733),(1486,1117015867252736089),(1487,113650833896797565387800601),(1488,12765628834200219279389),(1489,128658431574224),(1490,188030850195478),(1491,1040449725517127830),(1492,4722776328030002585614),(1493,900821639964467334),(1494,1053910488633172043),(1495,27506309415020548453507086),(1496,61057026490673648194666635),(1497,1058448728380383377),(1498,1040455772629557383),(1499,1932092624492609558),(1501,1049465171444646094),(1503,16712007908),(1504,1044962121035997319),(1506,8634085150470546735193),(1508,14430126215),(1509,114363102478471),(1510,134704805863570),(1513,1035946125889749192),(1515,8486466158589753508040),(1517,8296213655892576140887563882840074),(1518,11806492736649853075488),(1521,16712106215),(1522,936862535235461255),(1523,819754099772031030),(1524,11806492698165737947153),(1525,1558295503815794719),(1526,14430126103),(1527,891425031574011810672575840326),(1530,1067478470241165512),(1531,11437373169657520209951),(1534,1540281106246066198),(1535,15089999657227509891106),(1536,127008023134415),(1537,589390329183402363656569190938310137233422),(1539,10551893412126692425745),(1540,8670902071378999722038),(1541,1013424825727049743),(1542,136904902574249),(1544,127008022642823),(1545,134705476894920),(1546,12281397278),(1547,14020462315118885568561),(1551,14020102025496609914931),(1552,1612416766616059942),(1553,4464521941234638626841),(1554,5903674262249538740366),(1555,129207783759947),(1556,1540281106246066246),(1557,12323393359143632035854),(1558,203426094669906),(1559,297137347420983308888509530152),(1560,63140926257732843958019143356415279170),(1562,119861197529289),(1563,2068998919981883390543564107759622),(1564,119860995948700),(1565,9187519004480456212680),(1566,927825091356794911),(1567,16711614581),(1568,16711065657),(1569,1558295504352436253),(1570,14429085719),(1571,981870484633411611),(1572,118210990096519),(1573,13651072556336153288754),(1574,7895918111459421577231),(1575,10551893412126692392977),(1576,931039717589282765552942252104),(1577,13208990287230585585702),(1578,118211594150041),(1580,37480722140563735033741346),(1581,7600878300365559554063),(1582,136905104203985),(1583,1441205211099496473),(1584,1026944424327372960),(1585,1116992771535577142),(1586,119861197570246),(1587,68916593858176780311036040),(1588,123615100291544634567647238),(1589,117269494108169190139822114),(1590,1441220608355901472),(1591,32947139636544433371283490),(1592,127008761372873),(1593,1499182),(1594,1711543788650274848),(1595,14315123789751940145186),(1597,122407096840658888262115334),(1598,936862535235281035),(1599,118210788843673),(1600,118211795673235),(1601,127008022667399),(1602,2040009),(1603,1044962121573015718),(1605,6678437513345541177480),(1606,129207784661197),(1607,2007229),(1608,14429634631),(1609,12987084341975443939360),(1610,13318999609771288756258),(1611,127558450012336),(1612,6752269527285920612497),(1613,11806492700365566509081),(1614,10551803340134145040398),(1615,119861197545673),(1616,8707921672962785788105),(1617,14905419600110645796898),(1618,1441220604195110944),(1619,16711999716),(1621,125359024046237),(1622,10551947470165694996494),(1623,932356186829086859),(1624,114859759901063630058643488),(1625,2150183021712667094620374800023562),(1626,127008022716551),(1627,1012654900665982928595003195398),(1628,936862535235526815),(1629,15100805265),(1630,9187519004478308466856),(1631,71032730812578762820239498),(1632,7637731257222756966542),(1633,1540278906014392339),(1634,28723388447),(1635,11585037196439035723823),(1638,963857191877664907),(1639,1612347497450889254),(1640,62871485144761566481203340),(1641,11142090152090762821673),(1643,8670996655768945770638),(1644,8707921672960638042284),(1645,108202698242195238399959087),(1646,584378731421040985658298343599),(1647,981899631557959818),(1648,1876144),(1649,968388282986668167),(1650,932341339932188702),(1651,1116991675178483832),(1653,13355924648408021327914),(1654,128103306305670),(1656,1666395640378908759),(1657,8523382168583599734931),(1658,124806650757288),(1659,1026919682631073959),(1660,16443400372),(1661,247606446115881703097323814922),(1662,1012654900665982928595003260938),(1663,1819518574713471015),(1664,7932924197298468274200),(1665,229255959822386),(1668,71032878391039350506381512),(1669,15101198369),(1670,87421375332376),(1671,66526963753040),(1672,963853886832238615),(1673,8633913996085943459883),(1674,9150593969141250998304),(1675,2351232),(1676,711654509138894875),(1677,576477796478664718),(1678,62871780292669494613074056),(1679,7896044219949998620695),(1680,963870386016215063),(1681,3121280),(1682,810742502202146832),(1684,9150620988537844391975),(1685,127557241798801),(1686,11437373169657520111647),(1687,3367548648892260790728930442054176270729756678),(1688,53330340937759),(1689,11437247068317056942099),(1690,71032804635591001771688075),(1691,56825306493165181198278795),(1692,711652309847171095),(1694,8265069139324829949967),(1695,1896047882407297046),(1697,1558295504687980573),(1699,1035914785915191329),(1700,12322888959833724805134),(1701,123709018071193),(1702,1441240399833686064),(1703,208915598770236),(1704,4722848400468722704410),(1705,747805852612901954708832616486),(1706,136903090577553),(1707,114363102445583),(1708,1040445877024596103),(1709,1914089222441812010),(1711,1058469622188728455),(1712,539769060099315557196938428422),(1713,12987084355170791063577),(1714,8744815151213861757070),(1715,108807751456825608640258088),(1716,1612416773058781222),(1718,108816532174561988472799270),(1719,10551974491763392094230),(1720,1639378441399263276),(1721,86441406191725022686732313),(1722,16712007737),(1723,1860035030454779926),(1724,123323642009937538569273382),(1725,59485386955573298366970991795922845730),(1726,14462706763836066160646),(1728,70374851797018),(1729,1558295504688332826),(1730,86441553765684210439553055),(1731,1711436585662947388),(1732,792356585258722914493660520480),(1733,10994736881380184383515),(1734,936862535571259531),(1735,1117021358502240355),(1736,1292583126337929242),(1737,16711999672),(1738,8043744286519219970071),(1741,8707655931444491026493),(1742,6863008500583537827867),(1743,55617266144289887205113992),(1745,1026944420635943057),(1746,1058460275534078091),(1747,13872496536165609562167),(1748,959354691829022856),(1749,13208332681419566997542),(1751,1117005969499996217),(1752,9150404814659709632569),(1753,810742502202245148),(1754,7859141725703172726934),(1755,13651032017342168522807),(1756,13208350699117684908079),(1757,7600896314764337471503),(1758,86446239720618523787264014),(1759,9150548933144977547322),(1761,6862891436128740794384),(1762,86871619936289),(1766,5801279234161443803774831741747232),(1767,963853891463290969),(1769,71032730817082911062605962),(1770,981886981669904411),(1772,1053944575707963435),(1773,1103508916930273487),(1776,8043618171433854951451),(1777,1035937327380496551),(1779,7896044216647773003834),(1781,125359426855121),(1784,8486484144393913065499),(1785,11584825526706189361181),(1786,11585118260681968443421),(1787,9150593984536695742522),(1788,981871590654828571),(1789,120410953146515),(1790,837753100084658209),(1791,208915598876731),(1792,8671005660219421368459),(1794,56825306493165181198278796),(1795,86871888371745),(1797,1035914782559707169),(1798,5829828728713110102049),(1801,24830951459),(1806,8486488680436583743688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec62683530da5 0x208437581c31aa6 0xef41b8836f0d42 0x2574285827b077e) (w 0x230c0d888851222 0x190417988ab072a 0x1be448d80cf0102 0x9fc27080790dbe)) (q (w 0x1e45a2891880f3 0x190417988c30362 0x17ac368407989c2 0x21e03c85f51232) (w 0x245c6dc87910fc1 0x230c6ab8a1a819f 0x29425d41c39156 0x1bdc6c581b6845b))) (q (q (w 0x31ec08381b484b7 0x218c12d808f156a 0x328c63b86eb045a 0x1ff43178887065a) (w 0xbcc17c82f50c7e 0x1b4448c86010386 0x6c447688851222 0x265c3038081072a)) (q (w 0x17642028b73121a 0x1b7c019868b1316 0x90c03c85eb019e 0x138404389151186) (w 0xce021827f1156 0x13e403cc4590add 0x20646288c1119e 0x283c56686690a0d)))) (q (q (q (w 0x1d843ba870f0222 0x21e27c876f0f72 0x2682067cd230d0d 0xa1422a41c38086) (w 0x541458ab084b7 0x2c2c0db83a5009a 0x2a5c38a899b0d5e 0x15142a5873884f7)) (q (w 0x1c8c3e18b9e84ff 0xcf6021895c8597 0x96a215c1e90766 0x2edc4cd425b88a2) (w 0xadc19c8ab088f7 0x35c0a0826b0026 0x4e0dc814307d6 0x1f7a067c3b5019d))) (q (q (w 0x53402040d78caa 0x12ec13980bf0042 0x16cc33d844f0bce 0x2262010c5fb0836) (w 0x4c1f3404183aa 0x2fe0218a968027 0x21920a0c34b0c21 0x50e61485351b2a)) (q (w 0x142a0a6c37311cd 0x17940e1426b8086 0x75442841c391b6 0xce61d68b2a84e7) (w 0x2c0a1a5c2cd0c65 0x27646fa444f863a 0x2b345068bdc89c3 0xb1430a82aa89cf))))) (q (q (q (q (w 0x12ec2ef82f100ca 0x29c69589d30972 0xaae26f83d30612 0xdbc1d88891036d) (w 0x25744cb810d06d6 0x10c36f8a570a16 0xe8c1d786a0858b 0x31aa283c1af0eae)) (q (w 0x141c5858a8f0636 0x10c36f86b112f2 0x11d415186208a0f 0x22c04885068547) (w 0xfac16283b106de 0x10c4be872307d2 0xd5c1cb83e6858b 0x17ee021826304d2))) (q (q (w 0x123a30ac4711a69 0x80c583448f8912 0x19160bf81a28c67 0xd6a368c0950955) (w 0x284427746d386e2 0x764433476f8222 0x24ba3bacdc5104a 0x281c47f478394c6)) (q (w 0x153c3f447df90ce 0x52620581488ffb 0x2fa421c88f1249 0x2f3433c48859a06) (w 0x11be237861c910f 0x256a3e8c7d11259 0x219a389c70b0e26 0x2984442488f9616)))) (q (q (q (w 0x3274439488590da 0x32b2455c8e910a6 0x2ad452b48c39a2e 0x24361b48d9291f7) (w 0xf4c11188fb003d 0x85448688d1127e 0x40c579832f04d2 0xf8e1f183710702)) (q (w 0x7c1e98d9311a1 0xe041b883e305ea 0xc03143e386d2 0x12f424484ba80c7) (w 0x13862708a768913 0x97612e8de317c9 0xe8c1b186471b0d 0x1b3c38a8a39144e))) (q (q (w 0x218247dccad02da 0x15342d4490f987a 0x245e3008640922b 0x291248cc5cb1585) (w 0xffc27a491b98fa 0x47e091811e89eb 0x28ba010c4d50041 0xff43724967853e)) (q (w 0x7460e88b8887fb 0x942372c69117b9 0x1a3c2d44251861a 0x15e349805692df) (w 0x2e8a4bac69516c9 0x1f2459d498f8f92 0x271e2e68bbe9343 0x1cba4ecc1a51725)))))) (q (q (q (q (q (w 0xfec4ff472f8d26 0x27fe1098cb293b7 0x1b6a506c1d515ed 0x1a4427346db8b82) (w 0x246e001891a89cf 0x1aa20edc1db16e9 0xfec01e46a98d1a 0x50e2948142807b)) (q (w 0x1aca279c3f109e5 0x1a544b446b38d2e 0x1fc61ed87f08d2b 0xfa2347c68f0b55) (w 0x1b3439189698086 0x199402b4a1f8372 0x35e34680d680af 0xf2067c691019d))) (q (q (w 0x257c0db403d89d6 0x13ba4afc08305f2 0x216a51ec1770096 0xbd436d4a3f86e6) (w 0x108c00187e6948b 0x12e23f3c0590e16 0x211a529c95517ea 0x11144394a6382c6)) (q (w 0x29e66fe88dc888b 0x219c5208d6310e1 0x15ac3b681b69483 0x208c08088c48ad7) (w 0x206c1c088e68edb 0x29fe1bb898094f7 0x218447e816d11ad 0x1e60b680789563)))) (q (q (q (w 0x2b0e5938de1036d 0x2612579cbad1251 0x21c257bc1df098a 0x53445e4b07947e) (w 0x2c5668c803e829b 0x1b9259dc6af036d 0x46c0a74b4786e6 0x2d3e4c288669693)) (q (w 0x3b25b2cd3d10cd 0xf0447440ed8236 0x14c2526ca4d107a 0xed459e4b6f8816) (w 0x11862408460967b 0x3340658203172d 0x2f8c0108c1296eb 0x26c227ac5f509ea))) (q (q (w 0x1f2437e4b8987aa 0xb0e161861c8f93 0x1b0442381e91001 0x245e18389168d83) (w 0x2e3e01a81fd02a1 0x1a1c63a82bb0d41 0xfa61f483e704d2 0x1444ffc2af13fd)) (q (w 0x21c25c9c3a30742 0x34025cbc8110702 0x10f415c4b998262 0x21dc6c689648573) (w 0x20dc5a14b9f8832 0x191607786449747 0x2caa5d6ca27017d 0xc4c1734bb78782))))) (q (q (q (q (w 0x329c59588709773 0x278a5dec86b10e6 0xf045de49e389f2 0x21ac2c3883310e6) (w 0x2efe4e28b66977b 0x28e43438c270ad1 0x25f454b82eb0f9e 0x2efc4e2886309f2)) (q (w 0x2ef42dd8b4310ca 0x161c41983c10086 0x305a175c86b10e6 0xf044be8a4f0f9e) (w 0x21ac2c3883310e6 0xbac2d881cf0086 0x55c1a1815085d7 0x58468c883c8687))) (q (q (w 0xb2a2d8cc4711b6 0xa3c01f46878aa6 0x2efe0748510977b 0x20425e1cd9d1189) (w 0x279a2a9c8710aa6 0x202a42bc99110ae 0x1a825e3c93303ea 0xdac1b78c77158e)) (q (w 0xa3404686f6958f 0x2f3e0858d32979b 0x121624084850c15 0x99613782650bad) (w 0xe1e2018877070d 0x2f464178ad118bd 0x198c391834f0f0d 0xed4147897d1172)))) (q (q (q (w 0x2a0c1a7866297ab 0x2f664be87230f0e 0x2f7640781ed1049 0x2f740f981e5108d) (w 0x23942db88e297bf 0x2bbe57788ce97c3 0x26625f2c54d130d 0x10c36f4bf1851e)) (q (w 0x2fd63cf85f297e7 0xa625fcc74d0955 0xa042264bfb8dde 0x1fa440286fc8503) (w 0xd8a226c1d903ba 0x732043c4f9010e 0xb2602c09f023a 0x17ac3a04c0f8206))) (q (q (w 0x304e0b6856e8e83 0x305e17c808314c9 0x30664a583c11099 0x16fc48f8cf11221) (w 0x76443849118b8a 0x305c36f4c1b905e 0xd9c00289a6983b 0x269e1e6838b0246)) (q (w 0x1bcc33c85270805 0x17340aac1550a4f 0xe2c091825d0912 0x93c12b802907a6) (w 0x95e4d380230062 0x101429a81031829 0xc6c5bf46f38976 0x21cc41888f918ee))))))) (q (q (q (q (q (q (w 0x1b941d78943113e 0x295c0448012934f 0x23746f38d1f10ba 0x237c40d88d510fa) (w 0x142c4d386df0e5a 0x6cc00883690cfa 0x2bc435786bd04ae 0x1b7c39683d3003e)) (q (w 0x14ca009c3cd0086 0x1d8c37946bd8ec6 0x10c4c38cc5097e 0x347c42e81b900f6) (w 0x6cc40d88dd1bce 0x1dd2379c257079a 0x12240aa49a787aa 0x93c018802304ba))) (q (q (w 0x2e041e983670052 0x8741c58a750246 0x8e002838b0cf2 0x2e1c014c2070e2d) (w 0x2bc458586af0b62 0x37545bf40318086 0x33a0aac83110e6 0x93e31f821d8c46)) (q (w 0x1cb465282f309b6 0x1abc0aa80430dbe 0x55601181b315e2 0x55468f803110b9) (w 0xf4c00f80230b9a 0x73c0f5860e8063 0xf5401185cd0062 0x15ec200402392e6)))) (q (q (q (w 0x8c6af84db0e32 0x8e5c08973079a 0x252c6ec8b55129d 0x5560138ac48063) (w 0x1cb4552858d0de5 0x266c36f82310d5e 0x1402180310656 0x27dc12b89a7079a)) (q (w 0x2e045e5847108a2 0xd9c01183d3003e 0x1fcc300825d02aa 0xf4c5c08bcb08e2) (w 0x8c12b89a70026 0x303c418401387aa 0x248a018c92910e6 0x217212ec86d16c6))) (q (q (w 0x10c40d88dd03b6 0xbcc12741db8046 0x76c01883b512ba 0x95c4d3801307aa) (w 0x8c02183cd0366 0xed451d401392e6 0x379c2a78dcf0fd2 0xed44ae40318366)) (q (w 0xc446e89351672 0x24d2018c4df0086 0x261c46e8b39163e 0x95c00f89a70062) (w 0x12fc4b983cd07a6 0x4e01180430026 0x366a011c72d0cfd 0xc61f583e705e6))))) (q (q (q (q (w 0x5420edc3851b3d 0x1c4064899301ea 0x93c64c8006849f 0xf5444e87d103b6) (w 0x73c5c480a3006a 0x125416840a38246 0x28c4d3407580ea 0x3a40738b248147)) (q (w 0x16c22487d281cf 0x11c44ad842313ce 0x147c2348602849f 0x95e53a853b16d6) (w 0xbac168c1d51095 0x73c41b85b309c6 0xcae44e860f05ce 0xcaa168c2d110d5))) (q (q (w 0x2272195c60f024e 0xb9c44e84dd1a16 0x1bc03280668803 0x19604e8b3108d2) (w 0x19f453486690b1d 0x1126317861c80df 0x11a6202807b0edd 0xd4446488bf04f5)) (q (w 0xbf4197821301b6 0x19f401f8b331616 0x147e34883b5163e 0x16360bd80990399) (w 0x4b667b8cf50259 0x1632036c60100d9 0xf5c438458d83f2 0x1fc18d466995aa)))) (q (q (q (w 0x183203fc1b9036a 0x16ca348c213042e 0x326c44846f39bd6 0x1dbe30a8dd28e33) (w 0x1dfc649855714d1 0xdf428547d39336 0x15741c4450b85ee 0x5621c4c1f30702)) (q (w 0x3742b748378342 0x266c3b981671616 0x11043358c2e9097 0xddc1ad489184de) (w 0x13ec08481ba92bb 0x13ee0f689848377 0x290a4d3ccb70aad 0x10fc36d49f797fe))) (q (q (w 0x1cdc2aa8a689477 0xbec26484c70446 0x25f43918c6d12ea 0x109405784bc898f) (w 0x106c3eb40af88e2 0x19f41cc8a8e884b 0x1942264c0431616 0x1a6439a831909ee)) (q (w 0x18ac62c87a90f56 0x13c00c82bb04da 0x333c17186630876 0x1a2c4c586df0df2) (w 0x5042418a970f6e 0x28f40da43198b6e 0x65e0cb8a8a89ef 0x19f239bc0290fd1)))))) (q (q (q (q (q (w 0xbe43f4467d916a 0x203c17c87368f57 0x4342f783c11a5e 0x19bc34280db0662) (w 0x1f0c3e789b306b6 0x1b7c4be86f90e1e 0x20a4413881d1026 0x22d440882430d1a)) (q (w 0xf3440c883107a2 0x195441783cf102e 0x1a36415882f1062 0x20ba39bc3fb173d) (w 0x206c41883b51656 0x32145b3468d8d1a 0x82a3ebc68d1052 0x5845c24a3d8152))) (q (q (w 0x73c0e08811172a 0x14fc33c836901f6 0x7064e2851d0a46 0x2062521cb350415) (w 0x205c0598a1b07aa 0x1ec0628a3d1486 0x30e424582f30972 0x208c40781c10806)) (q (w 0x10c6428b430b0e 0x1f5c4e284db1322 0x20c4414882b0d1a 0x136c2118856818b) (w 0x179c1b282588383 0x14746328b430bee 0x188c06b42598a76 0x73c17989d08917)))) (q (q (q (w 0x179c245863e8bcf 0x161c4078ca7105e 0x20a42d98259083e 0x203a12cc0c51062) (w 0x2d644178585176e 0x329c41882591052 0x19f2062c0c51052 0x30ac62742598086)) (q (w 0xf7c3314585810a 0x103425445e7807e 0x15142b48ab30126 0x2bea2d2c54b0b4a) (w 0x38434c467d958e 0x2f341ad835d158e 0x29e440c80fb0486 0x204c1e883d50a7e))) (q (q (w 0x1be42788827103a 0x1a5c6e286df0e1e 0x1a3627c8821104a 0x20b422a871d1061) (w 0x114422c83df050a 0x103c25582e105c6 0x1f3c3468093048a 0x1b7c4be874d0df2)) (q (w 0x173c412869715e2 0x11564128dc51a1a 0x2c0c11d83b112f1 0x19c14285e7007e) (w 0x12a422885670126 0x11c578874d094a 0x20742028cd1097e 0xf4453c8697104e))))) (q (q (q (q (w 0xf5440c83d7102e 0x371404c817b039e 0x2f740d5806b104a 0x2cca033c4f10a76) (w 0x300c25583df0ace 0xc7457886df0e9a 0x34c0bc81cd00f6 0x150c2028429102a)) (q (w 0x205c40c80670e12 0xf441eb83d514f2 0x1a5c413881d1026 0x73c4128dc517ba) (w 0x19e22a882b09e2 0x2082214c9ab0b19 0x169a033c06709f2 0x16942988569093a))) (q (q (w 0x1de43a687630ee6 0x115634b897d1336 0x6f417a82f718dd 0x188c30e828517b2) (w 0x1ac42288453105a 0x1b7c5c68b8b019e 0x29e440b86971026 0x19c41883d107ae)) (q (w 0x20946e283d51032 0x6f60398cd080cf 0x8b224ec4d30912 0x134e4c984030832) (w 0x1ac3848c251029 0x2941168ce319a2 0x16d46db453189be 0x20c22a1c7e10f72)))) (q (q (q (w 0xa9c23e8619043a 0x159426f8cc10972 0x20842148543093a 0xf441eb8a790a62) (w 0x19c40f80a51032 0x6ac6e28bdd07aa 0x19e4128697039e 0x26941798ad10f0d)) (q (w 0x33c27586230c7e 0x1b7c39688311956 0xf5440c86971052 0xc7435642a79b8a) (w 0x12761ef83e10853 0x208c1e882a714f1 0x20946e28bdd00ce 0x21446042a78356))) (q (q (w 0x21448444eb8fea 0x2d4443345319016 0x1a4c2d6454390e2 0x20443bc8a408acf) (w 0x169629a8a130eba 0x3122d3c7991ad9 0x136c25c468d8202 0x1a5e2db8cea8d27)) (q (w 0xede1db83170745 0x266a346c68d1a21 0x1f3c60f46ad9676 0x10c4be8b33146a) (w 0x1c764e682ea8dbf 0x1ab602180950d59 0x242c47e8b6311ad 0x7d4007475d8d5a)))))))) (q (q (q (q (q (q (q (w 0x204e1c689ba8faf 0x20240bc1dd100d 0xaec63740818f62 0x1fb40ec87e8903b) (w 0x7bc0ee88109043 0x84455548219042 0x1d1a413c213042a 0x20a602184f90caa)) (q (w 0x20b60b683b50745 0x2e4a0ddc1670375 0x215e134831d06d6 0x19ea04dc09b1761) (w 0x10c1f5499b9842 0xf9602183e487d7 0x16a22d6c0430b59 0x10c33845a98086))) (q (q (w 0x19ce02186728ce3 0x19ba336c0430cd9 0x10c340466f8086 0x1a0e02186828d03) (w 0x1a122d5c0430b55 0x10c1f346858086 0x27360218a5687cf 0x1daa4e8c0431449)) (q (w 0x10c534476b8086 0x28960218a8e9427 0x1f8a3e6c0430f99 0x10c4be47e38086) (w 0x2606021898092fb 0x1f8251ec04318a1 0x10c34547e18086 0x29060218b8a8d17)))) (q (q (q (w 0x102244ac0431129 0x10c64d44098086 0x295e0218ae89487 0x261a378c0430de1) (w 0x10c4c649878086 0x1d1e0218746931b 0x16524c2c0431309 0x10c59945958086)) (q (w 0x22e602188b894d3 0x198a547c04316a9 0x10c5ae46638086 0x14b6021852c952f) (w 0x30c250dc0431435 0x10c5034aa58086 0x2aae0218b5e940f 0x2fa201fc043007d))) (q (q (w 0x10c38f4ae98086 0x2c0e0218b188e3f 0x27b251bc043146d 0x10c5c149ed8086) (w 0x2a7e0218a9e9617 0x26d250cc0431431 0x10c01649b58086 0x1bde02186f6805b)) (q (w 0x324a51ac0431469 0x10c5324b198086 0x2cce0218d8094cb 0x168259ac0431805) (w 0x10c3a745a18086 0x10602180408e9f 0x113a506c0431419 0x10c13d444f8086))))) (q (q (q (q (w 0x2266021889884f7 0x1eea59cc0431b11 0x10c5d447bb8086 0x50602181409677) (w 0x346a48ac0431229 0x10c4474b558086 0x11ee021847a911f 0x1b8a3efc0430fbd)) (q (w 0x10c4af46e38086 0x2cf60218b3c92bf 0x29fa5acc0431aa1 0x10c4614a7f8086) (w 0x278e02189e29187 0xfa25a7c043169d 0x10c58a43e98086 0x2d760218bcc962b))) (q (q (w 0x3072285c0430a15 0x10c5de4b5f8086 0xe26021838896ff 0x1ba57bc04315ed) (w 0x10c3e9406f8086 0x2e060218c168fa7 0xc238cc0430e31 0x10c5ea40318086)) (q (w 0x212e021884a9707 0x27da27dc04309f5 0x10c26349f78086 0x2e160218be4898f) (w 0x32c218cc0430631 0x10c2f34b878086 0xe7c15789688087 0xdac1a886a10762)))) (q (q (q (w 0xe7e358872d06de 0x2a1a2f3c97d0e45 0xdc4365422b8456 0xc14180800a950f) (w 0xc1669f87e08603 0x356a5c5c8b504d5 0x249a5c9c68b0b6e 0x1a0a5cfc91d0a9a)) (q (w 0x26344714ba9876a 0x1ec5514bb191ca 0x238c6dc88bc9547 0x7cc0334bb791ca) (w 0x2f3618e8a24977b 0x75c4374bd586e2 0xc745ac41d7909e 0x2f660ff88b496b3))) (q (q (w 0x2ff45eec7610fc1 0x2fa60278d8297cb 0xf92601c0ef02a1 0x73c65d43e58bce) (w 0x231c0f487f50bcf 0x322607c83b03da 0x20de60781cf106e 0x234260bc1cf02b1)) (q (w 0x48429380331a1e 0x73c46581cd0922 0x2ddc0ab4527897e 0x305c515852702f6) (w 0x232c41b8da3118e 0x21ea293cc0f039e 0x28aa41bc099013e 0x3bc41b81cf1976)))))) (q (q (q (q (q (w 0x149e2938c0f182e 0x3bc0ce8c0510f5 0x1ac0e78b7702a2 0x368c5154c17981e) (w 0x305e60788cb182e 0x322c70282c70795 0x2640bd80c707a2 0x73c2f38a2b16ee)) (q (w 0x149c0a38c17181e 0xf2e38b8a2a828f 0x3d460b88cb18cd 0x303c0e7814702a2) (w 0x149c41b83ca8a4f 0x51c0a880ef1196 0x234a0a3cc0f039e 0x17403a43398672))) (q (q (w 0x3d4077840310f6 0x303c0e788cb0346 0x381203ac8d10672 0x1d45f380f30672) (w 0x28aa03ac8d1181e 0xec6078075066a 0x2ec0608039006a 0xb3431f4075828e)) (q (w 0xe341a386788673 0x3bc702833917ce 0x1d45158837066a 0x30c01c8035181e) (w 0x368c0a380bb0182 0x303a03acc0f1196 0x2ff219cc8cb1b46 0x234445b8a8b1636)))) (q (q (q (w 0x32ac4628c8f0cf2 0x3ec0a581210066 0xeb45158335039a 0x303c46981cf1196) (w 0x1d40a380350076 0x2dda0a5c339118e 0xcd40e681451a6e 0x51c01a8c0f039e)) (q (w 0xce4515814b00ea 0x7d437e88c680eb 0x1d43fa8c0f1196 0x13a40f787f480eb) (w 0x73c46585b30b0e 0x51e03a8819181e 0x20640a381f3118d 0x1ec4e6414780ea))) (q (q (w 0xa20f7cb910297 0xed436543399196 0xd1e45e814711a6 0x22d41a389b51081) (w 0xf2e19c87f5028e 0x13a60fd88cb0dad 0x22f2293c3cf1179 0x2b7446182a18542)) (q (w 0x2160a3849b010a 0x23044b281ef0d25 0x1d3442d8147010a 0x2fac293408595e2) (w 0x149e462845103df 0x228c578877303dd 0x230c15088ce83df 0x51c46084eb08b2))))) (q (q (q (q (w 0x1ec2a48bae8543 0x259434984cb0066 0x7bc24082a10936 0x1dcc4518527010a) (w 0x21e44648af116be 0x216c2d18147117e 0x10d440c87f50b76 0x188c59e4085918a)) (q (w 0x15fc04241ef85e6 0x13a446582050b0e 0x21646586d70672 0x313c37e8a551721) (w 0x51c46583390fea 0x1abc460808510b6 0x136c150c4e915e2 0x10d61b4826a8673))) (q (q (w 0x161c10280210795 0xce404288cb0b66 0x289c34140218542 0x19a41d040858e4a) (w 0xce621a867a8543 0xf2e41e81ed11b9 0x10d66968afb10b9 0x1ef43cf8913090d)) (q (w 0xdac1b786dd0d4e 0x132e17b8d7a88b3 0x2472274c3b313d9 0x58c493452794c6) (w 0x19bc4b683e68a93 0x152442845e786e6 0x19a63bc85aa8a93 0x14940a98bab1b51)))) (q (q (q (w 0x7540b086ac8a4b 0xd6412583568f7b 0xc2c03880d08497 0x277c0ef800e906f) (w 0x228e3878bf283bf 0x2972489c3d5028d 0x7a46d9496d8252 0x9041ae4a2b9a4a)) (q (w 0x202c0f4885094ab 0x5c60b8844e83d3 0x1f82193c33b064d 0x228c1ae433b8f72) (w 0x3c0fa89de94bb 0x1ff63fe880094c7 0x364c5f183450259 0xf9a181c3070606))) (q (q (w 0x1ccc314430786e6 0x321461d4345846e 0xc1c4e589148c53 0x272e2f7866e8e67) (w 0x349256ec3b51289 0xbcc17c864309da 0x1724119822f046a 0x171c30c4b1b8b96)) (q (w 0xa3c6394b3d8b96 0xfc1428b3d127a 0x2484470816d15ba 0x8bc11983d5154e) (w 0x3382490c3cd046a 0x32ec2264b3d85e6 0x8bc55381cf05a2 0x1a2a168c2350466))))))) (q (q (q (q (q (q (w 0x29d46d8474b8e96 0x8cc117823506d2 0x2cf41688b4494eb 0x6942e689411196) (w 0x2cac4a242d19242 0x17344a088e115ba 0xb46168886b07a2 0x21ae4708add0d95)) (q (w 0x24865a28b1b1081 0x24841a68a7510d5 0x232a2e6c5cd1282 0x232a435c5cd079a) (w 0xcf22e6c5cd07a6 0x2b742e6801f1636 0x28aa2e6c86b11c2 0x8d42d9857f09da))) (q (q (w 0x73c1688233045e 0xf443e842d18b9a 0x172431c84bf130a 0x1736168892d0b96) (w 0xc2440281f5163d 0xb444968ce105e6 0x8d4119822f1142 0x1bc2402c5cd11c2)) (q (w 0xf543e88aa7012a 0x24f41478b831196 0xc3c26f890319b2 0x171c31c8ce105e6) (w 0xed416885cb0b92 0x8bc45085cd11c2 0x201400f82350466 0x1a2c17c8b4c845f)))) (q (q (q (w 0x8ce03d8aff0fda 0x180a11ace0d13bd 0xb46117805f0a06 0x1fb43a78369110d) (w 0x1c8429c8b9905a2 0x339402b8871003e 0xe0a2e3c02701d2 0x27bc19982e1047a)) (q (w 0x1a2c4da833d0562 0x171c09b8233027a 0xd3403d886d00ae 0xbe4013885510d2) (w 0x7d40748ce5003e 0x2724288413d8fda 0x3a4390805f038a 0x376c33c41c5804e))) (q (q (w 0x21c4117824f06c2 0x12fc3f68b990712 0x7c390805f13ce 0x339409e8027038a) (w 0x21c44fc85b901d2 0x279c25f8b990712 0x9c0e2872100be 0x339400f87ed027a)) (q (w 0x4c2a9413d81d2 0x33320e2c721023e 0x20cc29981c50dfa 0xbe43f0842b0ec2) (w 0x3a427880fb003e 0x8bc3f6885d10c6 0x32bc23985108467 0x93e4d48510847b))))) (q (q (q (q (w 0x14dc202823d0465 0x13c443187e10ec2 0x156c074824f01f6 0x137c63e4233823e) (w 0x8bc1ff8b6a847b 0x21c41c580e90a1a 0x8cc091886700ae 0x7145ee85328247)) (q (w 0x13c407d8123199a 0x19ca091c86301d2 0x2e5c2f58533142a 0x7140098bc110e2) (w 0x13c407d8ccd026e 0x48e091886301d2 0x14dc20284db1235 0x47c1e987e10ec2))) (q (q (w 0x3ec27888630246 0x12f457f813c826f 0x1f843b08537080a 0x4dc4338bbf08e6) (w 0x218c07484f101f6 0x319208fc123023e 0x1c8429c89fd1592 0x8bc074811f12e6)) (q (w 0x265430141238a3a 0x143a09bc22f0e6e 0x25cc390851d08e6 0x12f20e2c11f01d2) (w 0x7140918867027a 0x12da091c11f0a72 0x714091809d1326 0x25cc29c87210a3a)))) (q (q (q (w 0x47e11780e9023e 0x27440a81d91399 0x3a407d84bd00f6 0x26c2091c12712e6) (w 0x273411781cf18c2 0x1ec08f812301f6 0xf4c05941238a3a 0x71604189cc827b)) (q (w 0x3642091c1230979 0xde41f5423382da 0x23c39189e905ae 0x25f4285884b0282) (w 0x1ffc40485b7139a 0x3c403847308ea 0x114440187f90fd2 0xd9438941c5838a))) (q (q (w 0x48c41081c50f8e 0x3a408f8973024e 0x8cc4b041c581f6 0x7160e28c728467) (w 0x25cc0e2805f0279 0x71611e813d8246 0x140c4c98d571399 0xf3443f82331116)) (q (w 0x4f40e2881503b2 0x25cc093812308a2 0x47c07484f101f6 0xa4410411f845e) (w 0x48e11787750c1e 0x47c09ec0e9115d 0x7163b28af0823f 0x47e08f85390279)))))) (q (q (q (q (q (w 0xbc01385710979 0x4f608f80e90276 0xcf2119ca6f12a1 0x93e178823d85e6) (w 0x1442178c5ab1001 0x229209ec0e9027a 0x6e21b0c13d0a72 0x9c39089df1c1a)) (q (w 0xd9607480fb00f6 0x4f428185390c05 0x77c0a54383845e 0x3ec43b81550976) (w 0x11cc281853901d2 0x52e117813d0706 0x2bc435783650975 0x140c29c814b1326))) (q (q (w 0x8bc09e838308e6 0x1c84013841c8297 0x119423984030296 0x4f407485030706) (w 0x2c420a5c361045e 0x21fc2db87e1063a 0x27320efc7850eb2 0x29c672800f03ba)) (q (w 0x3a407d807b004e 0xd8645684ba814f 0x4f429c80a714be 0xd82053c22f0296) (w 0x11f425e4361845e 0xd961b084bb099e 0x9c09a855b0165 0x47c07480a706ca)))) (q (q (q (w 0x29e0a5813d0a72 0x4f429c8b731695 0x188208fc0e9014e 0x86c10f811f095e) (w 0x9e05380e9004e 0x8bc053c4d515bd 0x14e401384bb097a 0x27f2013c14b027a)) (q (w 0x246c08fc22f0a3a 0x4f40a580270a72 0x32bc05384ba826b 0x52c01381350156) (w 0x9e117813d0a72 0x4e2053c27503bd 0x143a09ac0e91a96 0x16cc0df851d06c2))) (q (q (w 0x47c01380e90a72 0x4d40568ac4827b 0xf5408f8027027a 0xf54013411f804e) (w 0x16b46bb8778826b 0x12fc26f81ab0ffa 0x15c4288413d89e2 0x6620a5c52901d2)) (q (w 0x137c40081bf936a 0x4bc29c89f30976 0x20941b8814b0066 0x9c074849b118e) (w 0x21da0a5c135023e 0x26d400743618a3a 0x12ec116801f00be 0x4bc29c83611972))))) (q (q (q (q (w 0xd86117802701d2 0x4e40aa81bf0279 0x3a407d83610066 0x52c09a811f004e) (w 0xbc2448b6a827b 0x9c0748139015a 0x2052017c22f026a 0x19e412b887b06e2)) (q (w 0x22d4017812f0a72 0x9c074813d06d2 0x11c45df402f826a 0x2b6013802f0242) (w 0x9c01781210a21 0xf44053413981d2 0x714202821f10f6 0x4e423980e907ae))) (q (q (w 0x48401980ad023a 0x13c409a8027005e 0x72c0f3402f81f6 0x29e1178027038e) (w 0xbe0748b4b005e 0x3ec1e8830510fd 0x4d401781470486 0x9c07483d7003e)) (q (w 0x9d420281c4815b 0x2b43ac80590066 0xf5c09a84f101f6 0x2b6074821f004e) (w 0x4740aa84df0355 0xbc08f8027015a 0x6ac26c8ade815b 0x26ac29c84bd0976)))) (q (q (q (w 0x2a40178135023e 0xbe1178027015a 0x9c0178121177d 0x9c23980a6804f) (w 0x8bc2c34027815a 0xa61178028805f 0x19bc33986550465 0xffc2c1850e814f)) (q (w 0x3a61178402815b 0x2a006c22f0019 0x8bc003400b845e 0x47611788b0800f) (w 0x32aa08fc22f194d 0x8bc0f34135845e 0x4f611788768273 0x368a0a5c22f15b1))) (q (q (w 0x8bc2714155845e 0x71e1178602837f 0x1da20e5c22f1685 0x8bc5b341e7845e) (w 0xc1611786fc84af 0x18521b0c22f1325 0x8bc5294365845e 0xe1e11783868707)) (q (w 0x1c5a1c4c22f09e9 0x8bc66b4403845e 0x4b6117812c883b 0x1dba232c22f0de5) (w 0x8bc5d14475845e 0x12de11786d6895f 0xc02267c22f09a5 0x8bc6334301845e))))))))) (q (q (q (q (q (q (q (q (w 0x7ae11781ea89a7 0x2572117c22f0605 0x8ac3024303820a 0x135636a8bf68457) (w 0x444020895714ed 0xd4c13544e383aa 0x23b40888ba489eb 0x7c14781408a1b)) (q (w 0x144646a83f307de 0x14e660080270bc5 0xed437288571949 0xfc41f98afc8aa7) (w 0x160e3a586d08ae3 0x161e1f883ef1825 0x160a19dc33b0ae1 0x7121f7c3ef07da))) (q (q (w 0xfbc47545718222 0xcee19d88d48b07 0x2b9a2d5c98b0d15 0x1d1a1f6c3f307da) (w 0x171e1f883f30caa 0x14341f6853911e5 0xfbc3b0879111d6 0xf44453885f0fc2)) (q (w 0xcee19d83cf0676 0x217a1f6cd4d11f1 0xf5445f450d87aa 0xecc6f945c98676) (w 0x23ac23a88ee8b97 0x14441f7858711ea 0xf4c1e688a711aa 0x217c2dd80bf1472)))) (q (q (q (w 0x173619d88bf0b92 0x217c2c38a39017d 0x137c3fc45878b92 0x217c03d80831682) (w 0x106c0e346038b92 0x20fc0e3c1350b02 0x33143578603193a 0x23c42e4885f03c2)) (q (w 0x161c47784710b9a 0x172442f858311aa 0x160e19d88bf079a 0xcec45f83cd0a21) (w 0x1446169858311ea 0x229c19d83d3117d 0xfbc28645118a22 0x171c5f188f687df))) (q (q (w 0xfcc3a3865311f2 0xfb42d943f187e2 0x325c17983cd11aa 0xcec45f851109b6) (w 0x1cb43c889530bd6 0xfc44798bf30fc2 0x22fc1f788a687db 0xf4c1f688eb0676)) (q (w 0x6da19dc33b117e 0x33f21f6c08b02d6 0x28921f7c33b01fa 0x18fa1f8c6e31882) (w 0x196436d43f383ce 0x1a9a286c6730ce2 0x3a2288c2f505ee 0xa441045838a06))))) (q (q (q (q (w 0x141407845878c1e 0x171e26f8ce281e3 0x284a2e4cb570b11 0x160c29f455d8aba) (w 0x108c3e680328b07 0x4ac67945cd880a 0xbd419886a68257 0x1f4c51286cb0a16)) (q (w 0xcec0f983711642 0x180e014880c8a17 0x29920f2c1e51131 0xb8410884f51192) (w 0x27bc5f98a07012a 0x1a62302c33b0d16 0x185619d8093011a 0xcec35680510ead))) (q (q (w 0x3ec2f180328c73 0x1b5e0fc8c248ce7 0x12c0b38019186d 0x273459481c50a96) (w 0x12e19d84f917ca 0x17b42ea84390cd9 0x151c55985688bab 0x1d9a2f6c4f90aa2)) (q (w 0x158c255856f0692 0x224a1a4c33b1566 0x158e10882171b56 0x6d22b3c54d0acd) (w 0x321a1acc359142e 0x1a8c3d646f18582 0x54241804f057e 0x15b40cd8d4f01ba)))) (q (q (q (w 0x1b1c51381b51886 0x1c8c39286cd13aa 0x1e7c2f8419b8676 0x1b1e0398e04857f) (w 0x11ee23d84a1130d 0xd7467f82470d45 0x1bce19d811117ee 0x2dca37ec1111399)) (q (w 0x198a234c41d08d2 0x1a2c4f78abd0536 0x1c542e5429b8676 0x13044c246cf8d9e) (w 0x11ec352827f0983 0x2ca44e681690122 0x1b3c6b747138676 0x7c24e8b348d9f))) (q (q (w 0x73c0e683d700f6 0xdc4135449d8676 0x7f405281cc8e2f 0xc0e121830283fb) (w 0x16ca102c20503d5 0x46c29f41bf837e 0x1cde19d89e88e43 0x234fc33b0d3d)) (q (w 0xcec35140018676 0x1a9619d86a48d47 0x1cd23a5c33b17b5 0xcec51447358676) (w 0x1ce619d87388ecb 0x1a621fbc33b07ed 0xcec34e46998676 0x10ce19d84328d3b)))))) (q (q (q (q (q (w 0x295a3b3c33b18f5 0xcec63447698676 0x7c619d81f08edf 0x34ba3d6c33b1305) (w 0xcec55a47c78676 0x1d5e19d87568f9b 0xc6a3e8c33b12f1 0xcec3f8431b8676)) (q (w 0x5de19d81768fd3 0x5ba3f8c33b1549 0xcec0b9416f8676 0x1fe619d8a6482e7) (w 0x2cd22abc33b0aad 0xcec13d47fd8676 0x141e19d850684f7 0x1582162c33b0589))) (q (q (w 0xcec13f45618676 0xae619d82b884ff 0x1f4a402c33b16bd 0xcec44847d38676) (w 0x209619d8b80902b 0x2c7238cc33b0e31 0xcec03f483f8676 0xc6619d831880ff)) (q (w 0x13da263c33b098d 0xcec4d344f78676 0x217e36681b68677 0x16c2155c3cf0555) (w 0x168c5de45b1834a 0x20562e0881490d7 0x201243bc1a50801 0x221e3f58849106a)))) (q (q (q (w 0xe6e4b4839b05bd 0x1abc39686f9036e 0x3052448caf117e6 0x201460a48a183ba) (w 0x228443e88df003e 0x22861e985190fee 0x1a4c5c4802317e5 0x2722011c51908e6)) (q (w 0x16c55e82390e16 0x7c004802300f6 0x11cc1e98bf30df2 0x8e456b81348047) (w 0xbe4215866310a6 0xf4c00f828f0046 0x2f14398894c8047 0x1cac3bf85ad0a9a))) (q (q (w 0x24c425f81b30cfe 0x1a4c25c895b0b22 0x2e9c28181368857 0x1c7c07d89c90846) (w 0x10ac02d80a910de 0x24011894f076a 0x16e41e9801f0a32 0x1faa011c8a108e6)) (q (w 0x8e40af8ad7026a 0x1ec0548abd0fda 0x4e45f986f90a32 0x20241da8b7f02b6) (w 0x7c28c8023101a 0x228423985b907a6 0x2722011c5391352 0x11cc004852900c6))))) (q (q (q (q (w 0x1fb417c89ae80c7 0x11341734137803e 0x8f43c744239362 0x3ec09a8a4d0b06) (w 0x1be409b84230372 0x2ac5788bf30d5e 0x259428c807b0152 0x11cc01180630366)) (q (w 0x223c51688dc826f 0x3ec4c2813110ce 0x4d436085030a7e 0x1a4c25c84bf027a) (w 0x18c0d989650a32 0xf3409b84730046 0x20044af88668047 0x20344af887280c7))) (q (q (w 0x1fdc4e187ea8263 0x21744e18832826f 0x18c098813712be 0x1a4c25f801f0c46) (w 0xf4c3e08a4d05ce 0x56c0c2805b1662 0x16ec29c89a91392 0x1464011836507aa)) (q (w 0xfa011c4730012 0x11cc09c406382be 0x51c464827a8263 0xc5c190885b119e) (w 0x98453489ed042a 0xc11c825f1762 0x16ec1b2824f080a 0xf3c526815b195e)))) (q (q (q (w 0x256c01180610802 0x6140c580ab08e6 0x4de05584730272 0x11cc05589550395) (w 0x271c2ef824e84bf 0x6440c28a4d00c2 0x44450887b0849f 0x8c1278cae879f)) (q (w 0x62c20084730156 0x1694463424f830a 0x14945c88b7113a2 0x255428c813d041a) (w 0x12e425f8caf080a 0x4ec0ad84730156 0x62c20080030012 0x4dc019824f04be))) (q (q (w 0x2ac09c81850046 0x2d1c4a640ab88e6 0x4de4a788cf11ca 0x1e3a09dc2d10261) (w 0x1be42d0820d85e6 0xb1c19f424f97e6 0x1e3c036830f0462 0x3a424a824f1342)) (q (w 0xd9409d84b10832 0x7c01185390b76 0x17404e807b0156 0x11cc2bc85030262) (w 0x12fc366866880bb 0x2722036c46909de 0x176239800900ba 0x201a098c5bb06c9))))))) (q (q (q (q (q (q (w 0x166440489eb131a 0x12fc57886af169e 0x1a4c0e984b9080a 0x8c2398519097a) (w 0x62c02d818502b6 0x2ac00f813100ba 0x146434981d28263 0x62c02d818508e6)) (q (w 0x270c433413b80ba 0x188c1c1857b10e6 0x7c5ac886f0c3a 0x12fc030815b0156) (w 0x8c42d813b0972 0x614419805b08e6 0x1740c8818b10ba 0x234c1dd803e83a7))) (q (q (w 0x7c689883b117a 0x93c0888b28849f 0x6440c2815b0156 0x256c01981d30276) (w 0x17402d84730262 0xc74270424f8046 0x165442388dd126a 0x6140ad81110af6)) (q (w 0x4ec25c84bf0322 0x8c4ad803303a6 0x93c030861d0706 0x4c402e805b08e6) (w 0xb1e58b81b684bf 0x2342168c4dd16f6 0xb444638b850cea 0x17741c1852304be)))) (q (q (q (w 0x74c12783650c3a 0x12e401984bf0276 0x16c098895b097a 0x2ac02e815b00c2) (w 0x253a011c4730046 0x16e44f894304f6 0x203202ec1cf16c1 0x100c4d1406183ba)) (q (w 0x21cc0308873039e 0x2ae2d58cce80c3 0x289457886470d79 0x4c61bb810514fe) (w 0x4ee1b981c90ce1 0x11920e4c47b1399 0xdfc35041d383fe 0x31b419e826b077e))) (q (q (w 0x206a127c97d0e46 0x4fe46b885d027e 0xe8a12fc45d0525 0x2ca2149c3a100a2) (w 0x1a82168ca6906a2 0x45c36b430f8d32 0x2860508958867f 0x21ca1b2c1e110b9)) (q (w 0xe3c0ac437783c2 0x2b6c0358e0c82b3 0x381c6e281cf019a 0x79c2d189b10142) (w 0x300a050c5a31362 0x275c31a4383822e 0xc645c9438f874a 0xeee2a28ab28633))))) (q (q (q (q (w 0x13e40dd87e30a96 0x1d8c357840b0812 0x2bc2200caf10ee6 0x193220cc40b17f2) (w 0x26f4183442b8ba2 0x1b6c337444d9466 0x11ce3008b2e88d3 0x2ca404881670d49)) (q (w 0x23243e983ef139a 0x2bc435783ed10f2 0x11ee18685f887df 0x9260db80910491) (w 0x452258c33107cd 0x98c37d41158d3a 0x2d144d983af0762 0xd41a144e1860e))) (q (q (w 0xc240504343824a 0x14240c08b248143 0x14664518afa8303 0x193434c85c50d41) (w 0x84c18e8287051a 0x1fdc0f1883c8a4b 0xa1c14687d08a53 0x2fcc35883a3007e)) (q (w 0x20240f1884e8747 0x15e64f88a5c83c7 0xba2c1c69d0e79 0x1d5c5aa4595993e) (w 0xad615a8c6e8b4b 0x14622d5c16d0dbd 0x148429f45ad8486 0x75c49840e381c6)))) (q (q (q (w 0x1a8418d85a483af 0xa34143823b0482 0x2fcc37c82df05c2 0xde09280368b4b) (w 0x143a2eec41f01d1 0x15040128bc90a42 0x734360817d000a 0x177e0e7812f05ca)) (q (w 0x17e640381f5125d 0x187642c8cb504ad 0x38c290819d09a5 0x7340028c55171e) (w 0x22cc30e85df006a 0x6760e7812f05ca 0xf741b7893f0745 0xbc0d5452186e6))) (q (q (w 0x29e45ac86888bbf 0x78c5ac85288c3b 0x78c62485de83c7 0x67430e80c5037e) (w 0x56c1e883d5028e 0xb941eb801f039a 0xba062c1cf025e 0x3e409785410842)) (q (w 0x11e20f1c19d0356 0x5f42a08cdf037a 0x12b40f181bf17be 0xf5c1e888b3018a) (w 0x73c2dd82e5039a 0x32d40ce812f0006 0x1c2108a9c818b 0x1e039807101d2)))))) (q (q (q (q (q (w 0x73c01a82e50191 0x6f62d989b0833b 0x67606281cf033a 0x6740dfc5b30ee9) (w 0x6fa0cec0c5039e 0xda0dfc0c5039e 0x1a01bc02f0342 0xd0c0ab815101ea)) (q (w 0x49401b89b1006a 0x3140e7819d037e 0x1c2d9889c800f 0x24ba003c0c5039e) (w 0xd9446e40379c16 0x26c401782e6833b 0x686003844b018a 0x6fe3ba80290c1d))) (q (q (w 0xd606281a1006a 0x14f20d0c0c50b0d 0x3d42bf802f0a1e 0x6840928151000a) (w 0x4940718035039e 0xd400281cf0342 0x54407a81e681c7 0x22743ba8035024a)) (q (w 0x38c0e789b1000e 0x169400f4007818a 0x2f3404d833707c2 0x6a40d382850d0a) (w 0x25f45348a830f9e 0x24ac43383b5063a 0x26c40ce889d111a 0xdc2fb8c86806b)))) (q (q (q (w 0x1ec17982ed1436 0x28406480d1003e 0x8d403581cf03ce 0x1dd401d889d000e) (w 0x8d401a834d1362 0x20dc0054035800e 0x49c0ed8c99136e 0x16040e78035028e)) (q (w 0x26c43ba81350076 0x22740038235030a 0x3bc3198134806b 0x22743ba80350236) (w 0xddc49a40359362 0x20e201ac0350137 0x3a401d80c90886 0x1ac02f846d0b02))) (q (q (w 0x26c444e8775039e 0x4d401d88a880bf 0x1c0e7805f046a 0xd44d8889d0eea) (w 0xb9a02fc57f006b 0x17c050c60f095e 0x4a45184035806a 0x3160e7846480bf)) (q (w 0x38e255840518fd 0x4d42568ad703bd 0x2bc43a680e308a2 0x220c03d84f10432) (w 0xf5c0fe81cd0a7e 0x51c00782a70e12 0x87c1ea81f503e6 0x73c02f800713be))))) (q (q (q (q (w 0x8aa071c035018a 0x55c5768a89151a 0x2d6c20f84470b76 0x140c09a82c118fe) (w 0xf540e6853f0b1a 0x4960e783d70242 0x6ac2c680fb17a9 0x29e41ea8147054e)) (q (w 0xd406280e3024a 0x2643bb89de81c7 0x2f7c3608121039a 0x73c02f800701c6) (w 0x1bd2071c035018a 0x38c0c5817d0eee 0x1c01a805f018a 0x3ac62a8bde806b))) (q (q (w 0x13a2062c0350326 0x1272071c8470a4e 0x1c3c0f688351092 0x1ddc0698bf30d62) (w 0x3141ea814701c6 0x4841e58035000e 0x13fc32840c597be 0x8ec12085b50a4a)) (q (w 0xf744278afb15d6 0x1c3c3dc81ed075e 0x27b42278bf30fc2 0x22ec0ad8b59063a) (w 0xf5c00f83cb006a 0x2640e683d5028e 0x2f7c09086c1018a 0x27b40a340e3839e)))) (q (q (q (w 0x2640e6815b07aa 0x2f7c09086c1018a 0x38c42383b3039e 0x2f5403340c58796) (w 0x51c2c680fb0242 0x19e48e88dd07aa 0x19c4b68a6b13bd 0x19e0628035000e)) (q (w 0x2a6a071c86b1575 0x2ab2075c12110d6 0x87c1148393197a 0x54c62a80390a0a) (w 0x73c1eb80f502a2 0x38c07583d5000e 0x49603380c5006a 0x16340c2c12101c5))) (q (q (w 0x19c0628035024a 0x19c01a8184824b 0x54c18e87c4830b 0x90c4358bf301ea) (w 0x1d644f0888b003e 0x178c0e686d707ae 0x49405281850b1a 0xd400381cf00ce)) (q (w 0x19e06283d5028e 0x133c14787db0f09 0x278400f82430086 0x1b5c1eb875902b6) (w 0x73c2c685e3039a 0x2941ea8147000e 0xd8403284ce824b 0x49601a812501d6)))))))) (q (q (q (q (q (q (q (w 0x32406682790089 0x1ac2c483f90922 0x73c09080eb0132 0xd40714045800e) (w 0xed445c8784819b 0x21fc4ee861b063a 0x1272071c21f0436 0x3ae5f9870f0d62)) (q (w 0xc7445c88971276 0x236c52088e4830b 0x13c4161818511ae 0x38141d6832701da) (w 0x38c069817901de 0xf5c00f8499092a 0xf540a38007019a 0x19c09280450b1a))) (q (q (w 0x16240628073006a 0x3aa022c067006a 0x16344ef80d302f2 0x22341ea8147000e) (w 0x31402288dd1256 0x4845ea82a680cf 0x11446e806701f6 0x1f62022c3d5028e)) (q (w 0x14e42fc406782f6 0x1d2066c01f1436 0x73403d80cd07aa 0x200417c89df02f2) (w 0x19c1eb801f000e 0x1d60e781ab0242 0x4f432082810705 0x29c403d80cd05e6)))) (q (q (q (w 0x51c3eb8179039a 0xf5c033807507aa 0x6ac0908007039e 0x73c0bc80b480cf) (w 0x4840038a63000e 0x2b462a40758356 0x19c03a80090b92 0x31402281ab0242)) (q (w 0x17602e8045806a 0x31544db851d01d1 0x16cc2ca80f90242 0x11401a81cf00ba) (w 0x19e1da8b2a80bb 0x342c02284ed00b9 0x37e44f64045808a 0x20f40ea885c80bb))) (q (q (w 0xcac0a3805d00eb 0x11401a8029149a 0x27b41ee8bcc815b 0xb9c01a8594816b) (w 0x282a056c045015a 0x19c0ce40c59656 0x38e02280cd8136 0x38c075c11f1415)) (q (w 0x2b42218007085e 0x147429d40ad808a 0x2b401a8c6481c7 0x26c2056c0ad01c6) (w 0x2b402280e389be 0x208410282e681db 0x11405680ed09ba 0x3b60e781bc815b))))) (q (q (q (q (w 0x7a07cc0ad1a15 0xaac07641258556 0xd8a09ec045015a 0x15c29f886709e2) (w 0x67400383d9024e 0x4f402280350b3e 0x3e45058af10ee6 0x11407681bf008a)) (q (w 0x32844d040ed815a 0x5ee32a8ba8827b 0x188c2dd80ad0279 0x25f43e7809b02f6) (w 0x67401a8a0b01da 0x51a09ec0f9008a 0xc740c2c01f07a6 0x16dc34b864d051e))) (q (q (w 0x2fc3db87a30aee 0x26c09e8a0b0caa 0x167c07684b3006e 0x11407c819d006a) (w 0x1ec50d801e81db 0x34406482f30602 0x4f603580f3028a 0x347401c8cc10015)) (q (w 0x22743ba81cf013a 0xe34006409d9362 0x3bc5388153155e 0x204c08e41458236) (w 0x8d46d2809d00ca 0x22740038d55028a 0x73c2d987751362 0xda45e6814680cb)))) (q (q (q (w 0x2ab433d80fb024e 0xec63288a908ae 0x1c0328a4713b6 0x16cc3ba89b1113a) (w 0x73c2d9819d039e 0xd402280ad01da 0xed459580ea806b 0x3e401a809b033a)) (q (w 0x9dc0ab4035808a 0x68a022c03901a2 0xeaa032c0f3078e 0x2b61e6809d8652) (w 0x191411a8183053a 0x73c11880710792 0x22743ba8035000e 0x19405640719362))) (q (q (w 0x1392056c1cf006a 0x2eb434140d1861a 0x1dd401c80d081d7 0x22744d880710016) (w 0x49c64c40d1839e 0x73c0ac80c481db 0x3164d887750072 0x107c022813d006d)) (q (w 0x3d407481470886 0x34404d80ed018a 0x1c400580ad075a 0x60c03289b10012) (w 0x73c01a8775113a 0x31407a80e9007a 0x2b41d6809b01a2 0x19400580091362)))))) (q (q (q (q (q (w 0xd43ba889d0306 0x2a1201ec071039e 0x2c01c803d061a 0xd40e7818300ca) (w 0x1c44d8889d0eea 0x3401c81508017 0x5fc08d80ef00ca 0x1c0e7800b046a)) (q (w 0x26c444e8775006a 0xc94078400b80e2 0x18cc01c80e9001a 0x22a40bf811b01de) (w 0x2c0358073046a 0x1dd444e89b100e2 0x1e01a8007039e 0x2ee2005c57f0b29))) (q (q (w 0xe60e78123040a 0x16cc0058a05000d 0xd41e88007039e 0x3ec5ea8708800f) (w 0x32f422b85408017 0xd61b48db10cf6 0x1c01a86e513b9 0x8a44be8723043e)) (q (w 0xf5c0058227044a 0x2e1ea887f10f6 0xd607d86d30e11 0x36c433d8d690a81) (w 0x1e4401a8afb06d2 0x90c5f987e10e1e 0x1d641148225044e 0x21fc10f800b00b2)))) (q (q (q (w 0x7c1e883d510f6 0x32442ec400b87ae 0xed433d8950806b 0xd42e085eb0746) (w 0xdcc1b787e10f22 0x4412185ad06d2 0x7e409781cd02b6 0xf5c00f800b013e)) (q (w 0xf61da86de806b 0xf5401a88c511a6 0x4bc0e6817d02b6 0xd6005809f03f2) (w 0x7c65a8b59128d 0x27c0fc81cd02b6 0x12b2022c3d7025e 0x113c2dd8285197e))) (q (q (w 0x5f401a80451822 0x22cc0fc81cd02b6 0xf5c005812f013e 0x32d4466404587a2) (w 0x2c01a83d5008a 0x12b42478478806b 0x16ec20280251762 0x32d447182430a82)) (q (w 0x7340be8035117a 0x2c04f812f1166 0x7c1e883d503f2 0x1254074400b87ae) (w 0x79c1f986410582 0x12b42d082f3004b 0x14145f986f90932 0x7c1ea853f0b76))))) (q (q (q (q (w 0x1b5c052807b00be 0x2d2412c40358252 0x341d68341023e 0x2f4186830b0346) (w 0x141407280250182 0x5e40fc83d5000e 0x2c01a81290dae 0x4a429f83d107ae)) (q (w 0x9f417f400b8016 0xbfa012cced0cf6 0x31c064830d0c6e 0x15744684025804a) (w 0x48400388c71032 0xd6005858d07aa 0x3ec0038bcd1a29 0x16341ea8121116a))) (q (q (w 0x941e880350016 0x26400183d503f2 0x2c2c6812100d6 0x35642138b3e804b) (w 0xf7457d40358006 0x90c5f989ed0e1e 0x42c22a4045928e 0x11401a8907016a)) (q (w 0x56c0be892509f2 0x24ec44b809f180a 0xf5c00f83d5119e 0x7b442783d111ca) (w 0x1c0d886890b22 0xd62d18577039e 0x2b1c143834f0741 0xf743fe86150d42)))) (q (q (q (w 0x1be41f0836f06d6 0x2f341f88abe808b 0x233c49284f9063a 0x1e142c680fb11ca) (w 0x6c41ea83d1006a 0x7b44278577000e 0x134a02cc5a30b22 0x1642c081350076)) (q (w 0xd43c2806b0132 0x1a242c881ed109e 0xd62d18577039e 0x3bc70280bb0705) (w 0x30c31f405982f2 0xbcc02c81510696 0xcfc03d8bf30ffa 0xd4069811701de))) (q (q (w 0xf44467801f11ca 0x7b442783d507ae 0x225c2bb86890b22 0xd60e785a31276) (w 0x1665948c451469 0x17e34f874308c5 0x266a032c0910edd 0xd6c29d8369080a)) (q (w 0x2e32013c0fb004e 0x59c594406b935a 0x5c00c898c80e3 0x14402981408133) (w 0x2b61348cd2813f 0xd7205dc3b5150d 0x2f612189c10c92 0x1aac3b0813b0a65))))))) (q (q (q (q (q (w 0x291433640c192d6 0x31604f81b68187 0x31e5f28a131239 0x2472064c917003d) (w 0xf6c42b40d192e2 0x1aea076cacd01cb 0x44451040f1871a 0x44407682c481eb)) (q (w 0x45e2a68a1281f3 0x1a9208dcdf71425 0x2aac13f8109021e 0x21c2084ca130096) (w 0x15346fb8b9f0a5a 0x1a643cc411d8366 0x49e40287fa8247 0x1c544be87230aa5))) (q (q (w 0x2a844744129817e 0x2312097c92911a6 0x35f209dc8cf0f76 0x350c41d413d8d3a) (w 0xb8a0a2c021118a 0x18d20a8c2130422 0x19545404157832e 0x4245f488c282b3)) (q (w 0x1dcc46388bd1786 0x2fc3db8e1315e2 0x12c068417989f2 0x384c0bc81110f62) (w 0x2fc35787b71222 0x12e01984f915e2 0x2114493837309c5 0xed454b4179918a)))) (q (q (q (w 0x21c4536880a8327 0x146c125419791ce 0x64e0c988728343 0x15b20d5cc6d18ed) (w 0x7920dec985093e 0x6f40db41bf8702 0x13820decaf10d5e 0xefc23441db863a)) (q (w 0x31b4135859303bf 0x53447383070caa 0x5b45e18dd510fa 0x1cb4578877f01a2) (w 0x78e4be87c317e6 0x7964638b471269 0x78c0de88dd1266 0x1cb405f8a390b9e))) (q (q (w 0x16120f1c3d317e6 0x2f342708d95098a 0x249c4628373063a 0x222448f891d11b6) (w 0x1d3435783d303c6 0x2fcc387872d15e2 0x2c41a241e385a6 0x114c04d817b1052)) (q (w 0x13e40b680790ade 0x6c42cf819d1416 0x1c542e781e3000e 0x69405f8a271472) (w 0x2ffc2aa873880f3 0xbdc6de87cb00de 0x239c58c85930ff2 0x1ab465680d111be))))) (w 0x2bc43bf86af034a 0x1e400f809502a2 0x37cbf30df2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,1761313),(5,968361341596344458),(6,98967590600851),(7,657604719695413264),(9,136903090692231),(15,1425454),(16,123707273224246),(17,14698537099),(18,1008924524702572689),(19,7261870236195220250834057556320294),(20,15100780689),(22,409860003831472150),(23,15101132957),(24,96722773211589328304013344),(25,14362787926),(26,128649974784033),(27,1035951070201561121),(28,123708950954017),(30,68725584125978),(31,32989308600346),(32,1441184320109928477),(33,2176927492972508094490),(34,589421233734336549391709442841101262397458),(36,74960263707529947862417439),(37,37222805977165799085288116127361400863),(42,13208413748962376736809),(43,1035928528602734689),(44,968323949811458074),(45,38882434044070280378295419985736187922),(46,8043492070644423024695),(47,262470491963684835303855570950),(48,123705662341153),(49,270248416054075421),(50,123615579906890551015989263),(51,8389599291),(53,170158797759894530105953503904390208618523),(54,319901816720906870535249776034878350155790),(55,5030609577711653627380856634212383),(56,409845160357314579),(58,837756402578964513),(60,614088083216754593191776870431),(63,963203790936997240536834424849),(64,57494912166266088324436131545224568858),(66,1445724207648178236),(67,4464521941236517888031),(76,58830784421895),(77,123155906527265),(78,56826413423925238221193362),(79,58830448975883),(80,1013430323286081569),(81,1008920128266493985),(83,113648177637759674756169784),(85,58830852251686),(86,1360118426701742121),(87,8670956121173276352647),(88,1414190210337841178),(90,265742616799428630),(93,562982392705581081),(94,7261870192064704909931283600498710),(95,416),(96,15532703494002704834582),(97,62476170260686007848159871007776432162),(98,86442144147048117584379915),(99,8265123178124996247574),(100,136903157686318),(102,1008908581716566049),(103,8389492795),(104,8265123232001669980187),(106,309514329630138465305336471574),(107,8389599340),(113,1008921229388922913),(114,777458384895053158769477689390),(115,1058466322848080019),(116,14228750536),(117,68727262249020),(118,6369444170411205283234907274199062),(120,9187293788211378331798),(122,11437373171306787553311),(124,3501638963918589197451748133893927149794230303),(132,138851823021309267479844529586994787074058),(138,212942008510136900825406062598),(139,66526963752992),(141,74961665921324612059611168),(142,5030592244737567328719309455958048),(143,2040039),(145,1625818158386462726),(146,13892722734),(147,510074821204782921262379040799),(148,37782843023093190155943968),(149,8523382168583600005267),(150,1121523312889266344),(151,708167595791415033260014829599),(152,544983939262373913),(154,14698479773),(155,96723216208175473514856480),(156,986402131404865678),(157,8634058111276234170422),(158,252563344724350982228952563718),(159,708163969013848118374596821039),(160,58830449360938),(161,103371201177208931308200006),(162,104580385413383373074120735),(163,12214255649),(164,12618036867212570648598),(165,127558450053296),(166,1116994974383554617),(167,55616380669045303061651592),(168,166029410197518),(170,123705595469969),(171,940939006552516678362864033821),(172,309521583185087678829344251930),(183,14942272559708702466054),(184,409860005375066123),(185,143611321533501596293037899782),(187,222846737750257574251306500102),(188,614084152658035067495995891743),(189,1711436585998581819),(192,8670956121173276205203),(194,3624255521),(198,1058470171944542378),(201,9150404802557497311262),(203,5030498143158111526688189019537422),(204,1302574),(205,436943330464079867606855939024829863378959),(206,1008908581716049953),(207,950359037580492934),(208,421967084667289578646179748031015021772834),(213,7870367245625387193277372285861920),(214,16711999669),(216,14362001441),(217,14362820694),(218,1288047087694594070),(219,1288047087694594062),(220,1288047087694561294),(221,856757880895007686586643243027),(222,104575662474886722212847642),(223,1441218405171699737),(224,127008694264015),(225,96722109187342873920225336),(226,47834259308566),(227,1040451924339015837),(228,29319698144468330805977110),(229,15101288648),(232,10551929455767118389273),(233,123709756268697),(235,8634085119684489592865),(237,53175407677985481763499622282350034960),(239,511805451490984383320660867154115488522274),(242,96722330530237014933463072),(243,14228791441),(244,1116978479159509025),(245,123708950970525),(247,1067450426854957088),(248,255045873156951779398740230154),(254,7637668203529170501777),(256,1121530462063968462),(258,123708950945945),(262,1679409),(268,91819019944070),(269,94018043199622),(270,15905824827),(271,124804368777350),(272,123708950962329),(273,14905419600110310195234),(276,99515601338502),(278,936862535235395729),(279,136904701255855),(281,1117015867252506713),(282,8264852994036614610977),(283,194620672491619),(286,11878760480),(292,57494911834459769715213033577667354650),(293,767611684168065468537604784168),(294,10847144912192706764806),(295,117270416733627991049125920),(296,1040432130579177617),(297,1044962122311065775),(298,1040455772629491847),(299,1035951623783432392),(301,1062978720111353899),(302,569518310358178057068311076896),(303,13355924648407215857675),(306,1612345298024603689),(307,981870488995717147),(309,3758489632),(312,9187532518028922503342),(313,1116978477548183583),(314,8523413684433464967302),(317,145657469609199642671983077534381105168402),(319,15052993577442018517068),(321,136904701509805),(329,1414163272303001611),(330,247605539200129040543652315146),(331,10994736874783114616842),(332,10994736881380184383498),(333,17780452830676257372643791779796344850),(336,6369290704535133238451958136061982),(337,1058470171138973835),(339,123155503128600),(340,8043496572600890507354),(346,32947139636544433304174626),(348,386577385977468425090158194705497311125530),(350,8486484175187554713800),(351,1837526379173314600),(354,247611886318976968973818789919),(355,17594266632206),(357,15201053931985522917401),(360,18136064266755552825303066),(371,86871888756769),(372,581900130853547722569569075361),(373,123708481191966),(376,12987516713378261499920),(385,93696215596118192817561625),(386,15100780697),(387,1441218405239021600),(391,247603725516224686323537100806),(393,123708950970513),(396,2515283741154743727621145616498722),(397,14351832620417824284678),(401,11289668611578937106450),(410,6715331001493094449206),(412,136904767307808),(413,16617317561419300461217300369379508230),(414,4026925088),(415,5866771764703640297614),(419,102266795655222),(420,17377065107396725235215872413134773559489896203139951542550534),(428,16926990841650492131721238),(431,136904701657262),(432,116562259992721),(433,1558295504352665631),(438,123617129618052973334986786),(451,1121512869341003952),(452,1121525515335508175),(455,3357699267572028227610),(456,16711491737),(461,792372901218956279758641651726),(463,71952335094390630085134960507564015639),(465,247606143921333798935885725702),(467,94904624852840169098043423),(475,1414162722144362522),(477,136129065503743931046655107892832507150342),(482,2515266397298923014271456770277404),(485,1008908581581832225),(487,26297162157928485549760538),(497,56829182271842393012879949434601021458),(498,4026990640),(499,175925887434784),(500,960756330244797695200460029984),(501,175925618933792),(502,10551947481160811274251),(503,450639494108667310295430193177),(505,129756600598673),(507,1769969634775760968),(510,136904298799280),(512,2089335806503787954654319904808966),(513,123705796829329),(515,16617195862012337906097615151594356742),(516,463920795304517711),(521,12027664488512367419398),(522,12027736546106405347334),(523,12027736550504451858438),(524,463918595677175822),(526,1058466322848104590),(529,86871082541087),(530,127007486197961),(532,777520038636113978410867761199),(533,13651113089833116254247),(534,8523413693231168536719),(537,465561775366858299094801085315851365924895),(538,93698613920545754631823398),(546,711647914283884559),(548,129206173671594),(550,4464382314254637989914),(551,32439284351002),(555,1049465170840576134),(556,503677388511116228506872133475945861709858),(559,12175256455500821782538),(560,262473514573408822846990909450),(561,12175328519691929477130),(562,15101288608),(565,129207314784426),(567,1062978718434410635),(569,9187528000682312695886),(570,8670987648569691291822),(573,127007553036433),(578,1630361895557537869),(579,112443752373287389384572978),(580,113813212414094),(581,15905824889),(582,579425459922202545380038082736),(585,128658431148204),(587,1396146123604934675),(590,4828538781645542729975934202902466387494838290),(594,1504246261309063238),(595,1504246261309063182),(596,1504246261309030414),(597,1504245711217672206),(598,8670987639222433071242),(599,123709756219537),(600,1441182670641324064),(601,1008919576832491553),(603,15100805277),(608,53331616178208),(611,2535600812172690388554471153336337),(612,2176968032515577339926),(613,487304289940056460222226387314046782455842),(618,6288161063098064325695458599387167),(619,136905037045961),(627,4611951761595419590678),(629,7600878292668978028559),(631,10551929453568162258958),(633,247614305056154502556540813318),(634,247724370401951767),(635,3189129079498501617188107814150684140422447110),(637,6510215197),(640,12470404365078758055954),(643,136122750940485778154724214206602305159174),(645,247617327223034997203731161110),(646,7626485623293390492850671692644386),(648,15089887040847741313058),(652,32439351566374),(655,450647957179610338971116322833),(656,614036093244564480353424850950),(658,61478782627287066269870273448305115142),(664,9150512881256066441231),(666,1540279456911376406),(667,1540278906820018198),(668,15503909071),(673,74961665669069155716038686),(676,9150566931048664883227),(683,15052993577442018426905),(685,123708950913169),(688,297135835857889432578000748568),(689,1612415116274950179),(691,12987052816778589241376),(692,190221619183690),(693,3357676734178849406990),(694,190221619118106),(695,1558295504352788506),(696,391858252256043039),(697,129206508986507),(698,15705137307),(699,1053965468711075873),(700,569520124632220564321810636822),(702,981863890114265121),(705,1472695771055865862),(706,827030392371196752716760342545),(707,123705662570529),(711,563013731606028348),(713,12987052816778052313120),(715,15237947467412143800407),(716,10551749296938616569873),(717,9150598484837520367673),(718,118211392823431),(719,1008926173902356513),(723,117279012911864392695742502),(724,193520556769312),(725,562999985227391007),(726,463903200970727471),(727,1666395640378646583),(728,981886983817388059),(732,1917155),(733,1884387),(734,120410953310358),(739,118211392708743),(741,1414162721943052317),(742,69823103931107737904537631),(746,113652235457531251960594505),(750,1040449725651321031),(752,15235342503),(753,127008023109782),(754,981871590655082529),(755,4464634540573118095392),(756,8671005660219421343883),(758,57491565236875167558595542488952487942),(760,1621353597059530792),(761,1621361843598065704),(765,792375319070627035314632597536),(766,136904701190297),(769,123705595232272),(770,6714970653592272502815),(772,53330273763357),(778,14351922699557398528015),(783,1062978719843696715),(788,1121523315976618190),(789,1639378441399271468),(792,1058460275534192779),(794,190221619224602),(796,7890052946971171092316472484290583),(798,1062977069301235857),(807,11031603344631304355874),(815,203426094538802),(817,26391433527334),(819,569517102945257196904988704902),(822,1693419988130267224),(823,1693419988130267192),(825,1040445325590577175),(827,136904768422005),(830,7870342540318794055723833295683618),(831,11806479189566281744401),(832,208915598835820),(833,1711436585663037500),(834,208915598835772),(835,15201053931985455808537),(837,424),(838,1013393482733314071),(839,1585335794821365792),(840,199018853261347),(841,123708951314574),(842,8707800018041639993376),(844,1751918947952836614),(845,8486466158039661658246),(846,1769933346462318598),(847,1787947744971800582),(848,14315123789751604543522),(849,1823976541990764550),(850,1841990940500246534),(851,15089887040847405711394),(852,4612231007314519752736),(853,3449143),(854,355810211233259546),(855,3514655),(856,3547451),(857,4612231007312640475167),(860,3481873),(863,3186971),(866,3318043),(867,61964384938171274156474513),(868,3514653),(869,4026990624),(870,3383583),(871,3578934090167539179542),(872,12322780866295170981919),(873,1396146123604959254),(874,1117015865104793657),(876,14499591230488700059682),(877,31738066224962816346259490),(878,14794739135668052885538),(880,3187043),(881,7785300018),(882,1441220604195176480),(885,3186987),(888,1040449724912812182),(889,421969577030705656456758333513648002187274),(891,463901001343385614),(892,3547439),(893,247603725700719154157431570448),(894,391843406298734606),(895,3186995),(897,3350835),(898,113808983597131),(901,1040455773166624934),(903,3547447),(904,614054529363309102598229131288),(905,16617317556468447920791208574851399698),(906,3416379),(907,30239791251481),(908,435578046205519662110949182453532078579718),(910,123705796837406),(912,118211594100883),(918,3547457),(919,4464634536726706454560),(921,4464548962834349219872),(922,1787984033285242952),(923,264949393471234821048244518918),(924,1837523629186318408),(925,3285329),(928,1612416773058781282),(930,3318091),(931,7785431122),(932,86446239720617418101612566),(933,1012721393541430119660534218762),(934,3514703),(935,30789479899153),(937,3318099),(938,3187027),(939,14351814606019314769930),(940,1035908187906162790),(942,65894058065251029718655002),(943,12618117929806504124441),(945,3514711),(946,1747451636638908488),(947,14942272545964605792262),(948,2150187987074900111955261881860128),(949,4612172457220426514492),(950,8043600154838469697559),(951,15089702383366206349318),(952,7932775541672294039566),(953,3514715),(954,123155906756641),(959,3514721),(960,1116972981198831736),(961,1053968771675086944),(963,1441220604195176496),(966,75264303177572999966736414),(967,1679536),(968,3449191),(969,927827290380050463),(970,199018785882147),(971,1396182408629755942),(976,29922832695026112912244742),(977,3416427),(978,3481963),(979,9187528007279382462554),(981,684626311486234648),(982,299613227610234533879222730786),(984,10551929453568162258970),(985,3357640720225304567830),(986,1116992773615460380),(987,3416435),(988,3449203),(990,409870999954382877),(995,411077715827796721407849408258558233034758),(996,123709018054809),(997,563003285842886688),(998,14942074387581001416719),(1000,247605841542286926641138581510),(1002,1855551773738803260),(1005,1058459725644046478),(1006,3383667),(1007,67707446668599122955862038),(1008,420),(1010,136905573720217),(1011,8523413693780991590574),(1012,517249968935709562550014946640786325102626),(1016,940872213068874027727380422728),(1017,128658431410379),(1020,1072086298937728802744458010638),(1022,8782530964222715566986650928168974),(1026,3689560502618242146321),(1033,136903493329049),(1034,472926894779105337),(1035,1035907085977788447),(1038,32947139636544433706827810),(1042,130869909533786226404089873),(1043,247723820377620494),(1046,11585118278274758623263),(1055,143617366974359995321851920390),(1056,1531950),(1057,111834272372428192084607026),(1061,409868250168680467),(1071,1860004240370647054),(1082,1058460275534569670),(1083,113809922727967),(1085,819735405792378934),(1087,837749804301860922),(1090,8634112141279569002526),(1091,5756032695184392445980),(1096,2176931999320511864846),(1098,114860719424487787185266717),(1100,1441184320109936669),(1102,123155906789409),(1109,86445059002895917297958926),(1113,118211392749703),(1114,136351656902713),(1115,74960116147105199498666038),(1116,481918149437308975),(1121,409860003831472142),(1132,8265105217604838694970),(1149,309514329630048393312789061646),(1158,16711999545),(1159,927828394858102817),(1160,203424282624101),(1161,10670751777),(1162,1585333595798167584),(1163,136903157735593),(1164,130304208887976),(1180,1035926881885814886),(1199,2213820975621899239441),(1201,94906506713487256108621874),(1203,129207784399021),(1204,175925887369248),(1205,3449209),(1207,1585335794821431328),(1209,118211393020039),(1210,1441218403963764753),(1211,8486484160886587252763),(1213,1666400588180938805),(1214,413),(1215,11806461172968749006865),(1216,66528238829624),(1218,6510215200),(1219,53332220182560),(1220,3383611),(1221,3481959),(1222,58830784872486),(1223,15705374928),(1224,118211460325511),(1227,3547423),(1228,11142297321521979711530),(1229,13208990254245236752422),(1230,129207784562893),(1231,114363101986887),(1234,136905037054153),(1240,123155906691105),(1241,1396182408629731366),(1242,30789479956497),(1244,129207784546474),(1245,136903493353653),(1247,37782510797050629058805791),(1248,108202661326189092844003375),(1250,15101190304),(1252,986405979695562898),(1253,13872496542763081728041),(1254,17594266599438),(1255,176480005857340),(1257,129756265054353),(1258,3383643),(1260,708167596529302768272017711126),(1261,126458267345102),(1262,80273610948732),(1265,4464634533428104454169),(1266,792729752825872427),(1269,8486322008206566809616),(1270,32989308706842),(1271,3481903),(1272,8486511180284925698087),(1274,128656753631374),(1275,1012672735531866478068896120864),(1277,711647911263723535),(1279,262473513392673069347169959946),(1280,69519064483545852848431127),(1281,927828394320977935),(1282,123705662603297),(1283,355810211233259542),(1284,3383607),(1285,1117015863494377505),(1286,2176931990524217401358),(1287,12617969311018801094687),(1289,6510280736),(1292,15385147571206043164754),(1293,463901001410535438),(1294,7600896314770914394139),(1295,2213825479221526577166),(1297,9150593984536427307062),(1298,30790016974870),(1299,3416445),(1303,129207784284330),(1305,1414163272303042586),(1307,2213825487468333629454),(1308,3416411),(1309,31738066265495212992593954),(1310,113652309244507546731610184),(1311,819742001720664094),(1313,1441184319908610073),(1316,60149335690997480485543961),(1317,1035947767908458579),(1318,12483526717),(1319,68722698223645),(1320,136353267228750),(1322,11437229051170372370439),(1324,16926990841650492131688462),(1325,26296202859679909463449614),(1328,1053929181136314398),(1331,67133518578305132504567109716080394274),(1332,32989308665882),(1336,118211795427475),(1337,68727597629496),(1339,10551803340134145040406),(1341,1116994972370288697),(1342,777501306705948902544131424303),(1345,68723436568618),(1347,32989040082969),(1349,208915598876732),(1351,58830784905258),(1352,563013729122713632),(1353,837768498281513018),(1354,8486484158686758821927),(1356,3039543),(1359,66527433523256),(1360,86441553801713007995387935),(1361,113812741693455),(1363,810742502202261534),(1364,8523328107792261324935),(1367,136903426154641),(1368,8043708259925788049435),(1369,2028466290842674116885172300431366),(1371,6862832853051513225232),(1372,136350046003230),(1373,981868288160776225),(1374,11142315338119445266446),(1375,1117021357562339383),(1376,1630414672786972770),(1377,86446239720617418101612558),(1379,7870322672225898957079418149060642),(1381,113812742217870),(1382,1396148323836420118),(1383,522471438952317002),(1384,136349642858551),(1385,9187527987488173162550),(1386,9150639005139001606187),(1387,127008761258150),(1392,1414162722278686746),(1393,12212194965348715659298),(1394,1013429777154179228),(1395,13208332681418425950255),(1396,1441182120080048145),(1397,129207784136843),(1399,1053968768856514614),(1400,428),(1401,1053962167894270027),(1402,14631379100),(1403,53331615801361),(1404,129207784300717),(1405,1396148323836420134),(1408,810745250310135838),(1409,3948067150369521066031),(1410,1008921229388414992),(1411,1116992773749678110),(1412,1378133375638200343),(1413,8043483010116975058958),(1414,128658364440777),(1415,136905037242544),(1417,8486430102296889712670),(1418,5829873738865894187050),(1420,1585320400450592800),(1423,68723436552224),(1425,1558298803491651610),(1426,1058466323049865370),(1427,86446239585456102966550542),(1428,17594266632214),(1429,8389599292),(1430,13355929156955920621615),(1431,927840490828922958),(1433,6107619354),(1435,108206941466276127396651106),(1436,96723215973965194959642656),(1437,409845160357371918),(1440,1058466322915647630),(1442,66524144861216),(1443,11806479223651947700256),(1446,1914056233065988110),(1447,1008893183318556702),(1448,544988887132012576),(1449,16711999605),(1450,17044175241230),(1452,481917599413035034),(1453,16712007892),(1454,3800385095994014294027),(1457,4612095878432226017311),(1458,8265069173412978876431),(1460,8486430115490425069607),(1462,9150422813659485626426),(1463,12618036865563303231567),(1466,515043206896254627164032450700),(1468,6715263390866586460175),(1470,120410617782426),(1471,481918149437284378),(1473,4612167936026800947247),(1474,544988887064903712),(1475,14020966784797604536352),(1477,1116992773346951200),(1478,563003285842837578),(1480,963870386419859479),(1481,59380809392170),(1482,1441220603993653277),(1483,1116979579207491614),(1485,1121525515335106733),(1486,1117015867252736089),(1487,9150593986729276547159),(1488,12765628834200219279389),(1496,8634112156669644849190),(1497,1058448728380383377),(1498,1040455772629557383),(1499,886435798775119776134115835951),(1501,1049465171444646094),(1505,8043618185727237677083),(1507,1117015862554853409),(1509,114363102478471),(1510,32439351566358),(1511,11437373171306787553299),(1512,96723215838844014482128951),(1513,1035946125889749192),(1515,8486466158589753508040),(1516,9150598470542459920441),(1518,343),(1520,1053968769124950074),(1521,16712106215),(1522,50033685356566),(1523,819754099772031030),(1526,14430126103),(1527,891425031574011810672575840326),(1528,91277847448039477437923375),(1529,432),(1530,1837534625711849512),(1531,11437373169657520209951),(1533,14905446625006609326090),(1535,15089999657227509891106),(1538,5903674260600472608903),(1539,10551893412126692425745),(1540,8670902071378999722038),(1541,1013424825727049743),(1542,136904902574249),(1544,127008022642823),(1548,126454307012669),(1549,1116979579208007713),(1553,4464521941234638626841),(1558,203426094669906),(1562,119861197529289),(1567,16711614581),(1568,16711065657),(1569,1558295504352436253),(1573,13651072556336153288754),(1575,10551893412126692392977),(1577,13208990287230585585702),(1581,7600878300365559554063),(1582,136905104203985),(1585,1116992771535577142),(1590,1441220608355901472),(1591,32947139636544433371283490),(1592,127008761372873),(1593,1499182),(1594,1711543788650274848),(1595,14315123789751940145186),(1600,118211795673235),(1601,127008022667399),(1602,2040009),(1606,129207784661197),(1610,13318999609771288756258),(1611,127558450012336),(1614,10551803340134145040398),(1617,14905419600110645796898),(1618,1441220604195110944),(1629,15100805265),(1633,1540278906014392339),(1635,11585037196439035723823),(1645,108202698242195238399959087),(1646,584378731421040985658298343599),(1649,968388282986668167),(1651,1116991675178483832),(1654,128103306305670),(1657,8523382168583599734931),(1660,16443400372),(1661,247606446115881703097323814922),(1663,1819518574713471015),(1668,71032878391039350506381512),(1679,7896044219949998620695),(1680,963870386016215063),(1684,9150620988537844391975),(1685,127557241798801),(1686,11437373169657520111647),(1688,53330340937759),(1692,711652309847171095),(1699,1035914785915191329),(1700,12322888959833724805134),(1703,208915598770236),(1705,747805852612901954708832616486),(1706,136903090577553),(1708,1040445877024596103),(1712,539769060099315557196938428422),(1714,8744815151213861757070),(1715,108807751456825608640258088),(1716,1612416773058781222),(1718,108816532174561988472799270),(1720,1639378441399263276),(1721,86441406191725022686732313),(1722,16712007737),(1724,123323642009937538569273382),(1725,59485386955573298366970991795922845730),(1729,1558295504688332826),(1730,86441553765684210439553055),(1731,1711436585662947388),(1735,1117021358502240355),(1737,16711999672),(1747,13872496536165609562167),(1751,1117005969499996217),(1754,7859141725703172726934),(1755,13651032017342168522807),(1756,13208350699117684908079),(1757,7600896314764337471503),(1758,86446239720618523787264014),(1759,9150548933144977547322),(1761,6862891436128740794384),(1766,5801279234161443803774831741747232),(1770,981886981669904411),(1772,1053944575707963435),(1779,7896044216647773003834),(1784,8486484144393913065499),(1787,9150593984536695742522),(1788,981871590654828571),(1789,120410953146515),(1791,208915598876731),(1792,8671005660219421368459),(1797,1035914782559707169),(1801,24830951459),(1806,8486488680436583743688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c40ce84f906c5 0x2fc51c806f000e 0x179c126406f834a 0x1b9c2f88657075e) (w 0x1a743cf873918ee 0xbdc00d86a50d32 0x118c00e86d083c7 0xe7453387450d46)) (q (w 0x78c55e822585c6 0x5a40b282f705ea 0x130435689d90736 0x167c46d89270b26) (w 0x544037891f123a 0x1be403c801f012a 0x1abc3a6877f0e5a 0x2fc5788bf30f6e))) (q (q (w 0x1be24d85cf034a 0x19bc1df855f0db5 0x29ec365826b14e6 0x25f43e1887d1036) (w 0x2a2a03cc8e70caa 0x31b403c8305149a 0x2fc3968a2711d2 0x1bc2e788e717e6)) (q (w 0x25441da8a3280f3 0x23244ff422791a2 0x2c54365831704d2 0x29344b1833d00ba) (w 0x1a32115c0bf0e2a 0x45212cc021060a 0xc84303813b0702 0x8ac02e86cb042a)))) (q (q (q (w 0xb412c8a4d12c6 0x244045816d0d5a 0x69405f87151186 0x1c5400f83d3044e) (w 0x1e40b680bf0d5a 0x32ec211407980de 0x1bc0d28079039e 0x70c182876c80f3)) (q (w 0x231418e8373144a 0x2fcc39688db034a 0x2c2c01487fe8277 0xf4c00f8095100a) (w 0x70e46d891f1112 0x17940ec83051045 0x70c09d422b834a 0x1bc03c89270456))) (q (q (w 0x1e61da844c80df 0x4ee0d2822b0b3d 0x11440848b050971 0x244427c8d831c26) (w 0x22404185e30366 0x28e43db80fb00f6 0x173c05f802d1186 0x1144349410982da)) (q (w 0x7a0e1c07b1b06 0x69455883d30eba 0x156c40d425980de 0x20143af82778fee) (w 0x9e6578876311ce 0x45c13ec5390365 0xa7647388dd0503 0x1bc1e9801f0212))))) (q (q (q (q (w 0x70c461410984b2 0x2444709827902da 0x13e405f8a390f6e 0xf4c00f81c10366) (w 0x242a084c2590212 0x235c48488c1168e 0x53453988e88383 0x8145b641c391ce)) (q (w 0x310c5078aa1107a 0x6cc02584f9028a 0x1d8c39681c10a72 0x2bc45f98a390d5e) (w 0x1bc2e78109017e 0x23746fb896e8097 0x81659186d48213 0x156c48e811d1425))) (q (q (w 0x1ffc26f86871046 0xf4c00f897d100a 0x22240d285390366 0x12c47e8927123e) (w 0x10fc286411d80de 0x2e7c6d3856704b3 0x249c1b98889123a 0xc14343882284f3)) (q (w 0xfac1d8827909b6 0x1dfc39187c3060e 0x5e45fb870d1412 0x23f42e785390366) (w 0xc74493837300de 0x12c46d811d118a 0x12cc18287928097 0x206a08ec1a5121e)))) (q (q (q (w 0x18d20bcc19d060a 0x17ac05387c313aa 0x34317830b0c7a 0x4640a98369070a) (w 0x73c2b9823501de 0x1c0d884df1ab2 0x36505877504a2 0xed40068b7f0aed)) (q (w 0x27141e9801f0136 0x73c0ec817902da 0x21dc0d284230276 0x36025806f023a) (w 0x26c06883b502b1 0x6c40d2819d1416 0x206a0a9c1e1000e 0x54c2ad8c1b010e))) (q (q (w 0x4ec00381b103b2 0x1bc08e81a50846 0x36025800d028e 0x12e1e986ad003d) (w 0x12c47f406f82da 0x54e3ab86a0810f 0x37da0acc0291405 0x153413e41798a72)) (q (w 0x237457b87f684a3 0x78c112427991ae 0x2bc43a6816902ca 0x2fcc37c8151139a) (w 0x130435682f505ee 0x155c2d441e38b26 0x89658c83790d4e 0xde41268ca3146d)))))) (q (q (q (q (q (w 0xcec2d4424d86fa 0x1b94395877f1632 0x1a7435186e7049a 0x2caa126c3b501fe) (w 0xaae474827d949a 0x23a46368c6f01ad 0x1fe426082f705ea 0x23741e9801f1b76)) (q (w 0x237c43e88d711ce 0x2fcc3968607034a 0xb0e63a87108583 0xbdc17a86e5049a) (w 0x281c04a889112a2 0x5a40b283d3003e 0x226c48489330096 0x1cb41a685cf127e))) (q (q (w 0x9364be87cf17e6 0x78a172c2d7007d 0x25f43bc890b1286 0x1be4396839b00ce) (w 0x6ac58f41e397e6 0x2404440890b0636 0x24d20d5c095011e 0x6ac0f182ed80ce)) (q (w 0x2c7a0f1cbf30e5a 0x6dc48583b505ca 0xf4c00f81e30096 0x265c3db82c1049a) (w 0x15942e78bf3017e 0x1a2126c607001a 0x2e458c86b50566 0x1ae43bf87570742)))) (q (q (q (w 0x1ca439581691312 0x32940cb8a1f0e46 0xc742628a0d076a 0x2344405853112a2) (w 0x234a034c1a51136 0x1a405ccb1f168a 0x1a405c890880d3 0xace3ab807e80d3)) (q (w 0xdac38d86a10d5e 0x39617e82fb01ca 0xa5c160c6a30ddd 0x139c4df810d052f) (w 0x65c0b4816501ca 0x14c44a8831d05f6 0x24fc44d88d11016 0x1d342c240e5834a))) (q (q (w 0x65e5f98af1132e 0x1ba45338a990495 0x14fc28489dc8497 0x92c35180471822) (w 0x6cc07d8107021a 0xbec17e8a5b14b2 0x250c406831d06e6 0xb962e788d3113e)) (q (w 0x34172806704f1 0x93413c806901ca 0x6bc27342e58c0e 0x13ac222837300f2) (w 0x1a407281a505ca 0x1a6303824d04f2 0x230403cc1291215 0x93430380691202))))) (q (q (q (q (w 0x1954548406984f2 0x24d436a80e5876a 0x201440542e59266 0x78a17fc93f1136) (w 0x78e35680bf0f6e 0x78c4808881024d 0x9e4172806905fe 0x181c00685650b9e)) (q (w 0x2d144734069849a 0x15641de81de824f 0x25f40e186cb0f86 0x23a432a814d10fa) (w 0x22f446e812711ce 0x77e12685cf024f 0x254449f86070251 0x18e4563427991a2))) (q (q (w 0x1b2c54183530df2 0xed413c8a0717e6 0x24244688951063a 0x3aa13cc93f1136) (w 0x1b9413486fb0576 0x19544e78c6d194a 0x232443c88d3076a 0x214c378813481d7)) (q (w 0x172c11c80fb0366 0x26244d98acd17ee 0xc741f587231412 0x98c28c42e586e6) (w 0x2dc1d883af0df6 0xbfe4a1889f06e6 0x98c15786a30495 0x26cc56683a10036)))) (q (q (q (w 0xc1c3918a091312 0x173c0b4816505fe 0x227c1b9831d0c0e 0x22c14b424b9286) (w 0x1abc38a81b715c2 0x98c57d870d0e0e 0xebc083810d0df6 0x92c22683590762)) (q (w 0x181c44f894305ca 0x3941b9831d016e 0x15940f180eb06e6 0x2dc0ef82790c0e) (w 0x173c006824d00d2 0x2de1da8a9080d3 0x1a46d78a511216 0x9fa034c24d03be))) (q (q (w 0x1de43b780e59632 0x7244be8b290122 0xc4402440eb939a 0x1784073813506ce) (w 0x2aa425a87810836 0xf4c23a847109be 0x1405940498046 0x257c0ad841d1392)) (q (w 0x8c23881a51016 0x292441741c9803e 0x1245a084b5173a 0x11c41e981c909be) (w 0xed429c81b31266 0x2142024c8e712a2 0x106c64e81df826a 0x137c5a084b500f6))))))) (q (q (q (q (q (q (w 0x1c8c36683d30392 0xed402483690dca 0x11c4473853912a2 0x24d403388dc8093) (w 0x1a400680490502 0x44436781de8093 0x24cc29c831d0366 0x109402488e711a2)) (q (w 0x726034800d08e2 0x234a0f1c1351499 0x78c2a686a90e66 0x109402485390366) (w 0x724034800d08e2 0x24d408884e68393 0x231c36a85390366 0x12403481c911ba))) (q (q (w 0x1a608880c08093 0x52a025c04b1215 0x15fc2fb8a4d047a 0x12400681cb0af6) (w 0x11c421281ca8093 0x6940668a0a8183 0x2f320e4c0490297 0x71a0f1c6d50222)) (q (w 0x136425a41c788e2 0x28211ec1350836 0x92e0d280a18afe 0x1260e4800d0092) (w 0x22aa0e4c2ab11cd 0x29f4595890b012a 0x1abc35883d3003e 0x29340d28af117e6)))) (q (q (q (w 0x2cac469424d8092 0x1ed40af8a33044e 0x29345f986cb0d62 0x23720e4c24d0392) (w 0x2af2126c8e7122a 0x9e6484894d012a 0x24544988b651579 0x1de437c824d04f2)) (q (w 0x8e400f897d17e6 0x17dc56b81b304a6 0x9362dc81a518e2 0x3aa129cdf70385) (w 0x226c46889330222 0x24540f24279927e 0x1c8c3bc81c104f2 0x9340d9825312fa))) (q (q (w 0x4d402485b918e2 0xbb20e4c00d0392 0x7960ce8a0b03c2 0x27320e4c1a50392) (w 0x13140cb401b8036 0x227c4a181da832f 0xdfc37d41db91a6 0x1ce42aa85a8849b)) (q (w 0x1c4213ccb190b26 0x22e417a831707c6 0x1b9413483d3003e 0x1d8c4a883b5163e) (w 0x6cc4be8af10e46 0x2ed43c080d30256 0x3401185b9069a 0xb96024894d11ce))))) (q (q (q (q (w 0x95407d8cf30f01 0x1c2c11c87e706ba 0xe8212ac8d10046 0x141c1d882ff8516) (w 0x2fdc0b4801706de 0x6cc07a87b109de 0x1abc35586b104aa 0x2bc43f08bf3063a)) (q (w 0x239c4a682e511a2 0x16e4006893f1136 0x4ac10c40178092 0x4ae5da80230e16) (w 0x4ac0d98117002d 0x3402485b90392 0x72400b829d05da 0xadc32c8a3a8257))) (q (q (w 0x2d141838981153e 0x5e445e814d130e 0x5e62e7887d11ba 0x6cc14081e3118d) (w 0x1cb409581790a72 0x52c0e4801717e6 0xecc1688040802f 0x1064be872302be)) (q (w 0x2ca2095c10d0371 0x31da032c9cd00ca 0xe6c0a8814b8636 0x6ac5944179836e) (w 0x1abc4be87230372 0x2c340e541ab95e2 0x3400b80490393 0xcbc06d827a801b)))) (q (q (q (w 0x172c53b88c910f2 0x1ed4134815f0082 0x1abc52686cb067a 0x5e5f986b115e2) (w 0x6f2031c3b300c5 0x6f6578877302da 0x1ec0f1c9e5003d 0x5b446183a7089e)) (q (w 0x8665f986b1063a 0x6ca12ac97300ad 0x22c0db429d922a 0xb961e988d085a3) (w 0x11d208aca430229 0x1fc2180c5bb07a6 0x26143e585930aaa 0x23a446d88d70caa))) (q (q (w 0x1f3c3bc88df11ce 0x5b401e430d92fa 0xad2192c92712a2 0x1a0c3b7803f06fe) (w 0x9e41da86e518da 0x247c49486551632 0x1de4391806f1112 0x242a037c97d0f9e)) (q (w 0x15c008806f1bfe 0x25f43e7830d064a 0x31b4058824c80df 0x301c0bd86e5163e) (w 0x24cc49a88ff1b0a 0x34446e888d1256 0x25f43e78723123a 0x2fcc3588af10d5e)))))) (q (q (q (q (q (w 0x24a45a388c4849b 0x1bc19281c1037a 0x25f4391824d061a 0x16f4256406f801a) (w 0x15c1e980030266 0x272c4fb41338b76 0x9e409988bd029a 0x238c46b811b0caa)) (q (w 0x237c43e88e711d2 0x344be87c30ef2 0xbd411282c28237 0x2c7c13483d3003e) (w 0x226c4a889090dca 0x1f3c3bc8723127e 0x1a9a099c34d12fa 0x1a0c3b7837f0162))) (q (q (w 0x9e41da86e518da 0x24dc449894b0caa 0x5e420c81148163 0x254228816902ca) (w 0x7c25681ab0d5a 0x16ec4a1889f07a6 0xd3437c8af10d5e 0x15c00880b10006)) (q (w 0x1de43e78bf30d62 0x1a12001c97d0e46 0x37fc00140b1876a 0x2c2001c97d0f9e) (w 0x4cc001890b14a2 0x31da001c97d0f9e 0xdac5418a070c72 0x1b9458f831d0252)))) (q (q (q (w 0x24fc44d895111a2 0x301a058c97d0e46 0x90c37d86a10636 0xebc1d8824704c6) (w 0x227c18e83071366 0x4564a588d31286 0x1a0c43c837f1039 0x2c641da86e518da)) (q (w 0x2e408a8655168e 0x46c00181c10162 0x25f43e787790e46 0x1f843558af10d5e) (w 0xe006860700de 0x23744998dff1269 0x25f43e7800300df 0x25442d589268007))) (q (q (w 0xb4c09482e48163 0x25441da80b108ea 0x2c6303893f11ce 0x1f2c2aa85590fe1) (w 0x4564be87cf130a 0x236c238848b0c2d 0x237c4748655022a 0x54a08dc6070b76)) (q (w 0xebc1d8804d0bf6 0x2e4469830715c2 0xb408b81b304aa 0x37544a1889f1b7a) (w 0x25f439181a51252 0x1f843558af10d5e 0x1aca099cbf30d62 0x4ce09981ab876a))))) (q (q (q (q (w 0xebc086831b0d41 0x3b4570897505f6 0x227c46981db060e 0x188c142817b1286) (w 0xb4c30b86210172 0x4cc23a84710602 0x181c2dd80b10236 0x1aac4be87cf0e46)) (q (w 0x345f986b10fc2 0xc4be87cf00de 0x604057887e8007 0x131c266406f8046) (w 0x93c06b89850c4a 0x1c0c37f873b04f2 0x12144c240b18e02 0x19bc1df85550f5a))) (q (q (w 0xd341b983070386 0x193407080b10646 0x1ee43d18c6d0baa 0x1cb43bf87c30f22) (w 0x1d1c4be87e1017e 0x2f845f9865515e2 0x239c47288e911c6 0x18aa058c8df10fa)) (q (w 0xc6c44887a905ea 0x2f2a076c6ad012a 0x1144076890b09be 0x2cb40a0880d0906) (w 0xf4c00f8dd9100a 0x227c4a180570022 0x1e8c4a5894f0b6e 0x1d6c28040ed817e)))) (q (q (q (w 0x41c28b86a70432 0x19341d783b10472 0xbcc5128bf70ca2 0xdcc1838afb00aa) (w 0x3b446980b9063a 0x1cb438787910f72 0x253c5f985b70fc2 0x252c4a88943113e)) (q (w 0x2e600680030162 0x3b614586270c19 0x59418b81f10535 0x2b545bf88b902d2) (w 0x253444d893f003e 0x1a8415986fa8237 0x2344113836b02d2 0x3b408d82d307a6))) (q (q (w 0x1abc35887a304d2 0x2fcc05f8b1f0d96 0x25244a68af10b6e 0x2e41da893f1136) (w 0x6ac00680030162 0x3400180b10172 0x237417689328007 0x35c40a040038006)) (q (w 0x1efc24383970c1a 0xebc1d886a70f5e 0x1832058c7e10f72 0x2aa05cc28b0576) (w 0x9ac058826d04c6 0x1a8a099c5b70d96 0x6dc0a08015009e 0xc841cc83971652)))))))) (q (q (q (q (q (q (q (w 0x1a9c11187bf090e 0x2bc435783af0762 0x20aa0bdc7e10f72 0x6da0d5c84d060a) (w 0x3f438c86a300fa 0x1a8437d807f01fe 0xbf4301407f8446 0x1fc402860281fb)) (q (w 0x20c41c0826b01fa 0x29341d783b1060a 0x1c8c44f894311d2 0x3f657886af12fa) (w 0x18c16b804d13fd 0x20c418288531156 0xcf41bd838106fe 0x2bc435780fd0d96))) (q (q (w 0x181c4a188e9034a 0x2e4a07fc00312a2 0x17ac31180ab05aa 0x6f61798c9713a6) (w 0x57c2e5832100b5 0xdfc418830510a6 0x3f4365837b0702 0x3fc4748bf30d62)) (q (w 0xa5a02dc9510006 0xabc02680150642 0x32742e5821305ae 0x2bc4357806314ee) (w 0x1fa07ecbf30d62 0x5b45b183a5055e 0x2fcc3588af10d5e 0x1b9458f8269076a)))) (q (q (q (w 0x3fe4be87231486 0x20bc07f857f124d 0x2c7c07e8851060a 0x3fe49f889b11ce) (w 0xbcc2f5848b0c75 0x1f0c53d826b0cde 0x76e02d897d0caa 0x76c10cc30504f9)) (q (w 0x16c001860701fe 0xc02d80ff00ce 0x2141f340ff8c0e 0x1fa0edc623010b) (w 0x1c4203fc26906f2 0x21441a6815f076e 0x1fc4178305002e 0x1e8c05c811b05a6))) (q (q (w 0x9a435787230d62 0x16dc5f980bf0d96 0xed458f8af112fa 0x226c4a488e7129a) (w 0x16c001800d127e 0x189c36e401781fe 0xc8c52687010d06 0x29ec1b9837f060a)) (q (w 0x35a03fc87d11be 0xefc28a87ad0c4a 0x1fc3658a730cde 0x1ee4636864d01c2) (w 0x1d1c39187c30f9e 0x23945f0897d0fc2 0x1fe32a887d11c6 0xc07f801700ce))))) (q (q (q (q (w 0x9ea001c05b001a 0x2ca453480db062e 0x16e22884bc802f 0x24ba06bc2f303c5) (w 0xefc19e40ff8356 0x1a64651824e8237 0x1c8c63680890f9a 0x328c4b441ab92fa)) (q (w 0x1204029805e83c7 0x1a0a02fcd490956 0x217a112c5c50b86 0x20f41f387230336) (w 0x936474887d149a 0x13bc0ad807b0839 0x1c143d9424f8f62 0x43c2f640d581aa))) (q (q (w 0x1abc20481bb0292 0x6ee57887730ec6 0x9ee0038b330361 0x6942cf80d10006) (w 0x249a13ec00303c2 0x236a15ac9490292 0xad44bb81491bfe 0x6940d38ab11baa)) (q (w 0x1d8c4be87cf0362 0x249a0d3c00715e2 0xad600381b11666 0x205c42681551a8d) (w 0xc0d2827d03aa 0x6ec1154155801a 0x1e440d8856302aa 0x1c3f087b91222)))) (q (q (q (w 0xc13e81a7056a 0x36001811d001a 0x5560ec81dd04ed 0x9f40aa816d0455) (w 0x8aa006c00d0006 0x9f4001800d04f6 0x6942ad8422801b 0x6940f2800282ab)) (q (w 0xe00680030496 0xa0c23d81ad0259 0x69e08f8002801b 0x6ee37c81510ff1) (w 0x2e32048c0910255 0x6cc24f8bd309e2 0x1d8c4c28149139a 0x44559412b95e2))) (q (q (w 0x1dc415e842f0a26 0x10020f2cbd30a82 0x6bc0f281b3021e 0x32140b3812b01f6) (w 0x1abc3b984c30492 0x23a446b8af1130a 0x4ae46f887d11c6 0xf4095816d0095)) (q (w 0x69c001812b02da 0x1c8c5c388da8097 0xc494897d0f9e 0x5940f8404b8096) (w 0x34404341e582d2 0x4ac46d404b8096 0x4ae0b68058810f 0x1b9404a836b02f1)))))) (q (q (q (q (q (w 0x231449481290122 0x25f4391891f11fa 0x2fcc37c8af10d5e 0x4bc09581b28493) (w 0x21c124816d007a 0xc57886af0c0e 0xa01ec04b034e 0x1640d94087810e)) (q (w 0x1dcc357816d0102 0x802040c08715e2 0x13f4379412b89e2 0x1944329812b0366) (w 0x16dc12f80b91086 0x231449282c5063a 0x248c444891f11fa 0x1ee435580870102))) (q (q (w 0xc05f87a30fc2 0xf601e804b034e 0x1d5c1cf86e51269 0xb446187230116) (w 0x344463897d17e6 0x223449588ff123a 0xf6025803d11ba 0x12e5f18cf90a7d)) (q (w 0x276c642878f01d1 0x276c64280e88103 0x202043c5bb191a 0x7c6dd87f905e6) (w 0x21f446f81a507a6 0x1fc4219408197e6 0x1e6c3298bef0b6e 0x379c2a583f70fca)))) (q (q (q (w 0x6cc509840b0a8a 0x1e444748b190102 0x1de43e7874d0ec6 0x238c4be8af10fc2) (w 0x159433288df10fa 0x83444840818006 0x3a41e9801f012a 0x2040018c851c3a)) (q (w 0x250a05cc03d034e 0x1c8c509827f170e 0x5a43a5897d0f9e 0x7c04a86ad0982) (w 0x1abc3c8856307a6 0x2e40d98af10fc2 0x69c001803d0102 0x2af418b81e48103))) (q (q (w 0xed448388b90173 0x6dc17a890b010e 0x2bc435788d71122 0xf4c00f8bf30df2) (w 0x21e0018901120a 0x2a0c01f83170295 0x242c1da8b1f05ae 0x7c043803f811e)) (q (w 0x220446b890107a6 0x28bc2398640810f 0x36d4483828503ce 0xe2c1018cc70742) (w 0x207c1968317075e 0x40c1798a1d02f2 0x22440db80fb021e 0x1abc46b81a5139a))))) (q (q (q (q (w 0x2fcc35886f915e2 0xc48088050ff6 0x7c01f80d19102 0xf404381b307a6) (w 0x1c8c44089010b76 0x69c04088d712fa 0x26940f78640807f 0x12a040c1350bfe)) (q (w 0x331a025c1ad01f6 0xf4c00f8b650172 0x24c43c1801701da 0x387413480e9191a) (w 0x32141da8b1f0dca 0x24ac44681a5126a 0x23744be87230b76 0x24bc5f986b10df2))) (q (q (w 0x69c05f87a3007a 0x331a00bc003007e 0x43c0bc805f062e 0x7c5b287df0d5a) (w 0x69449a83b507a6 0x1c8c495888d0aca 0x1d3435788dd12fa 0x330c5f986b10df2)) (q (w 0x6cc2058af10ec6 0x69c00b892f11fe 0x2c3a00bc03f007a 0xed41b4865303b6) (w 0x234c6c98be3045e 0x27ac55e8808807f 0x22c58c84f280bf 0x13bc048854b038a)))) (q (q (q (w 0x22f4509840b0222 0x237c43e88e311ae 0x2bc4357897d0ef2 0x1c4c2df8486810f) (w 0x1940b2836b0f7e 0xc7408887b117ee 0x1ee43558af10d5e 0xabc19e40658fc2)) (q (w 0x117411f8cfb052a 0xcb45c9860b0156 0x190454986230bd6 0xc2448b83f3155e) (w 0x22e0f388df05a6 0x281c17b86390b4d 0x36ec12186f70c0a 0x23945f0808b003e))) (q (q (w 0x3a40cb8c8d0fee 0x21f447188d7117a 0x1f843c88665034a 0x1bea045ce1d0b76) (w 0x9945578ad3065a 0x2bbc5ad8b1f01da 0x234c46783470fea 0x1e4446688c910f2)) (q (w 0x1bea05cc2d30fc2 0x3b4134810386d6 0x202458f86e50b6e 0x203440388030fde) (w 0x253a095c97d0e46 0x1162097c93b0252 0x2e4c2db81330516 0x1ee43c8894b1286))))))) (q (q (q (q (q (q (w 0x40a0a5c6910fc2 0x2a0c1128269055e 0x52c1da8b1f0dca 0xfcc311812f0d22) (w 0x2e418e812b0612 0x1c8c33280e9191a 0xb4c2dd897d0f9e 0x115c0158b748173)) (q (w 0x2d6c2a080730c02 0xed41f4402b9076 0x252a039c93b129e 0xa3c37b81039506) (w 0xac18e875700e6 0x3ec0a8805f03ce 0x254179815f02d2 0x7c30286ad140e))) (q (q (w 0x1f3c39181970172 0x22c5f986f912fa 0x321470e80e9191a 0x3104326402b8b76) (w 0x242c2db831d0dca 0xac48389051182 0x387404580e9191a 0x1ee44be8723190a)) (q (w 0x3aa015c5bb0fc2 0x44403283b5044a 0x1a9202fc97d0f9e 0x330c087876f05a2) (w 0x102c58c80eb04fe 0x17c46688c91426 0x1abc4be87790ac6 0x1f843c88af10ec6)))) (q (q (q (w 0x8e45b480d680cb 0x3d458f8a8300f6 0x2304485831d09de 0xac0d9808700ca) (w 0x2fc35786ab0f46 0x19940d38af10fc2 0xae00b803d0006 0x177201ec4030fed)) (q (w 0x19629f85410a06 0x17344e68aa3130d 0x24a432a892680e7 0x4c440d40878c9a) (w 0xd601a89308117 0x194432685170a01 0x35e02c89228173 0x84c02682b1052d))) (q (q (w 0x544f6844f020e 0xd72087c1b701d7 0x22e2095ca0716d2 0x1b2098c3170772) (w 0x160c209406d89e2 0x52e088810d020e 0x23c18f83150e6d 0x1f8435589cd06ba)) (q (w 0xabc3518bfa82cb 0x6bc37b8a1b00a2 0x235a0bcc107021a 0x52647188db0292) (w 0x313c6e1419797ba 0x1abc0d28b29143a 0x1a7435b41a795e2 0x195408a4097812e))))) (q (q (q (q (w 0x6b627c8b8c822b 0x17ac20287f30969 0x2f845db88e315ce 0x42608488e883b7) (w 0xeea0f2c54d0f95 0x1f2c5c681130216 0x261447481490986 0x384c578876311ae)) (q (w 0x7be3f087b909f2 0x240c584771391 0xc746db80868317 0x8062848720810f) (w 0x208a106c2370ca1 0x19ba112c80f112a 0xc7432a8afb0856 0x206c0828148845f))) (q (q (w 0x42c08985ec8493 0x236c46b81490812 0x92e57887730ec6 0x21b45308ab90b5d) (w 0x188c30f427b90ba 0x72c2ff898e84fb 0x22c473427f89b6 0x2ca045c1b31b7e)) (q (w 0xb4c1ec40b385a6 0xa56177801e8517 0x12b214bc2d306bd 0xb4c13a42b585a6) (w 0xaee57c801e84eb 0x11d2161ccdd003d 0xb4c13842c585a6 0xa8e151801e84e3)))) (q (q (q (w 0x7a168c2d30fcd 0xfc00f40af815e 0x7e037801e807f 0x17a2037c0070361) (w 0x153453941b18152 0xb9629c803285a7 0x5bc11142ed8a9e 0x2174033887285df)) (q (w 0x1a8a033c00310e2 0x2f3c02242fb8226 0xc260cc80668603 0x1c9451386551b0d) (w 0x252a186cb47076a 0xc861b988e90b5a 0x1de4526800b0211 0x1fdc4be86cb0ae6))) (q (q (w 0xc24190830d136a 0x37da005c37300ce 0x17bc3fb8a9f004a 0x293413c89f705fa) (w 0x2d144be86cb0ef2 0x237c47188e911ae 0x1f42084c37310fa 0xd6c4d980330226)) (q (w 0x20345ae8243004a 0xed40e089431296 0xbdc391870f149a 0x25f45f986cb05ea) (w 0x42418489b5168a 0x2c1b98067069a 0x1f744b5822e8017 0x2d1c39187271412)))))) (q (q (q (q (q (w 0x2c46e892f126a 0x1ec37b400b86e6 0x4260ad839d039a 0x42402183970745) (w 0x26cc1ad80fb0226 0x2fcc54f870f0bde 0x23a44a1894b0486 0x10e1b9806f039e)) (q (w 0xe8a0e0c37314e5 0x3ec08981098212 0x1c3c12189b306b6 0xdcc1f282f717e6) (w 0x15340e0804285fb 0x19c005819900de 0xed417e81988087 0x2374495892f126a))) (q (q (w 0x2c0e7806f0086 0x359c254400b80ce 0x7f400e89090bb2 0x36416b80fb0f42) (w 0x2a0c1ae829302b6 0x1e6c6b6831d13da 0xdbc1b582f50db2 0xd343658b1f1672)) (q (w 0x1c8c1da893f1136 0x2fcc358870f12fa 0x1f843c88af10e9a 0x44c17b81088087) (w 0xd6c1f2835701f6 0x1e02084cbf30e1e 0x6c419f80970022 0x198c484807b051a)))) (q (q (q (w 0x4241f080451436 0x7b40fa8bcf10a2 0x73c003806f178e 0x1c3c3588bd10086) (w 0x34a44be8bf30e46 0x25444a483b50612 0x239c499889b127e 0xc1a680670016)) (q (w 0x1f0c387822e8017 0x2fc4be8bf30f6e 0xd34583886d10e6 0x664008c00310ba) (w 0x29340fd84b68087 0xdcc0e0c6cb012f 0x92a17ec0110016 0x17b4494424b90fa))) (q (q (w 0x85c08581131216 0x92c0438acd045e 0x2fcc387897d0f86 0x1f843dc8af10ee6) (w 0x21c2e88a9e845f 0x2444125822f15f6 0x2fcc3f0870f0f72 0x2bec40d81d3138a)) (q (w 0x1c0e780110016 0x1c3c181824306e6 0xbf4037804317e6 0x16cc27688068023) (w 0x252c1da83e505f2 0x73c1b9801111c6 0x46005804305fa 0x44001819910e1))))) (q (q (q (q (w 0x2ce45ec8cba8087 0x7a2043c3b50dca 0x11418289090626 0x1bc0848bcf15a2) (w 0x25441da8087039e 0x2fcc391870f0d62 0xd340218d2912fa 0x226c001887111ce)) (q (w 0x2c0088949127e 0x19e432f8bba8017 0x44c3e340118cf6 0x26641ae8bcf0426) (w 0xa2a021c3970486 0x16fc3264109869a 0x44c34c41e98b8a 0x90c21a422f979e))) (q (q (w 0xb02125c06f006e 0x84c158829901b6 0xd5c1ad804d002a 0x90c50d899915f6) (w 0xbf61808afa8583 0xca180c19910b9 0x19da184c3690022 0x13c42ec86e30bd6)) (q (w 0x3ec2a0853f080a 0x1e445f9870f06ba 0x144c2b0430d8fc2 0x1a8418d810e8627) (w 0x132415b83af021a 0x2fcc4cb8d3104d6 0xc743f087b903d2 0xade1868032821f)))) (q (q (q (w 0x9f20fec15b03f9 0x2a0c5c680cf050a 0x13e4599816d10ce 0xc7404d806f0b3e) (w 0xa1410e861884fb 0xc8604d821d9506 0x1bc07d810b0939 0x832192c6b10e1e)) (q (w 0x1a8434c878b09fa 0x3ac594420d8d4e 0x4a44398dbd1baa 0x1f844cb87b903d2) (w 0xf2075c31d17e6 0x73c42e807503ba 0x1d60ad8324807b 0xca0eec1fb03d5))) (q (q (w 0x2bc4ee41eb849e 0x214c0f580230302 0x265c1a688730082 0x1ec036404197e6) (w 0x96a036c41d164a 0x56c03641818c46 0x29346a7406d8f62 0x188c0368033003e)) (q (w 0xd3423888e90c2e 0x2fcc4cb897d0f9e 0x19e41a081a2803f 0x3dc538820f00ee) (w 0x2a4c43f81250cc2 0x267415d82a301d2 0x1640ad85b11322 0x12fc06488db186a))))))))) (q (q (q (q (q (q (q (q (w 0x16ec42e801f130a 0x1182036c00b11ba 0x1ec42a28b8d02d6 0x1b403bc03309f2) (w 0x23a44c287cb087a 0x237442e801f11b6 0x126c303834d11be 0x7e2dd8bf3132e)) (q (w 0x141403d87db01d1 0x5e429f887f139a 0x30d402c80270b8e 0x1e445f9870f0c0e) (w 0x238c121887d0fc2 0x16ec16288db0ae6 0x1f2c21e80770016 0xb143fb88db130a))) (q (q (w 0x217400f88e9104a 0xd3443e88df11ba 0x2fcc4cb849b0c0e 0x4a4020401f8b76) (w 0xc740f4860701d6 0x19f2020c7e10f72 0xb412180890eae 0x227c4a58dbd1252)) (q (w 0x196c3f4402d90e6 0x2d3c3e5858f087a 0x1afc3ab817510ce 0xd7435080d9032a) (w 0x27b402e82930426 0x90c17a82f706d6 0x2c7c37283b51506 0x104162802d04ba)))) (q (q (q (w 0x1c8c00f831d03d2 0x265c37c897d0f9e 0x1ee45f986b10e1e 0x2d6a00fc5bb0fc2) (w 0x101428285d90bd6 0x9c2a0853f10fe 0x1e445f9870f0b3a 0x151403540278fc2)) (q (w 0x9c01984f91666 0x1f2c25f843d0c62 0xb1412188db130a 0x237447188e90332) (w 0x126c303834d11be 0x9e00f800b0b76 0x44c34c828d02e1 0xda41868033179e))) (q (q (w 0x90c57d835d158e 0xd3444f894b1252 0x7a45f9870f0df2 0xb63f087b9063a) (w 0x25f43e78723170d 0xb14035c02d0083 0x16ec00f80270332 0xdbc021401f8016)) (q (w 0xcf413589990666 0x9e5f9870f0df2 0x134423382c30c7d 0x317468440438c5a) (w 0x11c430b8c8501d2 0x39c29f406d8b76 0x2bc28186210436 0x1daa03bc02308e2))))) (q (q (q (q (w 0x188430c84510c46 0x19ec33087a6815f 0xa1405740e78cf2 0x4940cc89b0815f) (w 0x5c613e819c81ef 0x6b446d41a38b76 0x12e20d6c8dd11d2 0x11443fb8ab709be)) (q (w 0x126c46e81ad03ea 0x7f44f641eb80de 0x2aec2be83b50552 0x2e340c080ce841f) (w 0x1bc27c831d1506 0xb400381b1041e 0xb140d181a503d6 0x2c00f80f70b76))) (q (q (w 0x2fcc03a8578819f 0x223449583b513da 0x7ac18e802d019e 0x16ec16281a3034a) (w 0xd34005801f01ee 0x72c17483fc803f 0x1d626d85b30192 0x1c6c08886af0e91)) (q (w 0x37e457a8a3305d6 0x16c412688da819f 0xd645f6803281ef 0xda407b831d019e) (w 0x16c4291851d0cf2 0xbac01780e9149a 0x73c303834d190a 0x1d426d80430b66)))) (q (q (q (w 0x664005801f0b76 0x1a34369881a819f 0x2fcc3fb870f0ab6 0x238c42e8243100a) (w 0xba07bc87d11be 0xbcc02e818187fa 0x3dc0168b1f076a 0x16ec162800b003e)) (q (w 0x73c4e240f7819e 0x2a1c17c82768363 0x2934474883d149e 0x1dcc05d822483d7) (w 0x2fcc57887cf0d62 0x7ac016822112fa 0x16ec16280f703ba 0x2c00f81b1019e))) (q (q (w 0x2374015885c803f 0x321470e80e88177 0x227c02f8934819f 0xcc094890b10e6) (w 0x1f843dc81e9019e 0x32343328607069a 0x2c05d831d0b76 0xc74190405f803e)) (q (w 0x17e2dd805f033a 0x17c30380eb0175 0x16ec02f8171003e 0x1ee40f4807880bf) (w 0x17a03cc31d0fc2 0x4361405f8332 0xa4c085811302ea 0x2fcc3588a2514d2)))))) (q (q (q (q (q (w 0x2b1c117835c81d7 0x5c6084805e81ef 0x2dbc13585451029 0x130c32084f305e6) (w 0x24c04685eb097e 0x106466d8b19094a 0x237c47188d70816 0x1d344be877910fa)) (q (w 0x1f843c88af10ec6 0x2f3c30a8ac68363 0x252c121841915f6 0xd720eec90b113e) (w 0xb546518bcf05f6 0x2c7c1b58213051a 0x7a40ee86e51506 0x1be44be8723063a))) (q (q (w 0x1f843dc8bf30e1e 0x7ac0d888dc83d7 0xcc0c582b508a2 0x2c1a68c8d019e) (w 0x5c402f85bb003e 0xaf454383128363 0x32140128bd3149a 0x131426180330fee)) (q (w 0x261458c81ef0f96 0x237c46b88db11d2 0x25f43bc8665069a 0x44c019406b80d6) (w 0x328c008816f03df 0xd741b4836b13da 0xc7437283b5163e 0x24ac49a891d13e2)))) (q (q (q (w 0x6c403588dd111a 0x25f4391834d02e2 0x1f843dc8bf30e1e 0x4602f800b003e) (w 0x21fc255807b067d 0x5f415a8c0508a2 0x235c3fb818b0816 0x16ec0ce88e30796)) (q (w 0x1ae0378007039e 0x21540228243179d 0x1c3c12580370966 0x7a40378bf30d62) (w 0x1163f087b9063a 0xad4228821d03b9 0xc740f480450316 0x2fcc38786f900d6))) (q (q (w 0x1f843dc8af10e9a 0x7840fa806f000e 0x17c2dd81f3054e 0x2cca022c011003e) (w 0x116c089810b02e6 0x235c46d81ad0292 0xbbc54a406b90fa 0xd741b7836b0482)) (q (w 0x27b40ad8325159a 0x2a0c1da8213050e 0x2444035831d005a 0x7b40f080450346) (w 0x1d8c5f9870f069a 0x1c3f087b915e2 0x7c02f801100de 0x27c417e40458016))))) (q (q (q (q (w 0x2374446892b11fe 0xd34008806f008a 0x17c5f986b10e1e 0x270446b4011803e) (w 0x321412b404591c6 0x12bc543881a80bf 0x313c27b87f70782 0x265c08880911986)) (q (w 0x21f4578876317e6 0x2934543406b8aca 0x7fc0fd881b0123 0x23a4232806b10ba) (w 0x524088830080d7 0x17c019840b00d6 0x7c1a688e311ae 0x2c57887630022))) (q (q (w 0x1ac438780f882df 0x1ee418e81e917e6 0x24441840f98fc2 0x27b2048c1ff03f6) (w 0x119425b8a4d04ce 0xcc07c88730122 0x4a403c889f00be 0x1ee40b7831d03d2)) (q (w 0x7c00586070fc2 0x1a1203cc34d0022 0x110452683490cb6 0x414089810b060a) (w 0x52412484f90812 0x336c205806b11b6 0x235c02f88e90066 0xd3443e88df11c6)))) (q (q (q (w 0x1f3c00885a30cca 0x1dcc3b1874d12fa 0x1e43f0879115e2 0xad2035c00b003e) (w 0x7ac22881090316 0xd34008805f0066 0x7c03c806b0b76 0xb5407b40f98016)) (q (w 0x2a0c37282930426 0x3e401683b5163e 0xc740f4805f0066 0x1c3c35887b900d6) (w 0x2fcc3f087230df2 0x2c1a6807912fa 0xf2035c011003e 0xf603580110332))) (q (q (w 0xf4526819900b9 0x4403581cf08ca 0x4403581cf096e 0x2b942898348807b) (w 0x414089810b0882 0x102c66d840909f2 0x235c46d8149096e 0x168c332887d11c6)) (q (w 0x2bc43b987630e9a 0xd7203cc7e10f22 0x1746f883250486 0x1ee44888bf30e1e) (w 0x56c18e80070fc2 0x2a0c10984b713da 0x1e418e802d076a 0x1f8401e87b91222))))))) (q (q (q (q (q (q (w 0x11940378007003e 0x2c008806b039e 0x460c4841c8017 0xebc13182110341) (w 0x1b2c1358afb0762 0x1ee40f48bf30e1e 0x2da00fc31d0fc2 0x64a016c8731572)) (q (w 0x29cc439403d869a 0x1bc035c54d00bb 0x21c451f8867007a 0x73c38e403d869a) (w 0x28fc42e803d005a 0x2c024834d10e2 0xb6c3fe402d8332 0x56c534844f07be))) (q (q (w 0x2bec0f48211093a 0x1ac43dc80fb0216 0x2fcc3f08a250e1e 0x1e1a01ec31d00de) (w 0x1cb438786b10852 0xd340934079876a 0x2e1205bc00b0b9e 0xcc11980a704b2)) (q (w 0x24d444f880d004a 0x25fc17a8a4d10e6 0xdcc5a28307168e 0x1c8c01685cf069a) (w 0x12405b897d0f86 0x11ac03240f78016 0x3e601281210a92 0x3e411b81ef0a49)))) (q (q (q (w 0x1a9c1ae878b01b2 0xbdc1b5828505aa 0x2a0c4058bd105ea 0x19fc1da8ca50dca) (w 0x226c4998951044e 0x1ee40f480f710e2 0x1f84391870f0d62 0x2dc18e897d17e6)) (q (w 0x1242e78607069a 0x217205bc02d0016 0x1241a6814d0382 0x12da07bc0b70016) (w 0x293443980918122 0x2c0248307168e 0x21c4043895081f3 0x3dc4be872301f2))) (q (q (w 0x2c024834d016e 0x137c11640b7805a 0x3e6003825281ef 0x219a082c11314a9) (w 0x1bc1b9803d00d6 0xa4c143820c8213 0xed4541836f06d6 0x21c444d8951007a)) (q (w 0x1ee408281e90212 0x2fcc3f0870f0d62 0x3e418e806f0c0e 0x2c02485cf069a) (w 0x23a207cc0b7005a 0x1dcc46d883d02ae 0x2bc40e983050f9e 0x1bc003808b12fa))))) (q (q (q (q (w 0x2c024885d11ce 0x21ca084c0f9016e 0x49e5f9803d00f2 0x14840e983050a91) (w 0x49c5688b0706e6 0xd345f9870f020a 0x1bc016800b0092 0x42418e80f9016e)) (q (w 0x1260cc819c805b 0x364c2fe838d0259 0x2c08f802c816f 0x1bcc0b480b48017) (w 0x1c3c08880f50422 0xb618e806f17e6 0xa8205ac0031571 0x1ac44be8723060e))) (q (q (w 0x3d618e800b17e6 0x102c62583551761 0x239446d819711ae 0x9ea07cc00b11c6) (w 0x66401c41098006 0x2fc41ed8afa8253 0x4b618e88b90486 0x40e18e828f0206)) (q (w 0x5260e680a50859 0x1143fb840501ed 0x238c5f081f515ce 0xc741ee88b881ef) (w 0x32542f9403d807a 0xa2417a8998829b 0x4cc087893082af 0x2bec00f8211047e)))) (q (q (q (w 0x2fc3d18bf30e1e 0x1f843dc831d03d2 0x2c417f8458821f 0x1e445f986b10b6e) (w 0xc740f480bf0f46 0x2c61b787e10f72 0x9c34c83db0525 0xc340198113179e)) (q (w 0x4b41ae8897158e 0x1c3c37c834d0486 0xc740f48bf30d62 0x9e1b487e10f72) (w 0x1ee4001819904f5 0x1fda089c00b0fc2 0x25fc6fb82ab004a 0x4b61a688e70386))) (q (q (w 0x4dc13d81130206 0x25f4391834d0006 0x1ee45f9870f0df2 0x312089c00b0fc2) (w 0x1f65f9899700fa 0x1a8c3ab831f1449 0x1a843cf8d6d048e 0xef41df8bff0446)) (q (w 0x1e444be872307ce 0x30fc32640c58fc2 0x5be3f087b902d3 0x6e46b680990245) (w 0x5bc18f8351069e 0x2ba403e80c506d2 0x217405d81250fee 0x2fcc4cb897d0e46)))))) (q (q (q (q (q (w 0x44c33287e10f22 0x2f8447288df10fa 0x66447488e30016 0x1b9408788728177) (w 0x252a087c97d0e46 0x104058c89f0162 0x43e332812f021e 0x1b9400f889f0265)) (q (w 0x2fc3d1897d0e46 0x1f843dc831d03d2 0x2ec0cc810e803f 0x132a05dc1130016) (w 0x1c8c1f3826b077a 0x43e3f0879112fa 0x43c1b5836f1af5 0x238c474824302ae))) (q (q (w 0x21f446f88e517c2 0x1f843c88bf30df2 0x9c03c410f8016 0x40c4a78027928e) (w 0x44c33280bb021e 0x2c5f986f90e1e 0x12407b819c8177 0x1e4405d806f11ba)) (q (w 0x5d2024c00b0fc2 0x26344f68cff0d8a 0x102c1da802d01d6 0x12cc27e856304be) (w 0x494076864d0ca2 0x26c42db8c4b032a 0x66404d8037113a 0x1e4405d803500de)))) (q (q (q (w 0x2fc3d187e10f72 0x40c024831d0016 0x2fcc37c870f0092 0xb600580bb006a) (w 0x1fdc574807d0189 0xf9c52684b7040e 0x237c43e897d0e46 0x1994474800b11ca)) (q (w 0x16c402c40498006 0xff413f88db091a 0xc14526833d05e6 0x238c02483711036) (w 0x2174001800b17c2 0xd440b74059805a 0x2e8446d84af034e 0xc1441e805911ae))) (q (q (w 0x1241b483711036 0x1dcc016885d0006 0x2c5f088e515e2 0x422024c19911c6) (w 0x30fc44240598016 0xabc35086fb0566 0x2a0c58f82930426 0xdac1b780b1076a)) (q (w 0x164332801f06d2 0x4bc5f986b1132e 0x1ee4024831d03d2 0x293200fc00b0fc2) (w 0x69407a83b50122 0x7e0cc801e8093 0x1bc0e7846501f1 0x1f843dc801f0252))))) (q (q (q (q (w 0x11942f24059805a 0x1c74211882d0806 0x2fcc358802d00c2 0x16418e801f039e) (w 0x199403f401f8332 0x2c01688e9021e 0x9c09b4059803e 0xd3402c8103129e)) (q (w 0x1c3c37c897d0e46 0x9e00f800b17e6 0x2f8402284db03b5 0x1f843c8802d069a) (w 0x9c037801f0016 0xa4c5e78698805b 0x1e41da8243158e 0x40c44b894f128e))) (q (q (w 0xb418e81e9020a 0x1ee400f802700de 0x1f8437c870f0d62 0x64a00fc00b17e6) (w 0xc42e834d0006 0x4b2016c199004f 0x9c016897d0e46 0x940fc8148808b)) (q (w 0x2b34406823901f6 0x25441b9897f1366 0xc741da8a4d02b6 0x7c2dc80f516b2) (w 0x4dc5f9870f0006 0xd34005897d0e46 0x960228027005a 0x1c8c4738097060d)))) (q (q (q (w 0x124012802712fa 0x1ba012c027004a 0xc14173402785a6 0x9c4338cbb0b0e) (w 0xd34583887110e6 0x66401281cf0006 0xb65ff82be804f 0x1c1a688d90385)) (q (w 0xc1b98127004a 0x21c2022c025004e 0xd402288e7007a 0x9c012800b0006) (w 0x1c10c808a806b 0x49c4748035004a 0x9c012800306e6 0x16cc276880a807b))) (q (q (w 0x25444a68b8305f2 0x9c01a803d11ce 0x2e0058025039e 0x2e005811f003d) (w 0x1b200fc19910b5 0x141443d40258086 0x35407d88b30a7e 0xe3a013c077118a)) (q (w 0x23145e184f9015e 0xed401381b3004a 0x16ec15188bd11a6 0x10c0058c8501d2) (w 0x302431040258006 0x9403d829511f6 0x216c46983b50b76 0x9600588c7117a)))))))) (q (q (q (q (w 0x1d45f388130b15 0x16cc10580c90576 0xc092804309b6 0x2c012802110b6) (w 0x22f2012c1990b76 0x96012800b007e 0x94013c003003d 0xc5c57140258016)) (q (w 0x18441d0862508be 0x5a201ac0ed1726 0x9a40b68035073a 0x32941da851f06d2) (w 0xd1c35887b90f46 0x2fc03e872311a6 0x2bbc4be8bf30fc2 0x233c4648879117a))) (q (q (w 0x1fd4001800b119a 0x94005849b024a 0x2f6444c883a804b 0x2c012801e806b) (w 0x22f401f8026803f 0x7e639801f0016 0x9664289bb01d1 0x9e6428c8101d1)) (q (w 0x219a01ecc9d101d 0x7a01fc0a300ae 0xbaa00fc00b030a 0x4410f4043961a) (w 0x4600f82c50046 0x2e5c4da80290fd9 0x1fb2022c003060a 0x25a440882f90ab6)))) (w 0x11441983b3037e 0x1c8c42e8871003e 0x22c00312fa 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,16644522015),(3,1761313),(5,1523767),(6,136904701509777),(7,657604719695413264),(8,71032472508611136916144262),(9,136903090692231),(11,8265069188811980013599),(13,175657979733983239),(15,13893058606),(16,123707273224246),(17,14698537099),(18,136902889373877),(19,1121514518406946963),(20,15100780689),(21,8265069188806208651295),(22,309516747887696143326615240738),(23,15101132957),(24,96722773211589328304013344),(25,14362787926),(26,53174150426106370274198760502682107936),(27,1035951070201561121),(28,123708950954017),(30,708148856186278416160097763342),(31,569520125554949637804482895902),(32,136897586749472),(33,1053969321498492958),(34,9150598484288032981024),(37,136904701566999),(42,13208413748962376736809),(45,113812742193227),(46,711635267484057630),(47,1121522766153703630),(49,32438411845661),(50,1040451924875903126),(51,16644522142),(52,15532703494002704834591),(53,5829716116179283017758),(55,704545),(56,409845160357314579),(57,4685749180629503872528556312748054),(64,75263712881749993454002208),(66,4612208495361817772064),(67,6490985159436812768586255919603744),(76,58830784421895),(77,123155906527265),(78,56826413423925238221193362),(79,58830448975883),(80,123709756260385),(83,113648177637759674756169784),(85,58830852251686),(86,1360118426701742121),(89,5829819724262903169071),(90,136351925387381),(91,136904701214873),(92,111838108754749273594544146),(94,7261870192064704909931283600498710),(95,416),(96,1058472921126363343),(97,62476170260686007848159871007776432162),(99,8265123178124996247574),(102,1008908581716566049),(103,9187514497032605253836),(104,435598984528319104464953631002234280206350),(107,69521278376587312035520538),(113,1008921229388922913),(114,1010265461218782104524931325984),(115,9187460450536461271130),(116,14228750536),(120,9187293788211378331798),(126,3910975482944622419997),(127,1035883995830911000),(138,37783396452459542014025760),(139,66526963752992),(141,68722698330144),(142,113254932422687),(143,2040039),(149,51512250300960634298956224269637640214),(152,563008781253255215),(153,60150082125196248050675467829314338848),(154,14698479773),(156,986402131404865678),(157,119852807495711),(158,252563344724350982228952563718),(159,708163969013848118374596821039),(160,58830449360938),(161,103371201177208931308200006),(162,104580385413383373074120735),(163,12214255649),(165,193140409412957761349448032266),(166,297137347420929252496962289698),(167,55616380669045303061651592),(168,166029410197518),(169,2028377149487147582856308617043978),(170,1013423725879762975),(172,8301962661564491620367),(178,17780452820771225753503271505069596694),(187,222846737750257574251306500102),(188,2150190451166623591223145204506647),(189,168799994583187696835446522879174825476127),(192,136904298594461),(198,1058470171944542378),(205,436943330464079867606855939024829863378959),(206,1008908581716049953),(207,950359037580492934),(213,20771641853303566356222539050877313030),(214,8265123232001066352698),(217,14362820694),(218,1288047087694594070),(219,1288047087694594062),(221,130869909538296972857040910),(222,68009714958450183585013807),(223,1441218405171699737),(226,47834259308566),(227,1058472920723611805),(228,128658364440795),(229,15101288648),(232,10551929455767118389273),(235,8634085119684489592865),(239,1117013117533880348),(241,1000352269497775491762478137376),(242,4612231007314721300512),(243,14228791441),(248,255045873156951779398740230154),(254,7637668202979213320219),(256,120410952900755),(258,856729468851260307425831886874),(273,14905419600110310195234),(276,99515601338502),(277,1013429768965857311),(281,1117015867252506713),(282,8264852994036614610977),(283,194620672491619),(286,8523382164185217736849),(296,8523328109439380889689),(298,8486470661638013788257),(302,569518310358178057068311076896),(306,1612345298024603689),(309,3758489632),(312,9187532518028922503215),(313,1116978477548183583),(314,8523413684433464639535),(316,123323420653510604347793440),(320,8523328109439380889632),(321,136904701509805),(325,102266796490799),(331,136904701657135),(332,10994736881380184383498),(333,17780452830676257372643791779796344850),(334,12987471700474483974176),(347,616549756866900410716387688486),(348,386577385977468425090158194705497311125530),(352,6288294724956080724926911553601583),(354,8670987648569691291695),(355,17594266632206),(357,15201053931985522917401),(360,8523413693780991590447),(370,127007486034006),(374,8523328107238746955801),(376,12987516713378261499920),(385,93696215596118192817561625),(386,15100780697),(387,1441218405239021600),(388,916150893189882529582439407666),(391,247603725516224686323537100806),(396,2515283741154743727621145616498722),(397,14351832620417824284678),(401,11289668611578937106450),(410,6715331001493094449206),(412,136904767307808),(414,4026925088),(432,116562259992721),(438,123617129618052973334986786),(451,1121512869341003952),(452,1121525515335508175),(456,16711491737),(482,2515266397298923014271456770277404),(487,26297162157928485549760538),(498,4026990640),(502,10551947481160811274251),(503,450639494108667310295430193177),(515,16617195862012337906097615151594356742),(521,12027664488512367419398),(522,12027736546106405347334),(523,12027736550504451858438),(524,463918595677175822),(526,1058466322848104590),(529,86871082541087),(530,127007486197961),(548,129206173671594),(562,15101288608),(565,129207314784426),(567,1062978718434410635),(578,1630361895557537869),(580,113813212414094),(585,128658431148204),(587,1396146123604934675),(595,1504246261309063182),(599,123709756219537),(600,1441182670641324064),(618,6288161063098064325695458599387167),(619,136905037045961),(631,10551929453568162258958),(634,247724370401951767),(637,6510215197),(640,12470404365078758055954),(645,247617327223034997203731161110),(646,7626485623293390492850671692644386),(648,15089887040847741313058),(666,1540279456911376406),(667,1540278906820018198),(668,15503909071),(673,74961665669069155716038686),(685,123708950913169),(692,190221619183690),(693,3357676734178849406990),(694,190221619118106),(695,1558295504352788506),(696,391858252256043039),(697,129206508986507),(698,15705137307),(699,1053965468711075873),(705,1472695771055865862),(713,12987052816778052313120),(715,15237947467412143800407),(716,10551749296938616569873),(717,9150598484837520367673),(719,1008926173902356513),(724,193520556769312),(728,981886983817388059),(732,1917155),(733,1884387),(739,118211392708743),(760,1621353597059530792),(770,6714970653592272502815),(772,53330273763357),(778,14351922699557398528015),(788,1121523315976618190),(807,11031603344631304355874),(817,26391433527334),(819,569517102945257196904988704902),(822,1693419988130267224),(823,1693419988130267192),(825,1040445325590577175),(831,11806479189566281744401),(832,208915598835820),(837,424),(839,1585335794821365792),(842,8707800018041639993376),(844,1751918947952836614),(845,8486466158039661658246),(847,1787947744971800582),(848,14315123789751604543522),(849,1823976541990764550),(850,1841990940500246534),(852,4612231007314519752736),(853,3449143),(854,355810211233259546),(855,3514655),(856,3547451),(867,61964384938171274156474513),(868,3514653),(869,4026990624),(872,12322780866295170981919),(874,1117015865104793657),(880,3187043),(881,7785300018),(885,3186987),(891,463901001343385614),(892,3547439),(893,247603725700719154157431570448),(894,391843406298734606),(895,3186995),(903,3547447),(907,30239791251481),(910,123705796837406),(918,3547457),(919,4464634536726706454560),(922,1787984033285242952),(923,264949393471234821048244518918),(928,1612416773058781282),(932,86446239720617418101612566),(934,3514703),(935,30789479899153),(937,3318099),(938,3187027),(939,14351814606019314769930),(940,1035908187906162790),(942,65894058065251029718655002),(945,3514711),(946,1747451636638908488),(947,14942272545964605792262),(948,2150187987074900111955261881860128),(953,3514715),(954,123155906756641),(959,3514721),(960,1116972981198831736),(966,75264303177572999966736414),(968,3449191),(969,927827290380050463),(970,199018785882147),(971,1396182408629755942),(976,29922832695026112912244742),(977,3416427),(978,3481963),(981,684626311486234648),(984,10551929453568162258970),(988,3449203),(990,409870999954382877),(995,411077715827796721407849408258558233034758),(996,123709018054809),(997,563003285842886688),(998,14942074387581001416719),(1002,1855551773738803260),(1005,1058459725644046478),(1008,420),(1017,128658431410379),(1020,1072086298937728802744458010638),(1026,3689560502618242146321),(1043,247723820377620494),(1055,143617366974359995321851920390),(1056,1531950),(1061,409868250168680467),(1082,1058460275534569670),(1085,819735405792378934),(1087,837749804301860922),(1091,5756032695184392445980),(1096,2176931999320511864846),(1098,114860719424487787185266717),(1100,1441184320109936669),(1102,123155906789409),(1113,118211392749703),(1114,136351656902713),(1115,74960116147105199498666038),(1121,409860003831472142),(1158,16711999545),(1160,203424282624101),(1161,10670751777),(1162,1585333595798167584),(1164,130304208887976),(1180,1035926881885814886),(1203,129207784399021),(1204,175925887369248),(1205,3449209),(1213,1666400588180938805),(1214,413),(1215,11806461172968749006865),(1218,6510215200),(1221,3481959),(1222,58830784872486),(1223,15705374928),(1227,3547423),(1229,13208990254245236752422),(1230,129207784562893),(1231,114363101986887),(1240,123155906691105),(1241,1396182408629731366),(1242,30789479956497),(1244,129207784546474),(1250,15101190304),(1254,17594266599438),(1257,129756265054353),(1262,80273610948732),(1265,4464634533428104454169),(1271,3481903),(1274,128656753631374),(1277,711647911263723535),(1280,69519064483545852848431127),(1281,927828394320977935),(1282,123705662603297),(1283,355810211233259542),(1285,1117015863494377505),(1289,6510280736),(1292,15385147571206043164754),(1293,463901001410535438),(1294,7600896314770914394139),(1297,9150593984536427307062),(1298,30790016974870),(1299,3416445),(1308,3416411),(1310,113652309244507546731610184),(1311,819742001720664094),(1317,1035947767908458579),(1318,12483526717),(1319,68722698223645),(1320,136353267228750),(1328,1053929181136314398),(1331,67133518578305132504567109716080394274),(1332,32989308665882),(1337,68727597629496),(1347,32989040082969),(1349,208915598876732),(1351,58830784905258),(1363,810742502202261534),(1367,136903426154641),(1372,136350046003230),(1375,1117021357562339383),(1376,1630414672786972770),(1377,86446239720617418101612558),(1381,113812742217870),(1383,522471438952317002),(1384,136349642858551),(1385,9187527987488173162550),(1395,13208332681418425950255),(1397,129207784136843),(1399,1053968768856514614),(1400,428),(1401,1053962167894270027),(1403,53331615801361),(1408,810745250310135838),(1409,3948067150369521066031),(1411,1116992773749678110),(1412,1378133375638200343),(1414,128658364440777),(1415,136905037242544),(1417,8486430102296889712670),(1423,68723436552224),(1426,1058466323049865370),(1427,86446239585456102966550542),(1428,17594266632214),(1429,8389599292),(1431,927840490828922958),(1433,6107619354),(1435,108206941466276127396651106),(1436,96723215973965194959642656),(1437,409845160357371918),(1440,1058466322915647630),(1442,66524144861216),(1446,1914056233065988110),(1447,1008893183318556702),(1448,544988887132012576),(1449,16711999605),(1450,17044175241230),(1457,4612095878432226017311),(1458,8265069173412978876431),(1468,6715263390866586460175),(1470,120410617782426),(1471,481918149437284378),(1475,14020966784797604536352),(1477,1116992773346951200),(1480,963870386419859479),(1481,59380809392170),(1482,1441220603993653277),(1485,1121525515335106733),(1487,9150593986729276547159),(1488,12765628834200219279389),(1497,1058448728380383377),(1515,8486466158589753508040),(1520,1053968769124950074),(1521,16712106215),(1522,50033685356566),(1523,819754099772031030),(1527,891425031574011810672575840326),(1529,432),(1530,1837534625711849512),(1539,10551893412126692425745),(1541,1013424825727049743),(1542,136904902574249),(1544,127008022642823),(1548,126454307012669),(1549,1116979579208007713),(1553,4464521941234638626841),(1558,203426094669906),(1567,16711614581),(1577,13208990287230585585702),(1581,7600878300365559554063),(1585,1116992771535577142),(1590,1441220608355901472),(1591,32947139636544433371283490),(1592,127008761372873),(1593,1499182),(1595,14315123789751940145186),(1601,127008022667399),(1602,2040009),(1606,129207784661197),(1611,127558450012336),(1614,10551803340134145040398),(1617,14905419600110645796898),(1618,1441220604195110944),(1633,1540278906014392339),(1649,968388282986668167),(1651,1116991675178483832),(1654,128103306305670),(1660,16443400372),(1679,7896044219949998620695),(1680,963870386016215063),(1685,127557241798801),(1686,11437373169657520111647),(1692,711652309847171095),(1705,747805852612901954708832616486),(1706,136903090577553),(1708,1040445877024596103),(1712,539769060099315557196938428422),(1714,8744815151213861757070),(1716,1612416773058781222),(1718,108816532174561988472799270),(1721,86441406191725022686732313),(1722,16712007737),(1724,123323642009937538569273382),(1725,59485386955573298366970991795922845730),(1729,1558295504688332826),(1731,1711436585662947388),(1735,1117021358502240355),(1737,16711999672),(1751,1117005969499996217),(1754,7859141725703172726934),(1756,13208350699117684908079),(1757,7600896314764337471503),(1766,5801279234161443803774831741747232),(1770,981886981669904411),(1789,120410953146515),(1791,208915598876731),(1792,8671005660219421368459),(1797,1035914782559707169),(1801,24830951459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc43882550539 0x219c005885b15e2 0x26d2024c003008a 0x7e40fb87f5116a) (w 0x15e0058335039a 0x58c27d82b90b51 0x1b241d986091132 0x25f43918af10efe)) (q (w 0x22dc3e588d280b3 0x22f402c883b00ae 0x231400f88c910f2 0x4600580490022) (w 0x44463808711a5 0x25f439188bd0092 0x2062008c01f0016 0x6fc5bf8b3903fa))) (q (q (w 0x22f402b883b0766 0x25f4391800b11a2 0x4840194057803e 0xb2c20288190a6a) (w 0x22dc5a884bf0976 0x2bc43b1897d11a2 0xd44e2405981f6 0x15c02c88c70042)) (q (w 0x22f40248011119e 0x46005897d0e46 0xb7c170828d03e1 0xbe41d783b101a6) (w 0x2a43fa8b3910f6 0x1be4008807b014a 0x1244be8bf30e46 0x2c46688c9117a)))) (q (q (q (w 0x19fc4694011803e 0x288c50940358fea 0x21c46340578b46 0x137c67188d300ae) (w 0x444be8723006a 0x12400f800b117a 0x441ea80488023 0x21c44e2803e8023)) (q (w 0x440a381cf0006 0x2c48940358016 0x460088035007f 0xc43880358502) (w 0x12402288668093 0x165c3ea40458006 0x219443980b5076a 0x219c26f81c704a2))) (q (q (w 0x2174438889d1362 0xc008804500de 0x12602281cf138a 0xc43880cd0089) (w 0x4400180490086 0x2342008c3d50007 0x2c463800b006a 0x166a01ac00307aa)) (q (w 0x20ec1d986cb09b6 0xc00588bd0042 0x51a001c011006a 0xe00580030022) (w 0x7a008c5b904e1 0x21d407440358516 0x36d401d866706c2 0x8d408c814f01de))))) (q (q (q (q (w 0x1c0e780131c02 0x1dd41c589b1113a 0x16dc056817a8077 0x10e5f986f9051e) (w 0x1162dd899d004d 0x6cc5eb84510359 0x32142b9887f008a 0x261440284bf0fee)) (q (w 0x4c43e88df11ba 0x16ec00f82c5006a 0x9c4ee40498006 0x2ccc2b987db0366) (w 0x2014461880d00f6 0x227c4a18dd51252 0x7c16280350026 0x3a202bc0030b76))) (q (q (w 0x17fc316862f01ce 0xda43ff8d2b13a6 0x2d8c36582f305f2 0xed4001801f163e) (w 0x7c162804900ae 0x10c5bf40498b76 0x2b045eb40438266 0x274c6fd85ff0c46)) (q (w 0x1ec0dd82f31a56 0x20143fb84df166e 0x23944718be110fe 0xd4009887d11be) (w 0x2fc3d18bf30046 0x12400187e10f22 0x2044274059803e 0x2c7c40480fd09be)))) (q (q (q (w 0x24ec44b894f100a 0x1a6a030c003003e 0x137c26880b3004e 0x19fc00740278026) (w 0x19fc403400f93ba 0x9c2288a8f1296 0xa3c00984df001e 0x1b631189d2804f)) (q (w 0x3c58f8b9305e6 0x25f439189dd0eb2 0xbcc448400f851e 0x2cdc311807b0c7e) (w 0x1f843c885b71726 0x6c18d4075851e 0xa6c63b8b7f0f9a 0x4c458f83b51946))) (q (q (w 0x1d44a58893126e 0xa3c013800f01a6 0x25f4391805900c2 0x12400180350026) (w 0x2862007c023003e 0x1d4439a85150cb6 0x1f2c21e8485099a 0x23a446d8805130a)) (q (w 0x237c47288dd17c2 0x1e8c00f849b10fa 0x9e020894e8037 0x250c6ea80431295) (w 0xc332801f113e 0xbcc03687fe8087 0x2c7c5b1867f1726 0x9c147804304ba)))))) (q (q (q (q (q (w 0x25f43d187230036 0x7c024800f017e 0x1ec0dd400f8006 0x34ac3f982f30972) (w 0x2fcc40287f709be 0x6e00f887d11be 0x3e001811f001d 0x21ca013c7f30971)) (q (w 0x3c42e80030082 0x12664281ca801f 0x271468f82070e91 0x156c2b9887f008a) (w 0x2fcc40289970fee 0x124009887d11be 0x7c0018035001e 0xc02080568027))) (q (q (w 0x293c41e40138026 0x17fc3fb802f037a 0x238c474801b100a 0x3c43e88df11ca) (w 0x6e00f80130006 0x1ffa017c043129d 0x2c7c33f8925037a 0x1c8c017825d16c6)) (q (w 0x12405f897d0f46 0x7c0098003001e 0xe244c740138036 0x136c00180130bea) (w 0x6044194013801e 0x329451c889505e6 0x1f3c05f86b110e6 0x25f45f988650e46)))) (q (q (q (w 0x3c009885d0092 0x135c5eb400f8006 0x2e4c547862308a2 0xdc01d8577051e) (w 0x364c4d884df000e 0xd43ba819d0716 0xe40078003003e 0x4e1ea800f801e)) (q (w 0x22f400dc04111a5 0x244c00980030016 0x231a001c00b001e 0x25401e400f8056) (w 0x82438e40139ae6 0x2c00b800e803f 0x301c37d400f8006 0x265c1578269065e))) (q (q (w 0x18c365833d14d2 0x20ec0af83b317e6 0x22f443c88c91182 0x31cc00bc0030016) (w 0x2b0a015c00f060a 0xc6dd87f7095e 0x12bc3ae402f860a 0xc140018a1d0ff6)) (q (w 0x2c9c2578886806b 0xbc01a8095193a 0x2fcc19e899705f2 0xac0078305149a) (w 0x2c01080168057 0xc02f4017801e 0x5e6398016805f 0x8441d81d11031))))) (q (q (q (q (w 0x3a01ac00b117a 0x342017c067005e 0x1c8c0018dcd02b2 0x2bc4357803512fa) (w 0x224401487aa806b 0x1abc04a80131ae6 0x1abc09f803515e2 0x5c01585bb15e2)) (q (w 0xbc0d9800f0006 0x21745c388728007 0x19c4be87cf0e46 0xe033811f0006) (w 0x3e0338c850269 0x3c2cf816d1665 0xc037889d033a 0x16c4599822a801f))) (q (q (w 0x108c007802908ca 0x3e001806f039e 0x25f43e78c3f1b0d 0x51c3ba838b10ce) (w 0x21cc42e83b50016 0x1c740338003001e 0xe00181cf001e 0x25f43e78dff11a5)) (q (w 0xf5400588bd11a2 0xfc00d400f8006 0x2c0078003117a 0xe54001c00307aa) (w 0x3e1e380028017 0xa009c29f0005 0x6440014017854a 0xae0c780028037)))) (q (q (q (w 0xa017c1870005 0x5fc00140358306 0xe61d58002806f 0xc8a01dc00b0531) (w 0xf34001403d8016 0x1064208002807f 0xa021c3d10005 0x2c58440458752)) (q (w 0x15e0058d528093 0x358202cc00b0789 0x2c0bb405f8016 0x18e5d9800280c3) (w 0x20fa033c9670005 0x274001406d8016 0x2e00581788007 0x36c06e8aef0ca1))) (q (q (w 0x318c3254075820e 0x252203bcaef11a6 0x2d1442d40799b1e 0x52c3cc8bee80fb) (w 0xdc114407f8eae 0x1d0425d4035806a 0x2062db8037804e 0x20ec46983c112d1)) (q (w 0x1f443840878042 0x20ec5d088c08117 0x2464628021119e 0x28fc4398b951065) (w 0x54594409790e2 0x27657886af036e 0x6e015801b0eb1 0x2e7c51184f90ae1))))))) (q (q (q (q (q (q (w 0x2bc43b180330286 0x28e26a88c68057 0x234c51186a9118d 0x280451240a591a2) (w 0x2a63f086ab06ae 0x2e4e6800b036d 0x2b61d683110071 0xcf2057c64f00ad)) (q (w 0x1d9c11140b18f8e 0x34c00140b39246 0xd5a05ac7c7050a 0x20aa05dc31506d6) (w 0x1d5c63b40c58722 0x2c05d835b0112 0x227c4a18373168a 0x1aac57886af12a2))) (q (q (w 0x2a064c2430fc2 0x27bc57886af02a2 0x85c0d5400b8d16 0x10142ec85db0b82) (w 0x262c07d81070a82 0xd6c04782430d16 0x90c303800b06e6 0x33602087e10d56)) (q (w 0x2d1463b875706b5 0x36bc48088810176 0x22404a87e10d56 0xcc1b98d2c81a3) (w 0x90c3f086ab019a 0x33602086070192 0x1f343d08ca30235 0x1144202884b0bb6)))) (q (q (q (w 0x137c49384b90976 0x202c05d8261083a 0x24fc44d8ce71212 0x2540448083019a) (w 0x324005807b011e 0x19c30380410486 0x1aac345898b0b76 0x110401640cd8fc2)) (q (w 0x98406aca730cde 0x24e432a8373060e 0x224c49b89491296 0x25f439187c3019a) (w 0xc1a066c5bb00ce 0xdcc39187c301aa 0x34ac30a886081ab 0x36e01c82850dee))) (q (q (w 0x26cc2f58311063e 0x1f0c35586a10cde 0xbd43f683ad077a 0x9844be87e105e6) (w 0x90c03e89b50d96 0x21c44398a3f154e 0x2154434886d1572 0x16ec0338041019a)) (q (w 0x1b445928dae80fb 0x1d9c029866f118a 0x9140f885d10ba6 0x33646888c910f2) (w 0x14617180510075 0x1b8c32684f1019a 0x31dc37586ff007a 0x6ec06c82f51946))))) (q (q (q (q (w 0x21e430389cd036e 0x1d343578bf31192 0x27bc4be87c315e2 0xf63f087b90d16) (w 0x231425c84511095 0x6ac066c41d09be 0xf403d808f18b6 0x201439187f518da)) (q (w 0x234c4688c6312fa 0x21e446488cd10b6 0x59203ec04100fa 0xc64148828902a6) (w 0x253c2db898d00aa 0x1a2c4c5889f1286 0x1f8435582430f2e 0x1542e0822281bb))) (q (q (w 0xa242db8db90d46 0x2c03a810d0522 0x27bc4e681510dee 0x1e5c3dc868b1316) (w 0x39e3f086ab0486 0x9b414886a51af1 0x286c37b8075021a 0x175c3f087b9139a)) (q (w 0x3a6345898b0486 0x1e743aa87670a01 0x145422085f10f32 0xd54539866f0dc6) (w 0x25f43e1823b06a6 0x19ba075c10d0caa 0xb8c39b837504da 0x3ae075879705c2)))) (q (q (q (w 0x6ac076c5c10cdd 0x25f43e1807506e6 0x23c32a87e10f72 0x137c4cf40e781ce) (w 0xd5c10a80e681df 0x1aac06e837306b6 0x242206ec2430fc2 0x101403d80951596)) (q (w 0x201457380e91016 0x24fc44d8079129a 0x1e6345898b01ba 0x19545a282f701a9) (w 0x224c49b89491296 0x376020897d00f2 0x264313804f061d 0x13e37b8b930282))) (q (q (w 0x19ac32084bf0a85 0x21841ad82f3192e 0x64207801d1436 0x17ac18f804f0e6e) (w 0x154573864d0f2e 0x21cc53082431b72 0x21b455c887110de 0x262c06e885510d2)) (q (w 0x1f843dc86ab0d16 0xcc459540198082 0x266070806d80da 0x264122801d1319) (w 0x1abc4e681b7013e 0x1f843dc864d15e2 0x23c044806c8133 0x233c32680e10132)))))) (q (q (q (q (q (w 0x234c57788d118c6 0x21e4466885b00ee 0x1f43f087b90032 0x44415b406d8082) (w 0x90c1ab835d06d2 0x1f602087e10d56 0x10ec209826f1a59 0x90c57385d71ada)) (q (w 0x33e42028c5281bb 0x444019853f0a82 0x386020824301f6 0x12fc60584df05e1) (w 0x1a2c4c5899a81cf 0x10407384ba81eb 0x31dc05840e780f6 0x1cfc06e85bf06de))) (q (q (w 0x1f3435286990f3a 0x27bc044808f0cca 0xc7c303800b012a 0x3841ad807d062a) (w 0x1f84355868b1316 0x1f410a80410486 0x273408080c48163 0x24146aa8806818b)) (q (w 0x31407bc0950106 0x19c02080b11272 0x2d3a058c5bb00da 0x11442538861192e) (w 0xa143c68621097e 0x21b450d86f705e6 0x3160338aa70c02 0x25a433183ad0169)))) (q (q (q (w 0x25f439180bb05f2 0x1f84355868b13de 0x21a442a8d550fda 0x302c5a740b584c2) (w 0x1e3407ec4bf01f3 0x5405a8a031602 0x3141218067154e 0x2c44368af10e9a)) (q (w 0x5602085bb00da 0x1aac00a8d7506b5 0x2a9c12186010fc2 0x10403380b110da) (w 0x3a200ac06d0b76 0x27bc0a8800b0b6e 0x3bc07a40b18d16 0x1cfc06e85b71012))) (q (q (w 0xda43e686a50f3a 0x1f41ad8215063e 0x1a2c4c5866501c2 0x1ec12187e10d56) (w 0x20c0448095011e 0x1cdc02740b58082 0xd7406f832f04ca 0x10ec03f8b2906b6)) (q (w 0x22042db8db9131a 0x2d4483890b1202 0x2c404780950112 0x1a2c4c586650486) (w 0x13e02087e10d56 0x328c3b381351245 0x1b2c13583bd1832 0x14fc67c867906d2))))) (q (q (q (q (w 0x3ec0868033190a 0x1abc4e684ef036e 0x24dc449804115e2 0x11f203fc04f1296) (w 0x2467684310402 0xb3c00180cb000a 0x18fc1ff82cd1232 0x2abc25c84bb004e)) (q (w 0x24e44fa84df0616 0x20c07b8905100e 0x13c03f807b012a 0xa240a640038082) (w 0x1650d86f704da 0x1a2c4c580fd0101 0x1ec436886f0082 0x188c07c86428013))) (q (q (w 0x2c0425184a10c16 0x140048a0310c2 0x2b9c2f5843b12f6 0x21bc4398a611b72) (w 0xc42a886910da 0x1f844c587a50f72 0x199402080150d16 0x1a3c463400380da)) (q (w 0xbcc32084bf09da 0x2bc43bf8bf30376 0x21e446488050fea 0x20143fa8d5518b6) (w 0x21e40338be715a6 0x12c2004c85b1192 0x7c432e864d0092 0x25f439188c9055a)))) (q (q (q (w 0x438087e10f72 0x1fe2000c879048a 0x21e45f38c0d05e6 0x1a945fa40159192) (w 0xb8400e843b04da 0x52013c98d0156 0x1d404f80270002 0x21e433289cd036e)) (q (w 0x2bc43578bf311a6 0x1f843dc868b13de 0x64678aef119a 0x316c5bc84df0101) (w 0x233c000801580f6 0x234c345898b0012 0x1b400188cd10b6 0x286a000c5bb0082))) (q (q (w 0x1014015400387c2 0x137c0aa841d0976 0xc03d8095023a 0xd6c0038423116a) (w 0x1bc08887e10d56 0x260a380410486 0x10142118acb0239 0xc03d809501ea)) (q (w 0x1aac1ad83690012 0x44402082430fc2 0x26000806f028e 0x382c0ea81d901fd) (w 0x2600080090093 0x16dc1b982651ad9 0x1e7408e80b5157e 0xc7c00180950f9a)))))))) (q (q (q (q (q (q (q (w 0x90c1ad835d042a 0x262c03781470222 0x1043f086ab0d16 0xe00080090092) (w 0x1ac43383051409 0x21c41818a3f1022 0x1f84355814700de 0x1dd2004c04110da)) (q (w 0x2a9c004871d0722 0x260e785bb00ce 0x14bc39b8a730631 0x15451f835b0216) (w 0x262c43488550f2e 0x10443f086ab0d16 0x12ea036c243131a 0x1403d89c501c6))) (q (q (w 0x2184202806d0176 0x36e4581898d0876 0x1aac004886f14c2 0x90c34587e11316) (w 0xc42a886910da 0x40e7806f028e 0x90c33140018082 0x265a6868a8007)) (q (w 0x2ca03fc38d0049 0xefc48281b5083a 0x90411d84f500f6 0x2419e86050d5e) (w 0xcb40208af10cc6 0x21b449b88930002 0x1d9c05c40ab9296 0x13bc0db810706aa)))) (q (q (q (w 0x1d4c12082d9139a 0x1f843dc8af10d5e 0x1f343ab84968167 0x1aac05982e30112) (w 0x8dc34587e113de 0x2ac6518c770dc2 0x181c000832d0082 0x2ae43689371126)) (q (w 0x40438b82d71399 0xa144dc807f1056 0x42dd80410156 0x2d144a440ab90da) (w 0x25f406a40b38156 0x252c32a80b305ee 0x252449b88930082 0xeb44b440ab8156))) (q (q (w 0xa1403e83110072 0x1044be87230006 0x34ac6b480e68167 0xc7c3d08ae6816b) (w 0xcb4073807d080a 0xbdc044808f0002 0x181c005808305ea 0x2bc43bf868b1316)) (q (w 0x1f602080ab0166 0x1f343ab831f0255 0x22044808ca318ee 0x419680b300fa) (w 0x22404a87e10d56 0x10430380ab0016 0xefc49f80ae80fb 0x9ac19e8b4506de))))) (q (q (q (q (w 0x27bc12180030426 0x10430380c90d16 0x2ce0838496815f 0x101407380d11211) (w 0xbd405987a10bb6 0x20c03e80af05ee 0x2c04780950112 0x90c3038001065a)) (q (w 0x1a2c4c58af10efe 0x10405587e10d56 0x26e403f881080fb 0xc135828506e2) (w 0x2b405440af8082 0x1fc4088371150e 0x2a62dd80411372 0x2b64e984df1ac9))) (q (q (w 0xd741ab810b0611 0x2b44308615063e 0x2a414286f700f6 0xbcc17c8c770fda) (w 0x419685bb015e 0x1f843dc86ab0486 0x21a442a80410156 0x17ac06d40a980fa)) (q (w 0x31dc188831f0fda 0x25fc007866f05e6 0x25c55c808b1366 0x21a40548871160e) (w 0x4196807d10aa 0x25f43e187230486 0x10405587e10d56 0x7c4377805680fb)))) (q (q (q (w 0x11442b6884b0ece 0x107426f88c50972 0x23c0448c5b077e 0x6ec19e87f500f6) (w 0x21e4303832d100a 0x1dcc5f9885b1192 0x10434589ef15e2 0xfec09a405791a6)) (q (w 0x106401940a9870e 0x323405488c1019e 0x57402988c51076 0x10412281f10ece) (w 0x233446488790b76 0x27340db80d900a2 0x27bc57886af0c0e 0x2d2028c0410d16))) (q (q (w 0x1bac0288c5b05b2 0x328c63b82f50fea 0xcb402b82f3100a 0x216c46488790002) (w 0x1a2c4c58af10efe 0x146020807d119a 0x316c08a841d1189 0x21c01e88c700f6)) (q (w 0x216c4648607065a 0x2344020897d0e46 0x1f32029c8d318c6 0x1ec62d8b79019a) (w 0x318c029803d1946 0x419688d300a2 0x233442d88c910f2 0x54a01ec04100fa)))))) (q (q (q (q (q (w 0x273414482910476 0x1a2c4f7800905c2 0x3cc363802480a3 0xdc442683ad1056) (w 0x9ac527833d06d2 0x1040288083100e 0x252c49b8893065a 0x213410180f0804b)) (q (w 0x4043ab882b02ba 0x1abc4e681b701f6 0x1f32028c89315e2 0x201c02882d90166) (w 0x944028ca318ee 0x1aac000832d0032 0x24dc44980410fc2 0x9601e894710da))) (q (q (w 0x16dc01d82b112d1 0x1bb439f879f01ba 0x23c04a869f0d4a 0x84c33282430166) (w 0x17ac19c403b809a 0x286c01d886f1b72 0x262c4be87230006 0x943f086ab0d16)) (q (w 0x13601e80190082 0x1e842eb85eb0925 0x23c04482f705ea 0xcb411880b30162) (w 0x1f84355868b1316 0x35ea028c2f30486 0x21a453082f705ea 0x1994026805110aa)))) (q (q (q (w 0x262c000832d0032 0x94121803d0d16 0x1d40f840198082 0xb844e682910512) (w 0x1ee434589ef0012 0x262c00a40098fc2 0x56467885b0d16 0x199401382f503e1)) (q (w 0x964648879065a 0x234403b8c630131 0x2403a809f004a 0x234c00a89cd036e) (w 0x27bc57886af065a 0x21e43f087b90d16 0x2bbc42d88cd1192 0x10401e8019119e))) (q (q (w 0x360c09d40098002 0x188408e8451083a 0x1ec0d480950ee6 0xc50d8af1050a) (w 0x1bc2dd80410092 0x1c7403f8774802b 0xb041f24019839e 0x1aac4dc8019160e)) (q (w 0x1a2c3f0828513de 0x10400a886d0006 0x2430381470b76 0x2040eb40158002) (w 0xe426f85b3001e 0x1ec04a8311023a 0xc50d835d050a 0x44421180490486))))) (q (q (q (q (w 0x1a2c4c5806f039e 0x3e02087e10d56 0x101443884890031 0x2634036807b10c2) (w 0x29841218a1b1606 0x1bc007886d10de 0x240a380150082 0xf84696400f8002)) (q (w 0x12412187e10d56 0x240a3806f0082 0x1ac0788870802b 0x2e4400f8867113a) (w 0x1fb4355835b01f6 0x90c17c83e10fc2 0x4020801510da 0x51c0378007039e))) (q (q (w 0xb1a000c00f0012 0x3e000800982b6 0x78a00aca4b079d 0x213460c87cd0336) (w 0x171c3ac803501a6 0x248c20280150066 0x201c26f8b410976 0xcb4007807b0106)) (q (w 0x224c2dd8aeb0c0e 0x1ab4482894b126e 0x3e000815b0082 0x25f400ac65501a9) (w 0x98400480f71292 0x24dc4a5800f1272 0x1042dd80671126 0x67c29f40098002)))) (q (q (q (w 0x6ac405400f9166 0x6604187ef1006 0x2ca407d8aeb001d 0x1144dc400f82b6) (w 0x22040d5890900fe 0x3c4858901103e 0x274303800b0d5a 0x10459481070202)) (q (w 0x156c102400f82b6 0x31dc417892704d6 0x85c2df87570356 0x12e4202845115ce) (w 0x6426f8b410976 0x90c07080c90176 0x2c044807b013a 0x262c57887730c0e))) (q (q (w 0x4043f086ab0d16 0x960208b29020e 0x2cbc0d583911211 0x242c480881f1102) (w 0x41c019800f004a 0x2ca404e81110202 0x10435680090016 0x19c303800102b6)) (q (w 0x15b443240098b76 0x56c310818d08a2 0x1fb2005c5bb0002 0xbcc17c807b015a) (w 0x2c14280030dee 0x25a005c86d0082 0x10640178033019e 0x26e4310845108f2))))))) (q (q (q (q (q (q (w 0x457586f7050a 0x21844be87230b76 0x21b457887730016 0x14da007c0090082) (w 0x3942d44025817a 0x42c00f86a510ce 0x9443488551a72 0x7e430886d1626)) (q (w 0x26e431080cf08f1 0x962dd8aeb008a 0x328c1ab831f0d45 0xcc012808b160e) (w 0x27ec0468093003e 0x2ec0058861001e 0x1dcc3bf898b0d56 0x2bc434587e10ec6))) (q (q (w 0x2154434886d0486 0x2600080410012 0x12e446284510ad9 0x137c0db807b1682) (w 0x23043fa86af0ee6 0x216c356880515e2 0x10400488791192 0x35a004c00102b6)) (q (w 0x241440385c70036 0x1abc02085990d5a 0xa005c15b15e2 0x199402780510076) (w 0x262c4be872300f2 0x2c0db86ab0d16 0x2bc435787b10066 0x10400487e102b6)))) (q (q (q (w 0xc7c39b40038002 0x1432a80550c9a 0x1f843dc897b0dee 0x36e4121898d0876) (w 0xd6a005c68b1316 0x140058a3f003a 0x25ec43488550d56 0x263421d87e10f72)) (q (w 0x1a2c4c58db90486 0x2e2ba84bc800b 0x184416b83390115 0x1ec00588610946) (w 0x21cc53087a5000a 0x1a2c4c58db90bd6 0x90c437898d080a 0x24000800310da))) (q (q (w 0x137c01b40038082 0x6dc3fa88c100f6 0x216c46685990d5a 0x265c3c8800315de) (w 0x240ad8bf30fc2 0xb72001c0410002 0xdbc49f87371946 0x161ad80bb06e6)) (q (w 0x265c59487b10ce5 0xb645a2400997e6 0x2e04a890901a2 0xb82007c2d906b5) (w 0x2454463401b89ea 0x7e37e8032803b 0x2fcc5c5870f001d 0x5c237400f95a2))))) (q (q (q (q (w 0x328c11b897a802f 0x2732012c7670f12 0xb2401840278096 0xda4009862f1736) (w 0x192a018c67b016e 0x7a01ac4f916a6 0xd543284027804e 0x16d414284f105c6)) (q (w 0x1be4646846b16fa 0x1943f087b917e6 0x299a01bc0fb0082 0x1d9c1838059062a) (w 0x250c49489510f7a 0x24fc01289268077 0x19540768014804b 0x1f0c012803d86e6))) (q (q (w 0xec485402585ee 0xbd417b8037004a 0x6dc00d815102b6 0x1abc39686f90f72) (w 0x2fcc4be87e1021a 0x173c02089cd15e2 0x7e013801f0c0e 0xa00ac2f70029)) (q (w 0xa4419401f803e 0x142c5ca87ed10ce 0x21a442a83710e9e 0x960208bf30e5a) (w 0x92013c5f50061 0x1cb401388110096 0x96001887317e6 0x2c3c01786130071)))) (q (q (q (w 0xeb417988330622 0x2a1c1358b95144a 0x9e5f9872d06e2 0x20cc018c063016d) (w 0x1cb44da8b950fda 0x204401bc90d17e6 0x2192013c041004e 0x1f843dc8027006a)) (q (w 0x34e2013c5b510c6 0x218c3148027006e 0x21840018873004a 0x22a012c041003e) (w 0x25f44348855002a 0x21cc012801590e2 0xc2e78041003e 0x302c4c28b64803f))) (q (q (w 0x280c001800d097e 0x2c006c01f0082 0x5200fc01f0082 0x10400f8873001a) (w 0x2e52006c0030b9e 0x1d5a00fcc7706d6 0x320c3b289dd008e 0x173c2c9850d0aaa)) (q (w 0x9608088311286 0x142401284af1269 0x3ec032847f16fa 0x105a012c1011062) (w 0x129c1f684370b06 0x9e57989290da2 0x25fc17a80251019 0x1dfc0208373168a)))))) (q (q (q (q (q (w 0x1f0c5f9872d15e2 0x173c4a8802712fa 0x1040a884ef0e9a 0x4340838bf30df2) (w 0x1abc0db815b139a 0x2e540ef402595e2 0xb8a013cbf30e5a 0xd61b583530e6e)) (q (w 0x328c3b38027124d 0x24fc01a86cb077a 0x4340838151129a 0xbdc57886af036e) (w 0x2fcc37c89cd0036 0x6c17b803d0082 0x27344be87c30b9e 0x2fcc37c804102a2))) (q (q (w 0x31c40208271004a 0x2bc435784ef0066 0x3ac484401b8b72 0x2404483890b14a2) (w 0x544083810d0036 0x173c4e684ef036e 0x1c3c37c8af10d5e 0x9c44be87c317e6)) (q (w 0x9c400580410b72 0x3402085b90006 0x5613880148017 0x1042dc80030b9e) (w 0x2e0058873001a 0x364e6811105c9 0x6e00185390015 0x1c420a8e130b05)))) (q (q (q (w 0xac5cf84390a56 0xcc3f087b9018e 0xa5c6168be2804b 0x34005402789f2) (w 0x7c527400d8006 0x2224494805f0d32 0xcc661853709f2 0x107400d84051222)) (q (w 0x1ee40ad81af01ce 0x243b1877f0e5a 0x2c5788bf30fc2 0x23c044807b0006) (w 0x36020800d0106 0x104406855b001d 0x1e0426f8d58803f 0x1cc49a40359016))) (q (q (w 0xde01981110466 0xe64a681171261 0x18400282d9149d 0x159401a80d30d46) (w 0xc7c0d540058046 0x1408b892b0146 0x4e422880390f2a 0x1be438787a302b6)) (q (w 0x1ec5f980bf0012 0x2734041808f0112 0x16e416880330222 0x9c416880370082) (w 0x160e480410b72 0xcc088849b0049 0x62004c08f0112 0x3c10487ff00e2))))) (q (q (q (q (w 0x1400489c5003e 0x173c4e6808f0106 0xb44019811104e2 0xc005800d0b72) (w 0xfd451e40058082 0x9bc1b68c6f0f3e 0x1a0433683330786 0x289c4b586a90e5e)) (q (w 0x2454419877b0efa 0x2ae443881350a9a 0x47c212886310ce 0x173c23885390182) (w 0x21cc43488550016 0x2630380050006 0x4c56784510891 0x3605b85b50ca6))) (q (q (w 0xbb414b8be31022 0x219c0f2876910e2 0x2c24d85cf0082 0x181c001887310aa) (w 0x219400d886309f2 0x212007c0050012 0x2c1c34a86230782 0x2044182883310e2)) (q (w 0xe2455c887113c6 0x6c431800f09b6 0x21cc005800910ca 0x52004c0050006) (w 0x1443980090b72 0x1600185cf0082 0x1424316801710f5 0x2629f8c1100ca)))) (q (q (q (w 0x288c63685930185 0x2408f88d118c6 0x3ec3bf872d0f86 0x2bc45f9897d0c0a) (w 0x234c43c85cf140e 0x2e46380411182 0x119410488050fe9 0x3ec0048d210016)) (q (w 0x23044648879140e 0xc43fa40098082 0x2bdc40c883b11a2 0x23241f78b3b022a) (w 0x230446988c70c0e 0x8459d883a8017 0x2600488c50016 0x1cb43028c6d0a21))) (q (q (w 0x232443c827917e6 0x2bc43bf885b11a2 0x234c46085b904e2 0x2c340e580908017) (w 0x2bc43b9800b118e 0xc0208c5b0012 0x292004c00510b6 0x109409a883b0782)) (q (w 0x14e44698471023e 0x2f8c00688188017 0x1da446882ed052e 0x2c46281e509f2) (w 0x21e42e78041118e 0x14e4019849b11a6 0x156c5bc400b8c0e 0x58427c88190ad6))))))))) (q (q (q (q (q (w 0x234441d88c51846 0x2c1c480210182 0x2e29c80330082 0x36468801d0065) (w 0x3458681cb0289 0x25f457887790ee6 0x14e4019800b0022 0xc002885b0012)) (q (w 0x16e2001c03f0082 0x2a2a002c6290062 0x34b42a8823b005a 0x282c36a8069014e) (w 0x1dd404d892b000a 0x7842e78007113a 0x51c08888270846 0x28408e809500de))) (q (q (w 0x1f8438787c30f9e 0x1040018bf312fa 0x2e01380408013 0x3620684070ad1) (w 0x282c60d87c904e5 0x34289854703ce 0x59c0e289110016 0x13e45f287730f72)) (q (w 0x4ec57887e116aa 0x47404a88270012 0x44400380410846 0x26001806f028e) (w 0x2545b280290f25 0x4440f08b551406 0x104001806f028e 0xfc004800102b6)))) (q (q (q (w 0x2e09a889c8013 0x356401f85b904e9 0x11c4005841b09b2 0x26c40048041047a) (w 0x2005c003113a 0x1ec02d400d807e 0x2bc43b98b550ade 0x460e28405001f)) (q (w 0x4e26f8283016d 0x5ac0b382410279 0x384c1b9800f1a5a 0x1c3c3dc84050872) (w 0x2fcc3f0802b17ca 0x13e4505849b000e 0x10403781470222 0x108c3ba80130b9e))) (q (q (w 0xc005813b0012 0x13e4008400b807e 0x4440ad802f0276 0x2403781470002) (w 0xfc001800b113a 0x2400181cf138a 0xbc59988648003 0x2274006806f02b6)) (q (w 0x17401f8a3e8013 0x1c00288710a9a 0x2c1c02e400580de 0x1400988710a9a) (w 0x1bc4d8889d0eea 0xfc00088670006 0x1c7400180010012 0x10c0008003039e))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h95 h96 h97 h108 h110 h120 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3909,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z812,(R u98 Z1740 98),(R u120 Z2691 120)⟩,⟨⟨Z306,Z3993,Z306,Z306⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z518,Z4106,Z518,Z518⟩,Z1211,Z2086,Z3559⟩,⟨Z651,(R u32 Z1413 32),(R u110 Z2362 110),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3929,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z890 18),Z1781,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z332,(R Z4016 u126 126),Z332,Z332⟩,Z1064,Z1965,Z3323⟩,⟨⟨Z545,Z4126,Z545,Z545⟩,(R u57 Z1254 57),(R u98 Z2152 98),Z3613⟩,⟨(R u110 Z715 110),(R (R Z1469 u31 31) u61 61),(R u63 Z2402 63),Z3801⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3949,(R Z188 u66 66),(R Z188 u66 66)⟩,Z934,(R u34 Z1813 34),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨Z385,Z4038,Z385,Z385⟩,(R u82 Z1103 82),Z2013,Z3445⟩,⟨⟨Z588,Z4150,Z588,Z588⟩,(R u82 Z1325 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3661⟩,⟨(R u95 Z756 95),(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),Z3854⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3969,(R u65 Z237 65),(R u65 Z237 65)⟩,Z970,Z1875,Z3007⟩,⟨⟨(R u1 Z426 1),Z4058,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1154 u31 31) u55 55),(R u120 Z2051 120),Z3495⟩,⟨Z622,(R u95 Z1373 95),Z2247,Z3719⟩,⟨(R u32 Z787 32),(R u32 Z1623 32),Z2636,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3913,(R u65 Z28 65),(R u65 Z28 65)⟩,Z821,Z1752,Z2706⟩,⟨⟨Z314,Z3997,Z314,Z314⟩,Z1027,(R u98 Z1932 98),(R u63 Z3235 63)⟩,⟨⟨Z525,Z4112,Z525,Z525⟩,(R u120 Z1218 120),Z2103,Z3575⟩,⟨Z657,Z1428,(R (R u110 Z2376 110) u126 126),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z903 82),Z1792,(R Z2776 u56 56)⟩,⟨⟨Z341,Z4022,Z341,Z341⟩,Z1071,(R Z1983 u55 55),Z3331⟩,⟨⟨Z551,(R Z4132 u126 126),Z551,Z551⟩,(R Z1285 u121 121),Z2170,Z3617⟩,⟨Z726,(R u95 Z1487 95),(R Z2458 u46 46),Z3810⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3953,(R u1 Z195 1),(R u1 Z195 1)⟩,Z938,(R u98 Z1837 98),(R u57 Z2932 57)⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,(R u82 Z1114 82),Z2029,Z3456⟩,⟨⟨Z597,Z4156,Z597,Z597⟩,(R u82 Z1334 82),Z2227,Z3682⟩,⟨(R u95 Z764 95),Z1534,(R u98 (R u82 Z2583 82) 98),Z3861⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3973,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z981 18),Z1882,Z3087⟩,⟨⟨(R u65 Z447 65),(R Z4064 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1158,Z2055,Z3505⟩,⟨Z632,Z1394,(R (R Z2297 u46 46) u61 61),Z3726⟩,⟨(R u32 Z791 32),(R u32 (R Z1630 u31 31) 32),(R (R Z2646 u119 119) u123 123),Z3895⟩⟩⟩,⟨⟨⟨⟨Z88,Z3919,Z88,Z88⟩,(R u18 (R u1 Z833 1) 18),Z1766,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z318,Z4004,Z318,Z318⟩,Z1039,(R u110 (R u98 Z1942 98) 110),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,Z1235,(R (R Z2116 u97 97) u121 121),Z3582⟩,⟨Z664,(R Z1441 u96 96),(R u63 Z2388 63),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3939 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),(R Z1796 u97 97),(R u120 Z2795 120)⟩,⟨⟨Z346,Z4026,Z346,Z346⟩,(R u18 Z1081 18),Z1991,Z3339⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3632⟩,⟨Z737,(R u32 Z1502 32),(R u110 Z2476 110),Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3959,(R u1 Z211 1),(R u1 Z211 1)⟩,Z952,Z1852,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,Z1126,(R u120 Z2040 120),Z3463⟩,⟨⟨(R Z613 u108 108),(R Z4167 u126 126),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1344,Z2231,Z3691⟩,⟨Z778,(R u127 (R u95 Z1595 95) 127),Z2598,Z3874⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,(R u82 Z997 82),Z1892,(R Z3094 u59 59)⟩,⟨⟨Z489,Z4085,Z489,Z489⟩,(R Z1178 u119 119),Z2064,Z3536⟩,⟨Z638,(R u32 Z1400 32),(R u110 Z2307 110),Z3738⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),(R Z2670 u56 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3923,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z859 65) 82),Z1777,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z328,Z4008,Z328,Z328⟩,Z1048,(R u98 Z1950 98),Z3317⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,(R u57 Z1245 57),(R u34 Z2132 34),Z3594⟩,⟨(R Z694 u46 46),Z1453,(R u63 Z2396 63),Z3793⟩⟩,⟨⟨⟨Z184,Z3943,Z184,Z184⟩,Z917,(R u34 Z1801 34),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z377,Z4032,Z377,Z377⟩,(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),Z3395⟩,⟨⟨Z562,Z4142,Z562,Z562⟩,(R u18 Z1305 18),Z2211,Z3641⟩,⟨(R Z749 u31 31),Z1507,Z2511,Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3963,(R u65 Z227 65),(R u65 Z227 65)⟩,Z964,Z1866,(R u57 Z2969 57)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1135,Z2044,Z3488⟩,⟨(R Z617 u108 108),(R (R Z1364 u31 31) u59 59),Z2240,Z3704⟩,⟨(R u32 Z783 32),(R (R u95 Z1600 95) u96 96),(R (R Z2619 u55 55) u59 59),Z3879⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3983,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1008 82),(R Z1900 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4101 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1190 32),(R u57 Z2076 57),Z3543⟩,⟨Z645,(R u32 Z1406 32),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z805,(R u98 Z1735 98),(R u120 Z2680 120),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3910,(R u65 Z24 65),(R u65 Z24 65)⟩,Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 Z2692 120)⟩,⟨⟨Z308,Z3994,Z308,Z308⟩,Z1021,(R u34 Z1911 34),(R Z3199 u61 61)⟩,⟨⟨Z519,Z4107,Z519,Z519⟩,(R u120 Z1212 120),Z2091,Z3561⟩,⟨Z652,Z1418,(R u110 Z2364 110),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),Z1789,Z2753⟩,⟨⟨Z333,Z4017,Z333,Z333⟩,Z1065,Z1971,Z3325⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,Z1256,(R u110 (R u98 Z2160 98) 110),Z3614⟩,⟨Z718,(R (R Z1470 u31 31) u61 61),Z2435,Z3803⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3950,(R Z190 u66 66),(R Z190 u66 66)⟩,Z935,(R u98 Z1826 98),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,(R u82 Z1107 82),Z2016,Z3446⟩,⟨⟨Z590,(R Z4151 u126 126),Z590,Z590⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨(R u95 Z758 95),Z1520,(R u34 (R u18 Z2560 18) 34),Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3970,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z971 18),Z1877,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1155 u31 31) u55 55),Z2052,Z3496⟩,⟨Z628,Z1375,Z2249,Z3722⟩,⟨Z788,(R u32 Z1624 32),(R (R Z2641 u119 119) u123 123),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3916,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z824 u96 96),Z1763,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z315,Z3998,Z315,Z315⟩,Z1032,(R u110 (R u98 Z1936 98) 110),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z528,(R Z4113 u126 126),Z528,Z528⟩,(R u120 Z1224 120),(R (R Z2111 u97 97) u121 121),Z3577⟩,⟨Z659,Z1430,(R (R u110 Z2380 110) u126 126),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z906 82),(R Z1793 u97 97),(R Z2779 u56 56)⟩,⟨⟨Z342,Z4023,Z342,Z342⟩,Z1074,(R Z1984 u55 55),Z3333⟩,⟨⟨Z554,Z4133,Z554,Z554⟩,(R Z1286 u121 121),Z2172,Z3618⟩,⟨Z729,(R Z1498 u125 125),(R Z2459 u46 46),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3954,(R u1 Z205 1),(R u1 Z205 1)⟩,Z940,(R u98 Z1838 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z402,Z4043,Z402,Z402⟩,(R u82 Z1115 82),(R Z2032 u56 56),Z3458⟩,⟨⟨Z599,(R Z4157 u126 126),Z599,Z599⟩,Z1337,Z2228,Z3684⟩,⟨(R u95 Z767 95),(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z3866⟩⟩,⟨⟨⟨Z275,Z3974,Z275,Z275⟩,(R u18 Z982 18),Z1886,Z3091⟩,⟨⟨(R u65 Z450 65),Z4079,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u95 Z1160 95),(R u120 Z2056 120),Z3517⟩,⟨Z633,(R u32 Z1395 32),(R (R Z2299 u46 46) u61 61),Z3733⟩,⟨Z792,(R u32 (R Z1631 u31 31) 32),Z2647,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3920,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z836 1) 18),Z1768,Z2733⟩,⟨⟨Z319,Z4005,Z319,Z319⟩,Z1043,(R u98 Z1943 98),(R u63 Z3270 63)⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,Z1236,Z2117,Z3589⟩,⟨Z669,(R Z1442 u96 96),(R u63 Z2390 63),Z3789⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,(R u82 Z912 82),(R Z1798 u97 97),(R Z2804 u126 126)⟩,⟨⟨Z347,Z4027,Z347,Z347⟩,(R u18 Z1082 18),Z1997,Z3341⟩,⟨⟨Z558,Z4139,Z558,Z558⟩,(R u18 Z1299 18),(R Z2193 u59 59),Z3633⟩,⟨Z739,(R u32 Z1503 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3960 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,Z961,Z1854,Z2965⟩,⟨⟨Z406,(R Z4049 u126 126),Z406,Z406⟩,Z1129,Z2041,Z3464⟩,⟨(R Z614 u108 108),Z1349,Z2233,Z3692⟩,⟨Z779,(R u127 (R u95 Z1597 95) 127),Z2610,Z3875⟩⟩,⟨⟨⟨Z288,(R Z3980 u126 126),Z288,Z288⟩,(R u82 Z998 82),Z1893,(R Z3096 u59 59)⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,Z1182,(R u57 Z2067 57),Z3538⟩,⟨Z639,(R u32 Z1401 32),(R u110 Z2309 110),Z3739⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1669 1) 34),(R Z2673 u56 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3924,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z862 65) 82),Z1778,(R Z2749 u119 119)⟩,⟨⟨Z329,Z4013,Z329,Z329⟩,Z1053,Z1958,Z3318⟩,⟨⟨Z542,(R Z4123 u126 126),Z542,Z542⟩,Z1247,(R u34 Z2137 34),Z3595⟩,⟨(R Z695 u46 46),Z1455,(R u63 Z2398 63),Z3794⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,Z922,(R u34 Z1802 34),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z380,(R Z4033 u126 126),Z380,Z380⟩,(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),Z3424⟩,⟨⟨Z564,Z4143,Z564,Z564⟩,(R u82 Z1319 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3642⟩,⟨(R Z750 u31 31),Z1510,(R (R Z2538 u97 97) u121 121),Z3840⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3964,(R u65 Z231 65),(R u65 Z231 65)⟩,Z965,Z1867,(R u57 Z2971 57)⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1141,(R u120 Z2045 120),Z3489⟩,⟨Z618,(R (R Z1366 u31 31) u59 59),Z2241,Z3706⟩,⟨Z784,(R u32 Z1617 32),(R (R Z2620 u55 55) u59 59),Z3880⟩⟩,⟨⟨⟨Z300,Z3984,Z300,Z300⟩,(R u82 Z1009 82),(R Z1901 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R u32 Z1196 32),Z2077,Z3546⟩,⟨Z646,(R u32 Z1407 32),(R u110 Z2356 110),Z3759⟩,⟨Z807,(R u98 Z1736 98),Z2681,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,Z1746,Z2697⟩,⟨⟨Z309,Z3995,Z309,Z309⟩,Z1023,(R u34 Z1917 34),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z522,Z4108,Z522,Z522⟩,Z1214,Z2094,Z3572⟩,⟨Z653,Z1423,(R u110 Z2368 110),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z901 82),Z1790,Z2761⟩,⟨⟨Z335,Z4018,Z335,Z335⟩,Z1069,(R Z1979 u55 55),Z3327⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,Z1267,(R u110 (R u98 Z2161 98) 110),Z3615⟩,⟨Z724,(R (R Z1471 u31 31) u61 61),Z2453,Z3806⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3951,(R Z191 u66 66),(R Z191 u66 66)⟩,Z936,(R u98 Z1828 98),(R u57 Z2921 57)⟩,⟨⟨Z387,Z4040,Z387,Z387⟩,(R u82 Z1109 82),Z2020,Z3447⟩,⟨⟨Z593,(R Z4152 u126 126),Z593,Z593⟩,(R u82 Z1329 82),Z2224,Z3668⟩,⟨Z761,Z1525,(R u34 (R u18 Z2561 18) 34),Z3859⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3971,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z972 18),Z1880,Z3071⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1156,(R u120 Z2053 120),Z3498⟩,⟨Z630,(R u95 Z1384 95),Z2276,Z3724⟩,⟨(R u32 Z789 32),(R u32 (R Z1628 u31 31) 32),(R (R Z2642 u119 119) u123 123),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3917 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z827 u96 96),Z1764,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z316,Z3999,Z316,Z316⟩,Z1037,(R u98 Z1937 98),(R u63 Z3265 63)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,(R u120 Z1227 120),(R (R Z2114 u97 97) u121 121),Z3578⟩,⟨Z660,Z1436,(R (R u110 Z2381 110) u126 126),Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z907 82),(R Z1794 u97 97),(R u120 Z2782 120)⟩,⟨⟨Z344,Z4024,Z344,Z344⟩,Z1076,Z1985,Z3335⟩,⟨⟨Z555,Z4134,Z555,Z555⟩,Z1288,Z2174,Z3619⟩,⟨Z731,Z1500,Z2460,Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3955,(R u1 Z206 1),(R u1 Z206 1)⟩,Z941,(R u98 Z1841 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,(R u82 Z1120 82),(R Z2034 u56 56),Z3460⟩,⟨⟨Z608,Z4160,Z608,Z608⟩,Z1341,Z2229,Z3686⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2587 82) 98),Z3868⟩⟩,⟨⟨⟨Z276,Z3975,Z276,Z276⟩,(R u18 Z983 18),Z1887,(R Z3092 u59 59)⟩,⟨⟨Z455,Z4081,Z455,Z455⟩,Z1161,(R u120 Z2057 120),Z3521⟩,⟨Z634,Z1398,(R (R Z2300 u46 46) u61 61),Z3735⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1663 1) 34),Z2655,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3921,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z838 1) 18),Z1769,Z2736⟩,⟨⟨Z320,Z4006,Z320,Z320⟩,Z1044,(R u110 (R u98 Z1948 98) 110),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z536,Z4118,Z536,Z536⟩,(R u57 Z1239 57),(R u34 Z2119 34),Z3591⟩,⟨Z671,Z1447,(R u63 Z2392 63),Z3791⟩⟩,⟨⟨⟨Z172,Z3941,Z172,Z172⟩,(R u82 Z914 82),Z1799,(R u120 Z2897 120)⟩,⟨⟨Z349,Z4028,Z349,Z349⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z3372⟩,⟨⟨Z559,(R Z4140 u126 126),Z559,Z559⟩,(R u18 Z1302 18),(R Z2195 u59 59),Z3635⟩,⟨(R Z747 u31 31),(R u32 Z1504 32),Z2488,Z3833⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3961,(R u1 Z213 1),(R u1 Z213 1)⟩,Z962,Z1855,(R u57 Z2966 57)⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1130,Z2042,Z3465⟩,⟨(R Z615 u108 108),Z1355,Z2235,Z3697⟩,⟨(R u32 Z780 32),(R u127 (R u95 Z1598 95) 127),(R (R Z2615 u55 55) u59 59),Z3876⟩⟩,⟨⟨⟨Z293,Z3981,Z293,Z293⟩,(R u82 Z1000 82),Z1894,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z498,Z4093,Z498,Z498⟩,(R u32 Z1184 32),(R u57 Z2070 57),Z3539⟩,⟨Z640,Z1403,(R u110 Z2311 110),Z3741⟩,⟨(R u32 Z797 32),(R u34 Z1719 34),(R u120 Z2678 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z864 65) 82),Z1779,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z330,Z4014,Z330,Z330⟩,Z1057,Z1959,Z3319⟩,⟨⟨Z543,Z4124,Z543,Z543⟩,(R u57 Z1248 57),(R u110 (R u98 Z2148 98) 110),Z3596⟩,⟨Z702,Z1464,(R u63 Z2399 63),Z3799⟩⟩,⟨⟨⟨Z186,Z3945,Z186,Z186⟩,Z924,(R u34 Z1810 34),(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨Z382,Z4034,Z382,Z382⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z3437⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R u82 Z1322 82),(R (R Z2218 u108 108) u111 111),Z3644⟩,⟨(R u95 Z753 95),(R u32 Z1513 32),(R (R Z2539 u97 97) u121 121),Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3965,(R u65 Z232 65),(R u65 Z232 65)⟩,Z966,Z1868,(R u57 Z2972 57)⟩,⟨⟨(R u1 Z421 1),Z4056,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1151 u31 31) u55 55),Z2046,Z3491⟩,⟨Z620,(R (R Z1367 u31 31) u59 59),Z2242,Z3716⟩,⟨(R u32 Z785 32),(R u32 Z1618 32),Z2623,Z3881⟩⟩,⟨⟨⟨Z302,Z3985,Z302,Z302⟩,(R u82 Z1010 82),(R Z1903 u97 97),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,(R u32 Z1199 32),(R u57 Z2080 57),Z3547⟩,⟨Z648,(R u32 Z1411 32),(R u110 Z2357 110),Z3760⟩,⟨Z808,(R u98 Z1737 98),Z2682,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3912,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,Z1751,Z2700⟩,⟨⟨Z310,Z3996,Z310,Z310⟩,Z1025,(R u34 Z1918 34),(R (R Z3201 u46 46) u61 61)⟩,⟨⟨Z524,Z4109,Z524,Z524⟩,(R u120 Z1215 120),Z2097,Z3574⟩,⟨Z654,Z1424,(R u110 Z2370 110),Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3932,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z902 82),Z1791,Z2762⟩,⟨⟨Z336,Z4020,Z336,Z336⟩,Z1070,(R Z1982 u55 55),Z3328⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R Z1283 u121 121),(R u98 Z2163 98),Z3616⟩,⟨Z725,(R (R Z1473 u31 31) u61 61),(R Z2456 u46 46),Z3809⟩⟩,⟨⟨⟨Z194,Z3952,Z194,Z194⟩,Z937,(R u98 Z1829 98),(R u57 Z2922 57)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R u82 Z1113 82),Z2026,Z3452⟩,⟨⟨Z594,Z4153,Z594,Z594⟩,(R u82 Z1332 82),Z2226,Z3670⟩,⟨(R u95 Z762 95),Z1532,(R u98 (R u82 Z2577 82) 98),Z3860⟩⟩,⟨⟨⟨Z244,Z3972,Z244,Z244⟩,(R u18 Z974 18),Z1881,Z3085⟩,⟨⟨(R u65 Z443 65),Z4063,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1157 95),(R u120 Z2054 120),Z3500⟩,⟨Z631,(R Z1391 u123 123),Z2294,Z3725⟩,⟨Z790,(R u32 (R Z1629 u31 31) 32),(R (R Z2645 u119 119) u123 123),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3918,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z828 u96 96),Z1765,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z317,Z4000,Z317,Z317⟩,Z1038,(R u98 Z1938 98),(R u63 Z3267 63)⟩,⟨⟨Z530,Z4115,Z530,Z530⟩,(R Z1229 u96 96),(R (R Z2115 u97 97) u121 121),Z3579⟩,⟨Z663,Z1440,(R u63 Z2385 63),Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z909 82),(R Z1795 u97 97),(R u120 Z2783 120)⟩,⟨⟨Z345,Z4025,Z345,Z345⟩,(R u18 Z1077 18),Z1988,Z3337⟩,⟨⟨Z556,Z4135,Z556,Z556⟩,(R u18 Z1290 18),Z2179,Z3620⟩,⟨Z735,(R u32 Z1501 32),(R Z2461 u46 46),Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3956,(R u1 Z207 1),(R u1 Z207 1)⟩,Z951,(R Z1850 u108 108),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z404,Z4045,Z404,Z404⟩,(R u82 Z1121 82),Z2039,Z3462⟩,⟨⟨Z612,(R Z4161 u126 126),Z612,Z612⟩,Z1343,Z2230,Z3690⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),Z2594,Z3873⟩⟩,⟨⟨⟨Z277,Z3976,Z277,Z277⟩,(R u18 Z985 18),Z1888,(R Z3093 u59 59)⟩,⟨⟨Z486,Z4083,Z486,Z486⟩,(R u95 Z1169 95),Z2059,Z3524⟩,⟨Z637,(R u32 Z1399 32),(R Z2302 u61 61),Z3737⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1666 1) 34),Z2656,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3922,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z840 1) 18),Z1770,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z322,Z4007,Z322,Z322⟩,Z1046,(R u110 (R u98 Z1949 98) 110),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z539,Z4119,Z539,Z539⟩,(R u57 Z1242 57),(R u34 Z2125 34),Z3593⟩,⟨Z674,Z1452,(R u63 Z2394 63),Z3792⟩⟩,⟨⟨⟨Z176,Z3942,Z176,Z176⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),(R u120 Z2904 120)⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,(R u18 Z1087 18),(R Z2006 u111 111),Z3384⟩,⟨⟨Z560,Z4141,Z560,Z560⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3639⟩,⟨(R Z748 u31 31),Z1506,(R u57 Z2499 57),Z3835⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3962,(R u65 Z226 65),(R u65 Z226 65)⟩,Z963,Z1860,(R u57 Z2968 57)⟩,⟨⟨(R u1 Z411 1),Z4053,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1132,(R u120 Z2043 120),Z3467⟩,⟨(R Z616 u108 108),(R (R Z1363 u31 31) u59 59),Z2236,Z3703⟩,⟨Z781,(R u127 (R u95 Z1599 95) 127),(R (R Z2616 u55 55) u59 59),Z3878⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3982,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1007 82),Z1898,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,(R u32 Z1187 32),(R u57 Z2074 57),Z3540⟩,⟨Z643,Z1404,Z2320,Z3756⟩,⟨Z804,(R u34 (R Z1729 u2 2) 34),(R u120 Z2679 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z866 65) 82),Z1780,(R Z2751 u125 125)⟩,⟨⟨Z331,(R Z4015 u126 126),Z331,Z331⟩,Z1058,Z1962,Z3321⟩,⟨⟨Z544,Z4125,Z544,Z544⟩,(R u57 Z1251 57),(R u98 Z2151 98),Z3602⟩,⟨(R u110 Z704 110),(R Z1468 u31 31),(R u63 Z2401 63),Z3800⟩⟩,⟨⟨⟨Z187,Z3947,Z187,Z187⟩,Z926,(R u34 Z1811 34),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨Z384,Z4036,Z384,Z384⟩,(R u18 Z1095 18),Z2011,Z3441⟩,⟨⟨Z569,Z4149,Z569,Z569⟩,(R u82 Z1323 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3651⟩,⟨Z755,(R u32 Z1515 32),(R u34 (R u18 Z2551 18) 34),Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3967,(R u65 Z233 65),(R u65 Z233 65)⟩,Z967,Z1874,Z2991⟩,⟨⟨(R u1 Z423 1),Z4057,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1153 u31 31) u55 55),(R u120 Z2047 120),Z3493⟩,⟨Z621,(R u95 Z1372 95),Z2243,Z3718⟩,⟨Z786,(R u32 Z1620 32),Z2630,Z3882⟩⟩,⟨⟨⟨Z305,Z3986,Z305,Z305⟩,(R u82 Z1011 82),Z1905,Z3195⟩,⟨⟨Z517,Z4105,Z517,Z517⟩,(R Z1205 u56 56),(R u57 Z2083 57),Z3553⟩,⟨Z650,(R u32 Z1412 32),(R u110 Z2359 110),Z3762⟩,⟨Z810,(R u98 Z1739 98),(R u120 Z2690 120),Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
