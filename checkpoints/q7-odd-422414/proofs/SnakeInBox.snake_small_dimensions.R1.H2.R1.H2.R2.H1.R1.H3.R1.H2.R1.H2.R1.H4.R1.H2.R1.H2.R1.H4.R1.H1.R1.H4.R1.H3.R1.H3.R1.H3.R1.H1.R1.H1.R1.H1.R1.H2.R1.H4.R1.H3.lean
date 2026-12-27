import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2521467 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825065027) (lf 90119) (lf 90119)) (lf 132503030849709) (lf 52232775721031) (lf 3244331)) (node (lf 11745222791) (lf 101717040857256) (lf 893029) (lf 3539291)) (node (lf 51129237069837) (lf 1876173) (lf 139104127393965) (lf 3539327)) (node (lf 12416589993) (lf 7315529805) (lf 136905574121688) (lf 14362001443))) (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 100617462112403) (lf 1777753) (lf 3424567)) (node (lf 5570256915) (lf 102816351084699) (lf 1044962122311188646) (lf 3342697)) (node (lf 1466531) (lf 118210990497927) (lf 62129722695761) (lf 16643981328)) (node (lf 96218878664843) (lf 14027448519) (lf 139104597409980) (lf 11677466670))) (node (node (node (lf 13423149193) (lf 16643981402) (lf 13423149193) (lf 13423149193)) (lf 16443220149) (lf 51133398278219) (lf 3473729)) (node (lf 47830433718291) (lf 95507501207548606221221916) (lf 136904835670185) (lf 3539313)) (node (lf 56628540153895) (lf 7047094345) (lf 7852417075) (lf 15704342552)) (node (lf 11879686315) (lf 16174948557) (lf 3195139) (lf 117659958689846))) (node (node (node (lf 15944059559947) (lf 131957099724906) (lf 15944059559947) (lf 15944059559947)) (lf 828762948696850582) (lf 138553297895628) (lf 3457359)) (node (lf 48929945346057) (lf 11806492703664705601592) (lf 68727060930667) (lf 3506553)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 136905641074869) (lf 15435874332)) (node (lf 11879702695) (lf 14228807826) (lf 3522841) (lf 126456320278586)))) (node (node (node (node (lf 9518817198302440800262) (lf 1876035) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131953275011240) (lf 12617996333166656897094) (lf 3408175)) (node (lf 44531361898509) (lf 1531963) (lf 1941733) (lf 3309923)) (node (lf 10478164998020038557708) (lf 47834058006599) (lf 1974503) (lf 11677319184)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 2072701) (lf 1876003))) (node (node (node (lf 11208302727) (lf 14362124374) (lf 11208302727) (lf 11208302727)) (lf 4094074931) (lf 48934106505241) (lf 3359035)) (node (lf 14161207443) (lf 103366643761306) (lf 62129454243881) (lf 3457387)) (node (lf 1417379) (lf 127008023044231) (lf 62129454063665) (lf 1335320)) (node (lf 129205167055019) (lf 936862535504150670) (lf 1056863) (lf 11677679662))) (node (node (node (lf 5033287691) (lf 15704342629) (lf 5033287691) (lf 5033287691)) (lf 30239992635415) (lf 12765570287955625001034) (lf 3178821)) (node (lf 47832446984211) (lf 103916332548268) (lf 1925227) (lf 3473779)) (node (lf 56628540137479) (lf 14564270279) (lf 203417436438578) (lf 286748)) (node (lf 15906250925) (lf 50033618231379) (lf 3326211) (lf 126456051843126))) (node (node (node (lf 112711552835723) (lf 138554572243056) (lf 112711552835723) (lf 112711552835723)) (lf 35737953558581) (lf 1810649) (lf 3391829)) (node (lf 10330573028832560988168) (lf 581699) (lf 59930564993069) (lf 3375485)) (node (lf 1384489) (lf 99739700883462732043010058) (lf 2039929) (lf 16912449564)) (node (lf 11745419407) (lf 7852499029) (lf 3178789) (lf 138550948364346)))) (node (node (node (node (lf 1204363) (lf 16643981379) (lf 1204363) (lf 1204363)) (lf 3959857203) (lf 119311441748167) (lf 3522863)) (node (lf 10035389090457605750796) (lf 32439015923739) (lf 57731273252903) (lf 3424615)) (node (lf 10335993998) (lf 47834057990151) (lf 1925327) (lf 548880)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 14020102025498824900668) (lf 15704809578))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 7852236853) (lf 14564384981) (lf 3522875)) (node (lf 7748434236364146507923) (lf 35738222026797) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 1876137) (lf 1035945575462789254) (lf 13577380161132188794928) (lf 524312)) (node (lf 1417261) (lf 62127843434569) (lf 8658067577) (lf 128654538260526))) (node (node (node (lf 10403029131) (lf 16643981413) (lf 10403029131) (lf 10403029131)) (lf 11437260579116744491030) (lf 1810525) (lf 3342661)) (node (lf 118209782145171) (lf 4362592303) (lf 58830516477995) (lf 3309941)) (node (lf 100617059377319) (lf 14027399305) (lf 8121131093) (lf 12482723868)) (node (lf 1433647) (lf 6107619411) (lf 3482023) (lf 138550679928886))) (node (node (lf 25839664226315) (lf 66524279136281) (lf 7181492323) (lf 3473751)) (node (lf 50031738724379) (lf 598083) (lf 110016824868412175078228012) (lf 3473789)) (node (lf 7046766631) (lf 113263389532298) (lf 13872528070710125199448) (lf 12215148598)) (node (lf 35737416622121) (lf 16443416787) (lf 3309861) (lf 737344)))) (node (node (node (node (lf 1105927) (lf 13825253454) (lf 1105927) (lf 1105927)) (lf 3691405331) (lf 972895731106496662) (lf 3309875)) (node (lf 1812127763) (lf 11584834533905444192282) (lf 1612345848116068390) (lf 3178857)) (node (lf 417827) (lf 118211393167559) (lf 1695919) (lf 1875984)) (node (lf 90067113590792198824411146) (lf 12322848423588720623630) (lf 139104664527037) (lf 16644333688))) (node (node (node (lf 13745036271623) (lf 1876058) (lf 13745036271623) (lf 13745036271623)) (lf 16443154611) (lf 16711885013) (lf 3350935)) (node (lf 46731190542357) (lf 35738221977629) (lf 136904835915977) (lf 3408241)) (node (lf 1026919682631073954) (lf 5973286983) (lf 132507057856721) (lf 737304)) (node (lf 4094042157) (lf 62127843385361) (lf 8658034753) (lf 102266795671606))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 100617327796375) (lf 51133398229021) (lf 3440973)) (node (lf 118209782145159) (lf 11732417495893935570990) (lf 1630361895557480490) (lf 3408249)) (node (lf 100617059360903) (lf 8560262142083443769480) (lf 66528305913909) (lf 14362001436)) (node (lf 11142112670088899674150) (lf 102157552558725185994768402) (lf 3162383) (lf 117660227125306))) (node (node (lf 43433863553039) (lf 66524816023593) (lf 128658163130530) (lf 3391835)) (node (lf 12550627475) (lf 1679561) (lf 139104127639725) (lf 3408255)) (node (lf 7046766601) (lf 5436448843) (lf 136905641238745) (lf 1335360)) (node (lf 62126769446957) (lf 16443482325) (lf 3260711) (lf 15704342592))))) (node (node (node (node (node (lf 548871) (lf 14362001475) (lf 548871) (lf 548871)) (lf 97318457409704) (lf 52232641470535) (lf 3309867)) (node (lf 13892706439) (lf 136351858475188) (lf 958565) (lf 3318163)) (node (lf 10478164980977407000588) (lf 1876181) (lf 9298240007368016167084) (lf 196624)) (node (lf 15637815465) (lf 7315628109) (lf 136905574121656) (lf 14362632278))) (node (node (node (lf 4764917767) (lf 136353267253326) (lf 4764917767) (lf 4764917767)) (lf 102816619585683) (lf 66526426882133) (lf 3473719)) (node (lf 82814444134824463330082835) (lf 846779546229620890) (lf 1908841) (lf 3359083)) (node (lf 1859747) (lf 127007083520135) (lf 62129722695729) (lf 16912449552)) (node (lf 102815948431499) (lf 13893198023) (lf 139104597278908) (lf 11677491246))) (node (node (node (lf 1138699) (lf 16912449626) (lf 1138699) (lf 1138699)) (lf 1499191) (lf 51133398212635) (lf 3506497)) (node (lf 30238247673863) (lf 95509714816837451367415836) (lf 9150666052579048063176) (lf 3359091)) (node (lf 30239724199943) (lf 7047159881) (lf 6644457523) (lf 16107044888)) (node (lf 12684992683) (lf 16174948553) (lf 3227907) (lf 12214550582))) (node (node (node (lf 24740957888523) (lf 136355146301546) (lf 24740957888523) (lf 24740957888523)) (lf 101167352037526) (lf 6376087639) (lf 3490127)) (node (lf 48932092846103) (lf 11806492703664705601584) (lf 62129722712141) (lf 3539321)) (node (lf 8486285992611741450374) (lf 50033081278475) (lf 1135043461982748852) (lf 15704342556)) (node (lf 11879702671) (lf 14363025554) (lf 3244315) (lf 128655343566906)))) (node (node (node (node (lf 1138823) (lf 15435874371) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 12617996333166656897046) (lf 3440943)) (node (lf 44533509398543) (lf 33539064487979) (lf 2007269) (lf 3342691)) (node (lf 1269911) (lf 56630151028807) (lf 1974479) (lf 12214255632)) (node (lf 1400875) (lf 15906480331) (lf 68727329366109) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 15369683030) (lf 10134610055) (lf 10134610055)) (lf 7852171315) (lf 66526426882073) (lf 3391803)) (node (lf 12013756563) (lf 102816283967642) (lf 66527500754985) (lf 3506539)) (node (lf 1482915) (lf 1035945575865450695) (lf 13577380161132188991568) (lf 11677319192)) (node (lf 129205167022219) (lf 1712209) (lf 1056831) (lf 11677769774))) (node (node (node (lf 2885902347) (lf 15705350250) (lf 2885902347) (lf 2885902347)) (lf 11437260579666835947558) (lf 12765570287955625000986) (lf 3195205)) (node (lf 47832446984199) (lf 138551150149804) (lf 59930565173323) (lf 3506547)) (node (lf 88858040197222780681601030) (lf 15638012103) (lf 203416228479026) (lf 1335324)) (node (lf 12684992653) (lf 5839167571) (lf 3350935) (lf 128655075131446))) (node (node (node (lf 11543879818) (lf 138555109113976) (lf 11543879818) (lf 11543879818)) (lf 35737953558569) (lf 1810641) (lf 3359063)) (node (lf 1269787) (lf 614467) (lf 68727060930637) (lf 3391869)) (node (lf 3288670247) (lf 129206509478091) (lf 66528306077785) (lf 11677319203)) (node (lf 792729753094504590) (lf 102762974726248130400632852) (lf 3195173) (lf 548928)))) (node (node (node (node (lf 1335435) (lf 16912449603) (lf 1335435) (lf 1335435)) (lf 3557187603) (lf 119311441748119) (lf 3162419)) (node (lf 10035389090457605750792) (lf 11584834534455804051498) (lf 56631493189671) (lf 3457383)) (node (lf 1335331) (lf 56630151012359) (lf 1925295) (lf 13825064976)) (node (lf 58827831894059) (lf 1695823) (lf 14020102025498824769596) (lf 16107044899))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 93091568025198314593337364) (lf 14564384969) (lf 3277117)) (node (lf 15944596496403) (lf 35738222026781) (lf 108807751456828358694338600) (lf 3342701)) (node (lf 1482925) (lf 1035945575865442438) (lf 13577380161131920359472) (lf 548888)) (node (lf 3288703019) (lf 44535523123217) (lf 8658067569) (lf 131953073193006))) (node (node (node (lf 13624254603) (lf 16644874360) (lf 13624254603) (lf 13624254603)) (lf 101717107957927) (lf 68725718605909) (lf 3162439)) (node (lf 12282159239) (lf 4228341815) (lf 1630362445917470794) (lf 3342709)) (node (lf 96218610196615) (lf 15638143177) (lf 8121131061) (lf 524316)) (node (lf 26941189349415) (lf 50033618214931) (lf 3514795) (lf 12482773050))) (node (node (lf 43431850270731) (lf 35737953542169) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 50031738707987) (lf 696387) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 3825606697) (lf 128656552321162) (lf 13872528070710125199416) (lf 12482723875)) (node (lf 35737416622097) (lf 14832836821) (lf 3326245) (lf 827456)))) (node (node (node (node (lf 1543626759) (lf 15369617486) (lf 1543626759) (lf 1543626759)) (lf 3959840787) (lf 118761685926038) (lf 3391797)) (node (lf 3422740499) (lf 103916399648939) (lf 1612345298024710182) (lf 3211625)) (node (lf 811043) (lf 127007486189767) (lf 1080992568866095278) (lf 15435874320)) (node (lf 90068884478223274941366282) (lf 12322848423588720590862) (lf 139104664395965) (lf 16912769148))) (node (node (node (lf 40133852274697) (lf 15435874394) (lf 40133852274697) (lf 40133852274697)) (lf 12685090997) (lf 16711885001) (lf 3375425)) (node (lf 14228553877) (lf 35738221912093) (lf 136904835915945) (lf 3441009)) (node (lf 1368103) (lf 7047028807) (lf 1085497268139327664) (lf 827416)) (node (lf 7315267629) (lf 14027448525) (lf 8657969217) (lf 12214337590))) (node (node (node (lf 13624369291) (lf 131956831289446) (lf 13624369291) (lf 13624369291)) (lf 828762948696850582) (lf 68725718605853) (lf 3359055)) (node (lf 963870385950048390) (lf 35738222010417) (lf 15772442795) (lf 3424633)) (node (lf 127005875364007) (lf 1663051) (lf 112434676557187076642734132) (lf 737308)) (node (lf 11142112670088899674126) (lf 118211795902611) (lf 3522833) (lf 12482986042))) (node (node (lf 9961593089371192508422) (lf 66524816023577) (lf 1876069) (lf 3440987)) (node (lf 12550627467) (lf 1745097) (lf 139104396091597) (lf 3441023)) (node (lf 11879653543) (lf 6241755211) (lf 136905641238713) (lf 548899)) (node (lf 35737416572945) (lf 1761367) (lf 3309863) (lf 16107044928))))) (node (node (node (node (node (lf 548875) (lf 737347) (lf 548875) (lf 548875)) (lf 131953275027628) (lf 52232641470487) (lf 3391789)) (node (lf 13892968591) (lf 136351858475176) (lf 1876195) (lf 3514795)) (node (lf 10478164998020038606868) (lf 125358554317000) (lf 8855504637150434525356) (lf 229392)) (node (lf 12416524425) (lf 100344827939109294114947084) (lf 136905573990584) (lf 737315))) (node (node (node (lf 4765048839) (lf 138552290541646) (lf 4765048839) (lf 4765048839)) (lf 819754100241744018) (lf 48934106603545) (lf 3506487)) (node (lf 10403111059) (lf 103366643826858) (lf 66528037642343) (lf 3391851)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 70926084186193) (lf 229400)) (node (lf 129205167038635) (lf 13893197967) (lf 139104060407996) (lf 113261375242286))) (node (node (node (lf 1812062219) (lf 15435874405) (lf 1812062219) (lf 1812062219)) (lf 31339772796967) (lf 52232909840411) (lf 3522881)) (node (lf 47830433718279) (lf 139100906021045) (lf 8855486620552901755048) (lf 3391859)) (node (lf 56628540203047) (lf 7047028745) (lf 203417436569682) (lf 16643981336)) (node (lf 15906218155) (lf 1080978823360118984) (lf 3260675) (lf 12214640694))) (node (node (node (lf 24740957921293) (lf 138554169589866) (lf 24740957921293) (lf 24740957921293)) (lf 100617260679318) (lf 6376087631) (lf 3539279)) (node (lf 10330428896601853558792) (lf 11806492703664705568816) (lf 62129722712109) (lf 3187075)) (node (lf 8486322021408760414342) (lf 58829174300683) (lf 1117027413064843444) (lf 16107044892)) (node (lf 96218744414351) (lf 1744981) (lf 3391773) (lf 131953878499386)))) (node (node (node (node (lf 1204359) (lf 15704342595) (lf 1204359) (lf 1204359)) (lf 3691421747) (lf 12617996333166656798742) (lf 3457327)) (node (lf 44531361882121) (lf 33539064487963) (lf 1892455) (lf 3359079)) (node (lf 1269903) (lf 56630687899719) (lf 1974447) (lf 12482723856)) (node (lf 32438747504683) (lf 15906513101) (lf 68727329366077) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 4094107701) (lf 66526426865689) (lf 3473723)) (node (lf 14161240211) (lf 1548349) (lf 66528037642313) (lf 3539307)) (node (lf 1417385) (lf 963883583378350214) (lf 13577380161132188991536) (lf 12214255640)) (node (lf 8633859947400709554314) (lf 62127843434573) (lf 778303) (lf 15369355310))) (node (node (node (lf 5033385995) (lf 16107044965) (lf 5033385995) (lf 5033385995)) (lf 11437260579666835947542) (lf 12765570287955624935450) (lf 3227973)) (node (lf 12282159251) (lf 4362592315) (lf 59930565173291) (lf 3539315)) (node (lf 88859811084653856798556166) (lf 14564335817) (lf 2007157) (lf 11677319196)) (node (lf 15906349229) (lf 6107603027) (lf 3416479) (lf 131953610063926))) (node (node (lf 13691363466) (lf 35737953558553) (lf 1777873) (lf 3408215)) (node (lf 50029725442067) (lf 680003) (lf 68727060930605) (lf 3416479)) (node (lf 3825541159) (lf 113813212455051) (lf 66528306077753) (lf 11678277678)) (node (lf 1450033) (lf 14564368595) (lf 3227941) (lf 13825065024)))) (node (node (node (node (lf 1335443) (lf 117661569302606) (lf 1335443) (lf 1335443)) (lf 32439284424723) (lf 119311441649815) (lf 3195187)) (node (lf 10035389090457605734408) (lf 11584834534455804051482) (lf 1612345848116297798) (lf 3506535)) (node (lf 319523) (lf 56630687883271) (lf 1892559) (lf 14362001424)) (node (lf 58827026554891) (lf 43435743043599) (lf 14020102025498287898684) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 12416622771) (lf 16711885015) (lf 3326269)) (node (lf 46732801122323) (lf 68723839311931) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 1876141) (lf 1646665) (lf 16175177937) (lf 13825064984)) (node (lf 4094009387) (lf 62127843434513) (lf 8658067521) (lf 136351119769646))) (node (node (node (lf 11476787339) (lf 16912449637) (lf 11476787339) (lf 11476787339)) (lf 101717107957911) (lf 51133398294557) (lf 3211591)) (node (lf 14429642887) (lf 4228341807) (lf 1630362445917470762) (lf 3252619)) (node (lf 100616656707719) (lf 14564270217) (lf 8389566549) (lf 548892)) (node (lf 26941189349391) (lf 5839151123) (lf 3547567) (lf 12482797626))) (node (node (lf 25839664226311) (lf 66524816023605) (lf 1053968771944571042) (lf 3539287)) (node (lf 50031738707979) (lf 630857) (lf 139104396091627) (lf 3359103)) (node (lf 7046832169) (lf 128656686538890) (lf 13872528070710125068344) (lf 12483584058)) (node (lf 62126769446959) (lf 16443449557) (lf 3162407) (lf 1876032)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 92484965266054652776169490) (lf 118761685827734) (lf 3359031)) (node (lf 5570224147) (lf 103916399648923) (lf 15638257863) (lf 3228009)) (node (lf 1368227) (lf 113812943986823) (lf 1974385) (lf 15704342544)) (node (lf 90068884532266470469812234) (lf 12322848423038629232654) (lf 139104127525053) (lf 100067235512366))) (node (node (node (lf 11275411590) (lf 15704342618) (lf 11275411590) (lf 11275411590)) (lf 12416622741) (lf 1117012018962530504) (lf 3408193)) (node (lf 1237015) (lf 68723839311901) (lf 136905372803273) (lf 3457393)) (node (lf 30239724216359) (lf 4899528713) (lf 7852548179) (lf 1875992)) (node (lf 7315365933) (lf 14027448521) (lf 3162371) (lf 12214362166))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 101167352135846) (lf 16980353237) (lf 3408207)) (node (lf 31337759301653) (lf 11806208975238779568176) (lf 1062978719843958954) (lf 3449251)) (node (lf 127005338427527) (lf 50033081294923) (lf 139104933028053) (lf 827420)) (node (lf 11142112670088899641358) (lf 14363033811) (lf 3522835) (lf 12483076154))) (node (node (lf 11745222795) (lf 136901614297269) (lf 827491) (lf 3473755)) (node (lf 102264984453258) (lf 1876169) (lf 139104396091565) (lf 3473791)) (node (lf 12416524455) (lf 7315497035) (lf 136905641107641) (lf 13825064995)) (node (lf 62126769446953) (lf 52232775721043) (lf 3326247) (lf 16643981376))))) (node (node (node (node (node (lf 548883) (lf 827459) (lf 548883) (lf 548883)) (lf 131953275027624) (lf 52232641372183) (lf 3359023)) (node (lf 927837190347636870) (lf 136351858458792) (lf 1908965) (lf 3162467)) (node (lf 10478164998020038606860) (lf 1630279) (lf 1974507) (lf 1335312)) (node (lf 15637881001) (lf 14027432139) (lf 136904768684216) (lf 1335386))) (node (node (node (lf 9597689991) (lf 14362034262) (lf 9597689991) (lf 9597689991)) (lf 837768498751226002) (lf 66526426882121) (lf 3522871)) (node (lf 12013723795) (lf 103366643826842) (lf 62129454243913) (lf 3441003)) (node (lf 1384611) (lf 118211393151111) (lf 62129722499121) (lf 286744)) (node (lf 102816082649227) (lf 13893165199) (lf 1139544861982818492) (lf 117659421818926))) (node (node (node (lf 2885804043) (lf 15436914790) (lf 2885804043) (lf 2885804043)) (lf 34638307680295) (lf 50033349713947) (lf 3547567)) (node (lf 47832447000599) (lf 139100906021037) (lf 9150634525732254580904) (lf 3424627)) (node (lf 56628003266567) (lf 14027399367) (lf 203417436569650) (lf 16912449560)) (node (lf 12685025453) (lf 1728595) (lf 3293443) (lf 15369420854))) (node (node (node (lf 42333143965709) (lf 136355548954736) (lf 42333143965709) (lf 42333143965709)) (lf 1515577) (lf 6376054863) (lf 3342675)) (node (lf 10330573028832560988180) (lf 11806492703664571351088) (lf 68726792478797) (lf 3219847)) (node (lf 8486322024707295297670) (lf 58829979607051) (lf 1135041811574325428) (lf 16643981340)) (node (lf 11745452175) (lf 7852433491) (lf 3522845) (lf 136351925076026)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 32439150206995) (lf 12617996332616565440534) (lf 3506479)) (node (lf 10035389073414974177288) (lf 33539064422427) (lf 57731273482279) (lf 3408231)) (node (lf 1237135) (lf 56630687948871) (lf 1925351) (lf 524304)) (node (lf 58827026571307) (lf 15906611405) (lf 14020102025498824900700) (lf 15704342563))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 7852204085) (lf 66526426767385) (lf 3506491)) (node (lf 14161436819) (lf 35738222026805) (lf 66528037642281) (lf 3178861)) (node (lf 1482921) (lf 1035941177416278150) (lf 13577312604388730732592) (lf 12482723864)) (node (lf 8633913991695749628042) (lf 44535523155985) (lf 210015311609918) (lf 126455514972206))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 11437260579666835849238) (lf 12765570287405265141786) (lf 3293509)) (node (lf 14429642899) (lf 4362592311) (lf 59930564976683) (lf 3277173)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 8389599349) (lf 12214255644)) (node (lf 8707709976289488486540) (lf 5704933395) (lf 3449251) (lf 136351656640566))) (node (node (lf 1171471) (lf 66524816023607) (lf 14765719760) (lf 3424599)) (node (lf 50029725442059) (lf 811075) (lf 62129722466349) (lf 3441021)) (node (lf 2751782921) (lf 128656686547147) (lf 66527500640313) (lf 12214255651)) (node (lf 35737416622125) (lf 14832804051) (lf 3260709) (lf 14362001472)))) (node (node (node (node (lf 89070240874630) (lf 13825163342) (lf 89070240874630) (lf 89070240874630)) (lf 3959873587) (lf 118761685926086) (lf 3277107)) (node (lf 1204243) (lf 11584834534455803985946) (lf 1612345848116297766) (lf 3539303)) (node (lf 352291) (lf 98530627489893313900199942) (lf 1892527) (lf 737296)) (node (lf 58827831861259) (lf 12322848423588720623686) (lf 139104664527069) (lf 16643981347))) (node (node (node (lf 7305658333200028598407) (lf 827482) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685058227) (lf 136903762043081) (lf 3162431)) (node (lf 29139004497941) (lf 68723570860061) (lf 136905372803303) (lf 3375473)) (node (lf 1876149) (lf 5436416071) (lf 16175145169) (lf 14362001432)) (node (lf 7315234859) (lf 62127843418129) (lf 8658034801) (lf 138550143057966))) (node (node (node (lf 13624270987) (lf 16913309820) (lf 13624270987) (lf 13624270987)) (lf 101717107859607) (lf 68725718605901) (lf 3342667)) (node (lf 14429905047) (lf 4228309039) (lf 1630362445917274154) (lf 3375481)) (node (lf 127005875314855) (lf 15638012041) (lf 8389566517) (lf 13825064988)) (node (lf 34637770743847) (lf 6107586579) (lf 3383707) (lf 113262180548666))) (node (node (lf 43431850270727) (lf 35737953443865) (lf 126459139874978) (lf 3359067)) (node (lf 10404224881745549475850) (lf 11953940565911115726914) (lf 139104127639757) (lf 3383707)) (node (lf 7046897705) (lf 1679437) (lf 13872528070709319761976) (lf 524323)) (node (lf 62125695688721) (lf 14564368533) (lf 3211559) (lf 15435874368)))) (node (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 102816619602099) (lf 118211594469526) (lf 3408183)) (node (lf 3422773267) (lf 103916399583387) (lf 15503777959) (lf 3309929)) (node (lf 1400995) (lf 127008023060679) (lf 70926084186217) (lf 16107044880)) (node (lf 102816082665643) (lf 114912858300615) (lf 139104597410012) (lf 102266258800686))) (node (node (node (lf 13422895238) (lf 16107044954) (lf 13422895238) (lf 13422895238)) (lf 16443187381) (lf 52233044189259) (lf 3440961)) (node (lf 30238247673875) (lf 68723570810909) (lf 136905372803241) (lf 3482023)) (node (lf 56628003282983) (lf 5973352521) (lf 7852548147) (lf 15435874328)) (node (lf 90673421238059478307651596) (lf 16174948559) (lf 3187075) (lf 113261912113206))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101167352135830) (lf 16980353229) (lf 3440975)) (node (lf 48929945346069) (lf 96718788228421268288241712) (lf 1941613) (lf 3473785)) (node (lf 127005875298439) (lf 58829979623499) (lf 139104933028021) (lf 1875996)) (node (lf 11142112669538808283150) (lf 117661972979858) (lf 3424537) (lf 15369453626))) (node (node (lf 13892706443) (lf 136901614297257) (lf 860261) (lf 3490139)) (node (lf 51129237069845) (lf 1745101) (lf 132507057627309) (lf 3506559)) (node (lf 15637749927) (lf 6241787981) (lf 136904835801273) (lf 13825761358)) (node (lf 62126769446929) (lf 48934106587159) (lf 3162411) (lf 16912449600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b60fb81ff0f41 0x21b438481f50e1d 0xba4177849490df 0x45408d849690e3) (w 0x21d60ff872090e7 0x1a3243bc86f0a65 0x21ee31d88798dee 0x1a4443ec6dd0c15)) (q (w 0x220637b863a90ff 0x1b6a322c5d50c89 0x221631f88838dba 0x221e36d86dd0d75) (w 0x181a444c1ff05c9 0xb3c3ce488b8dee 0x12942b8488d85a2 0x175c37a85ae911f))) (q (q (w 0x224e37b86f49123 0x18a244ac8790dad 0x174434948978dee 0x1b5a44dc49b1133) (w 0x22762d788939126 0x97a44fc8810c0d 0x1bdc35b48a184ce 0x14cc452c6f51147)) (q (w 0x1b5435848a78b5e 0x762278c4f10bda 0x7d417248a9828a 0x22b637f85ae9157) (w 0x992457c2b30ec9 0xb543d048b18276 0xb3416787b89167 0x22de2528876916b)))) (q (q (q (w 0x1e7a45cc19303b5 0x14ca45dc2d1059a 0x1b9430948bd8ade 0x22fe06b81108c27) (w 0xb7a460c26f0495 0xd3420e48c3856a 0x228c34648c5868e 0x15dc443852c918f)) (q (w 0x23262d884e1094a 0x232e0e181c50b41 0x5a466c8970c75 0x1f400b48cf8f06) (w 0xb8a468c79d0ee2 0x1afc33048d3859a 0x198e34286628cc3 0x173c31048d58c1e))) (q (q (w 0x1bac376863c91af 0x19da46dc2e311b3 0x174c31748dd8dee 0x237e376862a8ba7) (w 0x5a2e9c5d30cfd 0x237437447878f0e 0x210c231883491c3 0x23963cd801691c7)) (q (w 0x5a473c779002d 0x172c32847758eea 0x16ba474c5f305ee 0x117418246fb8df6) (w 0x119c41348eb88be 0x174430648ed88ca 0x23c632081dd11df 0x122424582c90b41))))) (q (q (q (q (w 0x1e82479c135026e 0xc1247ac7ed0a32 0x1fd43f688f78776 0x1f0423187c291f3) (w 0x20ac231883891f7 0x23fe37b861c91fb 0x18ea480c8850ae9 0x167a481c24f11fe)) (q (w 0x19ba482c4890916 0x1bdc335466f8dba 0x15941c6859e8cd7 0x1dc400b4907860a) (w 0x183435f86fc8ee3 0x24260ee860d8b5e 0x774308c5d50c21 0x19bc32f490b8cea))) (q (q (w 0x243e1cd840d121b 0x1fbc3e0826f1065 0x244e37686ea9223 0x1e0e41587830271) (w 0x168248ac64905ed 0x4e248bc4890916 0x17ca3cdc8570f36 0x15222e5c1250b96)) (q (w 0x19b42f9c5cd0d8a 0x246e03f88e69233 0x247603f807d0f49 0x247e08e812104c9) (w 0x248607d80f90f0d 0x248e07d807d0221 0x1e8248dc91b0fd9 0x3e400b492585ae)))) (q (q (q (w 0x214088492781f6 0x13c627881249253 0xa52495c8df0c3d 0x23c4171492d842e) (w 0x24c637b865a925f 0x19b4499c6ed0cf1 0x1ff249bc44b126b 0x11ba49cc5b50b62)) (q (w 0x12f447583050782 0x24ee2c285870aba 0x20ca49ec3d10fe1 0x16ec3fe493f8b72) (w 0x12dc41649418b6e 0x226433849439062 0x21f643e8620928b 0x20ea4a3c6dd0cbd))) (q (q (w 0xacc3b4494987a2 0x220437a494b856a 0xaf437ac5af05c6 0x1f841598760929b) (w 0x1d3415e87b6929f 0x254e252849892a3 0x1fc23b6c76d002d 0x5a4aac7ef08c6)) (q (w 0x1dfc00b491f923e 0x255e1ed841a8eff 0x89a4acc11d02c5 0x1a1437f495b8472) (w 0x121c24585828dff 0x257e111825e92bb 0x1a8a4b0c5d10d79 0x221c2bb49638dee)))))) (q (q (q (q (q (w 0x175c314829692cb 0xa14097828292cf 0xa160f982e48507 0x16a40f988f105c9) (w 0x1b7436349698b5a 0x1bde37b86c292d7 0x153c2c9496d8c76 0x25c600680fc92df)) (q (w 0xda4b9c1810405 0x23641704975864e 0x51441d49778b26 0x5144b449798f86) (w 0x25f637b86b692f7 0x1b144bfc6ed0c3d 0x260e10582a49303 0x1b5c2bb49858316))) (q (q (w 0x164c2e786ee930f 0x33c00b49898db6 0x8ec153498b81aa 0x244c36c498d846a) (w 0x263e2b986d98b1e 0x233617088cd0529 0x17a44c8c6e50b79 0x6544c9c1250012)) (q (w 0x15442ba4995831e 0x266615682a6932f 0x1a3a4cdc6ed0d89 0x126c362c6c50dda) (w 0x9bc3fc499d8a96 0x227c171499f90c6 0x16f4004489f83b6 0x244c35c45bd8b7e)))) (q (q (q (w 0x26862a785488b7f 0x268e31586ed0c11 0x1d124d2c2170499 0x1ed24d3c26d04de) (w 0x93a4d4c7e70326 0x85c14c49ab828a 0x175431849ad8b5a 0x18c605e81108bab)) (q (w 0x11da4d7c1450935 0x188a23bc123090a 0x9bc17249b18ba2 0x26d625285769367) (w 0x190232dc8a30cb5 0x15342cf48a38ba2 0x16a415988cc936f 0x228c35e48cd8b5a))) (q (q (w 0x168a451c2e50d7b 0x26ee2a689b9855a 0x152a466c2171199 0xfd42b249bd842e) (w 0x270635f86a8937f 0x26b64d684d90c5a 0x270e2d282410b3d 0x1a4a4e2c2390ac9)) (q (w 0x9042b249b19362 0x1a924e3c5a50b3e 0x272630f86a58dda 0x24424e5c4710935) (w 0x1b7435349118486 0x1b1e2a284d30d8e 0x16924e6c5d50525 0x128c24a49cf87f2))))) (q (q (q (q (w 0x274e2a7882493a3 0x1db24eac3bf08dd 0x22224ebc083010a 0x1c7a444c5ad0b52) (w 0x15da4ecc7b303e6 0x7d44ec49db8856 0x21bc4ec49dd83a2 0x277e2d489b493b3)) (q (w 0x1ada4f0c4e10b29 0x9c43fe49e38cd6 0x137c2d287fe93cb 0xa5c26b82ad056e) (w 0x146428a816693cf 0x20c018811093d3 0x8f41fb80ba93d7 0x10c4182423d8162))) (q (q (w 0xfde20f841b0632 0x106c4f6c349065d 0x11943f849ef883e 0x10724f9c7ed13e3) (w 0x10724fac4330632 0xfb41f7846f073e 0xe7e4fa83f7060a 0xfb44fbc00d07c1)) (q (w 0x255401a841d083e 0x138429849f98062 0x27f636e869093f7 0x1fb420f83a70221) (w 0x27fe4aa80d713e2 0x28064ac817d04bd 0x64c0ec887f0931 0x1fec3fc886f094a)))) (q (q (q (w 0x142c28c851111ea 0x1ff44ff89270fa6 0xc1c19284350fee 0x1de42d6841f0836) (w 0x27c43f689f90276 0x97a43fc95501ae 0x2564097817d044e 0x21fc0568779124e)) (q (w 0x14644aa80d713f2 0x1fb428a89f10fda 0x14540b149ff93e2 0x214057825f02fa) (w 0x21fc4ff81111236 0x27e44aa877901ae 0x23e20b1c9f10fda 0x1d4a43fc7ed077a))) (q (q (w 0x14640b348f9856e 0xc401a841e82cf 0x27fe1f9830493f3 0x280e01680350751) (w 0x246e3f680831235 0x27a401880350839 0x10c43f884650fda 0x28160b189550ef2)) (q (w 0x21fc28a8a0302cd 0x28140b187790fda 0x16043fe416793e2 0x27ca502c54d0a9e) (w 0x8220b3c1670746 0x27a43f642098266 0xe8e0b1877913e2 0x76424b84cd0a59))))))) (q (q (q (q (q (q (w 0x181c34686bb099b 0x1b6c303c5d70b9e 0x129443789df0dae 0x10d439887fd04e2) (w 0x1fdc3fd87f90842 0x14642858511083a 0x16a41c9851511ea 0x1eec4aa813b0b5a)) (q (w 0xe8c018816702c6 0x1a8c4f3416393e6 0x1fba0b3c5ad0c52 0x3f423180ad083e) (w 0xdca1d1c05b0fe2 0x11c44d646a380b6 0xc943fb82650f76 0x3f423180ab0fde))) (q (q (w 0x3ac1ad81630fe2 0xe8c1ba87d300b6 0x27ca1d1c05b0ff2 0x10cc182436b86d6) (w 0x16c1b849ad8862 0x118c1cf87ee93cf 0x1fd41b589e70fe2 0x1e8428c837486d7)) (q (w 0x1fe402d83a30326 0x1eea1cfc7d306d6 0xe8e133827104c6 0x107a4f3c05b06e9) (w 0x51430349e9864e 0x21bc3dd86d70db6 0x1fec13184a513be 0x146428581850fee)))) (q (q (q (w 0x1041d1851511ea 0x10d44ba87310ffa 0x1fbc23789270842 0x118c17c8389070e) (w 0x279c1c987f106e6 0x16a41b587f9073e 0x16c0b187790b5a 0xe7e21d830486d7)) (q (w 0xdae1d2836b0221 0xa1a1d2c97f0cf1 0xdac4f94607825a 0x175c361854486d7) (w 0x1b0e0c987d28cf3 0x25d626e850f08ed 0xeec4bfc9ad0839 0x225424b49e78752))) (q (q (w 0x9c40a284a513be 0x1eec23887310ffa 0x1fec3fc8421086a 0x142c288846f04ca) (w 0xf6c43f85150fee 0x1e8448d8163015e 0x118c3f789e7010a 0x11943f687f506d6)) (q (w 0x118c3f7841f0fe2 0x21bc464436b8fe2 0x1cc43fe87ff0746 0x10844d6843508be) (w 0x144420e87fb0ff2 0x14543fb85190a16 0xdac0b187f50fda 0x159a1b5c95513e2))))) (q (q (q (q (w 0xf6e2c08587047e 0x14b40ec848f09a9 0x174435b86090d52 0x18ac31685d70b9a) (w 0xadc27082970c52 0x17360c985ad0b52 0x11943f683a706d5 0x1254265852c8c53)) (q (w 0x173c34681670d76 0x64c36b86db0bae 0x1f4c25289df10de 0x3ac49387fb0ff2) (w 0x18a4088850b0a22 0x1d4c39887fd0746 0x16a42378421086a 0xc9c18381630ef2))) (q (q (w 0x1fdc28c87a106d6 0x1fbc23287ed0a2a 0x1fb20b1c7f108c6 0xdac3f88465074e) (w 0x1d4c43785cc82cf 0x249c3fd87f90fa6 0x444285851101d6 0x58c47587ff02ce)) (q (w 0x27d419387a10fee 0x1fb43f785190a2a 0x1fd43f8846508c6 0x15d20b1c36b0ef2) (w 0xe8e2a781678856 0x816103812d0409 0x1fb40b183a106d5 0x11c43fc416393e2)))) (q (q (q (w 0x60414042078fee 0x93c47f86b686d7 0x26c412745cd8a5a 0x15342c046298932) (w 0x14b42c7862b8946 0x1aee2d486b70dd2 0x99c36dc4a30b0d 0x1a341278499112b)) (q (w 0x16b435d85d70c3a 0x9c425285cc8d1b 0x21bc270868d0ffa 0x14440a287fb0ff2) (w 0x1ffc47a85190a16 0xc9418c87f711d6 0x1fd42d685a9060e 0x1cc406b87bb017a))) (q (q (w 0x1fb40b1846f08a2 0x13322e6c7f108ca 0x174435b860b0d26 0x188431185d70b9e) (w 0x9c4252824f0c3a 0x13360a285ad0b52 0x105c2e7c3ef07c1 0x58c067846f0b9a)) (q (w 0x26b41b683a88b9b 0x1fb43fa85cd082a 0x119448d87791316 0x17360b187f1019e) (w 0x16042c281870989 0x1fe426687fd0ba3 0x145428881f70fee 0x1fd420b83f111ea)))))) (q (q (q (q (q (w 0x1cc406b87bb017a 0x21fc21883bd02c6 0x17341df87fb0e1e 0xe843f884650fda) (w 0x1fc423287ed0b9a 0x17364e084d682c7 0x23da0b1c16312a9 0x118c467460b877a)) (q (w 0x5f44ac461d8f0e 0x1a3650082648c43 0x20e2349c729002d 0x165235dc81b08ca) (w 0x93a2ebc5d70dd2 0x2644324472990fa 0xe4324c2f70012 0x3a405c80b30076))) (q (q (w 0x144c23a403b81ce 0x119442044758a2e 0x49c00b47799046 0x1e1c232877e824f) (w 0x23261e1830490fb 0x23de2c0848b07b5 0x249e3e184650f7d 0x255639a84650e71)) (q (w 0x10744c5c3ed07c1 0xbc4d8c41f1323 0x205c231881493cf 0x14142cf49f191da) (w 0xea24f9c30507ea 0x23a409249f58662 0x281e15685a491d3 0xf7a504c3f50b3d)))) (q (q (q (w 0x119c38943df87da 0x119c3d34a0b8e2a 0x118c3ed4a0d8f4a 0x3c43ac4a0f8fb2) (w 0x7cc5064a11904e 0x58c4ec850b1416 0x1c4c0f987a49417 0x20ea506c9d90a16)) (q (w 0x1ea2509c82d08c6 0x1ce250ac7a708c6 0x41a50bc73708c6 0x135c044843f088a) (w 0x165221fc5a90a62 0x11162d484e108b6 0x20fa50cc4c10b01 0xcb250dc83108c6))) (q (q (w 0x61c2c24a1d8692 0x224c2ba4a1f8b02 0x28862a788938b5e 0x1124511c9330df1) (w 0xd8c3244a258b5e 0x10d420d4a2786ba 0x16d415e82e09453 0x16e448082e09457)) (q (w 0x1364148854a9203 0x11242eb86768523 0x28b627084d28baf 0xf261e983c90c91) (w 0x23221cfc439073d 0x1afc33e43d38782 0x136422486a98d52 0xa92464c3610d7f))))) (q (q (q (q (w 0x1b2a517c2390482 0x28c633f85450d0a 0x15da519c86f05c9 0x1e7a51ac72b04f6) (w 0xab41544a37854e 0x16bc37f86729473 0x28ee37c85ae8dff 0x1bae37586ed0df1)) (q (w 0x28f62c786f98b5e 0x1642328c65105ed 0x14e42c04a3f8dd2 0x290e46384949483) (w 0x1652339c6850ce5 0x11ba375c5af0dd6 0x116c3a64a45878a 0x29261d58396948f))) (q (q (w 0xa64525c5d50e01 0x191c3134a4d8b5e 0x16bc12687010c4f 0x29460638271149f) (w 0x294e20b80330835 0x105a52ac2b70529 0x174252bca53065e 0x10d42374a59886a)) (q (w 0x227644e888e94b7 0x97412f803112b1 0xe3c1c6846e94bb 0x29861f885d094bf) (w 0x16ba531c305073e 0x21bc29648a5914a 0x129424a4a658d6e 0x29a6054825e94cf)))) (q (q (q (w 0x1602326c64d05ed 0xfc42c04a6b896e 0x29be4a887a094db 0xbda538c17f0989) (w 0x9ec395464f8c9e 0x126c0b884b494e7 0x10d452b4a75892a 0x19fe342867e94ef)) (q (w 0x19da342ca4b0b5d 0x1a1414a46779102 0x220606b888c8d0b 0x1a42525ca730f41) (w 0x288c2254691928e 0xc3c1cb49478b5e 0x29e619284169447 0xb9253dc3070735))) (q (q (w 0x5541324a7d84da 0x2a061d588b694ff 0x582113c121044d 0x122c2b24161823a) (w 0x159e24585668acb 0x89223cc12308f1 0x47c0d642258242 0x59608e8164835b)) (q (w 0x6ba2b1c48b0ac5 0x122428241af823e 0x130e24384c28a0b 0x140a262c4870989) (w 0x121c26345038912 0x256e090895a898f 0x26fa4ebc07f13ad 0x48c23a49bf8916)))))))) (q (q (q (q (q (q (q (w 0x11d624589c48247 0x223a0cdc1170335 0x11fc258488f8b6e 0xda617583688963) (w 0x12ca0cec1170339 0x11fc25a44b388fe 0x156e241855a896b 0x52a10ec1190439)) (q (w 0x1204279414b822a 0xf6617683d889e7 0x53a0ccc1170331 0x4540a6414f822a) (w 0xc5e1748316829b 0x230a239c11b08e5 0xb3c46048c3859a 0x265608b89949183))) (q (q (w 0xf224e2c2eb144d 0x257449d43c985da 0x25362da894c9277 0x22483c905120d) (w 0x172400445c78b8e 0x17062e080088b93 0x222e1c5c30011 0x177405140098b8a)) (q (w 0x17162f481248147 0x4922eec5eb0249 0x17bc09245e98bda 0x4962f881248bd7) (w 0x8ca0dfc605037d 0x18dc16c42338c36 0xbde32582f685b3 0xfaa1c2c6590709)))) (q (q (q (w 0x1c042d743eb8cd2 0x16be37e85ae8bdb 0x6fa2f2c6ed0bc9 0x1bb411941bf8dda) (w 0xfae37683ea8467 0x176a2efc6dd0bbd 0x191c2f045db8c8e 0x179e32385e68bc3)) (q (w 0x1a1a051c6470145 0x1b9432945ef8dca 0x176637285d88be3 0x17fa2fac6e50be9) (w 0x1b9416c45ff8dca 0x1816373861485b3 0x17722e0c6e70b81 0x1b9c17b45dd8dce))) (q (q (w 0x185636a869c85ef 0x17a22e1c6d50b85 0x1b5432645e98daa 0x17e635a85f88c37) (w 0x17aa004c6b50011 0x1a0c2e345eb8d6a 0x18de341864e8b8f 0x18d22fec6390bf9)) (q (w 0x18e42e446358c72 0x47608e80168b93 0x5a095c12b002d 0x47c00b41138226) (w 0x4860908016823f 0x5a094c129002d 0x1e5400b46398f1a 0x192e3a580168c8f))))) (q (q (q (q (w 0x5a326c799002d 0x1c1c00b464f8f22 0x3e0078138802f 0x4e2009c0130271) (w 0xbbc2394015802a 0x121423c413988fa 0x48e242812288e7 0x230a23ac3f108e9)) (q (w 0x16dc45b44798b6a 0x194e44687a0890b 0x1e7232cc38908dd 0x108451a426184c2) (w 0x1a0e1b08a228cd3 0x1972343c5370b01 0x1a0c3d2469d9266 0x295235ac3ab077e))) (q (q (w 0xb413246d581e2 0x4c00781208dbb 0x1b9e15982e08dcb 0xb9219fc33f11d1) (w 0x1640d646ed84f6 0x34054868c8dfb 0xa9c0e181ac8e03 0x4405687078556)) (q (w 0x1e36448863a8e97 0x14c23c8c64505c5 0x220c2bb4795914a 0x22de486839c8f33) (w 0x1e92461c935089d 0x27042d74a2394f2 0x289e3d887b3145a 0x28d635b886d0a61)))) (q (q (q (w 0x29562d181cd0a09 0x2a0e1d5886f0a61 0x2a16437895105c5 0x1bc41da89610a61) (w 0x29bc2ca870910de 0x1ecc2708a470b12 0x1bc628a85090f4a 0x6b2543c78d05c9)) (q (w 0x1a742274a8980aa 0x2a3631d88d29517 0x2a3e1b085150f49 0x221617288850aed) (w 0x4c00a800f0ed9 0x2a4e06b841c9523 0x1baa54ac19111d1 0x1bae3d887b309c2))) (q (q (w 0x1e52450c20b1141 0x276437a479589c2 0x2a660bd825c952f 0x197a54dc329083d) (w 0x2a7e2a28a9d92d6 0x1122550c3d71389 0x1ad43d84aa38d3a 0x1ebc52b87a70a0e)) (q (w 0x2a961df87a508ca 0x1bbc4418a730ae5 0x11443d089510b26 0xc1422e87b70a9e) (w 0x1ebc3d984a50f5a 0x112c49a840a8ddf 0x11c428387b0954f 0x292c1704aa98a8a)))))) (q (q (q (q (q (w 0x295c1fb8a4b9102 0x1bdc55483d10f4e 0x164c37986e90c8a 0x153c1f787a112a2) (w 0x1ea422e87b70f5e 0xfcc3da86ef08a2 0x1e921fbc7ad060a 0x238422446ef8a16)) (q (w 0x1e9427083610b1e 0x2aa628785150f62 0x112a555c50f0f61 0x106a556c6cb0cfe) (w 0x2aa41e887a71496 0x25442c986f30c8a 0x11443db854f0f42 0xfbc1f987b30f6a))) (q (q (w 0x1eb4182845d0f52 0x11945114a4b87ee 0x292a511c7a9142a 0xfcc1fb8a230a12) (w 0xfde3d6830507de 0xaa415280f90449 0xfe41f985d09497 0x2aa61fb87ad060a)) (q (w 0x2abe27083610bad 0x143c28a87b10f4a 0x105a558c7a112a2 0x2ac2559c7a7093a) (w 0x160455987b707a2 0x11741f984511552 0xc143d483f907de 0x2aa63d983f70f5a)))) (q (q (q (w 0x2aa450a8a2314b1 0xc141fc83ef07e6 0x1a52511c3f70f5a 0xc3c24a84490cfe) (w 0x1e942388aa986c2 0xf44283850b0f62 0x2ace2858a769563 0x16042518ab10f4e)) (q (w 0x1ebc3d483ef08a2 0xfe41f98a2314d6 0x2ac61fb87ad060a 0x28523c6c78d05c1) (w 0x288c5358ab11566 0xfe41f783f307ee 0x163a1fbc7ad060a 0x244c22485450996))) (q (q (w 0x288e330839c8997 0x1bcc558c64505cd 0x34c066876c8de7 0x2ad61fb8a449567) (w 0x116c15e88db0b25 0x1e844378ab78a9e 0x121413d89649573 0x14543d784a50f42)) (q (w 0x1cac3d9842b078a 0xe8454949658756 0x11bc4b287a7156a 0x1eda4b2c65307ee) (w 0x2ae454b84df140e 0xfdc3a687a11506 0x11bc44886b70f66 0x25963da896507ee))))) (q (q (q (q (w 0x15d2503c27b1441 0x153c22d82bd1312 0x220c4da87ae9313 0xb9c282863f0a1e) (w 0x168c2cf82ad039a 0x9ec43789890f6e 0x26d63d9874d0f42 0x1e362d182ad0f19)) (q (w 0x10841fa89b50e55 0xfdc3d6830512ca 0x18dc34f49658f6a 0x2ad62e486a0936b) (w 0x1eda55dc99b0a89 0x26243a6478d8f1a 0x10ac3d0827b157b 0x24342044abf8e56))) (q (q (w 0x1ec43d7830f0d6a 0x10ac23785070a12 0xf444ea87a50e56 0x2b0628487ae8d6b) (w 0x19841cb83071525 0x1edc2a785450d92 0x11c41e383f10b3e 0x1ec43d78a5706c2)) (q (w 0x194c28385090a6a 0x11bc1d589d50f4a 0x27542848a569527 0xfdc35a87a707ee) (w 0x1a6c2584ac3878e 0x16244a84ac58bba 0x151423887b0958f 0x168c2d2854d09ea)))) (q (q (q (w 0xb841568ac70f6e 0x224451d863b1336 0x2b0c395827b1582 0x1ad43d38a930f42) (w 0x1ad61fb87ad060a 0x102426989c10ce1 0xf441b0830f08e2 0x14243d786ef1527)) (q (w 0x167c26f84f50f62 0x10841fb8abf0f6e 0x1ad421887a707ea 0x1e3227ac7ad060a) (w 0x259235ac27b140e 0x13d63d487b509ea 0x2a04437827b1145 0x16b4237872b0f42))) (q (q (w 0x11943d289d50f66 0x1bbc28a87ae8ddf 0x1bbe3d484650f4a 0x13d437784311429) (w 0x1ed41fb87ad060a 0x1bbe06089c489eb 0x1e3627684eb11d1 0xf124b2c8a50a55)) (q (w 0xfdc288846f0a0e 0x13d43d683050872 0x19741e88aba940f 0xfc453b8aa50f4e) (w 0x1ebc2c084710a9a 0x11bc1e285090a6e 0x2a063d683050872 0x1e9c51a83d10cf1))))))) (q (q (q (q (q (q (w 0x174420b84710a9a 0xe8427087af14c6 0x11bc3d983ab0a2a 0x10e41fb8a8113aa) (w 0x1c2427a87ad060a 0x19e650387b10f52 0x73428289d51501 0x1edc2ae859f0b46)) (q (w 0x1ea450387b10cf2 0x1eb4182843907ee 0x14dc53643f789ea 0x19e652a859e89eb) (w 0xf1c20d4a078aba 0x295615a86f4946b 0x1af617286bd0a65 0x298e3d284650f51))) (q (q (w 0x16b415e88db0889 0x1c060578700888b 0x1ec246dca5707c2 0x1e9c46d850f0de2) (w 0xbfc32986f1957e 0x23ac3db87a907ee 0x29bc2c948db8f5a 0x153c46d8a3b1226)) (q (w 0x1eb422888eb0f6e 0x271c37887b691b7 0xbfc3d6846f071a 0x194c3da88db07ee) (w 0x1bb439546538f52 0x270c48346ed90de 0x1ecc3a68ab90f6e 0xfdc17f838d0782)))) (q (q (q (w 0x9042b246f18f6a 0x194c378846e920f 0x194e3d487b511b6 0x1bc6075820b054d) (w 0x112246dc96b0cf5 0xd845124a319462 0x167c48385a4944b 0x29be3d68a90920f)) (q (w 0x1aca540c4410a89 0xfcc5044a918b96 0x3ac0788a369413 0x28265048906954b) (w 0x105a55cc4e10b1d 0x2afe2248307078e 0x107420b80a907c1 0x2b0e1b087b09583))) (q (q (w 0xc44206801b0739 0xdfc1bd8396958f 0x2a6e06c8a9a9593 0x134a565c3070839) (w 0x1ac21c1c38306f6 0x172c35046158c2a 0x2ae62a78ab8959b 0x2b3e15582c70359)) (q (w 0x892568c3290839 0x2b561548ad3846e 0x18ec1724ad78556 0x2b6e055825e95b3) (w 0x1d2a56ec30f0811 0x29cc510474b815e 0x2a1654287a094e7 0x14aa56fc1f90249))))) (q (q (q (q (w 0x29ca570c3ad09d6 0xf041fb4a738842 0x1eca571c46f0786 0x19145398ae3150a) (w 0x1ed43db87a10bda 0xbec1a38ac094e7 0xbec18f8ac0950b 0xbe417d846095cb)) (q (w 0xe4c234865315cf 0xf1c2a4465394e6 0x18dc2a98ade94e7 0x12b44cb889305ca) (w 0x1e84532827b095e 0x22443b587a30f56 0x17b432286fb1106 0x2b7e27d89c694cb))) (q (q (w 0x9ec334852305c9 0x1cac21087a114ca 0x17b432286fb1106 0x9ec2a688928cd3) (w 0x2b8c210872b0d6a 0x1bb235ac7b50f42 0x1ad43d985ed0c8a 0xb8235ac7b50f42)) (q (w 0x136413d818b1472 0x1e7c238872b0f42 0x2b9407580f10f5e 0x1a9432287a7089a) (w 0x28ec2f683d10cfe 0x1ed41b08a25115a 0x11a43d688eb08a2 0x194c35a87a90e9a)))) (q (q (q (w 0x191437687a08ca7 0x141c3d987b50bda 0x29ba329c6530f62 0x26ec17046b5858e) (w 0xed424246ed9126 0x17a4300819a9377 0x17a606a8ad08337 0x1072300c0d50839)) (q (w 0x26d42594a398642 0x2b8e32d853094cb 0x89a574c4fb0b3d 0x2bae1328263046a) (w 0x1612576c0d302be 0x2bc61338aef8842 0x44420e806f14f5 0x2bce133858294f7))) (q (q (w 0xf6a568c0d915a1 0x12dc5358af587f2 0xbec25e83da95ef 0x2bee15a82e095f3) (w 0x58257ec2b511a5 0x1284018817d04ae 0x9f42c14161883a 0xb1c2d24aff8abe)) (q (w 0xb142d14b0189f2 0x17fc0cc4b038abe 0x25ac2a24b058b8a 0x88c1324b078df6) (w 0x159a585c0d11613 0x9fc2c34b0d8482 0x80a588c4bb161f 0xbfc1fb42038382)))))) (q (q (q (q (q (w 0x10943954b1385f6 0x1e8c3d583b10ca2 0xe6c0378110962b 0x172405e80eb162a) (w 0x103c24c80990042 0x143c3d7830f0812 0x291c2258449009a 0x19cc33f89fd15c2)) (q (w 0x22b437d86b70cc6 0xf6c3d984a31122 0x1dac3d187ad0a0e 0xf443db8b130ca6) (w 0x27dc197404d8f52 0x2c4c25b809994ee 0x4bc2b34ae18696 0x143c52c8b15898a))) (q (q (w 0xf6c560834b15c2 0xe4c3d6804d0f4e 0x1e72026cb130ca6 0x9f458bc72b018e) (w 0x29ba58cc55f0b0a 0x13dc27c83f70982 0x82c12482609637 0x2f42a6857b0a92)) (q (w 0xd6c26e42498276 0x29bc22488cb04c3 0x9242cf8a1f08a2 0x12641e88b191636) (w 0x9fc58b42498946 0x3c41ad844e962f 0x70c3a6879f09ba 0x2c6e27c85a51602)))) (q (q (q (w 0x166c2258aa50e99 0x2c5c5378b1b08a2 0x161c2a685490416 0x9241e88b190b02) (w 0x19fc4fe896b081e 0xc3c45686fb0ce6 0xf4428787af08ee 0x92602686530f52)) (q (w 0x224435b886d0a65 0x1ecc52d83ab0e12 0x128c1a58ae111d6 0x2b0402683930f5a) (w 0x194c12487a71626 0x18ec51987a0809b 0x194c2c382671122 0x13602685070f66))) (q (q (w 0x291c512853d0b1d 0xd844488a270dd2 0x1ec43d984e10f52 0x1eb41ed84b7009a) (w 0x9263db8b130ca6 0xc1c1878ac10f4d 0x125425188f68a7b 0x11c437d89fd0a7a)) (q (w 0x1343d882490f5e 0x11ba124cb130ca6 0x23ac43b886d8756 0x224435b87ad0492) (w 0x128c25b84b90f66 0xa3451b48778ca6 0x82c3d082e1055a 0xf44227854901d6))))) (q (q (q (q (w 0x161c13385810a9a 0x25ac33f88910c76 0xd8443b88ad0df6 0x194c02687b10f52) (w 0xc1c5248a5a851b 0x1e9c572816111d6 0x1eb44568663051a 0x1343d8836108e6)) (q (w 0x21dc2c382490f52 0x185427941618ca6 0xe0429081b714ea 0x125426984d90682) (w 0x198c4fe86a5072e 0x14f445686fb1476 0x16240b087af08e2 0x1ec41b08b130492))) (q (q (w 0x194c2b487ab009a 0xf34550404d8f52 0x9260198a1c82c3 0x1bfc146c3d115b9) (w 0x14f428787ae8a7b 0x13421084350f4e 0x192230ac6530f52 0x21de07786ff88aa)) (q (w 0x113c06083090e9a 0x19fc563840b0812 0x289445686630ce6 0xf4430a87b106c2) (w 0x10d41bb87a70e56 0x1ea40268421073e 0x1dac3d187ab0f5a 0x7342d1404d8ca6)))) (q (q (q (w 0x194e27e85a08c2b 0x160a35ac23b0d69 0xe2c2cf4a338a9a 0x291e0b588e8946f) (w 0x292617d855d0ba1 0x2562550c3f10609 0x156a552c4bf096e 0x2b762a2854b0456)) (q (w 0xc12570c4f90b41 0x13dc4834a07940e 0xc645604b17860a 0xbdc32a4b1985f6) (w 0x7e40fe85ca8cab 0x12ac0a084969637 0x12ae18384948283 0x2c76456867f0899))) (q (q (w 0x160258fc6170439 0x65c26c4b218972 0x10740548a789647 0x19cc3654b25864a) (w 0x2ca62a68548964f 0x241e17f84fb120d 0x102a595c2ff0a09 0xf442044b2d87a2)) (q (w 0x2cc62528532965f 0x103a599c54f1201 0xf4459ac449126a 0x174e2e98296966f) (w 0xc342aa80c10c91 0x2cbc2a2840b0046 0x10d43d3872b07a2 0x1dac3d187ab0842))))))))) (q (q (q (q (q (q (q (q (w 0x155419b8a46861b 0x125c2968231036a 0x1bac2c7852b092a 0x11bc47b84510946) (w 0xd9c1af84d5061a 0x25ac352891312c2 0x16bc513867313fa 0x11c445686fb1476)) (q (w 0x182c3b587a30f56 0x14543d787ad1626 0x1ecc28887b109c2 0x1edc02687a50a16) (w 0x2a04513430d8f52 0x1ecc238854f1572 0x1bec4b587a90a16 0xc343da8a3b1226))) (q (q (w 0x14443d885150f5e 0xc363db804d0f4a 0x168c2aac2ad152d 0x11c42a287a10a9a) (w 0x1bec3d887af12d6 0x1e9c1e885110a2a 0x1e9421d843511d6 0x1bae18687ad009a)) (q (w 0x1ed2513c8eb162d 0x19a61fb83770cd2 0x152c3ce820b04b9 0x1e9c39583d104e2) (w 0x4ec13386690866 0x11c425284970aee 0x1ebc4fe896b1106 0x144428a86fb0f62)))) (q (q (q (w 0x1e943d986eb0f6a 0x142c21087a9009a 0xa9a334c04d0f4a 0x3c4105879f0aaa) (w 0x112c2a587a101d6 0x19fc4b5847107a2 0x1bec3d887af0f4e 0x144428a8b19115a)) (q (w 0x1d3447584510f52 0x2c4c305866908de 0xc3402687a50f5a 0x13602687a50a16) (w 0x1e82186c55f0b09 0x1e822aac04d0b6a 0x1bae02686698b76 0x291e1b08aa30d05))) (q (q (w 0x2a063da85b90f41 0x2a2c3414a97809a 0x14e42cf4a8b87a2 0x1eb41e9855d08ba) (w 0x2ce633186aa962f 0xf4c2ae8b170b01 0x2aec3364b178f5a 0x167c14684710a9a)) (q (w 0x141c27d87af0f62 0x1e842dd87b30a12 0x10d423487a707a2 0x1edc02687ad073e) (w 0x1e9454b84210aaa 0x35c1404a978f52 0xf1c1e887a70836 0x14ec23881811462))))) (q (q (q (q (w 0xd842a6855f0b2e 0x12f43d787b10b02 0x1ecc28485071276 0x1eb447584510dd6) (w 0x15543db8a9708de 0x13454087a90f4a 0x2a5e2ea82968dd7 0x11b458b86690f65)) (q (w 0x13437585550f6e 0x19a6313824e8aab 0x155602685551501 0x1e842dd850b0f65) (w 0xe7a026c555009a 0xfd42b345558776 0x2a0628887b08dd7 0x97413180cd044d))) (q (q (w 0x2c5e078844a9577 0x2cee01880a90239 0x6762e285ff0339 0x1f3a2ffc1a70551) (w 0x6a41554b3d84f6 0x2ac65588664967f 0x2d0625684af0f19 0x1f3a5a1c1ab0555)) (q (w 0x7c42e24b458a9e 0x7c40924b4783de 0xacc5464b4983de 0x4c3b84a8d9122) (w 0x2d2e00787c7002a 0x1dc25a6c1a90551 0x168a5a7c0d5019e 0xf4449b4b51846e)))) (q (q (q (w 0x19ac4c34937965e 0xc3c45b828c96a7 0xf44461828c916f 0x113c49a84089187) (w 0x3ec07c877096ab 0x1e66252879896af 0x22125a5c7c71695 0xa92442c1f5094a)) (q (w 0x1025acc2a90156 0x2bd42c04b5b830a 0xf6c58a85d095eb 0x2c5626f84d487b7) (w 0x8925aec6c50a89 0x26041274b5f8472 0x161c2a682670a8a 0x2cec20e49818b02))) (q (q (w 0x1b142a34b3b882e 0x2d8e30881da96c3 0x71c5b2c2370595 0x240e48182e496cf) (w 0x264a5b4c0a70241 0x69c56b4b6b836a 0x2dbe136890296db 0xa5a5b8c2170495)) (q (w 0xfb420e49a39346 0x1a4a5b9c32713d2 0x126a5bac737019e 0x89c12f4b77860e) (w 0x2bac4ac812f02fa 0x51c09f899296f3 0x2df6288883c96f7 0x27a64f48b7313ed)))))) (q (q (q (q (q (w 0x1c324fbc4710a89 0x85c2a44b7383ee 0x2e061ad83a896ff 0x7640ee80751329) (w 0x25744294b838b5a 0xba432a8316970b 0x2e1e30881d88cab 0x29f25c4c515108d)) (q (w 0xd2c20e4a7d83ea 0x1a943474b8b86a6 0x7725c6c49b09b2 0x8ec1404b8f80f2) (w 0x2c325c8c585143e 0xbc4f64b0d8b36 0x2b2a4f6c41f0836 0x3344674acb8842))) (q (q (w 0x2b3c1534b9381a6 0x2e565c98110959f 0x98c12e80d316d1 0x2e6615e8b32972f) (w 0x16b42d480c716dd 0x58c38b8a1703e6 0x14544f84b9b88c6 0x5145cfca13173b)) (q (w 0x7cc4974b9b9736 0x1c5c3ad81630566 0x2ac507811100de 0x16a4066825f0446) (w 0x14042d24ba18b5a 0x10e41cf85671747 0x21042c3858308d2 0x2e0a5d2c4a3094a)))) (q (q (q (w 0x152c13b827307aa 0x1914308899b1112 0x2e9424b86970d1e 0x142c41e8a1b08e2) (w 0xa7410f800f0a22 0x3f438b8a1703e6 0x284c12f81630416 0x57c01889eb02aa)) (q (w 0x2e5c09d8ba10f0e 0x27c447e8b9b0f86 0x2e0e2318805106e 0x2e860c9847109a9) (w 0x187606980cd0c39 0x27c25d2c54f1085 0x210c4fd883d0a22 0x14cc25185810aba))) (q (q (w 0x19044b083bf1436 0x16b45c1826705ca 0x58c38b81f30756 0x27c4231860b0b52) (w 0xe241b94ba791fa 0x64c50789211406 0x1bc0888511107a 0x16b409d81dd03b2)) (q (w 0x16025d4c46f13e2 0x152c2a6840313a2 0x145450984710a8e 0x1874132820b13e2) (w 0x2e9c5d486f710f2 0x16a4172863b1116 0x7cc2d68b8304ce 0x1f0c30e81630e2e))))) (q (q (q (q (w 0x27c45be84631736 0x88c507440388c6 0x1f0c0c9861d04ca 0x284c2888145107a) (w 0x7740ed813b173a 0xb9431d888b13e2 0x99c2d4871703e6 0x118c0b185ad1706)) (q (w 0x99428a895893a3 0x1f0c13f81110156 0x1c401d80bd018e 0x27c400689d100de) (w 0x7444028785106e 0x18fc2ef8a170eb6 0x16a438b81f305ca 0x58c2d68b8304ce))) (q (q (w 0x100c1cf83770842 0x8724e8c46311fa 0x11c42a585450456 0x186408880fd0512) (w 0x101406380c10b8e 0x1e1441b803b017a 0x1e1c00c875b100a 0x6540ed40fd88c6)) (q (w 0x144441e80fd00e2 0x1e1c04185151426 0x10841cf837713a2 0x285c4f888fd0806) (w 0x177c31d86f71116 0x1c5c0f982e50c7e 0x2e0c13385a908c6 0x2e7a07ec1630b5a)))) (q (q (q (w 0x10ac2858a1b110a 0x58c50b80fd1082 0x16b42d48b8304ce 0x171207ec46313e2) (w 0x2cc29885bd09de 0x39c1db8039016e 0x100e2d4803b01d2 0x63c03284e5037d)) (q (w 0xaee0f981bf8576 0x10ec277c36d13e9 0x1fc00588fd073e 0x84072461993e2) (w 0x22404685c903ba 0x8cc0848105013e 0x222c2e580b70572 0x177c31e85e50c76))) (q (q (w 0x7cc2d482e50c7e 0x1014201408d8b5a 0x194405c842507d6 0x11bc2a68451011a) (w 0x2a0c1db86190b02 0x20143c288370a62 0x177c50b804303a2 0xaec32089610c7e)) (q (w 0x27c407e8511107a 0x7cc2d482e50c7a 0x1d6c0b187170b5a 0xff401d408d88c6) (w 0x11b430c40e5880a 0x3944fb854d0b02 0x144441e808d09c6 0x129425484a71082))))))) (q (q (q (q (q (q (w 0x1e1441b8b9d1426 0x1d6c07e8043100a 0x177c31d86f7142e 0x16a413382e50c7e) (w 0x16b4231871703e6 0x27c42858a1b02c6 0x101c200803a811b 0x426238883c81cb)) (q (w 0xaee4f884950a22 0xedc0728b9d1426 0x142c50d808d0a66 0x10c4028785106e) (w 0x285c3ad89f101fa 0x18fc2ef863b10f2 0x99c172864112c2 0x118c38b81f30b52))) (q (q (w 0xaea046c1630b5a 0x39629684e301ca 0x10c4028785106e 0x18ec43c8a170eb6) (w 0x19044b0863f0bbe 0x7cc2d4826705ca 0x128c0b185ad0e2e 0x1444231883d011a)) (q (w 0x286a046c9f101fa 0x27c404682bb8a16 0xfae2d489da811b 0x392046c08d173d) (w 0x20143c288370b52 0x20f415d804308c6 0x25845ce8a130a22 0x18fc32088790bbe)))) (q (q (q (w 0x16b42d482e50c76 0x285c3ad89f101fa 0x58c231871703e6 0xd2c19840e58946) (w 0x157c0e7801287fb 0x118426085970b36 0xdb402e8053060a 0x11bc2c283f90752)) (q (w 0x27c403f88fd0c32 0x16421b6c00b07fa 0x153448982bd09c2 0x29242e886b91086) (w 0x182c1de846d0a66 0x286c102836d0756 0x16a4288883d0a16 0x58c3ad89f111fa))) (q (q (w 0x9ec42085150946 0x27c407e81d101ca 0x118c38b81f3142e 0x1862072c08d02c6) (w 0x3f42c3846d0a2a 0x236072808d13e2 0x145450984a50575 0x18fc44183eb13e2)) (q (w 0x1c5c0f985a905ca 0x234420827b0b5a 0x23650b816308c6 0xcc2072c237044d) (w 0x146450a40fd8692 0x264a046c9f1011a 0x412032c06100ca 0x151a1b6c0ed0166))))) (q (q (q (q (w 0xc3c1cd43eb88e2 0x100e1da85328803 0x101644689250f75 0xe72203c5bb10d1) (w 0x1186410885b061e 0xad42e4c9cd0bd9 0x6642e386028c33 0x4c0078774911b)) (q (w 0x3c3c349258fbe 0x145c0b249cd8026 0x1a741cc416583d6 0x249600a892493a3) (w 0xa8a4edc225054d 0x69c08f49f5844a 0x2a0e07d82a8941f 0xd844fd865b0731))) (q (q (w 0x1bcc4f04b7d876a 0x1592379c2bd08b6 0x2e0e2d285a107f2 0x3c009801511cd) (w 0x16ac5be4b9b8fea 0x2044734b7d8b5a 0x2e9e07c8110973f 0x1fea5d4c3610fe1)) (q (w 0x2ac1324bab8a1a 0x2e7e03e8b9e975b 0x1d4c2a4845b1559 0x2ab607585ad0fe2) (w 0x2ebe07c80fb11cd 0x1e845d782d50fa5 0x1f4a5d8c15b02be 0x1eec0ae82d3175e)))) (q (q (q (w 0x1fba0aecbb1080a 0x22cc3e94bb187a2 0x2ece28a87ec9167 0x1fba5d8cbb10fe1) (w 0xa925dac7f7061e 0x226c33e4bb78476 0x2eee1638a4a9773 0x14124e7c9cf0ac9)) (q (w 0x16840d6838f0a1a 0x6b25dec8cb0b46 0x16940e285050a1a 0x2ef65de82ff07f2) (w 0x1d2a5dfc08103d5 0x1f8a5e0c2ab034a 0x2040884bc38a26 0x2f1e28b8638978b))) (q (q (w 0x2f26250850f08e5 0x2f2e19782fb07c1 0x8d45db4bcd883a 0x2f3e28c87be976f) (w 0x2f460c0817d03d5 0x2baa2b1c9cf0ac5 0x10d414349cf82b2 0x56c28c832e97a7)) (q (w 0x106c1a480ab04ca 0x35c48f80ad083e 0x127e24f868c97ab 0x107c055826517aa) (w 0x2f5606b891f015a 0x27b45ebc15b010d 0x2f364c58bcc97b3 0x10725edc0111315)))))) (q (q (q (q (q (w 0x2f2a5eec0d7093e 0x10745ee815b0a32 0x2f54129801117b6 0x14644f74bcb81ae) (w 0x127c06b815b17b7 0x35c1298bcb083e 0x22ce45d88b2893f 0x2f54008849f15d5)) (q (w 0x7a4132449f81ae 0x247c04289ed015e 0x127c45f80d700fa 0x2bc113449f8a2e) (w 0x127e24f88b29797 0x2d6a576c00d15d9 0x2f5620e8037086e 0x127c00689cf1165))) (q (q (w 0xb4c3dd449f81ae 0x2f6a45ac8b50fa6 0x30c01d4bdb8a2e 0x2f7e1b0839697bb) (w 0x5a5f0c49f1169 0xa8a5f1c08100fa 0x2f4414082350476 0x42c00b81a717cb)) (q (w 0x2f8c5f080d501ae 0x2fa601a899097cf 0xb3c3854beb93f2 0x29841f04bed8e1e) (w 0x2f4c5ea841b0642 0x145c28682870e32 0x99411a82a117a2 0x3ec5f6891f02b2)))) (q (q (q (w 0x2f845f18be70222 0x9940f282aa94c3 0x8f420d4bd58446 0x4445ea8bec847b) (w 0x2f8453080f9019e 0x2f1606a8bc494c3 0x47c06781e70221 0x2f565f081a7178a)) (q (w 0x1f2a5f3ca1f0501 0x19f25f7c7f9059e 0x288e22483071446 0x2d5a5f8c0d7123d) (w 0x3e448f88e7059e 0x19f4330839697e7 0x1f345fac44f076a 0x14341e3830706c2))) (q (q (w 0x146420d841d0f7e 0xa0c5f787c3086a 0x2f840d48a610b5a 0x2fe60ac826497ef) (w 0x2fd63fd836117e9 0x143447a83c7060e 0xb3c20d841d0fe2 0xa0c5f78bf7086a)) (q (w 0x7442d68bf317f2 0x3ac0d481a714c2 0x2f845ea82a10216 0x29861aa8b5a8353) (w 0x23425eac41d006e 0x7440408b9f059e 0x1f445f8be491a3 0x2edc1404be581f6))))) (q (q (q (q (w 0x2f840d488d117a2 0x131453683e097e7 0x145c28683210836 0x2f445ea8bd3050e) (w 0x247c0408159176e 0x6a45f28bf301ae 0x2f645844a6d97c2 0x10d41414bd9801a)) (q (w 0x6a45f2841b17b2 0x2f8407c8111010a 0xaaa141ca6d019e 0x3e41418bd9815e) (w 0x6a65f081a914da 0xa0e5cd82d114dd 0x29b607d8beb123d 0x247c01a84350839))) (q (q (w 0xaac14380fb01f2 0x2f840be8253176e 0x2f960d4840501ae 0xcbc23785090789) (w 0x1074017891f00fe 0xbec17f83ed07de 0xa740888b0907c2 0x101406b826517c2)) (q (w 0x24c41ce4beb8352 0x1e941738a8f0c76 0xb444ec87b10f52 0xe72547c5ad0b56) (w 0xd840fb83b515c6 0x1fe448d87a10ff6 0x137c547870f0fe2 0x4c428782cb138e)))) (q (q (q (w 0x11a45e98509025a 0x1fc1978431086a 0xc1c1a4802f123e 0x1bc5f5841b083e) (w 0x16ac156829d0222 0x2f8458482670b5a 0x101406b8265046a 0x4341544a8f8352)) (q (w 0x2b8e5f08be5151e 0xf1455685371409 0xb442d1846f0ffe 0x104417f83f11626) (w 0x16ac1e385cf07c2 0xc8419382650416 0x35c58480fb123e 0x1b642ba4411880a))) (q (q (w 0x1ff43ff854f08b6 0x1b662d587f10ea6 0x1ed43db8abd0f51 0x26ea502c5ab05a2) (w 0x14ec36f87fb12c2 0x1b642a784df0aea 0x1fb43fb87fd0ffe 0x6040c38a050e1e)) (q (w 0x11a45e989bf0b46 0x106c53b842108da 0xc9c19083290822 0x22fc07d891f17aa) (w 0x2c2413385ab15c6 0x35c132823517c2 0x2f9454781a9080a 0x1b6628387fa8823)))))))) (q (q (q (q (q (q (q (w 0x1b7e02a802f123d 0xa8448f89f904c9 0x107c36f88bf01f6 0x88c11e49bb81ae) (w 0x8f606b89bb01f2 0x88c5e0898d0505 0x3e4584817d080a 0x1014208823d01ae)) (q (w 0x26424ddcbe10352 0x8f406b81110dbe 0x2f840d484050822 0x2fa413246df9376) (w 0x1b7c07d82a1123e 0x35c208823d1376 0x6a60d48be1080a 0x44211ecb690221))) (q (q (w 0x1b7e5b48411810e 0x26462d68aa30739 0x1c8a4ddc98d13b5 0x16b455349db8a9e) (w 0x1f0416b87a6940b 0xed403c890e951f 0x1f22487c5ad061e 0xe3c2824aa388e2)) (q (w 0x2a9e16282a4871f 0x2ab63fb82cf0f91 0x2af65cd82cf1695 0x2b8e3a782cf0ea5) (w 0x2f063e182cf0fe1 0x2f563ff82cf0fa1 0x1fbc3f883d1148d 0xe3c2d14be18b5a)))) (q (q (q (w 0xd4c538438f8b42 0x161a5f2c5830b0a 0x159c1fa82fb14e2 0xdfc19f4be997ca) (w 0x14ac0dc8173045a 0x16cc29685910b1e 0x163e252852c867f 0x24341cb4beb83ea)) (q (w 0x12f429d4bf38812 0x22b4331839897ef 0x131a5fdc46506c2 0x152a263c53b0a12) (w 0xf4c2374bfd92d6 0x30062af859e97ff 0x1132601c6110ce9 0x2d7424a4c0586c2))) (q (q (w 0x2b04006832e96bb 0x2592604c3e1180f 0x13524b2c5b309c2 0x23540ee4c0b8326) (w 0x184e30985c4981b 0xc12607c4510b49 0x14542624c118972 0x226c2d74c138a16)) (q (w 0x3c458e489b88e2 0x10ac3974b1d85aa 0xb343dd4c158fce 0x56401b42d385a6) (w 0x2e5a60bc08101a6 0x2f843fc4c19823a 0x306e11c8bca97c3 0x8e460ec289044d))))) (q (q (q (q (w 0x266c49e8548983f 0x1fb418784990d1e 0x307c0558111010a 0x82c09d815b0fee) (w 0x1534166825f04c6 0x30760668c1c9843 0x11bc5ff834f14e1 0x23d41da8be094e3)) (q (w 0x159c49d87fb0a26 0x13125f0c58507f2 0x2f82611c34f0a1a 0x1fdc611846f08a2) (w 0xb5460e825d02b6 0x161c2518c210e1e 0x2f8616687ef0b0a 0x21e424c830f11e9))) (q (q (w 0x29c422885930dd2 0xadc09d815b0fee 0x8e42b087ff04ba 0xb542d58be10abe) (w 0xb343a987ef0fea 0x161c25185850a9a 0x4bc0a88aba8ac3 0x1586144856114e3)) (q (w 0xed429984711485 0x1fe447a81ed061e 0x68428987fb03d6 0x33406988e70a1a) (w 0x9fc13e8b9b0e1e 0x2ac5754a438946 0x1fbc52182650222 0x1b142a54a438fee)))) (q (q (q (w 0x1fc423883d1092a 0x1fb418785130ff2 0x21408782650416 0x16ac14487f71486) (w 0x158416687ef05aa 0xf12362c5170946 0x1a0a521c2fb05fe 0x11c42d683d1153e)) (q (w 0x23d43fd83b50fe2 0xb5428987f90a1a 0x145c3fb854d0e1e 0x1b1416687ef0b02) (w 0x1fc41b08a8a8d8b 0x1fec08883b501d6 0x143447a81e90ff2 0x56c12b87f70a26))) (q (q (w 0x1ff438785610d8a 0x16b421087ef0856 0xb3439882d305aa 0x23d45fa87f88ac3) (w 0x1c3c362c5130a1a 0x2e7c45f80eb0fe2 0x97c18383c7015e 0x35c24f841d0836)) (q (w 0x16b414484210ac2 0x127e16982d5059a 0x256a2b0c23904b9 0x295a4adc25f0156) (w 0xf82545c4170696 0x127c4594be187e2 0x2c9c2a5449f8512 0x247a5fac3d1165a)))))) (q (q (q (q (q (w 0x35c45f80fb01f2 0x105c1a58586983b 0x257e066895e9843 0x2e9c08e80fb0221) (w 0x10341878948974f 0x3e408e4c238816 0x2ee42274c2581f6 0x2ee62d6836108e2)) (q (w 0xa9c15481a716d1 0x1f0416787ee984f 0xba41848a649853 0xfec0464a6588fe) (w 0x2c361fc8b0c811b 0x2e4a615c0ad0b9d 0x16d457e4b9381ae 0x27ee2d989fa95fb))) (q (q (w 0x25ba372c0150dc9 0x16cc4f0496f8b62 0x2cb62318b2c93c3 0x2fe2468c8d10809) (w 0x11943414bf981b2 0x2a161a68a848d07 0x2be2146c4650519 0x22fc5ca4af985fa)) (q (w 0x2fae2db8bea972b 0x2622610c4371841 0xc0c52449898b62 0x14f6232853c9493) (w 0x29f2446c1171119 0x25745f24a7d859e 0x29961878a6497cb 0x288244ec5b71139)))) (q (q (q (w 0x11944644a218b62 0x2b1e2338ac69193 0x111255bc5b1156d 0x16d44bb44458b66) (w 0x1e36240878c92ef 0x2d52461c4651185 0x118c59a4b5588c6 0x2d0623f8b40966b)) (q (w 0x295244fc2d1113d 0xb3c5b74a55859a 0x1866166861896df 0x1bca5bdc11516f5) (w 0x119c5f946f38b76 0x2216168888497e7 0x1b12554c4671551 0x118c59746c583a2))) (q (q (w 0x10de21b8b18965f 0x2db255cc5b71571 0x16ec53e4b6d8022 0x28962328a2494fb) (w 0x22da49bc463126d 0x119c52348b788ce 0x29562da8a54948f 0x1bca30cc5b50c31)) (q (w 0x118c59b46f383fe 0x2a4e2338a92966f 0x1b12442c5bb1109 0x1f7c49246c582c6) (w 0x30b615e8976924b 0x1f32617c06f0c61 0x11c424b4c318a1a 0x25c600589709867))))) (q (q (q (q (w 0xc3c24c4c358222 0xa2428688b2986f 0x30ee1b088b69873 0x1bc04287ed0fe2) (w 0x1e92042c7f90222 0x2bc4f74c3d8a1a 0x31060558226987f 0x89e113800d12b1)) (q (w 0x2f9211bc23704bd 0x256c0884c4382b6 0x97405380e492b7 0x11c454040e584c6) (w 0x21605580849503 0x2ee2622cc4304c5 0x44407587f107a2 0x144c3fc813b03d2))) (q (q (w 0x1fdc0d487ef061e 0x23d414488b30a2e 0x2e7a623c2cd05aa 0x31040884085810a) (w 0x1fbc1328c41810a 0x31140d4827d188e 0x1fdc61c82d3093e 0xa2445985130a2e)) (q (w 0x31043f74c47859a 0x98c13281a904fa 0x145c3fb82d3093e 0xb3414488b30a26) (w 0x307e0558c1e9883 0x97c0d488c30fdd 0x3ac3f88361183e 0x311c62081e90222)))) (q (q (q (w 0xb5447a82d3093e 0x144c3fc85170fee 0x307e16682891166 0xe5c620c3b50e1d) (w 0x1fc2623c30f0b5a 0x19846238361059a 0x1fbc187840d0ce2 0x1fe460f80bd01ae)) (q (w 0x23d428b85130fee 0xa242d687fb1166 0xb4c166849f05aa 0x2ea447a4c1f9872) (w 0x22cc28987f905aa 0x1fc25d4c2cd0512 0x1fdc24f80eb1186 0x23d414488b30a2e))) (q (q (w 0x31265d482cd05aa 0x10343388661188d 0xc3c24f85ad017a 0xa2445985170fee) (w 0x311e16682d511ea 0x4440f4808504c9 0x127c5d48c49188e 0x145c3fb851305a6)) (q (w 0x21616682891166 0x10743ff84690b3d 0x14ac18384df09c2 0x1c3c4b083b50d8a) (w 0x1fc41b0844f0cfa 0x2f6c07583c71836 0x98c0f481590222 0x1fbc0d480d704be))))))) (q (q (q (q (q (q (w 0x1fdc3fc84a5010a 0x16ac47a85170a26 0x22cc16982d50b5a 0x1fec16687fd0512) (w 0x21660f8c39059a 0x191a166c0cd023d 0x2d4c20642d38102 0x16b42d5830f094a)) (q (w 0x217c252886a85ab 0xbfc1f78a44893f 0x55c55d46c585f6 0x2d4e2fb814a948b) (w 0x2ae2259cacd0965 0x2ae64fd86b91226 0x4725d4c4b70b05 0x2cb260dcb9702b2))) (q (q (w 0x543264c1f8cd6 0x30e6429800f0026 0x442623c0d315d5 0x78c0f08bad975a) (w 0x33456d41e3819a 0x312628987f895b7 0x442625c5170fed 0xd842274c4d819a)) (q (w 0x31462a78834989f 0x97a629c36109b1 0xfc420d4c558352 0x31661b983a898af) (w 0x151262dc0a5054d 0x158c3294c5d87a2 0x10b432a456389fa 0x214c2a788568ca7)))) (q (q (q (w 0x19342a788e498bf 0x317c0078013002a 0x318603681ce98bf 0x318e0f582530549) (w 0x21a2632c21f0dc9 0x17ac3194c678a9e 0x31a62388a668c67 0x15ca1edc3f907b5)) (q (w 0x2dc0324c6b894a 0x41e08381050166 0x16fe4f085bf13f5 0x97a636c96113f5) (w 0x31be018815518ca 0x11d623a8c2b0b45 0x106c20f834913fd 0x27fe1da89fa8693))) (q (q (w 0x2cb2638c2ad0549 0x2cac2b24c738856 0x8fc595c38f1706 0x25f42a34c75871e) (w 0xb4015826298ef 0xd3c1a6858698f3 0x31ee18e83a8869b 0x125a63ec21f0acd)) (q (w 0x266c2a34b6196c2 0x2cac0e48b8298ff 0x2d4e2ee8b529903 0x97a641c3d11551) (w 0x55c6324c8581a2 0x25ba643c25f04c6 0x161a37cc5b10df2 0x294a644c5830dd6))))) (q (q (q (q (w 0x159e375856707e2 0xe72645c2c5054d 0x1112646c8ad0cc6 0x142c3a14c8f83fe) (w 0x1c943818731191e 0x14443a04c918e72 0x16a44814c919922 0x10cc58c49038b5a)) (q (w 0x1d1c4758a171927 0x32464aa873d1922 0x2dd61fd80d516e9 0x325606680d30d25) (w 0x1cf400980150d25 0x47a64bc73d001e 0x1dfa64cc015001e 0x206c00a8013001e))) (q (q (w 0x20740a287be9937 0x134042879e993b 0x32862388c82993f 0x1f62651c4a31465) (w 0x1f8c3f087db1876 0x3296238883a9877 0x329e04282d70f71 0x51460589c90495)) (q (w 0x272610b82d708e2 0x12d41be83e71369 0x152c2a3833b02ea 0x76424b849b09b2) (w 0x23bc23881931392 0x266c31189c11132 0x51410b824b0c3e 0x6bc630461f85ae)))) (q (q (q (w 0x18a60a28628835f 0x26d63dc81930f95 0x5a4e4c08516e1 0x3c31c4b718026) (w 0x31864238013002a 0x32a60ed88d50731 0x21725c3cb870bd9 0x16ba655c7cf028a)) (q (w 0x2daa656c0850b66 0x2dae0ee81d9008e 0x2faa342c0850d09 0xb8a451c1f51146) (w 0x8541284beb83ea 0x5b41178124842b 0x33460d4caf8906 0x2dfe1e88b7e9963))) (q (q (w 0x1602577c54d15dd 0x2162659c48b090e 0xe6c1cc830f06c2 0x277443787fa996b) (w 0x16ec2dc886693bb 0x2a1e1378a86996f 0x6b265cc95f1835 0x181a091c12309b6)) (q (w 0xed43ca44db8266 0x174c22646078b66 0x16462a785908ba7 0x53a09ec13d0961) (w 0x12c60ec81db003a 0x12c20a6c0210299 0x872258c5c50bea 0xd8441346138c26)))))) (q (q (q (q (q (w 0x32f64e084d49977 0x44254bca970bd9 0x7fc2014cbf81d6 0x330e13687369983) (w 0x33162ca84cf0899 0x331e037813b03d5 0x2242664c50d1061 0x13ec1cf4ccb810a)) (q (w 0x333e04286f4999b 0x17122adc3e70ab5 0x145c41645f58bea 0x15345394cd188e2) (w 0x334e1598cce94e7 0x2844496c0851259 0x9b4170863b112e 0xacc3e080850e6e))) (q (q (w 0x33563f787d90eb2 0x33543f785bb1991 0x335e10b868499ab 0x336631d88971259) (w 0x31aa66dc5970b01 0x7d452a4cdd8b6e 0x126c19d84b499bf 0x7cc38a4ce1892e)) (q (w 0x339628589f099c7 0x172604281930b91 0x152a5c7c145171d 0x4e42adc5470ab6) (w 0x17142e585ef0da6 0x4e42a985468bdf 0x762344c689024a 0xacc3ac418d831a)))) (q (q (q (w 0x33a635b840299cf 0x64c416850f105d 0x225c4e48293028a 0x21416e863b11fe) (w 0x1f0410b87a719c6 0x1f643f78cc319ce 0xa4a44bccd50f82 0x8e45f44cd58326)) (q (w 0x11c42a54ceb97ca 0x13141a9858499db 0x13ca677caff0abe 0xdf42794a919522) (w 0x229e25288a699e3 0x11c451d86a509b1 0x172c3508ce099e7 0x339c508829699eb))) (q (q (w 0x18ec508896699ef 0x64c2d4808511a6 0x259e03c871491a7 0x20c42dd8a8d0eb1) (w 0x33da508c0850a1a 0x11c426c86ad0baa 0x20b441783610326 0x142c2848507102a)) (q (w 0x1f6441387ef010a 0x339c2dd8cce8d5b 0x28443d386ad1062 0x125a356c7ef0fb2) (w 0x149c2918399198e 0x1a944fe818b09a6 0x28ec37d8cf30cc6 0x16ec1b08cd1115a))))) (q (q (q (w 0x20c44168815105e 0x143428b85190a26 0x1e9a293c1ed104e 0x214356852719c6) (w 0x234a293c7ef0fb2 0x14443d3882f19ce 0x1fbc3ec89f10a32 0x14644f846ad8a4e)) (q (w 0x339441881f50f4e 0x149e3f785270d5a 0x1ab60c989a31171 0x76a469cc6d0c81) (w 0x71c16549a380f2 0x1e4615687909423 0xa9c15581c30595 0xba4176840e951b))) (q (q (w 0x331e0fd82e498db 0x1d5a161c6330585 0xc3c4d74633857a 0x33462608586999f) (w 0x2d92577caef0a91 0x31f2672c2a9039a 0x2c342c243f987f2 0x224431d8284961b)) (w 0x1c2c136870299cf 0x269c59e872c99ef 0x167b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(29,3122240455364105195389349438561857214248787978),(38,95663820357678),(50,16616688715103144019930474951534026758),(66,516155),(70,778327),(76,75264118741675054462468295),(81,130869245464505973024653331),(114,851282596503937190),(126,1035947225669755014),(131,3166841946425577600608726120151796729356886022),(132,128649773473882),(137,80273610948643),(142,91819019944070),(143,94018043199622),(144,98416089710726),(145,124806113878154),(146,14905419600110310195234),(147,92918531571846),(148,95117554827398),(149,99515601338502),(156,194620672491619),(158,891350682082698669771368816679),(160,13208413748962376736809),(165,10846928735012546469894),(166,10847144907794660253719),(167,10847144912192706764806),(174,1040423333545902143),(176,247615513981987629636415406086),(177,778304),(178,55012618834602977764950150),(179,113643749955257344492765209),(198,91276187042908412123127846),(204,10994520702001000833034),(205,2150183021712667094620374800023562),(206,2150183023526277184971203076702218),(212,14429921343),(214,1053937981860438154),(215,4787228084062333391904306187575434),(223,8458044611512789030347667310616593),(241,100617193644179),(257,97318457401512),(258,16107577518),(259,128658296299584),(260,131953543487656),(266,93694038682141518159069203),(270,11289668611578937106450),(274,100067639189650),(275,69520097627382948394500263),(281,126034796609696959604080660),(283,851281496925184150),(286,806229005225246854),(292,977398780709626007),(304,1062978719843696715),(321,810743601982406719),(322,96718788228421268019732497),(326,12618036867212637823055),(328,916185040805901156987932467227),(349,117661636624479),(353,2515266397298923014271456770277404),(358,824252750187544710),(361,8855225365589321138288),(362,2454451367623817491130021256298518),(364,14351855154360691900462),(379,14499591248083033849922),(390,1139547609419415733),(395,12027664488512367419398),(415,34714767393885933500583382057903757640672481845282),(420,8412710711340798935190),(422,136903225057464),(436,12175256455500821782538),(437,101717040857265),(438,85837127803408787347546131),(449,1630361895557636173),(450,126941195970631135958482956),(455,9335151511563211866284),(463,136904500256972),(465,113643749973274491781316633),(466,2842935),(484,2028466291749516060052333485178886),(489,132506453704913),(492,12470404365078758055954),(493,5111783788315346990716298077077704),(495,119311374639250),(501,1666395640982986802),(507,918844286824349742),(508,9298262516566905512115),(510,1049465171377447046),(512,100949106390486919353589774),(513,111225898279992691517685777),(514,12215238719),(515,1135039056150757441),(520,7600842269375960531078),(539,136903627759817),(543,275403362140743659682734986254036580754165827752828943),(546,309519165923780305769552281629),(560,6774919088359350094984720541106190),(569,1917155),(570,9335169510015715664027),(571,1884387),(572,11806479192865622130736),(578,13577587331113430081616),(591,9298276032309361516649),(597,1612398074985767010),(600,3367551376800435427685103380448792050972033058),(601,2434149150677748454006948261855266),(602,13282196226605859799080),(609,1117024664621465800),(610,1080992019110232232),(611,74962293209714411527602344),(613,567652471836961082712777659827956138860626),(614,20106865613482366968483541731550371862),(621,16644513965),(631,4665484110048478835620641764368518),(632,2515288693821595256373964144181282),(633,13429788193594314162220),(634,9187564034979104710865),(641,1135039063399415980),(642,1080994218401956012),(659,14362820694),(670,38689426666823268199686206),(682,1121521666105155791),(685,112443752373287389384572978),(688,1103483076057931942),(689,9335169526508390088877),(690,136355885252788),(691,1135041810701648007),(711,111225898316026438285582384),(712,14020102025499160444988),(727,233105055793214),(734,14351864145614343323654),(735,37783101309053563100954672),(736,14499438098204019736582),(737,14647012050793696149510),(738,14315123789751604543522),(739,14942159955973048975366),(740,38689574254271261716135983),(741,15089887040847405711394),(742,1914089222441615402),(743,14832787602),(744,75264635363109006095352008),(745,1906774311216278323433512003518490),(746,3547451),(747,2596457946921700691196017059119164),(748,3186959),(749,3547409),(750,14499591230488700059682),(751,3449113),(752,3547417),(754,3416349),(755,3547421),(756,127008090284167),(757,14794739135668052885538),(758,237503102304318),(759,503638508511075218679651362702857299361826),(760,3187015),(761,229255959691314),(762,10884029392041627942946),(764,3285287),(766,3350823),(767,846779546028163211),(768,118761685827719),(770,3219763),(771,309519165923775795572653817873),(773,125358554357967),(774,166584602312766),(776,3547439),(777,2028384577732141402395546015252498),(778,1139544862049927341),(780,4612109392530448465962),(781,14647165200672710262850),(782,963870935705796703),(783,19940691831599649017217128282678812719),(784,1035929630799093894),(787,3547447),(788,257522660594037598166517669910),(789,136903694131305),(792,10335928343),(793,927810247950082109),(794,3350845),(795,14942313105852063088706),(796,1035908187906162790),(802,3547457),(803,1080944184179867760),(804,2028448957264014187361744988487686),(805,80273610948636),(806,1116972981198831736),(807,1053922586415644778),(808,15052993570294320398402),(809,20106601897586539520666268628722851846),(810,247614002861602096447494873094),(812,118761216123083),(813,3023183),(816,3481935),(817,3514703),(820,15975159621799385546774),(821,3383639),(823,3449175),(825,3514711),(827,2842945),(828,9335151511563212128460),(831,3514715),(833,100949254004974105169363023),(834,4722789854223926706202),(835,1121530463808848081),(836,67133518578305132504567109716080394274),(838,8486326530506415587462),(840,2941263),(841,80273610948632),(846,2842959),(849,128656552321179),(850,3416427),(852,2974043),(854,264937908971150433195214979086),(858,76471531802160004332847150),(861,15369617503),(862,316946806048744554688426737712),(863,264948790558054204299589271594),(865,837728358858350635),(866,1080982672120635598),(867,4280131072690821414986),(874,94905288935628472513347613),(876,15771500608),(877,136903694680169),(878,824256598411174023),(879,7600864798369482096774),(882,1026919683100868776),(883,96718788228421268221132829),(885,138554908549300),(886,53174251825758666165099982740552925240),(887,136128068501605072126751667825461067702278),(888,103366642786331),(889,309519165923762277076787503121),(890,4722789856972907184176),(891,3383667),(892,4612231005665520762940),(893,230906032537662),(894,1053937981860438171),(895,136128400889713847613745612530153840263174),(896,1035943925054292115),(899,8633918497494601515146),(916,11179006162634902126614),(933,1053958323832209555),(950,783706608773414958),(952,819735405792378934),(954,837749804301860922),(956,136353267253343),(959,927821796849270862),(961,963869287847886934),(963,80273610948698),(966,2535581007851665260734022372622370),(968,15975731618535151484976),(970,316950433158366405036788400176),(972,127244165425920274514772024),(973,1135006073687965820),(1078,14765719633),(1079,11677868081),(1080,196819561537603),(1081,196819561537571),(1082,1116958685869383729),(1083,136128400889713847613745612530154444308486),(1084,3383655),(1085,2941249),(1086,927821796849270879),(1087,116562258935872),(1088,968369587530244159),(1089,3449209),(1090,36574175471422335386845231),(1091,3088753),(1092,11806425166163170754577),(1093,3383599),(1094,163425616307353245215308726278),(1095,13872496542763753201752),(1096,227057741840446),(1097,38690090862203211029659704),(1098,136903694032953),(1099,117660227911766),(1100,3481959),(1101,38689574294822350798438438),(1102,36574286196931022201487422),(1103,38688024574640084908064782),(1104,100615380738099),(1105,2596448044913060241031469109542959),(1106,202868486029374),(1107,316949224232528776009104212016),(1108,91277699689437103546294314),(1109,96718788444595699803684911),(1110,235304079048766),(1111,1080925487582650427),(1112,100617260548135),(1113,12483674175),(1114,12483739711),(1115,31133197558862717653696526),(1116,91277847263391892245962766),(1117,102266258858047),(1118,911162559004888571988586995760),(1119,118209782169742),(1120,11437526296992653131814),(1121,31133197558862717653696538),(1122,118211527385238),(1123,3023207),(1124,32342381650910976496230442),(1125,139104596893867),(1126,28714386558320193172643866),(1127,963850593868234838),(1128,100065357193279),(1129,11843372707404541722672),(1130,2744623),(1131,3449143),(1132,3121473),(1133,3039579),(1134,3383643),(1135,3416379),(1136,3121499),(1137,138552827412575),(1138,1134987379708313724),(1139,80273610948672),(1140,2028448957264014187371642338213922),(1141,139103523545288),(1142,14362075215),(1143,3481903),(1144,11843088944889862602766),(1145,16980418746),(1146,5235015726),(1147,1135044010866049236),(1148,68723772203067),(1149,117659958763574),(1150,15369683039),(1151,3383607),(1152,36574286084320138648584248),(1153,28714386544808844065030166),(1154,16980418780),(1155,1139547061341618381),(1156,38689094494803559316766734),(1157,12654745684133082873870),(1158,2810191),(1159,2292167327460309667052344253267985),(1160,1117010361103884343),(1161,3416445),(1162,14315123807345938333762),(1163,16980418748),(1164,188574029463602),(1165,80273946034240),(1166,78624410157102),(1167,824241204979908742),(1168,102814740168794),(1169,102816082477195),(1170,837768498281513018),(1171,113261912252470),(1172,113811198787734),(1173,2580791),(1174,1414163272303042586),(1175,316932297389292595607324901390),(1176,3383631),(1177,3416411),(1178,2842967),(1179,3394610785512998879258),(1180,16644055165),(1181,1139547611097399480),(1182,5839151168),(1183,1117010363989803073),(1184,16644055153),(1185,9187528005075795230806),(1186,2941271),(1187,38689094629935189986885658),(1188,126450683011155),(1189,138542827675707),(1190,4612109392530649776157),(1191,1035930175722233917),(1192,1135002767971557422),(1193,13208413754460270542886),(1194,13825204248),(1195,972895731307430035),(1196,1035923583082487942),(1197,9039742366815723110542),(1198,16711983288),(1199,102816686727315),(1200,3481969),(1201,3383659),(1202,37783101309060161110409278),(1203,963817604559265807),(1204,28714386544804445347258382),(1205,3449203),(1206,3039553),(1207,1711436585998450748),(1208,12483518599),(1209,101716705263788),(1210,129758144315562),(1211,37783211921949166332772408),(1212,1035927975893524519),(1213,255044362479333145473217339406),(1214,3039601),(1215,1026938926232289430),(1216,5050894460773104542368099266248726),(1217,103366643761203),(1218,103366642786347),(1219,15200693644016407478328),(1220,37783396384898948385931293),(1221,14564352146),(1222,102816753819802),(1223,316950433453554850310979813432),(1224,227808473316528056540720521230),(1225,2028404384168011861222355525255174),(1226,2170465435547780508135207559380998),(1227,13872528070708245995576),(1228,102816283836477),(1229,3416435),(1230,3800470677032324710438),(1231,1117021357562339383),(1232,1666400589724663858),(1233,91276814245717717129969681),(1234,11437260581316170539030),(1235,136343804387383),(1236,9150422825756194070571),(1237,93695551328666912121282582),(1238,125358889951436),(1239,13208332681418425950255),(1240,118210788769938),(1241,96718788480624496822640688),(1242,8633913996085943459883),(1243,139104060407925),(1244,139104597278781),(1245,6936818046562150334610),(1246,1666385743700254775),(1247,136355885293748),(1248,3481963),(1249,139104060407989),(1250,2028466290842674116885172300431366),(1251,9335169523762295701716),(1252,1396148323836420134),(1253,1612347497383510054),(1254,8412526040113757700186),(1255,6863013050369096958087),(1256,12802463769505168965646),(1257,1135020363916157006),(1258,132505916866767),(1259,113809252540462),(1260,131953072807985),(1261,138546586230800),(1262,131953072676911),(1263,113643491664804369251631160),(1264,14020088508102268911676),(1265,3023191),(1266,1116927895785627673),(1267,968356393055805575),(1268,118211392749703),(1269,113810661916807),(1270,8486470663288824971407),(1271,8486470663288824971398),(1272,14362984543),(1273,5132043911673302753455253155807404),(1274,56826413423925238221193362),(1275,1666395640982986834),(1276,118211594215559),(1277,13577366650333239574576),(1278,3449191),(1279,111225787599529898527817745),(1280,69519986937908557633470598),(1281,936862535503896711),(1282,227808473537925018619830550550),(1283,626472924366164552817562976456),(1284,1139547061006074073),(1285,117659421892657),(1286,95662746640433),(1287,842269349062525062),(1288,138551150149809),(1289,126458199326815),(1290,117659421892654),(1291,14362075160),(1292,1121530462131003561),(1293,131955757547615),(1294,977398780709625990),(1295,136905573990569),(1296,4612231005665252327480),(1297,492728548786953075409384194062),(1298,38689574245281106435366974),(1299,9335169523212539822280),(1300,136903627784342),(1301,11806479192865823457309),(1302,13356005721448725102666),(1303,134702725243050),(1304,35062464754051641753878602),(1305,136904768422005),(1306,118761685434451),(1307,1139544860908953803),(1308,972895730502123655),(1309,228707009282110),(1310,38690238436163497690366014),(1311,15200693646216236204092),(1312,9187577559523492823249),(1313,131955691233486),(1314,8523233532751855911081),(1315,264950301641537240492568870991),(1316,9335174029561080512725),(1317,846779546498138282),(1318,38689094494809606832078874),(1319,38689094494807957900247062),(1320,316949223531480426020239458329),(1321,118761685926023),(1322,563001634830377008),(1323,8486475169637500305608),(1324,75264635363109006095343816),(1325,136903963369680),(1326,8486331036855090659496),(1327,15906570445),(1328,14564139145),(1329,113261375381550),(1330,297137346941367964621597106216),(1331,13208413754460270772294),(1332,950360688727310483),(1333,1121530463808970968),(1334,64986662710820436945584274),(1335,810743601982406702),(1336,837770698043023529),(1337,203426094538802),(1338,7302553858654636807934968194465862),(1339,9187514494833246453960),(1340,1040450275608510671),(1341,827009236169686802115452338255),(1342,11806425149669825175577),(1343,824256599686299783),(1344,932340787290333230),(1345,103366643761291),(1346,14430118089),(1347,38690090763108074564018224),(1348,1053937981860438159),(1349,8597218685024632193230),(1350,1135009922515615898),(1351,963870387493060671),(1352,2515296122368525333366585419956258),(1353,32644945196747556865630287),(1354,145657470096019569166547312004427082432546),(1355,38689094494810157191872538),(1356,828762948696940713),(1357,1040449725516931207),(1358,3039567),(1359,184175983083602),(1360,1103507267192979656),(1361,1035927977034801206),(1362,9187564044322335940742),(1363,1139513522210095274),(1364,2170475350252355925755882562535503),(1365,127005270818862),(1366,126456051843135),(1367,21270183513565901537836806884918157372),(1368,12359895025875857899568),(1369,824254399454986286),(1370,13318846477486608433158),(1371,37783396384886303800819741),(1372,37783396483988587360682032),(1373,837770698043064486),(1374,819754099772031039),(1375,856719797112265680849350508615),(1376,118761685942470),(1377,8633859902864313901102),(1378,2271889873848535090615370251567138),(1379,103375480398456633684475911),(1380,12322848430735546228806),(1381,118207567044679),(1382,13318999609771288756258),(1383,76473192009122789901680778),(1384,1040450275608289415),(1385,103916064104594),(1386,6899902037117254189202),(1387,842273197286178962),(1388,15200693613227263066160),(1389,101167351947411),(1390,112443752373287389384835154),(1391,76473708761178724525310157),(1392,1139544861915447469),(1393,12214329372),(1394,127008090284233),(1395,16913244361),(1396,1139544862318362829),(1397,837770147146154130),(1398,127006076756103),(1399,13651712112013326565426),(1400,136905572950073),(1401,136905574121529),(1402,9298280537015480721624),(1403,76171514199764864455123160),(1404,1135044011470029001),(1405,96718788498638895332155448),(1406,1441220604597854256),(1407,1139547610493149365),(1408,1139539913106481325),(1409,1139547609687875765),(1410,2028384577127457100133599765872650),(1411,4722888954308798857278),(1412,842273746773524627),(1413,968376736504135827),(1414,1121517817747185848),(1415,1121523865061089449),(1416,1121523315305275561),(1417,117109666349102),(1418,1630433364417462314),(1419,104575551798932480008347677),(1420,118761685901513),(1421,123616834470152191827386402),(1422,316941063208429071974319644701),(1423,14757656497436332810258),(1424,1121530463137759433),(1425,13355924648406880313355),(1426,1040450275608486035),(1427,3039575),(1428,203426093482034),(1429,76473708756678421285077164),(1430,1540281106246066198),(1431,1540281106246066246),(1432,111225898316026437949849648),(1433,37783396371375504918806584),(1434,27808651550416138681237526),(1435,3394610784962370650134),(1436,2974031),(1437,972895730300936330),(1438,136351656190009),(1439,1058448728716075162),(1440,2535600816102142132265419658395682),(1441,1058448728715903115),(1442,1116992771535577142),(1443,117269494144196338226946082),(1444,122105197422654854925770786),(1445,819754099772031030),(1446,1058449279075868826),(1447,968373985577353270),(1448,1139544860908757171),(1449,2028374673607142817089751238328326),(1450,27506309415048039130251290),(1451,842273196279382070),(1452,103366643761299),(1453,13423288457),(1454,4280113056093288677446),(1455,134702389682322),(1456,4280113056093288415270),(1457,15975159617400802197518),(1458,138551150141612),(1459,138551150141617),(1460,98416425255046),(1461,27586958531725566733702461551460960173513735553030),(1462,842273197621723275),(1463,38688024552122086167093270),(1464,68915413320611903080284176),(1465,837731656990597167),(1466,118207634554904),(1467,1612398074918617126),(1468,69520097640890996886749318),(1469,2089335797133173826439968242941962),(1470,2535581007247460636867287574519822),(1471,13651113082135461191735),(1472,936862535235256395),(1473,1139547061005811892),(1474,15369437304),(1475,38689094494803559316799526),(1476,15369625702),(1477,128107534688406),(1478,32342566145363964701524006),(1479,747746916483089579803117215761),(1480,1121530462130905270),(1481,100615448510550),(1482,824243403734728790),(1483,101167352037514),(1484,37783396371375504918773789),(1485,98967590600768),(1486,15503900767),(1487,96217066496064),(1488,13355929156956256165935),(1489,1139531665762648237),(1490,138546586230874),(1491,842264949606695046),(1492,1121530463808970936),(1493,11744968768),(1494,824250001341440142),(1495,102814740168768),(1496,14361976896),(1497,15502786624),(1498,1035945567341568064),(1499,102816753819818),(1500,2170472870744909541782744895635482),(1501,9334894774494990540970),(1502,9335106460720444039306),(1503,792729753094504583),(1504,12214550591),(1505,102266326302778),(1506,118209245298823),(1507,788210208400785510),(1508,127558852591782),(1509,116010960453811),(1510,69521167678165653793161350),(1511,100067302817846),(1512,833262149740863630),(1513,977399329055998120),(1514,138550679928895),(1515,69823066965553753801965702),(1516,950362337122140307),(1517,968389380350853254),(1518,25577393810342749760629556947743772732714110763015),(1519,100949253964441708053258310),(1520,16443400338),(1521,96217066496016),(1522,9187577558973266985127),(1523,9187577545776107536564),(1524,623997044287575777866839130279),(1525,96718788444595699803717679),(1526,12214329360),(1527,128655075131455),(1528,968374534997622918),(1529,26599578134329822517215302),(1530,29622150978320222617223190),(1531,9187564045973885362352),(1532,968374537145409671),(1533,38689574240771459292577806),(1534,231453774987314),(1535,1085492869287575764),(1536,1139547610761887925),(1537,2810159),(1538,104576031423286146071388186),(1539,69521204589671502015168659),(1540,69521204589671502350762184),(1541,13355929156955920621615),(1542,12359597778953730048014),(1543,139104060145757),(1544,9187528014429429596364),(1545,128106997809320),(1546,1116994968142667834),(1547,891813343278465159),(1548,828762946549137542),(1549,828762948495360138),(1550,968376736503939206),(1551,1860036679789371414),(1552,1121514518809747640),(1553,103371643502711450154688534),(1554,102815545647238),(1555,6936818041062713122950),(1556,117659958689855),(1557,14832787611),(1558,37783211921949166332739613),(1559,10334953487),(1560,100067303096374),(1561,1612347497450889254),(1562,102264648876167),(1563,13208337187767973437478),(1564,1116991675178483832),(1565,579425459516229991292528443406),(1566,132504976212014),(1567,69521167655632812249342086),(1568,62127843434560),(1569,75264635363083714307678375),(1570,75264635363083714307678358),(1571,837770147146121351),(1572,11744919616),(1573,11744886848),(1574,100615649910926),(1575,104576031423285595711594522),(1576,1135024761962668118),(1577,13355924648408021327914),(1578,968374537145204799),(1579,1103500670391722134),(1580,70729835225347756234227850),(1581,846779546229465235),(1582,1666395640378908759),(1583,9298276004824792498293),(1584,1035926881885814886),(1585,465521978879489530049099808910),(1586,8412557571359201657000),(1587,1135039055613829232),(1588,13208413754460539248710),(1589,113643749955257346237980728),(1590,1540282755446235158),(1591,68915671629080378624761991),(1592,102816283967549),(1593,12618117932005862875158),(1594,76473708756678421285118124),(1595,202867680755762),(1596,101167351849095),(1597,7674777890850203615367),(1598,9298262511619103187123),(1599,229255959822386),(1600,76473708756678421285077169),(1601,264950604278852041718247383119),(1602,968375087236792467),(1603,69823878640316744065187990),(1604,1135044010865787060),(1605,1139513522210095258),(1606,38689094571379048176926734),(1607,309519165923780305769552125969),(1608,14831837208),(1609,14430101705),(1610,100615448510488),(1611,98967590600728),(1612,8412526040113959207050),(1613,927840490828922958),(1614,8486430115490425069607),(1615,102266259095598),(1616,32342603061380007271784527),(1617,136901546647657),(1618,126451018653786),(1619,102266795712559),(1620,1906744597028558015456429025345550),(1621,9150620988537844391975),(1622,1909594969065898043),(1623,14905496164052754554914),(1624,828762948495401098),(1625,16711983320),(1626,6774904233074746505169469876854798),(1627,136355549028417),(1628,842274297670393994),(1629,963829149901381707),(1630,1914089222441812010),(1631,10067492891),(1632,111225898279992691517825041),(1633,963817603619823671),(1634,517286689427102108695301729244003095109658),(1635,96718788228421268019683345),(1636,117659489140822),(1637,227057741840443),(1638,9335174030111306186969),(1639,108202661326189092844003375),(1640,1121515067961442473),(1641,4722789856972705759261),(1642,94904624722236330264117295),(1643,4722789854223926747162),(1644,1445688469694636058),(1645,9335174027911947329752),(1646,13872496542763753201720),(1647,4612194976866689835055),(1648,891425031574052344718489354278),(1649,963817603619758127),(1650,9298226469077651898522),(1651,38689094508322055384326161),(1652,124524082295753612439453713),(1653,623997044287575777866839122087),(1654,1666390692912054322),(1655,626472924366146514227314466984),(1656,13429788193594314154028),(1657,38689574294822351066873898),(1658,487304290122605574901487157182466651111458),(1659,100059920670736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521467,get4 s2521467 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521467 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269e4d389e50e61 0x1caa4f2c27b1311 0x1bd267cc73105a2 0x4c64c4cfb83ea) (w 0x24260a289089933 0x25da67ec307165d 0x1c2a628c2bd18a2 0x1c3a67fc72104de)) (q (w 0x774680c7ed00f2 0x1db416888e69a07 0x1e9414687ae9a0b 0xaf44344d078f52) (w 0x99c2c34d098eca 0x51460684009a17 0x205c0788756981b 0x120c23f85709a1b))) (q (q (w 0x4ec13382629a1f 0x2662688c1dd05ca 0x12dc2c349998416 0xb844558d08896f) (w 0x4c6328c8a9a27 0x3c00a8b709a2b 0x345e2ae858496e3 0x77a4d4c9a910c5)) (q (w 0x7d4543460d8c1a 0x16ec67d4d198b72 0x346e63e858499f7 0x126a68ec145186d) (w 0x13844104d1f861e 0x9bc61c4d21903e 0xb444974b4b9696 0x3c00a8646925f)))) (q (q (q (w 0x3d42e34d238026 0x34961c485a481eb 0x267618784711339 0x1922079c0f301e9) (w 0x51461940f58796 0x1f9c0c988628797 0x1f940c988609a4f 0x2dce5b987e49a53)) (q (w 0x2732532ca650a65 0x213c69149cd802a 0x34ae187885a9a47 0xc324e6c8391399) (w 0x1c645b84d2d84fa 0x34be1b98c7a96e3 0x34c640b80790e2d 0x1c5c69881f703b9))) (q (q (w 0xd44f74d33907e 0x21a269ac263083e 0x57c48f4d379442 0x4bc5224d3995d6) (w 0x34ee192841c948b 0x12944c3c891130d 0x26fc62b85649a7b 0xcc20a8a1c98af)) (q (w 0x7dc4528402882b 0x98c01a8958914b 0x29741138aba9a7f 0x218463383ea844f) (w 0x350e2708a3c9a83 0x2e5a6a2c9e1107d 0x104260ccc1902be 0x2bb469c8b25015a))))) (q (q (q (q (w 0x208a69cc0d70836 0x4426a3c72100f2 0xe243514d4980fe 0x315606b8c548d47) (w 0x32ba4eec1d113b9 0x21414a4caf822a 0xa5e0428296852b 0xa4a14cc0850531)) (q (w 0x21416c4293810a 0x1b5604286d485b3 0x100245cc0851171 0x11945ef440188ce) (w 0x2f7e2dd8cc088cf 0x22aa62dc0a718b5 0x16dc2c748ab8b76 0x1ab604286ac8b1f))) (q (q (w 0x8da142c2d10509 0x11fc25942378476 0x158e09985628967 0x2c12362c3ed0d89) (w 0x2142e94b05822e 0x242616b89088ba7 0x2a42660c2d71a31 0x2145264a918902)) (q (w 0x228e2dd88a2949b 0x32d2314c2d70c51 0xb3c5434cb588c6 0x2a5e0428a96950f) (w 0x32325f4c95d17d1 0x25746754c8d88ca 0x269604289a499d7 0x3012455c2d11155)))) (q (q (q (w 0x21466a4c0588ca 0x118e2318bf499ab 0x2a1a451c2d11145 0x16cc3ca4a878b72) (w 0x2fd616b8c0c8f2b 0x216a166c0d30599 0x200a606c8671a82 0x4a268cc2e9165e)) (q (w 0x35c5364d4181f2 0x352e1f8859e94db 0x34d26a6c13b04b5 0x132a5e5c25f1796) (w 0x125a265c9331336 0x353e23884d503ae 0x1c726a8c45110d9 0x354e0c98d2903ee))) (q (q (w 0x21e44b18d4f1121 0x353e270858f0d6e 0x353a6aac47108c5 0x14441b84d4f894a) (w 0x30543ec4d5792ea 0x1f6c22d87508fb3 0x261c510849e982b 0x356e1da84009ab3)) (q (w 0x1c8442e8d471046 0x31b663688029abb 0x357e417842b0e81 0x35863b080f11075) (w 0x223e2c78887111d 0x34da6b1c2230241 0x2458f4d379ab2 0x20b4215873e8013)))))) (q (q (q (q (q (w 0x125c0128654963f 0x100c4be8548804b 0x1b1636283e08cab 0x306c0ac807d1839) (w 0x31540d4822304c6 0x35c12f497d81ae 0x359628c88229ab3 0xf8219fc78d067d)) (q (w 0x2a6452e478d8862 0x1a603483909533 0x15342d284df111d 0x359e1118c84911f) (w 0x1a326b4c27b1109 0x1fc26b5c22301a2 0x1eca6b6c7ef165a 0x2baa6b7c7fb05a2))) (q (q (w 0x2c226b8c265015e 0x3452500c2231402 0x1fe26b9c2a9058e 0x68c68a4d7592ea) (w 0xab444f4d159ae6 0x227e15582a70316 0xaa41538223023d 0x3ec07c864a9ae7)) (q (w 0x3ec07c86469aef 0x35ee11182aa9af3 0x1fe43f88c4f0fd9 0x35f603e88be989f) (w 0x19326bfc0cd1251 0x339a6c0c0f901f6 0xf446764ce785a2 0x1fdc44d87f899db)))) (q (q (q (w 0x361628587ec9b07 0x331a5e6cbcd13dd 0x246c45f4cc784f2 0x224431d86ec9b0f) (w 0x362628387f88ddb 0x2b3a2ffc5ff1ae5 0x2bc5344d8b8242 0x2d4611c8b5094d3)) (q (w 0x98a6c6cbb50fd9 0x35c5e64d8f817a 0x2dde43c8b769b23 0x1fe43fb8ba10fa5) (w 0x364e2388c529743 0x36563f887f90fda 0x3d26a6c2671a99 0x10d456840f587aa))) (q (q (w 0x1a8c63d43d5973a 0x2924305846f11d6 0x15f451b8a02973b 0x2e5a51bc25f04ca) (w 0x16942be850118de 0xe7c51b829d0b46 0x20d45ce846d08d2 0x142c5058a1b088a)) (q (w 0x209c47e83d50a32 0x1444417875902c6 0x2c30e80830a4e 0x296230ec08d13e2) (w 0xf8452d83f10d0e 0x107465983211856 0x187406c84350836 0x2e521eac00d07aa))))) (q (q (q (q (w 0xf5400589f10106 0xbc5ca461d811a 0x187406c8435083a 0xf5600583d5011a) (w 0xfaa30ec88f0b45 0x2544599488f93a6 0x194c2bb4a0b8f6e 0x18fc43c8883092a)) (q (w 0x22241db83b90c76 0x16a425281ff0d7a 0xaec1dbc27b0b5a 0x23b400c8a1308e2) (w 0x1c5441483d51066 0x14444178163142e 0x27c428a808d13e2 0xaec4b888be8577))) (q (q (w 0x20ec232881c8ca7 0x3644f4851a91db 0x344f34b338576 0xa845e8800e93cf) (w 0x306c5fc84db043e 0x279c45f86531666 0x3641ea800d0016 0x27a435d4b338576)) (q (w 0x2cce15d80d91666 0x2e7641f84651041 0x294c6ab82ff07c1 0x277c2c7842109be) (w 0x18fc320888312c2 0x276413382a105ca 0x58c2898b9704ca 0x2e7445f865314da)))) (q (q (q (w 0x27a44f3877911da 0x2c2d685a91666 0xaec06c83d5001a 0x365e23287169667) (w 0x142c35d4d99941a 0x274c2328ba49b37 0xa144b689a093a7 0x25b62d487171086)) (q (w 0x20943ab8a0d156d 0xf1c23a896d08ca 0x16a44d683f714a6 0x11d610587790b5a) (w 0x191417282851b31 0x274c50585750dc6 0x14ec52984fb0842 0x11d417f83c107c2))) (q (q (w 0x60428680370642 0xa743728187030a 0x99426d8267043e 0x194c5368163172e) (w 0x27a44f38779117e 0x2c2d685a91b36 0xaec06c83d5001a 0x1e3456843d59666)) (q (w 0x3415d83d51536 0xf560d382aa8577 0x1af223ac4c1161d 0x16b42d484a504f6) (w 0x1b8e475846e8ca7 0x21b23c6c223159d 0x1c024b6c6530842 0xf41ac49a18a32))))))) (q (q (q (q (q (q (w 0x2b461e389f69537 0x2cce524860b0dc5 0x35a25d2c193052d 0x58c50a81f512da) (w 0x1d4497496d8a32 0xe3c1db82ad028e 0x4bc09687150aca 0x117407d8d1503ea)) (q (w 0x25b40b18527142a 0x23f41c985a90a32 0x20bc23888291436 0x285c4198a130a22) (w 0x7fc55b492f811a 0x238c3ac871502c6 0x209c2d68833125e 0x13ba497c08d1436))) (q (q (w 0x13be1cf843b08da 0x345427784751665 0x338c3ac8445106a 0x58c2938a1501f6) (w 0x209c47e82bb0a32 0x1fc288882f1436 0x2802222c92f011a 0x233c29380f91afe)) (q (w 0x2342228b930576 0xe9c05588be888b 0x268428c841f0d1a 0xaec48f80d70576) (w 0x2de223ac44501ae 0x4403f8c1d0a32 0xaec22280d708ea 0x9940f488be888b)))) (q (q (q (w 0x2f340578701015a 0x11144f880d713de 0x11d628584458576 0x11943ed44ef93e2) (w 0x1c045e6492f8fae 0xaec06b89ef0a1a 0x1116222847509de 0x11d642184651049)) (q (w 0x27c4277c5150889 0x140411b82c892db 0x4924d0c59f0b46 0x207c599c637031e) (w 0xed438b4ce39002 0x338c0ed4d7f88ca 0x154c6bf877d0f4a 0x3074298806f132e))) (q (q (w 0x274c50489a109be 0x343c2a684af095a 0x220c4b085750aee 0x18ec31f86411116) (w 0x145c28789d905ca 0x2e7415d85ad0b52 0x26b41bb842101ae 0x255413d86bb088a)) (q (w 0x25b452d877908de 0x338a4d0c4ef02c6 0x45c23289970aa6 0x15d42d681d91a66) (w 0x15dc25684af1a1e 0x1c4a699cb9d0b52 0x1d2c69c4d979b2e 0x34e606b841b0022))))) (q (q (q (q (w 0x22fc5ebcbd704c9 0x440578bd69b33 0x30ac1f783e1117e 0x111415d84690836) (w 0x26844b684ef01ae 0x1d5c232875a8577 0xaf44e9890089df 0x111428482ba92db)) (q (w 0x11124d0c46d0577 0x290c1f04bd78a12 0xaec28b850f1a72 0x111406b89a10836) (w 0xc944bf49a197ae 0x35c4d083bb1712 0x27c415d8445091a 0x105a15dc4450a2a))) (q (q (w 0xc961d0867907e2 0x10d421988530609 0x25fe18c88ea888b 0x17424c7c5a9131d) (w 0x2e6442f43db87b6 0x342448049a18ec2 0x24060b185ad18ce 0x58c3b088cd0fc1)) (q (w 0x16b44b68474919b 0x338c21f81da92db 0x265c2a98817103e 0x14c46998d7f022a) (w 0x168c26f8a63055a 0x12b42a689c70a2e 0x15d468788ed095e 0x220c4b089df0aee)))) (q (q (q (w 0x190444589630bca 0x222431d863d0c7e 0x25b456f8b9d03fe 0x10c421085ad0b52) (w 0x365c277877902c6 0xddc15d8927134e 0x2f7221fc6bb135a 0x10844b640018002)) (q (w 0xaec493895504e2 0x13bc0b18a270ef2 0x10fe35d843f0862 0x1384232c4651079) (w 0x207a2f2cb9d1a42 0x11a421f446588ca 0x58c15d8b3c887f 0x2e6621f846e95bf))) (q (q (w 0x13bc15e89d312ed 0x1b8c23a8b9908a2 0x249c35d877904de 0xaec2d6843f02c6) (w 0x2e662158734887f 0x28aa21fc43f13e1 0x2f5e15d85ad167a 0x1d8427084a5131d)) (q (w 0x25dc15e8d090ec6 0x125a4c7c5ad0a9e 0x18ec1db88790292 0x217c444849f08e2) (w 0x1f44432872310d2 0x324428a898f10aa 0xfec1c984510a16 0x215615d8163167a)))))) (q (q (q (q (q (w 0x282a5eec50b087d 0x2f7448088850a32 0x11bc21085151342 0x16b40b18b3d10aa) (w 0x219a42ac43f0576 0x58c4d386f30a16 0x210421f87670e42 0x218c43582bb0f9e)) (q (w 0x2ddc1d4485590aa 0x25ec142806f0c76 0x16a428c87b3028a 0x2822480c2bb0f9a) (w 0x216c23889010716 0x24060b188610e3e 0x154c31b81bf0249 0x1ebc25684af132e))) (q (q (w 0x1d84405878b0e36 0x15d44ef8d0f0aee 0xb9431e863f1106 0x6fe2d685a913b2) (w 0x1d0442c8d690f61 0x12a44ca41bf837e 0x125c05f84ad841a 0x11c45b781d90496)) (q (w 0x1c8442e8cab0002 0x214443187450ece 0x177c3e787971022 0x1ed444588ff10f2) (w 0xb9431d863f037e 0x2cf4480851913b2 0x14541bb81630a16 0x23ac3718421135a)))) (q (q (q (w 0x10fc15d85ad0b52 0x30c5b7400190aa 0x58c0ff83b70292 0x11ec2d4873d0e32) (w 0x213c23882bb0f8e 0x212c28a850b108e 0xfec1c9800110a6 0x116c4c74001887e)) (q (w 0x6fe3b28869107e 0xede2d482bd0b21 0x276c3918c2d0e09 0x144400045918b5a) (w 0x314441a4001887e 0x23f43ac88330dc6 0x114400085ad011a 0x11bc15d8163167a))) (q (q (w 0x1d644c481628bbf 0x177c21088331222 0x23415d882711f6 0x14444f948558002) (w 0xfd42d182c70a16 0x238c475843d05fe 0x23447e889710aa 0x177c000843f0576)) (q (w 0xfd60a289ca8003 0x10fe4f8843315c9 0x298c142887b07e9 0x16a4283850d08ca) (w 0x177e6cb82bb124e 0x11c45318513103d 0x21e44a98a67193a 0x2224329863b1afe))))) (q (q (q (q (w 0xc1c2ef8b9d03fe 0x365c21f88ed1582 0x10cc56f816312aa 0xbec15d89f10ef2) (w 0x4649843f8002 0x245403885bc90ab 0x1c5421684e312f6 0x200c3c088851146)) (q (w 0x133405f80c31052 0x284c4178a1503ea 0x23ec4198a171436 0x14640b18b3d10aa) (w 0x10fc28585150a22 0x419a82bb011a 0x30e0ff85be8003 0x194a21fc5910e41))) (q (q (w 0xc9c30044cd83fe 0x4c4140895c864f 0xc1c5604591826e 0x11c424a83ef0c03) (w 0x179457b88ed14ee 0x2bd4251847508ca 0x17422f2c6bb13e2 0x16542f2850f0a0e)) (q (w 0x18f42a688791226 0xaf451589770c76 0x16b42d4847515ce 0x13bc35d846908a2) (w 0x324415d892704da 0x42c61345e582c6 0xf1c10b8349125e 0x119428d89f707d6)))) (q (q (q (w 0x1bdc47689f10d76 0x365c5ce88890c76 0x324415d892704da 0xa94497465382c6) (w 0x7644e4820b0316 0x144c53181450496 0x18ec44588ff0ca6 0x177c5ce81ff1112)) (q (w 0x23b42c0854d0b36 0x2b9418383210696 0x117c22e88eb1582 0x249c4f8826d0bca) (w 0xaec2d686bb1b2e 0x177e648846902c6 0x22f2cbdf0e39 0x296c4f845df8bbe))) (q (q (w 0x142c2efc0010bbe 0x194c28a83da8ca7 0x11a42ef84370dc6 0x215615d80010b22) (w 0x125c03a809b0959 0x25ec0ec824b1206 0x23fc43c8471028a 0x18ec3d38a131116)) (q (w 0x7fc44485190a2a 0x144441786531436 0x200c414871504da 0xaec2d6885511f6) (w 0x23464885df02c6 0x8342548124895b 0x92c24b85c7031e 0x23fc43c80bf03b2)))))))) (q (q (q (q (q (q (q (w 0x1d403889031116 0x25ec0a284710c76 0x28545098a1b05ca 0x146428a850b13b2) (w 0x200c3c085ad0b52 0x23ec13687151052 0x285c41782bb011a 0x296c2ef8163011a)) (q (w 0x177c2888001095a 0x133205fc46b0003 0x4f2256c0010756 0x18dc4b4897b0d3e) (w 0x139c21788051a62 0x25b455b85730902 0x298c0f989d3076e 0x18fc48988830a1a))) (q (q (w 0x16a423a8bd70c7a 0x365c28e87790b5a 0x435d83d307ca 0x269c0b1895509de) (w 0x295a09ec2bb124e 0x4f428485351a96 0x41e083d3135a 0x222209ec6bb13e2)) (q (w 0x269c1dbc1ff11a6 0x41d58d9702c6 0xeda266c2bb124e 0x11d21dbc0010756) (w 0x2fc09e8b9d099a 0xe344e344cd88ca 0x1aec0008a43078a 0x133423280bf027a)))) (q (q (q (w 0x33c06a887c827b 0x13d453b44cd93e2 0xedc5ce83d30a12 0x365c35d84650002) (w 0x255421a816304da 0xaec49389f1027a 0x2e4452085a689cf 0x415d83d30aba)) (q (w 0x21f43a5841a8bbf 0x18fe4f88435099a 0x1df410c820d1325 0x1d403c824d1002) (w 0x89420d889f017a 0x4402180fb07c2 0x169453182c90c7e 0x11fc52185e90a2e))) (q (q (w 0x14c4272863b11fe 0x1194444864112c2 0x30041408169025a 0x128c2c383c5071a) (w 0xeac6cb81ff0d7a 0x25540b1826d0002 0x11d42ef8b9d124e 0x16a42d686bb09ce)) (q (w 0x2fc09e89f1086a 0x2b4453b40758576 0x16042a6807511da 0x1af431d84a30dee) (w 0x177c5ce81ff1112 0x58c13684e708ea 0x4f421a89551b2e 0x41d585ad0b52))))) (q (q (q (q (w 0x249c35d846513e2 0x27c203ac0bf0576 0x1d60008075150a 0x219a09ec4ad10b1) (w 0x403a83bf037e 0xedc4c78862837f 0x10fc0ff86bd093e 0x16b42d48b3d037e)) (q (w 0x1d41df83ab0576 0x4f4431443f8002 0x7fc35e849f076e 0x41d585ad0b52) (w 0x1c1209ec2bb167a 0x4f438b872308b6 0xaec59e81bf087e 0x1bca09ec0750a2a))) (q (q (w 0x1cb43818743134e 0x1c943a387390e82 0x403a83bf0576 0x4f60b1813d02c6) (w 0x1d843f080f11199 0xeec19241bf9076 0x2fc09e8075077e 0x1cf205fc00108da)) (q (w 0x2e244278719095a 0xefc05f860b10a6 0x2fe0b180750002 0x1af428a84a51425) (w 0x9bc1d585ad0b52 0x1c540ff82bb11f6 0x41df8a1b011a 0x2fc419816300ea)))) (q (q (q (w 0x145403a40bf811a 0xfc41d08416827b 0xefc1de813d0ba2 0x2fc21a8cb30c16) (w 0x58a09ec00100ea 0x286c4178827191e 0x1d640008715077e 0xc9609e808d00ea)) (q (w 0xc9441a88eb140d 0xef405f813d11fa 0x23403a83bb077e 0xd1c20b40758002) (w 0x2fe15e80c2811b 0x1332061c84f0609 0xe3420d89750356 0x1d418283e1070e))) (q (q (w 0x44f88a850d76 0xc960418110827b 0x1d20dfc145037d 0x6fc531438d8a22) (w 0x92c03a85130a1e 0xacc170863b11fe 0x85c2d4816309de 0x16b415d8927125e)) (q (w 0xaec493816304da 0x290c603813c82c7 0x1d4283850f150a 0x58c000846d13e2) (w 0x24ac496400192aa 0xe340004075934a 0x1eea09ec8910003 0x16c44344163934e)))))) (q (q (q (q (q (w 0x301442141bf8b6e 0xdba15dc865104a 0x351441e438d8712 0x244c49982bb0896) (w 0xac20e42bb8002 0x16cc43343a1805e 0x21457d43b78b62 0x119603c8ca8887f)) (q (w 0x174a23ac0d516d1 0x514306449f86c2 0x12fc58744ad8002 0x139e0008aae899b) (w 0x3012277ccb30ba1 0x1fea2d4c9e111c2 0x5a2d6c5b30b6a 0xd8451645d180f2))) (q (q (w 0x18362528bde8bbf 0x18fe3f685b91045 0x26a407882b3093d 0xa242dc876710c6) (w 0x124c0ef449f8002 0x64c1b0839d09b2 0x1fe430886611382 0x2c5c03c86810cfa)) (q (w 0x127c3fb87530e1e 0x41448c9f010a 0x21042dc87f08927 0x250465b87fa8c83) (w 0x1aee06c8a388ca7 0xb9235ec8af0ff5 0x16e43ff46f3967a 0x20923bcc93910d6)))) (q (q (q (w 0xb445f546338c66 0xd8403c839c90ab 0x43f687f90e1e 0x210c2da87f090f7) (w 0x2fe1da80be90fb 0x1c3c1b083b508c9 0x44ee87f90ff6 0x221646c885488cb)) (q (w 0x222638d81450e15 0x106c20e83c71445 0x22144f0488b8002 0x16b420387fe910b) (w 0xfbc1f98a56880f 0x216c0a287cc87df 0x19fc55f887a8b5b 0x93c31186250cc2))) (q (q (w 0x51403c888b017a 0x1fe43fb870f06c2 0x2f439446258002 0xd840f9888b03ba) (w 0x218c65587211a8e 0x18964d386250b72 0x1ca642d8b8f0e3d 0x1122448c001128d)) (q (w 0x225e000836113a2 0xfbe52b83ef1811 0x1132204c0010811 0x4225444d8002) (w 0x112600084488897 0x103a206c0010819 0x4205440f8002 0x113e000844e8817))))) (q (q (q (q (w 0xe6a1ccc0010731 0x41cb439b8002 0xe76000839c872f 0x175a44fc0011299) (w 0x451045d78002 0x22be0008a4e9147 0x224a466c00114a1 0x42f648938002)) (q (w 0x1bee00086fa8bdb 0x22b2469c0011475 0x42d748ad8002 0x23660008a308b5f) (w 0x2b22470c0011499 0x453d48e38002 0x23ee0008cca91db 0x1afa026c0010099))) (q (q (w 0x423046bf8002 0x23f60008a5488c3 0x2c7230cc0010c31 0x458b49018002) (w 0x244600089649207 0x2c1a44dc0011135 0x466949278002 0x2276000889c9257)) (q (w 0x28f2497c0011951 0x464f49398002 0x1be600086f89283 0x174a342c0010d09) (w 0x454345d38002 0x181e0008606928f 0x33124a6c0011959 0x42e449558002)))) (q (q (q (w 0x1e5600087948b93 0x1bd24b2c00119bd 0x467946f58002 0x25b60008b8692d3) (w 0x2fd2484c0011211 0x454b49778002 0x26260008cc092f7 0x335a4c7c00119f5)) (q (w 0x46a749938002 0x26860008d36932f 0x350a4d3c0011a79 0x445249cb8002) (w 0x27460008c22914b 0x31b24c3c001130d 0x426549d38002 0x276e0008ce68997))) (q (q (w 0x313a4efc0011b05 0x445349e18002 0x600086ec914f 0x14ea376c67f1159) (w 0x27c61e98bff199a 0x18a6063826d0c51 0x1fba4f9c6730819 0x1fda4fbc8350b6a)) (q (w 0x1fd2505c85f0b6a 0x1032509c8570b6a 0x16ac06381451216 0x209403c87229217) (w 0x1fb250acd010b6a 0x14ea50bc8250b6a 0x16d4432436b86d6 0x28861998a9a9437))))))) (q (q (q (q (q (q (w 0xd62511c0d701a6 0x19d2518c02f004e 0x32d44174a398cd2 0x10044134a3b86c2) (w 0x2c342374a3d9076 0x14c40de84b29483 0xac4f34a4d8a66 0x8fe11f828093cf)) (q (w 0x24ba527c5170099 0x1612528c3610326 0x12822b0c27d0ac2 0x287625d8b11143a) (w 0x255a52ac2211909 0x12f4550495781a2 0x1a2531c5870b0a 0x2e2c262406989fe))) (q (q (w 0x29ee0b681d889ff 0x2a1e006870113dd 0x12c254bc1770965 0x184468844b194f6) (w 0x3ec5a14a7b8c8a 0x2a8648988d29537 0x263a557c6450bd9 0x64c470498f85a2)) (q (w 0x2afe15e8854956f 0x1dc3a980ed0dfd 0x2784022870f0766 0x24cc233839d11c6) (w 0x2cd4338866d0cc2 0x1fac3bb87f3081e 0xc3c26483610726 0x198443d82d88dff)))) (q (q (q (w 0x31c214867d122a 0x3ac39889e116aa 0x2f43f587f30222 0x1cc4070808e85b3) (w 0x404210846f0756 0x24cc33789e10812 0x199432e865f0bb6 0x115416c806f073a)) (q (w 0x1d4c228839308b2 0x1bfc18784c906c2 0x10943984ac98e1e 0x102438783af05b2) (w 0x291c33d806f0cde 0x1bfc56484491322 0xc3c1c984c906c2 0x2644044839685b3))) (q (q (w 0x30406f89c50206 0x179c330866f081e 0x112c340867d0cf6 0x24a044c429084a) (w 0xe5c68086650bb6 0x141c1d587a113ba 0x3844e2846f0a26 0x1ddc3f980c1018a)) (q (w 0x10a421284210726 0x1bfe43683968207 0xe6c03c85130f41 0x103c338866110da) (w 0x21b621084510206 0x1952564c20b08c5 0x1c3c3f687fb13ba 0x144428384a30a9a))))) (q (q (q (q (w 0x10ac3fe85870b0a 0x82c39885ab0842 0x2a6c28987a104aa 0x35c3f787f107a2) (w 0x195606680d311ce 0x1fb43fd890f0fed 0x1c3c28885070a1e 0x1e8406b87ef017a)) (q (w 0x1a3232ac6550a26 0x22414646dd8dba 0xf44225867b0cde 0x1ddc3f987f71b1a) (w 0x24da487c7ef0fda 0x1282044c3d10112 0x2c44239804106ae 0x145c20240418a1e))) (q (q (w 0x10ac3fe804106af 0x1041434ad18842 0x9945308185043e 0x281406387bb1832) (w 0x224183803715a2 0x1ddc3f9890f02ba 0x2143e987ed0032 0x2c086810b01d6)) (q (w 0x1fc43f783d1001a 0x1fea020c70f0e62 0xb62044c7f71ab6 0x236c227415d87a2) (w 0x116c2df4a058a96 0x564111811c8b7f 0x1fe2530c26304be 0x2b4649e87f105b2)))) (q (q (q (w 0x1fb41e882d91891 0x2bde44c8a6695bf 0x2b7a57dcb6703d5 0x1fc420287f70a32) (w 0x2c3622d8752960f 0x3342028517160d 0x10f621e8a5e960f 0x1fc43fc815d1895)) (q (w 0x2c5e20285190fda 0x2c5c5a68ad3167d 0x2143e984050216 0x19545684b17960e) (w 0x2b4604287d3162e 0x2c7633689330891 0x11646398a65081d 0x19bc35b816908aa))) (q (q (w 0x197c4988d150ea6 0x2df444b83990ffe 0x14243fd89dd076a 0x1fc43fb836107a2) (w 0x246c3d08ad10e1e 0x16ac3fa806f00fa 0x1cc458388e7017a 0x34c5d786550ff2)) (q (w 0x299604287d3162e 0x340459fc3b50731 0x31cc33886610e1e 0xd845a1ca1d0ffa) (w 0x14543d087fb0fda 0x1cc405e85170a12 0x96432a84730ff2 0x2ebc1fd87f10556)))))) (q (q (q (q (q (w 0x2143e98b1701a6 0x292443f8a40969b 0x1084215850b0ffa 0x11c40ae84630fda) (w 0x1fc41658b4d0fee 0x19543fc8731017a 0x87c12a820b0552 0x2c5c0698baf0556)) (q (w 0x2d3609680850fa6 0x27ec32dc65b0731 0x1c3c4ee8d01076a 0x14245b7c7fb0fda) (w 0x1ffc32a87f916ef 0x34545b381eb0f42 0x72c02f835b04b2 0xaac3fa8b4d18ca))) (q (q (w 0x1f4c5d78a650552 0x2c5c06988e7010a 0x75c24d4b7d960e 0x197c35289fd09b2) (w 0x11c4680839d0cba 0x1fb45be87f71b1a 0x1e8432a87f907f6 0x96468a8b6703d6)) (q (w 0x31940e5805f06b6 0xaa415587f5169a 0x2143e98baf14ca 0x2c1c58b80d311ce) (w 0xf4458685d683af 0x142c3fd87f109c2 0x72c02f835b03ae 0x2d3468a8c650ffe)))) (q (q (q (w 0xaac15482ad14ca 0x239c5d785ab0fea 0x19543fc8b0701a6 0x17e04287d3162e) (w 0x1ba42a589990b29 0x2c34353896312d6 0x1f4c2d584e109aa 0x153450f41cb810a)) (q (w 0x2cb42a287fd0842 0x2f4337896b18e6 0x72c3ff8d150e62 0x1fdc23887f107a2) (w 0x62c28587fb0a2a 0x239c32a87f900be 0x34c5d787f5160e 0x75e04287d3162e))) (q (q (w 0x152c2a2822b0c25 0xc5432445d7810a 0x2cb420784250852 0xf442eb86cb0ce6) (w 0x184c07687528c27 0x1fcc35f835f0896 0x90c05e87eb0eee 0x34540b480430e62)) (q (w 0x1fc41e881cb0ffe 0x1354272867b0fea 0x239c23881d70d4e 0x1fdc58380d3175e) (w 0x1fec02f818b0a2a 0x2c5c32a87f90a16 0x23a21afc0850fa6 0x28c59682130852))))) (q (q (q (q (w 0x1b2c05984550ce6 0x15342a287530d9a 0x114422186130b3e 0x13941af84d909c6) (w 0x75c35384d509be 0x72c3ff8d1502d2 0x1fdc23887f107a2 0x1fd428585150ff6)) (q (w 0x2f43f587770fe6 0x19543fc87310486 0x239c02f818b0086 0x2c5c0698baf160e) (w 0x2d0a0e5c0850fa6 0x1e8439880bd02ae 0x1fc41b08473034e 0x1f4c32a87f907f6))) (q (q (w 0x1fdc28487fb010a 0x34c473805f15a2 0x72c3f68b07162e 0x2c3415684e683af) (w 0x345463287ff054e 0xf4428487fb03ae 0x1fd456887f10fee 0x68c32a87f90b56)) (q (w 0x2ebc58388e700be 0x2143e98b1701a6 0x97a02fc1cb0fda 0xcf432441cb84fe) (w 0x31cc0478bf3018a 0x3b422c84550856 0x1d4c39880ef0202 0x24cc3378449089e)))) (q (q (q (w 0x199432e865f0bb6 0x1fac3bb87f30732 0x1922047c7f107a2 0x115407780ed018a) (w 0x19bc224844f165a 0xf4432e865f1266 0xcf628487f683af 0x1fec2378421116e)) (q (w 0x1fc404783ab076a 0x1fe41da86d8811f 0xa321afc7f106c2 0x1fda221c401121a) (w 0x1cc421584430a1e 0x1fc41b087f90fe2 0x1fda047c08f06be 0xe4c1afc7f115be))) (q (q (w 0x23c68087a10a2e 0xa0a047c3930e1e 0xb1c162829d14fe 0x10ac4cb87ff0c3a) (w 0x16ac5d7873113ba 0x14443fc87a100be 0x14543fb80850fa6 0x142c3fd8519080a)) (q (w 0x1b72309c08f0fda 0x184c088891b0446 0x17c04287d30a2a 0x23c3f68519080a) (w 0xfec1c98040811f 0x24a428b835e8083 0x145c28c835e8c27 0x15144db87fe8c3b))))))))) (q (q (q (q (q (q (q (q (w 0x19ec4e0896b145a 0xd6c1c5844f0cfa 0x168c58687fe8cab 0xc1c2be829d126e) (w 0x280c1d4826304ca 0xeec23784210caa 0x2ebc07587f107a2 0x14443fc805f0222)) (q (w 0x187420280850fa6 0x142c3fd808f0ffa 0x27ec26586b88cab 0x13bc3ff854d161a) (w 0xeac30583bd1492 0x11c432a839f08de 0x142c3fc87fb13ba 0xf442d587f50a22))) (q (q (w 0x18743fb87a10fe2 0x110a265c08f0ffa 0x21b43fd8655876a 0x243c16c87f91b12) (w 0x132c3f68d011b1a 0x1cc43a980190e1e 0x1f4c08880eb175e 0xf4402f83fb010a)) (q (w 0x1fdc30e87a10fe2 0x15467289748997 0x1f4c5d788e700ae 0x40c20746a7810a) (w 0xed432f84430cde 0x1fec38787311ab6 0x2ed416c87f90a0e 0x1bc36e82231236)))) (q (q (q (w 0x2143e987f70996 0x1fc41e8805f07f6 0x14ca081c61d080a 0x128c3fd83b50cb6) (w 0x142438789dd06c2 0xb4017891b0942 0x132e03785ab001a 0x1ffa35cc1571439)) (q (w 0x21c35c8d1516ee 0xfec3fa839306c2 0x143c3fc84cb175e 0x1f4c3f887a1080a) (w 0x2ec05844cb810a 0x132c5d940b187ba 0x1ff4081850f08e6 0x1fea047c61d011e))) (q (q (w 0x19f42848661167e 0x1fb468089e106c2 0x44407585150e1e 0x40c28787f9011e) (w 0x17c1e8861d0f42 0x5f45cd408f8fe2 0xa9c12f81c30476 0x2ee04287d30556)) (q (w 0x1fdc4f5815d0fd9 0x68c3fc8c1911ce 0x1fc404287d3034a 0x35cc02a81108207) (w 0x1fd414d810318de 0x94c04287d30446 0x35d2081c05f0176 0x15c16582d90b3a))))) (q (q (q (q (w 0x1fdc47381111236 0x23c096815702aa 0xaa43f8805f07a2 0x2ae216cc0850fa6) (w 0x1fec4ee87f9076a 0x1c3c3d086a70ffa 0x246c0168a41098e 0x444234846b173e)) (q (w 0xb1c0e387ff15ce 0xaa416c8c65039a 0x87c11182530206 0x2143e987f50176) (w 0x2ee02f808f08a2 0x11cc0ae84cb0fed 0xf6a081c7f10ff2 0x11a4081850f0a0e))) (q (q (w 0x319414382c715ce 0x8d404287d30fea 0x225c3fc415d811e 0x1fec19983b50a1e) (w 0x11ac518853b06b2 0x11a42ce870f11d6 0x6040c381850596 0xfec3fa815d025a)) (q (w 0x1fc41e8808f08a2 0x5761c9806f046a 0x10ac3fd86550fed 0x48c3fe85070942) (w 0x4b413f81871512 0x40a091c05500de 0x48c64c8287034a 0x154473802f0e1e)))) (q (q (q (w 0x2e7c48d815d0552 0x2c243f887f50222 0x99411a80850fa6 0x17c05d82630e62) (w 0x40e1b089908177 0x2ec202805f0c25 0x23c228804080bf 0x1f4c02f8753175e)) (q (w 0x14443514041810a 0x142c1ed40bb8752 0x2cbc475842b0ffa 0x1cc405d8307063a) (w 0x246c234846b0a2a 0x19ec33780410fda 0x3e45d783d10896 0x23c228805f01d6))) (q (q (w 0x2143e987f50fe2 0x17e53682628083 0x3e40d48519080a 0x2ebc3f6808f81aa) (w 0x1043f780850fa6 0x6dc1158b048247 0x354236841c82bb 0x1fbc04287d3175e)) (q (w 0x1e6433d42d98082 0x145c28989e10fee 0x143421083c70ff6 0x1ff40b1841d083e) (w 0xe4c07585ab14b6 0x1fbc5d780d50246 0xb6404287d30082 0x30ac20c42d9880a)))))) (q (q (q (q (q (w 0x3e402f433388d2 0xccc16c405f81aa 0x6a45d7805f01aa 0x2143e980410fde) (w 0x19ec1238bfc85b3 0x1fc407589e11772 0x91e3fc84710726 0xed4533869108cd)) (q (w 0x29dc3fe8bab0667 0x1c3c2388247078e 0xc8418387bb0726 0x144c3fc83290fee) (w 0x2ebc02f840505b2 0x1fc402087ef0352 0x48e09180850fa6 0x11a44d6846d00d1))) (q (q (w 0x1e841b08b6f1116 0x2c34643805700de 0x2f340ab8d150ffe 0x31e404380d704c6) (w 0x359c6c3839312fa 0x48c3fa88bf0352 0x1f4c02087ef0fe2 0x1a9c3fc4069810a)) (q (w 0x2f340ab8d1500d2 0x35c1318c550fea 0xe4c4be8c79010e 0x22fc0d48d671b0e) (w 0x1f4c02087ef0246 0x33c4734069810a 0x1043f7824781aa 0xf6e0f382aa85b3)))) (q (q (q (w 0x2143e984050246 0x1066091811100d2 0x48c20c83d505b1 0x2143e98069080a) (w 0x24a428b89ec85b3 0x1043f781230222 0x59220cc069080a 0x5965b28b67025a)) (q (w 0x106423acb6d08e9 0x1f4c02087ef0246 0xb640348405010a 0x234423a81108833) (w 0x101416c8419015e 0x1043f7812300d2 0x2242020c0850fa6 0x36543fb406987a2))) (q (q (w 0xb661e8844e8247 0x10662938b030f05 0x101a23ac4711551 0x285445b44c78a16) (w 0x217c432887d06c2 0x14342848507009a 0x27dc21084070b56 0x131c50b8779086a)) (q (w 0x16762da8b0c8997 0x3612309c507080d 0x14246c6461d86c2 0x16d421084090a16) (w 0x10d44fb83d10996 0x112232ac779080e 0x195433689330c3a 0x132c2da87f90b3a))))) (q (q (q (q (w 0x10d44fb83d10c26 0x1772265c779080e 0xd0453a869b02e2 0x132c43e459d8936) (w 0x184e1c483708997 0x1fe230ecc03081d 0x77402646559436 0x103c07586308d37)) (q (w 0x197c499866f0896 0x2a7c23346318cba 0x153443e83ab07a2 0x284c57a858108de) (w 0x131c50b830f0996 0x1424505847113ee 0x1de420385070caa 0x1144641887c8d47))) (q (q (w 0x1a8c251853708de 0x141c505865508e2 0x27dc2638a170a12 0x11ba263c4cb080e) (w 0x295c1f78bff09ea 0x223227ac50b0a12 0x27c115831316f6 0xa440258481036e)) (q (w 0x152c24a8871092e 0x113c62984d30a8a 0x24cc352899b13fa 0xd84238865d0cbe) (w 0x131c57c84f48a6f 0x101c50987790996 0x11bc4bf8ac0880f 0x142c3298cb30c16)))) (q (q (q (w 0x145452444c7880e 0x142c265c653080e 0x194a263c435098e 0x131e26386558a16) (w 0x1a8e3f385b90fa5 0x1a9e28c850b0409 0x1ae643f85bb0185 0x8ec50f81c31931)) (q (w 0x117450346d98b0a 0xef41dd86b90606 0x19542858393080e 0x20c41e8883e8ef3) (w 0x2ad23cccbb10b76 0x126c53a840f0042 0x1b2c1b388990ce6 0x11c42a286bf0d92))) (q (q (w 0x213441f886110b6 0x864188793101e 0x1bc28f84ab0751 0x22644e081db09aa) (w 0x16ac36686c90c22 0x161411d8c988957 0x153450c88cb071e 0x1afc1ad84ab0a8a)) (q (w 0x1fdc3f888eb08e2 0x62c20387f90ff6 0x134659846f08a2 0x348a436c5ab0a32) (w 0x232c1c785850476 0xc1c010487d9432 0x112c03780ed0752 0x1b2c308867f03b6))))))) (q (q (q (q (q (q (w 0x21f42a685450d9a 0xcd423886bf06b6 0x20fc430876510b6 0x1e6443685bb0186) (w 0x1174228818b0ad2 0x134203846f08be 0x1344ee85ab0a32 0x1de428585ab0a32)) (q (w 0x8628a84c70caa 0x1d943f282b30ba5 0x1f9235fc5bb107e 0x1afc41f876501e2) (w 0x9b43a146bf8b76 0x8628880208ef3 0x13c02983fd0751 0x73c0d785150016))) (q (q (w 0x161452085870b2e 0x1b2027c46f08be 0x16142cb81cf00a2 0x81402782c70552) (w 0x11bc22f8021098e 0x146420386550a16 0x16ec5cd404f8a22 0x236c48141af9a46)) (q (w 0x3344475486d96fe 0x195402781af0262 0xc34285846f080e 0x1f92027c4070caa) (w 0x1bc15980bb0552 0x23bc31d81dd05ba 0x514127862311fe 0x216c28c804d13b2)))) (q (q (q (w 0x31c2c084b90696 0x8ec13e87430f9a 0x8432a85ab0abe 0x131c418804f04ce) (w 0x1d9422e845f0186 0x142c203846f0b76 0x13431389aa8c47 0x1e6420785190cea)) (q (w 0xc1c18d885b10fb 0x1f343a18359018e 0x348c13f8185030e 0x16ec41880c30c46) (w 0x117432a84c70b56 0x101c285846f08be 0x1fda311c04f04ce 0x31c183831b10fa))) (q (q (w 0x6140c3873106b2 0x1fbc02782670b56 0x1fd420388eb098e 0xe3a18dc50b08de) (w 0x6bc2af823b0a22 0x13c32a87bb0636 0xc6e2858623080e 0xc6c13e827f1735)) (q (w 0xc6e02786550c46 0x1f4c5d086a91205 0xaa448d80ba8c47 0x137c3cc862316b2) (w 0xd2c28c804d0b42 0xe4c2d585810972 0x11bc3a987f108a2 0x1b0a311c4070a22))))) (q (q (q (q (w 0x14c02884ab0552 0x73c238806d0a8a 0x1a9c47a87f710de 0x165c28a85190f32) (w 0x131c1c986230a9a 0x23ac3fd845f0042 0x14443fc831b026a 0x1954203850b08de)) (q (w 0x174c0378b8080a7 0x21bc07881930d5a 0x14643e9834b11ea 0xab42cd82c70b02) (w 0xe4c28887f900a6 0x1fc43fd84510caa 0x4d420388eb0ea6 0x14e285846f0636))) (q (q (w 0xacc10582a50fc9 0x25ac16e854b055a 0x16ac340867b0c8a 0xb1c15445d38b76) (w 0x240c07587e50c47 0x1e6423885d30896 0x1144263851913b2 0x14444308765107e)) (q (w 0x12e442d85bb080e 0x99c01086550b02 0x16ec061831b009e 0x11bc22e845f00a6) (w 0x240a32ac50b080e 0x345423887e50ba6 0x1b4430885b00a2 0x27640e785110a2a)))) (q (q (q (w 0x1e641408519040a 0x1d9432a85970b36 0x4d402985bb107e 0x99c18d8133025a) (w 0x11bc228845f009e 0x142c01084c7080e 0xeec26586b88043 0x142c1c98021077a)) (q (w 0x13e10b87e48043 0x1fe2029c43b0ca5 0x2e6a18dc8630b72 0x14a265cc390b72) (w 0x1ae22e9c0210a16 0xc1232ac3930776 0x30e06185bb0fea 0x5140638a390815))) (q (q (w 0x8ec0d7827f0f76 0x8ee32985ab04ce 0x31c24b89450815 0x2f456446a9828a) (w 0x1aa43dd826304ba 0x8ec5f285830946 0x194c2d1859f0a02 0xf443fb840708be)) (q (w 0x246c03f878c8477 0xc1c3dd83a9021a 0x2cb459787d3018e 0x1b2c25586730326) (w 0x11c411d854d0a8a 0x23d43fc886f07a2 0xe4c28887f70a32 0x30c20386550842)))))) (q (q (q (q (q (w 0x131c3f785d30872 0x842dd87310fe2 0x8ee28a850b0ca6 0x18bc1d4867319f9) (w 0xacc356829700de 0x1f94694876501e2 0x28dc3e644ab90c2 0x126c2a581450416)) (q (w 0x19c433688991336 0xc1c07e8b2f0066 0x20c41e8885b0842 0x1f3406384628a03) (w 0x362c383878d0416 0xea4041810d00fe 0x13423884ab0a02 0x216c28c8a0d10c2))) (q (q (w 0x20fc3a185150a22 0x117c11d87fb1062 0x194c21c86550186 0xe4c20385ab0a16) (w 0x174c0108421098e 0x9cc0c78a908477 0x270416e84d904ee 0x151436686c90c8a)) (q (w 0x21841e884710d8e 0x1e4c41f874310b6 0x12ae2d585bb1062 0x125c596813b1b1d) (w 0x1aa444c86730f76 0x151428f86c90d96 0x1fe41e884710d8e 0x1fec3f887310fee)))) (q (q (q (w 0x15f415684ab0fde 0xe242cf85a50a9a 0x10e406183770716 0x1444026865313ba) (w 0x16242d585190a16 0x8421084c7080e 0x8611d835b0ba6 0x8ee24a851f09a5)) (q (w 0x3c43b385b90ea5 0x1f942dd87d28713 0x1d942dd87528717 0x1fc42dd883e8957) (w 0x8628a8020898f 0x14063a185bb0e61 0x147e3f785bb1061 0x1fba2e9c3d1098d))) (q (q (w 0x19fc602462f927e 0x1aa61eb844e8cab 0xc6a356c50d0099 0xe7c31f46b9873e) (w 0xe7c42e46c78042 0x1eea43ec7f70b72 0x21f243fc731018e 0x282426f8a930a12)) (q (w 0x18bc35c86c70842 0xc0c28386410862 0x10e420383f305fe 0x58e59e816285ff) (w 0x24cc50484510891 0x2a4c1e8866d09be 0x18bc3208361051a 0x108420389ad10fa))))) (q (q (q (q (w 0xfce18d80210c7e 0x4dc09881350995 0x1b1e22f89068d73 0x21f63e785b90f75) (w 0x1b1c283850907e5 0xe7c1f9c4070d72 0x112449a828c91a3 0x11441b083d1108e)) (q (w 0x20ac42588390a12 0x101c468881b120a 0xfcc21a84210042 0x23a613682dc91a3) (w 0x23d63fb873f0f92 0x36243a088e90f95 0x82c54c88f508e2 0x19144cd85450a92))) (q (q (w 0x7b42d586750cda 0x31c13187be91d3 0x2f464d873502f6 0x31c13187c891eb) (w 0xa34630873f02f6 0x23a459680bd11ea 0x23a6286802107a2 0x9b40a288f105b9)) (q (w 0x6dc54848f18b56 0xb740ed84d304e6 0x1b2432286111382 0x2a6410585470d9a) (w 0x11c403c88f10f82 0x20bc3c0836102d2 0x1cdc41687ef0e2a 0x162447488150832)))) (q (q (q (w 0x13428e8021080e 0x10660f685ab0a1a 0x27442388c7f0cd9 0x2f440b8827107a) (w 0x82c372817b04c6 0x23a60e383011532 0x3400880ab0dbd 0x1f0a478c02115a6)) (q (w 0x13439c8d311216 0x106447481ed0b56 0x27c41bb82ad038e 0x15342be83010af2) (w 0x270c2d2850d15d2 0x101c28484fb08be 0xbfc1f9843511a2 0x23a618780210842))) (q (q (w 0x209c4748021102d 0x15f415681c70832 0x10841bb85090a9a 0x1694574857913e2) (w 0x117c18084fb1386 0xfcc21a840711a2 0x71c20c883b05fe 0x15e42be82ad13e2)) (q (w 0x2ba44e185a50a9a 0xddc284845f09f6 0x108420388d10602 0x141c1f9843505fe) (w 0x21742dc87f685ff 0x53c0b481ae87e7 0x171c15485fb058e 0x7740ed81150316)))))))) (q (q (q (q (q (q (w 0x3ac077811100de 0x1c3a0a7c4070b56 0xb743f98777020e 0x4140d780dd02d2) (w 0x14042d582ad058e 0x10e4061845f1606 0x101c17f80530ca6 0x135c4c2854881bb)) (q (w 0x16942d184df0a9a 0x117c581814f01ba 0x101c02984390186 0x179c308864513ba) (w 0x25ac33e89c10d02 0x2cb406380c1017a 0xf44224867b0cde 0x10d428f85010842))) (q (q (w 0x119206ec2ff0ca6 0x3741c581930d7e 0x19bc5638d19051a 0x112433e867b0cc2) (w 0x10842d584ab07a2 0x132432984350a3e 0x216a06ec2ff06c2 0x145c6c6414f8a2e)) (q (w 0x2cbc146814f0b76 0xf44224867b0cde 0x10d428f84210042 0x37402682ff0ca6) (w 0x216a06ec3610b56 0x1a0c6c6814f8b76 0x147c210802117e6 0xd8417f8653086a)))) (q (q (q (w 0x7404f888c8833 0x118c26c8291036e 0xc3c549849b008a 0x203c42d846108e2) (w 0x19c44e088990cc2 0x19b4499844f1336 0x27e1b083d10816 0x16ec2928a930fed)) (q (w 0x198428b8419013e 0x1084010840b0ce2 0x10d428f83d103a2 0x1fda20cc2ff0ca6) (w 0x1bc65f414f829e 0x53a292c8b71186 0x106405e85250a2e 0x194c21a851f0842))) (q (q (w 0x113a20cc36105fe 0xc2449981d701ee 0xe645f985e30cba 0x64c0ca83b50b86) (w 0x1fec2328d010e1e 0x843f987770fd6 0xd8426483770842 0xf442d58419009a)) (q (w 0x10d428f80c50182 0x10e402980c30a02 0x321a07bc2ff0ca6 0xaac1638c6504fe) (w 0x15fc25041d78552 0x2d540af8c19060e 0x3ac6bc80f901f6 0x10840c58d2903ae))))) (q (q (q (q (w 0x113a0ebc47307a2 0x182449984ab10ee 0x16ac49781db0766 0x14c06189dd06ee) (w 0x1e417f86530872 0x21343e6871f03ae 0x3dc2dd8793101e 0x2f406080c5018e)) (q (w 0x10e406183010a02 0xd84264840700a6 0x16ac20c804d01ba 0x194c21a851f07a2) (w 0x2bcc07340f785fe 0x6bc2a680ff0976 0x82c16385490956 0x178428082ab0552))) (q (q (w 0x102c336899b0cea 0x3ac21084350a3e 0x10e4061845f1606 0x101c17f80530ca6) (w 0x3740c581930716 0x113c2d58419009a 0x3dc205866d1266 0x10d428f83d10842)) (q (w 0x3761b082ff0ca6 0xbfc2d585bb08c9 0x27744d1871e81ff 0x19d430880dd01fe) (w 0x10841e880f70816 0xbfc32984350a3e 0x16ac20c804d0992 0x8468088b681bb)))) (q (q (q (w 0x194c21a851f0842 0x16ac20c804d06c2 0x3de17f80dd029e 0x16ec38f8079116d) (w 0x13406e814f01ee 0x10842d583610832 0xbfc32984350a3e 0x208206ec2ff098e)) (q (w 0x3de01087ed0b76 0x1f3207fc5130099 0x9b409d820b04ba 0x266c16e81dd0a92) (w 0x19d433686450c22 0x53a0ebc5bb0b56 0x75c14684198a1e 0x1344ec871f00f2))) (q (q (w 0xab426383d10a26 0x167c2d2854d0afa 0x16ac2dd886109ee 0x140421a851f0842) (w 0x194c21c80c308be 0x3dc06e840700a6 0x110c20c405385fe 0x1343878d01076a)) (q (w 0x108401085ab0a26 0x10d43f887fb0a3e 0x3dc06e87f90ca6 0x103a029c05305fe) (w 0x16ac68140dd87a2 0x119c3fc41d78042 0x70c31689750cc2 0x169415682c9052a)))))) (q (q (w 0x3c410b84071386 0x12ac1d587f10716 0x30c52f8ac1060e 0x11bc0108a43150a) (w 0x342c12641c380a6 0x106c52b80bd093a 0x189c4cd8549078e 0x3fa164c6650cba)) (w 0x119c1cd87f91a02 0x17fc0210b56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,626464155521392690510996947000),(4,1338782651207984607975840436797446),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(16,1695873),(18,487301631484064890391735115939970007236679),(29,3122240455364105195389349438561857214248787978),(32,524351),(38,11677450286),(39,1080966172666945587),(41,1777793),(47,7932942225992777425031),(50,16616688715103144019930474951534026758),(52,4722780864068981342234),(58,2213875032013177831446),(66,516155),(68,827016490277705031892076732430),(70,972895731106586825),(71,7933032299632713064511),(76,75264118741675054462468295),(79,326709291727433450519353018579538539823126),(81,130869245464505973024653331),(88,64685353579615713494220947),(93,8154397743114857177230),(95,309519165923766788373600247825),(97,1080980472493310081),(110,1540281106178818070),(114,851282596503937190),(121,122407096840672632358789126),(122,2028456387020017684960776139390982),(123,16107184206),(126,1035947225669755014),(127,15771090990),(129,264946977058599275319421034510),(131,3166841946425577600608726120151796729356886022),(132,128649773473882),(137,80273610948643),(142,91819019944070),(143,94018043199622),(144,98416089710726),(145,13356496678136182210602),(146,14905419600110310195234),(147,92918531571846),(148,95117554827398),(149,99515601338502),(156,194620672491619),(158,27717009470),(160,13208413748962376736809),(165,10846928735012546469894),(166,10847144907794660253719),(167,131956831428710),(174,2373311824781095194888908734529546),(176,247615513981987629636415406086),(177,16644489273),(178,623978908260229533159916683398),(179,113643749955257344492765209),(198,91276187042908412123127846),(204,10994520702001000833034),(205,2150183021712667094620374800023562),(206,2150183023526277184971203076702218),(212,14429921343),(214,1053937981860438154),(215,1080962878159519873),(223,138554572284025),(225,4868323063480902595700847215640631),(229,1121496924475957398),(235,11142414420060093669414),(241,100617193644179),(257,97318457401512),(258,16107577518),(259,128658296299584),(260,131953543487656),(266,93694038682141518159069203),(270,11289668611578937106450),(274,100067639189650),(275,69520097645399546329940136),(281,126034796609696959604080660),(283,103916131229846),(285,7343118680582060154419973536170054),(286,806229005225246854),(287,134702591033512),(291,118207634554944),(292,977398780709626007),(304,1062978719843696715),(321,810743601982406719),(322,11806492703664302841873),(326,12618036867212637823055),(328,916185040805901156987932467227),(329,1414163272303001642),(330,1414163272303001626),(331,1414163272302936090),(332,1414162721943142426),(349,8458388799046729579340905774022682),(353,2515266397298923014271456770277404),(356,456019748276959197420178934107121530626098),(358,100616790794378),(361,8855225365589321138288),(362,2454451367623817491130021256298518),(364,1558295504688332826),(379,14499591248083033849922),(383,100950065607664105010282560),(390,1139547609419415733),(395,12027664488512367419398),(397,136355146375274),(402,113809789468807),(403,118761685901447),(409,2454451368833296762613055762251793),(414,16174071872),(415,2329668603827925542803029412029136331589442111276283396130),(420,8412710711340798935190),(422,136903225057464),(427,15503638591),(431,8486430111642738491455),(436,12175256455500821782538),(437,72846488539933673860284596),(438,85837127803408787347546131),(449,1630361895557636173),(450,126941195970631135958482956),(452,1116963632195264539),(453,131953878638650),(454,128657693196491),(455,9335151511563211866284),(459,1504246261309063238),(460,1504246261309063182),(461,1504246261309030414),(462,1504245711217672206),(463,136904500256972),(464,118761685377159),(465,113643749973274491781316633),(466,2842935),(475,136355549028477),(484,2028466291749516060052333485178886),(485,13208350699117684908079),(489,132506453704913),(490,842270998598467723),(492,12470404365078758055954),(493,842270998598467727),(495,119311374639250),(501,1666395640982986802),(503,8486497688185728516296),(505,136354877939814),(506,13208350698565714501679),(507,918844286824349742),(508,9298262516566905512115),(510,1049465171377447046),(512,12322888959833724805134),(513,111225898279992691517685777),(514,12215238719),(515,2064513),(516,1540279456911474758),(517,1540279456911474710),(518,1540279456911376406),(519,1540278906820018198),(520,7600842269375960531078),(522,119310837670039),(524,131957166973030),(539,136903627759817),(542,9150652531333597339848),(543,11806492736650255753272),(546,977399330868134008),(548,1558296054712647754),(549,1558296054712647706),(550,1558296054712582170),(551,1558295504352788506),(560,827016490278240978391219650574),(561,3615971714397513334806),(562,594281944375093228732533825578),(563,12322906976431257542726),(569,1917155),(570,264950604278825019570458869839),(571,1884387),(572,11806479192865622130736),(578,13577587331113430081616),(585,41210814522684657654999737564253511739),(591,5030616990237032650696156072386619),(597,16107184156),(598,38689426536200734379425806),(600,3367551376800435435113348226649338853659590690),(601,297137347494716228791800496162),(602,13282196226605859799080),(603,1121528813870317752),(609,1117024664621465800),(610,1080992019110232232),(611,16107184218),(613,1116991675178483841),(614,1121528812863414441),(621,16644513965),(627,2596457948433337581060219975884860),(631,9187577558973267247304),(632,2515288693821595256373964144181282),(633,13429788193594314162220),(634,9187564041576375836872),(639,8855486620552029077654),(640,16107184152),(641,1135039063399415980),(642,1080994218401956012),(655,131955757686870),(658,45338518674703728660570186),(659,14362820694),(667,101251485464387959428628559),(670,38689426666823268199686206),(682,1121521666105155791),(685,112443752373287389384572978),(688,1121515066753458342),(689,1139547061341356205),(690,136355885252788),(691,1135041810701648007),(711,13577348635934797389872),(712,16711983286),(718,3991996744684425441840436490868808125495214114),(724,309519165923766794971609792538),(726,8855473083357954695207),(727,28455206974),(734,14351864145614343323654),(735,309519165923762285323393302557),(736,14499438098204019736582),(738,14315123789751604543522),(739,14942159955973048975366),(740,4722848401019082522671),(741,15089887040847405711394),(742,1914089222441615402),(743,14832787602),(744,5387070839944347246607),(745,131950053089363),(746,3547451),(747,61478823288673757292613076900626317330),(748,3186959),(749,3547409),(750,14499591230488700059682),(751,109412398870107956041179215),(752,3547417),(754,111229808989737419132231745),(755,3547421),(756,127008090284167),(757,14794739135668052885538),(758,28992077886),(759,503638508511075218679651362702857299361826),(760,3187015),(761,229255959691314),(762,10884029392041627942946),(764,3285287),(766,3350823),(767,6936818045462168944774),(768,118761685942343),(770,3219763),(771,37783101309046415067316241),(773,125358554357967),(774,111225640025575109828288529),(776,3547439),(777,121509860958346),(778,1139544862049927341),(780,562985691509047338),(781,14647165200672710262850),(782,1364638521352568854),(783,19940691831599649017217128282678812719),(784,1035929630799093894),(785,1139513521673158810),(786,185597008928054430920232180065833065927297075996188719),(787,3547447),(788,257522661221262930417463713817),(789,136903694131305),(791,136353804197974),(792,101252776682423326230593606),(793,1135020361030049853),(794,3350845),(795,14942313105852063088706),(796,1035908187906162790),(799,136353267327054),(800,16644055130),(802,3547457),(803,1080944184179867760),(804,2028448957264014187361744988487686),(805,80273610948636),(806,1116972981198831736),(807,1053922586415644778),(808,15052993570294320398402),(809,16644964481),(810,15827788350986566361114),(812,118761216123083),(813,1661872248267030542),(816,3481935),(817,3514703),(820,15975159621799385546774),(821,3383639),(823,3449175),(825,3514711),(827,2842945),(828,9335151511563212128460),(831,3514715),(833,100949254004974105169363023),(834,576493741612089370),(835,1121530463808848081),(836,67133518578305132504567109716080394274),(838,8486326530506415587462),(840,2941263),(841,80273610948632),(845,11142617080943813640206),(846,2842959),(849,136351925149754),(850,3416427),(851,1695921),(852,1558295503815524371),(854,16173744174),(858,76471531802160004332847150),(860,16644874369),(861,972895730502393991),(862,131948912025659),(865,837728358858350635),(866,131955556991122),(867,139104865886413),(874,11585118278274758623261),(876,9187577552375257735339),(877,136903694680169),(878,8486326530506415587471),(879,7600864798369482096774),(881,1139536064547520712),(882,1026919683100868776),(883,96718788228421268221132829),(885,138554908549300),(886,23287824446),(887,136128068501605072126751667825461067702278),(888,103366642786331),(889,96723215973956399202287664),(890,576496490592567344),(891,3383667),(892,563016480049315900),(893,28186771518),(894,1053937981860438171),(895,12323415951908559994950),(896,1035943925054292115),(899,8633918497494601515146),(916,6125881981039028504896169067282479),(933,1053958323832209555),(950,783706608773414958),(952,819735405792378934),(954,837749804301860922),(956,1080925487582617655),(959,927821796849270862),(961,963869287847886934),(963,80273610948698),(966,626468388938756412872705859722),(968,15975731618535151484976),(970,4612194984014522073136),(972,131955757686867),(973,1135006073687965820),(1004,1117010367815032890),(1066,11806492730053185994799),(1078,287229897765758639914271301661),(1079,11677868081),(1080,196819561537603),(1081,196819561537571),(1082,1116958685869383729),(1084,3383655),(1085,100953939941839587873652783),(1086,136351656714294),(1087,100061397123095),(1088,968369587530244159),(1089,3449209),(1090,316950433158366403936270123055),(1091,3088753),(1092,1035927973007777808),(1093,534855082268526168386226962446),(1094,163425616307353245215308726278),(1095,916151798998420677817390448690),(1096,4722780864068645797914),(1097,4722911482202137542712),(1098,136903694032953),(1099,32342160285473544417697806),(1100,3481959),(1101,4722848424659320815654),(1102,4464634545523806371902),(1103,562985691710357533),(1104,100615380738099),(1105,563016479780880440),(1106,38689795660246588066226193),(1107,38690090848697359413002288),(1108,91277699689437103546294314),(1109,1441214007528063023),(1110,28723642430),(1111,4722645736836559159318),(1112,100617260548135),(1113,12483674175),(1114,12483739711),(1116,11142315338119512449038),(1117,102266258858047),(1118,911162559004888571988586995760),(1119,118209782169742),(1120,11437526296992653131814),(1121,31133197558862717653696538),(1122,118211527385238),(1123,3023207),(1124,32342381650910976496230442),(1125,139104596893867),(1126,38690090731581227435180057),(1127,963850593868234838),(1129,27918336062),(1130,2744623),(1131,3449143),(1132,4280086028447740739658),(1133,3039579),(1134,3383643),(1135,3416379),(1136,576493191252230170),(1137,1504253408134668358),(1138,1134987379708313724),(1139,80273610948672),(1141,139103523545288),(1142,100953275899619970961244239),(1143,3481903),(1144,851280397145063553),(1145,16980418746),(1147,1135044010866049236),(1148,68723772203067),(1149,27717009467),(1150,68723839295536),(1152,38689020838445948128845853),(1153,12765561280206010277917),(1154,16980418780),(1155,1139547061341618381),(1156,4722830383871055749134),(1160,4612194984016132833342),(1161,3416445),(1162,14315123807345938333762),(1163,16980418748),(1164,188574029463602),(1165,80273946034240),(1166,78624410157102),(1167,824241204979908742),(1168,102814740168794),(1169,102816082477195),(1170,837768498281513018),(1171,576524530555174974),(1172,113811198787734),(1173,576496490391142429),(1174,1414163272303042586),(1175,198094285300995605387404460046),(1176,3383631),(1177,3416411),(1178,2842967),(1179,3394610785512998879258),(1180,4722929496601989447742),(1181,1139547611097399480),(1182,5839151168),(1184,12483674158),(1185,9187528005075795230806),(1187,66524816007216),(1188,126450683011155),(1189,138542827675707),(1190,233104854622267),(1191,1035930175722233917),(1192,1135002767971557422),(1193,13208413754460270542886),(1194,63145347830456800377835441619514777626),(1195,972895731307700371),(1196,1035923583082487942),(1197,9039742366815723110542),(1198,16711983288),(1199,102816686727315),(1200,3481969),(1201,3383659),(1202,563012080190840879),(1203,963817604559265807),(1204,4722848424659589251114),(1205,3449203),(1206,4722645732437975711782),(1207,1711436585998450748),(1208,12483518599),(1209,101716705263788),(1210,129758144315562),(1211,255041945181199821217651351566),(1212,1035927975893524519),(1213,576493741612023834),(1214,968376736504209471),(1215,9335079443522538561735),(1216,5050894460773104542368099266248726),(1217,103366643761203),(1219,4722911475605067776056),(1220,544997681681326127),(1221,14564352146),(1222,102816753819802),(1223,62126769537071),(1224,227808473316528056540720521230),(1225,576493741612130330),(1226,2170465435547780508135207559380998),(1229,3416435),(1230,32342566095828767451004966),(1231,1117021357562339383),(1232,5111781310923741751129992828796984),(1234,1396148323836420118),(1235,38690090848697359949873208),(1236,9150639005139001606187),(1238,125358889951436),(1239,13208332681418425950255),(1240,118210788769938),(1241,96718788480624496822640688),(1242,8633913996085943459883),(1244,139104597278781),(1245,6936818046562150334610),(1246,1666385743700254775),(1247,136355885293748),(1248,3481963),(1250,2028466290842674116885172300431366),(1251,9335169523762295701716),(1252,1396148323836420134),(1253,38690238436166247341850686),(1254,98967590600794),(1255,6863013050369096958087),(1256,12618608822715979259926),(1257,188030850195478),(1258,132505916866767),(1259,113809252540462),(1260,131953072807985),(1261,576496490189807633),(1262,16106528815),(1263,70730646526228952619925542),(1264,12766200854575015526426),(1265,3023191),(1266,37783396384898948385710105),(1267,14429577351),(1268,118211392749703),(1270,8486470663288824971407),(1271,8486470663288824971398),(1273,1932092624492609558),(1274,56826413423925238221193362),(1276,118211594215559),(1277,13577366650333239574576),(1278,3449191),(1279,111225787599529898527817745),(1280,69520134534379144305860742),(1281,936862535503896711),(1282,3615971711098106036250),(1283,626472924366164552817562976456),(1286,95662746640433),(1287,842269349062525062),(1288,138551150149809),(1294,5050891987919620723782104919621766),(1296,4706088545755149215797724698706054),(1297,4706088545754927845858890942316695),(1298,38689574245281106435366974),(1299,9335169523212539822280),(1300,136903627784342),(1301,11806479192865823457309),(1302,13356005721448725102666),(1303,134702725243050),(1304,8560262142083443318919),(1305,136904768422005),(1306,118761685434451),(1309,6774904233079173723743311811403790),(1310,100953792403915246131601422),(1311,15200693646216236204092),(1312,1121515068431245496),(1313,131955691233486),(1314,1040433780853498025),(1315,264950301641537240492568870991),(1316,9335174029561080512725),(1317,846779546498138282),(1318,4103511361042210280158765329497078970909524002),(1319,15502655534),(1320,2170443156859309931684232843091982),(1321,118761685926023),(1322,968375087236817043),(1323,8486475169637500305608),(1324,75264635363109006095343816),(1325,136903963369680),(1326,8486331036855090659496),(1327,15906570445),(1328,6899911046515867697290),(1329,75264524628593670587252920),(1331,13208413754460270772294),(1332,116010826260627),(1333,1121530463808970968),(1334,7932942225441947869330),(1335,810743601982406702),(1336,837770698043023529),(1337,203426094538802),(1338,7302553858654636807934968194465862),(1340,1040450275608510671),(1341,8782736489774992637549300444160014),(1342,11806425149669825175577),(1343,824256599686299783),(1344,932340787290333230),(1345,103366643761291),(1346,14430118089),(1347,69521167655635012883234963),(1349,8597218685024632193230),(1350,1135009922515615898),(1351,963870387493060671),(1352,307042983687456028022492430370),(1353,32644945196747556865630287),(1354,145657470096019569166547312004427082432546),(1355,297137347494716231541116469282),(1357,129205167079563),(1358,3039567),(1359,184175983083602),(1360,25569525822),(1361,1035927977034801206),(1362,9187564044322335940742),(1363,1139513522210095274),(1364,2170475350252355925755882562535503),(1365,127005270818862),(1366,126456051843135),(1367,21542993982),(1368,12359895025875857899568),(1369,824254399454986286),(1371,4722848400468722704410),(1373,837770698043064486),(1374,819754099772031039),(1375,96718788498665283812450333),(1376,118761685942470),(1377,8633859902864313901102),(1378,2271889873848535090615370251567138),(1381,118207567044679),(1382,13318999609771288756258),(1383,76473192009122789901680778),(1385,103916064104594),(1386,6899902037117254189202),(1387,842273197286178962),(1388,15200693613227263066160),(1389,101167351947411),(1390,112443752373287389384835154),(1392,1139544861915447469),(1393,12214329372),(1394,127008090284233),(1397,837770147146154130),(1398,127006076756103),(1399,13651712112013326565426),(1400,136905572950073),(1402,9298280537015480721624),(1403,15680277460337350688838),(1404,1135044011470029001),(1405,76169300311222052193616014),(1406,1441220604597854256),(1407,1139547610493149365),(1408,1139539913106481325),(1409,1139547609687875765),(1410,247605539200129040543652315146),(1412,842273746773524627),(1413,968376736504135827),(1414,68725718605888),(1415,1121523865061089449),(1416,1121523315305275561),(1417,117109666349102),(1418,1630433364417462314),(1420,118761685901513),(1421,123616834470152191827386402),(1422,1544785255830536266),(1423,1035945570160394329),(1424,1121530463137759433),(1425,13355924648406880313355),(1426,1040450275608486035),(1427,3039575),(1428,203426093482034),(1429,76473708756678421285077164),(1430,1540281106246066198),(1431,1540281106246066246),(1432,111225898316026437949849648),(1433,145657470096019569166547280476480911769634),(1434,27808651550416138681237526),(1435,3394610784962370650134),(1436,2974031),(1437,972895730300936330),(1438,136351656190009),(1440,2535600816102142132265419658395682),(1442,1116992771535577142),(1443,117269494144196338226946082),(1444,122105197422654854925770786),(1445,74960116241692341310070841),(1447,968373985577353270),(1448,139102986346675),(1449,2028374673607142817089751238328326),(1451,842273196279382070),(1452,103366643761299),(1453,13423288457),(1454,4280113056093288677446),(1455,134702389682322),(1456,4280113056093288415270),(1457,15975159617400802197518),(1460,98416425255046),(1461,27586958531725566733702461551460960173513735553030),(1462,842273197621723275),(1464,98967590600720),(1465,1080966169043017775),(1466,118207634554904),(1468,69520097640890996886749318),(1469,2089335797133173826439968242941962),(1471,13651113082135461191735),(1472,936862535235256395),(1473,1139547061005811892),(1474,15369437304),(1478,32342566145363964701524006),(1481,100615448510550),(1482,824243403734728790),(1483,101167352037514),(1484,927808049665204302),(1485,98967590600768),(1487,96217066496064),(1489,1139531665762648237),(1490,11585037196439035699226),(1491,842264949606695046),(1492,1121530463808970936),(1494,824250001341440142),(1495,102814740168768),(1498,1035945567341568064),(1499,102816753819818),(1500,2170472870744909541782744895635482),(1501,9334894774494990540970),(1502,9335106460720444039306),(1503,792729753094504583),(1504,12214550591),(1505,102266326302778),(1506,118209245298823),(1507,788210208400785510),(1508,127558852591782),(1509,569517405434975541838115930262),(1510,8486470661086043586694),(1511,100067302817846),(1512,833262149740863630),(1513,977399329055998120),(1514,138550679928895),(1516,950362337122140307),(1517,968389380350853254),(1519,13577312602188029632529),(1520,16443400338),(1521,96217066496016),(1522,9187577558973266985127),(1523,9187577545776107536564),(1524,76171514195260712118812839),(1526,12214329360),(1527,128655075131455),(1528,968374534997622918),(1531,9187564045973885362352),(1532,968374537145409671),(1533,38689574240771459292577806),(1535,1085492869287575764),(1538,12765628834750780792858),(1540,69521204589671502350762184),(1541,13355929156955920621615),(1542,916151800548483178192161341490),(1543,139104060145757),(1544,9187528014429429596364),(1545,128106997809320),(1546,102262970753082),(1547,891813343278465159),(1548,1040432681274458250),(1549,828762948495360138),(1550,968376736503939206),(1551,1860036679789371414),(1552,1121514518809747640),(1554,102815545647238),(1555,6936818041062713122950),(1556,117659958689855),(1557,14832787611),(1559,10334953487),(1560,100067303096374),(1561,1612347497450889254),(1562,102264648876167),(1563,13208337187767973437478),(1565,579425459516229991292528443406),(1566,132504976212014),(1567,69521167655632812249342086),(1568,62127843434560),(1569,75264635363083714307678375),(1570,75264635363083714307678358),(1571,837770147146121351),(1574,100615649910926),(1577,13355924648408021327914),(1578,118209782366271),(1579,1117027412192166038),(1580,70729835225347756234227850),(1581,103366643605651),(1582,1666395640378908759),(1583,9298276004824792498293),(1584,1035926881885814886),(1585,465521978879489530049099808910),(1586,8412557571359201657000),(1588,13208413754460539248710),(1589,113643749955257346237980728),(1591,68915671629080378624761991),(1592,102816283967549),(1593,12618117932005862875158),(1594,76473708756678421285118124),(1595,202867680755762),(1596,101167351849095),(1597,7674777890850203615367),(1598,9298262511619103187123),(1600,76473708756678421285077169),(1603,69823878640316744065187990),(1604,1135044010865787060),(1605,1139513522210095258),(1606,38688983890914605919617038),(1610,100615448510488),(1611,98967590600728),(1612,1026919682631098536),(1613,927840490828922958),(1614,8486430115490425069607),(1616,32342603061380007271784527),(1617,136901546647657),(1618,126451018653786),(1619,102266795712559),(1623,1819518574713471015),(1624,828762948495401098),(1625,16711983320),(1628,842274297670393994),(1629,963829149901381707),(1630,1914089222441812010),(1633,963817603619823671),(1635,96718788480624496822525969),(1636,117659489140822),(1639,108202661326189092844003375),(1642,11585037196439035723823),(1644,1445688469694636058),(1645,9335174027911947329752),(1646,13872496542763753201720),(1648,891425031574052344718489354278),(1652,124524082295753612439453713),(1653,76171514195260712118804647),(1654,13651072556336153288754),(1655,626472924366146514227314466984),(1656,13429788193594314154028),(1658,487304290122605574901487157182466651111458),(1659,100059920670736),(1660,11677458456),(1663,1116992767508553744),(1664,113253993013263),(1666,783706608773414975),(1667,103371644007161887487352878),(1668,1135039055009423421),(1669,136904768684089),(1670,113254932635675),(1673,792357796324292749444623302703),(1674,76472970648196653763477643),(1675,1139547609419653304),(1677,623997043402050974995499638963),(1678,108202698242195238399959087),(1679,13208332681419566997542),(1681,1080962878159519856),(1682,1139540461855793340),(1683,9150639005135377129515),(1684,8855491099955487432747),(1685,8855473044873370263623),(1686,1139547609419407541),(1687,579418810166048820720061988999),(1688,113255737843727),(1690,69521167673662056447795350),(1693,1040450275608486038),(1695,69520577260745462375579798),(1696,842268248477089926),(1700,113809789468811),(1702,824256598410469415),(1704,14496276561),(1705,72544183090806216125177899),(1706,32342566113846465032241174),(1707,1062978718367301770),(1708,118209849516210),(1709,100949475365900790123339790),(1710,827018908129880212049360511023),(1711,1053959968669909081),(1712,126450682781723),(1713,842273747645841542),(1714,136351186878542),(1715,968376736571383955),(1717,69521167570066619963170950),(1718,1540348726210986006),(1719,131953073193023),(1720,950361788238839958),(1721,6936818045460759527558),(1722,1062960574143217728),(1723,102814740168732),(1724,1080966725309087856),(1725,842273747041992851),(1726,968374536943911051),(1728,1116995522328051832),(1730,16173875264),(1732,16174104640),(1733,626468388938715869480406302854),(1734,1035945575864393792),(1736,8486470661088258179206),(1737,13355924651156800397354),(1740,4685768994926860601659807998492806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521467 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc0c58d0103b5 0x16ac2898975009a 0xe404944438042 0x21bc6808465132a) (w 0x1fcc01085ab009a 0x1c3c3f887fb0fd6 0x145c04c40398ff2 0x86410684430072)) (q (w 0x199416486110bb6 0xb1c0d7816905fe 0x2c0c2cf85a50a9a 0x30c1838a5f0386) (w 0x14045218a851582 0x101c2d5846f0756 0x1fc43fd80530042 0x8ea01cc7bb0ca6))) (q (q (w 0x110c3fc836108e2 0x197c30886a513fa 0x165c17f86650cba 0xc1c1a583b50b02) (w 0x2b94560814f0e1e 0x14c20388eb08ba 0x194c3f887fb0fea 0x2b46cc832e8133)) (q (w 0xf840068011015e 0x290c20e88c50836 0x264237803901ae 0x169201cc0530042) (w 0x2bb40888265053a 0xcac069802f006a 0x39204cc347065a 0x167c2d2857b058e)))) (q (q (q (w 0x2c4425085611736 0x101c287847300a6 0x75c46a839881cb 0x56c026886f1a02) (w 0x1fe41b080e50276 0xed401085ab0a1e 0x11c454f40e58e1e 0xbfa0e1c3d10d06)) (q (w 0x1c3c1da844311aa 0x70c31585368477 0x363411d87f90d06 0x194c0298021029e) (w 0xf443fd870f076a 0x8ee3f880390a3e 0x101c237809901c9 0x1fec32980530042))) (q (q (w 0x340452740998fe2 0x26422880e5912e 0x842d5850f0ff2 0xf443fd870f076a) (w 0x1fe204cc7f10a3e 0x842d5850f01ca 0xb2646d8b7e81cb 0x1c3c1da845101c9)) (q (w 0x3963f883d10ff6 0x24cc15580eb13c1 0x29440c5865d0716 0x23c468084650732) (w 0x169428b804d10de 0x1c3c1da80210b56 0x143c3fc83610ff6 0x3941e887f1080e))))) (q (q (q (q (w 0x147c11d80990fe2 0x143c28240998072 0x2ebc15340e5825a 0x29440af82530716) (w 0x1fe42398d010942 0x145c27c804d10de 0x166407282811736 0xd1c1a685810abe)) (q (w 0x16ac23783c50972 0x1fc43298021080e 0x297c3fd870f076a 0x165c59040e580a6) (w 0x14c20380e511d6 0x14ba072c7f50ca6 0x21bc0eb8545091e 0x18444cd86b7009a))) (q (q (w 0x199432e89310a26 0x15340e182ff0ff2 0xf4438783b50b56 0x21bc29741c389be) (w 0x1fe449885130d6e 0x11bc2288a4705fe 0x70c2c084a3069e 0x29240a78d8d0186)) (q (w 0x26426f8a5f01ca 0x14c010840707a2 0xe428f87f10ca6 0xe63fd870f076a) (w 0xf441cb869d0891 0x19a43324099861e 0x99c0268397028a 0x144c18380bd0f76)))) (q (q (q (w 0x2b044f788bf1842 0x16ac1f080990a3e 0x1c3c1da87f10ca6 0x11441ad87fb00a6) (w 0xe3422e87f511d6 0x15c008800b080e 0xe4010861300b6 0x841c68419091a)) (q (w 0x2f420740e58072 0x1bfc32f866f0222 0x2a1428f8d8d0f32 0x143c02d805706b6) (w 0xe1c061836f06e2 0x11bc0108a430072 0x218201cc05301ca 0x16ec061c3610a1e))) (q (q (w 0xf22072c4c70072 0x244227806700c2 0x199432e85db1266 0x1344ec80790732) (w 0x1e4c2d580e50a2e 0x131c23783ab109a 0xc3c0a783090622 0x12ac01c85bb0e3e)) (q (w 0x9cc032406180a6 0x24c04882dd02de 0x18442ed82ad03ba 0x62c33282a90c8a) (w 0xd8403c892f0732 0x145c430804d13b2 0x3c4076838b0a1e 0x1c7c255806101d6)))))) (q (q (q (q (q (w 0x213440787930b56 0x11bc1d580390b76 0xc4428084c700a6 0x3fa030c30f029e) (w 0x119c1cd886100f2 0x3bc22c864880cb 0x10944e2844f0892 0x102406080c50852)) (q (w 0x24cc33785d3081e 0x12ac032865d0cbe 0x1e4c2d580610e3e 0xe42dd884d101e) (w 0x131c029846f0756 0x143c3a540618a02 0x30c22740678a2e 0x24cc033838b01e2))) (q (q (w 0x16ac03284ab0cba 0x131c029846f0756 0xcbc1e380390b76 0x231420d83e1001a) (w 0x1c7c0308831083a 0x8452180390b76 0x24ba033c05308de 0x27640c5836100f2)) (q (w 0x145c1558861009a 0x82c197838b0a1e 0x9345608a85134a 0x19943e6862704da) (w 0x19408580d501ae 0x1c7c5218067017a 0x11bc1d580210b56 0x20c428084c700a6)))) (q (q (q (w 0x180401c85bb00c2 0x8403088311486 0x14c23780390b76 0x225c03c8a4e80c3) (w 0x1e6428785ab10c2 0x16ec228830f029e 0x147c03084c70072 0x24606289c480cf)) (q (w 0x112420784250136 0x1e6459785010a92 0x1e4c02985810a9a 0x23ac19a8451109a) (w 0x131c01c85bb109e 0x194c28f840700c2 0x109407680908127 0x2cbc04c844b081e))) (q (q (w 0x114442687930f32 0x16ec42788eb066a 0x18425584c70072 0x53c280851f080e) (w 0x266c33780930972 0x19432e865f1266 0x23ac32985ab00ce 0x213c38f8061098e)) (q (w 0x19601c85bb080e 0xb740d782ad15c1 0x1914133827d13b2 0x218434b85850a26) (w 0x2d7455484950a9a 0x14c26384510b56 0x23ac32984c10946 0x16ec427840700c2))))) (q (q (q (q (w 0x109437740678072 0x1184597840f028e 0x1844331867303ba 0x21343c986970d2a) (w 0x15c318839c8123 0x114426e8d5706b6 0x101c03084c708be 0x6942bd8aba8127)) (q (w 0x6bc27c80931196 0x24424c813b0ac2 0x144c02689d900f2 0x16ac033847110c2) (w 0x1c7c26383350042 0x128c23b814f00a6 0x18447586530982 0xe42dd884f080e))) (q (q (w 0x13431487cc80cf 0x11d4430851300ce 0xe42dd85ab0946 0x53c03084c708a2) (w 0x6945188c3480cf 0x288c0498a21035e 0x14c28f865304fe 0x213c47580650756)) (q (w 0x1843cc80390b76 0x24623b8021080e 0x1f34063861d0e51 0x1344ec80790122) (w 0x161c38f85ab0a26 0x19c2c085970abe 0xe42dd85010f32 0x18402986530a3e)))) (q (q (q (w 0x11c446c4091880e 0x1534048886106c2 0x14c0a780670b02 0x147c26384510ca6) (w 0x1e6401c85bb0a02 0x1e4026406780c2 0x19f43308517073a 0x16ac43083610892)) (q (w 0x11443cc80670a1e 0x16ec030871f098e 0xa401e40678072 0x161c1ac8bc9030a) (w 0xc1c187814f0972 0x14c03283ab00ce 0x101c03088eb0ca6 0x147c01c85bb109e))) (q (q (w 0xe740c58260807b 0x1344ec807903b6 0x151423888610a26 0x19ec308866112d6) (w 0x19638f86810cfa 0x144c15381ab0dbd 0xe2c1b082a910c2 0x112c481844901d6)) (q (w 0x131c22885ab00ca 0x2b9423b814f0956 0x165c2a68321060e 0x2b041a585810b36) (w 0xf4475845d0042 0x16ec42780610ca6 0x19620380530072 0xe2c15980f100e9))))))) (q (q (q (q (q (q (w 0x33c08587cd1376 0xf1c1a480bd01ae 0x161c2cd826700ca 0xf4560834b0b02) (w 0x117422f84c70956 0x16ec427806111d6 0x14c20386530072 0xf62cb836a8073)) (q (w 0x127c49d85810abe 0xe4029840708a2 0x295c5428a8b08de 0x1132030c0530042) (w 0xd84228824f074a 0x1f845ff826d028a 0x1843dc872f0fc6 0x141c2848a5705f6))) (q (q (w 0x16ac02680390042 0x106c05e840711e6 0x106c06b806180a6 0xe428680530a4e) (w 0x16042cd89ba80cb 0x189443e40679842 0x2ffc085845100ce 0x35c06782fb05fa)) (q (w 0x8420d8a571516 0x16ac286804d00a6 0xe428484070a0e 0x30146a8839880cf) (w 0x182430789330cc6 0x1144602407586c2 0x13f416388dd0b4a 0x133416e87830c76)))) (q (q (q (w 0x2edc5bd87c10572 0x62c0ca818f028a 0x1e403a81db03ba 0x24ec38a826703e6) (w 0x18bc414882f105a 0x194283850900ce 0xbb41e38053080e 0x143402683d707a2)) (q (w 0x182032c5ab0072 0x106c06b80390a1a 0x1943ac806700a6 0xfd2030c3d1078e) (w 0x142432f87f713fa 0x842838d8910f6 0x1eec2d5850d009a 0x105c20d830701ae))) (q (q (w 0xe402980610fde 0x1602030c3d1078e 0x1d653580659516 0x18bc1c480670d45) (w 0x2ffc2bd803c80cf 0x14c659893b07a6 0xf6203855d0abe 0x14c203893b17ce)) (q (w 0x11ac2bd83588123 0x1684013802f11d6 0x13f416380870b4a 0x133468a8783172a) (w 0x24ec286898d0122 0x14c41585270042 0x1d2013c039080e 0x106c06b8021007a))))) (q (q (q (q (w 0x19c013807580a6 0xe41e8806101d6 0x15743434027878e 0x1866598bff08de) (w 0x100424a82b90b39 0x1914330889905ba 0x82c2a386cd0d92 0x11c40888971054a)) (q (w 0x28c40d88d31061e 0x209c41d8a2303da 0x28844e6804d0406 0x143403a85090a76) (w 0xf42cd8597099a 0x160441e854d0abe 0x23ac23584bd0a0e 0x1e1441b875b00c2))) (q (q (w 0x32cc49d82670fe2 0x15a428e80210b56 0x9c320840700a6 0xf72013c039078e) (w 0x14e4371403d9812 0x11ba030c489097a 0xe40308cdb0a6a 0x1602030c40700a6)) (q (w 0x122c5ff40678aba 0x2362048c0670b02 0x304413409386c2 0x82c07580750146) (w 0xa9415480b307c2 0x6543ed8b7b16b2 0x76c45c81dd0572 0x20dc698873905ba)))) (q (q (q (w 0x24c402875b0fe2 0x151436686450c22 0x9c01085ab08e2 0x166c2a684510072) (w 0x260c4a74093880e 0x19144b582dd0a92 0xd8422486810cf6 0x16ac04987f71076)) (q (w 0x166c2a68451004e 0x236c2254093880e 0x28e10580eb0a92 0xb72061c2a50552) (w 0x1f8c15989030cee 0x1fe43b1883d0186 0x25cc10181b10126 0xf4c29d81ed0302))) (q (q (w 0x1434133804d0a0e 0x19c01385ab0b0e 0x166c245854d08a2 0x14c01c80610122) (w 0x14240298581080e 0x15ec49d40678072 0x244475859e8123 0x1840338487097a)) (q (w 0x18601c8053080e 0x18bc54883810131 0x42c265834902d2 0xaac16382c51856) (w 0x137c105822b0b42 0x152c08b818b031e 0x1a8c2a288c909a6 0xfcc249804d08e2)))))) (q (q (q (q (q (w 0x16242d585090a1a 0xe436386b90a3a 0x25ac33e89c1080e 0xc6c1b084490cf6) (w 0x141c228802700c2 0x19e03086410072 0x19c23785350b3d 0x19e20380530072)) (q (w 0xfc43418a570c5d 0x2ffc33083ab0786 0x151422886c908de 0xc6c1b0847111b2) (w 0x1534284850707e6 0x14c010864100ce 0x18435c80270072 0xe666d853a804f))) (q (q (w 0x21c34680ab0221 0x1860668011001a 0x206c5ff855d0b3d 0x8431f8053080e) (w 0x11bc29a802701ee 0x19e029802701ee 0x246013850d01ed 0x326c3eb81c11775)) (q (w 0x99c0c0855f0c3e 0x244026893b0b02 0x200440c85ab0f7e 0xe43f685bb0b72) (w 0x207c47584bd08d6 0x14c31f80670a0e 0x207420380f71036 0x30d2048c021004e)))) (q (q (q (w 0x28841e88a310186 0x1841f08075102a 0x166c0e082011446 0x2bfc2c08c9b0a9a) (w 0x11742288091099a 0x12f42358039102e 0x18fc033881b11d6 0x14c01380f70042)) (q (w 0x9c07b8509080e 0x9e09e8ad88043 0x112a029c0fb1a29 0x2abc170406187a2) (w 0x1d6202804c80cf 0x2e92048c00d188d 0xb1c3ab87d701e2 0x35c20d4093855a))) (q (q (w 0x2661e383d1102a 0x168413e80931935 0x264493854d0b0a 0xb4440b85ed0baa) (w 0x143440f87a508e2 0x13f4266881d0a0e 0x1fb42668d2d1936 0x24e28580210a12)) (q (w 0x2662a3896b0df5 0x1e941838c9d1135 0x205440e850d1582 0x249c2ae881707a2) (w 0x1fb416780210a9a 0x142c04987bf0a12 0x125c64e8c3c8187 0x207406185810946))))) (q (q (q (q (w 0x1efc16786fb13fa 0x142c28480930fda 0x142c40e84710042 0x141c40f40938a12) (w 0x1ada049c50b0126 0x1be2061c533027a 0x7fc29840e588b6 0x9c4b088bc81df)) (q (w 0x19cc20740f78b5e 0x53e1638ba281ff 0xe620b7c1f5004d 0x17cc46941859476) (w 0x2f220e1c3d1035f 0x8437a41d7860e 0x8ee33085ae8407 0x92613182490b0d))) (q (q (w 0x16ba130c1ff0de9 0x8fc2c342818b9a 0x27042d7423f8b02 0x16cc09e8a3e85bb) (w 0x16ec0b742ff89c2 0x168c2ae860a8623 0x150c227431b88de 0xe3a196c36118a6)) (q (w 0xb921b5c1330abe 0x1fbc3e081ff1986 0x1c540108c290c76 0xdbe6148021027a) (w 0x33821b8c1751589 0xdbc6644387848a 0xe2e13888928713 0xe365d486eb096d)))) (q (q (q (w 0x1bea1d2c13d0dad 0xf2641783cb13fa 0x205426f8cbb09a5 0x20b441784710a16) (w 0x141c2d789c10a12 0xe24547836f1062 0x7b44b3890887bb 0x142c40a83dd0a76)) (q (w 0x142441683c90946 0x20c428387c10f4e 0xf261c48a8f06de 0x1c5403c8cbb0731) (w 0x22b433183c90756 0x141c285882f102a 0x1e9c547836f1062 0xa021b7c0210712))) (q (q (w 0x1bf4152428186c2 0x24f44f04389854e 0xf441b0844e8793 0xf763e187bf0f96) (w 0x2dca1f9caa10b29 0xfd60ee81df1aa6 0x1a0a200ca670fed 0xeb432844078476)) (q (w 0xacc4bd43ad8762 0x9dc083441981e2 0x9de22d82bd05ce 0x22b2221c2b30405) (w 0x23f2230c30f13e6 0xad41f9446583fe 0x11d62a7893887e7 0x123e52d843507dd)))))))) (q (q (q (q (q (q (q (w 0x124e0ac8d790bfd 0x126616282c71a45 0x35e2249c1510926 0x33ac606449d82b2) (w 0xb84133825f0416 0x1bec2f6896b0c8a 0xf44081449f855a 0x208441f830f08b6)) (q (w 0x444494883100de 0x144c430849f12fa 0x843fd8765093a 0x124c434815b10b6) (w 0x124e0f281108207 0x35e408181590bfd 0x2c24169410382b2 0xb4e491810317a2))) (q (q (w 0x281224ec3610a49 0x3ac430836108e2 0x444289882110b6 0x191c04085190a2e) (w 0xf44491820b0446 0x9944be8831107e 0x25ac606449f8206 0x2982250cc810df6)) (q (w 0xa6c16944ab9246 0x87c4278c651656 0x1bec4b58c0d0956 0x144c28b849f0042) (w 0x12845df429b8416 0x303414d819f058e 0x145c28986fb12d6 0x87c105849f0206)))) (q (q (q (w 0x8449182230c8e 0x9c0f68bbe8537 0x99c3fd8021093e 0xa6c13f8d23033e) (w 0x88c323821f0956 0x40c13281031246 0x191c6bc83d48207 0x95408180cd01a6)) (q (w 0x27c41f429b8206 0x35c3a188310856 0x145c289882110c2 0x219c05e81d10a32) (w 0x1b6c24a409f8206 0x1bec23089fd0842 0x40a169c30f08e2 0x310a250c29b1962))) (q (q (w 0xa8c68a8be90482 0x40c427825902a2 0x2c6bc809f0536 0x12de25081a70a2e) (w 0x161c2108463107d 0xaa40e38d230306 0x82c10f886108e2 0x12dc12e851303d6)) (q (w 0x1f4418851710b6 0x40c05e80d71af2 0x69c005809f0536 0xf4458e409f8942) (w 0x116c3b14103965e 0xb7426c429b90ca 0x1f9c13787d285bb 0x2a6c0d58ad488c7))))) (q (q (q (q (w 0x12de10b88e08943 0x2032263c1f503b1 0x132e17582ef09a6 0x2e5a27bc65b0a61) (w 0x16e1548a4b00b6 0x346a280c1ab1505 0x322426282fb06a6 0x9542868517043e)) (q (w 0x266238809886a7 0x207c40e8ced1029 0xab44c7451f902e 0x14be0fa89fa8a4b) (w 0x292229ac30f01b9 0x281a29bc60b0aaa 0x12e400788eb029e 0x53a25dcbc90976))) (q (q (w 0x34c6b1414f88be 0x6241aa803e8a73 0x150e1f5883c86ab 0x1ea22aac3eb0ec5) (w 0x1e9c3d887af1aaa 0x158616880408abb 0x15e638d84610e29 0x15fe23089490815)) (q (w 0x1fbc2cec1f3113d 0x15e42bf88350eb2 0x1bec337896b0a3e 0x84285855d0ac2) (w 0x143405e820b0842 0x87c1c6850701ae 0x25242a445c384aa 0xc3c06e85428b9b)))) (q (q (q (w 0xfac41740dd8b9a 0x25ac28f80dd1286 0x2c4c2b086fb0cde 0x15341fc8c7d13aa) (w 0x8428385c30b0a 0x87c1058c89071a 0x954286851d017a 0xb8c3f740dd81ae)) (q (w 0x25ac31d851f0afe 0x158437d813d0cde 0x2f2428380210aba 0xaa4156850b082a) (w 0xe3621080d7017a 0x147a1f5c0790af1 0x18440ed83eb0a16 0x158437d85ed12d6))) (q (q (w 0x62c0d585090aba 0x10841aa81ed071a 0x14c25f84cd0042 0x143406b80fb01ba) (w 0x95405e820b12ba 0x37629c800b04b2 0xaa402e846d0751 0x27746b686f5055a)) (q (w 0x842b086fb0cde 0x2f421080fb00fe 0x14e400580fd01ba 0x14cc684435581ae) (w 0x277435b86f50a6e 0x842b08d6d027a 0xe36251895d0756 0xea402e8a4100b5)))))) (q (q (q (q (q (w 0x1fc10f838d00b7 0xd542c383fd01ba 0x2f412c85190aba 0x14e400582550416) (w 0x1584456435581ae 0xd54339838d8042 0x146405e820b0aba 0x1fc02d435581ae)) (q (w 0x1fec44f876480b7 0xeac29b853310d2 0x277425183fd00b6 0x4f435b895d0b0e) (w 0x95410f80210ac2 0x37429c800b04b2 0xfae1aa842101ae 0x161c30583fd00b5))) (q (q (w 0x1343d685ab1626 0x87c1aa842107d6 0x146406b800b04aa 0x16e28a82590a72) (w 0x1c6c59689e317bd 0xd563fb883b103a 0x2f7c24a84710e39 0x19c41af89611132)) (q (w 0x844e88461061e 0x205c6aa881e86bf 0xfae1aa835f86be 0x1c542388c7717bd) (w 0x20bc3f7882d102a 0x139458243f987d6 0xb9c2988c5304e6 0x1b2432289611382)))) (q (q (q (w 0x11c41da85470d9a 0x20b440a88270e2a 0x8439b882f0fde 0x15241e8854284e7) (w 0x2cb44e88816882b 0x105436585798ce6 0x252448c8b2c8aff 0x11fc139857f1076)) (q (w 0x27c2ff82ad07f2 0x62428d81ed03a2 0x14c5e4803f02d2 0x924210843b0a9a) (w 0xa242c385831912 0x257407d80430016 0x161437b8b28807f 0xd545ef84210d6e))) (q (q (w 0x216c40e871b1292 0x14c1a941698fee 0x9640d381eb0306 0x60e12a895d0a72) (w 0x60c3848bdf0f49 0x258446985610082 0x105408786c91336 0xfc25180210a9a)) (q (w 0x14e406e80d700b6 0x87c05e825504b2 0x25ac28f41898416 0x15742b086fb08c2) (w 0x6242c2842107d6 0xfc25181690042 0x14e410f825901ae 0x2f412a80dd00b6))))) (q (q (q (q (w 0x158416941898416 0x27c43087b31042 0x128c0b480210312 0x87c12c80d7007e) (w 0x95406e805b0a72 0x16fa0b4c20b017a 0x1ea43db874d076a 0x1c3a0c4c7090f62)) (q (w 0x15844c7813d19d2 0x626010886f0312 0x1ecc4ec85610de9 0x1fb2124c0210ff6) (w 0x9240c487a5131e 0x1b940d182a9055a 0x5a450e851700a6 0x128c07d84730016))) (q (q (w 0x35c02d895d007e 0x95412c853901ba 0x5a6105821f017a 0x1bc03c81830f4d) (w 0xed435b89310732 0x209c38a836117be 0x20bc41887ef102a 0x16c01f84a302d2)) (q (w 0x95405e821f0416 0x14e406b80dd04b2 0x14cc6518548807f 0x19c433689611336) (w 0x143c3d7830f081e 0x844378709076a 0x1ea428887a507a2 0x1494280405b8f4e)))) (q (q (q (w 0x2bbc6b6405b80b6 0xe3437d867312d6 0x1fbc3d087f107a2 0x924010805b0082) (w 0xfc2898501055a 0x37412a80bd0416 0x73a01fc53901ae 0x3424171405b8346)) (q (w 0x7d43ff40dd8ff6 0x2f842c2416990d2 0x10e468b41839316 0xd2c05d8d148313) (w 0x9264ae834d0982 0x1c12139c9dd004d 0x13843fc42d3857a 0x14cc295816903ea))) (q (q (w 0xed41cd41698042 0xd561a08a9686a7 0xfae19b833b0a55 0x29ba1fcc2cf0081) (w 0xb14163829d14fe 0x2ea21cc0850f3e 0x53c2d283f7063a 0x1e7c1528389038a)) (q (w 0x16ac589860b010a 0x280c131431d8f5a 0x11bc2b2857d0877 0x113c228835b0b46) (w 0x152c365867f0896 0x11c418e820b043e 0xf4421c85110f62 0x275c3b6808f0f4e))))))) (q (q (q (q (q (q (w 0x3ec07c87a91566 0x16ac589860b01d6 0x1e7c28a87af0f5a 0x10ac2ae408f810a) (w 0xfc3d387b50a22 0x275c08888bf017a 0xa9c18ec20b0446 0x2143cf85150e56)) (q (w 0xc743cf4439811e 0x1ed218ec515010a 0x103c587867115ee 0x3f423883d10f66) (w 0x1ea4285830707fa 0x17428883a90f62 0x44405e80d31566 0x1763d385150f5e))) (q (q (w 0x24744eb8ab30161 0xc7462a82ab00ba 0x10e416282c714de 0x2c4c395860b011e) (w 0x1e7c3d687a50b56 0x5d42eb405d810a 0x14443d88471092e 0x25440d8836d05ce)) (q (w 0x1ed413e80410506 0x5f409d872b0746 0x16ac12f826504ce 0x116c3d5879d0ed6) (w 0x23e1e8874d0f6e 0x23c1058a810a95 0x179c44c888312d6 0x1a0433e867b0c8a)))) (q (q (q (w 0x27a43d383d10896 0x1d343d787b708b6 0x1ea407d8ab30eda 0x1e7c3ce80eb01f2) (w 0x972047c515010a 0x142c28a826717ca 0x15343da803b007e 0x164c4b7859506fa)) (q (w 0x178449989130892 0x1dac59686750cda 0x1eac3d180850f3e 0x116c2d583d1017a) (w 0x2a3412086d88163 0x1ed401f82a70556 0x254405884210856 0x1e7c3d487090e9a))) (q (q (w 0x1cac3db87ad010a 0x10c06b87a70082 0x2a32021c79d1566 0x275c6b98223046e) (w 0x10c6a481110106 0x23c3ce80850f3e 0xfe43ce87a500ba 0x2f3a02ec5610087)) (q (w 0x9da047c05d07f2 0x172058c10703f6 0x2c243bf40fd8a32 0x18ca083c08103d2) (w 0x724173844b181e 0x326c02086450cfe 0x2f4436686cb03da 0xa741e8851f18c6))))) (q (q (q (q (w 0x99410582a1043e 0x3e440b877f02b2 0x99c083811101d6 0x16ac289851714c2) (w 0x2143eb897d102a 0x248c07e808f00ba 0x21407e87d700ba 0x10ac252835e83f7)) (q (w 0x2084105803f1046 0x2054289850d0556 0x3ec39a80bd12fa 0x1f5c0d38517103a) (w 0x34c066877f010a 0x3f402e808f03f6 0x23e078884080bb 0x1a6207ec03f04c5))) (q (q (w 0x124670807b0bb2 0x7c40f9896908e2 0x131c0ec81df103a 0xb34132813b02be) (w 0x1fb40c585690032 0x1bec4fe85ed0c22 0x207c6a0805d0042 0xa940d282a700b2)) (q (w 0x191c0b788e680f7 0x134010868d014a 0x4ec4ee896c814b 0x99c05280d304ca) (w 0x1ec285851514ba 0xa9c152818b00b2 0x4b402e804d0042 0x1fbc67687f080b3)))) (q (q (q (w 0x20fa03dc7f90fee 0x296430885b19da 0x843fc80990fed 0x7665a882248133) (w 0x9720fdc1331775 0x7cc38e40fd81fa 0x9de13f80fc8483 0x316c088431d82aa)) (q (w 0xdb60fa8d2886bf 0x1112021c0430099 0x1ad44a043fd8862 0x11160068d6a8873) (w 0x215221fc5b5087d 0xb5c45444618b76 0x13064c8805c88e7 0x2afa292c00d1401))) (q (q (w 0x16c41d145398b76 0x1576008878c8747 0x131a2bfc0850dcd 0x16e466344c785a2) (w 0x16fe6598af48b77 0x277a16ac2d500b9 0x16cc27345c38082 0x17362d9888489cf)) (q (w 0x110a0cdc1170335 0x11fc1b84443810a 0x174e02e85ec86e3 0x1721f9c08507e5) (w 0x16cc4e545d79772 0x17662db88a68b67 0x128207ac2ed01e9 0x8406e44a18022)))))) (q (q (q (q (q (w 0x178e1688d1281bb 0x262083c519020d 0x6fc4d040998082 0xb461688a7a837f) (w 0xb8a000c5b90001 0x16dc4d345b98042 0x170e01085c28be7 0x11d2256c2d70959)) (q (w 0x16d41f944758b62 0x16d613e8cee87e7 0x2a1a2fdc0f914d9 0x1f408340d181a2) (w 0x6fe2b481be820f 0x54e040815303d5 0x22ac300c5190099 0xdc60f783708c13))) (q (q (w 0x18da307c47f092d 0x28f230ec45908aa 0x356c41d4185830a 0x187e4138717107e) (w 0xf4422889331205 0x1e438f462591a6 0x97c67582628c53 0x18b611d8d5a8c57)) (q (w 0x6bc4cd84151291 0x1cbc13d87e68c5f 0x167e30a859e8c63 0x1ee207bc1ff01ed) (w 0x9bc433446388c6 0xe7230ac7cd0ff6 0x1fa231fcc531672 0x19064a58751057a)))) (q (q (q (w 0x105a329c30f0811 0x1a444a9465b92fe 0x34ac41046698736 0x1f24063873e8cef) (w 0x1bd2329c6530816 0x6cc0cd468793b2 0x66e14a82930096 0x22ba0d9c2671ab1)) (q (w 0x7dc4bb4691817a 0x31cc3fe41f780f2 0x218a34bc7310fe2 0x1a663fc87cb1366) (w 0x1fec3fb8b310ff9 0x7242d2469d8042 0x4d460846a3838e 0x1ad6351845f08ba))) (q (q (w 0xf44493854d0b41 0x71c0e4802100ba 0x358415487e08d73 0x11c4010806901d6) (w 0x7040e3805d0d72 0x1c6a35cc6a308a2 0x216c01081ed0806 0x3284224867d12c2)) (q (w 0x12f425186b906c2 0x1a8c22886b511d6 0x1ec235cc3d1026a 0x15842bd80fb1836) (w 0x1f8c2d08b590552 0x1f8a35fc08517de 0x1b6607580f10552 0x1b6436dc02100d1))))) (q (q (q (q (w 0x70435c87630d7e 0x1a8c22881c70392 0x1adc20188168d73 0x84102813d0a32) (w 0x20fc25181ed0e2e 0x1ae409a88eb097a 0x266c2a142058d46 0x12542a6820b0d1e)) (q (w 0x1f6c18785a1054a 0x11c4102808500ba 0x70435c883d1076 0x71c0e486b50946) (w 0x82c09d8b60840b 0x15342bd82a501fa 0x20bc1b785a108e2 0x2b042518527105a))) (q (q (w 0x1ad4475834b040a 0x72422e81c1026a 0x21b2102c6a3038e 0x1f5c3ab87bf07a2) (w 0x844804543902e 0x1a3e3a787c30f72 0x226435ac0210b5d 0xb2422446b99a3a)) (q (w 0x1ae441d89490fc2 0x250465385430d1e 0x2b0428082270a4e 0xd2c2898d570a22) (w 0x15342bd88eb0972 0x8144ba85a106b6 0x4d409681330946 0x117c22e84510382)))) (q (q (q (w 0x81635181c70392 0x2140f680270ea5 0x8142c382670042 0x150e04286248593) (w 0xb242a180270fe1 0x214010858704ce 0xb26351820503da 0x126c15c817116a5)) (q (w 0x258444c82e717be 0x11c436686c90c8a 0x127c41d8415061e 0x1ea441e85170402) (w 0x205c30989db12ea 0x643538717004e 0x82c12a80531242 0x1f6c3f882a9054a))) (q (q (w 0x4b40f68785106e 0x15340e081b1026a 0x71c0e486a30b42 0x161c13380210486) (w 0x11c43f14201840a 0x22cc28b8513129e 0x15242a2820b054a 0x25d436c44158082)) (q (w 0x112c224835b06c2 0x25ac20a82e6893f 0x127c340867b0c8a 0x1056010805d0082) (w 0x1f5c3e986090fc9 0x3ac24f82a90126 0x234c44886451266 0x24e01084150bda))))))))) (q (q (q (q (q (q (q (q (w 0x7040f6820107a2 0x1a8c2d0854d08a2 0x161c13381c70392 0xf440514201840a) (w 0x1d443ad82a9054a 0x153422881c10402 0x71c0e486a30b42 0x8060e081fa8147)) (q (w 0x8040f680270fa5 0x22d468580210146 0xb2410280a30402 0x80601080268147) (w 0x236c2a342c98fde 0x20b44178471180a 0x15843d385170a26 0x99c10582c900ba))) (q (q (w 0xaa42c382a501d6 0x7b40518527104e 0x16842a684510382 0x1a8c0e481c7040a) (w 0x2f340f187008147 0xc8411f8a230692 0x23ac1a3831f0632 0x4b410280a31582)) (q (w 0x1a8c22f845d026a 0x1fb41da869c8147 0x16820e0c7fb0e1e 0x1a8c22e80a30aca) (w 0x71e09981c9038e 0x78e2d786610739 0x31a2102c3610731 0x1d7c475423f861e)))) (q (q (q (w 0x1d5c15987ec8593 0xc7e0c9881e8633 0xf2601086ed0791 0x20ec420830f14cd) (w 0x117e0f98442882b 0x127e39c826d0fe1 0x18e21f1c0a907c5 0x329441e4543847e)) (q (w 0x19e220ac827082a 0x152617c82fb0aca 0x70e40a81c3102d 0xd842d789c109a5) (w 0x182601087f10ff2 0xc6a077c3b501dd 0xc6e02e81c3073e 0xd440948253006d))) (q (q (w 0x4341e2834d068e 0xc6c1c9839f08de 0x4b45f08a2900a6 0x15340a78021026a) (w 0x82c5ac84fd0b3e 0x714152803f0552 0x20c201bc2c70b4a 0x146452140a5814a)) (q (w 0x283429880a48637 0x8404c851b0726 0x1454521434d8756 0x16bc4b58961069a) (w 0xc6c1fb85610df6 0x137c2a6814f0042 0x15240e282a50416 0xb1c2d284fd1602))))) (q (q (q (q (w 0xdc4df846f0aca 0x315a18dc1330b3e 0x4cc01b831b0216 0x16940e282a90b3e) (w 0x34fc05d4037858e 0x434085858109b6 0x145428c812d08d2 0x7d429684a3006e)) (q (w 0x25ac4b0807b014a 0x165c01086fb0b5e 0xa941058519009a 0x137c0e282c70552) (w 0xe4c02e80370a2a 0x2ec06b83488177 0x11741f0814f026a 0xdc0e282c716b2))) (q (q (w 0xdc22e81350c16 0xd2c1248c588177 0x99c03785871826 0x191401088ab05a2) (w 0x17428c804d03ea 0x4d41cf42498726 0x26412480a48637 0x17b437d820b12d6)) (q (w 0x14945f0865b00b2 0x182c1c9805d025a 0x8401b845d0a9a 0x168428c831b026a) (w 0xb1c09980bb1706 0x162124c14f0a2a 0x2e0c28c8249007e 0xe4c16381330176)))) (q (q (q (w 0x14046ab40598a22 0xb1c0a784f9034a 0xe7c051805a8177 0xb1c0a7813500a2) (w 0x7842be80fc80a3 0x14403681cf0146 0x168428d819f0552 0xb1c0a781331706)) (q (w 0x13da02dc0590176 0xed4327878706c2 0x41c5f1808103fe 0x3114631806f173e) (w 0x8401f851b013e 0x306a083cb59054a 0x2d64083851b09b6 0x165c0e481c500a6))) (q (q (w 0x4d4096805b09be 0x16405d8037058e 0x41e4d68ae480b7 0x232c105854d0385) (w 0x1a407582a9054e 0x205c4758107102a 0xb1c0a7813500ba 0x1bc40d741c388a2)) (q (w 0xd620e4c3d100d2 0xc1c3b682650052 0xe5c23580f90542 0x19f403786610222) (w 0xd841da8449112e 0x1ec443787090126 0x14c3a68ab30f66 0x4b41e881c90ac2)))))) (q (q (q (q (q (w 0x145c22882c70512 0x8402c80bb0386 0x161c13385970a9a 0x16c25c814f073e) (w 0x4cc2b2813511d6 0x9a014c03708ba 0x20c43d381f50ac2 0x161c13380290fde)) (q (w 0x4cc2b2839f0972 0x16c28b845d029e 0xdc09a88eb0042 0xc8c25d84da8053) (w 0x14c60c812104a6 0xa446582a516b2 0x16c163812d0266 0xdc09a88eb0176))) (q (q (w 0xc8c25d8b828053 0x15746c581c502be 0x4b409982a91a2a 0x16c28b80bb058e) (w 0x24e01b813511d6 0x7260c58d3103b5 0x48412983230975 0xe7c25c80510b0e)) (q (w 0xb1c0a781331706 0x4d4475805b0176 0x1c5a028c093006e 0x2d6402884df01de) (w 0x258447781c9054a 0x1ea40fa85610b5e 0xb1c01487f1107e 0x16402d81c30a2e)))) (q (q (q (w 0x23aa014c021006e 0x4d402d8029020e 0x2fda014c037029e 0x28c22e88eb07a6) (w 0xa42b184fd0636 0xb1c0a78135006e 0x9601284948053 0x27fa01bc27b0ea5)) (q (w 0x1463fd870f13ba 0x171201bc0370e49 0x9a41358b47031a 0x24e064821480b7) (w 0x2ee1bc838109a5 0x3260bb816d092d 0x41e3f184710fc1 0x11ca0b6caa30f95))) (q (q (w 0x1a8425a418d8326 0x107c1d389ee8387 0x4444f382ab015e 0x239c6a48bcc8393) (w 0x72608889e70392 0x2b5a0f0c6630739 0x145420842158022 0x279c0e482150493)) (q (w 0x145c61f41c98222 0x7244948b9f0556 0x1fda0e4c11113ce 0x79c02684ad0492) (w 0x279c0e4818b00aa 0x1bc02080210f76 0x92431041c98222 0x47c6b38b0b03ca))))) (q (q (q (q (w 0x4440e489e700aa 0x107c1838c8c8393 0xd84586888b1316 0x1fe402080210fe2) (w 0x55c68a87fe842b 0x246c6a48bcd042a 0x1fd40168d7b11ce 0x85645f806f01ae)) (q (w 0x14243fd83b517f5 0x843f889e7179a 0x1043fc806f01ae 0x2c24387891b0726) (w 0x85606b88bf042a 0xe4c4f3850f1799 0x35c45f8b091236 0x25d40e68c868493))) (q (q (w 0x239c1c98057179a 0xaa411182531236 0x35c3fa81c90556 0x73645f8249005a) (w 0x35c0e681c90429 0x13444fe8cce8393 0x8ec1ce84ad0df6 0x2ed40f141cd861e)) (q (w 0x1fe41b080410042 0xc4c32441e38fe2 0xf5c1e68c530096 0x30141ce80bb066e) (w 0xd841028a2508e2 0x19fc2d789c10cc2 0xefc4ee4215915a 0xc6e25283ca8493)))) (q (q (q (w 0x1c6c15681ff05cd 0x9ec0b3854d071e 0x1b8432187f70042 0x88c1ed41678a3a) (w 0x15843d780f90222 0x18e404287e1155a 0x1f842b087af1246 0x143442d4323810a)) (q (w 0x113c33f873f02ce 0x20b44a4811101d6 0x17441d836112fa 0xc8c040851310b2) (w 0x1f8401485610f5e 0x9920b3caad010a 0x217407e827f18ca 0x1f84423802902ce))) (q (q (w 0x1ebc1918159010a 0x2c20b3caad0ac2 0x217a058c45b057a 0x19142f380b102ce) (w 0x3ac1b0844f0d02 0x44441d894910b2 0xc8c00c80810a26 0x202c422871b0ec2)) (q (w 0x1743fb80210f16 0x1ebc39f897d105a 0x2ab404287e10ac2 0x994105807a8163) (w 0xc920b3c5150a22 0x280c0b3432381a6 0x1ffc28586790776 0x1d4c228845b06b6))))))) (q (q (q (q (q (q (w 0xc8c0758069089e 0xf44010805d01a6 0x15341c987ef0fe2 0x11c43f883d1124e) (w 0x19fc4cd85150fee 0x174026838d11a6 0x1fbc47380210726 0x1a628c85110ff2)) (q (w 0x59e26985210929 0xcde42f82bd0ec1 0xd261d480330875 0x174013851913b1) (w 0x1a4010850b0726 0xd36133800b001a 0x2c17c834f1a5d 0x130c18e84c4869f))) (q (q (w 0xd3e2888c79069e 0x11f441b8c5d1051 0x26c00443518906 0xd3a1acc22b0137) (w 0xd361a685150a16 0x1c543ac859d1069 0x210c44f875a869f 0x174139437985b2)) (q (w 0x2c00680690042 0x17430082670726 0x18bc46942738726 0x265458a85a0874f) (w 0x152c2a683d7069e 0x324156822d0a8e 0x20bc4ed898f08e2 0x1c544168803104e)))) (q (q (q (w 0x2c00680690032 0x16bc4e08899009a 0x234c4cd80a506a2 0x1454010805d0a32) (w 0x1641c7434f8726 0x10ea02cc98f055a 0x1c72015c3490056 0x21aa1a4c71b19da)) (q (w 0x14c42ec858d0b06 0xcdc1ad802b0756 0xc8c075898f06f2 0xd3c1d3854d00b2) (w 0x27640268273069a 0x19fc005800d00d2 0x29409e86b7115a 0x17428c88d31336))) (q (q (w 0xae1c985150042 0x82c12f803104b9 0x142c28882730056 0xc61a487168057) (w 0x9a02ccc1f0c75 0x2f92139c02113b2 0x20c069809112b6 0x99c13943238056)) (q (w 0x2c00680690646 0xc8e1c9805d0a32 0x273a19bc6730815 0x7fc221434d801a) (w 0xde606c89e8869f 0xc8e28a850b0646 0xeee01083930ba5 0xcfa104c12f0411))))) (q (q (q (q (w 0xcfe13a82790ade 0xf1606680d30c95 0xf5e2c486410ea5 0x12bc5a082290d11) (w 0x153c2db857318d6 0xa24160422989da 0x8a419f822d07ae 0x13ac32886370c6a)) (q (w 0x1adc374896b09da 0x4f437d86f908ea 0x16dc3aa87490eba 0x1d6a114c54f0b66) (w 0x1a2c09c8927079a 0x8b42768b410b96 0x1d243ae86f908ea 0x153c2d985b70eaa))) (q (q (w 0x16dc2ba857102ee 0x16dc1d2854f113a 0x10bc39241398ece 0x8a421687248583) (w 0x4e409e86d70582 0x1c1209cc7670b6e 0xeac2db875301ee 0x108409c845108de)) (q (w 0x3de3b380371146 0x4e601b83a30e49 0x295a102c0790409 0x27943da408d811a) (w 0x1eca114c74d0e56 0x143c28487b109ce 0x254402e87a707a2 0x145c3a6845b0082)))) (q (q (q (w 0x8a2160c5610b12 0xd844458421086a 0x1d3422d804100ba 0x30740378aab0ac2) (w 0x6a406b826302be 0x158428b88b30582 0x34c088422986ae 0x13046178b348583)) (q (w 0x139c286809e86af 0x17402082bd08b6 0x27f42ef8a74874b 0x197432f869f0d4a) (w 0x10a4215839d0c6e 0x11c4088849d00de 0xf441ab845308ae 0xf5e02e8361061e))) (q (q (w 0xf6e13281591849 0xe921f0c30f166d 0x2e4c289864f07a2 0x2bea1d2c0d3019a) (w 0x3ec2ff82ab04b2 0xfde069807d034e 0x16241fb83a50789 0x1b2c33f8448874b)) (q (w 0x193c67683d106c2 0x82c1118639119e 0x2634249825a878b 0x144c1e282ab151a) (w 0xf6a1fbc97d00ba 0x1741fb8513078a 0xe942c4897d0452 0xf4415d43c588b6)))))) (q (q (q (q (q (w 0x16a4173882f0c7a 0x1434131809f04ce 0xf6c15081eb03da 0x1741c985ab01d6) (w 0x10415e845b12fa 0xf14040851302b2 0x2040888589074a 0x1c9215dc3a5078a)) (q (w 0x1d8c3aa875d07ae 0x1d844be87590a26 0x11c2ab809a878b 0x314c20785450a96) (w 0x2704337896b073a 0x113c33e867b0cc2 0x1d8c1e8836108e2 0x3ac6bb80190a26))) (q (q (w 0x1d543ac830f078a 0x248c15d87610e92 0x174042897d074a 0x26e1148041059e) (w 0x144c3e585a91861 0x2b8c15e845b00ba 0x26c02082cf01d6 0x10d45a288d88577)) (q (w 0xdbc4f6888b078e 0x444037872d07ae 0x144c3e5816d06c2 0x1f1402e83930576) (w 0xb3c11487c90f7a 0x26c571845b0082 0xaac0b28c268577 0x43c085800b034e)))) (q (q (q (w 0xf845a7836e82cb 0x59428987cb06c2 0x2b8c22d82bb017a 0x162402e809b0f92) (w 0x26e1148041059e 0x14343f280bf0e19 0x21460a875100ba 0x2145e180410136)) (q (w 0x37c207409b8136 0x19ec2f3866f020a 0xf4449b844b0d02 0x1e9a082c0eb01bf) (w 0xe4c1e383d11a6a 0x14043d8416580ba 0x4b43d382cb133a 0x4ec4ac876d179a))) (q (q (w 0x149463c820b043e 0x4440b2825f04c6 0x1ebc03a805d0726 0x13720b2c8b30ac2) (w 0x244c0d5859509be 0xd6c1b0866d0f62 0xc3c1e88357081e 0x2f44408ab30f4e)) (q (w 0x1ebc03a805d0b56 0x162402089511166 0x26c2b0874d08b6 0xd4a15dc22908ee) (w 0x141c3d989d91562 0xc3c1eb87b10e12 0x1bc13381a90f4e 0x16ac15d811102ca))))) (q (q (q (q (w 0x1eac11487af00ba 0x1cac2c489510f46 0x59604d85610082 0x37e02e830f01bd) (w 0x37c3d381a900bd 0x3ac07c80fb0eda 0x254422d872b02ca 0x1d402085890e9a)) (q (w 0x22cc11485610f5e 0x279c45f409b8136 0x35c2228bcd01bf 0x1d402e83930f4e) (w 0x1e3a0b2c8b30ac2 0x8a608b811b18a6 0x138426a853f0c31 0xad417f894d1382))) (q (q (w 0xd0454a42bb810a 0x14b4135837f0576 0x25344b084790f2a 0xbfc1f485ed0c8a) (w 0x13841f98085056a 0xe5c28a88228597 0x10321a0c66309a2 0xf642e3839b0036)) (q (w 0x28b422080a106d2 0x129c42e83410a96 0x1e5c328833b0686 0x19cc33188511022) (w 0x266c4a689c1115a 0xfa428e83b711a6 0xfcc04282b505fe 0x195c3f3819709c2)))) (q (q (q (w 0x11c425941978cce 0x14a40cb82f50706 0x2c6c1f9894d1382 0x7e409287e709c2) (w 0x65e42881fd0f2e 0x65c48883ad1ac9 0x2c6c0268217125a 0x1e5c16581f50576)) (q (w 0x17b42ea88511022 0xbfc1f4851d076e 0x13841f98085056a 0x10fa0cbc7e710c6) (w 0x17b4322819704d2 0x1f9c042851d076e 0x23e0478766832f 0x219a15dc0850de9))) (q (q (w 0x1c8415d81ff0a1a 0xa3c4d480210ffa 0x10ac16a428f8fce 0xe0427842bb84f6) (w 0x67c01481fa8597 0x2cac0a8827685eb 0xe3c1528a2f18ca 0x9ec215800084ef)) (q (w 0x7265d781c885ff 0x22e21a0c0f10ea5 0xf3c2a5434393ba 0x1ac42de861b0426) (w 0x84e2798a910d5e 0x7c0dd81750a46 0x77c4b6833b0092 0x22642f686111866)))))))) (q (q (q (q (w 0xdf4469899b0b5e 0x271a024c47105ba 0x299c47583eb09be 0x1adc44c8747004a) (w 0x4f42d7854f0aa2 0x1cec2db84a5113a 0xddc219842107f6 0x10c439e805d135a)) (q (w 0x142c3a184350e8a 0x1d0439a873f08e2 0x1cd428887350a2a 0x227404d8738804b) (w 0x1cf451387470a9e 0x10c421984210e8a 0x1d0a1b4c4350e7e 0xda628783690a0e))) (q (q (w 0x1ce21bfc51719f1 0x1e442d2438186c2 0x13dc1cc84df0cca 0x1c0c0fa83b500f2) (w 0x1ce439885b706c2 0x1cac3a0874511d6 0xdfc28b85090e86 0x10cc39e802506d2)) (q (w 0xec45994383886a 0xa0413a827908a6 0x16dc45184750f2a 0x1d1c39c84e103ea) (w 0x1cac3a187310706 0x1ccc39385170a12 0x10d43a284210e76 0x9439e89ad06ee)))) (w 0xa061bf83690e82 0x146a1bfc2cf0e61 0xe4c1bf872d12fa 0xe0e1408369004a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76472675203001665288912952),(4,1338782651207984607975840436797446),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(16,129),(18,119311440658456),(19,576496490592534576),(20,139100771770541),(21,963884132261617799),(24,13651644583307548966928),(27,8120639516),(28,626472924403049029917168238768),(29,3122240455364105195389349438561857214248787978),(30,8486475167988299972808),(31,1121499123834839191),(32,524351),(33,11677581358),(36,11693395893230424735572845840942262963305479192610),(38,11677450286),(39,1080966172666945587),(40,111230030404710047253266479),(41,9335079424828693086347),(44,1445705514071285782),(45,528168413846539287180160827843960281284642),(46,639039),(47,7932942225992777425031),(48,1558296054712688666),(50,75264635318065312367788238),(51,576496490592567352),(52,7896138809285666750528),(58,12215238702),(61,13651644583316071907378),(66,516155),(68,827016490277705031892076732430),(70,8486475169637500330190),(71,136347495391259),(72,102266863665287),(73,93694961032858202682998803),(76,1053968764427042866),(77,8389353535),(79,1080966727188471920),(81,1139547609419358381),(82,111834493805477350249201714),(88,126453904359487),(93,1630361895557537869),(95,309519165923766788373600247825),(97,4722875446807511941168),(100,1612345298024603689),(104,8486470661088258408595),(110,11807051246229122433072),(111,118209782169735),(114,4612231004014240038941),(119,111225898279994890541080593),(121,122407096840672632358789126),(122,247614305056154502556540813318),(123,1116961434648428572),(126,1121499123901980838),(127,1932092074401251350),(129,3394610785512998912070),(130,383789220830018294759400120345),(131,1053968769124950074),(132,128649773473882),(137,80273610948643),(142,91819019944070),(143,94018043199622),(144,98416089710726),(145,13356496678136182210602),(146,14905419600110310195234),(147,92918531571846),(148,95117554827398),(149,99515601338502),(156,1693422187488927772),(158,27717009470),(160,13208413748962376736809),(165,10846928735012546469894),(166,10847144907794660253719),(167,139101979762861),(169,792729753094529159),(174,2373311824781095194888908734529546),(176,247615513981987629636415406086),(177,16644489273),(178,1035923582142300223),(179,7343118675746135497015423893323846),(180,911200040096166663786538336303),(182,1053968768856514614),(183,4722875425365827190831),(193,136903359135890),(194,100953940049993599566864398),(196,139104932765880),(198,91277847448039477437923375),(203,614088988508747883508341940279),(204,10994520702001000833034),(205,52174349017582079009859655311515041832),(206,2150183023526277184971203076702218),(212,14429921343),(214,1053937981860438154),(215,576524529481269298),(217,118209782366265),(223,76171182108771459246047288),(224,111230326070596812241633328),(225,15053083657681976754216),(227,139102717878445),(228,968376736503873600),(229,1121496924475957398),(230,2596413379568870830008062401961998),(235,127558852329543),(236,1139531664219070610),(240,1932087675817869326),(241,8634112172063411666958),(251,279805581928444819058503049233),(253,1139513522277163178),(256,35738289111088),(257,35738289143856),(258,100949253950924861789822993),(259,128658296299584),(260,16107610289),(265,276878198062645674169152370004551807332568989415063558),(266,174242352377299921535678531524588044828686),(270,11289668611578937106450),(274,100067639189650),(275,69520097645399546329940136),(276,1630431714076123171),(281,126034796609696959604080660),(283,103916131229846),(285,22482518078),(286,806229005225246854),(287,108203325476540737525571663),(288,1053900591283445807),(291,118207634554944),(292,114912857038895),(304,4722875425365827223569),(313,1080959572443119672),(315,42041703724427694975578693599592022186),(320,127008157392920),(321,810743601982406719),(322,11806492703664302841873),(326,12618036867212637823055),(327,9150639005135377096731),(328,916185040805901156987932467227),(329,1414163272303001642),(330,1414163272303001626),(331,1414163272302936090),(332,1414162721943142426),(333,1135035756072116315),(349,299615645461887267889878343702),(352,100615649869959),(353,2515266397298923014271456770277404),(356,139103053611036),(357,2515288693821595278891962281033762),(358,100616790794378),(360,1072111387911986405949902807054),(361,68723839311888),(362,299615645461891783584133873686),(364,1558295504688332826),(366,4722848421910810181674),(378,139100771705005),(379,14499591248083033849922),(383,76472675203001115533099033),(390,1139547609419415733),(392,508942496181977135),(395,12027664488512367419398),(396,113254932652091),(397,108203325476540737525309487),(398,1121499123834757255),(399,8634004010904221769771),(401,136903090692231),(402,113809789468807),(403,118761685901447),(406,896373164474025087224644976666),(409,2454451368833296762613055762251793),(411,1932092624492707862),(414,16174071872),(415,284383374490720373382679385148133515967118628992000034),(416,50032074514459),(417,11142914343258969989134),(420,111834272426457642643636240),(422,837770147750133895),(423,508942495980429329),(424,24832032869),(425,12322933991431280402446),(426,297137347494756763937762803746),(427,381313340751447540807611498559),(428,2373205349243847972272472986828806),(431,846779544618819726),(436,129207180648472),(437,9335174029561348718773),(438,72544183090809514660061227),(439,14362787926),(440,2271889873847502041422045460684834),(444,118211393020039),(447,4228309016),(448,58829174300696),(449,8855414554709774032920),(450,126941195970631135958482956),(451,59822521210098784730594229708680224808),(452,8633923006042299809964),(453,38690090862199910749888537),(454,3506223),(455,9335151511563211866284),(459,1504246261309063238),(460,1504246261309063182),(462,1504245711217672206),(463,136904500256972),(464,118761685377159),(465,13872514559909296537625),(467,70730646526254242930868274),(477,3539151),(484,8634004015852359761946),(485,13208350699117684908079),(489,132506453704913),(490,842270998598467723),(493,6899906540167461298326),(494,104580717400733504317603866),(495,119311374639250),(497,14363025559),(503,8486497688185728516296),(506,747788327911460493904329359374),(508,516151),(510,119311441690744),(512,108207346902780901425987648),(513,111225898279992691517685777),(514,12215238719),(515,316944992623171196288982704190),(516,1540279456911474758),(518,1540279456911376406),(519,1540278906820018198),(522,886440030163260555902298308687),(524,4722776346173823598621),(539,136903627759817),(540,9334903783343110029358),(542,9150652531333597339848),(543,1441220604597854264),(545,35738087718941),(546,8486470650642897944723),(548,1558296054712647754),(550,1558296054712582170),(551,1558295504352788506),(559,292766414526455825),(560,1441214007528095791),(561,1116994974383554617),(562,563012080190840849),(563,12322906976431257542726),(569,11142297321521979711530),(570,563016481123303486),(572,11806479192865622130736),(578,13577587331113430081616),(583,9187514494833112236232),(588,9335133469124001595504),(590,45338666302701163200045135),(591,6040264759),(592,1058448728984338571),(597,842274297670394006),(598,4722830383870988599310),(600,3367551376800435435113348226649338853659590690),(602,13282196226605859799080),(603,576493191587774490),(611,11142342363015744405542),(613,199027308986435),(614,1121528812863414441),(621,16644513965),(631,9187577558973267247304),(634,9187564041576375836872),(639,8855486620552029077654),(640,129205234262155),(641,1135039063399415980),(642,1080994218401956012),(655,111834272426525270594928690),(658,8486344547653704138899),(659,14362820694),(663,111225787599529898595065903),(666,12618036867212570648598),(667,76473745650164372365517007),(668,11806479219254303776797),(670,38689426666823268199686206),(673,59487618127104029553023028231072833615),(682,13651644520636459925532),(685,112443752373287389384572978),(686,76473192009125538680750227),(688,516143),(689,1139547061341356205),(691,1135041810701648007),(700,15828342356412694454294),(703,11806492703664504242205),(711,13577348635934797389872),(712,16711983286),(726,8855473083357954695207),(727,28455206974),(730,76473745650164369345388712),(732,1441187619047702576),(733,11806461178467313852433),(734,14351864145614343323654),(735,1135044010866090200),(736,14499438098204019736582),(737,1053968761340035110),(738,14315123789751604543522),(739,14942159955973048975366),(740,4722848401019082522671),(741,15089887040847405711394),(742,37783101309053562094321711),(743,14832787602),(744,5387070839944347246607),(746,3547451),(747,264950301604603210601379184666),(749,3547409),(750,14499591230488700059682),(751,109412398870107956041179215),(752,3547417),(753,96723363809117767266140207),(754,111229808989737419132231745),(756,127008090284167),(757,14794739135668052885538),(758,28992077886),(759,503638508511075218679651362702857299361826),(760,3187015),(761,4464621029226359275576),(762,10884029392041627942946),(764,3285287),(765,968376736504144027),(766,3350823),(770,3219763),(771,37783101309046415067316241),(772,8633562669137198055486),(773,125358554357967),(774,111225640025575109828288529),(775,1612345298226266150),(776,3547439),(778,1117024661197946937),(780,562985691509047338),(782,122407429003680743806222365),(783,100954161410922484752572430),(785,1139513521673158810),(787,3547447),(788,1080925488522059791),(789,76171514195260712118837398),(790,316946806011882599434980302862),(792,1116994966531817529),(793,1135020361030049853),(795,14942313105852063088706),(796,1035908187906162790),(799,264948790447315183715521740814),(800,138550947881021),(802,3547457),(803,1080944184179867760),(806,1116972981198831736),(807,1053922586415644778),(808,15052993570294320398402),(809,103371643899028217363316815),(810,15827788350986566361114),(812,118761216123083),(816,3481935),(817,3514703),(820,299615645461855750389538013198),(821,3383639),(823,3449175),(825,3514711),(827,8855473096552094556231),(831,3514715),(833,100949254004974105169363023),(834,576493741612089370),(835,8855220852088854003772),(838,8486326530506415587462),(840,5571493205101207019570),(841,80273610948632),(843,1540367417841549334),(844,792356587177355434948381098032),(845,11142617080943813640206),(846,111230326070596803785916464),(850,3416427),(852,1558295503815524371),(854,16173744174),(858,3473470),(861,972895730502393991),(862,131948912025659),(865,837728358858350635),(866,131955556991122),(867,139104865886413),(874,11585118278274758623261),(877,414381199336128538),(878,8486326530506415587471),(889,96723215973956399202287664),(890,576496490592567344),(892,563016480049315900),(893,28186771518),(899,8633918497494601515146),(933,1053958323832209555),(952,819735405792378934),(954,837749804301860922),(956,1080925487582617655),(959,927821796849270862),(961,963869287847886934),(963,80273610948698),(970,4612194984014522073136),(973,1135006073687965820),(1004,1117010367815032890),(1079,11677868081),(1080,196819561537603),(1081,196819561537571),(1082,1116958685869383729),(1084,3383655),(1087,100061397123095),(1089,3449209),(1091,3088753),(1092,1035927973007777808),(1094,163425616307353245215308726278),(1095,916151798998420677817390448690),(1096,4722780864068645797914),(1097,4722911482202137542712),(1098,136903694032953),(1100,3481959),(1101,4722848424659320815654),(1102,4464634545523806371902),(1103,562985691710357533),(1104,100615380738099),(1106,38689795660246588066226193),(1109,1441214007528063023),(1110,28723642430),(1111,4722645736836559159318),(1112,100617260548135),(1116,11142315338119512449038),(1117,102266258858047),(1119,118209782169742),(1120,11437526296992653131814),(1121,31133197558862717653696538),(1123,3023207),(1125,139104596893867),(1126,38690090731581227435180057),(1127,963850593868234838),(1129,27918336062),(1131,3449143),(1135,3416379),(1137,1504253408134668358),(1138,1134987379708313724),(1139,80273610948672),(1141,139103523545288),(1142,100953275899619970961244239),(1143,3481903),(1147,1135044010866049236),(1148,68723772203067),(1149,27717009467),(1150,68723839295536),(1154,16980418780),(1155,1139547061341618381),(1156,4722830383871055749134),(1161,3416445),(1162,14315123807345938333762),(1163,16980418748),(1165,80273946034240),(1167,824241204979908742),(1168,102814740168794),(1169,102816082477195),(1170,837768498281513018),(1171,576524530555174974),(1172,113811198787734),(1173,576496490391142429),(1174,1414163272303042586),(1175,198094285300995605387404460046),(1176,3383631),(1177,3416411),(1178,2842967),(1179,3394610785512998879258),(1181,1139547611097399480),(1187,66524816007216),(1191,1035930175722233917),(1193,13208413754460270542886),(1194,63145347830456800377835441619514777626),(1195,972895731307700371),(1196,1035923583082487942),(1197,9039742366815723110542),(1198,16711983288),(1199,102816686727315),(1200,3481969),(1201,3383659),(1202,563012080190840879),(1204,4722848424659589251114),(1205,3449203),(1206,4722645732437975711782),(1209,101716705263788),(1210,129758144315562),(1212,1035927975893524519),(1213,576493741612023834),(1214,968376736504209471),(1216,5050894460773104542368099266248726),(1219,4722911475605067776056),(1220,544997681681326127),(1221,14564352146),(1222,102816753819802),(1223,62126769537071),(1225,576493741612130330),(1226,2170465435547780508135207559380998),(1229,3416435),(1230,32342566095828767451004966),(1231,1117021357562339383),(1234,1396148323836420118),(1238,125358889951436),(1239,13208332681418425950255),(1240,118210788769938),(1242,8633913996085943459883),(1244,139104597278781),(1246,1666385743700254775),(1248,3481963),(1250,2028466290842674116885172300431366),(1251,9335169523762295701716),(1252,1396148323836420134),(1256,12618608822715979259926),(1257,188030850195478),(1258,132505916866767),(1260,131953072807985),(1261,576496490189807633),(1262,16106528815),(1264,12766200854575015526426),(1268,118211392749703),(1271,8486470663288824971398),(1274,56826413423925238221193362),(1276,118211594215559),(1277,13577366650333239574576),(1278,3449191),(1287,842269349062525062),(1288,138551150149809),(1298,38689574245281106435366974),(1299,9335169523212539822280),(1300,136903627784342),(1301,11806479192865823457309),(1302,13356005721448725102666),(1305,136904768422005),(1306,118761685434451),(1313,131955691233486),(1314,1040433780853498025),(1315,264950301641537240492568870991),(1317,846779546498138282),(1318,4103511361042210280158765329497078970909524002),(1321,118761685926023),(1322,968375087236817043),(1323,8486475169637500305608),(1324,75264635363109006095343816),(1325,136903963369680),(1326,8486331036855090659496),(1328,6899911046515867697290),(1329,75264524628593670587252920),(1331,13208413754460270772294),(1332,116010826260627),(1335,810743601982406702),(1336,837770698043023529),(1337,203426094538802),(1340,1040450275608510671),(1342,11806425149669825175577),(1346,14430118089),(1349,8597218685024632193230),(1353,32644945196747556865630287),(1357,129205167079563),(1358,3039567),(1362,9187564044322335940742),(1363,1139513522210095274),(1366,126456051843135),(1369,824254399454986286),(1371,4722848400468722704410),(1373,837770698043064486),(1374,819754099772031039),(1376,118761685942470),(1377,8633859902864313901102),(1381,118207567044679),(1382,13318999609771288756258),(1383,76473192009122789901680778),(1385,103916064104594),(1387,842273197286178962),(1389,101167351947411),(1390,112443752373287389384835154),(1393,12214329372),(1397,837770147146154130),(1400,136905572950073),(1404,1135044011470029001),(1406,1441220604597854256),(1409,1139547609687875765),(1412,842273746773524627),(1414,68725718605888),(1417,117109666349102),(1420,118761685901513),(1421,123616834470152191827386402),(1423,1035945570160394329),(1425,13355924648406880313355),(1426,1040450275608486035),(1427,3039575),(1429,76473708756678421285077164),(1430,1540281106246066198),(1437,972895730300936330),(1438,136351656190009),(1440,2535600816102142132265419658395682),(1444,122105197422654854925770786),(1445,74960116241692341310070841),(1451,842273196279382070),(1452,103366643761299),(1453,13423288457),(1454,4280113056093288677446),(1455,134702389682322),(1457,15975159617400802197518),(1460,98416425255046),(1461,27586958531725566733702461551460960173513735553030),(1462,842273197621723275),(1464,98967590600720),(1466,118207634554904),(1468,69520097640890996886749318),(1469,2089335797133173826439968242941962),(1472,936862535235256395),(1473,1139547061005811892),(1474,15369437304),(1478,32342566145363964701524006),(1481,100615448510550),(1484,927808049665204302),(1485,98967590600768),(1487,96217066496064),(1491,842264949606695046),(1494,824250001341440142),(1495,102814740168768),(1502,9335106460720444039306),(1504,12214550591),(1506,118209245298823),(1507,788210208400785510),(1508,127558852591782),(1509,569517405434975541838115930262),(1510,8486470661086043586694),(1512,833262149740863630),(1513,977399329055998120),(1514,138550679928895),(1516,950362337122140307),(1517,968389380350853254),(1519,13577312602188029632529),(1520,16443400338),(1522,9187577558973266985127),(1526,12214329360),(1527,128655075131455),(1528,968374534997622918),(1532,968374537145409671),(1533,38689574240771459292577806),(1535,1085492869287575764),(1538,12765628834750780792858),(1541,13355929156955920621615),(1547,891813343278465159),(1548,1040432681274458250),(1549,828762948495360138),(1550,968376736503939206),(1555,6936818041062713122950),(1561,1612347497450889254),(1563,13208337187767973437478),(1565,579425459516229991292528443406),(1568,62127843434560),(1574,100615649910926),(1577,13355924648408021327914),(1578,118209782366271),(1581,103366643605651),(1583,9298276004824792498293),(1584,1035926881885814886),(1586,8412557571359201657000),(1591,68915671629080378624761991),(1592,102816283967549),(1593,12618117932005862875158),(1594,76473708756678421285118124),(1597,7674777890850203615367),(1603,69823878640316744065187990),(1604,1135044010865787060),(1605,1139513522210095258),(1610,100615448510488),(1611,98967590600728),(1612,1026919682631098536),(1614,8486430115490425069607),(1623,1819518574713471015),(1628,842274297670393994),(1630,1914089222441812010),(1642,11585037196439035723823),(1644,1445688469694636058),(1646,13872496542763753201720),(1654,13651072556336153288754),(1656,13429788193594314154028),(1658,487304290122605574901487157182466651111458),(1659,100059920670736),(1660,11677458456),(1663,1116992767508553744),(1664,113253993013263),(1666,783706608773414975),(1667,103371644007161887487352878),(1668,1135039055009423421),(1670,113254932635675),(1674,76472970648196653763477643),(1679,13208332681419566997542),(1682,1139540461855793340),(1683,9150639005135377129515),(1684,8855491099955487432747),(1686,1139547609419407541),(1688,113255737843727),(1693,1040450275608486038),(1700,113809789468811),(1702,824256598410469415),(1707,1062978718367301770),(1709,100949475365900790123339790),(1710,827018908129880212049360511023),(1711,1053959968669909081),(1712,126450682781723),(1713,842273747645841542),(1715,968376736571383955),(1719,131953073193023),(1720,950361788238839958),(1722,1062960574143217728),(1723,102814740168732),(1724,1080966725309087856),(1726,968374536943911051),(1728,1116995522328051832),(1730,16173875264),(1733,626468388938715869480406302854),(1734,1035945575864393792),(1736,8486470661088258179206),(1737,13355924651156800397354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521467 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab43988b1b0de9 0xc2c0a7838f0ca2 0x153c2a88a670e8e 0x22744fe822f0a9a) (w 0x1c9c1c186fb130e 0xddc210873b0e66 0x16dc012873d135a 0x10d43a28743094a)) (q (w 0x1d04140873f08e2 0x64426a438386d2 0xc2c32885cb09ca 0x3242a889c114ce) (w 0x22742d789fd045e 0x1cbc04286fb130e 0x16dc25284710706 0x1cec39987270e86))) (q (q (w 0x1cf44d683770842 0x1cfc01283690e82 0x9621a87450502 0x26b421988eb120d) (w 0x32639e8025086a 0x11c42a3820b0365 0x33e437d889312d6 0x1d1c2d887410e7e)) (q (w 0x224a0d9c50d0e8a 0x6cc3968163059e 0x1d143a385b10e62 0xda401282810842) (w 0x1d1c2a784350192 0x9621a87450192 0x32617181f30e05 0x18ec06482bd0e49)))) (q (q (q (w 0x1cc43958cf9027a 0x1d1c3a285b10a1a 0x296c1e184f48193 0x6ce06480250e7a) (w 0x940d98af907dd 0x326284850b0192 0x8520d9c23b08cd 0x1c9c381802100f2)) (q (w 0x1cac67c873b0e66 0x1ce4228873f0a1a 0x2c6428387410e6a 0x1cf40128bff11d6) (w 0xbec52b422f8192 0x324117845d13aa 0x6dc109423b804a 0x116402385bb09a6))) (q (q (w 0x25ac4e0830b0626 0x6cc5128bfb0c8a 0xb742f686fb0b5e 0x33e2109c36108e2) (w 0x1b4456e42818a1a 0x84c4b5830b0c3a 0xa0437d81b3144a 0x1d04238823b078e)) (q (w 0x8439887390a0e 0x1cd41d587030e4a 0xf9422e89d508de 0x1ccc393873f045e) (w 0x3242c4851d0e76 0x33e2064c509004a 0xdfc397872d12fa 0x840138213810a))))) (q (q (q (q (w 0x1c0c0ff8a6104ce 0x248c39880c90e86 0x2db2117c72d01ae 0x198c476423b81f6) (w 0x1cd41da8021115a 0x2dd401289290503 0x3243a187030476 0xb8e109822f0486)) (q (w 0x99c0b181831451 0x3e40c1c021004e 0x7fc11d8b7505c6 0x1d0c11782430e06) (w 0x8be39882130192 0x1cc40fa82130305 0x5ba0c1c0c90e86 0x1d0c0c1805f04ce))) (q (q (w 0x1cac01082130192 0x1a4c39880f9045e 0x11120b7cb7501f2 0xe8448f8087164a) (w 0x2c94484873e8307 0x7d4010800d010e 0x3243a187310e56 0x4440c1872d00de)) (q (w 0x941178b7502de 0x60c1d086928307 0x2dd4012816f0222 0x43c03f828082df) (w 0x157c3a3418381f6 0xab415e858513ea 0x8401386f504ce 0x1cb439889470e8a)))) (q (q (q (w 0x7d40088213004a 0x1c9406487430e62 0x1e41c0892e804f 0x84c0648743076a) (w 0x1cfc0a2896c8477 0x1d0411d87350a2a 0x1cb4013818b0356 0x3ec3818183183a)) (q (w 0x1cac0fa816f0016 0x3243a18025045e 0x9639880210426 0x1c0c39281ff1255) (w 0x1cc401080c90e86 0x1c0a012c0250e5e 0x11c42ef402783fe 0x27240e9829282df))) (q (q (w 0xbe421e4183842e 0x143463a42138a0a 0x8ee0c58a4a845f 0xa063a180c70f99) (w 0xe245958239071d 0x1ce4215884085c7 0xc4e206840f07a2 0xdba1b4c3071701)) (q (w 0xdde2108435165a 0x219a0fbc3b503ed 0x204160437f90ea 0xaa40068ad30583) (w 0x33b45ed88328703 0xe0432680af16d2 0x82c37d896b10ba 0x144c43188410042)))))) (q (q (q (q (q (w 0x193411187cf07f2 0x2c9c67640af8702 0x2f418788410626 0x2db46be89231066) (w 0x82c42e85191046 0x2be057851310c6 0x134c512858b124d 0xd8404d85af1382)) (q (w 0x2bc15543818042 0xe0e04d87e8815f 0x30a1cdc0211159 0x153c49340c38042) (w 0x1fea1d2c02107a2 0x9a40cd43ad8802 0x1dfa0b9c173042e 0x84348419b8ba2))) (q (q (w 0x222403c8c9c8763 0xf0e3148820876f 0xb9a172c02105c9 0x8416f42e78042) (w 0xf16010857685bf 0x14aa1e7c0210a61 0x8429643d78042 0xf86010859287b3)) (q (w 0x14ca170c02105c1 0x8445743e58042 0xfae01088cc87d3 0x17b209ec0210279) (w 0x8437d43ef8042 0xfde01088d287e7 0x2c4a200c0211449 0x8429e440b8042)))) (q (q (q (w 0x10b601088fa8823 0x249a217c0211135 0x8420144318042 0x10ce01086848807) (w 0x172221dc02112a9 0x844b4443d8042 0x112e010896c8883 0x2422142c0210509)) (q (w 0x844bd44538042 0x1176010899288af 0x261a235c0211149 0x844ed44778042) (w 0x125e01084ac8927 0x2242253c0210de5 0x8452644ad8042 0xb4601082d0895f))) (q (q (w 0x15fa259c021096d 0x8416e44b78042 0x101e010840685bb 0x18b20d7c021035d) (w 0x842f144b98042 0x130601086868977 0x98220cc0210831 0x8403342618042)) (q (w 0x3be01080ee80cf 0xe2a261c021156d 0x8434c438b8042 0x8560108214898b) (w 0xe9a0e6c0210399 0x8402443a78042 0x8601081b28093 0x1f920d9c86f0d35))))) (q (q (q (q (w 0x3345d644d18d7a 0x2f0404d8bd489bb 0x2cec4c589f889cf 0x13ae006800b006a) (w 0x1464286800d0d89 0x1f3c19987cc89db 0x2fb45e08471059e 0x1745f78aad0082)) (q (w 0x804000837e859f 0x1fec2f987fc8003 0x58c16780010fee 0x28a4183842108d2) (w 0x1434276841f14a6 0x606a85130a2e 0xa74150891704ed 0x45fc82778052))) (q (q (w 0x6289850d178a 0x13fc5e98581050d 0x8d4150856717a2 0x14345e2826317f2) (w 0x20406a84eb0a2e 0x284452542358002 0xff2104c1eb0412 0x11b40b181bf0722)) (q (w 0x294c514842108d2 0x67c03585030d8a 0x145c286800d0412 0x144c005851906ea) (w 0x35411a84e709d6 0x2192000c0010102 0xe6a035c83d0136 0x6fe04d845b0caa)))) (q (q (q (w 0x2af4104c26d00cd 0x2f3406b8b7516ae 0xab40938519175e 0x3e407d812b0252) (w 0x48415285170002 0x3ec00080f9141e 0x49c08f8ad6824f 0x2f6a094c0010486)) (q (w 0x444095c1e717b2 0x49c0008129019e 0x8d65f887708253 0x33c08880010255) (w 0xab4033412b824e 0x4a40958234859f 0x191417340018002 0x35f45b641298d82))) (q (q (w 0xa5a000c001024e 0x3c422d82b70876 0x802093c7530fe2 0x11c465e412b967a) (w 0x18441f742978d6a 0x1741b087a8856f 0x1aac1cd838d09ae 0x13404d87a88667)) (q (w 0xe0c3ed43758f6e 0x8c40d7437f810a 0xfbc2ea821119aa 0xe0e2528c328463) (w 0xd561e7835507b1 0x1ee21c8c12f0b69 0x107e3f187e10796 0x10ee3dd82170131))))))) (q (q (q (q (q (q (w 0x156a236c3cb0f75 0x11b43fc44d78d9e 0x85c261446d8fee 0x2cb433783f289cf) (w 0xb7c09e863a89d7 0x26115800885bf 0x2e0a147c28f0525 0x169a276c133058e)) (q (w 0xacc66c44f18592 0x1fe43f180f1096e 0x1172279c83d0ec6 0xe1c2ad44f78566) (w 0x17ac2e586cf0d42 0x8521c3c26904d6 0x1f5c03a8c5303aa 0x1694228850b0a1a))) (q (q (w 0xe1c1008067055a 0x1f543b987e30fb6 0x90c2c4851d0fba 0x25ac4fe84fd0362) (w 0xfe435a89c107e6 0x14160f88cf48a07 0x1d40a2860f028a 0x90c28e82010a1a)) (q (w 0xfe41f989fd0362 0xe1c122860e8a53 0x151c08c820d0a52 0x140c16385a10a9a) (w 0x13f40d885890a3a 0xfe41f9896b13fa 0x62c120844a848b 0x143403a814503f6)))) (q (q (q (w 0x90c1228471020e 0x7ee283856907f2 0x36143fc823b18a5 0x1f4c3fc82c708e2) (w 0x90c28381fb0fe2 0xfe435a89c10266 0xab403387d283f7 0x13f42b184ed08c6)) (q (w 0x906249871a8477 0x904122c26d0e7d 0x7ec3fb850d00ea 0x7ee1fc82430476) (w 0x35843b084f70fed 0x141c08483868477 0x9bc0788117106e 0xacc25b892d0526))) (q (q (w 0x85c0d885890a3a 0x27f41f785d50c8a 0x8ec1fc83f312d6 0x153421d410983f6) (w 0x117415685070b42 0x90c08487f101e2 0x1d8a084c1fb09fa 0x141c2aa424188e2)) (q (w 0x118e27e85a10a9a 0x141c1378241070d 0x1d7423182ad00ce 0x8ec08487490ea6) (w 0x85c1f989fd12d6 0x6c42c4851d03f6 0xd043f8410987f2 0x426284810883f7))))) (q (q (q (q (w 0x78e3f68d0103c5 0x92a076c0ed0d51 0x1fda0a6c24d029a 0x6cc1a984911792) (w 0x30c30886630946 0x277402083ef0736 0x1c3c1da87a10a3a 0x2e7c016802f00de)) (q (w 0x133c6ba423b9236 0x76c1e7839909be 0xe6c30886b70cc6 0x277402083ef027a) (w 0x1c3c1da87a10a3a 0x8ec473805700aa 0x8ee037891b173e 0x17ba120c96b07e5))) (q (q (w 0x9ec249424d8562 0xf3e13684928683 0x118e0ab80fd1489 0x11443d483610205) (w 0x143c3d88213138e 0x2f2421583070816 0x9fc0ab81870f6a 0x14243d380430f5a)) (q (w 0x10e0268cf900ea 0x3e4132815f1a09 0x3194029898d1566 0x1eb4026804314de) (w 0x164173404380ea 0x276417182ad0f52 0x1ed4215827b0a1e 0x33e4029815701fa)))) (q (q (q (w 0x10c64380bd1566 0x1e843d687a70a12 0x1dfa021c075009a 0x248416c864f06c2) (w 0xb8202cc0eb01f2 0x145c021407584de 0x3fe07f839a8087 0x1ffc3f880e50ea5)) (q (w 0x10c28b837481cb 0x190447c87fe8087 0x57e22d80608207 0x3372109c4eb1071) (w 0xb8e2118427067e 0xd5a19fc4e1052d 0x168422882ad020a 0xd8442b89050592))) (q (q (w 0x1cf441c809b07a2 0x31843c1884b061e 0x1f7c28b897d0a26 0x21402e8abd0506) (w 0x4c4244848b05fa 0x206a082c135026e 0x241428c84510802 0x206a164c5131096)) (q (w 0xb243cd83810a32 0x1e0c630847107a2 0x144c00085171096 0x20e409a8131026e) (w 0x1a3405e82128593 0x206c47b802b0842 0xe941c0820b10a6 0xc0c630847119da)))))) (q (q (q (q (q (w 0x20e41e8879b090e 0x4d43c183f312d6 0x1d7a109c131026e 0x145440d840108b6) (w 0x1e6c08282c90426 0x4d43c1883907a2 0xb8a109c131026e 0x108447b885318be)) (q (w 0x1044441891312c2 0x31841f983f70d6a 0x141c287881b109e 0xc0c109884b0a22) (w 0x20243c4848708f6 0x1e6c41c81051736 0x4c409b81350f06 0x214c1fe88f68427))) (q (q (w 0x1be424383030602 0x84c3af845b057a 0x4dc0988b9b0f36 0x84e0828839026a) (w 0x19c133827b1709 0x84c2d082ad0e7a 0x4c45cd84890916 0x84e0828135026e)) (q (w 0xad415984f110ad 0x122424582fd055a 0x41413087188593 0x4dc0988b9b0592) (w 0x7cc5b842e3826a 0xbf609a8131026e 0x4dc0988b9b0406 0x213c3568105026a)))) (q (q (q (w 0x1f7c164810505c6 0x4d409b81311736 0x2d2a109c2130593 0x4c409b826712ba) (w 0xe8c39e42e3826a 0x215c16789168603 0x220c5cd82e30602 0x84c2c8885307e6)) (q (w 0x4dc09a8783020a 0xbf44a342cf8262 0x2e6c1648001009a 0x41409a81370262) (w 0x84c2c888530f8e 0x3641a64105859e 0x1f9418887d281b3 0x4d64ec85b88263))) (q (q (w 0x40e08186410fa5 0x4de1d4865906e5 0x1a72109c5cf08dd 0x13bc095813d0d6e) (w 0xeac1c9805d0a2a 0x9241f883bf077a 0x1464026860b07da 0x926082839300ba)) (q (w 0x84a164c0a901b5 0x84e12480a90826 0x20c01983df026d 0x2a410982c90016) (w 0xf8a019c5110492 0x972019c03301ae 0x124c00b408384ce 0x4de13682008153))))) (q (q (q (q (w 0x2d8a109c145085d 0x92622583ef076e 0x23aa164c1050609 0x4144d642cf820a) (w 0xbf608283d285c7 0xe7a180c10514b1 0x41400a4303820a 0x4e0828012802b)) (q (w 0x289a007c105001d 0x4145ff4305820a 0xe7e0828c648703 0x321a1d1c10518dd) (w 0x41464c43a5820a 0xef60828d14876f 0x14a1e9c10509e9 0x4145314053820a))) (q (q (w 0x416082853687bf 0x4cc13e83a301f9 0x29e40198d3a87c7 0x10fc0b98afc87db) (w 0xbbc4de4173856a 0x84a1fec24105da 0x203428687a305ae 0xba4284880b0a0e)) (q (w 0xbbc17489ae8427 0x17ac13582de8803 0x2b742d086cf055a 0xbcc3bd88070ad2) (w 0x834218854d03ea 0x203c1f9896b0a96 0xbb417782d70426 0x31c416f42f39026)))) (q (q (q (w 0x137c179881104de 0x152c2698a2d0416 0x25ac4e0818b031e 0xbac1f986b505ba) (w 0x7d416b82ed05de 0xb7e109880f0fd6 0x27f4200850f1015 0xb7c40682d707e6)) (q (w 0x6d40ce42df8f46 0x1e8c16b83fc833b 0xe6a16bc2df0faa 0x146416b42df87f2) (w 0x906120854a85af 0x20041cb83b50e21 0x203c17582e905ae 0x84e16f86630426))) (q (q (w 0x90617682ef0481 0x1fac1888509101d 0xbb417480fe85af 0xe74331838c85bf) (w 0x1c42179c2eb05d2 0xb5a179c2f300f2 0x38c39942d78ac2 0xe6c339840905ae)) (q (w 0x158417682e905be 0x11dc115837085af 0x90421882010622 0x10d4408873304f6) (w 0xb5c40183ed0842 0x1dec17782f31002 0x15843f582f105da 0x22c216bc7a3091a)))))))) (q (q (q (q (q (q (q (w 0x82c4fe849b01ae 0xbbc174824107e6 0x1e8c16b880b0ac2 0x204216fc2130f7a) (w 0x10842b584a30b02 0x15344fe840910e2 0xe6c21883f30ce6 0x158417682ef05d2)) (q (w 0x200c3d182d71016 0xac403342d785be 0x17dc30285dd043a 0x21c40b8814b0ada) (w 0xfcc11589fd0936 0xbbc17482410862 0x1c001877b100e 0x74410987eb05da))) (q (q (w 0x181410e42df85ae 0x5c40a585530bee 0x126c43885450a96 0x19c433688991336) (w 0x200c399842b0812 0xb7c04287d512fa 0xc17782e91016 0x84c3de82ed000e)) (q (w 0xb7e40882d703a2 0xb7a179c51705ad 0x274a16fc2d70a2e 0x9942c080bd086a) (w 0x126c438813b0946 0x19cc105854d13fa 0xe6c120843107e6 0x1f5404282f31016)))) (q (q (q (w 0xb7c17682ef05d2 0x52a1b8c2130f7a 0xba424d887102e2 0x744109800305de) (w 0x145c405400385ae 0x87430b85f90006 0x10c41f9822b13fa 0xbb400382ef0482)) (q (w 0xdc414482d70426 0x17f429081c2800f 0x126c00184cb02e2 0x198444c89c1072e) (w 0xba45ae85450d92 0xbc417682ef05d6 0x152c0b8815c8007 0x126c43884cb09b2))) (q (q (w 0x19b444c89c11336 0xbbc17582e90ce2 0x7441768005100e 0x442002c80d05ae) (w 0xe74105806f07b6 0x1a5436486630a96 0x160425184951132 0x274c20480bd0842)) (q (w 0x144c001854d000a 0xbcc4be880b1006 0xbbc17582e9000e 0x1ef42b482d705da) (w 0xb7c1b882890426 0x146416b40039002 0xc741db40038006 0x165c237400587c6))))) (q (q (q (q (w 0x13ac2a68af0800f 0xb720aec1af07d2 0x70e2648041040e 0x1fba109c31d001d) (w 0x27c3f2421d8792 0x118430a80668457 0x9062b0813d0c76 0xb5e042822b1add)) (q (w 0xb7e02085171175 0x1f8c38683b508cd 0xfe43dc82d70a26 0x1f8418780411176) (w 0x2232174c05d010a 0x2a4c62980ed036e 0x30ec03b807306c2 0x1d4438687e3020e))) (q (q (w 0x27041fd85610a0e 0xa3433689330ce2 0xc04287e100ba 0xa34338866105d2) (w 0x1ce04287e100ba 0x12941e2888717bd 0x17404287e70c62 0x1cc3ed40778082)) (q (w 0x8845e64073810a 0x31540d4834d1796 0x1ee402e839301ae 0x10445d83f9010a) (w 0x6de04287d881db 0x43c3ba81a103d5 0xfe404287b9019a 0xe72087c0411176)))) (q (q (q (w 0x82c0378ced153a 0x43c575826509ba 0x2143dc830f0122 0x24602e836107f2) (w 0x6641ab861d0c05 0x175c5c680eb0096 0x1cbc21480910276 0x1f742b080a30ea2)) (q (w 0xf44210830f010a 0xc02e83610362 0x249428987e3020e 0x6dc3ed837f1a5a) (w 0x3b429380730842 0x10445d83f90f72 0x27ea039c0850fc2 0xb7c03940918252))) (q (q (w 0x28e13f8a7080e7 0x22ec1fc87b900e6 0xb5a076c0850082 0x18c429387d905aa) (w 0x98c05e80d70a1a 0xfe43dc807302a2 0x2143f380411176 0x21403b870c821f)) (q (w 0x10445d85170fc2 0xfe43dc827f0fb2 0xb5c0d4808500e6 0x1de1fc80850f72) (w 0x2143dc8a4500e5 0x3b4087407387f2 0x21403b80730fc2 0x1ce02088bb0a1a)))))) (q (q (q (q (q (w 0x306403bc05306e9 0x1cc021812d0446 0x1dc55940ed8ac2 0x10c09680ed04be) (w 0x3b628b80730ac2 0xe9460c812d00ed 0x3b406b80011ace 0x59203bc0730ac2)) (q (w 0x35c00082630bf6 0x3b603b807307f6 0x16642c186690f69 0x15c3848975076a) (w 0x6ac2b0805d00de 0xb5c08880730a02 0xf444ce87b10a0e 0x3b43d3830f0f52))) (q (q (w 0x3ec02e85610f5e 0x1dc346820b00e6 0x15e2b083750016 0x1a5433985350f51) (w 0x2a6c3d884710936 0x5fc02b80bd04b2 0xc3c039800b12b2 0x15843d780ed0f4e)) (q (w 0x15e09d805d00ee 0x13e46ab8d2512e9 0xf444ce87b1034a 0x82c1ba87a9058e) (w 0x2acc682825f0746 0x1cc02e813b00ae 0x15843d780ed0f4e 0x33b43d4405780ee)))) (q (q (q (w 0x19b44cd85070f62 0xaec21582d7081a 0x1ed405e820b19f2 0x15c07e826304ba) (w 0x1e9c18780730082 0x1dc2b087af01da 0x12743d4405780ba 0x15c0668524821f)) (q (w 0x12ac02bc07700e6 0x32e402b416580e6 0x1cc1ea819980e6 0x6860b2825900ae) (w 0x257c0d080fb1835 0xb5a0d0c07300ae 0x325431c850d0576 0x10407d8d811726))) (q (q (w 0x2f402b895f00ee 0x1cc07e816501a6 0x231c11f41ab8342 0xaec381874117be) (w 0x6c6020805d094a 0xb9c31d866b13a1 0x6c439f8b1f04f6 0xab40f6804100ba)) (q (w 0x9ec0948bde8363 0x20b439b8715094a 0xb5c61382ad0362 0x7ac28680af03da) (w 0x6640d3807d0a26 0x1740d080fd0356 0x3b403b80730082 0x59406980bd00ae))))) (q (q (q (q (w 0x14d449a805880af 0x2f406989210a26 0x1cc07d805d0726 0x11c060800880ef) (w 0x103c67685450036 0x19bc4b5839d18a6 0x19f433d86611382 0x1641e8836108e2)) (q (w 0x248408986930c9e 0x3ec1fc8393010a 0x174187807301f2 0x11c1ac40098006) (w 0x314c676839d0a8a 0xfe4042836108e2 0xc1e8805d061e 0x218c69682128037))) (q (q (w 0x1cc0358d5f0052 0x16621080570352 0x19844e0896b0035 0xb6408a867d0cf6) (w 0x17418783610bae 0x2d6c60b401b87a2 0x11544e283350656 0x16406089371186)) (q (w 0x21243c787410ec6 0xc3c07581a90036 0x123428980090032 0x1ae02b805d0726) (w 0x1d8c02c803b0e39 0xd741b083630e82 0x266c114844f06a2 0x19b42f089c11266)))) (q (q (q (w 0x1ac29a86750ce2 0x3ac0d4826707a2 0x15c02e85130012 0x13a41c240598006) (w 0x18c1b288e30176 0x17dc2e082f70bba 0x2e405983450296 0x126c24a8179016e)) (q (w 0x22644e080e901ce 0x19c433785e10cc2 0x15841fc89d10cea 0x11c402e830f091a) (w 0xaf404840638006 0xb5c42181ed076a 0xa8428682f503d6 0xf8c1ed800f0e2e))) (q (q (w 0x1742158841063a 0x1d6c0ac808104ce 0x1cc02080570e72 0x7fc28682d680d7) (w 0xe7c13240858082 0xc74117409180e6 0xaf442180290122 0x1c5c04282e7055a)) (q (w 0x56402b82670082 0x11c26c408580e6 0x17dc2e08365073a 0x126c24a81710296) (w 0x18ec498887912c6 0x1ac03180c1010a 0x1d6c39c883d08e2 0x6402c8785106e))))))) (q (q (q (q (q (q (w 0x15841fc85130012 0x174187805704ce 0x84a004c00300ee 0xcd4182805987c6) (w 0x1c2401d80c1138a 0x19d420580290bc2 0xa3422c845506c6 0x99c03989371186)) (q (w 0x1dac3d5805d061e 0x15c67c80190ac2 0x1643da403b8006 0x1cc2b0842b0052) (w 0xec561406399f2 0x1ea43a680631186 0x1740048d0506ea 0x3e407d80eb0ac2))) (q (q (w 0xa4021400980e6 0x6a42b087af06ea 0xee004807300ae 0x1ae06985170161) (w 0x1cc07c80fb178d 0x26004803b00d6 0x20d4286827707b5 0x2e4c413809b0a26)) (q (w 0x158407d80090f4e 0x2602b81a900e6 0x24088403b8582 0x95450782aa80d7) (w 0x24039806b019a 0x6a42b087a70076 0x2c24467406b80ae 0x1ac03e8b930076)))) (q (q (q (w 0x1cc0d485610f4e 0x24155407780ae 0x1cc035807d1ac6 0x6a42b087a70076) (w 0x79403b408580ae 0x15843d3806b010a 0x18fa035c0570352 0x1e1a03bc05d06c2)) (q (w 0x322c06688e50136 0x24039821f0222 0x9fc15d864c810b 0x2f40668c950c72) (w 0xedc286811105ae 0x69c0f38043010a 0x1042b0803b033e 0x2402b81a900e6))) (q (q (w 0x137c199408580d6 0x102c17e86730a76 0x1ebc28d830f081a 0x1ec405e805d0726) (w 0x44412a8ab31536 0x10ac2b080730012 0x10c035805719f2 0x9fc0c081870f6a)) (q (w 0x263455981a30026 0x6a403985610222 0x21402b818b0012 0x1b5c25283c48027) (w 0x341c283866b05ae 0x15c133805d0726 0x2462b087af00d6 0x694141827f0f6a))))) (q (q (q (q (w 0x26e2b0807300ae 0x1ec423880770f51 0x1584009806f0316 0x174035830f010a) (w 0x10ac13f87b480ef 0x1dc0d2809b0506 0x33e403580730f5e 0x1de042856100ae)) (q (w 0xbc465857b1791 0x2c2426d811f06ea 0x2acc02b81a90086 0x2142b0801300aa) (w 0x263403b401380e6 0x2402b80730026 0x1ed421580908027 0x158467c828304fe))) (q (q (w 0x1cc004898d00d6 0xb1c1ba402f80ae 0x1cc00982a9005e 0x1272017c5610012) (w 0x1ea41de8d8b00c6 0x24039805d06ea 0x4b42b087b100d6 0x1ac087805c80c7)) (q (w 0x1ed421585610f62 0x87c031828304fe 0x1cc0358b0904ca 0xbc3d7805719f2) (w 0xaac039402f8ac2 0x10c311837480c7 0x15840318255005e 0x15c00480130352)))) (q (q (q (w 0x248c6b1402f80e6 0x4c02b82ab04aa 0xbc01d800900e6 0xec0f48ba68027) (w 0x1cc02b801304ae 0x158421c82a6805f 0x94c0be800900e6 0xdd401780570026)) (q (w 0xe5a004c561005e 0x198444c89c102ce 0x1f340b685350ce2 0x144c5f783610a1a) (w 0x145c556830f0f86 0x1014000836f07f2 0x4e02e800900e6 0x2fbc28b849d1559))) (q (q (w 0x41b7805d0a26 0xfe400487c3080a 0xbe00980bd00e6 0x40433285db0129) (w 0x7fc00d8683148e 0x2fb406280e1076a 0x10402e872d15c6 0x4c1b783ff0f86)) (q (w 0x2ab43e6851317de 0xfe4017850d0a2e 0x1cc00484050002 0xe7404582e48013) (w 0x1ad433083610042 0x4e00483ef0c8a 0x45408d8d1f0f15 0xbe004839a8037)))))) (q (q (q (q (q (w 0x4f201dc00907dd 0xe7c55340418012 0x1344033400f801e 0xfa2021c0090ff6) (w 0xadc45c40578012 0x176004804d10c2 0x822031c00907ed 0x277409b406b8012)) (q (w 0x1b6a039c0090ff6 0x9b414240778012 0x12dc4508432810b 0x1d94268808b81e2) (w 0x1fec09e863b0512 0x12da048c83f0012 0x1d943fd809584da 0x2443e6813d0c76))) (q (q (w 0x1d92048c0090e86 0x18ec3fd8743012a 0x24406687cd027a 0x72c43340918012) (w 0x19c3e6827b019a 0xa9c156849900d6 0x2443f280f90e86 0x8ac09a40958012)) (q (w 0x4f4035863b0f9a 0x2443a180951a12 0x20c204ac7fb0012 0xfa402682810002) (w 0x1f343fd826d00e6 0x3404a820b1ac6 0x2443f287430022 0x240ee40738012)))) (q (q (q (w 0x25600481da8123 0xb9204dc00903bd 0x242dc40af8012 0x2ce004824e8163) (w 0x92a05bc00905c1 0x2412840b98012 0x316004889e8183 0x28aa070c0031329)) (q (w 0x241f540e78012 0x3b600483f281d3 0x171a078c0090d69 0xc31b41018006) (w 0x44e0018914821f 0xbda08dc0030ca1 0xc2de41298006 0x4de00185c0825b))) (q (q (w 0x13209ec0090821 0xc5a0404d8012 0x59e004898082cb 0x10ba0b8c00316f5) (w 0x2421841798012 0x240018b6a82fb 0x61e00486068303 0x80a0ccc0090f29)) (q (w 0x2422041a18012 0x6a6004844a834b 0x17ca079c00301e5 0x2423541ab8012) (w 0x6de00484a68363 0x12c20e5c0090959 0x2410041db8012 0x77e00483f483bb))))) (q (q (q (q (w 0x16ea0f3c00908e9 0x2416e41e98012 0x80e00484068403 0x12e20d7c009035d) (w 0x2406e42098012 0x84e00484c081bb 0x19a110c00904c1 0x2430440678012)) (q (w 0x8ae004838a8453 0x1312049c0090125 0x2402d422f8012 0x92e004831080b7) (w 0x852127c00904e5 0x73210ac0090006 0x241d341cd8012 0x30e00480c284a3))) (q (q (w 0xbfa07bc00901ed 0x2402442538012 0x241d840038006 0x8600480208093) (w 0x3920d9c0090365 0x2409540e58012 0x92600482488257 0xcfa03ac00900e9)) (q (w 0x2407f42558012 0x95e004829681ff 0x4d2118c0090461 0x240a641358012) (w 0x4c60048130829b 0x8720aec00902b9 0x189c05940098012 0x1342d6821d8076)))) (q (q (q (w 0xefc082425d8f9a 0x5a628e8168820b 0x33fa10dc21b0985 0x19140d080b703fe) (w 0x184401d42618076 0x44e096811284e7 0x9de0d58acb12a5 0xa060f980790129)) (q (w 0xa0e619889901e1 0x12ba144c2ad00cd 0x68435b8177055e 0xa3602080c303ba) (w 0x15c0178541066d 0x15e13880c70456 0x8ae3a3827b10d5 0x8ca138c3651645))) (q (q (w 0x9d42ac80b5041e 0x4dc09485dd055e 0xa5205ac14b0bee 0xe1a025c2930096) (w 0x11c4158889912d6 0x68407880ed03ba 0x2134430894711fa 0x1b0c3fc41298f26)) (q (w 0x52e09685c4826f 0xba107c00304ad 0xea0f0c30f03c2 0x13c3e642338c4e) (w 0xa5613381dc809f 0x13214bc32d0531 0x8cc4e442b78a2e 0x1da407b87648467))))))))) (q (q (q (q (q (q (q (q (w 0x8ce0a2823281ef 0x21aa15dc50d0099 0x191401d4197832e 0x7ae0f5804c8583) (w 0x172c08d42c783da 0x514136821c8237 0x26c210ec0bd16ea 0xf8443242d58652)) (q (w 0xab4228854d0b36 0x7400f817885af 0x67e0cf804c803f 0x1320edc2b103b5) (w 0x13c05242dd8a26 0x5ca027c0631336 0x18c46f80410c76 0x19a0b9c965014b))) (q (q (w 0x17d40a642df8566 0x26c1b68090829b 0xb8613d84b68137 0xb9623f848107b1) (w 0x53216fc2df0e9d 0xb9e15882af03fa 0x1d3c3e682b304c1 0xb9e173807484c3)) (q (w 0xba608a84c70f25 0x65e30a826f032d 0x29a409d826704ed 0x3644f78bcd1ae2) (w 0xbae28c804c84ef 0x251c137898905cd 0x21143c587c9042e 0x235c020863b10b6)))) (q (q (q (w 0x33c410042e781da 0x1b4c2ad828b09aa 0xabc15885cb0d66 0x1352100c0ed12d6) (w 0xa0a0c8c1910376 0x774100817502d6 0xb2a0ddc47100ce 0xb6c2c783e5037a)) (q (w 0x806252827504f2 0x1d0c39d87270e7e 0x138c1eb427584f6 0x31043f640bb8176) (w 0x263c100824a84f3 0x217429a88408403 0x7861b081e08597 0x2ba176c2070759))) (q (q (w 0x2952057c26b03fa 0x6441c341fd84fa 0x21920c8c4710376 0x217a052c849014a) (w 0x64409442ef8c32 0x6460c987628253 0x6ba178cb991045 0x128c0eb41af8a9a)) (q (w 0x24420183530276 0x1f6c29a87d683af 0xc4d742f38fc2 0x8c422382988007) (w 0x84601d85d50422 0x4940b880f30435 0x136427283670422 0x1dbc3e2816d04ae))))) (q (q (q (q (w 0x51c09f80630d4a 0x223c411413f8f92 0xc605416d903a 0x4e609c87668007) (w 0x13202bc42b00ad 0x564026415182a2 0x206040804c82b3 0x6b2043c1d1010d)) (q (w 0x69c02641ad83a2 0x56e0ad804c834f 0x13203ec07d0099 0x74428d41e583ca) (w 0x86e0e884848423 0x25ca118c1d112b1 0x7443a5429983a2 0xbfe0e88b7885ef))) (q (q (w 0x2b3a182c1d10d19 0x306c026431183a2 0xca60e88aa4863b 0x89a195c1d114b9) (w 0x744222422783a2 0xcde0e88d8a8667 0x1c1a19fc9230099 0x74436e434583a2)) (q (w 0x3460e880d0869b 0xe221abc1d10ab9 0x27c026435983a2 0x54e0a9804c813f) (w 0x93a109c1d10425 0xbd4026424f83a2 0x6ce0e881b285eb 0x4d21aeca0f0099)))) (q (q (q (w 0x4026413583a2 0x1760e8805c8003 0x1320e8c1d104b9 0x9dc02640a38146) (w 0x13606c804c84bb 0x81206cc3d102b9 0xab40d0415d876a 0x9de0ff870c840b)) (q (w 0x1f4c4a385070fca 0x1fdc0b1823286cb 0x262402142338486 0xd94283823304de) (w 0x23c27b404385ba 0x23e3fe87e70ece 0x29cc54540438086 0x602119c5870b0a))) (q (q (w 0x30404981170196 0x6720c0c14508e6 0x1f842298473008e 0x1e2c2f740478ee6) (w 0x11c10b82b10302 0x263c057824b045a 0x1844020863b03ea 0x3b44b5803b0c4e)) (q (w 0x120c23e85468303 0xd96136872e833b 0x263c0578269008d 0x1f4c3f2813103ea) (w 0x1844020863b0fba 0x10d411940478076 0xdb443f836e86db 0x5144e480c104ce)))))) (q (q (q (q (q (w 0xec31382430fee 0xdc610b80ed12d6 0x604133836d06dd 0x6742b482430496) (w 0x27220c0c0ed12d6 0xdc40c085ad0ef2 0x90c2888047042e 0xec31385890992)) (q (w 0x1d1a021c04305ba 0x10431d896514fa 0x40c03580248303 0x1fc436a875286db) (w 0x12c09643718ffe 0x16c06080930196 0x16b41b782b5087e 0x6041b688690f26))) (q (q (w 0x1844020863b0486 0x67401d85d50c4e 0x3b44b58047042e 0x1324023821706e2) (w 0xb7401d85d50086 0x49407989788087 0x141c02140478286 0x7fc0ee40438a1e)) (q (w 0x5ac08a814c8097 0x7744e482b1055e 0x67401d862700ce 0x16e10b80ed12d6) (w 0x189c2ea818308f1 0xf62049c2b50c8a 0x28cc0be40c183ea 0x1f6c12583d104ce)))) (q (q (q (w 0xb3c23740cb8fca 0x2bc134824c829b 0x1cba0b5c24b131e 0xd943e9418380d6) (w 0x1f94081898e849b 0x93413b81dc856b 0x9de173885c849b 0x2740fc82af0295)) (q (w 0x77403381150292 0xec31389c9134a 0x3b44b58217033a 0x276020863b015e) (w 0x4a442d414b84e2 0x18c35289fd0f26 0x3b44b58217033a 0x217c232871a8253))) (q (q (w 0x5b40cb814a83f3 0x152c03186a50486 0x10c076896b08e2 0x9343e9414b842e) (w 0x10d4032416d8fca 0x154c185811a80cb 0x1943fe8a670282 0x139427183c707ce)) (q (w 0x8a403d854b0a9a 0x1fb43fc82070876 0x90c3bb87f70ff6 0x25ac10b819d13fa) (w 0x267c279407b81da 0x99c279411b8086 0x50602184350466 0xdbc29a80c70e81))))) (q (q (q (q (w 0x216441e811b0282 0xbc3398243103e 0x10c076896b042e 0xce413883168237) (w 0x299c0d5809d0292 0x1b3c2ad826f0706 0x27f42e285eb0be2 0x2bc0ce80630d4a)) (q (w 0x11c42a580410c76 0xabc10b80ed12d6 0x364c3be41418562 0x11720a4c1170f0a) (w 0x10431d8075051e 0x85c021803b0baa 0x33b420a851e832f 0x5240cb814107f6))) (q (q (w 0x25ac4fe824304ee 0x10c03186a501da 0x127c04e4141842e 0xdbc28f8ced04e2) (w 0x151c1e3854d00ca 0x25ac12184710a96 0x85c03186a501da 0x194122805a80cb)) (q (w 0x1ec2c4811b0282 0x16e021816d05d6 0x218409484d100e9 0x18ec2c4807b00b6) (w 0xbac0b680430082 0x1fc40b787f880b7 0x1fdc3ff87fb0fda 0x90c0a5827680eb)))) (q (q (q (w 0x1ec03281f880f7 0x1a941758075014a 0x5b4021805b00c6 0x1941b6804e80cb) (w 0x90c175805b00ea 0x13e02180630d4a 0x61430f83b50691 0x17ac10c84d680b7)) (q (w 0x6d400f806581c2 0x1184134809b098e 0x4c40a284a50952 0x107c3f187d30fca) (w 0x1dcc3ee87e1020e 0x1844020863b0486 0x3b44b589fd0076 0x302a03ac04f0086))) (q (q (w 0x81c236818d0a46 0x90c3fb87fb0ff2 0x29f4021874080f7 0x1ec020863b10c2) (w 0x18c352804f00ea 0xec30880ed13fa 0xb6c4e4409d8086 0x85c21e8145031a)) (q (w 0x2bc02384c6814b 0xabc15880a510b6 0x64c273843d05d2 0x85c0ce807b013a) (w 0x10431d824300ea 0x27f401d86270c22 0x18c35280ed12d6 0x11e2c4804f0086))))))) (q (q (q (q (q (q (w 0xec308807b0fa5 0x18c35280ed13fa 0x1f5a03ac04f0086 0xe541d5806f0752) (w 0x14bc04d830706b6 0x1fa40a289af145a 0x1f8408387e30fca 0xec30880410d6e)) (q (w 0x18c35280ed13fa 0x11c03a804f0086 0x10c0c0886080f7 0x1ec0238075009e) (w 0x64c05282ee813b 0x1ec04e80e1842e 0x189c0278075008e 0x22023c03b0c22))) (q (q (w 0xadc023404f83f6 0x1fc443f80d880eb 0x27608b82e880f7 0x1d43fc81fb09cd) (w 0x8ba06cc16d0086 0x218208bc86103ea 0x674020863b02d6 0x274076896b042e)) (q (w 0x168208dc03b0c22 0x137c09680a1035e 0x17141aa8143008a 0x2bc45584c71172) (w 0x10435b863b03ea 0x274076896b033a 0x139c0c9803b0c22 0x10f415882af055a)))) (q (q (q (w 0xacc3b28989042e 0x90c1208117008b 0x10f2050c0410c76 0x2842b4811b008a) (w 0x11c246858901b2 0x5b410b804300ea 0x21840b98864808b 0x3b44b58217033a)) (q (w 0x50c0798842808f 0x21a405784c7024a 0x10f430c82af0562 0x274023819309ce) (w 0x85c0ce804501b2 0x1844020863b02da 0x1d4076896b0076 0x133c1cc40458086))) (q (q (w 0xa040778079076a 0x1d64328723008f 0xcf2050c2bb0089 0x90c0b189c9028a) (w 0x28401d86270fa6 0x3cc3ad40af808a 0x50c0e981250966 0x85c4e4819d022a)) (q (w 0x3b44b5803b0c4e 0x7c438684b7055e 0x124c033863b03de 0x9bc0508041128e) (w 0xb0a047c08f015e 0x2b3425a40af841a 0x6e40f880ae81b3 0x189c03381dd0172))))) (q (q (q (q (w 0x7bc23940af8076 0xae428240ef831e 0xe1c03381dd015e 0x1624022851d020e) (w 0x5143ee87730ad2 0x3bc076896b13fa 0x1f84047803b0c22 0x142402187e30fa6)) (q (w 0xa047c0450142 0x1fdc1038193028a 0x1a944fe87770ff2 0x25ac10b819d00c6) (w 0x3cc41d400381da 0x74c5a484b3015f 0x4540a28143055e 0x189c4e4806703ba))) (q (q (w 0x25ac10b819d0076 0x23c050800301da 0x1d02077c0430b12 0xec3138611014a) (w 0x7405740a584da 0xb6c09288b90352 0x64c261843d0562 0x9ac05288590f16)) (q (w 0x67400180ef04d2 0x18442c48043042e 0x23c076896b0076 0x7602285090142) (w 0x302a047c4351275 0x81c001843d0b1a 0x18c35287f90132 0x2940494003842e)))) (q (q (q (w 0x49c3ff409390b2 0x10437487d30ff2 0xbc33f803b0baa 0x60a04cc043003a) (w 0x26604c801d0206 0xc070809310c9 0xec31386110132 0xe0508043003a)) (q (w 0xe00185090089 0xbc33f829105b1 0x18c35280ed12d6 0x18c4025401d87a2) (w 0x10e3e987e50e1a 0x10d421b81050299 0x1eec0b182de808b 0x802049c0030f72))) (q (q (w 0x2ac17f409992ca 0x28606b88bf060a 0x2c006837900d1 0x25e04b8170814b) (w 0x1eec3e681630495 0xda2055c2eb0006 0xeac10d40af8756 0xeb41ad83070752)) (q (w 0x1ff41038193034a 0x1f4c3fd87f90fee 0x27f402086b70a22 0x2162070c2eb01da) (w 0x21243f188610132 0x184404e80410d6e 0x110c01b40998076 0xde02189dd049e)))))) (q (q (q (q (q (w 0x1d9a077c2eb01c2 0x219c0fa80f38886 0xbac07080ef0fce 0x1f8404b877481c3) (w 0x6d445c81950fba 0x93c1098099045a 0x277404a8d27026e 0x384037807f03be)) (q (w 0xbac01d86110a22 0x25e05280aa80ff 0x2661258d4d098d 0x1fc04b803705d5) (w 0x130c1058098806f 0x1f9c4338d2710c6 0xc940758097006e 0xec308807f01a6))) (q (q (w 0xde055851105d6 0xc14075820b0985 0x1bc1a1407f8222 0xde2858036812f) (w 0x9ec17084930e09 0x76a052c0410c76 0x263c1258611055e 0xda055c1f50076)) (q (w 0x4fc3e140378a2a 0x26d43e581f50352 0xbac00187bb0f9a 0x944050852681c3) (w 0x26c2a6828b00de 0x2aec09d8be5098e 0xc8c125898f04ce 0xec30880e10722)))) (q (q (q (w 0x313204dc03705d6 0xb44133806f15b6 0x7d4066803b0496 0x3fc19a80f481df) (w 0x149c05e814700e2 0x6a445c83070662 0x1c3c1d480a100fe 0x1844082809713ba)) (q (w 0xeec1ad837d0ffe 0xc8c0e1825504ae 0x1eec3fc81370fee 0x1f4c3bb87f30ff6) (w 0x1c617580370006 0x144400180e10f71 0x35c065852680ff 0x2aec11382ff02fe))) (q (q (w 0x4c4083826701de 0x144403882eb0fca 0x25e01b807f0646 0x20fc69484190ec9) (w 0x144403882eb0136 0xdc03f8391012e 0x1c415a82ea806f 0x4d203fc0370a22)) (q (w 0xbac216863b0206 0x1fc01b851100e2 0x2aa01bc5150a16 0x2f32038c2b30322) (w 0x13406b8aeb02b6 0xc7c3eb407f806e 0xc0558097806e 0xdc40c877d0fae))))) (q (q (q (q (w 0x1eec13087b88137 0xb743fc40a18006 0x3c444c823f0157 0xdc3f687f70ffa) (w 0x9743fe40cb8a4e 0x1c12070c0370fee 0x3840ee84b703fe 0x2f3453482670086)) (q (w 0x28402680d713de 0xec32280f11132 0x18343864043806e 0xdc3f387d70fc2) (w 0xd9c18a80b4809b 0x299c05d81bd0772 0x163c0d083e5003a 0x7fc0f484710706))) (q (q (w 0xc389881f102e 0x27044b08063006e 0x1294439803b0c8a 0x179200ec0f11132) (w 0x129416e801d047e 0x76078889912c2 0x7439081ff01e5 0x7fc4a781a0803b)) (q (w 0x13400e871b016b 0x2cb200ec0f112c2 0x2742026c81705e2 0x13418782cb163e) (w 0x74065404d8626 0x25ac021852706a2 0x1cc575401d81da 0x4f421587428087)))) (q (q (q (w 0x219c41f807f0a4e 0x74039882110b6 0x1c2a00ec0370142 0xacc050c1a103fe) (w 0xc3dd87b90e9e 0x1e1c29a877e8177 0x1b416b81ce8197 0x296c003817903ca)) (q (w 0x71c09d88bf05f2 0x1604183834705ba 0x23dc6b880ad007a 0x255c51484ff083a) (w 0x35c00881fd002a 0x104374843500fe 0x772003c0a3006e 0x7fc5ef8421112a))) (q (q (w 0x1f5c3ed870d027a 0x10435b80370fa6 0xed410180aa802b 0xdc3f687f10e1e) (w 0x1c4c18c822080db 0xacc04540a3806e 0x160a045c7170e0a 0x1bc251826712b6)) (q (w 0x7fc1048bdf03ba 0x10435b863b0116 0x1c5a055c0150146 0x2f429a875b069e) (w 0x5403680a30156 0x19cc05d80070a4e 0x22a003c01d005e 0xc3e480d7016a)))))))) (q (q (q (q (q (q (w 0xec32287e10fee 0x21641848020802b 0x7fc1da82dd051a 0x15a400a85270e36) (w 0x20743c587e10fee 0x74003883b006e 0x2f429a883e800f 0x21840bc813b0086)) (q (w 0x149c33982dd0cee 0x208442d807f005e 0xc00387cd00e6 0x12441a94007806e) (w 0x1c3c68081b10366 0x2f3401a8aea802b 0xdc06b80d11362 0x8624881b0803b))) (q (q (w 0x1fec3f680150fed 0x12440484015806e 0x1c345ef807906a6 0xd601b87d70fc2) (w 0xd4c0488021129d 0xacc38280a300f2 0x84c4ee8961006a 0x3c44778661002a)) (q (w 0x5410984d1000e 0x1c07888ef0cc2 0x75a00ac2b7000f 0x1c4ee870f1a02) (w 0x25841c686630fda 0xdc00a80f111de 0xf0c287805c8043 0x1f9401b800713ba)))) (q (q (q (w 0xb94038898e806b 0x10e078896103ea 0x10c38680470fc5 0x8404e850f0136) (w 0x198c003848d0006 0x3c44778961071a 0x1e00a8035002a 0xdc3eb8c370fc1)) (q (w 0x862848006802b 0x1d8a01ac2bb000d 0x1d5a021c71d08be 0xa4a023c71308be) (w 0x1c1415984b71142 0x10c0c980470502 0x175430880410c76 0x78a02ec0370076))) (q (q (w 0xc6422b406d806e 0x1c601b80971a1a 0x1fe38686310509 0x1b6003850700d9) (w 0x1f843f1807903c1 0xdc3eb870d0fb6 0x64c14087028117 0x22c0238043014a)) (q (w 0x74293806d0a0e 0x24c01a8007006e 0x1fe2036c03b0c22 0x7ec2878137052e) (w 0xdc3e987ed0fe2 0x1c5c20c87048117 0x24e01d86110502 0x24c0c9850f0085))))) (q (q (q (q (w 0x1b4045807f008e 0x18ec2ea89c10cfe 0x10401d80f1005e 0x3ca021c035006e) (w 0x1f9c3fe872103e6 0x1cfa021c0350086 0x11e39a87390a6a 0x1f4a036c579005d)) (q (w 0x4a027c037009e 0x1f8c09e830f01c6 0x1f6c3f082f30e5e 0xbc33980370e1a) (w 0x1fe0dd87628027 0xacc0d081f30e15 0xc3dd87b90e9e 0x8e41134003806a))) (q (q (w 0x1c26685850656 0x1d7403f87608117 0x2704020863b096e 0x2f4036407f81e2) (w 0xdc04582630842 0x1c283804e8127 0xdc03887d6809f 0x2f402e801280e3)) (q (w 0x13c293842100da 0x141c0388003003a 0x25e01a8037000e 0x22c133807f0025) (w 0x141c038801b012e 0x15a4003851d0b12 0x13c29380f11132 0x10c01a8003003a)))) (q (q (q (w 0x128c02e80148027 0x141c128854d0b06 0x1b405e825f0416 0x22c04984210276) (w 0x4c081806704ce 0x226400e8527009e 0xdc01a800701e2 0xe01080030086)) (q (w 0xb140014007843e 0x5607d80028027 0xa00dc2a10005 0x3e4001401d853a) (w 0xd615280028043 0xa01bc2a90005 0xaac0014043854e 0x1761518002809f))) (q (q (w 0xa036c19f0005 0x88c0014071834e 0x22e0d1800280ff 0xa049c29f0005) (w 0xbdc00140979242 0x27658180028137 0xa051cb570005 0xc4400140a596b2)) (q (w 0x2b658480028157 0xa05acbaf0005 0xe8c00140bb873e 0x386199800281a3) (w 0xa071c3370005 0x257c00140ef867e 0x3d66c0800281e7 0xa07ccd770005)))))) (q (q (q (q (q (w 0xd1400140fb9af2 0x41e52580028207 0xa02fc05f0005 0x14c001411586ae) (w 0x45e1ac800280a7 0xa04fc09f0005 0x1284001411b98b6 0x49e0a78002824b)) (q (w 0xa094c5010005 0xfc00140fd81fa 0x4b61af8002807f 0xa098cad70005) (w 0xac00140298052 0x4d617a80028057 0xa09bc1c90005 0x4001413d86ba))) (q (q (w 0x4fe1f180028003 0xa0a0cd630005 0x1640014005800a 0xe007800280b3) (w 0x3e3dd80a10f99 0x28613f815101f9 0x1efa0a1cb5f071d 0x51e3e487c31b26)) (q (w 0x29605281430069 0x3f20a1c20b0085 0x1b40f283b704fa 0x1409e40a18142) (w 0x6fc3bf400580da 0x5407580f9012e 0x204088406d8042 0x32c31c414981a6)))) (q (q (q (w 0xfc07781408197 0x28416681108297 0x3cc18e40a180e2 0x1f4415e80b081e7) (w 0x1f2a0a6c7bb0e9e 0xb040a64147828e 0x5466c682ec829f 0x2320a1c2ad0285)) (q (w 0xc0201eca85007a 0x2a14046803d07e2 0xd2c560403d886a 0x123c52d82fb0b7e) (w 0x1dfa01ec435007a 0x1c3a046c64f0a86 0x56e3fb87ed1ab6 0x9e058806b004d))) (q (q (w 0x9b403581430091 0x20408880bd008e 0x62c09e81470246 0xbc339836f0262) (w 0xbac00080f11382 0x62c091404985ba 0x11c027800f00d6 0x4b405e80a7055a)) (q (w 0x270401786730222 0x9c0a3400f81e2 0x13c021818b055a 0x3c44e0803b0c8a) (w 0x82c02d851e804f 0x3c037815b004e 0xbc331804900e6 0xbac16e80ed12d6))))) (q (q (w 0x1cd2007c00106de 0x3a013c63300d6 0xf440be400f8576 0x207440b881f08e2) (w 0x1c5c24f804a808f 0x10940894049907e 0xdec1b187410852 0x1dc16c832d0ca6)) (q (w 0x864023804907a2 0x642a682510232 0x62c049813d071e 0x3c44e086730042) (w 0x24017867f07ba 0x3b44b5835101d6 0xdbc00782dd05d6 0x23c1350002)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761326),(1,9334876754598251790471),(2,1121496924006006830),(3,12282405043),(4,1053959974373818394),(7,126456052269102),(9,16980091061),(10,1269899),(11,80273610948624),(13,12013887643),(14,12685041819),(15,58830784421895),(16,1269907),(18,1761304),(19,1135020361030049847),(20,16980041901),(21,117661637206151),(23,428),(24,13651644583307548966928),(25,14161666199),(26,12617924778),(27,12617859226),(28,626472924403049029917168238768),(29,432),(30,9298280541413661401294),(31,136901480046743),(32,413),(33,12617924762),(34,1139547610359193807),(35,9335133491663654445102),(38,103372308198056930239504406),(39,11946770586),(40,111230030404710047253266479),(41,139100503212171),(43,66526292402201),(44,136901479989383),(46,103366039781530),(47,968375087236604039),(48,1558296054712688666),(49,416),(50,276878198151845932704339443063459993365985138363875334),(51,4362567736),(52,7896138809285666750528),(53,35738154885145),(54,927826744383086699),(56,11476754478),(57,16107331696),(58,61151262878705704500136865809476100143),(59,50583642497050),(61,9187298251672589361202),(62,9597706286),(63,12282388627),(64,9597673518),(65,100617260679225),(66,11806208971389616201745),(67,927820147581829167),(68,827016490277705031892076732430),(69,11611234443),(70,59487699464736922941380489407607218263),(71,1139547611097391288),(72,1360113478899384334),(74,1360113478899417102),(75,10402971738),(76,747771098652333547635289219114),(77,128657021624367),(78,139104932823221),(79,131953677172782),(80,1121496924006072366),(81,100065961099318),(82,76473413581726354997870762),(84,5387070839943407796271),(85,9335106441476708581423),(86,100616455241875),(87,932323193627697223),(88,175926223011888),(89,1396146674501730326),(90,10402971712),(91,175926223011896),(92,1396146674501828646),(93,100617327837352),(95,309519165923766788373600247825),(96,13577312604388730609711),(97,62129386946608),(98,68723839205405),(100,16174997528),(101,846820507706544108997773549590),(104,828762948294205575),(108,2434166482744992814041768730624034),(110,1441290435330703408),(111,118209782169735),(112,1035946124077326383),(113,76473191860486407596326959),(114,138546585796668),(115,1441220604597829661),(116,544983387359035417),(118,420),(119,10067468334),(120,424),(121,101167351808046),(122,136349844815992),(123,138555110064156),(124,10402971676),(125,131951798304880),(126,136901547188390),(127,47834259308566),(128,1823976541990764550),(129,1053940179675463727),(130,1139547610359144655),(131,103366308298922),(132,139104395567159),(135,1824012830304206920),(138,9335106444225487724591),(139,1053945678844493871),(141,12617703571),(142,91819019944070),(143,94018043199622),(144,98416089710726),(145,13356496678136182210602),(146,129204831338635),(147,16980222125),(148,15772123275),(149,136351656190000),(150,103364428980366),(152,100066967896210),(154,16979959854),(155,118209782005824),(156,1693489807722471452),(158,94018043166766),(159,136901480063111),(160,100617327558790),(163,109416420787291612588195882),(164,100615649812526),(165,1121496924542779438),(166,1441290431437914160),(167,138550679355440),(168,886437612311621326650190274624),(169,792727004248072238),(172,100616522227758),(173,100953792367899093965996046),(174,100949475383917387656323089),(175,12765709898994048802842),(176,247615513981987629636415406086),(177,16644489273),(178,309521583996843522005055995938),(179,616564265231091863081573466134),(180,111230473617463475878625327),(188,58830784872486),(194,100953940049993599566864398),(195,4612194984014454849553),(196,139104932765880),(204,563012083009585200),(205,7600716159789226647567),(208,4362567728),(212,26391433527334),(214,1053936882281431087),(217,1360149213027287054),(219,1441288232414748720),(223,4612167953620597448730),(224,111230326070596812241633328),(229,50583642456090),(230,32342566095827116572925966),(232,72544035498868365467181078),(236,1139531664219070610),(238,4362534960),(241,8634112172071934492719),(242,94019452526638),(243,68727597793372),(245,792727004046802990),(251,34155954825249060334985233),(258,12684107824),(259,128658296299584),(263,2515283741154743727621145616498722),(264,1080992568866095151),(265,131945757900847),(266,264950301936689651470370619406),(270,64985334342549956213530671),(274,100067639189650),(277,1135043453861240889),(279,11807033228536776048688),(280,1035920284480225327),(282,968354193495605302),(283,103916131229846),(285,80273946320960),(286,806229005225246854),(291,118207634554944),(292,8486430115488411803690),(293,62126769504303),(295,131945757868079),(296,1053968764427231282),(297,9335043359741347110937),(313,303),(314,7464521014880481663909830957965369),(316,113257281626176),(320,11142189240628413808657),(321,58830852251686),(324,12684107832),(330,12415672368),(332,101716705247279),(333,1135035756072116315),(347,1892398),(349,1974318),(355,765703205647949870),(356,14228750536),(358,100616790794378),(359,16980353224),(360,130872972157190267312922638),(361,68723839311888),(362,1040449721490096263),(364,1558295504688332826),(366,1925166),(369,14564384972),(373,1695790),(382,16174973137),(384,9187577558973267239112),(385,16711885004),(390,1139547609419415733),(397,108203325476540737525309487),(401,136903090692231),(402,113809789468807),(403,118761685901447),(404,9187564044321865908271),(414,16174071872),(416,544971292194054161),(422,8486326530504804917295),(424,24832032869),(437,9335174029561348718773),(439,14362787926),(443,12618694462033774731286),(444,118211393020039),(448,132505916866772),(454,3506223),(464,118761685377159),(485,13208350699117684908079),(487,292764215503167505),(489,1121528812863676616),(494,104580717400733504317603866),(495,9187564034978970435768),(548,1558296054712647754),(550,1558296054712582170),(553,463901001410535438),(561,1121523313157791913),(566,108207494967663784039546927),(583,9187514494833112236232),(585,35737886384145),(587,463901001343385614),(591,6040264759),(605,11807051246225968267311),(621,16644513965),(655,111834272426525270594928690),(668,11806479219254303776797),(691,1135041810701648007),(726,8855473083357954695207),(735,1135044010866090200),(737,1053968761340035110),(742,37783101309053562094321711),(756,127008090284167),(776,3547439),(787,3547447),(789,76171514195260712118837398),(796,1035908187906162790),(802,3547457),(803,1080944184179867760),(807,1053922586415644778),(817,3514703),(825,3514711),(831,3514715),(841,80273610948632),(843,1540367417841549334),(850,3416427),(861,972895730502393991),(866,131955556991122),(867,139104865886413),(952,819735405792378934),(959,927821796849270862),(1087,100061397123095),(1092,1035927973007777808),(1100,3481959),(1119,118209782169742),(1120,11437526296992653131814),(1127,963850593868234838),(1138,1134987379708313724),(1139,80273610948672),(1143,3481903),(1147,1135044010866049236),(1167,824241204979908742),(1181,1139547611097399480),(1187,66524816007216),(1205,3449203),(1220,544997681681326127),(1223,62126769537071),(1244,139104597278781),(1262,16106528815),(1264,12766200854575015526426),(1268,118211392749703),(1278,3449191),(1300,136903627784342),(1306,118761685434451),(1313,131955691233486),(1321,118761685926023),(1323,8486475169637500305608),(1325,136903963369680),(1342,11806425149669825175577),(1346,14430118089),(1404,1135044011470029001),(1414,68725718605888),(1429,76473708756678421285077164),(1444,122105197422654854925770786),(1481,100615448510550),(1502,9335106460720444039306),(1510,8486470661086043586694),(1520,16443400338),(1528,968374534997622918),(1538,12765628834750780792858),(1548,1040432681274458250),(1574,100615649910926),(1593,12618117932005862875158),(1597,7674777890850203615367),(1604,1135044010865787060),(1611,98967590600728),(1623,1819518574713471015),(1659,100059920670736),(1664,113253993013263),(1688,113255737843727),(1700,113809789468811),(1710,827018908129880212049360511023),(1736,8486470661088258179206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521467 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x325c34981ed02a5 0xab4009806b0162 0x11c01d8645014a 0xf740108015026a) (w 0x3ac004802f0cfe 0xdbc00782dd05d6 0xd8414d40478002 0x39a024c07705b2)) (q (w 0x124421875b093e 0x1914017867f004e 0xaec02340278076 0xdbc1ee8009004e) (w 0xbac017867f01d6 0x3e00082dd001e 0x1fc43a981bf0ffd 0x472023c7f90fda))) (q (q (w 0x1e040b0404b82b2 0x11340e58335102a 0x19fc22882cf00c2 0x5443fe405b805e) (w 0x1c00e8b2a80c3 0x4440f280ac803b 0x52403882cd027a 0x1c6027806b801e)) (q (w 0x1840d082ad006d 0x9640f582eb03da 0x1c40a080ef00fa 0x524078889900d6) (w 0x186000800f05ba 0x12c00d82cd04c9 0x3c03080150042 0x3d404688ce8037)))) (q (q (q (w 0x98a035c021002a 0x2040f581ed052a 0xbac004806b01a6 0x416e80f11132) (w 0x12c00d80eb013e 0x3c03080150042 0x52c007401b8576 0x524050804f0036)) (q (w 0x2e4a030c00f0036 0x1ae05e80d30196 0x5040ee8081058d 0xbc339806b04ca) (w 0x3cc002804b04ce 0x5401082eb0012 0x6c16e806101d6 0x1fc2000c00f0002))) (q (q (w 0x2002c7ff02be 0xc6c3fc4001856e 0x3e3fb87fd0f76 0x6e10682690171) (w 0x125c0ba818f01b1 0x23bc04a404b88a6 0x1ae037806181e2 0x192038c20f02f1)) (q (w 0x7544a381dd02ee 0x27f41e5896b003e 0x6c038818f01da 0x7e01d8627028a) (w 0x2cc10c80230201 0x2d24025826f1182 0x6c00f809103ea 0x65401d86270c22))))) (q (q (q (q (w 0x27f41e5833b00e2 0x6e0a2817901da 0x210c4358c730e8d 0x8e13f8462803f) (w 0x4fc35d85670601 0x344131404b886a 0x45c0038b2a80cb 0x4e009836a800f)) (q (w 0x2da038c4fb0a75 0x99c5f082cf1372 0x2f34032841b0d76 0x2132032c02905c6) (w 0x1de23f84810182 0xca4118812f1911 0x46c04c407d81fa 0xab401a818b023e))) (q (q (w 0x2060a08001131e 0x1a046c3790055 0x47c09840078052 0x3ec53e86928127) (w 0x8400a80a3016a 0x1841098d00812b 0x4c4021818b055a 0x8f2021c9dd044a)) (q (w 0x3404cc001010e 0x402180110156 0x4b40c5806a8087 0x4c021406b806e) (w 0x27e04086468087 0x6b2050c2bd0b99 0x40c09882250266 0x24c0678110814b)))) (q (q (q (w 0x24e0928001010e 0x29e00080990205 0xb4405bc23b0ff5 0x191c04088e68173) (w 0x1d0c29c87248103 0x30625d826d0e8e 0x32e08f812100b9 0x382068c0d513d1)) (q (w 0x35c6a48bf10a2a 0x145400740d98002 0x145412581d0801f 0x3866a480bd02c6) (w 0x28c07d89890169 0xa5402f40a381ea 0x514251816681cf 0x1eec3fb820708da))) (q (q (w 0x18e410e8bcc81df 0x3c6284823511ce 0x1aa079c23700b9 0x7cc102406b840a) (w 0x5c06588e701eb 0x7cc01840cb8002 0x40c035820b0063 0xb52080c0ed12d6)) (q (w 0x6a089c0d50042 0x1d0439f872708e2 0x154098401b8e76 0x66c0e686388233) (w 0x29208dc77f0ee2 0x143c6c841198232 0x24c45f80870022 0x141c4ee40938002)))))) (q (q (q (q (q (w 0x4287812d8492 0x26402781338316 0x34040444099824a 0x6843f687ef0e1e) (w 0x18440408129055a 0x2774017803b0cc6 0x24c00085070a1e 0x21e04381108103)) (q (w 0x204044c011019a 0x1ff2040c0010132 0x21fc34b405780ae 0x20628880808127) (w 0x12f414c80390701 0xf4c04782fb150a 0xe600084350086 0x10e0958d0100c1))) (q (q (w 0x214047c8890165 0x277428481470246 0x191431386a50086 0xe40b1803b00c6) (w 0x4440c5808b017a 0x20407181190262 0x296a012c0250002 0x10d42df88f71486)) (q (w 0x30413c81688073 0x53c32286b701ba 0x10e4ee803b0082 0x10a031c45b0141) (w 0xe600080390946 0x124c03382d30e45 0x3bc045c2670087 0xf1c1ef89fd017a)))) (q (q (q (w 0x295c07683c1083a 0x142457c848f065e 0x404084350072 0x1443ff4039804a) (w 0x277425d822f0fda 0x116c10a833c80a3 0x1ffc68087f90fe2 0x1ddc3f987ed0ea6)) (q (w 0x191435b80510086 0xe40b1803b0082 0x9601280010102 0xe64ee80c10299) (w 0x9406d81190221 0x21a012c0010102 0x29a028c011019e 0x9604080250022))) (q (q (w 0x364415685090425 0x247c02a8137006e 0x14645f805101ae 0x239c041828900b9) (w 0x940a0811f023a 0xbf40388302810f 0x62449d84bf02f6 0x8c13f821101fa)) (q (w 0x5743f840238002 0x1fb438787f90ff6 0x198c00382ad0426 0xd0439b4007805e) (w 0x682038c8330e2a 0xab410580318062 0x44402a8037009e 0x78c038804d017a))))) (q (q (q (q (w 0x19cc4b580070a12 0x14c011802f01da 0x61c3fd404d8002 0x1fb43ff870f0ff2) (w 0x44401f805c80ab 0x2440d4806f0316 0xab413380fd0276 0xec10981dd0c22)) (q (w 0x2664ee805500bb 0x99c050c04303c5 0x404c850900fa 0x29e06280f680fb) (w 0x29c412807510d1 0xbc33189dd00aa 0x10435b803b0c22 0x1d628481e280ab))) (q (q (w 0x7cc381827b0e41 0x1b5c09c8043018a 0x10c053c22b0082 0x15403a80710167) (w 0x144043804d00fa 0x2240008081004a 0x3a012c001004a 0x6a42d680450256)) (q (w 0x142c09889dd0316 0x13628a80ed13fa 0x5343fb81450b85 0xec32289dd0072) (w 0x10d420b83070a16 0xcc04080010a2a 0x3c0e84033804a 0xcc0b1850b01c2)))) (q (q (q (w 0x27f46a480bd009a 0x428a80ed0196 0x32a019c0250102 0x9401980db1a92) (w 0x2774035800e8067 0x27f4285804500e6 0x28a2026c51501da 0x142c03940518136)) (q (w 0x1440b18043001e 0x33c07689fd009a 0xcc01280810002 0xdbc03d87ba809b) (w 0x14428a810080a3 0x44055820b06de 0x1c0c074872080ab 0x58c04984930e16))) (q (q (w 0xdbc017867300aa 0x400880ab0416 0x13401980250102 0x144105810280ab) (w 0x402028c0110002 0x402880390a12 0x191402a80330022 0x1341b780810076)) (q (w 0x1eec02b87308067 0xcc0b1804300a3 0x154026836f0002 0x4ec0c581a88067) (w 0xfc07e89dd009e 0x14c6a4827f0a16 0xfe000811501c6 0x19fc07f80af0891))))))) (q (q (q (q (q (q (w 0xf4422d8199017a 0x1d4c3fd8d49005e 0x1fbc05b87f90fe2 0x174026c0690ffe) (w 0x6ca027c50b13ba 0x4ec284807304e6 0x334056806f069a 0xfc027807f189a)) (q (w 0x1a5c3f7403f8002 0x142c59582ad0426 0x14c6a4812f017a 0x4014811501c6) (w 0x36401f802f0ce6 0x13e04080250066 0x134062801f00e1 0xbc33989dd01ee))) (q (q (w 0xbe03887ee803f 0x352405e850b003d 0x36401f804f0196 0x404080250066) (w 0xa1c0d680f2803f 0x97c1a6815709b6 0x1fc62680cd015a 0x36401f801f0022)) (q (w 0x404080250066 0x7e21a83a08023 0x4400681330261 0x2c00080a50a22) (w 0x2da012c011001a 0x44428389dd00ba 0x26428480a08067 0x7c01482670066)))) (q (q (q (w 0xc94006805901fa 0x7e0698111005a 0x141c01d89dd0171 0x34c006811100de) (w 0xb60008011004a 0x78c01b82ad0061 0x1c0d6820b0a12 0x3b44b580290156)) (q (w 0x2cc03a80b6800f 0xb406f802f000e 0x34c1928111003e 0x44005800d004a) (w 0x3d401a40078002 0x2d4090811f002e 0x1c01080150002 0x1c3c0fb87fa8017))) (q (q (w 0x363dd87ed0fee 0x41c04e84690619 0x84c12782ad04ce 0x4b41b7818b001a) (w 0xa402c40118a1e 0x141c3628a290022 0xe4006836e8023 0x141c01d8645007a)) (q (w 0x56c3f7400d8a1e 0x99c315401f9a02 0x191406e801f0086 0x27741c6803b0cc6) (w 0x4400685070096 0x84000850f0216 0x1fda006c0070016 0x3404229836f0226))))) (q (q (q (q (w 0x27740ee87bb00a2 0x4283801182c6 0x7e00680070016 0x9d40178d5d10cd) (w 0x704109824f01ce 0xe3402086630d6e 0x7c287850713ba 0x2c26480010b12)) (q (w 0x592005c00d000e 0x79c15f80c3079a 0x2c3407283b50396 0x1ffc3fe870f0ff6) (w 0x27743bb87ed0fe2 0x314115401f81ee 0x277407b801f0086 0x143a9401f81d6))) (q (q (w 0x2c283801e800b 0x2e0038001001a 0x36327806d11c9 0x7e004843514a5) (w 0x16942f4805b1a61 0x714181824900c2 0x45c01a81270316 0x7c03b8213055a)) (q (w 0x2540098019044a 0x8407589dd0d8a 0x10435b803b0c8a 0x96000800b000e) (w 0x239c4f083c7003d 0x3c408d88ce805b 0xc841e940318c9e 0xce06a8435083a)))) (q (q (q (w 0x21413680c7011d 0xcc1b783dd0036 0x162401285090062 0xb401d86270c8a) (w 0x84005838d0cfe 0x400380eb002a 0x214064836e8037 0x33dc0f9814f004e)) (q (w 0xb400d80430072 0xe3401d867f0c8a 0x2c010801501d6 0x124a00dc0070002) (w 0x9608e80170106 0xa405d8059016a 0x1c01080150046 0x8e00d80010016))) (q (q (w 0x239407d845b017d 0x2d4327877f002e 0x8400a809701f2 0x5460c862a804f) (w 0x7c04580070042 0x3ac362802701a6 0x7e00080070042 0x8c01080150019)) (q (w 0x20b2006c00b000e 0x20ea013c82f0506 0x9c024883d0506 0x4ec10584a30a3e) (w 0x3f402f825f1912 0x10c33f896b04ce 0x4fc069838d01da 0x3428480eb008e)))))) (q (q (q (q (q (w 0x1c00d8023003e 0x2d2006c0010016 0x6e01080150152 0x278412382e31469) (w 0x1c00a80eb0012 0x45c22881d88013 0x1c2c1568c050212 0x19c38e87130e2e)) (q (w 0x4436380090926 0x58c1c6867f0036 0x4005802101d6 0x92008c007001a) (w 0x5400080b50242 0x99200dc0070042 0x94a00ec029003a 0x1c0c390871700b6))) (q (q (w 0x3b44b5835101d6 0x1544420401f800e 0xecc1d7805b021e 0x6140da85a3195e) (w 0x1e4140854d0122 0x96c105851f04a2 0x124c0588267055a 0xbc1a8801f03e6)) (q (w 0x18444b5800900ca 0x3b4331867f0c8a 0x1424363838d0076 0x34c0018155003a) (w 0xa40d6801b0032 0x8400a80eb0022 0x1c00680010016 0x58c02180468007)))) (q (q (q (w 0x17c053802e8013 0x24023804304ce 0xc004801b01d6 0x3ac000800b001a) (w 0x143f74003800e 0x262888002800b 0x1a4c3b883cf002d 0x2e0108015016a)) (q (w 0x2ef41b98c7b0591 0x408b8107024e 0x841128003002a 0xddc077400d800e) (w 0x84c3f8887f07a2 0x434082800d055a 0x19cc022836f0016 0x145407689fd071a))) (q (q (w 0x4c00380010006 0x142c001400d8012 0x1a4308809e8023 0x44006803b0056) (w 0x8400a8515008a 0x1fea006c003000e 0x27f44ee81b7001e 0x401d80ed0c8a)) (q (w 0x3600680090006 0x34007c08d0035 0xc9a006c0030022 0x191401c8005086a) (w 0x2c1c6803b0cfe 0x18c07d400b81d6 0x3e405a864f11ca 0x240058323012e))))) (q (q (w 0x3401080150002 0xc28580070006 0xe406880048013 0xe3401d867f0c8a) (w 0x400780eb0146 0x240068003000e 0x30a16 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h79 h80 h95 h97 h109 h112 h119 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521467 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4079,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1212,Z2175,Z3521⟩,⟨(R u79 Z343 79),(R (R Z1441 u76 76) u96 96),(R u34 (R u18 Z2560 18) 34),Z3741⟩,⟨Z680,(R u98 Z1740 98),Z2799,Z3886⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),Z3995⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1264,Z2223,Z3575⟩,⟨(R u1 Z424 1),Z1490,(R Z2644 u123 123),Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),Z1781,Z2871,(R Z3916 u72 72)⟩,⟨Z1052,(R u119 Z1990 119),(R (R Z3225 u125 125) u128 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z4131 u109 109),(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,(R u82 Z1332 82),Z2281,Z3617⟩,⟨Z516,Z1521,Z2693,Z3832⟩,⟨Z926,(R u34 Z1811 34),(R u57 Z2922 57),(R Z3935 u76 76)⟩,⟨(R u82 Z1103 82),(R u112 Z2051 112),Z3319,Z4039⟩⟩,⟨⟨⟨Z249,Z4158,Z249,Z249⟩,(R Z1391 u123 123),(R (R Z2380 u78 78) u109 109),Z3684⟩,⟨Z574,(R Z1629 u16 16),Z2755,Z3863⟩,⟨Z964,Z1866,Z3007,(R Z3955 u78 78)⟩,⟨(R u119 Z1162 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3439,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4088,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1234 u72 72) u96 96),(R Z2191 u59 59),Z3538⟩,⟨Z357,Z1447,(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R Z697 u16 16),Z1751,(R u127 (R u119 Z2837 119) 127),(R Z3900 u72 72)⟩,⟨Z1021,(R u98 Z1936 98),Z3177,Z4002⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1293 18),Z2232,Z3589⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2654,Z3806⟩,⟨(R u82 Z902 82),Z1792,Z2878,(R Z3921 u76 76)⟩,⟨Z1064,(R Z2006 u111 111),(R u63 Z3235 63),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4143,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1355,(R Z2297 u61 61),Z3632⟩,⟨Z528,(R (R Z1547 u78 78) u96 96),Z2700,Z3839⟩,⟨Z937,(R u98 Z1827 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3941 u78 78)⟩,⟨(R u82 Z1115 82),Z2065,Z3327,Z4044⟩⟩,⟨⟨⟨Z283,Z4164,Z283,Z283⟩,Z1395,(R u112 (R u80 Z2474 80) 112),Z3708⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1663 1) 34),Z2763,Z3873⟩,⟨Z970,Z1874,Z3071,(R Z3960 u78 78)⟩,⟨(R u119 Z1174 119),(R u34 Z2134 34),Z3488,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1242 57),Z2198,Z3543⟩,⟨(R Z377 u16 16),Z1464,Z2604,Z3787⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1764,(R u127 (R u119 Z2846 119) 127),(R Z3904 u72 72)⟩,⟨Z1032,Z1955,(R Z3199 u61 61),Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1306 18),(R u112 Z2250 112),Z3596⟩,⟨Z455,Z1502,Z2670,Z3813⟩,⟨(R u82 Z909 82),(R Z1796 u97 97),(R Z2883 u55 55),(R (R Z3925 u76 76) u96 96)⟩,⟨Z1076,Z2017,(R u63 Z3265 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4149,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1367 u59 59),Z2329,Z3641⟩,⟨Z554,(R u63 Z1562 63),Z2719,Z3848⟩,⟨Z948,(R u98 Z1838 98),(R u57 Z2968 57),(R Z3945 u78 78)⟩,⟨Z1129,(R u57 Z2076 57),Z3335,Z4049⟩⟩,⟨⟨Z303,Z1404,(R u57 Z2499 57),Z3721⟩,⟨Z628,(R u34 Z1714 34),Z2778,Z3877⟩,⟨(R u18 Z974 18),(R (R Z1900 u97 97) u109 109),(R Z3092 u59 59),Z3984⟩,⟨Z1187,(R u98 Z2151 98),Z3495,(R (R Z4069 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4106,Z88,Z88⟩,(R u57 Z1251 57),(R Z2218 u111 111),Z3560⟩,⟨(R u1 Z417 1),(R Z1473 u61 61),(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R u127 (R u119 Z2852 119) 127),(R Z3911 u72 72)⟩,⟨Z1044,(R Z1982 u55 55),Z3221,Z4014⟩⟩,⟨⟨⟨Z146,(R Z4126 u109 109),Z146,Z146⟩,(R u82 Z1323 82),(R u112 Z2261 112),Z3613⟩,⟨Z472,Z1512,Z2681,Z3827⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),Z2897,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 Z1087 18),Z2030,(R u63 Z3271 63),Z4034⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1381,Z2338,Z3674⟩,⟨Z558,(R Z1574 u15 15),(R (R Z2726 u55 55) u61 61),Z3859⟩,⟨Z960,Z1850,Z2981,(R Z3950 u78 78)⟩,⟨(R Z1151 u55 55),Z2086,Z3382,Z4054⟩⟩,⟨⟨Z310,Z1412,(R (R Z2539 u97 97) u121 121),Z3735⟩,⟨(R u79 Z656 79),(R u98 Z1735 98),Z2788,Z3882⟩,⟨(R u18 Z986 18),(R u34 Z1906 34),Z3111,(R Z3988 u96 96)⟩,⟨Z1197,(R u98 Z2160 98),Z3503,(R Z4074 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4081,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1229 u72 72) u96 96),Z2181,Z3524⟩,⟨(R u79 Z344 79),(R (R Z1443 u76 76) u96 96),(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨(R Z693 u16 16),(R u98 Z1742 98),Z2801,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),Z3996⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1273,Z2226,Z3577⟩,⟨Z429,(R Z1494 u95 95),Z2647,Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),Z1782,Z2872,(R Z3917 u72 72)⟩,⟨Z1057,(R u119 Z1996 119),(R (R Z3226 u125 125) u128 128),Z4020⟩⟩,⟨⟨⟨Z194,(R Z4132 u109 109),Z194,Z194⟩,Z1341,Z2285,Z3618⟩,⟨Z520,Z1525,Z2694,Z3833⟩,⟨Z934,(R u34 Z1813 34),(R u57 Z2932 57),(R Z3936 u76 76)⟩,⟨(R u82 Z1107 82),(R u112 Z2054 112),Z3321,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z255,Z4160,Z255,Z255⟩,(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),Z3686⟩,⟨Z575,(R Z1630 u16 16),Z2756,Z3864⟩,⟨Z966,Z1867,(R Z3013 u121 121),(R Z3956 u78 78)⟩,⟨(R u119 Z1165 119),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3445,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4091,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,(R Z2193 u59 59),Z3539⟩,⟨Z363,Z1452,(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u80 (R u79 Z751 79) 80),Z1752,(R u127 (R u119 Z2840 119) 127),(R Z3901 u72 72)⟩,⟨Z1023,(R u98 Z1937 98),Z3194,Z4005⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1297 18),Z2233,Z3591⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2656,Z3808⟩,⟨(R u82 Z903 82),(R Z1793 u97 97),(R Z2880 u55 55),(R Z3922 u76 76)⟩,⟨Z1069,Z2011,(R u63 Z3236 63),Z4026⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4144,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1363 u59 59),(R Z2299 u61 61),Z3633⟩,⟨Z532,(R (R Z1552 u78 78) u96 96),Z2706,Z3840⟩,⟨Z938,(R u98 Z1828 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3942 u78 78)⟩,⟨(R u82 Z1119 82),(R u57 Z2067 57),Z3328,Z4045⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4167,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1399,(R u112 (R u80 Z2476 80) 112),Z3716⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2767,Z3874⟩,⟨(R u18 Z971 18),Z1881,Z3085,Z3981⟩,⟨(R Z1176 u95 95),Z2140,Z3489,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4101,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u57 Z1245 57),Z2200,Z3553⟩,⟨(R Z378 u16 16),(R Z1469 u61 61),Z2610,Z3789⟩,⟨Z830,Z1765,(R u127 (R u119 Z2847 119) 127),(R Z3906 u72 72)⟩,⟨Z1038,Z1958,(R Z3200 u61 61),Z4009⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1311,(R u112 Z2254 112),Z3602⟩,⟨Z460,Z1503,Z2671,Z3817⟩,⟨(R u82 Z910 82),(R Z1798 u97 97),(R Z2884 u55 55),(R Z3926 u76 76)⟩,⟨(R u18 Z1077 18),Z2018,(R u63 Z3266 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1369,Z2335,Z3642⟩,⟨(R u79 Z555 79),(R u63 Z1566 63),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨Z949,(R u98 Z1839 98),(R u57 Z2969 57),(R (R Z3946 u78 78) u96 96)⟩,⟨Z1130,Z2077,Z3337,(R Z4050 u96 96)⟩⟩,⟨⟨Z304,Z1406,Z2511,Z3722⟩,⟨Z637,(R u34 Z1716 34),Z2779,Z3879⟩,⟨(R u18 Z981 18),(R (R Z1903 u97 97) u109 109),(R Z3093 u59 59),Z3985⟩,⟨Z1190,(R u98 Z2154 98),Z3496,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4107,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1254 57),(R (R Z2219 u111 111) u123 123),Z3564⟩,⟨(R u1 Z420 1),Z1478,(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R u119 Z2855 119),(R Z3912 u72 72)⟩,⟨Z1046,(R Z1983 u55 55),Z3222,Z4016⟩⟩,⟨⟨⟨Z159,(R Z4127 u109 109),Z159,Z159⟩,(R u82 Z1325 82),(R u112 Z2266 112),Z3614⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1514,Z2682,Z3828⟩,⟨Z917,(R u34 Z1802 34),(R Z2911 u128 128),(R Z3932 u76 76)⟩,⟨(R u18 Z1089 18),(R u112 Z2039 112),(R u63 Z3273 63),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1388 u95 95),Z2339,Z3680⟩,⟨(R Z562 u76 76),Z1617,(R u119 Z2739 119),Z3860⟩,⟨Z961,Z1852,Z2991,(R (R Z3951 u78 78) u109 109)⟩,⟨(R Z1153 u55 55),Z2094,Z3399,(R Z4055 u109 109)⟩⟩,⟨⟨(R Z322 u15 15),Z1413,Z2541,Z3737⟩,⟨(R u79 Z658 79),(R u98 Z1736 98),Z2793,Z3883⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z3112,Z3989⟩,⟨Z1199,Z2170,Z3505,(R Z4075 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4083 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1232 u72 72) u96 96),Z2183,Z3528⟩,⟨(R u79 Z346 79),(R (R Z1445 u76 76) u96 96),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨(R Z694 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z1010 82),Z1929,(R (R Z3120 u123 123) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1285 u121 121),Z2227,Z3578⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z2652,Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,Z2873,(R (R Z3918 u76 76) u78 78)⟩,⟨Z1058,(R u119 Z2000 119),(R (R Z3227 u125 125) u128 128),Z4022⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4141,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1343,Z2291,Z3619⟩,⟨Z521,Z1533,Z2696,Z3835⟩,⟨Z935,(R u34 Z1815 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3938 u76 76)⟩,⟨(R u82 Z1109 82),(R Z2060 u72 72),Z3323,Z4042⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3688⟩,⟨(R Z586 u16 16),(R Z1631 u16 16),Z2757,Z3866⟩,⟨Z967,Z1868,(R Z3015 u121 121),(R Z3957 u78 78)⟩,⟨Z1167,Z2117,Z3452,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1239 57),(R Z2195 u59 59),Z3540⟩,⟨Z366,Z1453,Z2594,Z3784⟩,⟨(R u80 (R u79 Z752 79) 80),Z1754,(R u127 (R u119 Z2841 119) 127),(R Z3902 u72 72)⟩,⟨Z1025,(R u98 Z1943 98),Z3195,Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1299 18),Z2239,Z3594⟩,⟨(R u65 Z450 65),Z1500,Z2664,Z3809⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),(R Z2881 u55 55),(R Z3923 u76 76)⟩,⟨Z1072,Z2014,(R u63 Z3246 63),Z4027⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4145,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1364 u59 59),(R Z2300 u61 61),Z3635⟩,⟨(R u79 Z550 79),(R u63 Z1557 63),Z2707,Z3841⟩,⟨Z940,(R u98 Z1836 98),Z2965,(R Z3943 u78 78)⟩,⟨(R u82 Z1120 82),(R u57 Z2070 57),Z3331,Z4046⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1400,(R u112 (R u80 Z2479 80) 112),Z3718⟩,⟨Z625,(R u34 (R u1 Z1668 1) 34),Z2768,Z3875⟩,⟨(R u18 Z972 18),Z1882,Z3086,Z3982⟩,⟨Z1182,(R u98 Z2145 98),Z3491,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1247,Z2205,Z3555⟩,⟨(R Z379 u16 16),(R Z1470 u61 61),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨(R u18 (R u1 Z833 1) 18),Z1766,(R u127 (R u119 Z2849 119) 127),(R Z3907 u72 72)⟩,⟨Z1039,Z1971,(R Z3201 u61 61),Z4010⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1316 82),(R u112 Z2255 112),Z3604⟩,⟨Z469,Z1504,Z2673,Z3823⟩,⟨(R u82 Z912 82),Z1799,(R u119 Z2888 119),(R Z3928 u76 76)⟩,⟨(R u18 Z1081 18),Z2021,(R u63 Z3268 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4151,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1370,Z2336,Z3644⟩,⟨(R u79 Z556 79),(R u63 Z1568 63),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨Z951,(R u98 Z1840 98),(R u57 Z2971 57),(R Z3947 u78 78)⟩,⟨Z1132,(R u57 Z2080 57),Z3339,Z4051⟩⟩,⟨⟨Z306,Z1407,(R Z2537 u97 97),Z3724⟩,⟨Z638,(R u34 Z1719 34),Z2781,Z3880⟩,⟨(R u18 Z983 18),(R (R Z1904 u97 97) u109 109),(R Z3094 u59 59),Z3986⟩,⟨Z1191,(R u98 Z2157 98),Z3498,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1256,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨(R u1 Z421 1),Z1479,(R u119 Z2626 119),Z3795⟩,⟨(R u82 (R u65 Z859 65) 82),Z1779,Z2859,(R Z3913 u72 72)⟩,⟨Z1048,(R Z1984 u55 55),Z3223,Z4017⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z4128 u109 109),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u82 Z1328 82),(R Z2273 u76 76),Z3615⟩,⟨Z512,Z1516,Z2690,Z3829⟩,⟨Z922,(R u34 Z1803 34),(R u57 Z2920 57),(R Z3933 u76 76)⟩,⟨(R u18 Z1094 18),(R u112 Z2042 112),Z3317,Z4036⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2367 112),Z3682⟩,⟨Z568,(R Z1627 u16 16),(R Z2751 u125 125),Z3861⟩,⟨Z962,Z1854,Z3003,(R Z3953 u78 78)⟩,⟨(R Z1154 u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3410,Z4057⟩⟩,⟨⟨(R u79 Z340 79),Z1424,(R u34 (R u18 Z2551 18) 34),Z3738⟩,⟨(R (R Z669 u78 78) u109 109),(R u98 Z1737 98),Z2794,Z3884⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z3113,Z3993⟩,⟨Z1200,Z2171,Z3506,(R Z4077 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4087,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1233 u72 72) u96 96),Z2188,Z3536⟩,⟨(R Z349 u72 72),(R (R Z1446 u76 76) u96 96),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R Z695 u16 16),Z1746,(R u127 (R u119 Z2834 119) 127),(R Z3899 u72 72)⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4114 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1286 u121 121),Z2231,Z3579⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z2653,Z3805⟩,⟨(R u82 Z901 82),Z1790,Z2875,(R Z3920 u76 76)⟩,⟨Z1063,(R u119 Z2003 119),(R Z3229 u128 128),Z4023⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1352,Z2294,Z3620⟩,⟨Z522,Z1535,Z2697,Z3837⟩,⟨Z936,(R u98 Z1826 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3939 u76 76)⟩,⟨(R u82 Z1113 82),Z2064,Z3325,Z4043⟩⟩,⟨⟨⟨Z262,Z4163,Z262,Z262⟩,Z1394,(R u63 Z2399 63),Z3706⟩,⟨(R Z588 u16 16),(R Z1632 u16 16),Z2761,Z3868⟩,⟨Z969,Z1872,(R Z3016 u121 121),(R Z3959 u78 78)⟩,⟨(R u119 Z1171 119),(R u34 Z2125 34),Z3458,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1241,(R Z2196 u59 59),Z3542⟩,⟨(R Z375 u16 16),Z1455,Z2598,Z3786⟩,⟨(R u80 (R u79 Z755 79) 80),Z1763,(R u127 (R u119 Z2843 119) 127),(R (R Z3903 u72 72) u96 96)⟩,⟨Z1027,(R u98 Z1948 98),(R Z3198 u61 61),Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1303 18),Z2243,Z3595⟩,⟨(R u65 Z452 65),Z1501,Z2665,Z3810⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R Z2882 u55 55),(R Z3924 u76 76)⟩,⟨Z1075,Z2015,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4028⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1366 u59 59),(R Z2302 u61 61),Z3639⟩,⟨(R u79 Z551 79),(R u63 Z1560 63),Z2710,Z3847⟩,⟨Z941,(R u98 Z1837 98),(R u57 Z2966 57),(R Z3944 u78 78)⟩,⟨Z1126,(R u57 Z2074 57),Z3333,Z4048⟩⟩,⟨⟨Z300,Z1401,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3719⟩,⟨Z627,(R u34 (R u1 Z1669 1) 34),Z2769,Z3876⟩,⟨(R u18 Z973 18),(R (R Z1899 u97 97) u109 109),Z3091,Z3983⟩,⟨Z1184,(R u98 Z2148 98),Z3493,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4104 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u57 Z1248 57),(R (R Z2217 u111 111) u123 123),Z3559⟩,⟨Z406,(R Z1471 u61 61),(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u18 (R u1 Z836 1) 18),Z1768,(R u127 (R u119 Z2850 119) 127),(R (R Z3908 u72 72) u109 109)⟩,⟨Z1043,(R Z1979 u55 55),Z3220,Z4013⟩⟩,⟨⟨⟨Z139,(R Z4125 u109 109),Z139,Z139⟩,(R u82 Z1319 82),Z2257,Z3606⟩,⟨Z471,Z1510,Z2678,Z3826⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R u119 Z2891 119),(R Z3929 u76 76)⟩,⟨(R u18 Z1083 18),Z2027,(R u63 Z3269 63),Z4033⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4152,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1375,Z2337,Z3670⟩,⟨(R u79 Z557 79),(R u63 Z1571 63),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨Z952,(R u98 Z1841 98),(R u57 Z2972 57),(R Z3949 u78 78)⟩,⟨Z1140,(R u57 Z2083 57),Z3341,Z4053⟩⟩,⟨⟨Z307,Z1411,(R (R Z2538 u97 97) u121 121),Z3733⟩,⟨(R Z639 u15 15),(R u34 (R Z1729 u2 2) 34),Z2787,Z3881⟩,⟨(R u18 Z985 18),Z1905,(R Z3096 u59 59),(R Z3987 u96 96)⟩,⟨Z1192,(R u98 Z2158 98),Z3500,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨(R u1 Z423 1),Z1481,(R u119 Z2639 119),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,Z2870,(R Z3914 u72 72)⟩,⟨Z1051,Z1985,(R (R Z3224 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z4129 u109 109),(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,(R u82 Z1329 82),Z2278,Z3616⟩,⟨Z515,Z1519,Z2691,Z3830⟩,⟨Z924,(R u34 Z1810 34),(R u57 Z2921 57),(R Z3934 u76 76)⟩,⟨Z1100,(R u112 Z2045 112),Z3318,Z4038⟩⟩,⟨⟨⟨Z244,Z4157,Z244,Z244⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2369 112),Z3683⟩,⟨Z569,Z1628,Z2753,Z3862⟩,⟨Z963,Z1860,Z3004,(R Z3954 u78 78)⟩,⟨(R Z1155 u55 55),(R (R Z2114 u97 97) u121 121),Z3434,Z4058⟩⟩,⟨⟨(R u79 Z341 79),Z1429,(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨Z678,(R u98 Z1739 98),Z2795,Z3885⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z3117,Z3994⟩,⟨Z1202,Z2174,Z3517,(R Z4078 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
