import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576621 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524510375) (lf 119311441748119) (lf 8658034753)) (node (lf 9731956871) (lf 4353710854812276670486) (lf 1843297) (lf 133051108442136)) (node (lf 119309428007061) (lf 4228341807) (lf 1071986468854513834) (lf 737334)) (node (lf 1417385) (lf 14832738507) (lf 1103514964915290292) (lf 14362034262))) (node (node (lf 13355786375) (lf 62125695688721) (lf 66526963769417) (lf 3350935)) (node (lf 792713258540826760) (lf 864792845361676440) (lf 827491) (lf 133051376877596)) (node (lf 12550627467) (lf 614467) (lf 7449927759) (lf 12483076154)) (node (lf 1035920284480454790) (lf 53331750412365) (lf 4722911483302723125304) (lf 1015898))) (node (node (lf 5033287691) (lf 132504104607913) (lf 123709622395033) (lf 85771570872336)) (node (lf 15944596496403) (lf 102816351084699) (lf 128108608643239) (lf 737315)) (node (lf 990895282651824268) (lf 1876173) (lf 132507057660081) (lf 136352327729216)) (node (lf 32438747488267) (lf 1008921229187940496) (lf 8255135803) (lf 133056342933606))) (node (node (lf 95117487743115) (lf 1482805) (lf 68725987057749) (lf 136349106503696)) (node (lf 10268893319) (lf 106115557187765) (lf 136904835915977) (lf 117659421818926)) (node (lf 53330676293657) (lf 14564270279) (lf 133605898215603) (lf 16241279043)) (node (lf 11611234445) (lf 14564368595) (lf 1007679) (lf 11611234445)))) (node (node (node (lf 1597575) (lf 131403519221903) (lf 118761685926038) (lf 3162371)) (node (lf 11745222791) (lf 66524816023607) (lf 4722803383716721328160) (lf 95667980976156)) (node (lf 972878684850667668) (lf 4722659250934311747632) (lf 1941613) (lf 15435874358)) (node (lf 1876141) (lf 15906513101) (lf 8121147479) (lf 126458199326806))) (node (node (lf 11208417415) (lf 97318524526737) (lf 136903762043093) (lf 3342661)) (node (lf 936845489248239752) (lf 33539064487963) (lf 1876195) (lf 11678277678)) (node (lf 3394471143134332141580) (lf 1663171) (lf 16175194343) (lf 133053390143546)) (node (lf 11879653543) (lf 62128917192783) (lf 136904835801273) (lf 131956428636256))) (node (node (lf 11476770955) (lf 8855301943827497320616) (lf 9150562459341049888920) (lf 102264245534736)) (node (lf 99516339626131) (lf 846779546229620890) (lf 1071984270166999238) (lf 15436374118)) (node (lf 1261718) (lf 47834058006599) (lf 1085498367919390896) (lf 14362001475)) (node (lf 11745468587) (lf 1728595) (lf 4722929499901061333084) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 12148170901) (lf 123709890863261) (lf 95667712540696)) (node (lf 14429642887) (lf 103916399599773) (lf 8855486620552901755048) (lf 15369355310)) (node (lf 352291) (lf 15638077641) (lf 1099011914909499570) (lf 1015875)) (node (lf 15906250925) (lf 14832836821) (lf 909407) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 1071953480082866342) (lf 1777753) (lf 3293473)) (node (lf 2951695242168969052168) (lf 66524816023577) (lf 15101296856) (lf 13087506460)) (node (lf 50029725442067) (lf 106115557171377) (lf 16175177933) (lf 1015862)) (node (lf 30239724216359) (lf 15906480269) (lf 7986896951) (lf 14362312790))) (node (node (lf 22541666230281) (lf 132503030849705) (lf 123709622509721) (lf 3318163)) (node (lf 10134659219) (lf 4501284810151336165402) (lf 1892455) (lf 12483584058)) (node (lf 103914386186381) (lf 11953940565911115726914) (lf 16040911023) (lf 12885540928)) (node (lf 12416589993) (lf 132506252353741) (lf 136904768684216) (lf 15436914790))) (node (node (lf 13624270987) (lf 32439284441139) (lf 4501428942933745877018) (lf 9664315408)) (node (lf 954862087519248530) (lf 1126002723126591642) (lf 1071984270166769830) (lf 16644333688)) (node (lf 18143888220177) (lf 56630151012359) (lf 65428794531891) (lf 15033172035)) (node (lf 11745452171) (lf 50033618214931) (lf 1056891) (lf 16644014200))) (node (node (lf 918828892453707914) (lf 16443187381) (lf 123160135041180) (lf 13087473688)) (node (lf 3246879176145877778452) (lf 864795044787683484) (lf 16846266595) (lf 136351119769646)) (node (lf 1400995) (lf 15638012041) (lf 68727597867123) (lf 15033172046)) (node (lf 8707709976289488486540) (lf 14832803989) (lf 2056431) (lf 8707709976289488486540)))) (node (node (node (lf 4764917767) (lf 1450033) (lf 53332287348761) (lf 3326245)) (node (lf 114908697059465) (lf 106115288604825) (lf 1859683) (lf 123155772080156)) (node (lf 12550643867) (lf 12953551024) (lf 1957999) (lf 12482887738)) (node (lf 127005338443943) (lf 4058707078566841499662) (lf 2039929) (lf 15435874394))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 136904298930389) (lf 3252619)) (node (lf 14161207443) (lf 138001394393267) (lf 4353927054535982366758) (lf 639011)) (node (lf 846763051944411276) (lf 1679561) (lf 62129454063665) (lf 15369502784)) (node (lf 15637881001) (lf 123709085524113) (lf 8389615707) (lf 16643981413))) (node (node (lf 15944059559947) (lf 133603213615283) (lf 68725987057755) (lf 15369109520)) (node (lf 47832447000599) (lf 68723570860085) (lf 108807456308923179341512744) (lf 105564793733166)) (node (lf 53328528777233) (lf 963880284776317062) (lf 4501537042520552914994) (lf 15435874371)) (node (lf 4094009357) (lf 133605092909203) (lf 1056831) (lf 4094009357))) (node (node (lf 43433863553039) (lf 31339772698647) (lf 6510338127) (lf 123155503644696)) (node (lf 119307280507029) (lf 4362592315) (lf 16846184619) (lf 548918)) (node (lf 10773348927599370633250) (lf 12175256454401242972170) (lf 136905641320661) (lf 16107044942)) (node (lf 4058562945784431853606) (lf 4353854988144777773078) (lf 8658067553) (lf 4058562945784431853606))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 119311441649815) (lf 8657969249)) (node (lf 96216999387271) (lf 1515577) (lf 53332287299617) (lf 136349643374616)) (node (lf 119309428007049) (lf 4228309039) (lf 1126030764565676202) (lf 15033172022)) (node (lf 1482921) (lf 15906480331) (lf 1117027413064843444) (lf 123159664394326))) (node (node (lf 10134610055) (lf 62126769446953) (lf 66526963769369) (lf 3178821)) (node (lf 936828446616682632) (lf 1116998273120764072) (lf 860261) (lf 136349911810076)) (node (lf 837755303000948874) (lf 680003) (lf 7449927727) (lf 15369453626)) (node (lf 1384489) (lf 53331750412361) (lf 136905641238745) (lf 15033213024))) (node (node (lf 5033517067) (lf 132503030800529) (lf 136904298930329) (lf 10939924496)) (node (lf 29139004497941) (lf 138001260109995) (lf 128108608413863) (lf 1335386)) (node (lf 10403111055) (lf 1876181) (lf 132506789224625) (lf 12885917760)) (node (lf 10994466657705893576714) (lf 1080978823225868432) (lf 2056435) (lf 136354877866086))) (node (node (lf 112709673787531) (lf 4094107701) (lf 68725987057741) (lf 9664692240)) (node (lf 14429659287) (lf 106115557187757) (lf 136904835915945) (lf 11677679662)) (node (lf 53330676293649) (lf 15638012103) (lf 1126034063570518226) (lf 16241942642)) (node (lf 15906218155) (lf 14832804051) (lf 974959) (lf 15906218155)))) (node (node (node (lf 1204363) (lf 96218744414351) (lf 972895731106496662) (lf 3187075)) (node (lf 783705509597364358) (lf 66524279136297) (lf 4722803383716452892704) (lf 10469425180)) (node (lf 972878684850667656) (lf 4722659250934311747616) (lf 68727060930637) (lf 16107044918)) (node (lf 1876149) (lf 14027432077) (lf 8121147447) (lf 131955757547606))) (node (node (lf 13355901063) (lf 132503030849709) (lf 119311441764505) (lf 3244363)) (node (lf 1204243) (lf 32439015923739) (lf 1908965) (lf 442403)) (node (lf 86322065875085) (lf 1728707) (lf 16175194287) (lf 136351925076026)) (node (lf 12416524455) (lf 53331750412305) (lf 136905574121688) (lf 133055940280416))) (node (node (lf 13624254603) (lf 8855234388183685070992) (lf 9150593986187708924056) (lf 105562780467216)) (node (lf 117108525670547) (lf 1126003273486450858) (lf 1071984270166999206) (lf 16107462768)) (node (lf 1261710) (lf 56630151028807) (lf 1085498367650955440) (lf 14362894422)) (node (lf 12550774955) (lf 50033618231379) (lf 4722929499901061333052) (lf 16107143280))) (node (node (lf 112710479126669) (lf 16443154611) (lf 123160135106764) (lf 10200989720)) (node (lf 963853893275631750) (lf 106115557138589) (lf 9150634525732254580904) (lf 126455514972206)) (node (lf 417827) (lf 14027399305) (lf 9224471048769685307570) (lf 1597564)) (node (lf 12684992653) (lf 16443449557) (lf 909375) (lf 12684992653)))) (node (node (node (lf 1597587) (lf 1071953480082866318) (lf 53332287348821) (lf 3178789)) (node (lf 97316511015053) (lf 106115288703129) (lf 15101296848) (lf 10469621788)) (node (lf 50031738724379) (lf 106115490054320) (lf 16175177901) (lf 105565599039546)) (node (lf 30239724199943) (lf 44535523139655) (lf 7986798679) (lf 15033172058))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 136903762043081) (lf 3342691)) (node (lf 10403094675) (lf 4501284809600976371738) (lf 65427854647335) (lf 12886237248)) (node (lf 121508719730843) (lf 1646787) (lf 1974385) (lf 117660629778496)) (node (lf 11879653513) (lf 123709085556881) (lf 1121530463204868280) (lf 16108003440))) (node (node (lf 11476885643) (lf 32439284424723) (lf 4501428942933745811482) (lf 117657408552976)) (node (lf 1237015) (lf 1548349) (lf 1071983720075411622) (lf 1335420)) (node (lf 35736342732825) (lf 127008023060679) (lf 63228563054643) (lf 15033983072)) (node (lf 12550758539) (lf 63228026183699) (lf 1056887) (lf 12550758539))) (node (node (lf 1171471) (lf 12685058197) (lf 121510263619740) (lf 10201186328)) (node (lf 3246879176145877778440) (lf 864795044787617948) (lf 15906660523) (lf 11677958190)) (node (lf 1466531) (lf 1663051) (lf 68727597867093) (lf 827470)) (node (lf 1433647) (lf 16443416725) (lf 2048238) (lf 1433647)))) (node (node (node (lf 9597689991) (lf 35737416622121) (lf 66526426882073) (lf 3162411)) (node (lf 114910844559503) (lf 136902151184553) (lf 13060754226330580041762) (lf 15369207836)) (node (lf 102814874558611) (lf 12953518256) (lf 7584211047) (lf 117660227125306)) (node (lf 127004935774343) (lf 4058707078566841466894) (lf 4722911483303528562776) (lf 16107044954))) (node (node (lf 900812294115631238) (lf 132504104607917) (lf 123709622493337) (lf 3187075)) (node (lf 12013756563) (lf 103916399583387) (lf 4353927053985891008550) (lf 1335374)) (node (lf 990878240020267148) (lf 1745097) (lf 132507192074449) (lf 126456722931776)) (node (lf 15637749897) (lf 132505178546321) (lf 8389615675) (lf 16644874360))) (node (node (lf 24740957921293) (lf 133603213598867) (lf 53332555816989) (lf 126453501706256)) (node (lf 47832446984199) (lf 68723570860077) (lf 136905372803303) (lf 11677491246)) (node (lf 53330676293661) (lf 1035937878814244998) (lf 4501537041969656250418) (lf 15436636262)) (node (lf 7315365933) (lf 963886882651390098) (lf 1007735) (lf 7315365933))) (node (node (lf 43433863536647) (lf 4353710855362368127014) (lf 6376087639) (lf 15369175064)) (node (lf 101715094462601) (lf 4362592311) (lf 15235375275) (lf 1597494)) (node (lf 1384611) (lf 112163810721930) (lf 136905641320629) (lf 16241279054)) (node (lf 4058562945784431853582) (lf 4353854988144777674774) (lf 8658067521) (lf 4058562945784431853582))))) (node (node (node (node (lf 1204359) (lf 131403519221931) (lf 118761685926086) (lf 8657969217)) (node (lf 11745239183) (lf 66524279136309) (lf 4722803383716721393744) (lf 10201563160)) (node (lf 828746454143238280) (lf 1581121) (lf 1126029664382959786) (lf 827446)) (node (lf 1876137) (lf 13758980237) (lf 8121147507) (lf 14362124374))) (node (node (lf 11208351879) (lf 62126769446929) (lf 66526426767385) (lf 3195205)) (node (lf 936845489248256140) (lf 1116994424494424216) (lf 893029) (lf 10469998620)) (node (lf 1286173) (lf 811075) (lf 7449731119) (lf 126456320278586)) (node (lf 3825541129) (lf 62127843434569) (lf 136905641238713) (lf 15369764960))) (node (node (lf 9597722763) (lf 132504104607889) (lf 136903761928345) (lf 95667175669776)) (node (lf 46731190542357) (lf 138001260109979) (lf 131407143526599) (lf 15033720928)) (node (lf 10335993998) (lf 1026937276964864194) (lf 1085498367919587536) (lf 639043)) (node (lf 10994520700901422022666) (lf 1080987069898653840) (lf 16846315707) (lf 15436054630))) (node (node (lf 95118293049483) (lf 12416622771) (lf 68725987057693) (lf 85772107743256)) (node (lf 118207768879239) (lf 106115557187741) (lf 136905372803273) (lf 123156980039726)) (node (lf 10625756967207516176400) (lf 13490512009) (lf 1126034063570518194) (lf 16643981379)) (node (lf 12685025453) (lf 16443416787) (lf 974943) (lf 12685025453)))) (node (node (node (lf 1335435) (lf 131403384971407) (lf 118761685827734) (lf 3326211)) (node (lf 1187857) (lf 66524279136281) (lf 123709890961617) (lf 102265050841116)) (node (lf 972878684850651272) (lf 4722659250934311682080) (lf 68727060930605) (lf 16241279030)) (node (lf 1026919682631073954) (lf 15906611405) (lf 7986896999) (lf 133055269191766))) (node (node (lf 13356032135) (lf 106114751783081) (lf 123709622509769) (lf 3293515)) (node (lf 1812127763) (lf 4501284810151336230954) (lf 1941733) (lf 1335350)) (node (lf 103914386186389) (lf 1859779) (lf 1958119) (lf 12483264570)) (node (lf 11342766217) (lf 62127843434513) (lf 136905574121656) (lf 136354475212896))) (node (node (lf 10403045515) (lf 8855301943827363070096) (lf 51133398278171) (lf 9664225296)) (node (lf 99516339658901) (lf 1126003273486450842) (lf 8781695141208057757862) (lf 16241279011)) (node (lf 1228942) (lf 56630687948871) (lf 1085497268139327664) (lf 737347)) (node (lf 102816082649227) (lf 63228026200147) (lf 4722929499901061201980) (lf 136355683172466))) (node (node (lf 112711552868493) (lf 12685090997) (lf 1008927826794610844) (lf 102264782405656)) (node (lf 1253401) (lf 106115557073053) (lf 9150666052578913616040) (lf 131953073193006)) (node (lf 811043) (lf 15638143177) (lf 1126033512673722546) (lf 14362001486)) (node (lf 15906349229) (lf 14564368533) (lf 778303) (lf 15906349229)))) (node (node (node (lf 873787397950750854) (lf 1071953480082833550) (lf 53332287348809) (lf 3227941)) (node (lf 114908697059469) (lf 136902151184565) (lf 15101264080) (lf 117658213859356)) (node (lf 10537361555) (lf 106115490054320) (lf 132507057627309) (lf 12482797626)) (node (lf 56628540203047) (lf 61028331806795) (lf 7986798647) (lf 827482))) (node (node (lf 84122371432583) (lf 132504104607919) (lf 119311441666201) (lf 3211625)) (node (lf 10403111059) (lf 103916399648939) (lf 4353927054535982596166) (lf 1597475)) (node (lf 121508719730837) (lf 1679555) (lf 62129856946257) (lf 12885639232)) (node (lf 15637815465) (lf 132505178579089) (lf 2056315) (lf 16241279077))) (node (node (lf 13624369291) (lf 63225878470707) (lf 4501428942383386017818) (lf 9664413712)) (node (lf 47830433718291) (lf 35738222026781) (lf 1908841) (lf 11677384750)) (node (lf 53328528777241) (lf 118210990497927) (lf 4501537042520553046098) (lf 1597541)) (node (lf 6862972516324592599178) (lf 133605092925651) (lf 1056879) (lf 6862972516324592599178))) (node (node (lf 43431850270731) (lf 16443220149) (lf 6510338139) (lf 117657945423896)) (node (lf 84122774184073) (lf 851282596235411612) (lf 16846266539) (lf 12482723894)) (node (lf 1859747) (lf 50033081294923) (lf 68727597867061) (lf 1876046)) (node (lf 26941189349415) (lf 1761367) (lf 8658067577) (lf 26941189349415)))) (node (node (node (lf 10134560903) (lf 35737416622097) (lf 66526963769429) (lf 3244331)) (node (lf 114910844559501) (lf 136902151184537) (lf 16309346531) (lf 126454307012636)) (node (lf 102814874558603) (lf 1597507) (lf 7584211023) (lf 12482986042)) (node (lf 127005338427527) (lf 4058707078016750108686) (lf 4722911483303528562744) (lf 16241279066))) (node (node (lf 900812294652502150) (lf 132503030833297) (lf 136903762026649) (lf 3219847)) (node (lf 14161240211) (lf 138001394393259) (lf 131407277777123) (lf 14362001443)) (node (lf 990895282651873428) (lf 1876169) (lf 132507057856721) (lf 131954281152576)) (node (lf 1400875) (lf 132506252353681) (lf 8255332443) (lf 1876092))) (node (node (lf 42333143965709) (lf 837768498751226002) (lf 51133398294557) (lf 131951059927056)) (node (lf 10268893331) (lf 68723570860061) (lf 132506789404873) (lf 13087653934)) (node (lf 35736342700049) (lf 1646665) (lf 134706483716307) (lf 16107044931)) (node (lf 11879686315) (lf 1089987672217763986) (lf 1007727) (lf 11879686315))) (node (node (lf 9731956875) (lf 4353710855362368126998) (lf 6376087631) (lf 126454038577176)) (node (lf 119307280507017) (lf 4362592303) (lf 1126030764565872842) (lf 639030)) (node (lf 1417379) (lf 1679437) (lf 134706483601589) (lf 16643981390)) (node (lf 4058562945784431820814) (lf 4353854987594686316566) (lf 8658034801) (lf 4058562945784431820814))))) (node (node (node (node (lf 1335431) (lf 97318524477583) (lf 972895731106496662) (lf 8657838145)) (node (lf 11745222795) (lf 35737953558553) (lf 4722803383716721393696) (lf 10940022812)) (node (lf 972861642219094152) (lf 35738221944865) (lf 1126030763894587562) (lf 1876022)) (node (lf 1482925) (lf 14832771277) (lf 8121147495) (lf 15369683030))) (node (node (lf 13355835527) (lf 106114751783085) (lf 123709622509781) (lf 3227973)) (node (lf 936845489248256136) (lf 1531963) (lf 958565) (lf 11677319203)) (node (lf 3394471143134332141588) (lf 1630403) (lf 1974511) (lf 131953878499386)) (node (lf 7046897705) (lf 44535523123217) (lf 136905641107641) (lf 126458870415456))) (node (node (lf 10403029131) (lf 7084346957107568115856) (lf 9150593986187843240136) (lf 9664118800)) (node (lf 86321931657363) (lf 138001260044443) (lf 127008828350631) (lf 1876131)) (node (lf 10335993998) (lf 1630279) (lf 1085498367919587504) (lf 1597518)) (node (lf 96218878664843) (lf 1080987069898621072) (lf 2056379) (lf 133057014022256))) (node (node (lf 112710479093899) (lf 12685058227) (lf 123709890928797) (lf 10939990040)) (node (lf 14429642899) (lf 103916399665309) (lf 136905372803241) (lf 11677769774)) (node (lf 319523) (lf 14564335817) (lf 1126034063570387122) (lf 16644595832)) (node (lf 11879686285) (lf 14295916693) (lf 974911) (lf 11879686285)))) (node (node (node (lf 1597579) (lf 792729753094504590) (lf 118211594469526) (lf 3350935)) (node (lf 2951695242168969052172) (lf 66524816023593) (lf 123709823844560) (lf 105563585773596)) (node (lf 1269787) (lf 4722659250934043246624) (lf 13429734148748914294828) (lf 16643981366)) (node (lf 1368103) (lf 14832738445) (lf 7986896983) (lf 136353804124246))) (node (node (lf 13745036271623) (lf 97318524493969) (lf 136904298930391) (lf 3342667)) (node (lf 5570256915) (lf 4501284810151336230938) (lf 2007269) (lf 12482723875)) (node (lf 121506572230805) (lf 630857) (lf 1958063) (lf 13087801408)) (node (lf 15637749927) (lf 62128917192721) (lf 136905573990584) (lf 15033401440))) (node (node (lf 11476787339) (lf 1466419) (lf 4501428942933745877066) (lf 13087408144)) (node (lf 954862087250813074) (lf 1126003273486385306) (lf 1044962122311188646) (lf 16241680498)) (node (lf 10335993998) (lf 47834057990151) (lf 1990771) (lf 1597530)) (node (lf 12550791339) (lf 63228026216531) (lf 4722929499900524331068) (lf 16241361010))) (node (node (lf 918828891648401546) (lf 12416622741) (lf 123160135106716) (lf 105563317338136)) (node (lf 31338296188951) (lf 864795044787683500) (lf 16040960227) (lf 133052584837166)) (node (lf 1368227) (lf 14564270217) (lf 2007157) (lf 737358)) (node (lf 15906218125) (lf 16443482325) (lf 4722915986902753198142) (lf 15906218125)))) (node (node (node (lf 1105927) (lf 1071952929991475342) (lf 66526963769431) (lf 3309861)) (node (lf 97316511015049) (lf 136901614280857) (lf 123709823844560) (lf 10469720092)) (node (lf 10537361547) (lf 12953551032) (lf 1080994217999302828) (lf 13087752250)) (node (lf 96218610196615) (lf 4058707078566841499718) (lf 7986667575) (lf 1876058))) (node (node (lf 92919001325703) (lf 132503030849681) (lf 136903762043033) (lf 3244397)) (node (lf 12013723795) (lf 103916399648923) (lf 4353927054535982596134) (lf 1597603)) (node (lf 121508719730829) (lf 1745091) (lf 62129722499121) (lf 123158187999296)) (node (lf 12416524425) (lf 132506252353737) (lf 8389615731) (lf 16242221170))) (node (node (lf 13624500363) (lf 102816485367955) (lf 1810525) (lf 123154966773776)) (node (lf 47830433718279) (lf 68723839311931) (lf 66528037642343) (lf 102266258800686)) (node (lf 35736342732817) (lf 127008023044231) (lf 4501537042520553046066) (lf 1876163)) (node (lf 7315234859) (lf 118211795902611) (lf 1056863) (lf 7315234859))) (node (node (lf 43431850270727) (lf 34638441930775) (lf 6510338135) (lf 10201284632)) (node (lf 101715094462613) (lf 864795044384964764) (lf 16040878251) (lf 12885426230)) (node (lf 827437) (lf 50033081278475) (lf 68727329169461) (lf 15435874382)) (node (lf 61026184060967) (lf 4353854988144777773126) (lf 8658067569) (lf 61026184060967)))) (node (node (node (lf 11208302727) (lf 62126769446959) (lf 66526426865689) (lf 3326251)) (node (lf 114910844559497) (lf 136901614182553) (lf 8929260084949279064226) (lf 131951865233436)) (node (lf 12550627475) (lf 581699) (lf 7584210991) (lf 123157785346106)) (node (lf 783718705347707014) (lf 1712209) (lf 4722911483303528431672) (lf 16643981402))) (node (node (lf 1138699) (lf 106114751733905) (lf 136904298930377) (lf 83572547584016)) (node (lf 14161436819) (lf 138001394393243) (lf 128108608643271) (lf 14362632278)) (node (lf 990895282651873420) (lf 1745101) (lf 132507057856689) (lf 133053792796736)) (node (lf 32438747504683) (lf 1080987069898653896) (lf 8255332411) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 1089970077883973778) (lf 68725718605853) (lf 133050571571216)) (node (lf 118207768879251) (lf 68723839311901) (lf 132506789404841) (lf 11677581358)) (node (lf 53328528744465) (lf 14027399367) (lf 134706483585203) (lf 16107724912)) (node (lf 12684992683) (lf 1744981) (lf 1007711) (lf 12684992683))) (node (node (lf 96216999387275) (lf 4353710855362368028694) (lf 6376054863) (lf 131951596797976)) (node (lf 119309428007063) (lf 4228341815) (lf 1126030764565872810) (lf 14362001462)) (node (lf 1482915) (lf 14027432139) (lf 136905641074869) (lf 1015886)) (node (lf 4058562945234340462606) (lf 119311441748167) (lf 8658034785) (lf 4058562945234340462606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e32b82210dc9 0x1f5611082250db1 0x1f54322821f0c95 0x147423c83968fab) (w 0x14743bb47d78752 0xd9c1a247d98a36 0x1f762c384b48fb7 0x1f7e3df851f0dd5)) (q (w 0x1f7c28d85230dd9 0x1f8610e830e8fbf 0x19fa3f1c1950975 0x1f963e487a90846) (w 0xa1c3f3c225061d 0x1fae24e84c88fd3 0x166a3f6c4350689 0x1b523f7c4d70b0e))) (q (q (w 0x17ba3f8c2fd05f6 0x1fd62c387f38a36 0x1fde17d828904f5 0x1f6a3fcc1af09d9) (w 0x58c24547fb86fe 0x1ffe0e782168ffb 0x7e2400c19503f1 0x87c1874803837a)) (q (w 0x201e141859e900b 0x166a404c0e10299 0x57c245480b89aa 0x394206480d875e) (w 0xbe417d86f4901f 0x1bc42c486e09023 0x16242cb870e9027 0x1e3c2c586fe902b)))) (q (q (q (w 0x162c3844817902a 0x16543e148198b0e 0x5240cc8190e1e 0xc2240dc17304b6) (w 0x9c42c1481d85ae 0x152c1c48546903f 0x7c01e48218be2 0xd7c1b3840c9047)) (q (w 0x209e26b84b8904b 0x972414c4d70b41 0xa4c0c6482b84ca 0x20be221810c905b) (w 0x532418c4410929 0x38c0a4483381c6 0x1bfa41bc6e1106b 0x1db241cc14901c6))) (q (q (w 0x5241dc14901c6 0x5241ec74b0d7e 0x1bec356883f810e 0x20fc37948418daa) (w 0x41a41fc6d30ed6 0xc32421c0e3086a 0xaac140484585f2 0x21261db8494908f)) (q (w 0x212e38e85b90e59 0x52426c5fb0f5d 0x52361c74f0d86 0x52427c6d30ed6) (w 0x52359c72f0d66 0x52362c6c50ea6 0x45c428c7170d62 0x79417a4853822a))))) (q (q (q (q (w 0x18a242ac3170636 0x215e30c83310c1e 0x20b242cc1e90631 0x10ac3f6482d8532) (w 0x11f423f87808fdb 0x2176141827e90b7 0x1bda363c6c70029 0x5242fc7330b2e)) (q (w 0xc62430c6fb0d5a 0xa243c74863844e 0x1c3a432c7330dfe 0x219e38186ff082e) (w 0x1eb2434c51f03f9 0x21ae38187370512 0x1b84170822d0319 0x79438d87870d7e))) (q (q (w 0x1ef4369882c90db 0x1bcc113818c90df 0x20b2438c7bd0da6 0x1bd438386ad05c6) (w 0xc0c11386d690e7 0x1ac439186f5105a 0x20b62db85cc8d63 0x21c6438822d0de5)) (q (w 0x1afe3c386bf0319 0x1b4e3de86d30319 0x21c6388830310e1 0x21d62188443102d) (w 0x1cf443bc51d0e61 0x5e4307861890f3 0x1866043814a8c1f 0x47c43dc0dd0291)))) (q (q (q (w 0x21fe38986b310fb 0x220625484af0ac9 0x220e0a5804f05a1 0x1bec356887d0029) (w 0x47c36146ad8dea 0x21c0a748858242 0xc9c195840e910f 0x222e18186d89113)) (q (w 0x47c35982fb10c1 0x73c281488d8242 0x161439f488f8b8e 0x162c3a048918e82) (w 0x8d418a48938dee 0x225e28c85f2912b 0x1d0244cc49d09fd 0x114244dc5fb0bea))) (q (q (w 0xa74417489d879e 0x1bcc11a87ca905f 0x1e2c26d8788913f 0x17e42fa87ac9143) (w 0x66426f84d09147 0x229e11d8318914b 0x22a634285f70cfd 0x9cc1f8813501a1)) (q (w 0x1d6c28d875e9157 0x22be05888aa915b 0x22c6059812d01a1 0x22ce3e083cf0f31) (w 0x22d616b82d50d49 0x22de35082d50e51 0x22e634482df0de5 0x1b6445dc5250e61)))))) (q (q (q (q (q (w 0xc9c19684d2917b 0x1aa436e8014917f 0xfc409780d09183 0x14843c448c38166) (w 0x1aec00a48c58eda 0x12bc2b146bb8e8e 0xf5c20448c78952 0x13aa465c42b1193)) (q (w 0x23362a4854706d2 0x233e25584af0b59 0x23461b3836d0a95 0x234e37084170de1) (w 0x1a643d7845f0f25 0x77c0f6850291ab 0x12b41c4851691af 0x236e06c827e91b3))) (q (q (w 0xa9246ec2df0615 0xaba46fc181030e 0x61c15148e184aa 0x1409148e38302) (w 0x91e0d8824691cb 0x239e193832b080d 0x23a638081950f31 0x522475c2550aad)) (q (w 0x9b417a48ed822a 0x3a4073801491df 0x23ce2eb882891e3 0x23d6132826d0599) (w 0x23de3b8847d0f25 0x184c47cc63b0c11 0x167247dc1790002 0x20432a48fd89aa)))) (q (q (q (w 0x8640fe48ff910a 0x240e04b81049203 0xea482c3ed01a1 0xb74416490786de) (w 0x182c30480009213 0x182e146827e8c13 0x9f2485c2190619 0x63c13f490d849e)) (q (w 0xa1c1448682921f 0x11d423c876e9223 0x65413f48f791ee 0x2456146859e9227) (w 0x173248bc19503fd 0x34c0a7491985ba 0x5d4254849e9237 0x14c02a8506893f))) (q (q (w 0x247e0ca81fc923b 0x9ea490c289061d 0x95413d4923832a 0x249e03981fa924b) (w 0x24a639782890ecd 0x52a495c2550ab5 0x9f2496c053009e 0x794109492f84aa)) (q (w 0x6a4109493183be 0x24d611f80a09267 0xc3249bc4dd0a89 0x14242a2493985a6) (w 0x24f606c827c9277 0x2a249fc5710efd 0x175c3f3494186de 0x87432e47e78bda))))) (q (q (q (q (w 0x7cc10f89438dda 0x250e3ea8942928b 0x1d02479c5e511e5 0x34c1404947851a) (w 0x252e23e87349293 0x12424a6c2dd0d1d 0x14c0a5494f884e 0x254e1f4834492a3)) (q (w 0x25561c388250812 0x15142a481b509d5 0x109c216834492af 0x256e21f834492b3) (w 0x17224aec3610689 0xf8c1a2495f8a12 0x16c4138858092c3 0x2f40a449638b56))) (q (q (w 0x259e166871292cb 0x12da4a5c94b0e61 0x9542ac4969832a 0x25b6141827c92d7) (w 0x16ac2d781b909d1 0x25c60da85b092df 0x254410b49738362 0x23640f6885892a3)) (q (w 0x25d62e384fc90b3 0x199e33886670029 0x25de361847d0d75 0x11f43cb497981ce) (w 0x14b43cc497b8eea 0x25fe23e897d91e6 0x1c0433b879f051a 0xc624c0c47d0f36)))) (q (q (q (w 0x92c4c1c31b04da 0x1dda4c2c183030e 0x23ce47989878a5a 0x19cc3be8779051a) (w 0x38c1d889810dfa 0x25ec1a2842f0822 0x10b44bc800f084e 0x8fc01e80a29303)) (q (w 0x1e6a4c4c07d014a 0x25fe23e897f0a4e 0xcc400088f90c45 0x304019802f0c47) (w 0x31607880f3018a 0x19dc3cf828d12fd 0x312078c47d0e02 0x1a4c14680c582a2))) (q (q (w 0x1bf433986510efa 0x3c435c87450ee6 0x124c234838f1312 0x10b41a2837d1302) (w 0x34c208842f084e 0x25ec01f800f01c6 0x14b41ad40f192f2 0x3c424a840506be)) (q (w 0xc5a078c979001e 0x3ce415825d04ce 0x94e128825311f5 0x1e6435cc4d712d1) (w 0x126429786e30a5a 0x17a42f280f30aca 0x1dce23e87010be2 0x63247cc2750b05))))))) (q (q (q (q (q (q (w 0xc5c46f82710362 0x1dcc47cc8f90632 0xbb409c47738b32 0x33c0c6811700ca) (w 0x16c42bd829b08e6 0x1e7a032c00d0b56 0x92a4b4c77d08fa 0xc5c0d888df0a5e)) (q (w 0xb94239497f8632 0x17a42f286b89303 0x1bf43bc86df130e 0x11f43b9879a8d73) (w 0x3cc2b284990d72 0x23e44bf852f1302 0xda41db806512d2 0xe1c1ee83450772))) (q (q (w 0x100424a849107c6 0x34007897b01e2 0x17c407180e712f2 0x3c61f1849080cb) (w 0x25641a286b98812 0x5ec00a47739112 0x9b415280bd02f7 0xd6c18d8319081e)) (q (w 0x22c21885310412 0x1dcc1c383b30922 0x134444882512f6 0x25fe2b8890892f3) (w 0x1e7438e87a10d2e 0x25fc38c49878bae 0x11f43bd877f0d26 0x2ec47c8567130e)))) (q (q (q (w 0x25dc00880bd023e 0x25ec4b4877308d2 0x115c02685f10bae 0x10b4218849307d2) (w 0x5340a48979092a 0x2f44bb477380ca 0x1dcc217840911f3 0x1940a68149009a)) (q (w 0xc5c0d882a480cb 0xedc1a247738632 0x16ac257896292f3 0x261e03e814a92ff) (w 0x262e380847d0df9 0x1de24bec97d0f35 0x19da479c47d11e6 0x15924c6c67308fa))) (q (q (w 0xa344be498f8932 0x26344b4828d11e6 0x10bc218898b0a4e 0x534013840d0822) (w 0x1242032c06501d2 0x1124479c495070e 0x1db24bec339067e 0x216e42d876f08f6)) (q (w 0x8840fe406580ca 0x52c05a814c9323 0x1e1c23f87749327 0x124c3fd8490932b) (w 0x17c417182ce932f 0x215e42b81789333 0x266e18d81e5062d 0x12424cec56f0b99))))) (q (q (q (q (w 0x1b824cfc49306ce 0xa024d0c6df08fe 0x44c34a49a3832a 0x11e437249a58f02) (w 0x181c3a149a78dbe 0xd841ac49a98bf2 0x11bc19f84709357 0x11c61d7848a88df)) (q (w 0x158a407c7ed101d 0xb5442249ad87de 0x16ac0dc85ae935f 0x226629688989363) (w 0x124a263c4c7093d 0x16142f749b38766 0x11d42fc85ee936b 0x26e62e0889c936f))) (q (q (w 0x26ee1ba83770c45 0x26f61b4835f09a1 0x23724dfc42f0811 0x180418548dd8bf6) (w 0x1c0c1de86469383 0x17ba4e1c16102ba 0x271e3f889c58c0a 0xf24e4c2410a8d)) (q (w 0x152a010c02106ca 0xf2c31149cb89b6 0x10ec1a2462387a2 0x10e44ad49cd8882) (w 0x25e61d8897892b7 0xf24e7c5c50be5 0x274605480a50036 0xea499c933042d)))) (q (q (q (w 0x161c2f749d3836e 0x275e2dc86e293ab 0x19a44ecc0d907f5 0x277603e814493b7) (w 0x9944efc5130319 0x27862d789b112de 0x1bca4f1c5f50de5 0x116424349e58b72)) (q (w 0x27a611f831a93cf 0xfea4f5c3ab0915 0x11642e449ed869a 0x27c6232848693df) (w 0x1bac4f9c5210bdd 0x15bc4f786f293eb 0xb9418b49f793ca 0x18a6314833093f3))) (q (q (w 0x132a4fdc5bb0bdd 0x1fbc37649fd805a 0x28062e185f293ff 0x1bb43ef84d70fb9) (w 0x26c44ef896e9407 0x281607d80a093bf 0x1222501ca030dd5 0x14f42d54a07873e)) (q (w 0x282e22c84849413 0xa342d04a0d8de6 0x11f43f885ee8b43 0x284627785f2941f) (w 0x16e42f74a138ac6 0x1b9421c89e0942b 0x27dc2e18a1293c3 0x74c40d49f78a12)))))) (q (q (q (q (q (w 0x28661f78490942f 0x1b942e18a1307d6 0x1baa4fbc6e313ee 0x44c15749ff93fe) (w 0xac2044a1385ba 0x584243402b880a 0x280c1a686de9437 0x287e141859c943b)) (q (w 0xc6a510c41b1229 0x6e418d4a238506 0x180c4ad86e4944b 0x1b7437486ed12de) (w 0x1bcc2fc89e0944f 0x15e42b18567093a 0x1aa44fb89e30de2 0x10124f0c5c30dd2))) (q (q (w 0x17224fbc02b06b6 0x170c2b18a298ade 0x1212515c6f30bee 0x28445154a2d8822) (w 0x144437685090b86 0xd1437984590b72 0x284637486dd13c2 0x28ae3748a2d12dd)) (q (w 0x123a516c42f12dd 0x124c3724a2f885e 0xd141c683891422 0x1b8c4f086e90dba) (w 0x28461d4848493c3 0x28c62fb845911a6 0x1bb4301855f1455 0x28a63018a289457)))) (q (q (q (w 0x17cc2778a2b0ac9 0x170c36f83a91452 0x116437689e10a12 0x13be23a86f30b72) (w 0x19a4228810f106d 0x28c424283f50846 0x180c23a86df0752 0x1bcc22c85b90de2)) (q (w 0x1b9427789e10792 0xd341fb44ef8dda 0x1b642908a0e9453 0x16bc4ef82950dbe) (w 0x16e42fc86e90d52 0x1bac37085930de6 0x234c51486de93bf 0xf94370859313be))) (q (q (w 0x14441a283d507c2 0xf2436e86e909de 0x1b9423a86eb13c2 0x277e23a844e89df) (w 0x1b52277c4ef0dc5 0xe342494a0f8b42 0x113a515c4ef0712 0xf840784a3186e6)) (q (w 0x1ba451583451467 0x13be27789e10dba 0x1b7a4f0c5270be5 0x28d622c8a2b9422) (w 0x13bc51bc52d1401 0x132c0d585b089df 0x189c1984a3989c6 0x132c01683588c4f))))) (q (q (q (q (w 0x1fe42694a3b8992 0x136c2d547f98992 0x277e22c89de947b 0x282a51fc10f08a1) (w 0x10443798a4188ea 0x1b7c1d486dd13ee 0x27da521c6e30dda 0x290c3728a45885e)) (q (w 0x17dc3794a438dba 0x1bb42088a2a948f 0x1212524c6e108ee 0x13a2525c3a908ee) (w 0xa742d8831b036a 0x1b6452584190cd2 0x1ba452486df138e 0x1bac2c987df0dda))) (q (q (w 0x16e422c86e108ee 0x110c4ed49c78dc6 0x164c1c3849513b7 0x276c2484a49869a) (w 0x276e1a685931492 0x1bac4ed841111e5 0x1b7c36a86e1068a 0x1b744e386e51342)) (q (w 0x1bb45238a430dd2 0x17f424249c78de6 0x116437149db8752 0x10444edc9db1487) (w 0x1b9436f89a713ee 0x271c37886ed0dba 0x15b413585829493 0x17f45074a4b8ac6)))) (q (q (q (w 0x1bb437884d70b0e 0x104421886690dd6 0x271c36e8a4913ee 0x1f761a687dc941f) (w 0x1bc426b87df0dbe 0x292c24c86eb0dda 0x1b8437485c3138e 0x17f42cd49c7941e)) (q (w 0x1bca507c4d70b0e 0x149c50049c7938e 0x524e3c9c71493 0x23c40a681150102) (w 0x20dc3448645022e 0x1b74354815b02c6 0x116424448f187ea 0x293e2ff8484949b))) (q (q (w 0x294636e842913ed 0x25bc1d484111419 0x149c36f86ed144e 0x28042bc833f0dd2) (w 0x25ba506c6e51342 0x2944506895b13c2 0x15e419f86dd0dd2 0x283637185c3138e)) (q (w 0x255a25ac34d0969 0xe7c3768a278a4e 0x27dc4698a4f0fde 0x13bc36e86e908b2) (w 0x15bc50686f10dd6 0x1b8c4e386f307d6 0x1fbc24886e48fdf 0x1fbe4e383ef07d6)))))))) (q (q (q (q (q (q (q (w 0x1fbc4d086dd13ed 0x1bb23f7c9c707d6 0x1b7c2f9852713b6 0x283437884270dca) (w 0x170c4e386f30822 0x280e1a68a0293b7 0x126437585271439 0x1b842f985c30ac6)) (q (w 0x1fbc50686f113b6 0xbfc36b49db8b86 0x1b8426b87dc943b 0x149c36f89f70dda) (w 0x1bc437586dd0a32 0x1fbc2b18499141a 0x170c2f989db0b86 0x1fbe21389f68fbb))) (q (q (w 0x1f7436e89a71342 0x6f415647dd938e 0x13f402b837a934f 0x278c3ee49c789fe) (w 0x12523eeca0d0de2 0x278e24989db87d2 0x283608c82e50599 0x293e15a81df03a9)) (q (w 0x1f74528c52d0be5 0x136c2a247dd8b86 0x280e50186e094a7 0x126436f86eb07aa) (w 0x1baa52ac5270fba 0x280e36f85271406 0x11f40a48a3f0dc5 0x100451fc6df0dc6)))) (q (q (q (w 0xe1c22b83c9092a 0xd1437185b91406 0x1ba436e86f314aa 0x17ba52ac7dd0932) (w 0x1340a64a578bee 0x117c51f4a598292 0x1b6436b8a0d0d12 0x170c36a87f105fe)) (q (w 0x15841e486e30b72 0x17bc3ee84010de6 0x1bac2c385190922 0x280c36f847d14aa) (w 0x1bcc2fb86e30b72 0x280e24c85270dda 0x1b844d085931451 0x1bc44b78a2d0822))) (q (q (w 0xf24374855d1406 0x149c36f86eb0fba 0x280e51987dc9343 0x2592519c3870929) (w 0x1b7450183db0172 0x43c1684a038fba 0x14141c08996947f 0xd144d084ef0b86)) (q (w 0x1b743ee8a0307aa 0xb0409149978dd2 0x100452aca590292 0xd1423483d911e6) (w 0x296e37486dd07aa 0x280c1ea8a330689 0x28ce37486dd0fba 0x104421789ff0de1))))) (q (q (q (q (w 0x15942b78a3313ff 0x268429385c314b6 0x28ce4cb87dd1406 0x33c1c58a4f0281) (w 0x26142498a5514b2 0x1aa43f886d91366 0x23cc20084310bde 0x1bcc37885b90b0e)) (q (w 0x1464375855f145a 0xd141ec86e308fa 0x1aa637486dd07aa 0xc3a527c3470735) (w 0x27fc2484a55850e 0x28cc35485650ade 0x1f742e18a03132e 0x291c4d086df0a4e))) (q (q (w 0x1aa650085270dda 0x208a24fc32d093d 0xc9c26341ad835a 0x67e0b7819e898f) (w 0x16021edc32b07b5 0xc9c1ac4581895e 0x97e0b9825e86b3 0x7521eec32b07b9)) (q (w 0xca41bd41d582e2 0x6860b781a086f7 0x9721adc32706b5 0x12bc40f425d82e6) (w 0x160e2578582903f 0x13a23fdc3290ff5 0x12ac27644e98956 0x145e256851689db)))) (q (q (q (w 0x20aa275c4ab09d5 0xc144a1482382e6 0x250e19389aa9057 0x70a44cc5c31131) (w 0x128c26c41c382d2 0xde619083788947 0x143a0e2c1690389 0x5b424d44a5894a)) (q (w 0x136606f88ca8937 0x2032287c08712a1 0xbe440e480d8c06 0x3ce0b980f2903b) (w 0x2552238c60308e1 0x16e44db48cb9112 0x255617f828092a3 0x26ea4cbc47707f5))) (q (q (w 0x181c24349a18642 0x26de23a89e69357 0x1212311c3230c45 0x10644ec49bb8c06) (w 0x279e2cb85ee93b3 0x5e2000c60d0001 0x18540bc460d8c26 0x5e630b81788c27)) (q (w 0x186a198c6250661 0x18f419846158c76 0x184e31c86128663 0x184230bc6390c4d) (w 0x18c431646118c62 0x187e310861e8c37 0x52000c6210001 0x5fc00a416f82de)))))) (q (q (q (q (q (w 0x5d60ba801482ff 0x520b8c1710029 0x5f400a417382e6 0x1886364801482fb) (w 0x52312c6cf0029 0x1a1c00a46278d96 0x18c636880148c5b 0x63200ac6430029)) (q (w 0x340c64007800e 0x46008818c801b 0x126a0c6c6b70319 0x1b1a24dc4a1064a) (w 0xcb40ba46398eae 0x6363ab818c82eb 0x1882287c52f0a1d 0x1d8c31246218eb6))) (q (q (w 0x189e3af86268c4b 0x18c2316c6910c59 0x193c00a46318ece 0x18ee2fd881c802b) (w 0x26da31ec58b0fed 0x11ec4dc46438bf2 0x1ade2cb89d88d0f 0x1b52354ca370d51)) (q (w 0x9c1ad46c785fe 0x3400381728d93 0x114408986888d97 0x1522367c45708d2) (w 0x16542f746d1871a 0x207616b88448fef 0x4f24dbc0d907f1 0x26b24dcc2e50232)))) (q (q (q (w 0xf942b649ad87c6 0x43c0a549d98aca 0x280e29485f293ff 0x28ce36f847d0dc5) (w 0x4ea523c5791479 0x296e08b814b008a 0xf6a52ec2ed0631 0x2fc1ed4a5f8172)) (q (w 0x2c413980ce94c3 0x298e0a4813b027e 0x2302532c4691365 0x299e0068011000e) (w 0xc6414c82930476 0x159a534c6e9062e 0x188a535c24f0792 0xa442cf4a6d8692))) (q (q (w 0x2964472808a94df 0x263a538c14d0292 0x242c2a5498f849e 0x27c086490b89b6) (w 0x106c3348a1f0636 0x135c2c283c3141e 0x287e2b886eb0dda 0xfa450f89f70dc1)) (q (w 0xd1437983e307e2 0x1aa437786dd0dd2 0x1b6445c85cc943f 0x16f42338457143e) (w 0x1aa437785710dc6 0x1b7437483450de6 0xf4e1e989a09173 0x22e637889e11171))))) (q (q (q (q (w 0x1b7437489db0689 0x12642aa48b99172 0x22e652888b88aab 0x25ba4edc283062d) (w 0x1ba41a283ef07d2 0x287e52888b90dba 0x127c504853b138d 0xfbc2d586a9147a)) (q (w 0x1b74374834507d2 0xd141f48a1f092a 0x22e645c86dd0dd2 0x1ba414a829b14cd) (w 0x287e10c8a229413 0xb74511c5c70dad 0x119c34484570b9a 0x15c445c86e30b7a))) (q (q (w 0x1bcc35486ef0de2 0x29ce36e86e9068a 0x1142363c6c70dad 0x16f436b8a758226) (w 0x1a2422b85c7079e 0x1bbc37184670dc2 0x1ba41a288b90d52 0x16f42f74a778dba)) (q (w 0x29e42c886d494f3 0x14742e386c714f7 0x1aa437786ed0dbe 0x29f451e8a4494fb) (w 0x29cc37183e314ee 0xd141f488b907de 0x124451986dd0dd2 0x117c16f85cc9173)))) (q (q (q (w 0x145a539c5710b7a 0x29f62838a7783c6 0x5ba53fc51d0bdd 0x16f44da4a81804a) (w 0x2a161a489a09507 0xf3c5144a87869e 0x2a26040814c9453 0x29fa545c5b71369)) (q (w 0x2a3e3788a8d8b0a 0x2422548c5bf0bdd 0x34c0a6490988be 0x143428588569527) (w 0x15c448a86d48a17 0x19a420886f10b0a 0x1ba41a288b90876 0x215e35486ef0dba))) (q (q (w 0xc6c18b81e50495 0x2a5e0698148952b 0x215c3794a99821e 0xa4416b89c090af) (w 0x2a7617183189537 0x29fc3764a9f8476 0x215c21c88b89543 0x215e36e86e9068a)) (q (w 0x16ba45cc5210dd5 0x10e42484aa38ade 0x2a9e4798856954b 0x15c42968a0f0dd5) (w 0x1bbc37885f30dda 0x2aa62f985270822 0x2aae0a480f90275 0x50409f80b3019d))))))) (q (q (q (q (q (q (w 0x2a9c3548aa8955b 0x24245114aa98de6 0x1a24511c6ef0ae2 0x2aa4371885708d2) (w 0x1bc2557c6f10d52 0x4645554a239446 0x9c2074ab18d8e 0x298c08c86c69567)) (q (w 0xe2c51186891562 0xcfc3548aaf0926 0x2aa455386e310ae 0x202c2a24a238de6) (w 0x146428e86ed1017 0x16141c683871506 0x1bb2541c5710822 0x16f424983b1151a))) (q (q (w 0x1bbc42b86df1506 0x14444054a838d52 0x1bc2546c5710b0a 0x1b8c51186f31506) (w 0x1ba45334a23954e 0x28c651884fc94cf 0x1212541ca110dd9 0xe4e1fb844f0726)) (q (w 0xe4a0d3c1a70945 0x38c2044393879e 0x2aa61e4844e8947 0x127429683c91461) (w 0x1b240a64a318fba 0x2abe039814c8d93 0x299a558c58b0da9 0x29443754ab5847a)))) (q (q (q (w 0x101405c83dc956f 0x2aee1a98ab9881a 0xb4c4788a690db1 0x234c3798571105a) (w 0x23c637884230cd2 0x172441681db0949 0x185c31b86f30ae2 0x1b9c47884890742)) (q (w 0x107421086ed0db6 0x137426441db8de2 0x76a1d0c3530a52 0x135449d41db951e) (w 0x1bcc2b8859b0b92 0x149c242839f0b0a 0x2a3c37686f103b6 0x1076122831883b7))) (q (q (w 0x76c252c4590de5 0x18de1a984c883b7 0x2a82478c0e30819 0xe8249dc6f11562) (w 0x254437943a1893a 0x13bc1d086eb0a42 0xd7c2a243a18dde 0x20d2547c8f106c6)) (q (w 0x1f741e48451021e 0x15241b48546957b 0x149c5478abc957f 0x104421186690dde) (w 0x76c469893b0742 0xe863788ab10de2 0x28423f5c52d0fd5 0x9142a543a18742))))) (q (q (q (q (w 0x1bb452486ee9277 0x292a0edc1db0742 0x13f21d0c5c3093a 0x2ac62968a8f893a) (w 0x1baa0edc4a503b5 0x69c2cf44a58fd6 0x69e19886350b36 0xe6c1cb804106f1)) (q (w 0xcc61a984048083 0x1b8a31ac2d70b99 0xd8c26541db83b6 0xea42454abd89a6) (w 0x2b0e13a85829583 0x76e0ed89e50dc5 0x271a4f2c9e11505 0x271e24e8a8f0702))) (q (q (w 0x97a562c3570819 0x2b1e167826784ce 0x4741674ac985a2 0x10445464acb83a6) (w 0x1bc429383b1154e 0x2a840ed86e510ae 0x25e42494acd9026 0x1bcc4cf8acc959f)) (q (w 0x1732566c1db0dca 0x115c2ac84510552 0x1b8437183cf159a 0x1bcc37785711026) (w 0x18ea154c6d70de2 0x67a566c223051e 0x152c0d48ad1805a 0x127426e8abd0fd6)))) (q (q (q (w 0x25e440989f50a4e 0x1aa419d86e90dba 0xaa60ed86e50552 0x2a824fac3731551) (w 0x22e2154c8130552 0x171c3718a791406 0x22e615486ef1026 0x22e41548527139d)) (q (w 0xa3c11183088553 0x17342ba85730a16 0x72c28b42238b9e 0x204c1548aa0851f) (w 0x25d2154c6f313ae 0x432147c507051e 0x142e18b810b115e 0x15ce17181cb059d))) (q (q (w 0x215a409c94f159d 0x22be24783b70762 0x22e619d835f1571 0x253e511842d1091) (w 0xaa2511c33b1575 0x253e0ed86e5129e 0x253c376851d1515 0x253e37986f10dde)) (q (w 0x275c252851d13a9 0x1254376836906be 0x10b437986f11092 0x1b94154894f0d52) (w 0x119424441db83b6 0x129608782ae8553 0xc6a4a7c2830615 0xe3453b4a8b848a)))))) (q (q (q (q (q (w 0x242a53bc4fd0a0e 0x18740e1490b940e 0x3a456241c38c26 0x18761d484888c27) (w 0x52a4f9c58d13e5 0x2b442644a0780e6 0x2ad41e04aa98996 0x2ad62a385450362)) (q (w 0xd1255dc4e50689 0x18da568c4330852 0x104c242463789c2 0xd8451d441388c2) (w 0x10f41a24ad38992 0xa7418d443d888a 0x2b561f78962888b 0x1f6a56bc4db147a))) (q (q (w 0x258a3edc3e9070e 0x27da56cc33b09ca 0x14442a24adb92c2 0xa40d5819e95bb) (w 0x16c4267c40d099e 0xb3c05d825e95bf 0x14b424f4ae18596 0x2b962c68ab695c7)) (q (w 0x2b9e19d836912c5 0x2ad414f851314cd 0x2b644b185b10afe 0x1bac37684db147a) (w 0x1ba428c85210a3a 0xcfc26d896295d3 0x147457486eb0dda 0x76c4a886e90a42)))) (q (q (q (w 0x11641c984190cd2 0x1b8c2de858f0de6 0x1bba574c6e50dde 0x225c57286e314f2) (w 0x9d42c04a798dde 0x144c51c8a6695cb 0x15fc19f8ab509e2 0x136c51e89630b62)) (q (w 0x1bba55ac5f10dd2 0x1bb428e86e314f6 0x2ba43708a23156a 0x27ca53cca7903b6) (w 0x1bac37789f38b7a 0x22ba53cca790dc6 0x1b3c4574a7b88ae 0x113c1b989750dae))) (q (q (w 0x258c26d849f14f6 0x2b6442b833f0a22 0x29e42de86e90a4e 0x1b8c37783cf03b6) (w 0xcec19f88568d9f 0x16f43678aa090af 0x1b3e37186ef0b1e 0x258c55c8363154d)) (q (w 0x1b3c37088570dd2 0x1602367ca7903b6 0x1b52457c4e90306 0xf341e9497581b2) (w 0x19141da893a879b 0x190c0b0815f0db2 0x14a456884370cd2 0xe4c37686e109b6))))) (q (q (q (q (w 0x76c37486dd14fe 0x1b3c20886ef0b7a 0x17ca1e9c6e308b2 0x136c5414a798b8e) (w 0x76c37184590822 0x10444d54a7b8d9e 0x14a449d86d902c2 0x1bb432284370cd2)) (q (w 0x12141cf83a90756 0xf4c2c786e114f6 0x104437786e308b2 0x1b9437981db0d9e) (w 0x29ee2c68a2887a7 0x1b8c1e989f30dd5 0x25d41fc43d38dde 0x163c22186690822))) (q (q (w 0xf4c21786e1079e 0x1b8c37786cf03b6 0x1b3e4bc8adc87a7 0x1b524bac10f0291) (w 0x27924f9c6eb0b2a 0x11641e984110b86 0x13bc51849e58dc6 0x11642e185db09c2)) (q (w 0x76c1e989f30de6 0x14b451c8aa889df 0x1b542ca86eb093a 0x27941e981db09de) (w 0x13be37286e30de6 0x5024f2c2d71215 0x29241e94a3183ce 0x13bc2dc8a7f0dda)))) (q (q (q (w 0x1592277c6f30dc6 0xc5251cc56314c2 0x170c1e94a6185c6 0x127429686369507) (w 0xf4c35489f31543 0x2ada4f9c1db09de 0x2a0c4f986e10b26 0x1bcc4eb851d0bde)) (q (w 0x275c42486ec93af 0x13bc1e986a9087e 0x14441a241db83b6 0x13be1e783f687a7) (w 0x752464c0e71191 0x15fc2d749d783c6 0x26de20c89b68aff 0x12224f9c3690b55))) (q (q (w 0x15c44164a8382b2 0x11b619d846c905b 0x15c424285350b91 0x2a9e012819e8a6b) (w 0x254a55ac29d062d 0x15e42b14ab78702 0xf642044ae987aa 0x2bb60d8854a95d7)) (q (w 0xc5a577c0550295 0x137c4e44af184ea 0x2bd612d82d095e7 0xea57bc38112c1) (w 0xf841ee4af9812e 0x13241b687f895f7 0x138c14f85b095fb 0x2c060d4819e95ff))))))))) (q (q (q (q (q (q (q (q (w 0x23c2581c3cf07f1 0x4540a348f18fda 0x24562b88914960b 0x1bba0edc1db0dbd) (w 0xfbc1a24a299452 0x1b942fc86f2960f 0x10bc53d86e09613 0x1aa437786eb0822)) (q (w 0x17d437884e509b6 0x12540ed85f70dda 0x76c58486df0dc6 0x256c21c86ce9617) (w 0x8ec50485b1161b 0x1ba436e8b0b0a96 0x1bc42fb86ed1612 0x76c2fd86d90bea))) (q (q (w 0x44c3434b0b8de6 0xb8c37086d7161f 0xc6418d8a09148a 0x119c1f186890dba) (w 0x150c26d849108ae 0x10e42fd86d90dc6 0x1bc437486dd12f2 0xedc35486ef0bea)) (q (w 0x17dc3768b091616 0x16aa588c1db0de6 0x1bc450cc4391432 0x25e458881db0bea) (w 0x1bcc2fb86ed1616 0x76c58486e90dba 0x1aa451486e09617 0x174c208843f085e)))) (q (q (q (w 0x1bac24a85f50de2 0x76c2fb86ed0a52 0x76c5848b0b0de6 0x2862375c6e30dbe) (w 0x1bb437889790a76 0x1ba436e85f70bea 0x2c2c37586f303b6 0x15120edc1db1612)) (q (w 0x9f2375c345071a 0x2552465c8cb01a6 0x136c2644a1984aa 0x2c2614d85b09453) (w 0x16bc18b83ef15c9 0x299c17086c695cb 0x2c461f585809617 0x9d42d64b138b5a))) (q (q (w 0x2c5e23285cc962b 0x10442ec8a350dc5 0x12da51ac6e503b6 0x28d43764b198932) (w 0x2c6e2ec882c946b 0x2c2a51aca350de5 0x12141d78645047e 0xc5c18d81e50bb2)) (q (w 0x25c45334b0b83b6 0xc6c0f285af04ea 0x25c54a4b1d862e 0x38c085814d0366) (w 0x1bc446984230cd2 0xc6c5218b0b163a 0x1bcc3728a350dda 0x76c2ec8a2a9617))))) (q (q (q (q (w 0x1b1c1718a089457 0x1bb45218a2a963b 0xebc0af84889457 0xa7411c86690c8a) (w 0x2c7e0ed85d91412 0x101c08383e701a1 0x48446080270036 0x20dc43e814d0232)) (q (w 0x1b5417f86d701c6 0x108c20b86690526 0x2c7a36bc6f111a6 0x1b5c58e83191486) (w 0x2c2c37681db1456 0x1b5e51a86e50de6 0x53a41bc49d0ff1 0x16e438048d381d2))) (q (q (w 0x28d629286fc9457 0x134521c11510c1 0x2c7e218840c9617 0x1bf2590c80d0cd5) (w 0xa443874b238a3a 0x2c96071866a8523 0x5c2593c1cf05a1 0x108c3214b2980a6)) (q (w 0x219c2118b249657 0x141a592c4810e1e 0x8cc10a4b2d893a 0x2cc60aa848a965f) (w 0x290a599c4590e01 0x11dc2454a43822e 0x87c1864b358832 0x11a42338344966f)))) (q (q (q (w 0x2cee2e28a029673 0x2182548c58d1521 0x2cf63838011001a 0x1c3c2a2857112bd) (w 0x175438386fb12b6 0x1c3419c85dd0a32 0xd8429087090fd6 0xd9c28e870b0e22)) (q (w 0xeac323495f86da 0x10444688237090a 0x1b542f485190baa 0x1c2c4af87030a4a) (w 0x5844f5495f8a3a 0x8d411b86f70c8e 0x10fc335870311a2 0x104438386fb087a))) (q (q (w 0xce42f485190baa 0x149436a851d0e16 0x118c23081a6967f 0x147429085e30baa) (w 0x1104537866a834f 0x8d437b81a70e06 0x175420887050df2 0x149436a835d0bc6)) (q (w 0x2cfc387857112be 0x1c3428e870b0e22 0xd8429087090fd6 0x1474385854b06da) (w 0x69e1b3836d0a32 0x81e01282071601 0x2cf20d3c1a70df9 0x2b745684461800e)))))) (q (q (q (q (q (w 0xe4c38486ff09b6 0x104438386fb0a42 0x178c2ee85190baa 0xe4c37e495f8bd2) (w 0x17544f74a6f88b2 0x1c0a4f7c5710bba 0x1c441f489ef0926 0x1bec2848511068a)) (q (w 0x27be38681a70e0e 0x202e4f785711015 0x178c28c85d50822 0x1bf24f7c7110e1a) (w 0x10bc381845912be 0x1c4438689ef0e1e 0x17742ea8a6e92bf 0x27be38885e90bc6))) (q (q (w 0x29be38485210df9 0x10e44ad86cf09b6 0x1c1c37d89ef0e06 0x1bfc38685190822) (w 0x202c387495f92be 0x1754208871112be 0x1c0438685e30a32 0xfac1f085629017)) (q (w 0x80429286d492bf 0x14442a488990dfa 0x1274269895f068a 0x1bec40585c314de) (w 0x8060d385190e0e 0x804405cb230e15 0x27be04182148403 0x2b762f485d51415)))) (q (q (q (w 0xec43818701073e 0x1044100851d0e16 0x10444034b018e22 0xc6c38785e30baa) (w 0x151a403c70f0ae2 0xe4a59fc4c909e2 0x1fb438186ff08b2 0x104438386fb139a)) (q (w 0x17a42f185dd0baa 0x1c2c11a88068727 0x201e29286d50a3a 0x201c37b89c31535) (w 0x147438585eb0e1e 0x8dc1e048078cd6 0x201c26d8439167e 0x1bd438687010726))) (q (q (w 0x225c2e385c30e22 0x148438482010a32 0x149436a851d0e16 0x1c1c0d38b01068a) (w 0x8dc10942018df6 0x2a6e0e782ce9387 0x1c42580c7fd0ded 0x80437e4a0b9416)) (q (w 0x17a42ea8a0a8403 0x2cfe28f86d49417 0x21825a0c22b0425 0x2d0e20780e901ce) (w 0x191a277c4ef0dfd 0xe7c1da82351602 0x10442888a530a8e 0x149436a85e90baa))))) (q (q (q (q (w 0x1c2426d8b0d0e06 0x1bf428e870b0a42 0x2c0637d87070a32 0x2d161e082370429) (w 0x2d1452984f3042d 0xd6451d8027005a 0x136c5868b0115a2 0x69c28c87070df6)) (q (w 0x1c2c29087090402 0x1bf429286d50a3a 0x191c1d587fc805b 0x1ff611a82370dee) (w 0x14642ea84110a96 0x1b5428e870b0bd2 0x132a580c6fd0a4a 0xe4c4034b458332))) (q (q (w 0x170c37a870d0e02 0x1bf4388802d0b8e 0xe4e28c8b010be6 0x1fb451b88070e19) (w 0x20c0e789430dea 0x80428c82150422 0x149436a85210e12 0x1bec3838711005a)) (q (w 0x1ff424083c10dfa 0x17a429286d5034e 0x80426184110baa 0x1c2c29087090726) (w 0x17ca041c6fd0a3a 0x20c108854909ea 0x10441c987fd0986 0x8042f485190baa)))) (q (q (q (w 0x147438585210e12 0x20e37e85250daa 0x1c2c28885190a91 0x17a42ea87fd0a3a) (w 0x147438585250daa 0xe7c5058700834f 0x104437e8083034e 0x10441d88a8c8107)) (q (w 0xb438785190baa 0x147438580830e06 0x1bf42e1870d0e22 0xb44ac84ee805b) (w 0x1bec2e1870d0e02 0x17a42f184110e0e 0x20c3818201068e 0x4640a5402d912e))) (q (q (w 0x69e1f08a5e8107 0x2182100c45f0e21 0xdea1c9c121023e 0x141c261c4ff0706) (w 0x1186383846089df 0x8fc3fec2990635 0xbb41758b3c900f 0x297e14983169417)) (q (w 0x8e452e4a8d85d6 0x2c06175831694bb 0x28c05281b30041 0xbb417584608043) (w 0x6ec1b889d0967b 0x127453e4b478152 0x15ec2b24a7d951e 0x11e44dd425984b2))))))) (q (q (q (q (q (q (w 0x9c20649bb8752 0x38c52c86ad029a 0x19ac2f786d50602 0x120420888670846) (w 0x206423c85190c06 0x1214387852d0a5e 0x219e30184790752 0x1c225a4c5e70b3d)) (q (w 0x149c385852d1052 0x8425a5c70f0bce 0xb842304b4d8332 0x2ec1654b4f85c6) (w 0xea437e4b51859e 0x2c0e2c78b0296a7 0x4ec09e81eb00dd 0x1c2c1d6864696ab))) (q (q (w 0xa4c14c846096af 0x21ac21b867896b3 0x2b542d54b5b850e 0x258c457896e95ab) (w 0x2d7648784d2915f 0x2d7e05b802302e5 0x2d860c0822b1199 0x10325b1c2870615)) (q (w 0x3a43624b6595f6 0x2da605b817296cf 0x15b42b1826b04b9 0xd861b0835a84d7) (w 0xa025b5c40f0812 0x5bc10b4b6d831e 0x39c3614b6f82e2 0x6bc0cf4b7181d2)))) (q (q (q (w 0x19da0d7c4c909a6 0xb743d74b7382c2 0x2dde074814c96eb 0x1c0a4d7c157135d) (w 0x5743f34b5b96b6 0x2de61c685168fcf 0x275e28389d709f9 0x199a5bdc0e70291)) (q (w 0x103a5bec67501ce 0x8843244b7f96ca 0x2e0e46787ba9703 0x23ea5c2c21f14a9) (w 0x12e2250c3250942 0x8ec5304b87832a 0xdb41b1840c94c3 0x2e2e03c81fc9713))) (q (q (w 0xd825c6c2830b5d 0xd862078409004e 0x134a5c7c1ed0a2d 0x3aa5c8c025004e) (w 0x1e9a5c9c0030016 0x136c2654b95832a 0x182e06c860a972f 0x5325ccc0b30291)) (q (w 0x15c43d04b9b8052 0x23441e94b9d8f3a 0x5325cfc54907a7 0x45c0a54ba19726) (w 0x2e962f688dc9747 0x16602c805b11f5 0x16e08880c1024d 0x141a088c4e50a89))))) (q (q (q (q (w 0x27ea1c1c4ff0706 0xea459848fb8bee 0x1cdc337868f1352 0x2cc63ea81fa93f7) (w 0x53c0d3c0e9034d 0x1efc0ca81ff00e6 0x1f7c59887df0e16 0x69c0a7808100e6)) (q (w 0x1aa447b41a78ac6 0x69e1b681a703b6 0x7fe3f8888b0ded 0x285c15a8315034e) (w 0x16a40de81cf0582 0x60c12e81b50656 0x158c05f836d09d2 0x180c56041a78aca))) (q (q (w 0x4ec18d82f6856b 0xe461c683911117 0x1c0a560c6430e69 0xe144454b31972a) (w 0x33c1c885050702 0x16a41678a39086e 0x60c12e81b50302 0xd142b280bf09d2)) (q (w 0x158c195895f06da 0x27ec39843858956 0x16e422843918e7a 0x1e643d387c508b2) (w 0x1142445c1fd032a 0x1c0c3888a2b08b2 0x20ac087888b0e02 0x104408c80810722)))) (q (q (q (w 0x1340b9807303fe 0x10bc21b8401029a 0x257c1e4832b1472 0x158c05f818304ba) (w 0x14640ff81db0aca 0x9741c282b7062a 0x6d42b280bf0306 0xe0c29785a909d2)) (q (w 0x257c1b68345034e 0x69e25585630656 0xe1647b842f1471 0xe120d3c95f034e) (w 0x364140438592be 0x222e2cb89b68723 0x1b5a491c92303b5 0x165449181ff0606))) (q (q (w 0x52447f814c9247 0x52247fc677101a 0x116c35289b78232 0xea424288ff08b2) (w 0x1c2c38188ff8c06 0x1efa4fdc8230dfa 0x248c3bb87a711fe 0x10042f9852f13f6)) (q (w 0xe1451c842f086e 0x69c2d682831046 0x15942b180bf049e 0x278451b895f0822) (w 0x149c28984fe834f 0x23fe30287ca870b 0x5ca491c05506f5 0x7b4167812101d2)))))) (q (q (q (q (q (w 0x38c150495f9046 0x2e244af81f105c6 0x72c1c2852d12de 0x16bc13286cb1046) (w 0x158c19580bf1362 0x69c2d584ab0aca 0x248c16741f18be6 0x72c0f481e50a0a)) (q (w 0x1414025837a9247 0xce449181f103de 0xe142f9852d12de 0x99436588230396) (w 0xcac05f89b10b5e 0x16ac25585650ac6 0x25bc19d8a39034e 0x72c1c285f30a5a))) (q (q (w 0x208c13284ab0d96 0x69c2d789b10b56 0x15942b180bf0656 0x13fc5c782ce8097) (w 0x171402541a78706 0x34003862483df 0x89c00341f18f6e 0x21f43914923845a)) (q (w 0x3fc4ba495f8022 0x260422f849108a6 0x17841a083430d36 0x114a4fdc2e50bda) (w 0x84422f85f1147e 0x1b2c00381710c5a 0x6342f685e1001a 0x27ec006800702de)))) (q (q (q (w 0x63418c886f05ca 0x2142437c2990526 0x27ee391800d000e 0x27ec181886f14cd) (w 0xa6423082ff12be 0x1c361486f8526 0x21bc3cb8a3f801a 0xa4c23082ff12be)) (q (w 0xbfc428486f8532 0x38404388411713 0x2e3e0f981490296 0x3845cac0890299) (w 0x2e265c48860974f 0x2ea638e82ff0e01 0x1b5250ec3031439 0x2eae50e88730602))) (q (q (w 0x84c10785310341 0x17b42f08452975b 0x1c342b88908975f 0x2ec62ec81a1146e) (w 0x2ec45d9c52f0421 0x21cc387868b0e22 0x77c5d382ed053a 0xc641718bab0532)) (q (w 0x28dc416872890e7 0x117c29782110342 0xbfc396872b0d1a 0x2eac5d48ba710e6) (w 0x176417182ed03be 0xc641698299053a 0x9400681749763 0x141c1088213095a))))) (q (q (q (q (w 0x2ed62e381cf111e 0x1c0b8816f0421 0x2ed25dbc18d001a 0x21c5d64bb586e6) (w 0x14bc5da41cd839a 0xbfc533895f13f6 0x2ec4230886f0606 0x2eda437c2990526)) (q (w 0x2e9c0e686390a5e 0x116c38041cd90fa 0x8440268a8092bf 0x2a740e64a818426) (w 0x299a0e6c2990526 0x2a765a782e30606 0xa6414981cd0632 0x7345d58318839b))) (q (q (w 0x2ec643d8b8e9757 0x7345ac88731751 0x19241d58a8290e7 0x145d680850e32) (w 0x2a0e23285ed0bb2 0x2e9c5c4804d1759 0x77c3468bb11506 0x27ea541c31905da)) (q (w 0x1cb45418bb18022 0x21cc17f87230e3e 0xa4c43781cd1756 0x89c36a41cd8532) (w 0x21be17f830116b2 0x80c04381730591 0x21f40c68ba70296 0x5cc2e382ca90e7)))) (q (q (q (w 0x21cc5d3812102e2 0xa4c113818d10fa 0x21bc35883110532 0x171412f4873839a) (w 0x41a541c2cf0592 0x1aa4068801b0882 0x1b5c0708857029a 0x23042e382cb04be)) (q (w 0x176454181210232 0x77443e8a690bda 0x12d437f4a6994ce 0x1584384840f09ae) (w 0xdcc2828a370932 0x53401385eb0bce 0x80437e8303175e 0x3842e382cb04be))) (q (q (w 0x4641c987010d16 0x1c2c43e8a83021e 0x1c3c0ee81e9153e 0x21cc534830316b2) (w 0x734188886f0d62 0x73614c829d0526 0x2eda25acb511501 0x12d416746b18022)) (q (w 0x21be1e78558896b 0x1aca439c3e307b9 0x1ce4003800d0022 0x2d862958b6094d3) (w 0x2eae2b289d9103d 0x8425dac0890d65 0x47c0a74bb78a56 0x2240bf4bb981ba)))))))) (q (q (q (q (q (q (q (w 0x21c5da4bbb810e 0x1aca5dec14d176b 0x259a5dfc11f0242 0xa8c17f826504da) (w 0xeac24449678dee 0x2f0e55e83589783 0x7fa5e2c45f1635 0x12742694bc7839a)) (q (w 0x1cec1a687329793 0x1c4c5a88a829797 0x29a417f81c91262 0x73414b829f0dee) (w 0x1274265429f8a5e 0x2f3e17f86f6979b 0x85c0e78bd18e26 0x21fa5e9c52f039a))) (q (q (w 0x5340448087179e 0x259a43fc1cd178e 0x6ac2e38bbf053e 0x2ed417f8bd30e26) (w 0x38406e81ff0dee 0xb2a0e6c1cd10fe 0x6ac108429f84da 0x72410b487f8362)) (q (w 0x2f1e044814e92cf 0x38406e88410295 0x73417d82fd0292 0xa7e132829e979f) (w 0x2f4e0d881ab041d 0x1fc437a8ba70725 0x2f3c0e682fb05f2 0xeac1d78778839b)))) (q (q (q (w 0x116422d86a48fe3 0x48408f86c4979f 0x144c4664bd58e3e 0x5543344bd78312) (w 0x17842284bd98d12 0x108c33b4bdb8bda 0x25e42a54bdd8f3e 0xc6018805897bf)) (q (w 0x27aa5f0c3ad0735 0x1c625f1c5ed0bb2 0x20445e849eb93d6 0x2240438b889023) (w 0x11825f2c14d17a3 0x2f924fdc9fb05fe 0x83c0e38b8901d2 0xa6c5e889fb044e))) (q (q (w 0x2daa5f2c811052a 0x53c4b380bd0a62 0xc624b3c0e7000a 0x20441138be783be) (w 0x118417f872297d3 0x25941b04beb8022 0x259c5f482110a62 0x2f940738beb044e)) (q (w 0x259640882950536 0x259e204841117c5 0x10240a8842f0e06 0x52458580bd0d16) (w 0x2eb404286fd0c8e 0x2f8e17f800501ce 0x2f445cdcb9b1759 0x734335896517c6))))) (q (q (q (q (w 0xa6c17f8461044e 0x89c5f38811052a 0xa5414d82ff08c2 0x10bc5ea4be39022) (w 0x2f40a8840912ce 0x2fac17681490d1a 0xc6438c864901ce 0x224103808517a2)) (q (w 0x71c5d642079022 0xa44fd8b89044e 0x19b4103814d01ce 0xa6c0e6896517c6) (w 0x1bd2103c811052a 0x81c50e86c70602 0x25641be80c4840f 0x1c1437c87070822))) (q (q (w 0x31606986ab0df6 0xf0c4b2c33b08e5 0x1244479849512cf 0x316323868b018a) (w 0x31438184231019 0x191c385870f0bda 0x2f4c5d682350466 0x290c5c4803f00a6)) (q (w 0x5340a580e701d2 0x73433588110506 0xbfc18086d5040e 0xeb45278b42818b) (w 0x9b418c82350e16 0x1cc40885ed0bd6 0x52405e86fd010e 0x191c044884101ce)))) (q (q (q (w 0xc0436a80c5010a 0xbd418c480d85fe 0x2c2c40682a5045a 0x22442080e70292) (w 0x73446f8811018a 0xbfc18086d5040e 0x2240d581a0818b 0x27aa406c2130422)) (q (w 0x19b421185ed0bb2 0x314103872b039a 0x293e500872893d7 0xa0c2f3859f0ae2) (w 0x176410380c50e56 0x2dea585c0c50e5a 0xbd45e88b43822a 0x8b40d58319042a))) (q (q (w 0x73410388df054a 0x204406286f5143a 0x214408b896697c7 0x5340a580e701d2) (w 0xe644d08ba897cb 0x24438c80ab005e 0x8d45f2807317a2 0x2f8c13683190432)) (q (w 0x1abc39085ed0bd6 0x107c04686f5143a 0x19b4103872b084a 0xe7c4798491039a) (w 0x20445858411092a 0x107e06289eb0e3e 0x11a4249838b0281 0x1bc08a8138884b)))))) (q (q (q (q (q (w 0x12545f2808717a2 0x8d421289590922 0x2f8c137826d0632 0x57c0a8871f0d1a) (w 0x81c46f8811083e 0x73433687230e2e 0x23406286f5143a 0x31437a8a1d0a5e)) (q (w 0x107e1ec8b6a840f 0x14c4f5cbd31759 0x52c07380e910a2 0x19241198085029a) (w 0x31437a8a1d040e 0xaec18c40c59022 0x2c2e08f8b7a840f 0x22404280870029))) (q (q (w 0x2f8e10685f296f7 0x2f9614a829b000d 0x2245da82fb1081 0x3a44464be783e6) (w 0x2c2c5f3814d0296 0xc6415e85f2911b 0x836446820d0406 0xb1c10382050be5)) (q (w 0x314446820d0296 0x2da42f882ca840f 0x171c14f420d96de 0xc44113820d031a) (w 0x2f4c0748121175a 0x2c2c103814d0296 0x171c277420d818a 0x5d410384ef8a5e)))) (q (q (q (w 0x2c2c10680870112 0x81e062888d018a 0x83616482651505 0x223653482fd14cd) (w 0x7fa268c52d09a1 0xc0c5044bd3840e 0x282614d829508c2 0x7ba5f4cb69029d)) (q (w 0xf742e282cb0ac2 0x103c20683e10b4e 0x2c2c074814d004e 0xe4c18188c083df) (w 0x774541812103de 0xb8c14a8b0b0632 0x2f4c06282071412 0x1b8c181870083df))) (q (q (w 0x2304181886097db 0x1b9418187029183 0x1a5c23287a097df 0x24fc3bd4bcf979e) (w 0x2fc62b8879c927f 0xb3a5f9c4110b3d 0x2fd6090814b009e 0x1aa25bfc5c516fd)) (q (w 0x2d2a5fbc6d7085a 0xf742938bf70606 0x103c206841107c2 0xa0c2f685d90be6) (w 0x1bc45e286ee97f3 0x2fe25fdc6890de6 0x3a40a6802716fe 0x2c2c0f78bd3040e))))) (q (q (q (q (w 0x23cc2394b7f818a 0x149c36b4bf98922 0x2fe25fec5f30bda 0x2ff62ec8bfd10ae) (w 0x2fbc43385270e15 0x2fb4345845f0bc2 0x27da433c3030e22 0xf8c4d68405098a)) (q (w 0x219c2488bf90676 0x3c5fe83030dfa 0x23042f98bf505ca 0x17645a544c59616) (w 0x149c5fb48678506 0x131420888670606 0x23d4168825f0be6 0x13c0f78bd30bda))) (q (q (w 0x2dfc46081210296 0x13160628b0b040e 0x1c3c3888bc50e19 0x2d2e5fd83030d16) (w 0x7bc5e982d305ca 0x3142628bed0b8a 0x99416441ef840e 0x13c0f7820c898b)) (q (w 0x2dfc46081210296 0x7be06282071616 0x2452106c5c711e9 0x23d620d85e70bb2) (w 0x1c3248acbd9090d 0xf3c2b586ef0606 0xc0c3764b7f8792 0xc0c37046ed8e16)))) (q (q (q (w 0x159c3774bc58dfe 0x2fb45e283c9079e 0x2f6622f86f297a7 0x2fb43448bd317b6) (w 0x1c244f686fc97a7 0x13cc27d870d151e 0x2f6c5bf83cf09ee 0x1a2c387841b0402)) (q (w 0xb1c5e983030cd6 0x34c5e285ed0bce 0xb1e5f68119021e 0x117c27dc3cf17b5) (w 0x27b634587110e1a 0x1bc437988f50ddd 0x17144f683030cd2 0x4645f682c70596))) (q (q (w 0x9c414a820d021e 0x7345e281ff04ca 0x117c5ed420d83de 0x1bcc08781190d12) (w 0x52c5af82c8858f 0x299c0ee82c713db 0xc6437781b1079e 0xb32547c6dd0b8a)) (q (w 0x2fe25afc14b16be 0x1b5c42b86a9087e 0x6c41528a67153e 0x7342f685d90632) (w 0x7745334b7f83fe 0x97c16583190362 0x2d7c05a811916fe 0x2e4c5e281ff151e))))))) (q (q (q (q (q (q (w 0x1b740e6820d03de 0x1e41cd4a8f97da 0x17b42f5834d075a 0xc0c38486fd16ff) (w 0x1bb416285f30a5a 0x1c3422f889c97a7 0x2f4c16585c50e22 0x27b408781190d16)) (q (w 0x77411c864717da 0xc640d88461153e 0x83454783030df6 0x2f140ff85ed0bc2) (w 0x8360f781cd1726 0x27b616480b71505 0x17ac11d8be10e15 0xe9c1cd4a8f8bda))) (q (q (w 0xfda1d3c5ed0bd6 0x2ebc1bb83750c46 0x1c3c100841b074e 0x179c1a68a8f17ca) (w 0x1c1c0e6866b0bda 0x80600b87050d56 0x7fc1008a510e11 0xe4c08781ef178a)) (q (w 0x191c38081190d16 0x1cc04086fd0b8e 0x7fc1068319029a 0x16409442018726) (w 0x1be40a88bdb07a2 0xe9e00b87050d56 0x284053838b00e1 0xe9c3238081014f)))) (q (q (q (w 0x1c3c20d8b490aea 0x2f940d181b708be 0xc441718b4f0e22 0x1a2c380820105a6) (w 0x43c09083930232 0x2f1414181ff0bb2 0x1c1c0e6866b03de 0x2724414870a8403)) (q (w 0x15ac51b84f30e12 0x2d242e2856f15ea 0x179c2ec88671696 0x1bec5b482d30506) (w 0x2d3c0dc82e51726 0x52c01180eb0172 0xb8c504870f0836 0x7fc1008149041a))) (q (q (w 0x7bc5e281cd0cd6 0x106448a420197da 0x73433485ed0bb2 0xc0c08c81ef178a) (w 0x11cc4cf43a78402 0x215c08c86a90672 0x20a610083030bb2 0x2f1441484fb0ddd)) (q (w 0x2fb4181810f03de 0x2f641d38bef0402 0xc0c08c8bed0d12 0x267c36b43a78402) (w 0xce419d89c908e6 0x15ac27b87dd09e6 0x2d242e28af50ade 0x2e420d81b917f6))))) (q (q (q (q (w 0x3ac5b486f114ce 0x2c7417282e305c2 0x2e4c106802305a6 0x17b42ec81490296) (w 0x7bc5e2828303fe 0x80418186690dba 0xc0c37183a7039a 0x2fd45af40b98402)) (q (w 0x7fc1708a9c8403 0x7fc11f808a841b 0x7fc100831b041a 0x171c46080130172) (w 0x52a1d3c14b0292 0x18a227dc1490046 0xd2c02c80010aee 0x17341cd805d06a2))) (q (q (w 0x19ac0a8808f00b6 0x17ac2f085d91072 0x1c1435586f90bda 0x1c241d6868b08be) (w 0x52c0398bed146e 0x28dc3848b7f0dda 0x1bf42e382d104be 0xfc00586d50c8e)) (q (w 0x1bb40d182e505a6 0x90411f814b009e 0x8641708871041a 0xe9c0ff80b90636) (w 0x1104075405b89f6 0xb4412f86a917ee 0x1b5c42b8bf90b8e 0x52c027805b0606)))) (q (q (q (w 0x17b42ec831b0482 0x13ec1d3800b0172 0x8340ff82e105ca 0x52405c81ff062e) (w 0x2f1451b836080b7 0xf241e686230e1a 0xdd41bb87050d56 0x17b42f084510dfa)) (q (w 0x1c2202ec14d175e 0x1741cd834b09a2 0x191c37e845f075a 0x1bb42f685eb0d16) (w 0x24202ec14d00e6 0x2f12019c3ad0066 0xf3431186ef17ee 0x1a9c37381ff0bda))) (q (q (w 0xcc228837506ee 0x2ebc082866902a2 0x117c42b80d117f2 0x1a2436b86450dbe) (w 0x1cc013805d0606 0x17b42f085d9029a 0x21c410c801717da 0x17637681ff0636)) (q (w 0xf441e589a1175d 0x1a9c34482c708be 0x2fb408c810f0dce 0x48408f88c1002e) (w 0x188c22841a380b6 0x117c5d7837706ea 0xc0c35587050d16 0x5c2f685e10346)))))) (q (w 0x1740748bc510e2 0x90411f81b517da 0x83418d81a90366 0x43c08c81ff05c2) (w 0x48408f88c10172 0x1a380b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,7674741834561635860620),(21,118761685926023),(22,14563532854),(24,136123913954110099019494177768791812939782),(25,279798327856874156190974746638),(32,817073674856783637545352790086),(37,1126036812416835810),(44,16616688715103144019930474951534026758),(45,102816015401023),(46,179610515020876239164259324987989729680341946335748122),(50,131406740594783),(65,12550643854),(83,53199082445646305766228104),(92,102816753762367),(98,118209983750207),(120,123709555384531),(121,106115355795602),(136,9187564047075276095689),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(207,95668787273862),(208,126455112851590),(209,6973711528655342600255),(211,75566719235050672682778778),(214,109962371203209),(215,8781690634857772073094),(225,247603725590029681966163705866),(226,1342104577746755594),(230,12416393279),(234,837765199746654346),(237,95663820357678),(247,14429921343),(248,8929034874177625145458),(255,12886327359),(256,9224245838549129314455),(259,118209916559423),(262,851283145588539455),(273,11693407061300033432589942695273096705749320957986),(291,7084382987553988771984),(297,16616688732438838669006218255830958086),(300,9224493566767821971637),(302,102266662445202),(303,133052988022930),(307,133053592002706),(309,9224466535823135162514),(327,75566719235050673823891643),(328,1116928445541433369),(335,1126002723596443818),(340,38690238350587407248916509),(346,4169401061505166336032),(355,56523702232029540366409774),(408,1040450275608510665),(428,117661167575174),(429,126457260597382),(432,1035946125889290383),(444,1486237360156401674),(445,13691871370),(449,1126030763894612138),(450,1126032413161791658),(456,35666521691353802938302489),(457,102814740168758),(464,9150679562278284198098),(486,2332724719933924086383570313297926),(489,596759038766603993901881114800),(493,117661972979858),(494,133055135768722),(521,38690238350587407719112784),(526,132504104698001),(527,8966153565944704819334),(530,1013422628717961364),(542,9187505488733100589209),(546,136902151110809),(560,98967590600758),(566,1008927826257715356),(567,15034196124),(568,4169401061505165950993),(589,23757373539),(591,16242229475),(592,245127845437653925773738852358),(593,118761685926041),(594,5719040136093387677746),(602,619041957887140688030858600618),(609,9224444017824528416906),(610,6936818046562083356826),(611,133056142303399),(615,574474002033400409435051335854),(616,127558852591782),(620,118211795427475),(628,1080992019110232232),(629,1117020816129196200),(630,1117024664621220008),(631,1017916331868373130),(637,1261703),(645,8154433764214355206280),(647,11745411211),(651,131957301805228),(666,174245343525708220499559552772610842132568),(682,8375371313497647243346),(697,1126006022265479322),(703,1121515068766748853),(704,134706416484532),(705,136355885252788),(720,38690090871215907842482201),(772,14351864145614343323654),(773,36574359866791184122036249),(774,14315123789751604543522),(775,15089887040847405711394),(776,3318049),(777,127008090284167),(778,3186987),(779,14647165200672710262850),(780,11745312907),(781,3318091),(782,38689795628729639025369120),(783,3350827),(784,1035908187906162790),(785,2028466291749516060052333485178886),(786,1089951383434608754),(787,1080944184179867760),(790,702641815480746012),(792,1116972981198831736),(794,38690238463189493366661179),(795,9187550532427432255689),(796,125903880405126),(797,562985691509096496),(798,544971292731129894),(801,563003285842886688),(819,684627416971264024),(835,4243165518152532975642),(852,1094498417932353582),(854,689126618283065398),(856,71939498793112749145948328),(857,864771402066083904),(859,3579091736498079719449),(860,1013428677844312214),(861,80273610948686),(863,963869287847886934),(865,80273610948698),(866,1008886590141939808),(867,102266258841646),(868,126457260597398),(869,68915929865480813025755282),(871,596759038582136557562832199874),(872,8892402621749313249456),(873,98967590600828),(875,8855446067811665559598),(885,4888650044064862661540323073261762),(886,131953073193023),(953,1116998823077904536),(1001,8264925050529462878257),(1002,864786795631353905),(1003,508960089509019718),(1004,15435964527),(1005,1026942225639678146),(1007,131956831797359),(1008,38688024583651682209234961),(1009,35667370426252419142180911),(1010,9150666047626010296409),(1011,4169392038360845066257),(1012,316946804609817446646217383953),(1013,133606233923782),(1014,8412692696941886718105),(1015,69521536631065378811347138),(1016,131947905556497),(1017,38690127764709004070862910),(1018,38690127778219802952974398),(1019,38690127728674708889518135),(1020,614090803816416130059610947782),(1021,1026940026280878283),(1022,106114684625049),(1023,1071959527396786318),(1024,33249260347934903160397866),(1025,6309281903255759478822),(1026,38689795484596856347287584),(1027,106114214731921),(1028,10268819591),(1029,16107036726),(1030,8781686108716679946410),(1031,68916704736828746720551047),(1032,12886425663),(1033,8892357587952868188354),(1034,16643973207),(1035,16644751479),(1036,16644882551),(1037,8965991420966902775942),(1038,4722929468561154244640),(1039,136355885252793),(1040,1130536013192077488),(1041,102266997989522),(1042,118211527385238),(1043,36574359983911165934223398),(1045,1080959577744744497),(1046,4722929499351238279228),(1047,9187491964736656015496),(1048,123709018415257),(1049,14429659278),(1050,14429667481),(1051,614091710584599344173123436742),(1052,84672663699510),(1053,84672663699534),(1054,963850593868234838),(1055,657604169671082030),(1056,657604169670508590),(1057,968384431072116872),(1058,4722659249834732945440),(1059,292172589798517293947684085782),(1060,132506252411081),(1061,12483256378),(1062,123153960140865),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1066,869296995013394588),(1068,131957301846209),(1069,1753183),(1070,6825826766117115576342),(1071,117660630048832),(1072,80273610948662),(1073,106115489980589),(1074,1117010368217661497),(1076,4169243410226689130510),(1077,1117015865775882297),(1078,64684652643872754857623598),(1079,36876591452328370083913778),(1081,133055739748498),(1082,123709622001783),(1083,105560700477504),(1084,131954281144384),(1085,10336018579),(1086,12550611091),(1087,1071958427885191337),(1088,137455262802098),(1089,1126002723126460555),(1090,102814740168794),(1091,96217603424395),(1092,14430003350),(1093,3579091736498885025817),(1094,7084360467906450227263),(1095,1071986467243778223),(1096,1117025761380720704),(1097,136352327721024),(1098,1085473625686343855),(1099,2048111),(1100,133606502359210),(1101,136352327803005),(1102,36876480672772091640733722),(1103,869292043183980590),(1104,9187528005075795230806),(1105,136354475286653),(1106,8892402627246200053929),(1107,132504104698029),(1108,131951596937240),(1109,121508719665298),(1110,131956831969391),(1111,616567288431679170618536394952),(1112,954867036932235413),(1113,1089997560506671187),(1114,85766269542459),(1115,8929061886975671803965),(1116,1089989871509577929),(1117,105560565874735),(1118,105564794118208),(1119,130857387450534),(1120,783706608773414975),(1121,121508115734677),(1122,126458199400534),(1123,137455262802130),(1124,118761685950611),(1125,37887480824770202606435961454060822578),(1126,614091106047893552814687125672),(1127,16711983288),(1128,1085498366644265136),(1129,118207835914375),(1130,123155772080221),(1131,1126030762283868333),(1132,131957301846188),(1133,35666521691354353029660697),(1134,4611978786491785805853),(1135,136351858401432),(1136,36876480528639309231087642),(1137,136352328261805),(1138,837755303000883335),(1139,118761685803158),(1140,126449877377063),(1141,36876591452328370553446455),(1142,10537320595),(1143,851282596570955932),(1144,8412683683694915371161),(1145,15101264077),(1146,37783396492984789552783385),(1147,1835103),(1148,950344742788448351),(1149,37783285803525794504884283),(1150,8596759265629327753272),(1151,131950053392449),(1152,6530642832140206915598),(1153,55617118538808251510825103),(1154,977380085656101010),(1155,977373487780929670),(1156,38690238436167345779466269),(1157,2776770848967992793961636349407734983503085600),(1158,6604465837232668205078),(1159,6161743979463638966294),(1160,1116976274834137143),(1161,35667111987164711735386134),(1163,33249260347934903093248014),(1164,38690238463189493366611997),(1165,10335928343),(1166,1126030763894202507),(1167,33249260347934903160397838),(1168,38690090632502035633012768),(1169,8412584591307564245127),(1170,35667554709024130099240998),(1171,5276264235128024588330),(1172,1116999922856960055),(1173,36876591447815424003498039),(1174,1400971),(1175,35667554709024130099240982),(1176,1071960626908471438),(1177,1071952929991499918),(1178,7121204400513036157064),(1179,8892402629997193986249),(1180,6973445756352802979872),(1181,8892402627796627103889),(1182,35666521691354353029759001),(1183,133049028091982),(1184,8006823787225169404044),(1185,119311374540934),(1186,1080943079768596527),(1187,9150449786876590481433),(1188,5571448169104866164774),(1189,12885680192),(1190,7084252354570109820987),(1191,6825871803763126665248),(1192,4612217503663067455550),(1193,8412710712439907877058),(1194,4353697344013394558998),(1195,614091106047893552814687387848),(1196,8412728726839155589314),(1197,9187505493132019597506),(1198,8412692695292619317442),(1199,53332555513885),(1200,8412710709141372993730),(1201,9187568547375831777492),(1202,121509726724252),(1203,8855432565810890244240),(1204,16643981407),(1205,36876591452328369479704631),(1206,6825826766117115674646),(1207,75264635363109006095352008),(1208,1121515066820534441),(1209,136903694622889),(1210,1228827),(1211,80273610948703),(1212,8892357587952331268290),(1213,1876063),(1214,1117016417008984216),(1215,1121529363693240532),(1216,8154415755863763951803),(1217,12953493680),(1218,1080970025589129360),(1219,10335953035),(1220,515043509754826765136007618694),(1221,778294),(1222,10201325592),(1223,1126034063569477683),(1224,34156212967058508257304590),(1225,1204366),(1226,15369683039),(1227,4353868498943659786262),(1228,8818412964777196601498),(1229,12953518253),(1230,9039481125597648486460),(1231,15101296841),(1232,2028466290842674116885172300431366),(1233,35667111987164161644027926),(1234,963856087936098331),(1235,6309335946452093329458),(1236,12885958753),(1237,3579091739248066830368),(1238,1126033512673812693),(1239,4722659249284238778385),(1240,136905573990569),(1241,123709823754385),(1242,38690127778220902934364222),(1243,12550643862),(1244,990898033444233364),(1245,508960090381549647),(1246,1071983718934585510),(1247,1121520016703504534),(1248,4464404833902378024992),(1249,8892402596457995182222),(1250,36876591438814822623879230),(1251,75566829915520615451435202),(1252,8892402629997260972201),(1253,9187564047074940551344),(1254,8412728726838417309849),(1255,16309403835),(1256,62871522110316104501043340),(1257,900821639964467334),(1258,38690127778218153685532734),(1259,75566645394017988109516938),(1260,1126033512673747122),(1261,12953550905),(1262,84672462856331),(1263,4612235510914348630090),(1264,2048241),(1265,15101239504),(1266,22747306794745796968203050523316419566357688311840),(1267,38690127728669760617431095),(1268,106115221495953),(1269,6826088037025628405894),(1270,6936818043812565958807),(1271,8781442908838572466311),(1272,38690238350587407785787421),(1273,1121530462131069129),(1274,7785440296906305273947),(1275,8486475169637500256450),(1276,106115422945437),(1277,6862999537922155364415),(1278,8781695141208057766023),(1279,1163291),(1280,1990894),(1281,16779190503),(1282,55919313100224310939861132),(1283,1261583),(1285,7121294485150973870134),(1286,1126006022265520285),(1287,544999334170386520),(1288,38689795628729639025442895),(1289,37783433278372801751171101),(1290,38690238445171796456726590),(1291,8965991420966903046278),(1292,4353949547791886106646),(1293,38689205319407381657427993),(1294,102266258841655),(1295,12952477745),(1296,38690090871222504845139993),(1297,1089998117913944265),(1298,128106058088617),(1299,74962293209726508034818248),(1300,9187564047074940698822),(1301,8389615670),(1302,616567892894588977933727752392),(1303,1121520017039089872),(1304,8117414166480538542228),(1305,11677720622),(1306,7449526319),(1307,1990887),(1308,9224471048769685340372),(1309,71939646596776410226426050),(1310,1121530463808970968),(1311,8412526040113757700186),(1312,4722929486155488100432),(1313,86322065752118),(1314,75264118786712700272050370),(1315,9187573055923462799573),(1316,1990897),(1317,75567014405474952301674706),(1318,38690238350587407987507232),(1319,130854366887994),(1320,2048231),(1321,9187564047075276284112),(1322,38688024583651132520529945),(1323,37783433399998032659595326),(1324,1228939),(1325,120956816359563),(1326,106114483200145),(1327,106115490029721),(1328,1085473625619234989),(1329,8117522241875204046988),(1330,123708816728209),(1332,864790096045736000),(1333,1126034063569346611),(1334,16617195862012035674647215093927985158),(1335,15435948086),(1336,837765198672740496),(1337,38690238458685343916367901),(1338,36875705900513246224801821),(1339,9224453031622396846282),(1340,1949883),(1341,34760417766588171598618703),(1342,75566829924528914217664714),(1343,38690127764709003466760254),(1344,71938244396500788295458962),(1345,6936818043812565958802),(1346,16617195862012337906097615151594356742),(1347,2028466291749552967052931537059858),(1348,10067517575),(1349,132504104665233),(1350,106115020071065),(1352,38689869474257676955795515),(1353,1163287),(1354,8855306451275415355536),(1355,1261591),(1356,221207),(1357,1126003273486426266),(1359,132504104689837),(1360,1121529913381937353),(1361,136903694680181),(1362,136904298954965),(1363,95668787273871),(1364,8781695141208057561256),(1365,8117544759873340907660),(1366,66498742345067553988214924),(1367,1228815),(1368,1126033513344983242),(1369,968389378673074311),(1370,136902151209113),(1371,8412710712439840768194),(1372,1089989871509602502),(1373,75264524651118265860980930),(1374,1071983720075436198),(1375,1085498367919333552),(1376,7084112727590109184032),(1377,136355885252797),(1378,1040450275608019079),(1379,75566792792317546860855442),(1380,9224462010780346433682),(1381,1126003273486278795),(1382,4612231016109069262889),(1383,8892357587952868163778),(1384,9187505488733838868674),(1385,71939646596776410427867330),(1386,9187568547375831818456),(1387,75264561580636860640370904),(1388,9187568552323634102473),(1389,569521334997426736626881069250),(1390,4612185971318447603792),(1391,616564265785070719723181228206),(1392,9224462011331243311274),(1393,16242303203),(1394,9187568541327712329912),(1395,9187568545176003158217),(1396,9224493566767822201045),(1397,1094493471136465043),(1398,8892402627796627038377),(1399,13624262795),(1400,134703127920821),(1401,8892402629997193863337),(1402,9224466514379973804179),(1403,8412710709141305884866),(1404,7379494858986439647366),(1405,133055471313042),(1406,614090803816416130059611087046),(1407,1121523315305160857),(1408,106115221594269),(1409,4243174525351855054870),(1410,86321730314382),(1411,9039931538342447481026),(1412,1121523865061171369),(1413,14429937811),(1414,616566986126446297866263273666),(1415,4243165518152532975645),(1416,134706416525492),(1417,9187568547375093317812),(1418,1121523863249158325),(1419,38690238463189493702164509),(1420,8375353294700285845542),(1421,4612231017210392862780),(1423,1013428126947156118),(1424,45943350546417413804965905),(1425,7584210998),(1426,1116975727226069046),(1427,1126002723126632602),(1428,873792346357121158),(1429,4612231007314720849945),(1430,9224466542421614346410),(1431,8781519470032237764750),(1432,1035951066040360999),(1433,68725987057718),(1434,4722803379867624931353),(1435,38689795484596856615723040),(1436,8412728729037172129949),(1437,133606837903547),(1438,869298643206905910),(1439,95665095827510),(1440,8892402596458196713614),(1441,14429692051),(1442,8781695141208057569449),(1443,8597119583838369095820),(1446,8781690607368437842089),(1447,869298644482064438),(1448,1126003273486385299),(1449,62128917192758),(1450,66498447057536491931697290),(1451,1080943080842584118),(1452,869296444452053046),(1453,67707852753726703172853817),(1454,4827785482278861656925031203528726),(1456,74962293209726508034547885),(1457,38688024583653881769361433),(1458,8929192521607073153170),(1459,8265109701964690702432),(1460,873796744135131270),(1461,1035946125889290374),(1462,6161743979463571816470),(1463,71938244391981243870298246),(1464,118207634554970),(1465,684600475714592801),(1466,1008859097183248413),(1467,14429569159),(1468,131957301944492),(1469,96217066496016),(1470,5608490317826732245016),(1472,6862837375892594237487),(1473,15369437304),(1474,316946804609817446647224074265),(1475,35667370430758767548620847),(1476,837749804301860927),(1477,33248374904215516744040465),(1478,136905573990457),(1479,6862977010027407228991),(1480,1071983720074961031),(1481,117657945956491),(1482,11745280135),(1483,9187564047074940698790),(1484,10067550355),(1485,6494042137350316023950),(1486,133049028091994),(1487,596759038434513058230160605360),(1488,117657945882763),(1489,10537255051),(1490,4612113896129874362397),(1491,11745304711),(1492,12482986047),(1493,9224489063168194584754),(1494,6494042137350315819142),(1496,8412553066109837049914),(1497,96768768688294),(1498,864787345521631296),(1499,1085464278964977830),(1500,102814606057614),(1501,873797845257437327),(1502,864787345790091328),(1503,864793943195304000),(1504,38689205319407381053177873),(1505,71939609680763666593792134),(1506,117659421818943),(1507,96217603424391),(1508,1094505566838505638),(1509,8486466149785069477952),(1510,1094505566905884838),(1511,10469777501),(1512,837765747757408319),(1514,1008891537675518010),(1515,74962293218733703799611560),(1518,1116976276981891161),(1519,596759038582136557562832109744),(1521,137450698924175),(1522,9187505475537685807239),(1523,864787345521631295),(1524,7158142929604531273862),(1525,6862999537922155372607),(1526,11677679679),(1528,1089939837421527130),(1529,8006463455270622101560),(1530,137451571470475),(1532,123709555376284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576621,get4 s2576621 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576621 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191a1a8c0790c8d 0x1b7a1d3c6450606 0xca2b5c6fd0606 0x1e4345866b02a2) (w 0xf3c37740338606 0xcc36b82c70d52 0x8642f681a306ba 0x3a45e280e10dda)) (q (w 0x9040da8bed00ba 0x46417081a90366 0x48408f88c1021e 0xc6c11f83a700b6) (w 0x15ac0ff820d0172 0x42c48281048067 0xc5a02dc0e1006e 0xce0ff80b90066))) (q (q (w 0x17618c82bb041d 0x188a05cc2e1062d 0xa7a0d1c37706ea 0xc5c3ff85f1040a) (w 0xa402e892305c2 0x2e9c0a6866f0cf6 0xbec01980890296 0x1745d3866a80bb)) (q (w 0xe4c0a5405d8066 0x81404386ac840b 0x412102c2a70066 0x814335420d8366) (w 0x4840a5420580ba 0x6342978b6e853f 0xc5c116822705c2 0xcc14f86b30636)))) (q (q (q (w 0xb4215dc1cd1772 0xb840c681730b8e 0x89c1168203062e 0x13ba163c31b010e) (w 0x2f9c0ba831b0406 0x21f40198087039a 0x95c16442bb8576 0x89c116801105c2)) (q (w 0xaf443f42578406 0x4459382bd8be2 0xc6c18c826d05c6 0x95e33d811f04ae) (w 0x47c12b8b690291 0x19bc01980870cce 0x81417d82bb0ce2 0x47c0a5425780ba))) (q (q (w 0xaec14f866686eb 0x95c02e820505f6 0x293202ec25706ea 0xe3c0374205875e) (w 0x52a12bc139027a 0x73c277429f97ce 0x3ac10382c68577 0x3b401980890292)) (q (w 0xcc14f814b00ba 0xa429787fe80bb 0x73c2834207829a 0x81e0448206853f) (w 0x73c103817509dd 0x17602e81210066 0x1cd2103c0d9132d 0x265a163c70105f6))))) (q (q (q (q (w 0xdd402e43a78832 0x47c5f182d086eb 0x171c019837500ba 0xdd619c89648067) (w 0x47c01980b70291 0x2f3c46a403380ba 0x13be1ba899e80bb 0x2eda2b5c29b0635)) (q (w 0x67410a4577839e 0xecc1dc83448c47 0x8c01482148c53 0x1a262978b408c8b) (w 0x140c28085c3093d 0xf1419c83c68d4f 0xf1e19f83c0878b 0x151a356c529126d))) (q (q (w 0x29d236bc4db0a52 0x14a427546dd8b82 0x156a36fc5490a9a 0x181c52a455b879e) (w 0x1bb614d85ac8dcf 0xd6a1ddc3bb0689 0x1bc61ee8ab9000a 0x16a40dc836d09d9)) (q (w 0x144426e834486db 0x1ffe27083448fbb 0xbc6178818705e5 0x228c3d785ff0fa1) (w 0x26a4426873685e7 0x1b9e0b086e69053 0x19aa426c1cd0211 0x1c4242bc70f0836)))) (q (q (q (w 0x89c18c82d30b9a 0xa6c14a856f08c2 0x17641b485b10b56 0x125424884570bc2) (w 0x14ec298896e90cf 0x2141e1453b8b56 0x14ec406893109b6 0x1184113831903be)) (q (w 0x26c42d585af052a 0x1244433834507de 0x1bec38388f3092a 0x6d40f284608a77) (w 0x16c418b831b04ea 0x106437f80c50b5e 0x1bdc208853b0e06 0xa9c18086d505f2))) (q (q (w 0x2cf44b3486785fe 0xc6c11682350466 0x23cc24a8491062e 0x108c37f8703018a) (w 0x19ac433870f10ae 0xa9c20886f70daa 0x31617f830105f2 0x215e20b841b0cf1)) (q (w 0x215c34184190f59 0x1e0c211867490cf 0x12441b48b0690e3 0xf0a451c49511e6) (w 0x123c460c33b067e 0x1e3a46acad512c6 0x1db2482c86710e2 0x102248ac6730832)))))) (q (q (q (q (q (w 0xd8c4fb4937817a 0x7b43584363880a 0x2596027821092c7 0x9d442685af1649) (w 0x1044381846104e6 0xc6c113822d062e 0xa9c36a8811039a 0x213606282ff0602)) (q (w 0x8cc4b3c36b0075 0x124418d850b045a 0x7345d38811092a 0x104442686d51353) (w 0x31417f8301054e 0x21364b28214818b 0x259619c89cd1091 0x16c42d683eb07a5))) (q (q (w 0x12e2e1804a87a7 0x265a504c0e716dd 0xbec3994997869a 0x14c42f94a4d8dfe) (w 0x187c0bb81c494ab 0xde4315862f0c2e 0x104c242804308c6 0x17bc0fd85b90b76)) (q (w 0xe641cd83210692 0x10e1d4860308f2 0x5de120823b08c1 0x11821bccb530e15) (w 0x1252231c239047e 0x18a4125461792b2 0x384430461f92f2 0x19447b462b81ba)))) (q (q (q (w 0x18be05e887280cb 0x15ca439c5c31561 0x14bc44745738b8e 0x294e2948a52911f) (w 0x2ada42bc85710e1 0xcac57b48718652 0x29d62948af294cf 0x2072547c5c71595)) (q (w 0x14a44524a9d8bf6 0x2ac62e28af4914b 0x962365c0110d95 0x17d441642598b8a) (w 0x2ade23d8b02905b 0x2a2255cc5311699 0x7243444acb81c2 0x27ee5f589fa95e7))) (q (q (w 0x104a509c5b91425 0xd9c45c441388ee 0x29ee23e8a7a9173 0x2d6a56cc33d15b1) (w 0x11e415a4af5860a 0x5b60b684a0856b 0x1f72250c6030c39 0x24407461d895a)) (q (w 0x203e4638a4a8fbb 0x2c3235bc4770d6d 0x171c1474a4b8a4e 0x29f62e18a7c851f) (w 0x228a57bc2fb1709 0x6045eb48a38956 0x28862cb8a20960f 0x262202dc18300b5))))) (q (q (q (q (w 0x17d44da49898006 0x29ce2fa8a72936b 0x271a53fc60314fd 0x17ec2e649c78b86) (w 0x1b3e29386ce961b 0x115240ec5f71039 0x11d4244447b88f6 0x2c5e2fc8b16963b)) (q (w 0x17ca5a0c2fd03f5 0x11fc1fb4b498a56 0x1b9e17d86e69697 0x14d25a6c2fd1009) (w 0x162c5ae45358bd2 0x10e28f80428bd3 0x242a17cc2f913c9 0x11d4243490b8a52))) (q (q (w 0x13fc02b837a93cb 0x6343654b5389fa 0x104e2fc84128d97 0x128223bc4771115) (w 0x14b453e44a188f2 0x29f60c48b609117 0x2c1a57bc60515ed 0x1402d4b078a4e)) (q (w 0x26d62db89b480b7 0x271a53fc47914fd 0x17e415449c78a5a 0x20de29688368553) (w 0x14d25a6c6051699 0x181c17c45358baa 0x242e303890a85f3 0x15925adc7231761)))) (q (q (q (w 0x2aca5aec9d90b06 0xb7c5864ab38046 0x8b45054b5f8e5a 0x1a2c0e6831b062e) (w 0x122c0af81590cd6 0x204406285ed0bb2 0x1b5404286470112 0x282e17f82a70602)) (q (w 0x8540e6802901d5 0xc6c0f7852f0636 0x2d860a6814b016a 0x5641544b7f9022) (w 0xc5c59e868b0e22 0x8cc32385ed039a 0xbfc18086d5045a 0x1c2c59082a71022))) (q (q (w 0x17b411982350c8e 0xc0436a8811018a 0x83a590c2ff054e 0x2c845b04b859736) (w 0xa9c18086d51022 0xbfc3818a0b05fe 0x32408a82569417 0xc2064c00b05d6)) (q (w 0x1be4048808f005e 0x98410c87050d56 0x32434581510156 0x191c113822d13f6) (w 0x1b5415388110466 0x264c03982ff0602 0x1bfc217853a805f 0x1c3444587088063))))))) (q (q (q (q (q (q (w 0xfec55b837b069a 0x3a45f286ff12fa 0x290c08b8701062e 0x3142f685e705d6) (w 0x8b44fd82350e0e 0xbfc18086d5044e 0x20440a680d30296 0x2e4c0914257854e)) (q (w 0x52c18b81ef0a77 0x2f4412b8811029a 0xbfc18086d5054e 0x14ee1fa853a9643) (w 0x17cc2e18b1b0e19 0x1c3c380845f0a5e 0x1a2c590871105a6 0x19ac0178bd104ae))) (q (q (w 0xa9c18086d51416 0x14ec0184b1b85fe 0x5340a582571636 0x1b54408802f17a2) (w 0x19ac1538a0b0602 0xbe17f86fd05fe 0x117c37e8a8708a5 0x1c0408783cb07a2)) (q (w 0x3741fc83fb171e 0x1a2c082871101a6 0xec17582730dfe 0x2e9c18b84310882) (w 0x27ec01781cd1352 0x17841198227045a 0x204406285ed0bce 0x1c1435583010daa)))) (q (q (q (w 0xbe1538a0b05fe 0x2ea4018c3cb1341 0x3142f380d307f2 0xd3c1a487050d56) (w 0xe6c1cc8bd10156 0x1bf42f585ed00e6 0xc6c0f786ff16fe 0x1b541538811005e)) (q (w 0x1b72062c2ff0602 0x1c044d0803108ba 0x3140a481150d16 0xe641a4834f0156) (w 0x1bf45e886ff0736 0xc6c5bf81ef00e6 0x20442f685eb005e 0x1c1435583010daa))) (q (q (w 0xd62017c2ff054e 0xc63f5849d13fa 0x53c062c00311c9 0x8cc11a8b5684af) (w 0x204437e8b7f0693 0xbfc15383010daa 0x6e44b1434f805e 0x260c29585490a96)) (q (w 0xeb4385831b0632 0x1bf404283490c8e 0x1c1c017839f069e 0xc0415388110daa) (w 0xeac331402f85fe 0xeac34942ff8efe 0x256c24a43018c82 0xd3e16e882c8693))))) (q (q (q (q (w 0xf2e2f685d90909 0x2d4a1e8c37f06f5 0x11762548341095a 0x14ee25584ad0a8d) (w 0x1f122f0c34d1695 0x15b2472c77f069a 0x5543474963817a 0x27f60298a809353)) (q (w 0x13b62658abd09d9 0x282e3e284d70fa1 0x532543c0871745 0xf0c2474b1b810a) (w 0x2c8619d833f07c6 0x13fc27e805703a9 0x15c0ee81d49697 0x16b202bc89910e6))) (q (q (w 0x115c4164b5789b6 0x195c1d6877096c3 0x11ee1e7847a96ff 0x145a5c7c0cd0281) (w 0x2dba5cdc4ff0706 0x248c0068baf8022 0x2ec6113822d031a 0x1c00680110c61)) (q (w 0x2f0c2694bb98f76 0x2f3e57885ac9787 0x2f4e3c685710f21 0x22525ebc1c9176d) (w 0xdc401e489585a6 0xb8c17086b097b3 0x2d42e382cc97b7 0x2f8e22f882c97c3)))) (q (q (q (w 0x1ef25f3c46912b1 0x2fae3dd87b70ae2 0x18c4427857103e1 0x2fac003800d0022) (w 0x34008817497d7 0x5ba5f6c4a9000e 0xf942c04bef8022 0x1f2c2b887c697ef)) (q (w 0x1a8422f879c97f7 0x2ffe2b8870e97fb 0x22ba600c0d9156d 0x14bc25a4c0387de) (w 0xa3a602c5c7039e 0xa3e1968329066a 0x49c06080c300b1 0x119425040598252))) (q (q (w 0x140c57185048183 0x49e2e384fe8187 0x16c2094c41b156d 0x141a571c36906ce) (w 0x7a427f4c078a5e 0x8b455c4c099736 0x16b458885b09817 0x142a588c29b09c6)) (q (w 0x303618d84910366 0x28a2607c1cf1815 0xa545f64a298be2 0x19b2376c5ad0dda) (w 0x20b2608c02f0066 0x10bc24a4c1385a6 0xfd40748b7c982b 0x306628e8672982f)))))) (q (q (q (q (q (w 0x19ec00680110ccd 0x5c260dc67b000e 0x1aea60ec011000e 0x1dd4008800d000e) (w 0x1ddc0ca86fc983f 0xac601782b09843 0x2552363c6c703b5 0xc0c37a4c2381b2)) (q (w 0x16fc4704c25805e 0x309e120856a91c3 0x136c614c5291551 0x244b0802a9857) (w 0x258603c877a8057 0x12e2616c5950f81 0x9f225cc1950b2a 0x1b12617c2550b22))) (q (q (w 0x30c60068011000e 0x30ce0ac81550c7d 0x50409e804700dd 0xbc2c88924986b) (w 0x24960178924986f 0x5261cc02f03f5 0x1e946184c3b801a 0x4400386209863)) (q (w 0x249261ec7b1001a 0x440f84c3f832a 0x1c3c0ca87c283e3 0x23ee01788fa9883) (w 0xc22621c02f055d 0x15bc4c74c45843e 0x12de2ce863d096e 0x182a40fc3eb103d)))) (q (q (q (w 0x8c0a4498f832a 0x37c0728170988f 0x25ae1e7896a81bf 0x1e32624c02f0bdd) (w 0x16c2625c5910b2e 0x313622185af1146 0x2661b580990075 0x5340a480b3020e)) (q (w 0x12ac2d54c4f81ba 0x1f5439e4c51895e 0x23fc18447d5928a 0x6c412449458c76) (w 0x314e11983188493 0xcb41958337101d 0xbc019871898ab 0x316603285f298af))) (q (q (w 0x270a62dc3eb0891 0x8e418c49c3810a 0xd34290839a98bb 0x318608b883c98bf) (w 0x31840a54c63974e 0x806100814898c3 0x23dc47d4c658232 0x31a622c878098cf)) (q (w 0x20f2635c0850105 0x45443d411b8236 0x1e345e988ea98db 0x1e22475c7910b76) (w 0x31be2ca8c4b093a 0x1e02638c0850295 0x7441094c738b72 0x2e465c88bc298eb))))) (q (q (q (q (w 0x319263bc117130d 0x110c2d74c7985ca 0x31f6017830a98f7 0x152263fc2d70bf6) (w 0x16ec6244c81877a 0x18a2642c5fb1907 0x1254643c49108ce 0x322e53289cd1913)) (q (w 0xbc157810f1075 0x31b434a42af8b76 0x20f40ae81570cea 0x21404480870ca6) (w 0x323629785f29077 0xf6e2b689d907b5 0x17ba4ecc0dd1609 0x43c6214b0590b6))) (q (q (w 0x32461448c7e991f 0x55c33a8c630d29 0x5340a580b502ba 0x170c6464c639076) (w 0x1e2429082ae9927 0x1e2c28e82ae992b 0x1e0422c8c951216 0x1e0c47b82d7005e)) (q (w 0x23dc2f7874b189a 0x21941438675189a 0xbc3a58c7f0506 0x312c39985fb0b76) (w 0xabe37f878d04aa 0xabc41d84a50295 0xb5c649878d04aa 0x16ec37f802f0e66)))) (q (q (q (w 0xbb435f42af8e36 0xbb414c86be894b 0x20ee54683190636 0x1e2a64ac18f0421) (w 0x15ac2524c9791f6 0x84a64cc3191306 0x12924d3c02f134e 0x77c64a44a585d6)) (q (w 0xc6c14188ef04f6 0x6f41584c958632 0x32762e18a549937 0x52c4c98ba10245) (w 0x15ec14a85ae9743 0x8162fb8204993f 0x8d43c5851d0ed9 0x34c4aa4ca1855e))) (q (q (w 0xa545804955831e 0x1e2c42d88fa9947 0x324c62582af046a 0x3286650871b0dfe) (w 0x2032652c1c90d7d 0x329415281ed0dae 0x32963c585190d7e 0x1464017883b1929)) (q (w 0x1c6c3c682550bc6 0x329e1af83589077 0x29d42a584f3099a 0x32940d5887f0372) (w 0x1db4462851d0f16 0xb4c4d385190112 0xc6418d89831076 0x225c2e1878d04aa)))))))) (q (q (q (q (q (q (q (w 0x1c6c2dd86ff0a32 0x2c1241dcca1055e 0xa6c3c788170bea 0xc6c2dd802f094a) (w 0x17dc3fb48c58632 0x14ac298878b0f12 0x1bfc01785f300ca 0x20ec157871b0b76)) (q (w 0x9544628c9480cb 0x17c42e1878d1896 0xbc650883b00ca 0x196157871b0dfe) (w 0x152a157c6290929 0x2eda41dc37106d6 0xc3a462c1bd031e 0x2a9456749a78c0a))) (q (q (w 0x238601788e0960b 0x1244249843b0c51 0x328612a8c42992b 0x2722032c0650f21) (w 0xa5418b4ca58a56 0x2a72655c6bf1953 0xbc4a74cad843e 0x1db24a7c2d70bf6)) (q (w 0x32c63708caf8a4a 0x23dc642cc850f21 0x19439988171962 0xed45294cb38e36) (w 0x16ec2e64cb58a22 0x15bc63482d70bf6 0x32146258c6f0096 0x32cc37f87911962)))) (q (q (q (w 0x19438d88f70f06 0x2e7c24a4c698e66 0x194c29383bd13c6 0x86410f821d0f16) (w 0x25cfc74b0f0e 0x64c05686330382 0x24bc470849b055a 0x1e344758255124a)) (q (w 0x16ec01786bd0e92 0x2e7c31d40018f22 0x1e443998c690dc2 0x2b6432871b00ca) (w 0x1524468838d0689 0xa1c626867490cb 0x1532468c63b0506 0x110c1c6838f168e))) (q (q (w 0xef424a849312b6 0x87c10e878b0ca6 0x23443a587870432 0x1d2c3998c69015a) (w 0x1e4403286e10dfe 0x170c59640ad8e36 0x7dc2f1892491a3 0x24be01782ac83ef)) (q (w 0x94a596c5bb0561 0x6fc0e081930322 0x31a616e88e0973f 0x1e2c3c485c31405) (w 0x1212637c51f0a46 0x31bc2f744218842 0x1e0c2fc88f70b76 0x1c6c03286e1005e))))) (q (q (q (q (w 0xa0c4924c858f22 0x32bc2f74925862e 0x194370802f102e 0x17e447b871b0b76) (w 0x32aa659c7910f06 0x3264120823b094a 0x165451b8788894b 0x321664286ff1933)) (q (w 0x12943c5851f11f5 0x238447b8c4b134a 0x147c63349a58f1a 0xb7434a84a50f16) (w 0x32cc6428c4b134a 0x19437086ff0e36 0x9fa4d2c0ad0f22 0x1cc06981fd143e))) (q (q (w 0x316250fc14b0292 0x316464b4c678b86 0x1e4463785c313c2 0x1254234895a98df) (w 0x32646374c858926 0x1c6c03286e10dfe 0x43c50f4c6f815a 0x148c0178a1f9886)) (q (w 0x9546258c97832a 0x287a64cc6ff0f1a 0x312c2dd802f195e 0x287e3c8878d04aa) (w 0x6fc14280af02d9 0x447585590382 0x16ec0178c43055a 0x1e443c682551896)))) (q (q (q (w 0x287c0c8819317a6 0x1e4437f85bb1932 0xb4c49240018f1e 0x23aa057c78d1896) (w 0x183c3198c4b0936 0x276c61f80af0322 0x416982db05b2 0x1e4435e87850f1e)) (q (w 0x637f878d1896 0x312c3c885bb192d 0x31bc37f878d04aa 0x194056871b0dc2) (w 0x32c442d8c48815f 0x1e442dd8c6f1896 0xa1603286ff0e36 0x22845258ad50921))) (q (q (w 0x2bc14285f70f16 0x43c8874b0f0e 0x269438d86e118de 0x295a057c065015a) (w 0x1a54252878b10b6 0x465880af05ba 0x16ec0568c6f1896 0x1bfc38d802f0f22)) (q (w 0x1ab2000c0650dc2 0x972032c529137a 0x149c2a440ad817e 0x2fe1de8492815f) (w 0x310a142c3e910c9 0xa7463d42ad85a6 0xb6e16988e085b3 0x140a24dc49d1785)))))) (q (q (q (q (q (w 0x2aea252c1dd03d2 0x14562a4854b0a2a 0x1afa1dac3b50775 0x2a421ddc243047a) (w 0x16143c64549805e 0x18ce028837a8c1f 0x2994642895b190d 0xecc4ad84908d5b)) (q (w 0x25e464248658926 0xee441848a188ce 0x24960ab869491d7 0x1a921e9c3d30a8d) (w 0x1d0a4d2c6a10ae2 0x16dc3ce49bd9582 0x16242c787cc943f 0x2aee32187009523))) (q (q (w 0xff2560c21d1241 0x2aea5e9c31f0646 0x16e42e64c3f8822 0x16e450f4c6f88b2) (w 0x1f8e1a687e2943f 0x12a63dc56f1619 0x1b5a64bc55f0ac2 0x1e8264cc1ed03ca)) (q (w 0x1cd2655c7cf0b7a 0x14943b84caf8b72 0xdc61b8803a9963 0x1fc432883a90cb9) (w 0x32ae50f8caa8fe3 0x32ce29285230eed 0x1dd451d85210f61 0x12a419e84ab0eae)))) (q (q (q (w 0x32e620b879e996f 0x1c2265dc5f70f51 0x1dba65ec5970b26 0x121c24584590756) (w 0x33061148212997f 0xa4648882910cd5 0x251e48889470cdd 0x30760c6800d1839)) (q (w 0x201248fc523123d 0x231c3db4cc38512 0x7c63db81f0998b 0x1de2663c7f10915) (w 0x191a664c5250a3e 0x192a665c6610512 0x2c72666c73100f2 0x116432a4b1d88b2))) (q (q (w 0xe1c1e04ccf8cc6 0x1a7c16f87ca99a3 0x33561ad840a99a7 0x21ba5c3c34d170d) (w 0x1e82437c5e30bba 0x136c2d84cd78b76 0x2d060de8b4099b3 0x336e19683270991)) (q (w 0x190a08dc11d0235 0x20146694cdd882e 0x4461d48058616 0x16ec3934c3b800e) (w 0x170466b4cdf8f96 0x2419381ae99af 0x104455b4ce1865a 0x330e3008cc299c7))))) (q (q (q (q (w 0x1902672c0e10d75 0x1e3a673c15b02c6 0x1082307ca910c1e 0xf3422843a38746) (w 0xfc408343cd88a6 0x165c3f1442187d2 0x1f2c2dc879a88a7 0x2a4604081448fc7)) (q (w 0x1f6c09d4ce981c2 0x33b613a85ae99d7 0x33be23082891771 0x32f43c485950dfd) (w 0x33c622d84a0997b 0x3400380110c59 0x277608b89dc99e7 0x3400380110c4d))) (q (q (w 0x33de0ad869299eb 0x1d0a2adc2550ab5 0x224c2f74caf995e 0x33e62bd85ac9127) (w 0x151a67dcab70e69 0x77460e4cfd83da 0x442c8862499ff 0x34062308007001a)) (q (w 0x340e2c8858d0e11 0x30b66818c2d0e19 0x2ee2682c8190bdd 0xa4c14c8b590b16) (w 0x342636583da9a0f 0x342e30185f90f95 0x34360c181870495 0x1b1a5c0cb810e4d)))) (q (q (q (w 0x212a687c033184a 0x16ec369484b99ae 0x16ec3e74cd796b6 0x16dc3944d118b7e) (w 0x1952688cd110e5a 0x16e43cc4d138b72 0x344e68986629a2b 0x1c42639cc730f21)) (q (w 0xb8c62e4d179456 0x19fc0b0873c9a33 0x16f42e087289a37 0x19dc2e0866c9a3b) (w 0x19ac2ca867c9a3f 0x19dc2de86809a43 0x1c042e086f49a47 0x445f68d089a4b))) (q (q (w 0x28fe0088a3e9a13 0x1efa67ac7b319e9 0x108c3be4d27869a 0x1e5c51f4d298ce6) (w 0x34ae211872a947f 0xeac33084230c7d 0x34b624384891a52 0x34be33a815f0ca5)) (q (w 0x190261dc6591875 0x30ce619866502be 0x34c660d815519e5 0x34ce34284230fa1) (w 0x1a8a695cd2b0cd9 0x116417f4d3588ca 0x34ca69bc48b090e 0x1e42699cd2d08b2))))))) (q (q (q (q (q (q (w 0x33d269cc6850832 0x1f4269dc239048a 0x34cc69b4d359a6a 0x34de11f856a9a67) (w 0x122469483a90fc9 0x19523f2c481090e 0x264469ec76f00f2 0x2646664879b0caa)) (q (w 0x19cc69fc1550d25 0x19dc22c86849a83 0x1a7a6a1cccf02be 0x1a6a6a2c67f02aa) (w 0x34c66988c1b02aa 0x4e409f83f1019d 0xbb41758a3e9a8f 0x352e2968a789a93))) (q (q (w 0x32fa6a6c4590941 0x34cc66787a117ba 0x161c3954bdd9a5a 0x161c3e04cbf8e4a) (w 0x16343e64d2d8b0a 0x1dec1d5865e9a67 0x34b469987c29a9f 0x132625584c89a5b)) (q (w 0x2fba699c5850f91 0x2fbe006818d000e 0x17bc0fe84b30735 0x33ca259c2210a46) (w 0x11941804cf38d36 0x106438d430185fe 0x106434a4d518cda 0x24b40ea4d538cca)))) (q (q (q (w 0x24b603e8aee83ab 0x2bbe3468be30e39 0x121c6a28a7f1a81 0xbb451883189a8b) (w 0x8ec67e83189463 0x2941b5803c99fb 0xf2436e4d558142 0x356617688a69aaf)) (q (w 0x1df26adc1170291 0x197a6aec66100f2 0x149c53c496192c2 0x2f660dd8bd89abf) (w 0x1f5204cc01b0131 0x38c60b47d583e6 0x234629688d0982f 0x341a65bc519196d))) (q (q (w 0x8fc69d4d07853a 0xace01782b29a77 0x270a509c02f1425 0x11fc62f49c38a56) (w 0x1b3e1a086ce88ff 0x2f82018c52d0061 0x61c0644be1816e 0x259619989648193)) (q (w 0x3032588c1831621 0x11d41024c0d8532 0x1f8617e87e0840b 0x114a1d1c5ff0745) (w 0x14ec46644538a42 0x2b9e19e8ae6919b 0x182a590c3e11641 0x16f44b5460b8b16))))) (q (q (q (q (w 0x2516017894492d7 0x2e7a627c005189d 0xbf45604b9f82d6 0x247e181891e9583) (w 0x330a5c3c521170d 0x16f42ad4c5f8606 0x69e2e381a68ab7 0xc22661c5ff0b3d)) (q (w 0x17d42ce4d6185fa 0xbee17d89209ac7 0x14520b5c16b04a5 0x11d458142538312) (w 0xf4e29d83d288eb 0x1621e6c5bd0799 0x16dc52b405982a2 0x88e30282228a2b))) (q (q (w 0x248624e85c30ac5 0x1b3a52bc5ed1a1d 0xcf44b246cf866a 0x2c0e0178c2e92cb) (w 0x31ba1d1c4790745 0xd9c57344798bf2 0x25ae2cb896a95cf 0x2e1a560c6011581)) (q (w 0x165c2ad4b878b26 0x14d62ee85348ab7 0xa1217dc60105f5 0x14a417c42858a76) (w 0xf3623e83cc85f3 0xf1a617c3ab08fd 0x26744b743c78676 0x343e049831898df)))) (q (q (q (w 0x2d96559802716c9 0x19b20f1c1e31839 0x11fa6b2c64902be 0x16fc3244d6780f2) (w 0x19242e086549ad3 0x35b663b86c49ad7 0x35be24a89e30891 0x1e826b8c97d0786)) (q (w 0x52a6b9c6850252 0xb745f14d758246 0x35ce6b987d09aef 0x1a326bcc1130d49) (w 0x22a6bdc71d08be 0x4740b94d7d809a 0x17c44cc82cb16a2 0xb8c1708bb8823b))) (q (q (w 0xb8c17081f09333 0x36064e684949aff 0x360e248843b159d 0xfec55b834d0f31) (w 0x5346be81489b0b 0x361e1d6847e9afb 0x2f4c3a44d8980f2 0x362e6c4877e97a7)) (q (w 0x250624a894113a1 0x2f0a5cdc1ed1735 0x44c3cc4bc382de 0x105c38f4d8d8d3a) (w 0x14843bc471b8e36 0x17bc3ecc7d90f7e 0x73c14784b49b1f 0x1a12147c52f0b8e)))))) (q (q (q (q (q (w 0x14843b84d918ae2 0x14843bf4d938f4e 0x20ee41d803a9b2b 0x173c2e5845f1349) (w 0x4324d2c5cb17e2 0x32324b3c49512ce 0xbb44314bf18b6a 0x365e2978a7890c7)) (q (w 0x1b725b0c2dd16c1 0x1ae2535cc4314d6 0xecc444862912b2 0x36666bb8a3e8d73) (w 0x1f12198c3310689 0x16fc3934d959b2a 0x1c6e38d872a9b37 0x31d26cec22d0635))) (q (q (w 0x7846aa407f80fe 0xea423f41e18426 0x367e0af864a98eb 0x36865da816316f5) (w 0x19b26d1c2d708f1 0x18b26d2c71302c2 0x4846d3c11f0232 0x48408f86269b53)) (q (w 0x367e6cf866e9b57 0x36b642885c10d85 0x36be38985c10e69 0x241e08489070209) (w 0x1fa656ccad0fa1 0x17043cf407f8a5e 0x207c2b44db18e56 0x47c0908630903f)))) (q (q (q (w 0x5fc0b98b5c9b67 0x190c3964db582ea 0x29f62898a7c9b6f 0x1c621b2c36506b5) (w 0x1cc26dcc7250a42 0x11945864bcb9796 0x258e05d89629b77 0x36f60b181610c7d)) (q (w 0x2efc090815b1b4d 0x36fe4d6846a9b4f 0x339c34781590c95 0x370e2a089829b83) (w 0x2d926e2c2d70561 0x11f43bc4b65800a 0x11f432a4dc78f36 0x24fc23e8b9c9b93))) (q (q (w 0x1a326e5c59f173b 0x18b25afc5df16be 0x22d45864dcd82ae 0x15e45164b5f96be) (w 0x374624a88f69b9f 0x2d7a6e9c42f18a1 0xc9c2024b5f8bbe 0x2b9c1e14dd58656)) (q (w 0x22be1f288ae9baf 0x15126ecc49311ed 0x1c726edc4ab095a 0x1dfa6eec71908fa) (w 0x2bf26efc7a108fa 0x372432844c98992 0x1a4c23e869695fb 0x2c365ce8b0c9b93))))) (q (q (q (q (w 0x1c2c388881d0de9 0x1eec3b38344903b 0x37526f0c42f085a 0x299c53b4de3885e) (w 0x203e2e189ad101e 0x25da601cc0312dd 0x25de004800f0026 0x2a226f2c1570c7d)) (q (w 0x4545314a8981d2 0x17942eb8dca9bcf 0x54c46e4de98822 0x170c6e54deb8bda) (w 0x10442f285d718b2 0x10c44c68969051a 0x37226e5c98b11ee 0x252c4ac84691bd6))) (q (q (w 0x25ec4bb8ddf1b96 0x10c44c68969051a 0x37446ec898b11ee 0x37460718b1a9b97) (w 0x216a6ecc41b0ce5 0x5743204dcb9b96 0x39c5754deb82a6 0x37966f2866495d7)) (q (w 0x13b26dacaeb1b69 0x1e72276c16f02f6 0x5223ec77b08fa 0x6ac18d4ded82ba) (w 0x31ee63d85aa9bdf 0x62c0c282a1119d 0x2b4e26d8ad29be3 0x372c24a842f10b5)))) (q (q (q (w 0xa9418d4dcb91ee 0x124447b4df39306 0x1f9a5f9cbf31beb 0x29123f3c98b051a) (w 0x291e2178a4707aa 0x12426fbc42f0921 0x3ac0a64df99672 0x237c4774dfb9326)) (q (w 0xd1246fc31b0632 0x2c0a6fec7b30ebe 0x38061468dff81b2 0xcb4195801304d5) (w 0x380e49089f684d7 0xf8c1f78b5f173a 0x115c1db89791672 0x377c6e588f7091a))) (q (q (w 0x2d7e4bb897b10b6 0x11cc1f183ef1c05 0xe1c47b848d09de 0x380e42d89771b96) (w 0xee4702c7e715f9 0x372c47b8e031672 0x2c34703c97712f6 0x177c16b8b5f1b8e)) (q (w 0x2c366ee8ddf08ae 0x380c16e882d08f9 0x2d7e6ef84571b92 0x2d7c59c8c671171) (w 0x25a46ee8b0d1296 0x23dc42d897b12ee 0x31ea586c98d1b96 0x2ce44a5836905ae))))))))) (q (q (q (q (q (q (q (q (w 0x115c2ef8e0318ce 0x377c47b8dcb091a 0x232a2efc97712f6 0x228c1a28b8d07c6) (w 0x11f456a88b904aa 0x25dc4c58ddd0bbe 0x17942f6885b12f6 0x372c1c388f7091a)) (q (w 0x260c2b586b088fb 0x11f623e8b0c8bbf 0x262c4b4828d1749 0x319c4a58dc902a6) (w 0x18a470245ed9bbe 0x25ec6e588f7084e 0x216c633894b12ee 0x319c3f3894a9147))) (q (q (w 0x31dc6da47e792d2 0x228c3f38afd1512 0x170c2f688131b8e 0x25dc4bd885b11ee) (w 0x2e745f945ed92d2 0x175c4b4828d0bda 0x262c4c6847d0bca 0x11f447b885b1bee)) (q (w 0x26546f085aa88fb 0x12bc1a083430956 0x371a2f2c8f70b32 0x252c70389cf0a4e) (w 0x228c24845ed98ce 0x23dc4e785271b8e 0x228e09089868fcf 0x26344b485ed0fcd)))) (q (q (q (w 0xf8c4fb45ed88fa 0x22e42f983450a5a 0x12344bb897b10b6 0x171c6e5838711ee) (w 0x1f9c6f48df48fcf 0x26344c58969051a 0x35822f6c5ed08fa 0x380c08c820105a6)) (q (w 0x12444bb85c70bae 0x28cc2178287043e 0x263442d898b1b8e 0x171c62c894b13c2) (w 0x17b423e89cf0a5e 0x22bc52245d791ee 0x10bc57389e112de 0x17946e5885b12ee))) (q (q (w 0x17b42eb88f714a2 0x1b2223ec47d0b8e 0xd141bf838910e6 0x128c58f882507aa) (w 0x10c44bb897b1b96 0x175e42d80e311ee 0x10c42518b6511f1 0x5240a6804d0bae)) (q (w 0x11f447b885b01c6 0x42c13780d088fb 0x37ac6f245d7820e 0x17b645a83088bcb) (w 0x1b2633681530d19 0x1bda3f3c47d0bdd 0x17d43e5485b928e 0x35e43d048af8bfa))))) (q (q (q (q (w 0x9c011840c9197 0x17d42fb87c891ef 0x1bdc2ca873a91f3 0x224e23e8892928f) (w 0x1dc439881630ca1 0x19540b187349297 0x19dc0a9869692d3 0x23ee23e88fa92ef)) (q (w 0x25ee6908161128d 0x121a4c5cb730e69 0x3a45b4448788fa 0x265614685e8931b) (w 0x2ce24e7cd5713ed 0xbc50a4a339092 0x26b42394a4588fa 0x2bf64e3849d071a))) (q (q (w 0x2fe2586c5951489 0xcec2354a47948e 0x11f45e04b1f8672 0x19e40ae865696bf) (w 0x8644004b699b7a 0xe346df4801837a 0x29125b9c9c7093a 0x8f451f4b8d8b0e)) (q (w 0xe1c36842438486 0x1cc4290873a8da3 0x1dbc2908798973b 0x2cf420e8646974b) (w 0xe1c1c68a269783 0x1eb45c687a697e7 0x2c365868702971b 0x309c6ac8ca31861)))) (q (q (q (w 0x1405b8cd498b3 0x15342228b4698cf 0xe3c1c68387048a 0x31ee2ca8700968f) (w 0x159c2d78c671045 0xcc2411c3e307de 0x27d44454331918e 0x1252445c47d0742)) (q (w 0x11f462449f58772 0x319e3ec8a449893 0x33560c584a916b9 0x363a12ec3d904b9) (w 0xa9c425802f146e 0x355e23e8a4911f2 0x355a6bcc221123d 0x1026abca371032))) (q (q (w 0x5e43cc861b0696 0x14242868575138e 0x173c2e6832f074a 0xbc22b8acd0446) (w 0x147436087950e9a 0x212c23e82d70ede 0x1e7c3cd88f9054e 0x31443ff85aa8083)) (q (w 0x2ce2111c46708d2 0x2a8457e8b73095a 0xcbe6ab85c3138e 0xd2e51689f31909) (w 0xe96524832f18cd 0x14362bd88351a8d 0x13841a9855d15bd 0x11a41118b390662)))))) (q (q (q (q (q (w 0x170c52a8afd08ce 0x1bf22bacd5718a2 0xd2a30dc7770b2a 0xdd463746c1933a) (w 0x2924153884b08ae 0x1b046ab8c51065e 0x3144524884b08ae 0x1b06153832f1aae)) (q (w 0x1b043cac2d7128d 0x752360c32f074a 0x29dc297850d03be 0x115c4ce450d8aba) (w 0x2924153884b12de 0xf8c23583411aae 0xcbc3608b1f13ee 0xe9619783a50f2a))) (q (q (w 0x1cf2360cc5112dd 0xe943cac5f70bf6 0x12f42d543a59492 0x133a25ec3ef135a) (w 0x13841a98ae30aba 0x11cc1a283310446 0x12f66288a55097a 0x170c1ba882317f1)) (q (w 0x22c024850c8fff 0xdcc0a5852f0a0a 0x115c228844f021e 0x15741e485f3054e) (w 0x209420280e908fa 0x2ce41a5862906be 0x216425e87ff08ce 0xa9c42588f3092a)))) (q (q (q (w 0x17cc5758c511492 0x1262e18d57074a 0x1144087850d0a09 0x15741e482a708ae) (w 0x299c1c6838f08fa 0x1b0441189f708d6 0x1242378b1f146e 0xa9c42585c315d6)) (q (w 0x1266ab8c511492 0xe962d584bf0ac5 0x16ac1ba83691909 0x1c2a25ecc51145a) (w 0x15aa286c7bf0b2a 0x191a2b1c29b12e2 0xe9420247ff8b2a 0x1b021d2c3e307de))) (q (q (w 0x115c1ba896f933a 0x1e6c2fb82a71096 0xcbc39a82d71492 0x25124b8cd570092) (w 0x2b8c32a8283044a 0x119c59c84950c52 0x1e6c3cb8d5712e2 0x12439a82d71492)) (q (w 0x25c458f896e92e3 0x115c39a82d7065e 0x17dc6ab82a71096 0x25be52480490f36) (w 0x212c22b89190d2d 0x14bc3634971854e 0x142413f8b53032a 0x1c042ae85950b92))))) (q (q (q (q (w 0x2b8c20280d30506 0x2ce424a835f104a 0x12f42b7897108d2 0x170c22b85750f32) (w 0x1e5c153884b005e 0x2924024879b0bee 0x14122bac47d1aae 0x352451f831903ba)) (q (w 0x11bc4fb855d0ac6 0x2924360857b0092 0x208c2358381071a 0x355c4b78b1f065e) (w 0x1262ba85c3054e 0x222a2bac5c315f9 0x14c431b45c98f7a 0x1574267c5b1099e))) (q (q (w 0xd4c2e4822309c2 0x119c2348b390662 0x212c2e184570aea 0x1243d087bd054e) (w 0x17262e18b731492 0x115c1ba89cf0d49 0x1f4231bc47d0f42 0x1cc6bc4823915e)) (q (w 0x45c30c8ba30d8e 0x1f2c0748711109e 0x18a433188250f8a 0xd7c20283d908ce) (w 0x11f43de8b39092a 0x12452482a70c6e 0x65442346378b92 0x23dc41f80d3122e)))) (q (q (q (w 0x43c0a5814900e6 0x115c388859508a2 0xf6423e87c5005e 0x18dc58f89f70792) (w 0x1e84153884b0b92 0x1dfc52487cb0a3a 0x11f424440498092 0x231c12e8cd48913)) (q (w 0x255c3ec425d8316 0xbc68245c98a32 0x23e231bc47d0b92 0x15d41c68637144e) (w 0x10b412e8be712b2 0x212c2e1848d085e 0x291212ec049054e 0x1f6441485759032))) (q (q (w 0xe341c38341144e 0x1cd451380408c6f 0xe1c1a08b1f0c6e 0x1241f4846b071a) (w 0x19ca020c32f04ba 0x11f43b887311436 0x87c57a89448c6f 0x27843d48c8d0d8e)) (q (w 0x11f4153873705ae 0x211e2938284907f 0x278468d897b14fd 0x10440178457090e) (w 0x10dc31b883f086e 0x115c42584111052 0x12412e832f0082 0x15aa020c5c3054e))))))) (q (q (q (q (q (q (w 0xe4054432f845a 0x34dc4e846378dbe 0x29fc24287f11a76 0x2844286483f88fa) (w 0x2e32445c47d0bf2 0x231e17987931b26 0x15d43b78a7f0f35 0x206446385c9144e)) (q (w 0xa9c425802f05e6 0x17dc58687928aeb 0x247a2e4cc590f52 0x364c2e448c780f2) (w 0xe345b985750f4e 0x2c7c2358341070e 0x1241f4825d08de 0x29122e4c0410b86))) (q (q (w 0x30f24a2c5f90c36 0x196c6518d3714ba 0x2514445883e92df 0x328c21b8411005e) (w 0x20fa445c5f90fb2 0x1dbc3cc87010b2a 0xbc6518a491116 0xe3c2fc84370822)) (q (w 0x2dcc2ba85c91096 0x11ac1a08387071a 0xfa412e846f163e 0x10422b85c30092) (w 0xa646ce4041854e 0x2a344318bed04bb 0x172613283168aeb 0x1f2a445cc7b0f31)))) (q (q (q (w 0x2fcc3e288af0fea 0x2f9c4ac87d115fa 0xbc2e1842f085a 0x1ef402482a71096) (w 0x1f2a3fac47d0082 0x1f142c38a7f144e 0xbc2e187d116e6 0x1f6c3bf82a71096)) (q (w 0xe343de8b1f0f5e 0x10402483e908d6 0x286c34249458fea 0x1d0c4148945086e) (w 0x1043d7841108ae 0x25c623e80490fea 0x292441f85950e21 0x115c3bf87af1946))) (q (q (w 0x1ef43ed8411005e 0x6f461c483f871e 0x140c10c889f00f2 0x2d1c29388470cc6) (w 0x1f6c41f8d0b0c06 0xe343de88710f5e 0x2dcc3e2877f0a42 0x11ac4b88945086e)) (q (w 0x1043fa846f163e 0x170c425804907d2 0x25e424a4041854e 0x114623e84508093) (w 0x2aa21aac3550fb9 0x1f7625481850956 0x1f923fac07d0145 0xb5463e47e588fa))))) (q (q (q (q (w 0x11b619c846c907f 0x1cda4a2c1570ca9 0x1c0a4b8cb691b3e 0xa40d7499d8b2a) (w 0x12741a98abd081a 0x33dc39849cf8a5a 0x1a4c53f869e93a3 0x17040898a6a93e7)) (q (w 0x378c2354a1188fa 0x286e19a833718aa 0x170c153826b0081 0x1f4430087428083) (w 0x228c31f489b9136 0x289e0a981570cce 0x18b409089871bd5 0x1792513ca270cca))) (q (q (w 0x289c074814d0102 0x256456d4a279616 0x170c293845d17e6 0x1fbe1f187ee88bb) (w 0x1532516c2fd166d 0x208a36fc6df144a 0x28743f9482391f2 0x1c9c37a847d191a)) (q (w 0x208c40c884b0e4a 0x1f6423e8d0491f3 0x1c42512c8230066 0x1f4450586850b42) (w 0x10c451285b90fc6 0x208c40c8bf90822 0x1fbc020845d11f2 0xdd423785c315fa)))) (q (q (q (w 0x208c40c8d8e91f3 0x168433b4a2588fa 0x135c5fc84110862 0x1e7c3cc879b0e02) (w 0x1fbc411881911f2 0xdd42e18afd08ba 0x17ec39a445d88de 0x10bc52345a18f42)) (q (w 0x23e622e846f06ea 0x10bc62883a51b9d 0xdd42e188f917f2 0xe96237845d085e) (w 0x117632d81950c8d 0x2f7247cc6451589 0x6744f74a4788fa 0x2bd43f0865693df))) (q (q (w 0x113e23e844e94cf 0x1b9e37e86e70ce5 0x1252535c1191069 0x10bc0244a778862) (w 0x26764ce87a68093 0x133a55ec2911ac1 0x157459c84e106a6 0x10bc111833118a2)) (q (w 0x134a111c46708d2 0xcc62988357033a 0x1bf4339816115ed 0x133e3b887310ef2) (w 0x13862508a6b1315 0x1d0a469c11911a5 0x1c923cac79511fe 0x1bd43248b81118e)))))) (q (q (q (q (q (w 0x2ce44fa8849146e 0x1c6439183a517ce 0x23fe23e86c70082 0x2dcc65f8c250bdd) (w 0x324c363852511fe 0x1cb4425872b0bea 0x11f402085c30e32 0x86416984b48bdf)) (q (w 0xe0444744b58616 0xfa44fb488f871a 0x262e23588ff87c6 0x1f744078be7139d) (w 0x2894407c52d093a 0x324c0ff83a51492 0x12de14484b6944b 0x1c443e88a0b032a))) (q (q (w 0x16e43f187430f8a 0x170c0ff81db144a 0x203c40c87d91046 0x11f41d28c931492) (w 0xd5406f811c9417 0x6c415288250c3e 0x2a3c18b8495130a 0x282c17289f50632)) (q (w 0x17bc5f38b391402 0xe9423484671926 0xa0c4fc40df9492 0x93c25b827b0e72) (w 0x335426b81950606 0x1ec438386e90f76 0x1f6440c80df0f66 0x324c2f785c3101e)))) (q (q (q (w 0x37e5248823074a 0x2d7208ec8f711a5 0xb3416882e709ee 0x141408e8a16859b) (w 0x112c4fb82cd0ac2 0xe0408c8a6b0be6 0xe9447f846b071a 0x170c5b98b1f0bde)) (q (w 0xee464240df81be 0x87c48f80790c92 0x323436388490e4e 0x1c642178c510e26) (w 0x231a166c47d0dea 0x2d6c43186c71702 0x12f4571857b0536 0x27d40248c850c92))) (q (q (w 0x1c6439286f5059a 0x170c11184670082 0xe942178c511672 0x157c168404988fa) (w 0xd7c045840503a6 0x32144fa81490046 0x88c08c80830696 0x21242178c511672)) (q (w 0x10bc6288b390b86 0x37c0248c93074a 0x140c10c88028093 0xe041c685270da2) (w 0x1bd440887f68447 0x1044258db90e4a 0x12441485c316e6 0x4740b842cd88fa))))) (q (q (q (q (w 0xf642ae850503a6 0x1c2a08ec9f70d82 0x1f9a1a5c7bf032a 0x331c533435583fe) (w 0x3a40ba8c7716d2 0x104455885050292 0x20a225c47d0232 0x87c22581bd124e)) (q (w 0x14344a3847d03b6 0x47421b81ff06aa 0x7fc0ed8cb31052 0x1574360411d88fa) (w 0x200c282435593ee 0xd5610f8cb306aa 0xd52225c1610941 0x6542258685086e))) (q (q (w 0x1d0c3e287af0e22 0x4742dc87e30efe 0x37c1d284571492 0x7fc0ed8381071a) (w 0x23fc23582cd111e 0x12458f85c316e6 0x287440040df88fa 0x2d2436885030d8e)) (q (w 0x11f41c0838d0a4e 0x1c9c50e8a7e823b 0x1bd438f8595023a 0x1c644258db90e4a) (w 0x2dcc47f846b0082 0x170c6468049163e 0x342c65d87ae8093 0x37c63c8048823b)))) (q (q (q (w 0x1b02024c5c3074a 0x1e5c51940df87de 0x7fc4fa899083ff 0x273c3718799032a) (w 0xe945f38b391926 0x12438082c70f2e 0x1384111879a83ff 0x115c44786e3032a)) (q (w 0x1e644c585210e3a 0x7fc58f8b730f26 0x1dbc1d285c3058e 0x31e402487010082) (w 0x12438e83a50b86 0x1f545c540418082 0x12d418740498c96 0x88e4e8877083ff))) (q (q (w 0xb1e34f815b0f51 0x102166c9850ee5 0x1bc2020c5c31436 0xd5602089f711fe) (w 0x1f321d2c93f0ef9 0x1c3a25ac58b0b22 0x12de25a870d0b0a 0x12f659c8be71445)) (q (w 0x122a1fbc47d07ed 0x11f4242448b88fa 0xfee23e83fa890b 0xfe21fec47d07f9) (w 0x11f422a43f988fa 0xe6623e839888ab 0xe5a1cdc47d0735 0x11f41ce439788fa)))))))) (q (q (q (q (q (q (q (w 0x138623e89aa873b 0x26d2238c47d08e1 0x11f44f3455d88fa 0xbe623e82f88abf) (w 0x242a154c47d0551 0x11f42a4456188fa 0x76e23e81da8a93 0x1b1a2f7c47d0db9)) (q (w 0x11f450a46c788fa 0x145623e85148dbb 0x2712378c47d1905 0x11f44ea47f788fa) (w 0x1fce23e87f29003 0x12ca401c47d1139 0x11f46c244b388fa 0x223e23e89f0901f))) (q (q (w 0x2f4a44ec47d1a89 0x17e43e7447d88fa 0xb840ea86a691a7 0x294c0f885a9062e) (w 0x90411a823b0a8a 0x10fc1428871071a 0x1edc24a849312b6 0x1f3c2fd873f0ec6)) (q (w 0x356465181f08b53 0x2a944bc4871984e 0xedc3b187b71672 0x249e01281a09217) (w 0x32640ef8931176e 0x23bc2bf493f8302 0x251e3db8bdb03e2 0x251a4c2c4e71611)))) (q (q (q (w 0x1cfc4c2890b127e 0x25e421c87cf0bf6 0x242e3b187b70b52 0x12e22bfc2950afd) (w 0x12443f7878d069a 0x1bbc2a384d50e1a 0xedc3bd85d51216 0x7c464c87c103da)) (q (w 0x25e421c89850afe 0x1cfc3b187b70b52 0x7c411d87cf0bf6 0x25e421c89850afe) (w 0x1cfc3b187b70b52 0x7c225cc7cf0bf6 0x10e44c2857f114e 0x12e43b187b712f2))) (q (q (w 0x16a43e785fb0e7e 0x2c4c4c244b98a4e 0x16a60c184e70536 0x1cca3f7c5d307f1) (w 0xfe2453c7910bf6 0x17ec39d490b81b2 0x174c1fb493f8f8a 0x1ef42fd8738928f)) (q (w 0x1dac2fd872e8e73 0x26ae06c83fa9317 0x1e433149b58ba6 0x271666685fb0efe) (w 0x1cc2129c23b04a5 0x12e24e7c77f0bf6 0xd341fe44b99492 0x1a7416e872493a3))))) (q (q (q (q (w 0x279e1b9839893ab 0xfea4f8c34d1369 0x33f435849f5869a 0xe245ef895b0afe) (w 0x2c4436b8cdb0a96 0x1ac24fcc53b09b6 0x1b4a505c29b052a 0xa5450accf50bee)) (q (w 0x22e41e04a178536 0x8d44fc854b1042 0x208629485f309b6 0x328c2b789190d41) (w 0x1b5c11d8d010dda 0x176c2e987b709e2 0x1ca43e784db0b52 0x30b429485f30b8e))) (q (q (w 0x270c41046ed896a 0x30ac11a86d709ea 0x1bb429485f30b52 0x16a662584b5185a) (w 0xe6a376c02316c9 0x25c2224821868e 0x38c419810b152a 0x2fda04bc29d086e)) (q (w 0x246651e8cd904e2 0x18924fcc4590f39 0x5340a480bd009a 0x30b430980e30946) (w 0x286e25a8c4b086e 0x28763b187b70979 0x1892512c2710541 0x5340748a6781ce)))) (q (q (q (w 0x33c43504a8f9746 0x39c3128c770f3a 0x1fa2552c14d01d2 0x1eaa3f4c5e70ba6) (w 0x115c3ce845b1bee 0x282558c4b51896 0x1894030823900fa 0xf42bf80e71a02)) (q (w 0x288c1a283c30d72 0x23cc24a86130ac6 0x30b43b187b7085e 0x2b3625a8c4b1436) (w 0x1dec56684a10f55 0x2d7a558cab10a66 0x1e7456687ab08b2 0x2c446808a5d0cbe))) (q (q (w 0x30b42e987b70f9e 0x1a8465185330ef6 0x3552558c4b51562 0x1f44c38219008e) (w 0x39c2718625061e 0x125424886b915aa 0xa1c2f385d30f6e 0x286c3408ab10e7e)) (q (w 0x30b425a842f0c26 0x1fa432f4adb9896 0x1a04558873f15b6 0x2145524adb9436) (w 0x197c2f38af703b6 0x1cfc56d87ab0fd2 0x286c3408c4b1562 0x287424847e98ef6)))))) (q (q (q (q (q (w 0x54c3d586a1085e 0x14cc5664a1d82c2 0x1a043f48a1d0e7e 0x12d46258c2d1436) (w 0x34dc52e8d00954b 0x55432f86a11946 0x1cfc55287ab02be 0x12d43db87e9143a)) (q (w 0x312c50d8681185a 0x1e7422c85a88fd3 0x16a63f487c70f9e 0x116417c85c70e51) (w 0x30b425a87e90f8e 0x1a042d4873f02c2 0x17cc3ce87cf1436 0x1fa43e38c2d0a52))) (q (q (w 0x10bc56b88128b53 0x1fa43e385a90f56 0x1edc25a8c4b185a 0x2a743e744b58ec6) (w 0x1fa646e86a08b53 0x125250dcb650c49 0x14a44e54a1d850a 0x27e64fc87ce9397)) (q (w 0x2a9652981e91395 0x1c32558c5130dad 0x45431244b5896a 0x27745658acd8292) (w 0x20403e862495b7 0x2bd628f87e695bf 0x1a840b18adb0cbd 0x2bf60b0868102b6)))) (q (q (q (w 0x1f9a584c4b50fcd 0x2c4e3bd8b0d8a4a 0x3740708c770c49 0x1a04350865f15fa) (w 0x2bf60b0815b02c6 0x2cde2ff84170909 0x7c448f8b110f81 0x328c18b821903ca)) (q (w 0x2cdc3e6829d088a 0x38c386878d13f2 0x57c3778d4f0d02 0x2e8c32f8073010e) (w 0x27e657e873f18ee 0x2d1e07080dd0c49 0x1f1c25a8a7f0ef5 0x1ca40178d11083a))) (q (q (w 0x7c25b2c14b0232 0xbb41758131126a 0x52c00e8b65126b 0x2bf439f8adf0c4a) (w 0x2d1c340815f0cbe 0x343c09c4b6593f2 0x34442fc87e696e7 0x12d45b982e50f9e)) (q (w 0x21437785250606 0x2d4386814b0ef6 0x57c32f8b650162 0x1cfc4fc8b470d02) (w 0x281454549f995fa 0x2cdc3e64a05848a 0x2d960528445073e 0x1bbc5b9c60315e9))))) (q (q (q (q (w 0x28143e38b650466 0x347422d8729005e 0x52c3ce8121008e 0x38c5a3807d0f1a) (w 0x5540ac86810cbe 0x1cfc25a89f90d42 0x8fc0f849f995fa 0xa6414981f0940b)) (q (w 0x2e064fc814896cb 0x2e3608387db0151 0x290620885f91481 0x1f9a5e9c10b0f9e) (w 0x2f4c14e87cd0bfe 0x1bbc3bd8d4f0a4a 0x3444044801b005e 0x2b6c31287290f3a))) (q (q (w 0x13425a81150232 0xbcc3f345ff829a 0x120425a8239088a 0x2b6e01786ef0a4a) (w 0x2d945458a7f0f8d 0x1ca4688802f15b6 0x2c6c56f877b023e 0x17fc35081590cbe)) (q (w 0x1cfc25a8b81029a 0x5322ffc9f915fa 0x2b6e0a4811515be 0x57c0aa865f0d42) (w 0x17fe4fc85ff0d02 0x29745808a050635 0x24c188813893f3 0x2fc09b80a88127)))) (q (q (q (w 0x23ec3944137877a 0x6dc09b82e50f8e 0xc644c181f10f9e 0x1dec05885250126) (w 0x50c0428adf0dde 0x24e4fc8a5d096a 0x147c058c5fd0fcd 0x107462987c70dde)) (q (w 0x2f9401789350f9a 0x18943948d11003a 0x24c0a589930106 0x31dc52e8adb13f2) (w 0x17fc3d584b50f6e 0x27604e81408127 0xb9409bcc490e51 0x20c09b48fb896a))) (q (q (w 0x1dcc68680c91776 0x32ac25a88fb0632 0x32143e68533115e 0x1eac04987b70ec6) (w 0x14743bd41378bfe 0x7c209bc137115f 0x23ee4318ca3065e 0x189249ac3671ae1)) (q (w 0x21c044838b1bce 0x24d45478959084e 0x24c2ff87ab11f6 0x1d8c09b87db0a66) (w 0x50c50d48fb8f6e 0xe2c5318115022e 0x1eac5478959084e 0x1d8c09b87db0bfe))))))) (q (q (q (q (q (q (w 0x34442af49358f6e 0x17f41f689b90e1a 0x1d8c3ed87cd0892 0x22bc09b83670f6e) (w 0x1a9a457c9350f1a 0x7c40618b110be2 0x33c21282ed03aa 0xe2c53181150232)) (q (w 0x256c21c837f0712 0x1f6c2ff87ab1946 0x23ec3db8763026e 0xbc4dc872883ab) (w 0x75422488af07da 0x4dc3ed8367126a 0x157a09bc7630f6e 0x8520eac02f0a4a))) (q (q (w 0x7540ed852b0112 0x17d418d870d0356 0x1f3c65586250482 0xbac08a802f03e2) (w 0x30d43bd8b550e52 0x25f41f68a5b1372 0x1edc4098acf0f1a 0x21c43e68d590ec6)) (q (w 0x17fc3d581370f8e 0x90442340938126 0x17d425a8b1283ab 0x260c11a86ef0606) (w 0x32ac38681d503e2 0x1f34049848d0f9e 0x4dc3e388711ab2 0x24e2ff87ab0ec6)))) (q (q (q (w 0x17dc09bccab1611 0xd9e3bd851d0f9e 0x21c601780330e51 0x22be3e3836786ce) (w 0x1edc04984911466 0x24e2ff87ab0ec6 0x23ee25a88710fcd 0x287c49ac77b0a3a)) (q (w 0x7ac4a049b98f9e 0x260c24a81d503e2 0x9141de80bf083a 0x54432f83670f8e) (w 0x1d8c34080930d42 0x7f2049c5ff0f56 0x149462182b1173e 0x1d843da877b12c2))) (q (q (w 0x35fc394811306cf 0x2d94377831705a6 0x91411d8241046a 0x1c3443886df0432) (w 0xe34350879d1956 0x124c22189cd1672 0x25943b187b7092a 0x258604985ff0f56)) (q (w 0x27e608480e112cd 0x9fa344c0870d11 0x1bbc1b382b103ea 0x12d40698b470d12) (w 0x53404c810686cf 0xb7408981df06ce 0x2a7c11d87290632 0x21c44fc828316ca))))) (q (q (q (q (w 0x32ac3e78c0d0e1a 0x2ce41f886a10f3a 0xef44bc843b0922 0x1d8c3db896512c2) (w 0xd9e04985ff0f56 0x1f1c14e80b10f99 0x24c0e684b506ce 0xd9c3e3877b0a3a)) (q (w 0x2c60c08d7f1a22 0x230e24888c3020d 0x1bbc28f8cab0fcd 0x12d40588319044e) (w 0xa743e685fd039a 0x266c1b387c70126 0x4842e388828163 0x3e42348a5a9107))) (q (q (w 0x343460682f5139a 0x25864c386190496 0x594145861102f1 0x6fc5cf808d04fe) (w 0x1d843da86ef0496 0x59612884b50d9a 0xa2c0e181d70b9d 0x14bc10b818f04fe)) (q (w 0x310c128816503e6 0x12d436687b50562 0x34c07685ff060a 0x17f401f88710e1a) (w 0x32ac3e783670f8e 0x60c22f8093168e 0x14c35088550f3a 0x2584087804d022e)))) (q (q (q (w 0x1d8c3db88830e52 0x37413382d30636 0x1eac0588b65062e 0x2d1c3e783670bfe) (w 0x27e201fc7cd0126 0x303428588ab013e 0xfc2218491092a 0x2d9418b831b01ba)) (q (w 0x17fc3d580930162 0x303404c850a807f 0x2be20b2c491092a 0x7c413981050036) (w 0x6cc458810482f3 0x110421d81790306 0xfc0a6814902ca 0x2c45b2831b062e))) (q (q (w 0xfe04985ff0f56 0x23ea049c3890185 0x1cfc65587cf0bf6 0x2c63bd851d007e) (w 0x1a8459c89650f8e 0x1eac3b187b702ae 0x197c01f873f0bfe 0x59628e87e68187)) (q (w 0x1f340bcc2890e19 0x1f1c1de84950886 0x1cfc2ff87ab0162 0x1bba0e1c0c3007e) (w 0x18dc10c82371ac2 0xb7c1c6838f0386 0x12543508443139a 0x1f1c4b283bd1916)))))) (q (q (w 0x1f3c2fd80c30162 0x17fc3d587630f6e 0x27f2058c03f0e7e 0x1edc64a40c38016) (w 0x2c42ff87ab0ec6 0x1a841c58aaa8387 0x27340e1865f02ae 0x2c424887630f6e)) (w 0xfc39f85ff0f56 0x2c42ff87ab0926 0x3af 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,7674741834561635860620),(21,68916926151810173283926151),(22,14563532854),(23,516155),(24,1094502268303753416),(25,1531967),(31,133053859905569),(32,16309264599),(33,170160791865559531420650877358519016087566),(36,4868253717376874633415327058616358),(37,136905574211810),(43,8966180596340978229422),(44,136128234229114510654125435729395507666950),(45,828755250638954631),(46,15033663581),(50,1085497268072161446),(63,96768768483467),(65,12550643854),(73,9224462022877323542698),(75,75264487676546081145290905),(76,114910240563337),(78,66498631664601462463430801),(83,53199082445646305766228104),(86,116010960453811),(87,132506990543024),(88,1089992616127119393),(92,106115422945461),(95,132506252443793),(96,4612194978516896579613),(97,8781523974182225010827),(98,102265051635847),(100,869294244422115472),(111,75264487744115471537578184),(120,123709555384531),(121,106115355795602),(136,9187564047075276095689),(141,7896048723000072126550),(142,16107962497),(147,1071986468854390954),(148,4464630029828476837910),(155,1089941486219149374),(178,4722915986902954401854),(181,2028404386284037923462673126735878),(182,29922832695026112912244742),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,1085473625149415478),(188,1089937637928083513),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(207,95668787273862),(208,126455112851590),(209,2028466291749516073564784185065478),(211,8855509136349263642778),(214,109962371203209),(215,8781690634857772073094),(225,1089955232194904097),(226,1342104577746755594),(230,12416393279),(234,72845935070057468767248553),(235,1089955782487588897),(237,11677450286),(240,4827649293459813953034050209955974),(241,1067478468093370536),(247,14429921343),(248,1089970077414260850),(251,34760712756848120325087279),(255,340321915389063570290487367781968807133216),(256,1126006572088516762),(258,4612194978517701885969),(259,35666890743346460969328665),(262,6789199049178161004692),(273,1008911880116879393),(289,1085466478122246234),(291,7084382987553988771984),(292,8855301948225745174700),(297,616566986126356214876519014573),(299,837755302665371783),(300,1121529913046163637),(302,106114617516185),(303,133052988022930),(307,133053592002706),(309,137455262523578),(322,72846562277375322143342768),(327,1080967277212729519),(328,136349642924089),(335,9224444017824461447343),(340,563003285104230429),(342,851247403742150682),(343,8412728726289198366865),(344,549472143847800858),(345,549471593488007194),(346,508960090113040416),(349,124257364729994),(350,9261116808148521705641),(355,8855446047466539458593),(358,74962256122560483270262928),(364,1121530462734917785),(365,851243555451494426),(376,105565801365660),(377,16644833409),(380,5050916748228279694518374927654944),(381,544971292731113504),(383,79173159493713),(384,702640713217318993),(407,136902151102633),(408,1040455773166362759),(420,9187505493131415617730),(421,1080990361922691111),(423,4612231017210392829981),(424,648561780674912271),(426,8486497688185728467138),(428,117661167575174),(429,126457260597382),(432,1035946125889290383),(433,8597218685024632193218),(434,126457192980614),(438,131957033476281),(440,1049431081818857606),(442,14832705692),(444,131947905556534),(445,13691871370),(449,1126030763894612138),(450,1126032413161791658),(456,35666521691353802938302489),(457,102814740168758),(459,495439944778072134),(460,495439944778072078),(461,495439944778039310),(462,495439394686681102),(464,9150679562278284198098),(465,544988887400439881),(466,136355683147854),(467,4353868498392762753046),(474,8892357580805304238225),(477,8892294512816187121750),(482,131956429430928),(483,123159598211216),(485,436899747296051263),(486,2332724720236450689190755142156294),(488,14027415690),(489,75264524673638461812965552),(493,9224466535823403532434),(494,133055135768722),(507,531473140380483654),(508,531473140380483606),(509,531473140380385302),(510,531472590289027094),(521,563003285574426704),(526,132504104698001),(527,8966153565944704819334),(528,995412625906122888),(530,1013422628717961364),(542,9187505488733100589209),(546,136902151110809),(549,4169401060405050613785),(551,549489738181656650),(552,549489738181656602),(553,3800470679781707800623),(554,549489187821797402),(558,1035907082286850064),(560,98967590600758),(561,869293696008462390),(566,123160135016604),(567,15034196124),(568,508960090112655377),(570,4243188036150737166358),(571,436896998114123801),(572,563013731606028348),(573,4501523517975896342554),(574,117655663566870),(575,463918595744325646),(578,576514084792107088),(579,576514084792107040),(580,576514084792041504),(581,576514084523606048),(589,8966189603542111928454),(591,16242229475),(592,508960090381475872),(593,118761685926041),(594,1126030762283770029),(601,21270122666335881140438523609698410510),(602,16241320050),(603,16644980855),(604,1121528813466951794),(606,599232802892935526924194168989),(609,9224444017824528416906),(610,6936818046562083356826),(611,133056142303399),(612,74962256325246109492125894),(615,8855446067260433219631),(616,127558852591782),(620,118211795427475),(624,436899747295928352),(628,1080992019110232232),(629,1117020816129196200),(630,5030631864864080928423537819074694),(631,15101141148),(637,1261703),(645,8154433764214355206280),(646,131956831346800),(647,11745411211),(650,4612217506412920422462),(651,131957301805228),(666,309521584070648515997811310680),(669,132507124932784),(676,576523981604839483),(682,8375371313497647243346),(685,4243192539750297198647),(686,563016481593212990),(687,4722915982503162921015),(688,5050916748227246654317405447618592),(689,136903694753961),(693,136902151110825),(697,106115422855322),(698,1022423230030520473),(699,1085470326346080422),(703,1121515068766822581),(704,134706416484532),(705,136355885252788),(720,12885958746),(724,8928737577771030937632),(740,106115490029747),(747,65289816381322892860866696),(751,75264413948116581597175980),(752,4353895520541424107599),(754,702645114417717281),(756,4827785482278861670435830085640214),(758,47152829624221472058179632),(759,414381199000559645),(767,133048558166049),(772,14351864145614343323654),(773,4464503913093844484121),(774,14315123789751604543522),(775,136355683942519),(777,127008090284167),(778,3186987),(779,8412728725739174199490),(780,11745312907),(781,15436013646),(782,8892398124748299206850),(783,4624946526731039330177480918401192),(784,1035908187906162790),(785,8781690607368437612679),(786,1089951383434608754),(787,1080944184179867760),(788,8412728724089973784721),(789,84122774093878),(790,702641815480746012),(791,133055739748507),(792,1116972981198831736),(793,13691871375),(794,38690238463189493366661179),(796,125903880405126),(797,562985691509096496),(798,544971292731129894),(801,563003285842886688),(802,1071953480082710663),(819,684627416971264024),(835,4243165518152532975642),(836,1085463729074946187),(851,1071986469122949290),(852,1094498417932353582),(854,9187505493130475708561),(856,71939498793112749145948328),(857,864771402066083904),(859,436896997308817433),(860,8412728725739240865937),(861,80273610948686),(863,963869287847886934),(864,9187577558973267247304),(865,80273610948698),(866,1008886590141939808),(867,12483674158),(868,6862891440529069260833),(869,1026919683100868776),(871,1085495068646342861),(872,1085498366912733360),(873,98967590600828),(875,1121528814205984944),(878,4722929497701635285054),(879,74962293209714411527741616),(883,684600474909286448),(885,4888650044064862661540323073261762),(886,133055336538247),(888,576529479699906619),(909,9150593984536695742522),(924,15369502849),(953,1116998823077904536),(970,16107700353),(1001,8264925050529462878257),(1002,1080969473349263407),(1003,508960089509019718),(1004,16108011631),(1005,1026942225639678146),(1006,130857387729070),(1007,131956831797359),(1008,4722659247634904252433),(1009,16107135088),(1010,74962255937879908031365152),(1011,576527830432464958),(1012,599210131733288488112186916896),(1013,133606233923782),(1014,8412692696941886718105),(1015,581012736281559062),(1016,131951059804241),(1017,4722915986902954598462),(1018,936828446482456712),(1019,4501537040870949789758),(1020,614090803816416130059610947782),(1021,1026940026280878283),(1022,106114684625049),(1023,79172823998480),(1024,4722915988552020713534),(1025,4501523518525920698394),(1026,594258371686606753423436406816),(1027,106114214731921),(1028,10268819591),(1029,16107036726),(1030,8781686108716679946410),(1031,69517588577404914498134038),(1032,12886425663),(1033,8892357587952868188354),(1034,16643973207),(1035,16644751479),(1036,16644882551),(1037,8965991420966902775942),(1038,8855274860649027862560),(1039,74962366951659658565591218),(1040,896276804355612686),(1041,16644964481),(1042,118211527385238),(1043,36574359983911165934223398),(1044,15033958529),(1045,1080959577744744497),(1046,563016481593065532),(1047,9187491964736656015496),(1048,123709018415257),(1049,14429659278),(1050,14429667481),(1051,74962367014717751138255046),(1052,84672663699510),(1053,72846562074686396581355654),(1054,963850593868234838),(1055,4722659249284775673885),(1056,657604169670508590),(1057,968384431072116872),(1058,4722659249834732945440),(1059,8892326058356624605360),(1060,132506252411081),(1061,1523835),(1062,1071953480082833547),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1066,869296995013394588),(1067,1008923974476701785),(1068,131957301846209),(1069,1116998270905221177),(1070,6825826766117115576342),(1071,117660630048832),(1072,80273610948662),(1073,106114617548957),(1074,9187505493132220842129),(1075,1117015863091470423),(1076,4169243410226689130510),(1077,1117015865775882297),(1078,64684652643872754857623598),(1079,4280162600086766542898),(1080,16241279039),(1081,133606502359242),(1082,123709622001783),(1083,105560700477504),(1084,131954281144384),(1085,10336018579),(1086,12550611091),(1087,1071958427885191337),(1088,137455262802098),(1089,12550815883),(1090,102814740168794),(1091,96217603424395),(1092,14430003350),(1093,15436013658),(1094,7084360467906450227263),(1095,4722929486155286315037),(1096,1117025761380720704),(1097,74960484942359143194820670),(1098,1085473625417834557),(1099,2048111),(1100,133606502359210),(1101,16644571265),(1102,39880004305818107918220651356184313918),(1103,869292043183980590),(1104,75264524628598619060584605),(1105,12550545547),(1106,1085494517078286505),(1107,117660630130774),(1108,131951596937240),(1109,121508719665298),(1110,131956831969391),(1111,16242311282),(1113,1089997560506671187),(1114,85766269542459),(1115,8929061886975671803965),(1116,133055337078985),(1117,105560565874735),(1118,105564794118208),(1119,130857387450534),(1120,131955691233424),(1121,68010047157495888950247560),(1122,1085464278963937319),(1123,3800385093794521276433),(1124,118761685950611),(1125,85770228949019),(1126,74962293218737005958398120),(1127,16711983288),(1128,133606166577322),(1129,133049564938337),(1130,616567288431688177818395148432),(1131,1126030762283868333),(1132,131957301846188),(1133,35666521691354353029660697),(1134,4611978786491785805853),(1135,9150454357554413928600),(1136,517946946456313882),(1137,136352328261805),(1138,126452159406151),(1139,118761685803158),(1140,126449877377063),(1141,123708548259985),(1142,10537320595),(1143,851282596570955932),(1144,8412683683694915371161),(1145,15101264077),(1146,37783396492984789552783385),(1147,118761685377159),(1148,71939609635728218532470919),(1149,1089941486756053102),(1150,8596759265629327753272),(1151,8486497687635838435522),(1152,6530642832140206915598),(1153,55617118538808251510825103),(1154,1117015867252736089),(1155,55616786497414924738887814),(1156,38690238436167345779466269),(1157,4353827965996921970713),(1158,6604465837232668205078),(1159,6161743979463638966294),(1160,1116976274834137143),(1161,35667111987164711735386134),(1162,963853889651286094),(1163,33249260347934903093248014),(1164,9187568552323835429075),(1165,10335928343),(1166,1126030763894202507),(1167,463901001410535438),(1168,134156727935186),(1169,8412584591307564245127),(1170,7895909072372920229905),(1171,126455112851599),(1172,1116999922856960055),(1173,36876591447815424003498039),(1174,13624287371),(1175,549472143847866410),(1176,1071960626908471438),(1177,1071952929991499918),(1178,1089941486756053105),(1179,972895727415115923),(1180,6973445756352802979872),(1181,8892402627796627103889),(1182,35666521691354353029759001),(1183,126456723152998),(1184,68009751991583457846370444),(1185,119311374540934),(1186,648567828726947869),(1187,581012736281559110),(1188,5571448169104866164774),(1189,1008911879311573025),(1190,7084252354570109820987),(1191,833234654902837280),(1192,4612217503663067455550),(1193,8412710712439907877058),(1194,6161892629037869097010),(1195,614091106047893552814687387848),(1196,8412728726839155589314),(1197,9187505493132019597506),(1198,8412692695292619317442),(1199,53332555513885),(1201,1126033512673271955),(1202,132506252288153),(1203,557138306461838821665126088838),(1204,864770299802632225),(1205,4280162589091381600311),(1206,6825826766117115674646),(1207,9187514482735060926480),(1208,1008911879848984609),(1209,136903694622889),(1210,1228827),(1211,702645110793838625),(1212,8892357587952331268290),(1213,8486367048605719339041),(1214,1117016417008984216),(1215,1121529363693240532),(1216,8154415755863763951803),(1217,12953493680),(1218,1121528812863496361),(1219,10335953035),(1220,62871522186868501603516555),(1221,13087801473),(1222,968380584526274698),(1223,299617156619161784526542594073),(1224,8855085723209110511654),(1225,1204366),(1226,4827785482278861670435830018285590),(1227,35667112144808293027143702),(1228,9150454359204419666040),(1229,12953518253),(1230,126458870554720),(1231,15101296841),(1232,2028466290842674116885172300431366),(1233,35667111987164161644027926),(1234,599210131844018523490386542652),(1235,4169256928722756698144),(1236,7084252339176946802713),(1237,4353827965996116664345),(1238,1126033512673812693),(1239,4722659249284238778385),(1240,136905573990569),(1241,123709823754385),(1242,4759656335617726799897),(1243,12550643862),(1244,133049497829489),(1245,508960090381549647),(1246,864744460675186720),(1247,1121520016703504534),(1248,4464404833902378024992),(1249,132502896590993),(1250,864770301949763599),(1251,1094504467327066306),(1252,8892402629997260972201),(1253,1121528813870252208),(1254,8412728726838417309849),(1255,12885958734),(1256,4353895519991332724758),(1257,900821639964467334),(1258,8486340029207381065789),(1259,75566645394017988109516938),(1260,86321931640974),(1261,12953550905),(1262,86321730297995),(1263,4612235510914348630090),(1264,2048241),(1265,15101239504),(1266,4722803382617142657056),(1267,914291202865094670),(1268,106115221495953),(1269,6826088037025628405894),(1270,6936818043812565958807),(1271,8781690607368437637255),(1272,38991658108215576318369817),(1273,72541305110532780097781788),(1274,4353895520541424082966),(1275,8486475169637500256450),(1276,68010047175517434285293712),(1277,837768498281513023),(1279,1163291),(1280,1990894),(1281,16779190503),(1283,1261583),(1284,589324445620770210726877937798),(1285,616566079062971041391935086764),(1286,1126006022265520285),(1287,544999334170386520),(1288,619043773083218630849585438749),(1289,562999985160208413),(1290,1080962878159519873),(1291,9187559518733214253185),(1292,4353949547791886106646),(1294,72846562295391919676080304),(1296,4722911482202070376473),(1297,1089998117913944265),(1298,1103487474238554264),(1299,7932942210597533524001),(1300,9261387053816065310918),(1301,8389615670),(1302,4722875425365692899360),(1303,1121520017039089872),(1304,990898032504709268),(1305,72846193360510446021918877),(1306,7449526319),(1307,1990887),(1308,9224471048769685340372),(1309,71939646596776410226426050),(1310,1121530463808970968),(1311,98967590600794),(1312,977349845126438992),(1313,86322065752118),(1314,4722929497701635285051),(1315,9150269686876725846048),(1316,1990897),(1317,75264524646614667106132162),(1318,117660629778495),(1319,130854366887994),(1320,2048231),(1321,1121528814205984976),(1322,16779108527),(1323,1425471),(1324,1228939),(1325,120956816359563),(1326,106114483200145),(1327,106115490029721),(1328,1085473625619234989),(1329,8117522241875204046988),(1330,123708816728209),(1331,8929192488617697656946),(1332,864790096045736000),(1333,118210050629785),(1334,16617195862012035674647215093927985158),(1335,15435948086),(1336,837765198672740496),(1337,4612231017210325770269),(1338,1085497268072095913),(1339,123709488234649),(1340,1949883),(1341,4243215057748501389391),(1342,1117025214175502509),(1343,4501537040870077489214),(1344,71938244396500788295458962),(1345,6936818043812565958802),(1346,16617195862012337906097615151594356742),(1347,11745337483),(1348,14429593735),(1349,132504104665233),(1350,106115020071065),(1352,84672462856327),(1353,1163287),(1354,8855306451275415355536),(1355,1261591),(1356,221207),(1357,1126003273486426266),(1358,562985691509030944),(1359,132504104689837),(1360,1121529913381937353),(1361,136903694680181),(1362,1121528813870252205),(1363,95668787273871),(1364,8781695141208057561256),(1366,66498742345067553988214924),(1367,1228815),(1368,1121528813869990061),(1369,118211594018951),(1370,136902151209113),(1371,517963990832963606),(1372,1040428282691272873),(1373,563003285641281568),(1374,74959009202801906993725487),(1375,1085498367919333552),(1376,4464404830053214715921),(1377,136355885252797),(1378,1040450275608019079),(1379,75566792792317546860855442),(1380,9224462010780346433682),(1381,10268844167),(1382,8928931279289554354290),(1383,8892357587952868163778),(1384,9187505488733838868674),(1385,616566986126441793166587379906),(1386,9187568547375831818456),(1387,75264561580636860640370904),(1388,1121529364297220297),(1390,4612185971318447603792),(1392,9224462011331243311274),(1393,136903225057464),(1394,9187568541327712329912),(1395,136905439715529),(1396,9224493566767822201045),(1397,133605160050835),(1398,8892402627796627038377),(1399,56220806559247735596744762),(1400,134703127920821),(1401,132502896615566),(1402,4722915986902954262575),(1403,4169256924873861890073),(1404,7379494858986439647366),(1405,133055471313042),(1407,1121523315305160857),(1408,106115221594269),(1409,517946396499173398),(1410,9187564041576979857602),(1411,1117025214175510701),(1412,8928800659505587011646),(1413,14429937811),(1414,4722915986900672561199),(1415,4243165518152532975645),(1416,1121529363625943209),(1418,1121523863249158325),(1419,4612235521360111566877),(1420,8375353294700285845542),(1421,11745280145),(1422,4722929486155488034848),(1423,15034196169),(1424,1080987619922960528),(1425,7584210998),(1426,1116975727226069046),(1427,1126002723126632602),(1428,873792346357121158),(1429,4612231007314720849945),(1430,562982942729912346),(1431,8781519470032237764750),(1432,1035951066040360999),(1433,68725987057718),(1434,4722803379867624931353),(1435,544988887400505424),(1436,8412728729037172129949),(1437,133606837903547),(1438,869298643206905910),(1439,95665095827510),(1440,6309281904905026920462),(1441,14429692051),(1442,8781695141208057569449),(1443,1089955232597753970),(1444,16779190447),(1445,75566645439067178522755244),(1446,508942495779250208),(1447,869298644482064438),(1448,1126003273486385299),(1449,1126030764565872844),(1450,66498447057536491931697290),(1451,1121530463808970936),(1452,869296444452053046),(1453,837768498281513018),(1454,9224489063168194543794),(1455,4722803382616336891921),(1456,8154023897061214609437),(1457,38688024583653881769361433),(1459,8265109701964690702432),(1460,1008889889078911009),(1461,1035946125889290374),(1462,6161743979463571816470),(1463,71938244391981243870298246),(1464,118207634554970),(1465,4501537040870077349935),(1466,1008859097183248413),(1467,14429569159),(1468,131957301944492),(1469,96217066496016),(1470,5608490317826732245016),(1471,1008885488952279121),(1473,15369437304),(1474,792729753094520974),(1475,3837386685927263756335),(1476,837749804301860927),(1477,33248374904215516744040465),(1478,37887480772766443021092091777892057224),(1479,8117414168678488023180),(1480,8781690634858845749391),(1481,117657945956491),(1482,11745280135),(1483,9187564047074940698790),(1484,10067550355),(1485,75566719235056722614132906),(1486,126456723005504),(1488,963872585308897422),(1489,10537255051),(1490,15435948122),(1491,11745304711),(1492,12482986047),(1493,9224489063168194584754),(1494,6494042137350315819142),(1495,39549157744366023161490262293113553030),(1496,71939498851661743459262606),(1497,96768768688294),(1498,864787345521631296),(1499,1085464278964977830),(1500,1116991675178483832),(1502,864787345790091328),(1503,864793943195304000),(1504,8892199930625599651856),(1505,589329282504815953986223947910),(1506,117659421818943),(1507,96217603424391),(1508,1094505566838505638),(1509,1035945574924869696),(1510,1094505566905884838),(1511,1121523863517593781),(1512,837765747757408319),(1514,1008891537675518010),(1515,1085464278965002406),(1516,128103306305670),(1519,596759038582136557562832109744),(1520,103366643605651),(1521,4612231017210325729309),(1523,68917073748281861346967709),(1524,7158142929604531273862),(1525,9150675030637351862389),(1526,124806650757288),(1527,1026919682631073959),(1528,1433723),(1529,74962293182703810289180872),(1530,137451571470475),(1532,123709555376284),(1533,1090003059340124272),(1534,1089956880120168541),(1535,1116961434917298230),(1536,4243161012903638130713),(1537,616567288431679170618871972040),(1538,873801694353686703),(1539,1126024165213986986),(1540,9224453031622396485802),(1541,1040437628540108969),(1542,1013428676367556761),(1543,1040437629345456297),(1544,10201063448),(1545,851249057170874460),(1546,136904298914000),(1547,118207634554904),(1548,83570467921944),(1549,810742502202212376),(1550,1026919682631098536),(1551,98967590600782),(1552,126449072070695),(1553,35666521677843004056191001),(1555,136905372475561),(1556,8892375605650314870952),(1557,9187564043226314031272),(1559,3800466176182080118798),(1560,1008905284121591904),(1561,702645114417979425),(1562,66498447197157976588845200),(1563,517946396499173414),(1565,810742502202146832),(1566,1035926881885814886),(1567,977349845126135840),(1568,1117019159478525991),(1569,549472143847866394),(1570,38689795484596856615796783),(1571,10335936647),(1572,576527830432464955),(1573,133055269232695),(1574,1121520015294005401),(1575,972892429752672403),(1576,16711983320),(1577,106115489980561),(1578,137455598461123),(1579,639039),(1581,9150688561780017922200),(1582,106115489964177),(1583,4464621008333423632416),(1584,7895913608963064643670),(1585,7895994640765840269329),(1586,1126006572088516765),(1588,4612203964823819755546),(1589,102816082534545),(1590,10537345171),(1592,11745312913),(1593,14362304598),(1594,4169428084752130891790),(1595,10537279627),(1596,1126006572424061085),(1599,562985691509096480),(1600,8892402629996791070865),(1602,9187505493131415535773),(1603,68917073725759463754014865),(1604,8412728726287990104209),(1605,8412728714190879137937),(1606,2048175),(1607,698125016478736434),(1608,4612230989720387510304),(1609,1990831),(1610,8412728728487013326993),(1611,136905506840755),(1612,1121528813870096557),(1613,770182610516664346),(1614,16309346479),(1615,1121529912375124149),(1616,4501523500931586908186),(1617,136902151151773),(1618,8892393620596365582505),(1619,117661771554950),(1620,136902151209141),(1621,1982587),(1622,74957828543627195104747552),(1623,12885909568),(1624,123152752181295),(1625,15435948079),(1626,1121528813870227601),(1627,15369683055),(1628,1116946039942357079),(1630,15436791927),(1632,8781438404139701903502),(1633,4464643554371925901368),(1634,137454323122290),(1636,16107036719),(1637,1116971876787626000),(1638,864770297587687439),(1639,79171347521552),(1640,1008927826593251472),(1641,1080949679992610877),(1643,837768498281513083),(1644,1121528813870317752),(1645,130857454854339),(1646,4612231007314721300512),(1647,131953878589552),(1648,130857387450542),(1649,977344347165614102),(1650,689133765914607694),(1651,702640713217089569),(1652,84672664182919),(1653,564566249851460306447029665932),(1654,1121515067156136117),(1655,9150395803062139101241),(1656,4169401059855294529565),(1657,810742502202245148),(1658,1080962878159519856),(1660,1121529913448792245),(1661,7084067686645966045206),(1662,1085498367650832557),(1663,1026919682966642856),(1665,15436013683),(1667,869296444452053111),(1668,75566829870472521126871208),(1670,1080963428250927248),(1672,16241868923),(1673,9664684048),(1674,126452226809958),(1675,1007670),(1676,106115422855313),(1677,8855301930079440609313),(1679,102264782938136),(1680,126454038716440),(1681,133051108515864),(1682,12483256374),(1683,8855473044873370263623),(1684,1116976276981882958),(1685,9150422813660022513722),(1686,136355684073591),(1687,7895891089862395871265),(1688,54408008319310178454085665),(1689,1117024656970113136),(1690,1116978477548707933),(1691,136902151053457),(1692,963853891463290969),(1693,869293696008462448),(1694,79170877382671),(1695,702614873418506265),(1696,702645111263707169),(1697,684626314707836961),(1699,56826155056903920744022156),(1701,1892539),(1702,4612194978517702271008),(1703,1089950282312065105),(1704,7896044216647773003834),(1705,7895909108658951888924),(1706,53198934853679317580349574),(1708,132504104575133),(1709,10537320587),(1710,1116971880478531599),(1711,1974459),(1713,4612231018861271253048),(1714,6862873421734660751393),(1715,3800421136337515962385),(1716,837748703783444496),(1717,102264246067216),(1718,8264848490437457002592),(1719,9150598488137800417432),(1720,74962256266689966742110352),(1721,9150269675880737071126),(1722,837755302396936330),(1723,4612231017210325721117),(1725,837755300987248698),(1726,95667579125894),(1727,8929093430319905046642),(1728,8412728721890614984857),(1729,8892357587952868016281),(1731,4169428079254035374094),(1732,4169428079254035619857),(1733,4575301493668549353489),(1734,1035913683047768091),(1736,684613671666475032),(1738,15436054639),(1739,1532079),(1740,445710404151649353266199224349),(1741,1080966173405634672),(1744,7084337934513203847201),(1745,4612208489316584267835),(1746,7084387477404552478753),(1747,7084391982655930638369),(1748,102814740168732),(1749,1080966725309087856),(1750,837749804301860987),(1751,105565599522880),(1752,136351925100664),(1753,1116995522328051832),(1755,6862625694617493258272),(1756,126456320352314),(1757,37783433390982034291654685),(1760,864776900026572833),(1761,1085497816351514805),(1762,4612235493320014774298),(1766,47153494035810481221148689),(1767,5050921702712394336472547949453512),(1768,118209245290641),(1769,136904567431383),(1770,14497276099),(1771,9187568551772603121808),(1772,684613669787197518),(1773,132507124932816),(1776,8302012232500166361208),(1781,702640711069343769),(1782,44131105699797613446176793),(1783,106114684625063),(1784,136904567160984),(1785,1116998822272499864),(1788,8412728726288393060509),(1789,117657945882758),(1790,1080980472493310064),(1791,4243142982560129671193),(1792,4464630027627574779929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576621 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1804128ccc90fcd 0x110c4e687cd0762 0x1d8c3db84930922 0x2c42ff87ab096a) (w 0x464394802f1a22 0x45c3128ba70dde 0x55c35081d7022a 0xfc39f81c30cbe)) (q (w 0x1ca463586ee8163 0x83a0e1c02f05fa 0x43c31280291936 0x31ac63880b50e52) (w 0x57432f80851636 0x2c434081530d42 0xfc39f83070432 0x2fc4238a3283af))) (q (q (w 0x1bbc10f87c7077a 0x1d8c3db821903ae 0x57432f85ff0f56 0x2c434081530d42) (w 0x2c220ebc03f0e7e 0x197c0a986a10386 0x17ec058868102ba 0x1dea107c03f0e7e)) (q (w 0x1f3c107828b8a4a 0xa1c31d87ce841f 0x76c63587290e1a 0x1a840e181d7041e) (w 0x1a040ae865f02a6 0x70e01f873f0162 0x32ac0e1805f0fe9 0x322459c848d06de)))) (q (q (q (w 0x57432f81530d42 0xfc39f80b10d02 0x1edc3b185ff0f56 0x17c08b813a83af) (w 0x83c65581c2841f 0x75c249862907da 0x54c32f86a11912 0x1cfc058868102ba)) (q (w 0x1edc2ff87ab007e 0xbf43fb403f8ec6 0x70e41084068163 0x2c20ebc2df1459) (w 0xe7c1cb40b18a3e 0xd9e20c8486860f 0x2c9a203c3cf07f9 0xcc38945ff8b8e))) (q (q (w 0xeb41cc4601805e 0x184620d8cfa8733 0x192a31bc0d90251 0x39c359465f9b0e) (w 0x16f43f346cd81d2 0x7940f580a88b7b 0x1ed622f88028ec3 0x12e42d083cf128d)) (q (w 0x226c21788a70822 0x229c47288290f2a 0x1fd6414889b085e 0x262c3fa84db1495) (w 0x20a444d87950e72 0x1cec53d89ce8feb 0x12e452585a109b6 0x262c21788a70822))))) (q (q (q (q (w 0x20a43ca87391136 0xdea3fac7f50bf6 0x17ec39647f78702 0x17bc34748218e26) (w 0x226c3ca84b9079e 0x17bc35248479052 0x16841e788470bf6 0x20a444d87950972)) (q (w 0x211c53c8820908f 0x229c3fa848f08ae 0x211c41048b19052 0x211e08782b29043) (w 0x262c4588ad91671 0x12e42a78739091e 0x226c3ca87f51052 0x251e23f893e9163))) (q (q (w 0x12e42a7873915ae 0x273c45387f51136 0x25863ca8829073e 0xe7c4e78947114d) (w 0x155451d49fd80e6 0x17444fe8a3d0ade 0x1fd444d84b90ba6 0x262c3ca88b1076e)) (q (w 0xf3c2d045559052 0x226c3ca84b90aaa 0x251a2aac8a71052 0x226c039855509b6) (w 0x22c41cf89cf114e 0x19140a745558f2a 0x76c10a81a1018a 0x26c42a1847f138a)))) (q (q (q (w 0xe7c2ec85c715aa 0xfbc59c8555077a 0x153c56b893f12f2 0x1ce44c589cf0fea) (w 0x12e445388b1076e 0x1686414889b0f2a 0x76c10981cf1041 0x2d4c2a08961138a)) (q (w 0x2b5c59c849f0b42 0x12e42a785d908ae 0xef445387f51136 0x1e5445883b70762) (w 0x155441487391316 0x340038bae8aab 0x1242410caf30b43 0x149c41487f50aaa))) (q (q (w 0x2b5c47f45558f2a 0x1ce44c589791026 0x12e42a7855515b2 0x1e5444d87f51052) (w 0x15563fa8829092a 0x1ce626d852919b5 0x1e5633780d90ded 0x1fba148c29110b5)) (q (w 0x124a3fac3cf0822 0x238437b48298c52 0xace12a82b290b7 0x28ea44dcdd50e95) (w 0x1f9a453c4db19b6 0x15543f348b18b6a 0xbc2df87e6927f 0x258668a87c4928f)))))) (q (q (q (q (q (w 0x1dfa4c5c5930fcd 0x12743ec49c58bee 0x27f60e48cc0939f 0x1292502c1290e55) (w 0x2a04499824d13ce 0x14743a5852f039e 0x48441e80890f16 0x171c0468001023e)) (q (w 0x2a6c000878b075a 0x18540e281fb03b6 0x98c0ec81a50c1a 0xc3c047809105a6) (w 0x155435e8785061a 0x147429982a70e66 0xddc00083ad0b8e 0x99c4688788811f))) (q (q (w 0x20f444181d3123e 0x31940a4883901c2 0x318c08c887d0dc2 0x55c0ae86950cea) (w 0x1ccc3a58373011e 0xe62047c0010b8e 0x205c3f340918a3a 0x7160ad8488834b)) (q (w 0xb8417389250e65 0x1ccc52f867483b3 0x3192131c15702a2 0x75424a42678e96) (w 0x5543c183bd017e 0x1afc34a82990cea 0x10744c1831b05ca 0x43a582451a32)))) (q (q (q (w 0x2fc2938a1c83ab 0x1d2c0b08783077a 0x20f21b9c1d50e66 0xdde5658c7710fa) (w 0x21f456588a31079 0xdcc1ccc6750002 0xb9c2e3826686e7 0x99e00083730776)) (q (w 0x1e0c0b083770ce9 0xdde0a9839886e7 0x75439982670d2a 0x99e36e878083ab) (w 0x1e443c785fd0a3e 0x1b8401981d50f16 0xa5440b89830466 0xe6600082e1062e))) (q (q (w 0x31c43708cc904cd 0x1e3c2fe88170066 0x15ac3c881d50f16 0x34641cc86bf047e) (w 0x20405042678002 0x48408f8071107a 0x5543c1897d04ce 0xa640db86950cea)) (q (w 0x15ac18c831b05ca 0x34641cc86bf047e 0xddc39942678002 0xb4c55e437784ce) (w 0x87c41e8be10dc2 0x3224370808112b6 0x20c4c389b714ca 0x1e1c3a58c6b1916))))) (q (q (q (q (w 0x42aa81d50f16 0xddc34a82670e66 0xddc34a80010232 0x1ccc1bb869506e6) (w 0x31820eac2670002 0x194c0ac869513b2 0x99e0ea87831a5e 0x41b9c2e51505)) (q (w 0x99c41e804d009e 0x56434a8c6d151a 0x34bc32981630e66 0x2133c1d50f06) (w 0xdde07081490232 0x564697869504ce 0x99e0ea86530f06 0x1e421cccb0d0ed9))) (q (q (w 0x1e2c2fe83990b72 0x1e3c40b86bf0476 0xc5c55a8a5f0532 0xeee00080330632) (w 0xb8c35f829900b5 0x43c083bb03b2 0x55c3998ba70dc2 0x75432983770d2a)) (q (w 0x464623808280b7 0x54434a800106ef 0x754329805b0cea 0xeee4608a6280b7) (w 0x464252c9ed0291 0x19d467f81510d2a 0x194c3c3829d052a 0xc5c0d8800103aa)))) (q (q (q (w 0x48454146158632 0x402d887d107a 0x6c43c3877319fe 0x185630a8319062e) (w 0x46c0a480c901d5 0x185414982630d2a 0x16c0ea8653062e 0x16e41cc405b8002)) (q (w 0x110c43a88230f02 0x1ff4606886d0482 0x1afc3c881510cea 0xb940ec82e30d2a) (w 0x401982a700b6 0x16e13381d50ca6 0x3264b28b391b05 0x1e2c3c0808f0121))) (q (q (w 0x29343b6821d0192 0x20c63180730dc2 0x5740ab86750d2a 0x99c02d80010e66) (w 0x1e1c3a581d50ca6 0x23e04a8cea80b7 0x24626f85290a95 0xb3a08dc0c70275)) (q (w 0x9b458a41d585ca 0x98e1d7848883b3 0xd62133c29519f1 0x294465e4399804e) (w 0x437f8c4b0b8a 0x16ac51285b0875f 0x194e04282148c2b 0x1f9a131c60304c5))))))) (q (q (q (q (q (q (w 0x249c10843af875e 0x2f141d746038426 0x1e442fb86e10a3e 0x14bc0ff43af98e6) (w 0x20ffc5c7039e 0xebe1d7852f14f2 0x854266835f0731 0x14ac26f81990122)) (q (w 0xe662958a788123 0xebc3c58d5f0001 0x13361468cc2875f 0x1ac226fc2891381) (w 0x1bd2174c2e905ce 0x33fa34ac02f0066 0x1af618c83170362 0x68235fc5f9111d))) (q (q (w 0x1f9a370c2171266 0x2245bb46ff8a42 0xb5c2dd85ce8edb 0x1d7c64288228b9f) (w 0x10bc41147818f66 0x1e1606c870a8f07 0x1efc1a689b50e15 0x1e0c3c584110a5a)) (q (w 0x1de424a84430cfe 0x1e263d4839f1046 0x1de23c1c7830929 0x21523c7c7bf13e2) (w 0x20f62aa829b14f2 0x1e2a436c99b0aa9 0x1f1a3c7c4110f1e 0x1c9c0898687093a)))) (q (q (q (w 0x89c3c78aa90b8e 0x1e2c385836d0aaa 0x1a1c2e187c68f1f 0xc6417187270226) (w 0x33d443685f30f1e 0x15543c1878b107a 0x1e6c3c0869f08ae 0x124c24a84430cfe)) (q (w 0x1a1c50087c68f1f 0x1e2c3cd84570226 0xc5c17087270f06 0x124c3c78555052a) (w 0x1e2441187810d3e 0x49a343c7a9073e 0xa2438941278a5e 0x74c56347818e56))) (q (q (w 0x164462447839106 0x1e3e1188ab88f13 0x336220dc41b1355 0xa2434087cd087a) (w 0x1d8c3db8283050e 0x12e43e6483d8616 0x220e2fb85f50f8e 0x1242447c8b70619)) (q (w 0x116c0e248a3939a 0xc5c13286bc838b 0x4241b78952916f 0x1441e8436f820a) (w 0xa163ed8284924b 0x1f9a14fc52f053d 0x106431f49278fbe 0x101e1a6840692a7))))) (q (q (q (q (w 0x2e5a049c37f0125 0x171c1c2499b8a52 0x1f9c17e8600870b 0x2adc3b749ab8aaa) (w 0x10bc2d7480f901e 0x1cf4669830c936b 0x24e04983be93cf 0xefe3f88b7f0f51)) (q (w 0x18600180611aa9 0x14ea093c1cf024d 0x8cc18d47f1846a 0x1fce2c387f293db) (w 0x27c639285bb0f89 0xee43ba87470689 0xabe62882ae9437 0x81a50fc7390ebd))) (q (q (w 0x2a52512c66d1aa2 0xc5251dc31b0352 0x27143bc42ad855a 0x29362fa86d2938b) (w 0x220c3e74a8f9772 0x2a6e2fa877c9107 0x2662555c2350635 0x78a4ccc2e1149a)) (q (w 0x105c66141e3895a 0x1b3e19f86ce949b 0x2f3255ec4271bc1 0x171c5fa4ac78a5a) (w 0xa7e2e3829e95b7 0x286a1c2c1cb0709 0x18145164a1b8766 0x27be29889ee945b)))) (q (q (q (w 0x1552061c00f0185 0x71c3444a17942e 0x1a262988b44838f 0x75a413c51b104d) (w 0x14ec14241d78c0a 0x1860c08060850b 0x27da302cddb12ad 0x314456a49579baa)) (q (w 0xd8e6ea836293ef 0x245a56ac33b1b9d 0xcec47f49178a46 0x2b7e19c8bf291ff) (w 0x16f247cc53111f1 0x6342d045bd8b1e 0x27d62c989f48b43 0xd52400c5fd1001))) (q (q (w 0x149c41043559baa 0x24611880909043 0x279a3c1c00b0f05 0xbf440249e78aaa) (w 0x12ce1d684b285fb 0x782402c5f51349 0x155444941e18302 0x17b601785ec9127)) (q (w 0x300a024c6010091 0x130428049a598a2 0xc142aa830c95e7 0x73c2978212861b) (w 0x285e50b882295fb 0x1552413c587104d 0x17f43f949999332 0x2b561a18ad48fe7)))))) (q (q (q (q (q (w 0x23fa48bc303122d 0xd0456f48ff866e 0x173e2fd85ce95bf 0x2b4a2fdc51f1001) (w 0x171c3c148018e72 0x12ce03c84b28f07 0x782402ccab1009 0x180444941e18452)) (q (w 0x12629280488453 0x224e14c8293000d 0x1a62569c4db07a5 0x17d43d04b098226) (w 0x17d43304b0d8f3e 0x24c418c4b138cc6 0x17d43964b15844e 0x17d43514b278e56))) (q (q (w 0x232e58681131196 0x19725a2c0451a8d 0x36243e24b6580f2 0x2dfe2fb86630f22) (w 0x1e2c5c0cd670f7d 0x2dfe5bf865d0d0e 0x2e2e32b87d31715 0x1ebc38f8a450f25)) (q (w 0x34e41548d52972f 0x16ec38f4b9f8916 0x14a45694baf8f5e 0xc042434ad38e72) (w 0x116433b43018916 0x122c24484191a72 0x369438f4bbb87ea 0x2f3628b8b52978b)))) (q (q (q (w 0x1c42205c0270815 0x162c3f34bd38b72 0x2f760e4860297b7 0x15b23ffc7ff0cb5) (w 0x1cc212dc3d904b6 0x1cd43a184590942 0x1e0437a4be18e7a 0x160e1f585828f03)) (q (w 0x2f9637a85950e49 0x1eba5f9c4590efd 0x190a5fac7930b72 0xb7c3964bf78822) (w 0x23a245ac8b50d1a 0x2f4e4b0819517a6 0x1f0a5f9cbf30edd 0x245a601c77d0a42))) (q (q (w 0x78c2834c2580e6 0x10b424741e389fa 0x180449f448f8c0a 0x18160af848a89fb) (w 0x1de249fcbfd0f9d 0x16fc3b14bfd9a4e 0x1f6c3754c2d8e2e 0x55c32b46eb87d2)) (q (w 0x30e66e086990e6e 0x311e39e83a90e61 0x1c9a06fc3e901bd 0x6c0a64c4b8752) (w 0x15ec0254c5981c2 0x1cec4fa873098c3 0x319e1f8810c98c7 0x9a616482690271))))) (q (q (q (q (w 0x299430b8959190d 0x31ae12a8a128593 0x2b5a637c219123d 0x1bae26d85290dd6) (w 0xd5247ec8fd0a95 0x11fc3284c73885e 0x135c5c34c7b8cb6 0xda42a184e889af)) (q (w 0x42c137810698fb 0x320e20889f48217 0x1982643c4630c8d 0x107a645c7ad02c6) (w 0x153c56c441f800a 0x2e614a80b89937 0x32ee36b83891395 0x258e24e85c312c5))) (q (q (w 0x32fe1ea842b0811 0x199433c815b0cdd 0x331e0a986989983 0x2ca2669cb390925) (w 0x31c44e18ba701ba 0x14942ae4b299636 0x15544c5873a99ab 0x2f22399c7330c02)) (q (w 0x12cc39e498b8a5a 0x76c39d855513c2 0x262c2e18caf0c02 0x1cc40448025004e) (w 0x17fa259c0810c96 0x148c25d4bc99036 0x45435944bb832a 0x6c461e4ceb8292)))) (q (q (q (w 0x25e40888bdf0a26 0x16c43ad87b10676 0x2b6427285ab0af6 0x6ec1b84111887e) (w 0x15c412a886e8377 0x33de22c8b3686e3 0x4fa311c0890c45 0x2c02f80cf04e6)) (q (w 0x18161d58604827f 0xbba67cc3e1020d 0xf9c67c42ef8ec2 0x19dc2dc868499f3) (w 0x314435c849499f7 0x32541c789cc9a03 0xd344134d05892a 0x122429b85ce904f))) (q (q (w 0x161428a4537953a 0x342e41686a48b9f 0x1a8a687c51f0ab9 0x2e6c27f45cf8b9e) (w 0x2e6e28e869289ff 0xf3c3f745cf8b9e 0x345602084908fdf 0x34762c88a370969)) (q (w 0x4543184d279032 0x57c00a4d2f822e 0x351607380e9182e 0x351e2c88a490969) (w 0x266e5f78bed1335 0x55469084370945 0x352640c8597075e 0x2bb62738aed0b61)))))))) (q (q (q (q (q (q (q (w 0x57c4bd896f0d39 0x10a41ea895692df 0x34541d744298676 0x354e2c884b50b2e) (w 0xa740f380cf0281 0xc642b18317187a 0x174c31a873a819f 0x222c22c85950bb6)) (q (w 0xbb461e46358ade 0x2bac31a80cf0ac6 0xebc02087c50852 0x16546a987a70b2e) (w 0x20642c884b50af6 0x18d44ea85cc8c6b 0xa9c2ed85d30ade 0x222c6a987a708b2))) (q (q (w 0x28422e6c5950f8a 0x165434e89d50b86 0x11641538591096a 0xf6406746359116) (w 0x16ac61e836305da 0x33e2148c9f1362 0x196c4ee8acb0c41 0x25ec0b18aeb01c6)) (q (w 0x173431a80cf0e76 0x1043e28d530f4e 0x164425a8597075e 0x116425085951032) (w 0x14343e28d530f4e 0x16543bb888b1a8e 0x1e9c0aa896e819f 0x10dc6908595085e)))) (q (q (q (w 0xad42cb83af1032 0x33c208842f0f4e 0x14342cb83af0eee 0x33e2ca88191a8e) (w 0x21463b8a090299 0x16ae68e80ce86c7 0x17362c88c930969 0x42030c07d00c1)) (q (w 0x204231ac2eb05da 0x224428488b8066 0x1ca24b7c14b0c32 0x5541b3497b9926) (w 0x38412b43678bb2 0x247409142578112 0x247624e85c312c6 0x27b43248159090d))) (q (q (w 0x19b40e68a570bb2 0x222c017845906ce 0xc5c67688549363 0x7344d884110e36) (w 0x222c01783670cda 0xfd409284590902 0xb4c58b43678066 0x1cac2b881ef062e)) (q (w 0x11c24d8c02f0e52 0x19242d781590822 0x8d411982750e4e 0x26c418d831710aa) (w 0x295c445802f0b72 0x1c9451b81ef024a 0xbc1b383af0066 0x167c13b8ab686cf))))) (q (q (q (q (w 0x1764395871b0ae2 0x1bd41d784810bce 0x218c5ad4277805e 0x1ca413b8ca31622) (w 0x32744458a57005e 0xbc6cb868d0e4a 0x2e22238c36714ae 0x2f4408b814d01d2)) (q (w 0xcc3468b4312de 0x295c017836708e2 0x1b840e8885086cf 0x14bc0178bd116ee) (w 0x53c05e8b6a88e3 0x2d7a2cfc0e7000a 0x315c22c85d902b2 0x25bc5a1868c92df))) (q (q (w 0x11c42cf80850c92 0xd9c2588a57005e 0x21461786488b3f 0x25be62b802f00e6) (w 0x26824d8c47f18ad 0xd342f583970826 0x105453d441398ae 0xeac4d880770826)) (q (w 0x8cc2ef407798ae 0x1b840e480770c92 0x295c297827712de 0x1c8435783670962) (w 0x167c1d7802f0e46 0x1de05580051116 0x21410a8def0341 0x28920d0c0050466)))) (q (q (q (w 0x293a13bc5e7005e 0xbc52b852f00ee 0x4340dd85b280ef 0x328c139827504ae) (w 0x1c6c22283171762 0x7341e587230822 0x14bc04683ab04ee 0xbc37a84590902)) (q (w 0xd9c2cf83af069a 0x222c03b8bd118ae 0x260c5ad41bb94ae 0x1fc10a8b89032e) (w 0x6ec324823313fa 0x222c017807717a2 0x1de0198a570a5e 0xc5c52f81ef1725))) (q (q (w 0x2f8c417872a832f 0x13bc01d868d01d6 0x8cc0e88933022e 0x5340cb827305a6) (w 0x264c42880c31762 0xcc391871f0296 0x14bc445802f00ee 0x26d439541bb94ae)) (q (w 0x23bc13a81bb105a 0x35ec5d8819705a6 0x1c8c42881170186 0x14bc58a8993029a) (w 0x1c7c51b87290296 0x295c03b8033005e 0x281433641979116 0x2e9c1d782579946)))))) (q (q (q (q (q (w 0x19145bb8923018a 0x14bc51b8729032e 0x534069814b0e46 0x222c0178a570066) (w 0x3145d38256832f 0x14bc0dd86451246 0x534069814b0e46 0x264c0cb8471075e)) (q (w 0x222c52b802f0066 0xbc52b803312f6 0xebc47a866c832f 0x1ca437a81ef039a) (w 0x295c019802f1926 0xb4c31a8aee8377 0x6ec18d8317045a 0x324c39487230e56))) (q (q (w 0xcc017819717a2 0xeba0ddc88b14ae 0x16bc208842f1802 0x9cc13a882f0cda) (w 0xa5427783170076 0x8b41138b5b1946 0x1ca404280890dea 0x23cc1bd8500839b)) (q (w 0x235212bc36d0982 0x84464c825719c6 0x7b40e480d90c06 0x7bc505866d075e) (w 0xc6c18c84450ad6 0x324c39481bb039a 0x1c7c0cb8085010e 0x1dc01987230dea)))) (q (q (q (w 0x295c445802f0a5e 0x19e430587ac80ef 0x17e458e41978e06 0x13fc604828e8377) (w 0x7362e381cf0a5e 0x7be0ce8089042d 0x5d212bc1cf0a5e 0x127c12b82778242)) (q (w 0x171c0e782cf16a2 0xb3c0f7827684af 0x14bc6078d7f16a2 0x73424f85c7039e) (w 0x224043862484ef 0x98e22d8262851f 0x4da154c2a90d41 0x32a435e413790e2))) (q (q (w 0xf2e2218c0c86cf 0x104e46988830f55 0x1bba238c2d313b5 0x34c538428b8516) (w 0x12d414587e689ff 0xa2e2098cab10e2 0x2b322cfca1d0925 0x234c47d45b3968e)) (q (w 0x2a1c2d945df9956 0xa2a2d9c28b174e 0x17f44dc45e79b2e 0x2a7439f45eb8f9a) (w 0xc2a2fec219046a 0xb5c209887102f2 0x2b82305c7290f9e 0x44c3ce46af8b8e))))) (q (q (q (q (w 0x7c414a85ea8d7b 0x89c11a822d0f8e 0x2cb41698319062e 0x371439f45eb8516) (w 0x7c22f5c5bb0bd6 0x17ac3e746ef9306 0x73c2f587288e43 0x1ca22f5c28b037a)) (q (w 0x21c43b181ff18fe 0x1cfa0ffc03f0516 0x14743e382350b52 0x177c01f828b0ef6) (w 0x16a62f387290432 0x1e72441c6bd0e41 0xfc26d87cd1656 0x2a5c13f488b8f9e))) (q (q (w 0x1f3225ac871096a 0x12d4141828d15a6 0x1f1c34085a9031e 0x1dec29087c10a3a) (w 0x13cc04844b58bbe 0x18d40dc8ca50123 0x18d618c8b430636 0x1cfc14381ff0f9d)) (q (w 0x2edc42686250c6a 0x234c14587b7096a 0x1f1c34085a90a32 0x1dec29087c10a3a) (w 0xa1c41f41ff8bbe 0x1a8434088d3007e 0x220a25ac70d03fe 0xa2c5db8625837a)))) (q (q (q (w 0x1c340ff86a10b52 0x177c3bd851d0f8e 0x222c67e86ee83ff 0x12d439f81ff0332) (w 0x1a042d485190516 0x14843e0851d0f8e 0x2f1a0ffc5df0ef6 0x146414581ff0c8a)) (q (w 0x1f3a0ffc5a90bbe 0x2a046a781150552 0x43c39081bd1386 0xfc145876303fe) (w 0x14743e385a90a32 0x1ca20ffc5df0ef6 0x12220ffc1ff0bce 0x2d1c58d8d4f127e))) (q (q (w 0x234c01f828b0186 0x16cc2d485df0a32 0x21ec14742a983fe 0x1464312828b0426) (w 0x16cc35085a90bbe 0xaa42f3872903fe 0xa2c2e38a5483ff 0x6f43908728851f)) (q (w 0xaa6145821315fa 0x5e43e6842f19b1 0xc3c0ff87ab0506 0x21c411a85550e7e) (w 0x8643c6803f0516 0x12d449a87c6896b 0xa2a2d4cd110826 0x24e412b427784ee))))))) (q (q (q (q (q (q (w 0xfc1458871039a 0x9dc39f84130432 0x1e3212bc4b50b52 0x1eac3db87631026) (w 0x1424402427783fe 0x84449284c70a02 0xb7424a85eb0552 0x10142f387290226)) (q (w 0x1f3459c83e30d42 0x2b5c3ce8a23068a 0x1edc13b86d1050a 0x14c40ff87ab0ec6) (w 0x1f3c12b878d0516 0x1fc53386b884ef 0xe1c47c8a230786 0xa2c3b187b70fb6))) (q (q (w 0x95c3c681ff0f56 0x237c39f44b584ee 0x10bc5f387cd0c16 0x1d8c3db84950862) (w 0x1e340ff87ab007e 0x29542e384b504ae 0x12443d544b58516 0x1a2225ac4b503fe)) (q (w 0x7c41b6887f09f2 0x95c4c188630636 0x14c42f984b504ee 0xaf415242778516) (w 0xc644c1831b11be 0xa2c29885f304ee 0x12d4218842f04ae 0x9de0ff87ab0f1a)))) (q (q (q (w 0x1f3c01f88710fd1 0x1f3413b873f02f2 0x7fc3d584b5085e 0x2ae417441798f1a) (w 0xa2c29881cf180a 0x5e43db876304ae 0x1f3413b873f0c16 0xfc3c684b5085e)) (q (w 0x2bca0bcc1ff0f56 0x13bc6b84257924a 0x3245b1868084ef 0x1d8c3db870d05e2) (w 0x7fc3d5803f10e2 0x1554169828f115e 0x24453a42bd8e7e 0xbac0f8831b10fe))) (q (q (w 0x5e41fa85311ab2 0x22bc14582bd046a 0x24414782f48123 0x5e649285008123) (w 0x8442a38257015d 0x2440e485131262 0x14c415e82351306 0x1402048c8af0516)) (q (w 0x2bc26083b10c66 0x20f20f8c5310a8e 0x84c38681f10a22 0x104c01f88710422) (w 0x1a8439487cf05ba 0xa3c29883190e7e 0x2440ff87ab115e 0x1af42f542578516))))) (q (q (q (q (w 0xa3c39487cf04ae 0x223c39f42578d42 0x95c10c82350aaa 0x22bc01f828b10e2) (w 0xa145194257851e 0xaa40f88210850b 0x30d408781c90a26 0xcfc1f683bd027a)) (q (w 0xa1456784930922 0xa2c29887630f6e 0x2440ff87ab115e 0xa2c3e785fd04ae) (w 0x22bc1478729007e 0x2462098136807f 0x1f0404885210ef5 0x14b424d403f807e))) (q (q (w 0x4de5a2814a8123 0x19fa0ffc1130d1d 0x283a108c6730a3a 0x1e443442579b22) (w 0x18fc0ca83030442 0x32344d9866b0d52 0x256421685c30082 0x19f4339867b0ce2)) (q (w 0x1a0c12b803e8517 0x10bc33e84110516 0x2b7c288848e84af 0x95c33f852712f2) (w 0x19ec3388959085e 0x17d42cd4257884e 0xfc2c286850ae2 0x10bc3418411146e)))) (q (q (q (w 0x19c44ac86cf09aa 0xfa145c2570cf6 0x147421786830aba 0xa3e339828b0cfe) (w 0xa3c41b83ff0741 0x109c216842f0cf6 0xa2e342828b04ae 0xa2c0178d4b0cd9)) (q (w 0x30443f3425784ae 0x17d437f86728517 0xbc33e86830b0e 0x357c3368d1f0d0a) (w 0xaa612b8490851f 0xaa41aa804115b1 0x1252147c28f04ae 0x357c33642bd84ae))) (q (q (w 0x119c332882d05ba 0x25e4341881308ae 0xfc15e867b0ce2 0x2b5c15442bd8d0a) (w 0x95c147867b057a 0x1f9a147c28f146e 0x231c33942bd8b22 0x19fc335866f043e)) (q (w 0x95c309867d051e 0x47c3338d970cd2 0xbc648f867c85d3 0xba40a780050115) (w 0xdb66cb8c17011a 0x53c1b688f70ccd 0xba660b825705d2 0x18fc5448b0b0ccd)))))) (q (q (q (q (q (w 0xbc433542e985d2 0xdb668a803e85e3 0x234456444138b22 0x104c57a848f8b6a) (w 0x144027866b05e2 0x304412b814b00e6 0x365c334821f0aaa 0x2c147867f0cde)) (q (w 0xdb2174c2e90242 0x45c33282d511c2 0x19bc335814b021e 0xbc612b82e90cda) (w 0x234415ec2bd007d 0x19ac68f891f0cfa 0x21c02786691056 0xbc4039805100fa))) (q (q (w 0x3044147867f1832 0xba6174866f0aaa 0xbc61748c170291 0x532209c9370ccd) (w 0x104a24dc2e9182e 0xbc424d841391ee 0xba612b82e9182e 0x127c0e685fb0cd1)) (q (w 0x348c2e38a510cfa 0x304414780410cfe 0xbc612b86830922 0x375c14a8d191835) (w 0x23cc2b1804115ca 0xba41478257092a 0xbc612b849105e2 0xf0a24dc2571a29)))) (q (q (q (w 0x1a1225ac3871172 0xb24332867718d6 0x126c01f82a9096a 0x19b433586710cf6) (w 0x95c24a828f05e2 0x23842268558851f 0x162c2b88255105a 0x231449742a98b76)) (q (w 0x19ca178c255186e 0x126e334844d8a4a 0x199c32282370421 0x31c4042814d016a) (w 0x126e28c849b150e 0x5c2260c98b007d 0x199a263c117022a 0x68c1cb459b822a))) (q (q (w 0x27d41fe84150906 0x181c2af4415869a 0x16a62de803e8907 0x31dc5448b430ccd) (w 0x4fe09f820e8b67 0x19ac2d984830ce9 0x330467d849b1822 0x83e5b48679060a)) (q (w 0x95461b81f5125d 0x19a45b9867e83eb 0x2f640508233048a 0x278404944839822) (w 0x2db426883530042 0xfc12a85911822 0x268c33440938cd6 0x19f424f866b180e))))) (q (q (q (q (w 0x14c4968c110126 0x19b412a814d01a6 0xfc2c884830242 0x1f40a580470cd6) (w 0x1a12049c6791512 0x348414544838bf2 0x148c37086688517 0x14c33e828b0a32)) (q (w 0x24c46886670296 0x14c49686790906 0x1f40a581211a3e 0xaf2049ca890cce) (w 0xa2e608866b0b86 0x113433482331501 0x347c04985f10516 0x1f40a5812100a6))) (q (q (w 0x19e424186710cce 0x170c01f40939512 0xfa15ec5910517 0xb4c524844d91c2) (w 0xaf444e849b883a 0x304433584130822 0x1994089845b0906 0x104e524803e857b)) (q (w 0x126e089849b0cd5 0x70e44e84110385 0xea40e18a511a91 0x149415e849b0cfe) (w 0x21405e86690ce6 0x347c0a6814900e6 0x2c58580e70cda 0x19ac332845b0126)))) (q (q (q (w 0x83c33784831822 0xa7a049c6770cf2 0x19e20e1c32d0652 0x359c3b8429f8906) (w 0xefc37287a70cae 0x65e5988196857b 0x22a241c7850cfd 0x5240a58b930046)) (q (w 0x35f405a80ea8937 0x1d9a2efc49b018a 0x2a3a2f3c76b0bea 0x19722f5c18b030a) (w 0x243416545fd9702 0x182e54d877e8c0f 0x31441aa80410dd5 0x17dc32e46139136))) (q (q (w 0x17dc38546258cc6 0x17e436946338e22 0x17dc3af46359862 0x171401f46698ed6) (w 0x1e9c2fc87c48ceb 0x1a8659d803e8d03 0x1aa634285f50d05 0x1c421b0c361029d)) (q (w 0x1c3a35cc7030bf2 0x1a1235ec7110bea 0xc642aa46e58bee 0x18a422189408ddf) (w 0x17dc3df46ff855e 0x17e4396470d8f8a 0x236c1d747218e3e 0x1a942fc86988e53))))))))) (q (q (q (q (q (q (q (q (w 0x1f142fa87c28e7f 0x1d7e23f83ae8beb 0x15523b1c56d007d 0x27a450a477b883a) (w 0x155417182e1142e 0x1e362fb879a8f0b 0xf2424c85530ec5 0x120c06c86e48aa7)) (q (w 0x10bc44d46e58c66 0x62450a479d875e 0x35d23d5c18b030a 0x17dc39647b79326) (w 0x174c1c845f78e4e 0x9540ca879d0bb2 0x14b41c8c03f0eb6 0x1c5c07989d70ada))) (q (q (w 0x3c195832d03e6 0x155437d83290026 0x63417083668adb 0x149c6138a9f0a0e) (w 0xca43ab832d0aaa 0x1c5a2b6c56d0cd2 0x171c2e181af0722 0x1bec338856d0be2)) (q (w 0x7cc1968009064e 0x115c6c684508723 0x22cc0888b051672 0x268c2e887b10f32) (w 0x17642e980d904aa 0xebc2e1803f0be2 0x2284587868a8223 0x1c1c3808b0508ae)))) (q (q (q (w 0xebc2e1803f0222 0x1c9406c84068223 0x44437a871d0e32 0xfc2e383910ba6) (w 0x2c12088c3af0b86 0x136c3ee8a4b15ae 0x15b62e185f103e6 0x1242088c3910222)) (q (w 0x10bc424867186aa 0x4461c8856d0222 0x7ac25f81791aa9 0xf8c18c840503be) (w 0x12d41a2802b0472 0x21645738a1709d2 0x12542b18ae513ee 0x1554217849111e6))) (q (q (w 0x25b4572402b8f56 0x15542ec85d30922 0x5e601f863304aa 0x5e2202c78d0f41) (w 0xebc37284050fea 0xfc08885f70056 0xe442f885c70b86 0x1044551896a8057)) (q (w 0x9544b686330fde 0x1b9431985d90ba6 0x11fc1d686868223 0x1e40f480570e1a) (w 0x297417686250632 0x177a0bcc1f30aaa 0x12fe1fa82a703e6 0x7b444c89130e19))))) (q (q (q (q (w 0x12fc11c831903be 0x174c1418a1702f2 0x18cc24085550bb2 0xfc4e286e5054e) (w 0x13a20bcc4050222 0x327c630843f093a 0x12fe2aa818304ce 0x15b60da8ac716fd)) (q (w 0x12fc50a81a9047e 0x27140bc886d0636 0x15541fa8111007e 0x25fa088c4050902) (w 0x23fc1aa804106d2 0x10bc5288491092a 0x174c4e889c482f3 0x1b943868179075e))) (q (q (w 0x5e41d7803f079e 0x15b20d4c4051a96 0x285c50a831b1476 0x7cc2aa878505c6) (w 0xd9c141860686ab 0x12fc4e28355062e 0x1b9408885f70352 0x18cc3d58179075e)) (q (w 0x12042aa85d90ba6 0xae01589e10056 0x228433685ef0cc9 0x278458285c708ae) (w 0xebc33d8677079e 0xac1c884b9051e 0x21b2015c02b1152 0x182a088ca8f054a)))) (q (q (q (w 0x91458981fd00f2 0x17642ea89830432 0x5e601588230aaa 0x2c0a0d4c85d062d) (w 0x2c9c01f8b3909fe 0x29442e385c300ca 0x1af414685e703e6 0xfa032c02b0d52)) (q (w 0x62c0324355938e 0x6542fa818f00cb 0xe463bd802b0d7a 0x36425ccab71619) (w 0x204c24883af0822 0x1aa435e818b0bce 0x2d2a25fc03f0056 0x149c2e18b3b093a))) (q (q (w 0x13fc1c884be89ff 0xac35e81950bea 0xeba1c8c1f3030e 0xa342f388131bfe) (w 0x91464044bf8d7a 0x19425f456d8aaa 0x62c1c882e1164e 0x13fc01f86a9031e)) (q (w 0xac35e81950bea 0x15b42aa81f3030e 0xef42cf40658a4e 0x124a25fc2450723) (w 0x177e03285551b86 0x2b1c24e89ad0c39 0x14fc2cf45ef8b86 0xb84165453d8a7a)))))) (q (q (q (q (q (w 0x15541278255164e 0xebc06c827d0d7a 0x14fe2ec85d30c2e 0x1aa435e818b0bce) (w 0x15522fbc03f0056 0x13c42fb46079b86 0x14f461484f30c0e 0x19428885df0bde)) (q (w 0x63c2f381f3051a 0x6542fa86a90a4e 0x19601581790d7a 0x181c35e818b0a7d) (w 0xebc20884b88a7f 0x16225cc8130922 0x1a8c169849b021e 0x24ec5898b01062e))) (q (q (w 0x7cc2aa848d12b2 0x1aa4293818b0bce 0x115c01587b90eca 0x1646e1849480b3) (w 0x14fc14182790972 0x59c0c585e70aaa 0x1af40c981910d52 0x1444015806502f2)) (q (w 0xac29385e70a7a 0x59e29e8c2880b3 0x179c0f9805909e6 0x1af40ca85f50a4e) (w 0x59a02cc02b02f2 0x179c0f9805909e2 0x1af40ca85f50a4e 0xfa02cc02b02f2)))) (q (q (q (w 0x17d402c8167946e 0xac0bc86bd032a 0x334c50986a280b3 0x9544c18543161a) (w 0x1af40c585e70aaa 0x357c593802b0fa2 0x17d427f803f09ba 0x7cc0c386bd032a)) (q (w 0xd1c26842798056 0x17d40c785d50736 0x182c1cf86bd032a 0x5e413c85451aba) (w 0xac29380590ada 0x444015882300ca 0x174c39440598056 0xa0c35486bd0bb2))) (q (q (w 0x1642aa82410636 0xbd2032c02b1046 0x19440982851abe 0x6140c081830bce) (w 0xac41182410a4e 0x132a032c55500b2 0x6542fa8a5109e2 0x6ac0dc854700ca)) (q (w 0x90429386bd0636 0x1642aa802b1046 0x1642aa82410dde 0x360c015c02b1046) (w 0x2a3a02cc5e71046 0x155454f899914be 0x232c02b844c80cb 0x297c546898305a6))))) (q (q (q (q (w 0x19459386bd03e6 0xac2aa882314ea 0x208c2aa8a75151e 0xfc16d86ee80af) (w 0x2afc59c89c71196 0x179c02c80570476 0x19459385270d7a 0xac411855514ea)) (q (w 0x1660c485ea80af 0x30342a08983151d 0x1644e685551b02 0x5e612087fc80cb) (w 0x15c288851300c9 0x208c01585e700b2 0x2a3c14989f880af 0xd142b683f10aaa))) (q (q (w 0x1640328d83139a 0x33f42aa896502f2 0x179c4b284eb0d9e 0x208c0bc80570a4e) (w 0x42202bc5550056 0xec002801d1156 0x1254285809f06d6 0x2ad42228c0d0922)) (q (w 0xac02b829d0886 0x2b641a2401d8aaa 0x1342015cc9f0afe 0x1a0439c8cd912ba) (w 0x7435c818f032a 0x95453c872080af 0x149c2ec85d30502 0xfc00e86b900cb)))) (q (q (q (w 0x17e43c942798af6 0x17e43b5444d8f42 0xf944ab448d8ea6 0x144c55f86d7068a) (w 0x261401586350476 0x1554246852715a2 0x1e821f2c4af003a 0x25ac3c944b992d6)) (q (w 0xfc39084b90bf2 0xd1431a857914c2 0x13942d284e70056 0x15bc00e848d0d72) (w 0x15541f283af095e 0x149c67e85548057 0xa6c14a86348973 0x12e42d884d18aaa))) (q (q (w 0x9e2015c01d0056 0x90406c863500ae 0x10f425c83d3053e 0xac2d383eb0b46) (w 0x1ae429383e5075e 0x12bc00e8555091a 0x742688af08057 0x15e00e86350aaa)) (q (w 0xdfc2e188d70629 0x12e412985810b4a 0x155429381870476 0x139c4e44253867e) (w 0xac288825300ae 0x742aa848d0a4e 0xac26885ac8057 0x6540324057803a))))))) (q (q (q (q (q (q (w 0x134435c8b570d02 0x196209802b003a 0x24042aa85d10559 0x6542ec85d5155e) (w 0x44c00e86b904aa 0x328c39f8d5f0e42 0x1a04524803f089a 0x18d401584d116ae)) (q (w 0x15c2aa801d09ce 0xa7a02bc06501a6 0x2b4421e83af1846 0x12c01f82550b5e) (w 0x624015848d0ba6 0x1c8435c8681032a 0x1a9c1bf801d14c2 0x149c36b831503be))) (q (q (w 0x15c11d8513015e 0x17542e98b190aaa 0x1a040ca84b909aa 0x15c289823b0dae) (w 0x19600e85550d72 0x2be2ea85d31631 0x12c3908c37007d 0x19414180af070a)) (q (w 0x1b5c26a8681032a 0x15c11d85130972 0x742aa86b90056 0x15e2fe87788057) (w 0xbcc015801d0239 0x2adc1d7401d803a 0x76c55588228057 0x1962aa85d9003a)))) (q (q (q (w 0x131c14280cb0275 0x21fc04488df02e2 0x15dc02c85e717be 0x1ff4367806f042a) (w 0xef40d5884d0302 0x14ac03281b90a96 0x176400e81db046a 0x19617988230aaa)) (q (w 0x208c11a89830221 0x15542ec801d03b6 0x3740b740af80ca 0x77c0e38421176e) (w 0x2a3c36884731076 0x360c1c880c9174e 0x1943778983015e 0x179c02c82350a56))) (q (q (w 0x740ed82f31046 0x111402cc5550bb2 0x2e9c4b340658aaa 0x28542218ab504e6) (w 0x8b41138233023a 0x76c14e8065046a 0x1642aa85d9003a 0x9d42d7805880cb)) (q (w 0xfa057c555062e 0x104455b80cb9402 0x47421783af01b2 0x824202863300b2) (w 0x89c50a8a17015e 0x740ed8235045a 0x10bc5d085550bb2 0x2c0418b82e1015e))))) (q (q (q (q (w 0x4744548a15142e 0x76c11a822d044e 0x1642aa85d9003a 0x15ac5c240af80ca) (w 0x15542ec801d03b6 0x174c487411180b2 0x5be5d985d90c66 0x76c18d828301a6)) (q (w 0x71e2aa85d9003a 0x26fc1d780d902dd 0x5f40e38149017a 0x285c0888089010e) (w 0x22a4319831b0506 0x740ed811d0cd2 0x19402c85550bb2 0x32643014065815e))) (q (q (w 0xc6c18c8c271416 0x2bc29d80590aaa 0x740ed80650a56 0x33b467f40658bb2) (w 0x740ed831b045a 0x1eac02c85550bb2 0xd9c03281df142e 0x19402c85550f56)) (q (w 0xc640ef8a0a815f 0x14ec03280590636 0x76c2958555046a 0x2bc088c5d9003a) (w 0xc6c0ef8a16815f 0x1942aa81110dde 0xbac1708ba08223 0x2bc08e84430aaa)))) (q (q (q (w 0x3074101831700b2 0x89c50b8065045a 0x2bc08e842f0f56 0x76c088823500b2) (w 0x762aa85d9003a 0xb8402ccbed0399 0x9da032c227045a 0x19418b8059052a)) (q (w 0x16611682270466 0x7e4620812911d1 0x2d4c2968bab007e 0x2be00e81a480cb) (w 0xebc03284f70be5 0x171c16581bd1992 0x35bc04d814d01a6 0x9944be851709de))) (q (q (w 0x34341708317052a 0x1640ed8219030e 0x16a2032c03301da 0x1c0467f82cb0b8a) (w 0xc440d883af0e0e 0x33244584111803a 0xebc2cb803303b6 0x320c4bf411d803a)) (q (w 0x12ac3ba8c3d0096 0x352c25484af0686 0x474165836703ba 0xa9418883af01a6) (w 0x204125404b8362 0x4761b381dd0c72 0x47c08e88b10595 0x12c0a4814d0242)))))) (q (q (q (q (q (w 0x33241d781110b2e 0xc44019805903b6 0x3b40928065054a 0x1292025c01d0362) (w 0x24f2088c2c3058a 0x14b4384411d8b2e 0x1bf4643816f9b0e 0x476141811d0e16)) (q (w 0x69637e846306a1 0x34c0d2859704f9 0x17cc08e8073029a 0xcc02c81db075e) (w 0x44412780ed0506 0x49403283110096 0x26041a080108097 0x20424989e301d6))) (q (q (w 0x5240a5823f0136 0x1122075c2e30936 0xd0c2558bf90b5a 0x44627780ed095e) (w 0x741d7859704a1 0x1dbc69e8d86823b 0x71c2dc8d8a838f 0x34244b0823f1a26)) (q (w 0x4743f18cab1a96 0x5bc2f9411d875e 0x1bf42318647034a 0x76c1d7811d0e16) (w 0xb8c08880eb057e 0x3b402c8065062e 0x12e01981250096 0x1e7a02cc01d0fcd)))) (q (q (q (w 0xfa032c7d10b72 0x10464a40eb883e 0x47600e86dc8223 0x1e520b7c5ff03b5) (w 0x19ba0e3c0d9041e 0x57c33341cd841e 0x2ea403b872c8497 0x11fc4b04251805e)) (q (w 0x9de00e8c4484a7 0x2ab20b2c01d02c9 0xc5a13cc1e703ca 0xb5c470427d9586) (w 0xe842be8920853f 0xafe1158bd6855b 0x3082161c01d0f11 0x1de2162c45d00f2))) (q (q (w 0x226401f42f396ca 0xd462c887ff062b 0x8ec1798d1315e9 0x61c0d283510606) (w 0x8e403c81e903ba 0xc0c28a4351803a 0xe1600e894686cf 0x332401f83670efd)) (q (w 0xb140d442f385e6 0x6a618182f31132 0x6a2179c5b90efd 0x7740f480731526) (w 0x8ec0c381a503ca 0x186a0d4c23906a2 0xd440d48591062a 0x61c0f481dd034a))))) (q (q (q (q (w 0x77624e8c608353 0xaba1a8ca371031 0xfd4217857f1136 0xd9e1d28cc2855f) (w 0xfa1c8c01d17b5 0x159c01f43d38aca 0xfae2b4803e87cb 0x1602202c49d007d)) (q (w 0x206c01f441f8a9e 0xc3e00e830e889b 0x97a184c01d0611 0x153c1ee425f8a9e) (w 0x122e00e848a87bb 0x1672243c01d090d 0xf5401f448d803a 0xf661ec803e87ab))) (q (q (w 0x122224ec01d0b95 0x742424489803a 0x12962bc803e890b 0x2112185c01d0615) (w 0x153c44844b9803a 0x127e2a7849e89a3 0x157a26ec54f12fd 0xe8401f44e5803a)) (q (w 0x139e3f5803e8743 0x2882275c01d1211 0x7462444f7803a 0x1456574803e89ff) (w 0xfa28bc54f15ad 0x21cc01f453d9542 0x15062a78ae68a7f 0xfa2a1c54f1171)))) (q (q (q (w 0x742a445479472 0x155641b803e8a93 0xfa2afc01d13c9 0x744d7425984b2) (w 0x159e2a789f68acb 0xfa2b4c54f0c5d 0xc401f456d96ba 0x15be2a78bfa8063)) (q (w 0xfa2bbc54f17d5 0x153c588457998aa 0xf6e1ed803e8af7 0xfa2bec01d0de1) (w 0x743f0457f91a2 0x167600e87e48b03 0x34b22d1c54f0c1d 0x248401f45a58a9e))) (q (q (w 0x16a6649803e8b4f 0x291a2d8c54f1a21 0x2b5401f45c3803a 0x172e40f803e8b8b) (w 0x1bb22e8c54f1bad 0x153c25b45d38a9e 0x106020803e896f 0xfa2eac01d0bd9)) (q (w 0x2bac01f426b84d6 0x177e00e8a448bb3 0xfa2f3c54f1349 0x153c1d245eb992e) (w 0x17b62a78918874b 0xfa2dec01d0b79 0x327c01f45ef9a12 0x17de00e883e8beb)))))))) (q (q (q (q (q (q (w 0x2cd22fccac7007d 0x99c01f45fd803a 0x17fe2a7878284cf 0x32aa301c01d1775) (w 0x745cf46078a9e 0x183e2a78ac88c17 0x348a30ec54f15f5 0x745cb46258a9e)) (q (w 0xc0600e83008c5f 0xfa17ec01d05f9 0x7447e46339102 0x96e12d803e8c6b) (w 0x1baa334c54f1859 0x258c01f46818a9e 0x1a9e48e803e8d0f 0x249a354c01d15e9))) (q (q (w 0x7429b46b9803a 0x1abe2a786ae8a6f 0xfa259c4b3007d 0x32fc01f46bd9792) (w 0x181600e86048d9f 0x712214c429007d 0x153c25e401d803a 0x246048803e838b)) (q (w 0xfa25ac54f0969 0x273c01f41118222 0xab6156803e897b 0xfa0eec1dd007d) (w 0x153c1b3403f86a2 0xd9e665864a86a3 0x2b4a2a7c58d00b1 0x147431746d1846a)))) (q (q (q (w 0x174243462f8f52 0x1b9659083dc8dbb 0x162375c7d900b1 0x5d415d46ed8b22) (w 0xaee3b6811f0242 0x73c0e1860f0d79 0x2c2c15d876d0b8e 0x12362b8848c8d7b)) (q (w 0x1af2377c2870615 0x1a3a15dc2bb0c32 0x52408a868718d6 0xaec38987430e6a) (w 0x1bc63668bbd0d9a 0x45c39a8a130d1d 0xaec3898255110e 0x17343a182551292))) (q (q (w 0x143c0c782bb0e26 0xaec40881670de2 0x21c0e886e08de3 0x1620e8c52f0006) (w 0x1d0c2dd8811173a 0x1bc415d87130b9a 0x1b861748cc08b9b 0x31c406182190ba9)) (q (w 0x54c6f582870c5a 0x39c15d86c90dc2 0x2af22eac0e901c6 0xc9c19a8dd50bd2) (w 0x58400a86c506c6 0x305c0ba828702ba 0x39c07485d5150e 0x199a1b1c53101a6))))) (q (q (q (q (w 0x574362824d0192 0x18e40be817b1502 0x2d0c2638b7b1b42 0x9360448087010a) (w 0x102405e8dcd16f5 0x30e46f582e90862 0x2140438089049a 0xd8c4448149029a)) (q (w 0x287c3b3424d8a62 0xcb43a389950a3a 0x175625b805886c7 0x1e4a2f4c60700b1) (w 0xa0c44a46399972 0x1c362da80588dc3 0x1bcc0ed80770dc5 0x1b8e2c7805880ef))) (q (q (w 0x35b2379c161041d 0x2a2443047219512 0x191a394cb4318ee 0x11b43028a431512) (w 0x10b421a866b0e06 0x1574388446d8822 0x1a54217873f8e1e 0xe8c1e64757805a)) (q (w 0x8430286468747 0x10dc335840f0ba6 0x290c00b83a30e1e 0x1c043ab870308de) (w 0x1aac3828345071e 0x104422b86fd021e 0xfa438386fb0fb6 0x102423685690812)))) (q (q (q (w 0x1c02010c5690dfa 0x841d783a38b7a 0x1afa010c02d0d2a 0x29ec38443cd82aa) (w 0x10444af848688db 0x191a243c70302aa 0x2182302c1511366 0x1afe1c98b0b0bfe)) (q (w 0x1dee07485d30299 0x12dc1c246bf8d7e 0x1a2c3ab84868f07 0x1196232834e890f) (w 0x121c33584370f05 0x121e01686bf0dea 0xe8a35fc47f0e11 0x121c1d78695005a))) (q (q (w 0x121e01680588747 0x1623abc58f0bd1 0x21d401687838d2a 0x1e261c58a628f0b) (w 0x254037478d868a 0x4f40a381eb008a 0x2a1437e40958276 0x35404a810f08f6)) (q (w 0xfdc1fc801901a6 0xfb425b83af079e 0xcfc1ef8439084e 0x19ac20886ab0e0a) (w 0xe8c24987850e02 0x34c074802a8033 0xebc2c786a88057 0x53404481db0ba6)))))) (q (q (q (q (q (w 0xac00c8acf0e16 0x1c1c37d87011486 0x1e3420883a30d2a 0x1c1c4cf84930032) (w 0x663c283a30df6 0x643ed8c850e7d 0x1a5401686fb0e0e 0xc6200cc6070746)) (q (w 0x58437b8d37167a 0x14c411786528057 0x29745ac40958332 0x4ee63b862a81ab) (w 0x1c22117cacb1485 0x345c02c43df82ce 0x1814016866b10ea 0xfde345869511e6))) (q (q (w 0x11ee34a811d0e21 0x8cc302cb3f0e15 0x1812329c31b1516 0x2940f680850dbe) (w 0x2d64231806d18ba 0xce4329829d0526 0x40c251881680db 0x31743b08855088a)) (q (w 0x55433581870472 0x181634581590c8e 0x18145ac89030635 0x53443e80bd0166) (w 0x2b2c31588610292 0x56432381550cd6 0x17d2302c68b0e06 0x205c07e84630b1e)))) (q (q (q (w 0x53405280a3075e 0x181403e80631066 0x191c380806d08f6 0x1c0c0aa866b02b2) (w 0x7722fac68b07ee 0xebc40b8cbd0b1e 0x776231809b1066 0x111440c84b70a7d)) (q (w 0x19ac0ac864703ba 0x147402c868b02aa 0xe241bf86fd0e16 0x1c042dc85f5076a) (w 0xfdc38181590c8e 0x1a5437d8707067e 0x11ea0eec68b0e22 0x1c0411c8b590ca6))) (q (q (w 0x270c51a86d487ef 0x77c02c8b230e16 0xfdc18d831916b2 0x1c4438085b90d2a) (w 0x206404b8cbc87ef 0x12dc1d185ae88f7 0xc5c13a847b02ce 0x8fc231823316b2)) (q (w 0x48a23dc2450472 0x1fb42ec883900fa 0x205c40a8b4f1066 0x11143fe8319096e) (w 0x1bec38383f708f6 0x47438043f783ba 0x11ee3888695088b 0x109c2fac817005a))))) (q (q (q (q (w 0x1c1c43284911052 0x19ac0aa87030df6 0x1c0a1fbc68b07ee 0x5440ac866b1146) (w 0x1bec38383f70c8e 0x11bc0eec1dd0d16 0x16416c881687ef 0xfbc38584a30a3a)) (q (w 0x27341a283bd07c6 0x16e447586951b02 0x1c4438386fb0e02 0x40c054446f8dfa) (w 0x21d402c40a98636 0x11bc1c388f300da 0x1c4434a87010b72 0x13a2036c3f703ba))) (q (q (w 0x8fc231826706aa 0xe3419c86fb048a 0x23cc00c804112fa 0x40e1fb806d03ba) (w 0x25f4081856b0dfd 0xe3c47980190082 0x77437d8707067e 0x1b02081c06d07ee)) (q (w 0x2461d785bd0122 0x218404880e71a01 0x1edc0428081154e 0x1c2c03087010a3a) (w 0x2d3c23083ef0dfa 0x15ac1dc8629077a 0x1bec383834912b6 0x1b41fb81dd0d2a)))) (q (q (q (w 0x18618c89830206 0x11be4168041015d 0x278c1de870b0a3a 0x1a5438084730b72) (w 0xfdc0ee84570e22 0x1c3c18c82d30206 0xfa030c6fd00c2 0x1c042dc86a9096e)) (q (w 0x91438587110d2a 0xfe03082330daa 0xabc05c809b1741 0x184231803f0692) (w 0x1bec383806d0206 0x264404403f87ee 0x1254285836b0076 0x1861e58443053a))) (w 0x147c38485bd0afd 0x89c38586d50bf6 0x36c69502ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,123709621690422),(14,436899197003243549),(16,8154438246920979636278),(21,616547338093113135004156960793),(22,14563532854),(23,516155),(24,1044962121505898610),(25,1531967),(31,869280499720699937),(32,14832820338),(33,170160791865559531420650877358519016087566),(36,72542633375163836296192038),(37,594279228830411615934643150873),(43,72544035327731581707747375),(44,67078129041470),(45,14362001441),(46,15033663581),(48,9187491980132503199888),(50,16644006008),(54,274980223748788601297362328901471653519414),(59,1425454),(63,96768768483467),(65,12550643854),(71,4624926718783162830414067023356047),(72,338961783775439309201927655826833892139070),(73,67707778701016043375304728),(74,127005338443921),(75,75264487676546081145290905),(76,114910240563337),(78,66498631664601462463430801),(83,53199082445646305766228104),(84,65591900428919791275876492),(86,116010960453811),(87,1117010363520237630),(88,549504033309073455),(92,136902151200949),(95,132506252443793),(96,4612194978516896579613),(97,1071953480082743435),(98,102265051635847),(100,8892357587951122882713),(101,1949810),(103,126451823632439),(106,7121276464704882090038),(111,9187559539076595622088),(117,1035946121862733938),(120,123709555384531),(121,106115355795602),(133,972877035583225992),(136,68917073721247615037874290),(141,8117274542246364078220),(142,563014831990071358),(147,129757540212911),(148,4464630029828476837910),(155,56826155056903920744022155),(157,707149264271319094),(159,66498742205441671552966795),(178,549504033309188158),(179,1892466),(181,2028404386284037923462673126735878),(182,29922832695026112912244742),(183,842270997188427822),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,1085473625149415478),(188,132504104542361),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(203,614087780985002402475147771951),(207,95668787273862),(208,8781686113114659119249),(209,2028466291749516073564784185065478),(210,7121253957695216934927),(211,8855509136349263642778),(212,869292046471782415),(214,109962371203209),(215,8781690634857772073094),(221,563003285842821152),(225,13087760559),(226,571997215223593967763821142131),(227,67706930132738514058747927),(230,1008911879848075288),(232,15436472459),(234,9224241334398605303962),(235,4612194960922563051549),(236,136904768463029),(237,11677450286),(238,990898031363014689),(240,71937543406702542388838534),(241,9224444017824461389992),(247,1071983716652630151),(248,4888645092002363181968797178585231),(250,302092128416821739677337133103),(251,34760712756848120325087279),(255,7084252335878412132379),(256,1126006572088516762),(258,4612194978517701885969),(259,35666890743346460969328665),(262,6789199049178161004692),(263,1008889883777048600),(264,131951596789784),(273,1008911880116879393),(276,1116998268892332096),(279,707150363917164598),(289,1085466478122246234),(291,7084382987553988771984),(292,8855301948225745174700),(293,45944568216195854193926161),(294,571993284996987863299082608673),(296,1523775),(297,8486056264494685478926),(299,1013429227599626264),(300,1121520564580032626),(301,9224389968580612087922),(302,106114617516185),(303,98968060182643),(305,4169401059852140388369),(307,1121523863517569138),(308,56826413419416140163268748),(309,137452041224306),(315,4169256928723025199151),(316,66498742309037108775592088),(318,1117027411990945976),(322,596759038434549091974042222749),(325,2056306),(327,123709487775768),(328,136352327991353),(335,4612203968122623287322),(340,37783396492986988374745143),(342,9150625517432280096882),(344,549472143847800858),(345,4501523500381562552346),(346,508960090113040416),(349,14429937839),(350,72544035688053640583184471),(351,132502896615590),(353,549502383840256055),(354,1035907082286850063),(355,8855446047466539458593),(356,8412728725738234290321),(358,74962256122560483270262928),(364,1121530462734917785),(365,851243555451494426),(372,1013428126544494616),(375,62871227020967617787732104),(376,4888496522268887157669010031968311),(377,8255135822),(380,5050916748228279694518374927654944),(381,544971292731113504),(382,8855139752660340957216),(383,79173159493713),(384,702640713217277984),(387,941312800562167878),(388,292768064666533936),(389,292768064666533920),(390,292768064666468384),(391,292768064398032928),(394,129757875617906),(407,136902151102633),(408,1040455773166362759),(421,1080990361922691111),(423,4612231017210392829981),(424,614054833845541527567322431544),(426,1062976520485093490),(428,117661167575174),(429,126457260597382),(432,1035946125889323158),(433,4827785473816270207632987264327702),(434,126457192980614),(435,1116998270368292880),(438,123709555400818),(439,564567458592812495182448738452),(440,309521584070639497802768932919),(441,58337570689430827004280978),(442,14832705692),(443,12550643847),(444,131947905556534),(445,13691871370),(449,1126030763894612138),(450,64878904459323),(456,549505682375163959),(457,102814740168758),(459,495439944778072134),(460,16174768303),(461,495439944778039310),(462,495439394686681102),(464,9150625517432414552178),(465,119307481538614),(466,136347294523470),(467,4353868498392762753046),(471,1753174),(474,8892357580805304238225),(477,594277717488507509180875276428),(479,131956428898385),(482,131956429430928),(483,123159598211216),(486,563003285641076761),(488,14027415690),(489,1126034062429274226),(490,118211795902578),(492,118211661160562),(493,9224389968030252286066),(494,116562393710707),(495,7651246134),(498,1126034061355532402),(501,1099002567986659442),(507,1008912429872496673),(508,531473140380483606),(509,531473140380385302),(510,531472590289027094),(514,15504007282),(515,35667554893689309088047126),(517,7969961829221199372423),(521,1974386),(522,1315893708070590905153562187441711967195283462),(525,4464643538427195088921),(526,132504104698001),(527,134704402956403),(528,995412625906122888),(530,1013422628717961364),(532,1121522765482598514),(542,9187505488733100589209),(546,563014831989833782),(549,4169401060405050613785),(550,7158178972145177116786),(551,549489738181656650),(552,549489738181656602),(553,3800470679781707800623),(554,549489187821797402),(558,1035907082286850064),(560,98967590600758),(561,869293696008462390),(562,4612231017210728374301),(566,69517477788854081183932470),(567,5030584788986411816727604797882428),(568,12952510521),(570,4243188036150737166358),(571,436896998114123801),(572,563013731606028348),(573,7919747126),(574,117655663566870),(575,463918595744325646),(577,1080947480969535511),(578,53332488683600),(579,977348197268045878),(580,53332488618016),(581,53332220182560),(582,4612231018861204144184),(583,69822919409617212640739451),(589,963865988104913040),(590,563017031416119356),(591,15436898419),(592,508960090381475872),(593,118761685926041),(594,136905641074802),(601,864769752597151808),(602,8855432569109760573555),(603,16643973235),(604,292766965087731744),(605,4353895526037841174575),(606,131956629979247),(607,8892402623947396882577),(608,127006881923186),(609,9224444017824528416906),(610,6936818046562083356826),(611,873792346491412614),(612,74962256325246109492125894),(614,36574359997414816983998489),(615,8855446067260433219631),(616,1116998268691046464),(619,36574175471421786570547247),(620,118211795427475),(622,1121523865061326963),(623,4464404833902378016800),(624,436899747295928352),(626,549499633517707319),(627,127558852591730),(628,1080992019110232232),(629,4612208499212188868637),(630,5030631864864080928423537819074694),(631,15101141148),(635,544999332425162777),(637,1261703),(638,864758206584176704),(639,67078129041467),(645,8154433764214355206280),(646,131956831346800),(647,11745411211),(650,9224493557421235150962),(651,75264524642111067210317939),(666,309521584070648515997811310680),(667,37783101264017565820608544),(669,132507124932784),(670,1121523315238314098),(671,129757875880050),(672,136903225057395),(673,118211527385203),(675,9224471039423031181426),(676,63229301415995),(679,549502383840616510),(681,1125997770021953587),(682,74962256293719261088104562),(685,4243192539750297198647),(686,563016481593212990),(687,436899747497443360),(688,5050916748227246654317405447618592),(689,136903694753961),(690,292766414593564689),(691,1121523865396904051),(692,121510196109427),(693,136902151110825),(694,9224489053819258683506),(695,1080930438875078768),(697,106115422855322),(698,1022423230030520473),(699,9150395803062139527283),(700,137455598067826),(701,1121523313761656947),(702,68727396483131),(703,127007150391410),(704,292764765259038737),(705,136355885293748),(717,5792975780659187466264),(718,9150666008039900545056),(719,8892402623948336414896),(720,71939498793112199188775054),(721,136353804116083),(722,136354877857907),(723,134155922456690),(724,1433714),(725,7986438199),(728,12483256435),(729,968360241749172248),(734,517974436394754110),(737,1116976280136065056),(738,75264487744117670493724786),(740,106115490029747),(741,74961739721824905826025586),(742,968379484745498679),(743,74959156763271189135605788),(744,9187559527530582114419),(745,118207097659507),(746,1116959785515597886),(747,65289816381322892860866696),(748,118761685409906),(751,563014831990071355),(752,4353895520541424107599),(754,702645114417717281),(755,75264487744115471537471603),(756,64878904459326),(757,136903359094898),(758,9187564043225643245683),(759,75566276405081222822559858),(762,136354006220854),(763,292766415130460189),(764,127558852329586),(765,4501550551669362114607),(766,436896997979717657),(767,102814673100915),(768,12885426239),(769,684600475513389088),(771,1007731),(772,14351864145614343323654),(773,7895909108658951815200),(774,14315123789751604543522),(775,9224214303453918412915),(776,58032903971529828295974934),(777,75264524597068473464062038),(778,9187523502581048737944),(779,8412728725739174199490),(780,11745312907),(781,15436013646),(782,119311172780147),(783,4624946526731039330177480918401192),(784,1035908187906162790),(785,1071983716719779975),(786,83571139043352),(787,1080944184179867760),(788,8412728724089973784721),(789,84122774093878),(790,702641815480746012),(791,8855446063959616782415),(792,1116972981198831736),(793,137454322860146),(794,596759037696458597663236849720),(795,4464630029828477083673),(796,1117015858930720855),(797,562985691509096496),(798,544971292731129894),(801,563003285842886688),(802,1071953480082710663),(815,475412500584520231465588883470),(819,684627416971264024),(820,107214866964595),(824,1035951623850614984),(826,16845856882),(832,616566985868173862585851461747),(835,127003996086386),(836,1044962122311000233),(842,516150),(848,132506654826610),(851,8781690612864720789618),(852,549504033309048879),(854,9187505493130475708561),(855,846779546363838579),(856,71939498793112749145948328),(857,864771402066083904),(859,436896997308817433),(860,8855473078960579854398),(861,80273610948686),(862,118210050777226),(863,8485894131059742130190),(864,9187577558973267247304),(865,80273610948698),(866,1008886590141939808),(867,12483674158),(868,6862891440529069260833),(869,1026919683100868776),(870,968379483135492160),(871,968391028141899890),(872,9187564043224099520687),(873,98967590600828),(875,1121528814205984944),(878,1008892084948238368),(880,1085473624812920889),(881,549502383840485438),(882,8855450581305018941555),(883,684600474909286448),(885,1080990362594361406),(886,549502383840280631),(887,2398355985748178763801),(888,8523364141538558345271),(889,1008889885924794401),(902,137996629033022),(909,9150593984536695742522),(912,8265109705263225643104),(916,118208037265462),(921,8486466149787955478592),(924,136905372786883),(939,63229301284926),(943,963826950475472910),(945,1126024165750882418),(950,14429839495),(953,1116998823077904536),(957,14429511795),(960,1116998273186873401),(961,67078129041462),(962,1013429223438630966),(964,66498742439656890058358936),(966,4624934147330646503405674399219864),(967,1085494515534741673),(970,864774697177841687),(986,37783433386475137605541914),(987,102265051529354),(1001,8264925050529462878257),(1002,1080969473349263407),(1003,508960089509019718),(1004,16108011631),(1005,1026942225639678146),(1007,131956831797359),(1009,16107135088),(1014,8412692696941886718105),(1016,1085498367449505967),(1017,549505682576826430),(1019,14832722058),(1020,614090803816416130059610947782),(1021,1026940026280878283),(1022,106114684625049),(1023,126453501845520),(1024,75264524673637914204905686),(1025,4501523518525920698394),(1027,106114214731921),(1028,10268819591),(1029,16107036726),(1030,8781686108716679946410),(1031,8486033761890248351766),(1033,8892357587952868188354),(1035,16644751479),(1036,16644882551),(1038,8855274860649027862560),(1040,72846193220876314833387662),(1042,118211527385238),(1043,4464621029226292305958),(1046,563016481593065532),(1047,9187491964736656015496),(1048,123709018415257),(1049,14429659278),(1050,14429667481),(1052,84672663699510),(1056,657604169670508590),(1057,968384431072116872),(1059,698125016411553834),(1060,132506252411081),(1061,1523835),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1066,869296995013394588),(1067,1008923974476701785),(1069,7084067673450014531610),(1071,117660630048832),(1072,80273610948662),(1073,106114617548957),(1074,9187505493132220842129),(1075,1117015863091470423),(1076,4169243410226689130510),(1077,1117015865775882297),(1079,4280162600086766542898),(1082,123709622001783),(1083,105560700477504),(1084,131954281144384),(1085,10336018579),(1086,12550611091),(1090,102814740168794),(1092,14430003350),(1094,7084360467906450227263),(1097,8412584594056007590023),(1099,2048111),(1101,14497112150),(1103,869292043183980590),(1104,75264524628598619060584605),(1106,1085494517078286505),(1107,75264524673637914204881096),(1110,131956831969391),(1114,102265050898493),(1115,1026926830530486443),(1117,105560565874735),(1118,105564794118208),(1119,130857387450534),(1120,131955691233424),(1121,68010047157495888950247560),(1124,118761685950611),(1126,74962293218737005958398120),(1127,16711983288),(1132,131957301846188),(1134,4611978786491785805853),(1135,9150454357554413928600),(1136,517946946456313882),(1137,136352328261805),(1138,126452159406151),(1139,118761685803158),(1140,126449877377063),(1141,123708548259985),(1142,10537320595),(1143,851282596570955932),(1144,8412683683694915371161),(1145,15101264077),(1147,118761685377159),(1153,55617118538808251510825103),(1154,1117015867252736089),(1155,55616786497414924738887814),(1157,4353827965996921970713),(1160,1116976274834137143),(1162,963853889651286094),(1163,463901001343385614),(1165,10335928343),(1167,463901001410535438),(1172,1116999922856960055),(1173,36876591447815424003498039),(1184,68009751991583457846370444),(1185,119311374540934),(1186,648567828726947869),(1189,1008911879311573025),(1190,7084252354570109820987),(1191,833234654902837280),(1192,4612217503663067455550),(1193,5608458770086332391440),(1194,6161892629037869097010),(1195,1035946675981140168),(1196,8412728726839155589314),(1197,9187505493132019597506),(1200,15436046438),(1203,557138306461838821665126088838),(1204,864770299802632225),(1205,4280162589091381600311),(1208,1008911879848984609),(1209,136903694622889),(1210,1228827),(1211,702645110793838625),(1212,8892357587952331268290),(1217,12953493680),(1219,10335953035),(1220,62871522186868501603516555),(1222,968380584526274698),(1223,299617156619161784526542594073),(1224,8855085723209110511654),(1227,35667112144808293027143702),(1229,75264524642111064458494120),(1230,126458870554720),(1231,15101296841),(1235,4169256928722756698144),(1236,7084252339176946802713),(1237,864758206584176687),(1241,123709823754385),(1243,12550643862),(1245,508960090381549647),(1246,864744460675186720),(1247,1121520016703504534),(1248,4464404833902378024992),(1249,132502896590993),(1252,8892402629997260972201),(1253,1121528813870252208),(1254,8412728726838417309849),(1257,900821639964467334),(1259,75566645394017988109516938),(1260,86321931640974),(1262,86321730297995),(1263,4612235510914348630090),(1264,2048241),(1265,15101239504),(1267,72542633429225173632286752),(1269,6826088037025628405894),(1270,106115221545105),(1271,1040428282691068039),(1272,126456320450662),(1273,72541305110532780097781788),(1274,463919145969901590),(1277,837768498281513023),(1278,1071952930192629902),(1279,1163291),(1281,16779190503),(1283,1261583),(1285,616566079062971041391935086764),(1286,1126006022265520285),(1289,562999985160208413),(1292,4353949547791886106646),(1293,1013426478417846350),(1299,7932942210597533524001),(1300,9261387053816065310918),(1301,8389615670),(1302,508942496047685664),(1303,1121520017039089872),(1304,990898032504709268),(1305,72846193360510446021918877),(1310,1121530463808970968),(1311,98967590600794),(1312,977349845126438992),(1313,86322065752118),(1317,75264524646614667106132162),(1318,4464643554371925893176),(1320,2048231),(1321,1121528814205984976),(1322,16779108527),(1324,1228939),(1325,120956816359563),(1326,106114483200145),(1327,106115490029721),(1329,8117522241875204046988),(1330,123708816728209),(1332,864790096045736000),(1333,118210050629785),(1334,16617195862012035674647215093927985158),(1335,15435948086),(1337,4612231017210325770269),(1338,1085497268072095913),(1339,123709488234649),(1342,1117025214175502509),(1343,4501537040870077489214),(1345,6936818043812565958802),(1347,11745337483),(1348,14429593735),(1349,132504104665233),(1350,106115020071065),(1352,84672462856327),(1354,8855306451275415355536),(1355,1261591),(1356,221207),(1359,132504104689837),(1362,1121528813870252205),(1364,8781695141208057561256),(1365,132504104665263),(1368,1121528813869990061),(1369,118211594018951),(1371,517963990832963606),(1373,563003285641281568),(1374,1013429227600052344),(1376,4464404830053214715921),(1378,1040450275608019079),(1381,10268844167),(1383,8892357587952868163778),(1384,9187505488733838868674),(1389,12617998475),(1390,4612185971318447603792),(1391,1117025214175879373),(1393,136903225057464),(1398,9187564047073933918377),(1403,4169256924873861890073),(1404,7379494858986439647366),(1407,1121523315305160857),(1408,106115221594269),(1409,517946396499173398),(1410,9187564041576979857602),(1411,1117025214175510701),(1412,8264843959346414444571),(1413,14429937811),(1415,4243165518152532975645),(1418,1071962825931726990),(1421,11745280145),(1423,15034196169),(1426,1116975727226069046),(1428,1085474174569488529),(1431,8781519470032237764750),(1432,1035951066040360999),(1433,68725987057718),(1435,544988887400505424),(1436,8412728729037172129949),(1438,869298643206905910),(1440,6309281904905026920462),(1441,14429692051),(1444,16779190447),(1445,75566645439067178522755244),(1446,508942495779250208),(1450,66498447057536491931697290),(1451,1121530463808970936),(1452,869296444452053046),(1453,837768498281513018),(1456,8154023897061214609437),(1459,8265109701964690702432),(1463,71938244391981243870298246),(1464,118207634554970),(1466,1008859097183248413),(1467,14429569159),(1468,131957301944492),(1469,96217066496016),(1470,5608490317826732245016),(1473,15369437304),(1475,3837386685927263756335),(1477,37221913377809567359270082169905995814),(1478,37887480772766443021092091777892057224),(1479,8117414168678488023180),(1480,8781690634858845749391),(1481,117657945956491),(1482,11745280135),(1484,10067550355),(1485,85769491177500),(1486,126456723005504),(1488,963872585308897422),(1489,10537255051),(1490,15435948122),(1491,11745304711),(1494,6494042137350315819142),(1495,123157785567328),(1496,71939498851661743459262606),(1498,864787345521631296),(1499,1085464278964977830),(1500,1116991675178483832),(1503,864793943195304000),(1504,8892199930625599651856),(1505,589329282504815953986223947910),(1506,8265006138415116664865),(1509,1035945574924869696),(1510,9224453031622396706988),(1511,1121523863517593781),(1513,126452091969575),(1514,1008891537675518010),(1518,8781686103768810496168),(1520,1080969470195269664),(1522,126456320417850),(1523,68917073748281861346967709),(1524,7158142929604531273862),(1526,124806650757288),(1527,1026919682631073959),(1528,1433723),(1529,6510321742),(1530,15033393248),(1531,977349845126438944),(1532,123709555376284),(1534,1080990361923018823),(1535,1116961434917298230),(1537,136354877866095),(1541,1040437628540108969),(1542,1013428676367556761),(1545,851249057170874460),(1546,136904298914000),(1547,118207634554904),(1548,83570467921944),(1549,810742502202212376),(1550,1026919682631098536),(1551,98967590600782),(1554,644071375254183978),(1555,136905372475561),(1556,8892375605650314870952),(1557,9187564043226314031272),(1560,1008905284121591904),(1561,702645114417979425),(1562,66498447197157976588845200),(1563,517946396499173414),(1564,1008911880117420065),(1565,810742502202146832),(1566,1035926881885814886),(1567,977349845126135840),(1569,549472143847866394),(1571,1080969470195408960),(1573,8855274878243026100282),(1574,1121520015294005401),(1575,972892429752672403),(1576,16711983320),(1577,106115489980561),(1580,10268778631),(1581,9150688561780017922200),(1582,106115489964177),(1583,4464621008333423632416),(1585,8486367013419199496214),(1586,1126006572088516765),(1587,8154433775209471484040),(1588,4612203964823819755546),(1590,10537345171),(1591,797193762584780814),(1592,11745312913),(1593,9187514500331542864072),(1594,4169428084752130891790),(1595,10537279627),(1596,1126006572424061085),(1597,8486150840086859743246),(1598,1049465171041722536),(1599,562985691509096480),(1602,9187505493131415535773),(1604,8412728726287990104209),(1605,9150593946049359388705),(1606,2048175),(1607,698125016478736434),(1608,4612230989720387510304),(1610,8412728728487013326993),(1612,1121528813870096557),(1613,1121528812863561843),(1616,4501523500931586908186),(1617,136902151151773),(1619,117661771554950),(1622,74957828543627195104747552),(1623,12885909568),(1624,123152752181295),(1625,15435948079),(1626,1121528813870227601),(1627,15369683055),(1629,1121528813870227632),(1630,15436791927),(1633,4464643554371925901368),(1634,137454323122290),(1635,8264843959344669401113),(1636,16107036719),(1638,864770297587687439),(1639,79171347521552),(1640,1008927826593251472),(1641,8412728721890346549405),(1642,4612231017209520439343),(1643,837768498281513083),(1644,1121528813870317752),(1645,130857454854339),(1646,4612231007314721300512),(1647,131953878589552),(1648,130857387450542),(1649,977344347165614102),(1650,689133765914607694),(1651,702640713217089569),(1652,84672664182919),(1653,7084256871918599192640),(1655,9150395803062139101241),(1656,4169401059855294529565),(1657,810742502202245148),(1658,1080962878159519856),(1659,4612231007314721300560),(1660,959382729375531144),(1661,10201554968),(1662,1085498367650832557),(1663,1026919682966642856),(1664,9187491977385200500881),(1665,15436013683),(1666,68917073689722417646280845),(1667,869296444452053111),(1669,5755929149780385038364),(1671,4612231017211802140719),(1673,9664684048),(1675,1007670),(1676,106115422855313),(1677,8855301930079440609313),(1682,12483256374),(1683,16643973175),(1684,1116976276981882958),(1685,9150422813660022513722),(1687,1116979029653635192),(1688,54408008319310178454085665),(1689,1117024656970113136),(1690,1116978477548707933),(1691,136902151053457),(1692,963853891463290969),(1693,869293696008462448),(1694,79170877382671),(1695,702614873418506265),(1696,702645111263707169),(1697,684626314707836961),(1698,7932780074412939157537),(1699,16174211127),(1701,1892539),(1702,4612194978517702271008),(1704,7896044216647773003834),(1706,53198934853679317580349574),(1708,132504104575133),(1709,10537320587),(1711,1974459),(1713,4612231018861271253048),(1714,6862873421734660751393),(1715,3800421136337515962385),(1716,837748703783444496),(1717,102264246067216),(1719,9150598488137800417432),(1720,74962256266689966742110352),(1721,9150269675880737071126),(1723,4612231017210325721117),(1725,837755300987248698),(1728,8412728721890614984857),(1729,8892357587952868016281),(1731,4169428079254035374094),(1732,4169428079254035619857),(1738,15436054639),(1739,1532079),(1740,445710404151649353266199224349),(1741,1080966173405634672),(1744,7084337934513203847201),(1745,4612208489316584267835),(1747,7084391982655930638369),(1748,102814740168732),(1749,1080966725309087856),(1750,837749804301860987),(1751,105565599522880),(1752,136351925100664),(1753,1116995522328051832),(1755,6862625694617493258272),(1756,126456320352314),(1757,37783433390982034291654685),(1768,118209245290641),(1769,136904567431383),(1770,14497276099),(1772,684613669787197518),(1782,44131105699797613446176793),(1784,136904567160984),(1785,1116998822272499864),(1788,8412728726288393060509),(1789,117657945882758),(1790,1080980472493310064),(1791,4243142982560129671193),(1792,4464630027627574779929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576621 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14942de857f160d 0x27ac36a83c30dfa 0x142c1498b5900da 0x1f6c1c38c0d0076) (w 0x1c3c34a86fb0e0e 0x3840308833075e 0x15402987111456 0x53431583750e02)) (q (w 0xfc32381510cd6 0x1a2c0ee83f70296 0x27d41aa87088077 0xe3420880190dfa) (w 0x34c01d8d81092a 0x1c1c419814d075e 0x191c0a8866b0df6 0x1a2c0ee83f7007e))) (q (q (w 0x2b7c6c3870a8077 0xe341c0853f0e12 0x6421883af0dfa 0x1bec3838d81092a) (w 0x191c0a8866b00c2 0x1a2c0ee83f7007e 0x162036c03b00e6 0x38442086fd0a4a)) (q (w 0x16e45fc842101ba 0x303404c87110d2a 0x1bec03687db0076 0x19ac03088170e0e) (w 0xfdc01f864702a2 0x40e380868b03ba 0xfd407188c31071 0x26428582930206)))) (q (q (q (w 0xec03687db181a 0xfc32381510cd6 0x1a2c0ee86fb0e0e 0x177c37a403b87ee) (w 0x864184403f8e22 0x1c4416f82830d2a 0x1b6345803b0dee 0x1f40508047130d)) (q (w 0x2fe464a84210c56 0x1bec38085b90f0a 0x1c440a9866b0e0e 0x56c38181570c8e) (w 0x1b4345803b0dee 0x2c6c13b86d480db 0xef4385806d01f6 0x1a541418785092a))) (q (q (w 0x1c4438085b905be 0x55c32381530cd6 0xec37b815b0e06 0xfc41b7406d8d16) (w 0x17ec38740fb867e 0x67c0b380910e12 0x14745d685bd0daa 0xebc385814b00a6)) (q (w 0xef404f80990c56 0xfbc4f180fb0946 0x23ac34a83e907c6 0x1c4438085b9192a) (w 0x56c38186fb0dfa 0xd401c806d0e0e 0x54c33581570c8e 0x14e345803b0dee))))) (q (q (q (q (w 0x3f40a48393007d 0x14c5fc802d10ea 0x56c3818701006a 0x54c33581570c8e) (w 0xfe345803b0dee 0x18ac4308b990209 0x54c335807d0102 0xec37b81570c8e)) (q (w 0x14e01f806d0d16 0x2463ed8c670c51 0x14c0488d050145 0x191c64a806d007e) (w 0x54c0ab87030cd6 0x1a2c01d86f702b6 0x41201dc6fb0e0e 0x33a4430403f8c56))) (q (q (w 0x52a029c12b018e 0x2182036c03b045e 0x31c048c07d0102 0x1b403e803e813f) (w 0x27e01d806d013e 0x118c59e8b8d0281 0x1bec38382930532 0x3ee08080ff0076)) (q (w 0x28405183b50491 0x3f45a1809081fb 0x1ac07d88e31636 0x1c1c21584370fda) (w 0x27c07f803b0df6 0x23c13682ee8207 0x26dc08a81470272 0x1bec383810101fe)))) (q (q (q (w 0x272047c09f0076 0x28c07e87db03ca 0x23c58d80910142 0xec37d8707067e) (w 0x23e04f810101fe 0x205c4db8d2500b1 0x1c1c047809d887a 0xb401d86950df6)) (q (w 0x23e081809f01fe 0x1c1c047806b0139 0xb401d86950df6 0x23e081809f01fe) (w 0x23c5ac806901f5 0x41a034c09f0076 0x17c034862b00a6 0x4ec01d40538076))) (q (q (w 0x1bd416b8308811f 0x1a540508219136e 0x14c04f82830e22 0x31c048803b011e) (w 0xec034808f020e 0x1bdc06a809e80a7 0x21ea029c03b00a6 0xd401d80911486)) (q (w 0xfa01ac06d00a6 0x2cf43fe8a5b0366 0x2d6201fc03b062e 0xfe01d803f1462) (w 0x21d437e8d1702c9 0x1c0c06484910e16 0x1c1c01f86f702c6 0x191c01d86950df6)))))) (q (q (q (q (q (w 0x1b8c273403f806a 0x1b5403c8d870e12 0x16e4315851d150e 0x1c0408386fd075e) (w 0xda41af836b1086 0x2ce438584411062 0x1bdc0b187030192 0x1c4434a86fb0e0e)) (q (w 0xfc01a86470076 0x1c242ae84e680a7 0x1c3c43186d50bf6 0x43441785b916b2) (w 0xda41af836b0e02 0x1c2c1e283c30a3a 0x14c01d87110d2a 0x1c1c37d87db006a))) (q (q (w 0x1a637e803f070e 0xdac0868d5916b1 0xec03480c90782 0x1bec3ed8053006a) (w 0x1a601f83870e0e 0x139a036c4691b01 0x361c4a187090af6 0x2cdc385810d0e1e)) (q (w 0x1ff412081b50366 0x11409c8b3d0532 0x2e8c41c883500e6 0xeac22b8003022e) (w 0x1a403687030dfa 0x1bec01d803f00a6 0x23e01a86470e0e 0xa740108041088d)))) (q (q (q (w 0x2c7c08281070842 0x21840a4814d0036 0x1b4636808f0c56 0x1c1c01f805300d2) (w 0xeba010c03b0df6 0x1c0c3848cf7158a 0x124438583bf0bf6 0xa7408081770e1e)) (q (w 0xd434a83170632 0x21845d386d5019a 0x84097812d018e 0x1c0438881491456) (w 0xeba01fc03b0c56 0x10c41cf84c10d7e 0x1c0c24884930032 0x4bc01f86f702c6))) (q (q (w 0x1b5403c862b0292 0x1bf401a8647174e 0x31c4308025004e 0x18ac0a6803b0042) (w 0x15fc2c78384804b 0x361c384804f00a2 0x1c2c09a8a830dea 0x58c38180c90922)) (q (w 0x31c06686fb0e0e 0x149401a864700f2 0x3e441c8a870daa 0x52c02780210292) (w 0x1c02013c03b022e 0x1c240b3858f12a2 0x904381870b1b0e 0x142c18d8b3d0922))))) (q (q (q (q (w 0x3dc01386f7062e 0x52441c80f501f2 0x45c36a80790a4a 0x1c4434a8025150e) (w 0x8401a86470076 0x1c1c66940218dfa 0x205c22240258df6 0x1bec38386ad0592)) (q (w 0xb401d87110d2a 0xd640b8782804f 0x1bec3838be7015d 0xfe016803b0d2a) (w 0x1e423f85a70e11 0xac40de8bb70daa 0xf8452d8b55021e 0xebc62d86fd07da))) (q (q (w 0x6440983b1159e 0x267c17286f50356 0x15ac01f8493073e 0xc641698b3d0636) (w 0x1bec01d87010b72 0x57437b87110e0e 0xfe010866b0c8e 0x1fcc029c5f90e11)) (q (w 0x15ac387803f0e16 0xc6c59e81ab0372 0x1bdc00c86950632 0x191c38085b902ba) (w 0x1c4401d80210cd6 0x59c2fd8708807f 0x1dcc59e822d0daa 0x16e400c86950e1e)))) (q (q (q (w 0x1c2c388803b0e02 0x57437b803f02ee 0x8433580270c8e 0x6946c383de80d3) (w 0x1bf4230822d0daa 0x10e459c83af04f2 0x1c2c034843f085e 0x57437b803f02ee)) (q (w 0x1c1c00c80270c8e 0x84335803b0df6 0xfe2a08df8804f 0x6a46c34069892a) (w 0x1bf443183af0daa 0x124430a86470082 0x1c2424a8c7d0d5a 0x8437d8069062a))) (q (q (w 0x11840f4870719fe 0x1a601d802712e6 0x124403488a10e15 0x9c01d86fb0e0e) (w 0x8b4020849a80d3 0xb4c59e8133105a 0x115c0ae86f70ee6 0x3224248870f0c8e)) (q (w 0x1c4437d870700d2 0x9c010866b0076 0xc64169846e80d3 0x16e428e815d0dee) (w 0xee438086fd0c8e 0x124424a84571672 0x1c4434a86fb0e0e 0x1c3c010866b0076))))))) (q (q (q (q (q (q (w 0x1242036c069004e 0xec37d87071466 0xc642b58b3c811f 0x3224323815d0dee) (w 0x19ac01d86fb0e0e 0x23c385806d0042 0xd2013c02700d2 0x1dcc1728d250e52)) (q (w 0x57c32384630056 0x1c0c0b086f70076 0xd6010866b004e 0x6ac01a852100a5) (w 0x2cf418d81b90dfa 0x191c231802b0ee6 0x58437b803b02be 0x8433580270e06))) (q (q (w 0xd4599882c806b 0xac3b9870f05a6 0x57c37b864708c6 0x1c44013870302c2) (w 0x9e010866b0076 0x19ac0b089830ded 0x191a015c0270042 0x260c37b815d1912)) (q (w 0x1c1c01587030032 0x84335803b0df6 0x646444035804e 0x5740b086470e06) (w 0x19ac01d86fb0e0e 0x14742ae40538042 0x2ce41db86fd0e16 0x1bec3838491092a)))) (q (q (q (w 0xa5438787110d2a 0x1bdc01d82eb062e 0x1a600c802700a6 0x8cc3858d0f0da9) (w 0x1c0c0af86471782 0xc5c14a870f00d2 0xd402986f705d6 0x19ac01d87110d2a)) (q (w 0xd601381830042 0x1a542dc8a7f0df9 0x328c39488170e22 0x914385803b004e) (w 0x58437b815f0c8e 0x1c0c01580210cd6 0x205c243402b8e02 0x1c1c3948c8900a7))) (q (q (w 0x9c65186950df6 0x16a2034c02b0076 0x185c0294035806a 0xd4166861f1092) (w 0x1a461a8b3908ce 0x328c580826f084a 0x1a5437d870705d6 0x61c0c180210076)) (q (w 0x1c042dc802b004e 0x1ab402940358e22 0x57432382c91912 0x1c1c01a80538dee) (w 0x19ac01d86950df6 0x1c042dc802b0042 0x1c1c02940358e22 0x19ac01d86950df6))))) (q (q (q (q (w 0x1c042dc802b0042 0x9c01a89830e22 0xb2435685f48043 0x9e38386fb1912) (w 0x206400c88130aa9 0x10b438386fb17ce 0xffc1d0402b902e 0x205c40c84270056)) (q (w 0x1602015c0190e0e 0x1b5401086f70522 0x17ec1728d24806b 0x204c3858695059a) (w 0x112464686d5006a 0x191c37d8707067e 0x64145870f004e 0x25643af40358e12))) (q (q (w 0x267c2498035073e 0x1c2437e86fb0e0e 0x1cc0d1839c806b 0x34c06b814d0bc2) (w 0xd741d7834d13ea 0x1aac3828b3917ce 0x104433586fb0e0e 0xac01a8701005a)) (q (w 0x1bf400c81670e12 0x1e464686d48057 0x64145802b005b 0xae01386470dfa) (w 0x1c0428e85b90f05 0x119c4bc870b0e22 0x1c1c37d84910dfa 0x12dc0204035892a)))) (q (q (q (w 0x2764430403b902e 0x1e436a8ba7150e 0xec01a405380e6 0x14fc38440358922) (w 0x1bf4029803b9b0e 0x1c2c1d7837f0712 0x11040648431004a 0xd400c802b139a)) (q (w 0x9c32386fb0e0e 0xfe453683fa804b 0x1cc03a814d01a6 0xae35587050076) (w 0x5c015853f1979 0x1c2c53183af1486 0xec41c4838b0dfa 0x10e43ed87fb06fa))) (q (q (w 0x1044221842f12b6 0x9464280270c8e 0x5e38386fb0e02 0xae6c3828b0059) (w 0xebc01584e70e11 0xd7c37e80410e16 0x124459c88a106d2 0x32140138647002e)) (q (w 0x5e38386fb004a 0x321400b8019007d 0x5e37d8707004a 0x35aa012cc8b0e81) (w 0x9e6d78baf02c6 0x1c4c346815b0e3d 0x1b5c1158c2a8057 0x181c161402d8302)))))) (q (q (q (q (q (w 0xee0ff8734806b 0x16201fcb090f25 0x359438f40538606 0x31dc54486b280d3) (w 0x3514362406d9686 0x2d9a03acb77029a 0x584663408f81ce 0x2444d487368123)) (q (w 0x54433b4091839a 0xc6a04ec6550d2e 0x33ca04fc0a1036e 0x1922057cc3b02b2) (w 0x1a8a063c68d02b2 0x12ca066c66102ae 0x1bb425940d58c0e 0x149430086f701aa))) (q (q (w 0x3563988bb50db2 0x35e36c852509f9 0x3d60278051091d 0x3d406b85910afd) (w 0x14402786f7177e 0x1cc45da80d50d66 0x35c48f873a81af 0x1acc03e87d50dee)) (q (w 0x14cc5da86d901aa 0xe7c24540d580e6 0x1c0c0108c3e81af 0x2aea00cc7110032) (w 0x3d638887030042 0x1d0a07bc2371975 0x25a4667845902c6 0x2246d086c481f3)))) (q (q (q (w 0x147439340fb810e 0x3fe317877081fb 0x1a52081c3bf0911 0x33743be41078606) (w 0x15c427b410d8efe 0x163c58789f28257 0x1e842ae879e825f 0x1a0a099c0d9156e)) (q (w 0x4d6339868519aa 0x4e63be83a509ed 0x4d407a81330a4a 0x1c0c6ff871e81eb) (w 0x113c1ca8adc8267 0x58c3594135879e 0x41209dc0150d8a 0x24543b84037806e))) (q (q (w 0x67e4a9865682ef 0x336451e82711335 0x6b20d1c2310456 0x355405380710672) (w 0x1c64f7821503c2 0x29e45388011935 0x1fc10984c700e1 0x8cc042809513de)) (q (w 0x352c12840718a62 0x214c6bd8450834b 0x16d438e872d079e 0x620d4cba7021e) (w 0xc5c2d782d311c2 0x31a435141ad853a 0x6b60d6870f0fa2 0x6d618b827510a9))))) (q (q (q (q (w 0x6d4149829d1771 0x33ca0d6c25d035a 0x6d614986d31b32 0x259c02e812f01fd) (w 0x241c069858f19c6 0x1c02097c6c704ba 0x143c0c7812f1432 0x241c06980b50246)) (q (w 0xc5c555885504e6 0x163c0d681b513da 0x9745d3810f0b6a 0x6345e1412f8d8e) (w 0x2a342ba811718da 0x2e9c298825d025e 0x436381a50352 0x25343a1412f9a96))) (q (q (w 0xcc4fd41a5916a 0x6a60c481850316 0x1c8a0d6c10f1005 0x12a4017888d024e) (w 0x6240c58185095a 0x12a42568126805f 0x6de16b87bc836b 0x12bc254828b0a8d)) (q (w 0xbc02c41dd8686 0x7fe141830883d3 0x33ba116c5210ee9 0x6140c58283119e) (w 0x110c628422f8312 0x16e43de42419be2 0x162c0f442498f2e 0x9b638382410f76)))) (q (q (q (w 0x146411684cb0f61 0x1b4a137c4ab0952 0x10c425142718aba 0x9b6124826c84f3) (w 0x6240c5824d14d1 0x1ec45548707005e 0x61425484ab045a 0x9b465b826d0a32)) (q (w 0x365c61b8722855f 0x29a4117870703ba 0x9bc0c781890316 0x12ac11687b11552) (w 0x9b428c81850952 0x1c8c0db84de83bb 0x2aa415781dd0576 0x9b428c822d0f62))) (q (q (w 0x12a438382410f76 0x62c0c28a690956 0x76a0dbc02f0312 0x93c31941dd9992) (w 0x7a612481e8845b 0x8dc0dd81630cb1 0x14ac2a2853b073e 0x1e9453484ad0956)) (q (w 0x6240c286d3036e 0x1dd2117c7970316 0x1c1a120c1db0a4a 0x9040f4826d8b22) (w 0x2e0a0f4c22f005e 0x65413d863d0506 0x76c6148c3d0b2a 0x29a425584a91692)))))))) (q (q (q (q (q (q (q (w 0xbc0c4818b030a 0x19d4319824f0e0e 0x2b466241e983d2 0x902056c18b0c66) (w 0x1e5a120c02f045e 0xbc3dd858512a2 0x61436981b70f4a 0x233a0dbc18b0312)) (q (w 0xb5c01781b703fe 0x6240c286d314d2 0x8645a5828b0316 0x1c8c25684a90a76) (w 0x904117818903d2 0x10dc6f841b78a4e 0xe1439141e998a2 0x30f428d854883ff))) (q (q (w 0x62c0c281b70f66 0x33ba117c7230312 0x12bc13d82830b5a 0x6240c2802f14d2) (w 0x14b4265818f0316 0x95438384a90956 0x8be11787230e0e 0x8bc056c28b0159)) (q (w 0x8bc13680ac845f 0x1e1c0f487ba815b 0x7a638385970b16 0x76a056c1b50159) (w 0x6dc3d980ad0d52 0xbe124802f03d2 0x11643d984111375 0x1e5c6a38c510eea)))) (q (q (q (w 0x1b4c383858b0f76 0x2b60c58189030a 0x76c55485231879 0x6240c284a90316) (w 0x1fc401741b58956 0x14743ba41b78be2 0x17c40da81b70f66 0x6140c5818913f6)) (q (w 0x7a40ff828a83d3 0x233a056c5c7015a 0x6d20f4c02f053a 0x12b42548519024e) (w 0x7fe1248058836b 0x104424241b5836a 0x31441d48a40845f 0x162c3dd87750f2e))) (q (q (w 0x6240c286d30e0e 0x6a40da42418316 0x29fa0dac7b30482 0x335c4fd87b30482) (w 0x6d40c2818b0312 0x9141e041b58eea 0xd0419e85450a76 0x6d424084ad0956)) (q (w 0x6241384241805e 0x9ea124c18b030a 0x162c0568249045a 0x6242948c3d032a) (w 0x76c383818b030a 0x8b60da82410a56 0xf0403c8c6f0a99 0x12ac1a0833d0cb2))))) (q (q (q (q (w 0x30f42408707095a 0x62c0c481850a52 0x6d4120852b0dd2 0x1eec141822c8493) (w 0xc0c28c81e91516 0x6d4120852b0dd2 0x7a6124802f0e0e 0xc6434d82e50e45)) (q (w 0x10441e983cd186e 0xa9413d8c51049e 0x2b425784a90506 0x1b4c1248245032a) (w 0x6242948c3d0b2a 0x1ba4181818b030a 0x1c1c0da82410a56 0x2b60f4867b005e))) (q (q (w 0x2b45c1828d0459 0x1ba418181e90cf6 0x1c1c120852b0a32 0x2c0a056c775036a) (w 0x7fa0dac8e108e2 0x6a40ed87750a4a 0x1e1c6e987ba83d3 0x1e9438385970b16)) (q (w 0x1c3452a422d815a 0x90611681e90352 0x8b40f481b71691 0x9042188956836f) (w 0x156416983c90ee6 0xa2c12a85770552 0x1b4c3918cd70f2e 0x12a40c58127191a)))) (q (q (q (w 0x12b40c48185067a 0xbc11681e90e0e 0x1ecc28e8dd30f76 0x1dd405687a5036e) (w 0x2b60698b1a805f 0x32dc11681a903fd 0x22d4389402f805e 0x12243c94127834a)) (q (w 0x33e0678be4830b 0x191c38082630d15 0xb220c4c7030e16 0x218c358418b805e) (w 0x27220d2c02f0a56 0x7ea0d4c1b90a22 0x6de65981f9058a 0xd1207ac10701e9))) (q (q (w 0xbc3fd4107805e 0x7e6017895883d3 0x25e20ffc02f0ff1 0xbc008422d805e) (w 0x36017800c8023 0x145a003c02f000d 0xbc5684241805e 0x9b601788128493)) (q (w 0x10f2137c02f159d 0xbc5254271805e 0xaa601788f084f7 0x18a2157c02f0d95) (w 0xbc35842c5805e 0xbbe0178bb08593 0x307219ec02f1909 0xbc5f34341805e)))))) (q (q (q (q (q (w 0xd160178b388687 0xed21a4c02f1041 0xbc2d04355805e 0xd7e01785ee86bb) (w 0x3221b4c02f1415 0xbc30b40c9805e 0xdbe0178cfe86d7 0x224a1bec02f17dd)) (q (w 0xbc3564381805e 0xe860178680872b 0x334a1dac02f1335 0xbc45b43c5805e) (w 0xf3601788648797 0x360a1e9c02f1609 0xbc08843df805e 0x71601781c48223))) (q (q (w 0xab2142c02f0509 0xbc45042ad805e 0xfbe017878c87db 0x9ba017c02f0345) (w 0xcd419f8339068a 0x9be14583e48347 0x8d412e8a8d0349 0x1b445588368834b)) (q (w 0x24aa1f2c529046a 0xfc619183250c0e 0x1c521fbc1670b22 0x277a1fbc3f71a96) (w 0xfc21fcc3230642 0xfdc20987590b2a 0xfc41cc871487e3 0xe6425d86da8733)))) (q (q (q (w 0x1d642ca8325063e 0xc7c25d439987ee 0x1d642ca8325864a 0x14e28f805287e3) (w 0x181c2c883990eba 0xc943ac43f78db6 0x1da42dc874c864b 0x1d7402986da87f7)) (q (w 0x66c26040538732 0x72c0b8834106ae 0x96c083838303a6 0x1d2412c853d0a2a) (w 0x14c2c585970eca 0xfc42e3831d080a 0x66e36d83f707f6 0x66c36d852d0649))) (q (q (w 0x1654296875884b7 0x30520cdc19b04b6 0x1f5c1cb8751073e 0x162c3b28321063e) (w 0x1b6c1cc875d0a3e 0xc762e0805884b7 0x1b6c181851f0e9a 0x96c38a83990eba)) (q (w 0x165c029425b8336 0x1d32029c25b0e92 0x66c38a80530b82 0x2b423e40538e8a) (w 0x146c27f40ad80a6 0x212c1cc875d0eb2 0xaec029419b8e2a 0x2b432640538336))))) (q (q (q (q (w 0xc8418f8397075a 0xe643ae87590a36 0x16d452880530e8a 0xc844ff845480a7) (w 0x1cc029874d0646 0xc7c3a2851d073a 0x14e1cc875d0642 0x14c2ed83f90ed1)) (q (w 0xc1c51740ad8e9a 0x178c190831f0082 0x16442cb87490e8a 0x2b43a8858b0eca) (w 0xb5425c405380a6 0x66e1188214815b 0x6ba029c0530df1 0x6640cd42318a5a))) (q (q (w 0xb14517419b8a62 0x3a4073884e84b7 0xc0e30385d485ab 0x2f72183c1df0681) (w 0x58c327431f8302 0x7e2190c7530e5e 0x344c191c4911366 0x1a940aa81510f5e)) (q (w 0x1f468943258ed6 0x5240a5815d05aa 0x1dac63c81190e86 0x104192884b0b6a) (w 0x239420d43258c0e 0x1f442ed83250f22 0x1b4c025856a8707 0x34641c180b913c2)))) (q (q (q (w 0x31e435281511a26 0x212c19285b50ed6 0xe0a025c60702ce 0x5743528d13072a) (w 0x59c025874302a6 0x1d0a025c6070ed6 0x5540b086a518f2 0x16d43b5804b0f5e)) (q (w 0x20644d5404b9096 0xe0e0f987df060a 0x26aa1cbc1f30d71 0xcc1284305860a) (w 0x472128c0590067 0xeac0cf411d8066 0x13720cfc60b0602 0x1cf21ccc9cb078e))) (q (q (w 0x1540d3439d8466 0x74c296857f080a 0x69e291825080ab 0x5ba0e9c4e50f15) (w 0x1f220b7c0330a4a 0xcc37743f18ade 0xfe601986ea87ef 0x17621fdc03309c9)) (q (w 0xffe6938591086e 0x1a7c3cd845f0f95 0x1e6a212c87b022a 0x9e43c544399006) (w 0x43c3ec86870872 0x146d58cdf017a 0x74a21cc42510f6 0x337c05e843904f2))))))) (q (q (q (q (q (q (w 0x1c2c43d80051b56 0x1a9c3ec41d38066 0x200c02c84398a32 0x337c087879b0b2e) (w 0x1a1c075443d8066 0x1f2c23287c8887f 0x1e2c21f8409086e 0x1c9c05e80dd087a)) (q (w 0x45434f80051b56 0x1ea4212870b10f6 0xa2c44b41d383a6 0x19fc23b870a884b) (w 0x10943c583cf03a6 0x4ac3e5443d8f36 0x1e22220c67f0f16 0xcf446085d1070e))) (q (q (w 0x1c2c00984410f92 0x109421e87a9022a 0x31c40ee443d83a6 0xcc08a843d0883) (w 0x11060198440887b 0x110405a8b1b03b9 0xa1c2fb41dd8066 0x11040da873c8883)) (q (w 0x1c2c32e81510226 0x2dc0b787788227 0x120c08987270292 0x1e2c21e869f03ba) (w 0x1e6c0e9867f084a 0x1c2c06c8112816f 0x77405b8dab0e4e 0x143c5843d0d3e)))) (q (q (q (w 0x10940e9867f0f36 0x238416e87ca816f 0x2d0c0a4869f021e 0x1af439380e7084a) (w 0x76c38580b70016 0x1e6a05bc0331992 0x1c2c2d58033063a 0xcc4c74113816e)) (q (w 0x2dc3f1805882df 0x165c38540598066 0x44c3938b0b0f16 0x1f8c128405980b2) (w 0x44e01984de816f 0xf0a0dac1670fb1 0x23cc57184a5058a 0x110c14e82d9092a))) (q (q (w 0x77601981fc83b7 0xc3a0fdc03303f5 0xcc18641fd8066 0xc26019830885b3) (w 0xc2a13fc03304fd 0xcc140430b8066 0xc3601989c08503 0x2372187c03312a1)) (q (w 0xcc2ae431d8066 0x10f60198a7e884b 0x1582220c0530c11 0xcc02144458066) (w 0x14e029816a8087 0x1fca0b5c0331321 0xcc4d344478066 0x113e01988688893))))) (q (q (q (q (w 0x2e2a22ac0330b79 0xcc4f344618066 0xe46019839088c7 0x1ae2237c0330d51) (w 0xcc2e744718066 0x596019816488ef 0x9da0cbc033032d 0xcc2ea42778066)) (q (w 0x936019824c88fb 0x153a0dbc033036d 0xcc2f444878066 0x12ae01987568953) (w 0x1bb21b1c03306c5 0xcc18144ad8066 0xce01983968607 0x14343f182bb08e1))) (q (q (w 0x1464128439782ce 0x12be074814888e3 0x13221adc16706b5 0x94428c87d9097a) (w 0x120437944038806 0x12e629789fc8967 0x293220dc5890835 0x14b435344bb8b12)) (q (w 0xfb61f683d2897b 0xc7a203c58d080d 0x161c0b7431f8a5e 0x13062c9899682df) (w 0x4da230c51d08c1 0x216c38941378016 0x33e44e981088993 0x9421f0c3e107ce)))) (q (q (q (w 0x149412844cb9096 0x14042f8850489bf 0x139e145876289cb 0x1302243c607090d) (w 0x1a1406c87911a72 0x74442744c18f22 0x1dc5d3814d01ba 0x1cc25883ab1ace)) (q (w 0x13043c883ab08fe 0x14743e544b18e22 0x13f66ca82508983 0x1c442c883850e59) (w 0x45c09081d1097a 0x1d0c2b2866289ff 0x14743e5889f046e 0x30c10c877f09fe))) (q (q (w 0x48439681f30a5e 0x122a061c1170d4a 0xbfe04682ff02c6 0xe6626d802f0731) (w 0x942245ccb304a1 0xf2c16744ff9b72 0xb3e08c8a0d05ca 0xf2e32d815f0cf9)) (q (w 0x32ca125c24b0029 0xa34339450182ce 0x13cc344428d8efa 0xa940dc8c0b14ea) (w 0x19f411a831b1306 0x13ce292852100ee 0x260c2a581b90549 0x942282c52b0636)))))) (q (q (q (q (q (w 0x162c21e867f09e6 0x12040e680210d06 0x8d4282450b99f6 0x35644c18c3a8a0b) (w 0xf2c32e8199046a 0x30cc32885210a3a 0x57c076848112e2 0x27bc263814a8a1b)) (q (w 0x84c4c18b9d0e5e 0xd2228ac0850a32 0x2e7468d872f012a 0x1474042816101da) (w 0x66454587be8a2f 0x72416445338356 0x84c28a85170a66 0x143404281610a32))) (q (q (w 0xe7228ac51d0a42 0x1c40a5439d846e 0x1454348868f0d3a 0x3b4290851d073a) (w 0x1434042816102aa 0x514098841c80e3 0x7c01487d90142 0x7e1198085033a)) (q (w 0x260c0d583690549 0x8cc00f81e10636 0x34fc39880850a32 0x584076850d00e2) (w 0x8cc43b839c803f 0xa628c8085042a 0x7c014815f0ca1 0x2d0c653407182c2)))) (q (q (q (w 0xb240448b7b114a 0x8d42828983042a 0xf2c32e82bf07ca 0x30cc03885210a3a) (w 0x120400f802912e2 0x5840af80ed0a32 0x1dfc1d2849c803f 0x6ac53a85f90a12)) (q (w 0xa607682a50372 0xb4c014829b0769 0x356420e8a8b1306 0x14942ee8779048a) (w 0x14943bb80770a3e 0x3b46a080770a46 0x22f400f80770a4a 0x1494328801f02c2))) (q (q (w 0x7e0af801f00ee 0x8d46ac89831835 0x1dc33e867f0336 0x19cc29285210a3a) (w 0x72454682c88053 0x1c610a82130332 0x14640388a8d05dd 0x532038c1a50fb2)) (q (w 0x1dc2928ba319ca 0xa6014807113b2 0x1c635d851d0c4d 0x21c04480a198da) (w 0x5e460f4131834a 0x33240a2cd59151a 0x4c609880770a4a 0x1dc33e83e509e5))))) (q (q (q (q (w 0x19cc33f85250a42 0x7c01481311832 0x6666bb86548263 0x19043308663062a) (w 0x8ec18c81df03da 0x1a9424683148337 0x23340cd81590d46 0x135406381ed03be)) (q (w 0x8ec67e8a9f0632 0xa0c149829d015e 0x30cc0bc85e30a32 0x664330419b8262) (w 0x196c3318b5702ce 0x9d4063869302b2 0x149429180af05c2 0xc6c18b80770476))) (q (q (w 0x30cc0bc819b1556 0x147432841998262 0x1a7a0cdc1990cba 0x66c0ac81e19736) (w 0x52098c1310332 0x30e45438ba718da 0x12642ad84048333 0x1dc29286508337)) (q (w 0x4c400f81cd0332 0x2e9c67541998902 0x30e445e8a8703db 0x1acc54388bc8427) (w 0x58c10980e101ba 0x4c40e68c390332 0x22f20ccc01f0902 0x84e39788791652)))) (q (q (q (w 0x1a4a11dc0dd1635 0x8ec03b852511da 0x43c638427581ba 0x1ce438b82ad0566) (w 0x6f40e7832b0df6 0x2544e18b6f06ba 0x149403b80850972 0x73e2ee85190d76)) (q (w 0x1dc2928c770d25 0x9d40e7800f1652 0x84c0ad8acb039a 0x664240801f039a) (w 0xb1c28e822282b7 0x2e9c5438070839f 0x332403b823b039e 0x7340cc821302b6))) (q (q (w 0x4d20adc481003e 0x4d620b85dd08b2 0x9aa0e7cbed03c5 0x246a0f1c1710516) (w 0x6f40c78281108e 0x134a109c2550b22 0x5d41098531064e 0x21840f181710cd2)) (q (w 0x82c45f41e390a2 0x8c40b8853103c6 0x78e0b8832702ea 0x78a105c4df0d75) (w 0x246c14041e39a96 0x165448b819500e6 0x8c60e181708427 0xb04118821300ed))))))))) (q (q (q (q (q (q (q (q (w 0x6f43b18861049e 0x18840b8832b02ea 0x12a2109c5f103c6 0x1884109858d0a32) (w 0x1524135421383c6 0x17c428c821310a2 0x84e0f1862102e2 0x188403b8523090d)) (q (w 0x16d4128423183c6 0x52c16087628477 0xca44eb832b00e6 0x84c118828b02ea) (w 0x1dc430891702e2 0x84e0de81e30c42 0x632118c74702e1 0x70c6d6418d9306))) (q (q (w 0x9d62ca86fa84d7 0x8c429082510c42 0x84c13581e30c42 0x14741f841e382e2) (w 0x4c0f14231874a 0xa6e292830484d7 0xab63b7851d0f35 0xace3e5851d0efd)) (q (w 0xab422c84c117e5 0xb1e16b830c8583 0x1cac69584cd0cd9 0xc16678868a85df) (w 0x84693801f04a1 0x213c22c86c2862b 0x2d0c6678c771512 0x16e41678696873b)))) (q (q (q (w 0xc542da83251096 0x3bc140431582aa 0x3be12a8591186e 0x34c2192c9ed00ed) (w 0x34dc3468d190172 0x2d6c08c83728797 0x328c5a18a5d0682 0xc5469b81550796)) (q (w 0xdce2c884a882ab 0xdcc1288167019d 0x841e5c2a71096 0x351200fc155003e) (w 0x1ffa0aac14d1746 0x30ea1f8c59102ce 0x10f220ecd59184e 0x107432e86511a26))) (q (q (w 0x7c61983f11946 0x7e010815f062a 0x30ca0afc46f00ed 0x4da049c4810126) (w 0x306c12582ed009a 0x5545a1856311ee 0x7c0498ca30b66 0x10446a1848482ab)) (q (w 0x18fc33983ab02aa 0x142c00f80930b66 0x19e200fc01f0ce6 0x2d0c3904093851e) (w 0x92e2e9816682ab 0x1f4c3d480ef0825 0x3be3d38b31123e 0x22403980770496))))) (q (q (q (q (w 0x45c38f86c500ea 0x2d0c04980210232 0x8203ac01f02aa 0x15fa077c07701de) (w 0x8438f80ef06e6 0x13c03981550126 0x1dc292814b00a2 0x1d40a4808f150e)) (q (w 0x2a0a077c01f0ee2 0x11407782e504d2 0x5240a5808f009e 0x1d600f8b4300ea) (w 0x2c2c5ea89870d89 0x472077ca89054e 0xb7447084bd133a 0x1c7c01f87930d32))) (q (q (w 0x1fa134c7af0a3e 0x9a43d442dd8466 0x27c6aa4269848a 0x11c16e807704d2) (w 0x2a24010807d0296 0x1a640a8865701de 0x27e00f809300ea 0x2382075c16701d5)) (q (w 0x23c36280eb16ea 0x3bc38f803f013e 0x1a640a886571512 0x7c049802100ea) (w 0x1104253860c807f 0x9540df81c10aae 0x1094396407582d2 0x5b403a409f8e56)))) (q (q (q (w 0x64404f81bf0382 0x1040fd81dd0326 0x3324008849304c2 0x91411f82390136) (w 0x349c46f884b0432 0x50c05580bd137e 0x1d63db812300e6 0x10424883911579)) (q (w 0x36b435d85250586 0x1d45a18a6510a6 0x1d6544803f0042 0x10bc2e5809b0635) (w 0x10424884930802 0x5d46d6809b895a 0x149407380f31512 0x5240a580e70d76))) (q (q (w 0x2a2401f802100ea 0x2fe4217857880eb 0x27e19b81d50c1e 0x19d415c85c904bd) (w 0x524585898d013e 0x1aec2dc85250136 0x5d40a4814b109e 0x2c2c0f982130d86)) (q (w 0x16e4256409b9512 0x15b419583cc813f 0xb8404f80410ec6 0x1aec29285c70596) (w 0x84c3618175109e 0x27e5448b0b03e6 0xc5c11f8265055d 0x26c04f82b70632)))))) (q (q (q (q (q (w 0xfc01080751a32 0x1244256804080eb 0xef41d98cc903f2 0x11c42584ef1312) (w 0x3c63b89870242 0x11e01f802100ea 0x1d632481510d19 0x26e32881510d25)) (q (w 0x349a04fc1170a4a 0x2ae2488251085e 0x2aa075cd2704a1 0x27c2e084ad0082) (w 0x8408b809d00ea 0xfc023801f0126 0x1046b580aa813f 0x11c0a8803f0042))) (q (q (w 0x12b2055c01f0126 0x840a880ab1ad2 0x2ae023801f0126 0x1d434b85c10805) (w 0x109c21783ef1a4e 0x12444cf849304da 0x3c00f80930082 0x11c04f80ab0292)) (q (w 0x1d2055c021007e 0x50e0108591070a 0x5a6213834314c5 0x124424a85430689) (w 0x24c055814302d2 0xfc0078047003e 0x27e04f814b008a 0x9b40a881c50d25)))) (q (q (q (w 0x14046648cb30ca2 0x24c007809f0a4a 0x27e023803f003e 0x32cc055c24b16ed) (w 0x26c5a185250d76 0x54434f409b8a4a 0x31425741438cba 0x11c0f987b70116)) (q (w 0x54434840c5813e 0x10943b5416d8c9e 0x172c13e83ea8323 0x37542178abd0322) (w 0xcb41958337066a 0x64e01f8b4301e6 0xac40df81c100a5 0x349c26540539886))) (q (q (w 0x12d20e0c42f037f 0x12542338041045a 0x3140c981c10922 0x24c010809f0136) (w 0x26e023803f003e 0x27e33181510d49 0x1664416845f08ed 0x842c5811c818b)) (q (w 0x27c0a1809d0a3e 0x7cc2cc82cd05ca 0x7c04980470136 0x9b42ff80408383) (w 0x52a0eac00f0242 0x22a0fdc4af0116 0x36a2109c1f30ba6 0x534074801502a2))))) (q (q (q (q (w 0x2c2c0f981fb0426 0x4640b6826d0082 0x24c0e081d503f6 0x26c02381f3003e) (w 0x54433041c1807e 0x184c1e141d58d46 0x1244479849506ea 0x24c1fa81d5085e)) (q (w 0x70401f8047003e 0x13c26281368383 0xb941bb83170116 0x7cc0e080830232) (w 0x226a023c09b008e 0x20e19a83f5157a 0x27b4119808513d5 0x3c009800903c6))) (q (q (w 0x14841b1875a8137 0x26c0b681930a32 0xc9c3a3888901a6 0xaec00f80930042) (w 0x139204dc04700ee 0x1db409bc17503c6 0x7e41e2838906fe 0x5b65438b43085a)) (q (w 0x16443b6807104a1 0x104233822d0c0e 0x2a1c0b68491092a 0x184c25a416d9686) (w 0x11da0c9c3f50a82 0x237c11a8143069e 0x10404f819303aa 0x8404d816d00ea)))) (q (q (q (w 0x24c02380770576 0x124422b8495003e 0x35dc23b4193807e 0x1040fdc09d0383) (w 0x124c282809f0286 0x10bc0ea82bb00ea 0x7c049802102da 0x11c03b809b0326)) (q (w 0x10e41284213807e 0x349c03a809d0382 0x52c0a1802103aa 0x10bc15d809f17e2) (w 0x8400f809302da 0x84c1d8804700ee 0xfc04d819303f2 0x140c0fd828a813b))) (q (q (w 0x27c46f82090406 0x7a41c48143013a 0x7e40ea82130762 0x1d40c98427085e) (w 0x7c049802102da 0x11c03b82bb007e 0x77c4f5401f8136 0x8cc042818b11de)) (q (w 0x7c54489ed18a6 0x11c03b82bb0136 0x3324128401f807e 0xd142a18040807f) (w 0x1a9423b869e808f 0x24e218836c80eb 0x1a04dc51f0709 0xde0728381006e))))))) (q (q (q (q (q (q (w 0xa6408281b30625 0x27e1c88020813b 0x443fe82990419 0x30ac04b40e58166) (w 0x9442ca8d270c42 0x213c0bd8a3f0b72 0x20d402680e502ea 0x20cc28088891512)) (q (w 0x5b60718b1b00ee 0x34640be83ff0995 0x20d4026850102da 0x1dc4198a891112) (w 0x5aa0b6c0e31636 0x2a7c091416b91d2 0x2f4c22741939ab2 0x344c3f1822114a2))) (q (q (w 0x1cc0c982510b6a 0x20d4026816d000a 0x349c04480770a02 0x64e41988f7086e) (w 0xe04068812d062d 0x20d40028193006e 0x241a01bc0e30d9e 0x9420c9c317025a)) (q (w 0x2bc2dc81931a0e 0x5ec3628a3f0262 0x20cc02680e5109e 0x22240b68093106a) (w 0x8400f803701c6 0x10dc2c1826e815f 0x5f41ec80bb0bb2 0x1340108037015e)))) (q (q (q (w 0x38c44488351066 0x316457c4037803e 0x9cc0848105086a 0x38c4198983062e) (w 0x2be00f82930306 0xbd404e4037806e 0x5ec5858c6d0166 0x20cc02680e30302)) (q (w 0xed404b409d906a 0x247c41686211b66 0xaec442807708be 0xb4c41a862d05ea) (w 0x4b44814097909e 0x222404e80970326 0x864419804d00e6 0xc5c18d81e501ca))) (q (q (w 0xfa04bc83501c6 0x1dc04580a906aa 0x32840638bd4813b 0xc440f5809d1ba2) (w 0x43c419804d05a6 0x4458586070b22 0xdc05780970532 0x222426c84090042)) (q (w 0x20d405e827901c6 0x22a04ec01f18da 0x27418c8c5d044e 0x20d4419804d0022) (w 0xdc05780970532 0x48a04ec01f0042 0x1b92054c1e30d5e 0x22240c582790192))))) (q (q (q (q (w 0x34ec09840b381c6 0x102420884250a6a 0x1b1422c84510792 0xc6405486c30166) (w 0x18c44278607021e 0xdc0578097053a 0x20cc026809d0042 0x2a600f80e3106a)) (q (w 0x2ce13c84790d89 0xc3c03b85250d75 0xcec1f086c51636 0x18742b483dd0922) (w 0x13407186c30166 0x2a416980b38ae2 0xa7404e884f0c62 0x20d4419804d012e))) (q (q (w 0x8401b8591003e 0x10c44614097815e 0x25c2e98832813b 0x114200fc01f006e) (w 0xde1e4896901f2 0x149c2c3846f0f51 0xa2c0b385f30f4e 0x2acc21b8025006e)) (q (w 0x52408785d311ee 0x3a40138ba700ee 0x7c0408c3914d6 0x252c29280ea804b) (w 0x8400f802700ee 0xde21b88f6804f 0x27461c8a6b004d 0x6c0408ba7003e)))) (q (q (q (w 0x9e0748149006e 0x9c08584310049 0x103a012c01b01d2 0x1e9a013c40d0c3a) (w 0xde39d865b02c6 0x53204bc0cf04a1 0x50a012c0e9004a 0xa3c1368a2701aa)) (q (w 0x5244b880410232 0x1400f8a89029a 0x27601280e90012 0x179432581510d1d) (w 0x35ac0ae8dae8153 0x2bc05583f8815f 0x104136828f013a 0x7c01289710ef6))) (q (q (w 0x82012ca890012 0x2740558025019e 0x6540ee40258ef6 0x85c0d8836e813b) (w 0x149416140ab842a 0x2c6c015802100ee 0x24461c822301c6 0x244071843f003e)) (q (w 0x38c0a4801f0246 0x532057c01f0122 0x38c61c80af00fa 0x554057c01f0122) (w 0x38c25986cc8177 0xf5c10540e5803e 0x10ac03b85910946 0x840128b1b0d9e)))))) (q (q (q (q (q (w 0x12cc03640f981ca 0x2bc00f80f90217 0x2ee0578c770176 0x28c05281b30079) (w 0x28e08b813e807b 0x11ac58f83870079 0x39403e805f0146 0x42a02fc02501c6)) (q (w 0x46a051c0af003e 0x3ac01040a5822a 0x10dc1ad840c81cb 0x9435d852501ca) (w 0x29419c8b1b00ee 0x213a072c9dd00d6 0x8407288e105ae 0x294428801f0d66))) (q (q (w 0x25d401289dd00d6 0xe345a1813680d7 0x94051806b0fee 0x2bc05d805f13ba) (w 0x41c1a9809680d7 0x1dc29288890552 0x1acc35d84b31636 0x84012801f1686)) (q (w 0x2bc05d805f13ba 0x17e057815500d6 0x7c0128b430275 0x7c4b880e31ab6) (w 0x124202fc0af00be 0x2df2023c1f9008e 0x193c444827902ba 0xfd4195800f0e5e)))) (q (q (q (w 0x41a035c025003e 0x38c13c882507c6 0x296054828e8147 0x124400f80470146) (w 0x5a2051c06b03f2 0x19e218811700ce 0x95c0338ded0d65 0x11a45a184970862)) (q (w 0x95a033c025003e 0x2be00f84310152 0x1252052c01f0149 0x19c1b540af815e) (w 0x230a033c06b015e 0x10c441a88330132 0x5ec0ae82e9182e 0x7c359801502fe))) (q (q (w 0x2665a1806b004a 0x2be41a826d0775 0x11405784690145 0x19c04c81171746) (w 0x2f413c406780d6 0x20cc0a4804d0246 0x17c03380a501c6 0xe40bf82a2809b)) (q (w 0xf9c67c83d70212 0x9400f82c50946 0x38c21888e71a02 0x1da01cc431092a) (w 0x149403880679386 0x124a04cc6bb03c6 0xd3c3a140a38082 0x2ee389868f0e82))))) (q (q (q (q (w 0x2ec0a98d0b0d45 0x124c22b8343024e 0x2ee217801f0026 0x18c404c8425109d) (w 0x125421780a30176 0x28e01c828f004a 0x78c0be88d909c9 0x9416288c902ea)) (q (w 0x27a05dcdd5077a 0x2af450d8dfd0a3a 0xee41e880bb084e 0x17c05183bd0766) (w 0x934338409f809a 0xee4010801f0b9a 0x28e00783b303f2 0x54c14382770d3d))) (q (q (w 0xf540b389568177 0x2ec389803b0992 0xb141dc83bd0042 0x7c63b8127051e) (w 0x1dc00783b303f2 0x17c026809f0146 0xec07884a28077 0x17c1d982c503f2)) (q (w 0xee026809f001e 0x10b40fc80630079 0x3c0128a77092a 0x13404f803b00fa) (w 0x864184403b80be 0x13608782da807b 0x1c202fc23700ed 0xea031c51d00b2)))) (q (q (q (w 0x18c128403b9096 0x27e169830880fb 0x77422e848f04a1 0x1cc15d80771616) (w 0x2ba051c03b0296 0x349c2c88c150082 0x2940a58045001e 0x524010898701c6)) (q (w 0x28a022c03b0242 0x35439e40a382ba 0x38c14780450146 0x5243ea8051009e) (w 0x7c09089870296 0xaec03b8cc91616 0x20cc60d40458076 0x5fc0bd817d02ba))) (q (q (w 0xaec03580150116 0x7c01d8b0b0d66 0x62c5134015804a 0xec58586b30072) (w 0x20a027c025003e 0x2c2c430804f0722 0x2dc2027c03b004a 0x26dc16a804f0b72)) (q (w 0x1acc00a8039144e 0x9400f8cc9008a 0xec15d80771616 0x26dc21282d4808b) (w 0x305451380410c62 0x14941de8039017e 0x7c35986bb002a 0xaec03b8b0b004a)))))))) (q (q (q (q (q (q (w 0xdaa00ac0450076 0x29401cc1a3008e 0x4844c3814901c6 0xec0228015001e) (w 0x3bc6d38148802b 0x7c0488c3901c6 0x9600a803b004a 0x25c40aa816100d9)) (q (w 0x540128a6b039a 0x188200ac01f0076 0x189c2ca85910d42 0xe742dc84a104a2) (w 0x218458580150d86 0xb5404680990d76 0x31dc4db80e91616 0x2641e5401f81de))) (q (q (w 0x2a245a1885110c2 0xa1c13f402598ee 0x7e00f80248077 0xe6c20883470819) (w 0x1cdc3988c47056a 0x9602c80b1002a 0x12ea022c19904a1 0x8ac03b40478ae2)) (q (w 0x1464a78cd8809f 0xeba035c5a30951 0x115439a406d8956 0x28e16b83f68133) (w 0x114c140824f0aa5 0x11b438040a5832a 0x141403b40af8dfa 0x1c7c23a871c8177)))) (q (q (q (w 0x3be3c783b481cb 0x1cc43a185b90879 0x203a078c1611a36 0x81a057c0af01b2) (w 0x89c18f40f9869a 0x2fb41be8b908213 0x1c7438d8db68217 0xca40f18506822b)) (q (w 0x146c38441178026 0x32f4128411b8e16 0x4c6179876e825b 0x344a09bc3fb00b5) (w 0x32443d7413b9b12 0x50e3b580c8827f 0x54638c81650e4d 0x7f20aac2ad04a1))) (q (q (w 0xe944b54165844a 0x5b62d4807682d3 0x11f20c1c41b0cdd 0x16c4128418b8b62) (w 0x68e09381128327 0xa7a0d8c53100ed 0x12c433141b3821e 0x1a74064867c8383)) (q (w 0x14843a341d58eb6 0x49406481d503bb 0x2d2403b412581da 0x796290869283bf) (w 0x1a120f4cb9d04a1 0x91c66c41438286 0x294c28882490732 0x7ae39c8aa51396))))) (q (q (q (q (w 0x7e638e81bb0e59 0x28b20fdcc4b0e31 0x340c128420385a6 0x267412842099096) (w 0xe8421982408417 0x84e2198c9a841b 0x14600c80510e21 0x284a10ac3910e55)) (q (w 0x1ea210bc4eb0aa2 0x1df2111c7710a3a 0x3f438c42279bb2 0x8ae0d2807681fb) (w 0x7fa0e2c1c504d9 0x7fe1968333064e 0x4da116cd770e21 0x165c1c24137802a))) (q (q (w 0x1df211bc01500b6 0x4b211fc7c90a3a 0x1b846614247802a 0x46c128424b905a) (w 0x240078116849b 0x93e11a88de822f 0x1f1212bc0cf07f1 0x65422e834b040a)) (q (w 0xc5c0268148840b 0x30dc140828301a6 0xb4c178404d84aa 0x97e18d83190506) (w 0x1e643928a130d39 0x996636862084c3 0x64a126cd250499 0xc6a134c5910fb2)))) (q (q (q (w 0x149c084823506d2 0x9ce0428b2e84df 0x1320fcc1fb03f1 0x7ee2c8871d11d2) (w 0x78a0c9c5910325 0xc6440688ef1686 0x42411a876d0636 0x64c659807703a2)) (q (w 0xc3c39642778a4e 0xdc460142798b22 0x36545d2807704de 0x41b98db91966) (w 0x9a6134827784ee 0xefc09185fd0051 0x67404482730296 0xa6664807700e2))) (q (q (w 0x1d43bf8d770ef9 0x67602c8b430a3a 0x1c452c89550a1d 0x1dfc509869284fb) (w 0x1645a182818a3a 0x332412a807704fa 0x1dec1b982ad01fa 0x31b4349427d8b22)) (q (w 0x1dfc2af89151426 0x4ba147c0590a3a 0x2e4c30c8087162a 0x1dc147802914b2) (w 0x3f466482c104aa 0x9f40008373055a 0xa6134852d14a2 0x328c618886302bd)))))) (q (q (q (q (w 0x1a6421287ad0af6 0x88c3d782551426 0xa438f87930f52 0xa630382690b22) (w 0x149403b82350591 0x5ec0be817f0d76 0x102420886dc825f 0x2d0c0738149017a)) (q (w 0xa341a840bd825e 0x4be2c8877d1a52 0x149403b8a87049d 0x2f452c80e3025e) (w 0x9a40c9852d0ef6 0x8d431140bd8052 0x436086876e825f 0x149403b823504bd))) (q (q (w 0x2f40008115021a 0x2f601486070326 0x33f41da8295179d 0x2086cc2709b6) (w 0x19e436284f71686 0x1dc09781a5150e 0x35dc21286990a4a 0x1dc43d787ad0ae2)) (q (w 0x43405e871f0f26 0xa6134852d0052 0x8d4295880d0635 0x260c1838318817b) (w 0x25a08ac235017a 0x2941fe415f9096 0xa40b3815e814b 0xa42098029036a)))) (q (q (w 0x57e294810c8053 0xde438881bb0e01 0x69601487030327 0x5340bc8c4f0165) (w 0x2c9431a866b0292 0xa0c16980010846 0xc6c18c81350496 0x8d4097870f17fe)) (w 0x14943848077021a 0x149c37e82510a42 0x2ce38084590032 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,1761313),(11,15100780598),(12,14563565622),(14,436899197003243549),(15,123159732002961),(16,442401),(18,326708294989176381669617784716703390097422),(19,968382781603332211),(20,8265015149464943779872),(21,8265006138415385100321),(22,9187564045975429071021),(23,9187564043225642967215),(24,1044962121505898610),(25,1080990362594361391),(26,63229301055543),(27,8486511185785705512993),(28,1085491219684409501),(29,4353724365610353369110),(30,97311141625912),(31,131949583581231),(32,14832820338),(33,20771581038276309987872421551614058510),(34,648585424470286369),(35,4612231017210728603704),(36,72542633375163836296192038),(37,558513977450307609),(38,7120974700433795112998),(39,132503030833198),(40,616566985867664870056588132384),(41,2474701577789425125520500542619654),(42,1080990916712423538),(43,72544035327731581707747375),(44,16107331696),(45,14362001441),(46,15033663581),(47,132503030603822),(48,9187491980132503199888),(49,1080939785864732751),(50,16644006008),(51,132502560841774),(52,8264979098125117898785),(53,136353804083310),(54,14362239086),(56,1080944184179867759),(58,1117024659453141020),(59,1425454),(62,8855058725804629213263),(63,96768768483467),(65,123709488128120),(71,1008924524165546080),(72,1008911880117485601),(73,123709487784050),(74,127005338443921),(75,1035930177064779831),(76,864754357756420160),(77,531487985532100655),(78,4058747597217511890958),(79,103908211359792),(80,8855144304643983589487),(81,4611978784842451255321),(82,5070894585895238900100072886099990),(83,75264524673637914204881011),(84,7084252369418885275673),(85,8781483443984602022030),(86,292766414593589277),(87,8486033761890248351769),(88,549504033309073455),(89,4888538615554879576560116077174838),(91,131949315096686),(92,136902151200949),(93,9150670542432296435758),(94,1085493966986928298),(95,132506252443793),(96,4612194978516896579613),(97,96217670443132),(98,47152719195987749615919164),(99,6862891436133170233377),(100,1085491218274820249),(101,1949810),(102,9150287701274698194977),(103,126456320417847),(106,7084391977708732424256),(107,114905475383328),(111,9187559539076595622088),(114,67706708605176995234922518),(117,136347630026807),(119,75264524642084675843883178),(120,594269252904665710648120057881),(121,106115355795602),(122,74961665642062401896112175),(123,9187564043224904753297),(124,292184982690269536478361477145),(125,8265006132367400755233),(126,131953878491194),(127,1080987068354445408),(129,8855446040868463280160),(131,116561924391106),(132,126456790638765),(133,71939609626701777555751055),(134,1121528814340202689),(136,8302003213752079622258),(137,544971293066715168),(138,1085493966986928296),(139,137454927233219),(141,131956831281206),(142,68727396483163),(146,8892366595147894562927),(147,105565599793213),(148,4464630029828476837910),(149,4612231017210057252889),(150,126458199490670),(151,8892402627245864509575),(152,1007694),(153,67706708605181393281417241),(155,67077591719969),(156,9150103022351075958809),(157,43525867914132171419934767),(159,67704310442866373810380832),(161,1085491215791521816),(162,1085473623605715022),(168,1080966173338550330),(170,131949583581274),(173,1040437074488729633),(175,136905372786881),(178,508942495779127313),(179,1892466),(180,74957643977119362110152759),(181,1080990364070527023),(182,933934),(183,4464575984431777832985),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,1008923974476439630),(188,132504104542361),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(193,58034047696683996455370807),(194,1008856900106321952),(196,8855446047468686852128),(197,136351925035118),(198,878308042021896360),(200,107210504822894),(201,131947905335328),(203,74961887327270801083392047),(204,79172287078433),(205,8523418129202843967543),(206,614090802967487538170147070011),(207,4543789636708503741462465124884512),(208,8781686113114659119249),(209,58035302232925687024902176),(210,8855446068362697195552),(211,67078128984111),(212,8892402612952213430441),(214,5719040165232593559639),(215,8781690634857772073094),(216,16040910894),(217,5719053676029663469623),(218,16107061359),(219,1035907082354024490),(221,563003285842821152),(223,136351924994103),(224,7895855050070663372879),(225,13087760559),(226,72846304040971588267647091),(227,67706930132738514058747927),(230,1008911879848075288),(231,9224444004628845396136),(232,15436472459),(233,131951664193648),(234,8892366595144202551320),(235,4612194960922563051549),(236,136904768463029),(237,75264487721582628449755250),(238,13087137895),(239,16779190318),(240,131951865225244),(241,94018043199622),(242,85769356894236),(244,1035933475599728704),(245,5050916748231932681333505646526579),(246,58034896409077262933114944),(247,1071983716652630151),(248,4888645092002363181968797178585231),(250,302092128416821739677337133103),(251,34760712756848120325087279),(252,1080966171660337184),(253,69520355908786388082286639),(254,35737886392352),(255,1117024664957018307),(256,1126006572088516762),(257,851242456342454304),(258,4868347800819380761008549663137824),(259,35666890743346460969328665),(260,126456320385134),(261,1035951067785707616),(262,75264524642107218516787315),(263,1008889883777048600),(264,131951596789784),(265,1121528812796452979),(266,9150422797168220258359),(267,4612222010011070980125),(273,131956428628064),(275,1116976276444995662),(276,1116998268892332096),(277,1085473623605714990),(278,4464630029826598027293),(279,119303521927248),(280,1117024656835895407),(283,517974434247008289),(285,16845291630),(287,136355548954735),(288,9187564043225978830963),(289,1085466478122246234),(291,126452025376801),(292,1121515618656944322),(294,1080990366889328694),(295,74962293016047531244880024),(296,8188248174),(297,8486056264494685478926),(299,1080990366889361463),(300,1121520564580032626),(301,75263934296753965173850257),(302,106114617516185),(304,8486340029207381065778),(305,4169401059852140388369),(306,8486209423169792557158),(307,1121523863517569138),(309,107213860454534),(310,1085491220020125890),(311,1121528813803020463),(312,1121515617918664857),(313,1071962825931669649),(314,13087203431),(315,8892366577557654364215),(316,56219293858666501252792375),(317,9187564043776003088578),(319,531455546046595094),(320,5755893118784275701810),(322,72846562295391918736408733),(325,2056306),(328,136352327991353),(333,549504031027372079),(335,4612203968122623287322),(342,16107036762),(345,16107143279),(350,72544035688053640583184471),(351,132502896615590),(352,131948845211741),(353,549502383840256055),(354,1013426478418247825),(355,4612230989720387518496),(359,137451907014813),(362,118207634555004),(364,35738154827808),(372,1013428126544494616),(375,614074480144502383548507308087),(376,4888496522268887157669010031968311),(380,5050916748228279694518374927654944),(381,544971292731113504),(382,8855139752660340957216),(383,558499686014001169),(384,702640713217277984),(385,16643940462),(386,47152276366030393108250656),(388,35738154893360),(389,35738154893344),(390,544971293066723360),(398,562985691307573277),(400,1008913531800780833),(401,1013430876867412113),(402,106115221299246),(407,136902151102633),(408,1040455773166362759),(414,1121520016233611421),(416,98967590625448),(420,8892204440823505682574),(428,117661167575174),(430,8781460923237484789902),(431,9224335906142623694962),(432,1035946125889323158),(434,126457192980614),(435,1116998270368292880),(438,123709555400818),(440,309521584070639497802768932919),(442,14832705692),(444,131947905556534),(445,13691871370),(446,98967590600871),(448,869296444452053127),(449,9150666050922531528751),(450,64878904459323),(456,67078330368055),(457,102814740168758),(458,1121520015293784209),(459,1080982120619196528),(460,616566985868155845436884779123),(464,75264524642107217510154355),(465,119307481538614),(466,136347294523470),(467,4353868498392762753046),(471,1753174),(474,9187564043223227007144),(479,131956428898385),(483,123159598211216),(486,1121520017038917777),(489,1121528813467697346),(493,9224389968030252286066),(495,1085491220019953817),(498,1121528813870129327),(502,1121528813467484317),(507,292766964819165209),(509,67077591982135),(514,15504007282),(515,4243215057748434214934),(517,7969961829221199372423),(521,1974386),(522,1315893708070590905153562187441711967195283462),(525,544983388365709337),(527,134704402956403),(528,995412625906122888),(532,1121522765482598514),(546,616566985867583820107105140768),(547,67078330392679),(548,508942495779258400),(549,4169401060405050613785),(550,7158178972145177116786),(551,508933149326360590),(554,63229301317719),(558,1035907082286850064),(560,554649731186174852292011221030),(561,8855301932278463463456),(562,4612231017210728374301),(568,16040018038),(573,7919747126),(575,463918595744325646),(577,1080947480969535511),(580,53332488618016),(581,126452025442351),(589,963865988104913040),(591,15436898419),(592,508960090381475872),(594,136905641074802),(596,7919788142),(598,67077927714871),(602,8855432569109760573555),(603,16643973235),(605,544999333096513592),(607,8892402623947396882577),(609,9224444017824528416906),(611,873792346491412614),(615,8855446067260433219631),(616,1116998268691046464),(619,36574175471421786570547247),(622,1121523865061326963),(623,67078128787503),(624,436899747295928352),(626,129757540335786),(627,124258908258418),(628,1080992019110232232),(629,4612208499212188868637),(630,5030631864864080928423537819074694),(631,15101141148),(635,544999332425162777),(637,1261703),(638,126452159692918),(639,1035930177064845370),(640,7651319855),(647,11745411211),(667,37783101264017565820608544),(672,136903225057395),(676,63229301415995),(689,136903694753961),(691,1121523865396904051),(692,121510196109427),(697,106115422855322),(702,68727396483131),(703,127007150391410),(717,5792975780659187466264),(718,9150666008039900545056),(719,8892402623948336414896),(722,136354877857907),(728,12483256435),(737,1116976280136065056),(738,75264487744117670493724786),(747,65289816381322892860866696),(751,563014831990071355),(754,702645114417717281),(755,75264487744115471537471603),(757,136903359094898),(758,9187564043225643245683),(763,292766415130460189),(767,102814673100915),(769,684600475513389088),(771,1007731),(775,9224214303453918412915),(776,58032903971529828295974934),(778,9187523502581048737944),(781,15436013646),(784,1035908187906162790),(786,83571139043352),(787,1080944184179867760),(792,1116972981198831736),(795,4464630029828477083673),(796,1117015858930720855),(797,562985691509096496),(798,544971292731129894),(801,563003285842886688),(802,1071953480082710663),(815,475412500584520231465588883470),(819,684627416971264024),(820,107214866964595),(855,846779546363838579),(857,864771402066083904),(859,436896997308817433),(861,80273610948686),(864,9187577558973267247304),(865,80273610948698),(866,1008886590141939808),(868,6862891440529069260833),(873,98967590600828),(875,1121528814205984944),(878,1008892084948238368),(883,684600474909286448),(888,8523364141538558345271),(921,8486466149787955478592),(924,136905372786883),(950,14429839495),(957,14429511795),(960,1116998273186873401),(970,864774697177841687),(986,37783433386475137605541914),(1002,1080969473349263407),(1004,16108011631),(1007,131956831797359),(1009,16107135088),(1019,14832722058),(1027,106114214731921),(1028,10268819591),(1029,16107036726),(1031,8486033761890248351766),(1035,16644751479),(1036,16644882551),(1038,8855274860649027862560),(1043,4464621029226292305958),(1050,14429667481),(1061,1523835),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1067,1008923974476701785),(1071,117660630048832),(1073,106114617548957),(1075,1117015863091470423),(1077,1117015865775882297),(1079,4280162600086766542898),(1084,131954281144384),(1085,10336018579),(1086,12550611091),(1090,102814740168794),(1106,1085494517078286505),(1110,131956831969391),(1117,105560565874735),(1119,130857387450534),(1121,68010047157495888950247560),(1138,126452159406151),(1140,126449877377063),(1143,851282596570955932),(1145,15101264077),(1154,1117015867252736089),(1157,4353827965996921970713),(1160,1116976274834137143),(1167,463901001410535438),(1172,1116999922856960055),(1184,68009751991583457846370444),(1186,648567828726947869),(1189,1008911879311573025),(1194,6161892629037869097010),(1200,15436046438),(1204,864770299802632225),(1208,1008911879848984609),(1211,702645110793838625),(1217,12953493680),(1219,10335953035),(1230,126458870554720),(1237,864758206584176687),(1243,12550643862),(1246,864744460675186720),(1252,8892402629997260972201),(1264,2048241),(1271,1040428282691068039),(1272,126456320450662),(1274,463919145969901590),(1281,16779190503),(1283,1261583),(1289,562999985160208413),(1300,9261387053816065310918),(1310,1121530463808970968),(1311,98967590600794),(1320,2048231),(1321,1121528814205984976),(1324,1228939),(1327,106115490029721),(1329,8117522241875204046988),(1333,118210050629785),(1335,15435948086),(1337,4612231017210325770269),(1342,1117025214175502509),(1347,11745337483),(1348,14429593735),(1352,84672462856327),(1354,8855306451275415355536),(1355,1261591),(1356,221207),(1359,132504104689837),(1362,1121528813870252205),(1368,1121528813869990061),(1376,4464404830053214715921),(1381,10268844167),(1389,12617998475),(1391,1117025214175879373),(1398,9187564047073933918377),(1403,4169256924873861890073),(1407,1121523315305160857),(1409,517946396499173398),(1413,14429937811),(1418,1071962825931726990),(1421,11745280145),(1423,15034196169),(1428,1085474174569488529),(1432,1035951066040360999),(1435,544988887400505424),(1440,6309281904905026920462),(1441,14429692051),(1446,508942495779250208),(1451,1121530463808970936),(1456,8154023897061214609437),(1463,71938244391981243870298246),(1468,131957301944492),(1475,3837386685927263756335),(1479,8117414168678488023180),(1481,117657945956491),(1482,11745280135),(1486,126456723005504),(1488,963872585308897422),(1490,15435948122),(1491,11745304711),(1495,123157785567328),(1503,864793943195304000),(1506,8265006138415116664865),(1509,1035945574924869696),(1510,9224453031622396706988),(1513,126452091969575),(1514,1008891537675518010),(1520,1080969470195269664),(1524,7158142929604531273862),(1529,6510321742),(1530,15033393248),(1531,977349845126438944),(1532,123709555376284),(1534,1080990361923018823),(1535,1116961434917298230),(1537,136354877866095),(1545,851249057170874460),(1546,136904298914000),(1547,118207634554904),(1554,644071375254183978),(1555,136905372475561),(1561,702645114417979425),(1564,1008911880117420065),(1574,1121520015294005401),(1577,106115489980561),(1583,4464621008333423632416),(1585,8486367013419199496214),(1586,1126006572088516765),(1590,10537345171),(1592,11745312913),(1593,9187514500331542864072),(1594,4169428084752130891790),(1597,8486150840086859743246),(1599,562985691509096480),(1607,698125016478736434),(1608,4612230989720387510304),(1612,1121528813870096557),(1617,136902151151773),(1622,74957828543627195104747552),(1623,12885909568),(1624,123152752181295),(1625,15435948079),(1626,1121528813870227601),(1630,15436791927),(1636,16107036719),(1638,864770297587687439),(1640,1008927826593251472),(1644,1121528813870317752),(1645,130857454854339),(1648,130857387450542),(1651,702640713217089569),(1658,1080962878159519856),(1661,10201554968),(1665,15436013683),(1673,9664684048),(1676,106115422855313),(1682,12483256374),(1683,16643973175),(1687,1116979029653635192),(1689,1117024656970113136),(1690,1116978477548707933),(1691,136902151053457),(1692,963853891463290969),(1694,79170877382671),(1701,1892539),(1702,4612194978517702271008),(1704,7896044216647773003834),(1711,1974459),(1713,4612231018861271253048),(1719,9150598488137800417432),(1720,74962256266689966742110352),(1721,9150269675880737071126),(1723,4612231017210325721117),(1732,4169428079254035619857),(1738,15436054639),(1739,1532079),(1741,1080966173405634672),(1745,4612208489316584267835),(1747,7084391982655930638369),(1748,102814740168732),(1749,1080966725309087856),(1752,136351925100664),(1753,1116995522328051832),(1756,126456320352314),(1757,37783433390982034291654685),(1768,118209245290641),(1785,1116998822272499864),(1789,117657945882758),(1791,4243142982560129671193),(1792,4464630027627574779929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576621 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc681810d096d 0x1c4420985270e06 0xa601481a51a4a 0x1c427386690959) (w 0x3c195832d01e6 0x2ce01480130012 0x8d4452898306f9 0x144c13b8ce1117e)) (q (w 0xc9c19684e50a4e 0x2400781e30652 0x3ce05980290026 0x4d6293828b0a0d) (w 0xca40f180b301e6 0xcb4004800f0026 0x88404e40b38052 0x1a7c320869d00f2))) (q (q (w 0xd3420d409d8d26 0x6960f2869c81e7 0x5de180819f02ed 0x67e3428e010fa1) (w 0x78e1108079089d 0x12420e7c37b039d 0x95a0f2c44300c2 0x8cc03b42219096)) (q (w 0x23cc1e184948467 0x305425a84908497 0x8e44a04257885e 0x11cc133838f06be) (w 0x10406f84e9058a 0xe541e68d3709de 0x10bc1b640df83b6 0x272427a89e083b7)))) (q (q (q (w 0x2f408a831b0372 0x25a0dcc527046a 0x6e403b82398a46 0x27c4128425f9096) (w 0x6e403b825f1966 0x99e110825f819e 0x424d81ad03f5 0x115c030837518e6)) (q (w 0xf4c25f80cb00ee 0x212c29381b907da 0x6b60ba84ec80c3 0x1da0dcc52f00ed) (w 0x22403b41c98392 0x22e0f9808a8113 0x1f7a0fdc23500ed 0x21c03b423583e6))) (q (q (w 0x2160428076810f 0x2a52134c50f00ed 0x229403b427783e6 0xa365b7807684fb) (w 0x1da0d7c1f3035d 0x191403b428f974e 0xa5658d80768527 0x1da14ccd9700ed)) (q (w 0x29f403b42a390c6 0x1fe03f80768553 0x1da157cc5300ed 0x27bc03b42b18662) (w 0xade1a48076856b 0x1da15ccc7100ed 0x97403b42bb86ba 0xb266e8807684bb))))) (q (q (q (q (w 0x1182166cb1500ed 0x68403b42db83e6 0xb7659480768343 0xaf2172ca8700ed) (w 0x70c03b42bd83e6 0xbb617880768387 0x1da15fc2bf00ed 0xbc03b41f183e2)) (q (w 0x25604a8076805f 0x1da07bc0f700ed 0x74403b42f18de2 0x7be0f7807683a3) (w 0x1da179c76d00ed 0xf9403b40fb81f6 0x30e061807685eb 0x1da180c39900ed))) (q (q (w 0x2ac03b41ed83da 0xc1e5ca80768157 0x1da084c10900ed 0x93c03b40ef81de) (w 0x7ce0f98ce0849f 0x1da05ec0bd00ed 0x9bc03b427384e6 0x4be097807684df)) (q (w 0x1da08ac11500ed 0x3c1354077865e 0x5402d426b8012 0xc3e09b80b280b7) (w 0xa344fa80e110cd 0x45e19681168623 0x53406980b50621 0x16c23f80730296)))) (q (q (q (w 0x6ac17582ba8623 0x21415783250246 0x42415c81a104e6 0xfea084c1b903a2) (w 0x212c09b41a19096 0x1f64157c0b3026f 0x42465983fa85d7 0x42642580b300b6)) (q (w 0xf1c2638b1f14c5 0x2ec03780890782 0x9740d581a90156 0xc644c188ef04d6) (w 0x74405e81150636 0x1be29381fb0552 0x4240378cb30341 0x1be17580b300b6))) (q (q (w 0x2cc13787d9026d 0x165c425848b00de 0xdf2037c0b300b6 0x2141398983059a) (w 0x2160d880950466 0xa3c63682e510a1 0x1a638f8069018e 0x31b4147822b00e1)) (q (w 0x13dc34c867905ca 0x1ebc2b887931aee 0x16c18781990f5a 0x1bc042806902ce) (w 0x165c02240698166 0xbd407f808500b6 0x2cc02d859700d2 0x1bc0b3860700de)))))) (q (q (q (q (q (w 0xa8c08582ba808b 0x1a603b81b11946 0x1dba03bccc9055d 0xabc292871902d2) (w 0x59c02280b300b6 0x43403b409580de 0x114037852d012a 0x1bec0108028808b)) (q (w 0xfec1d74029808a 0xa40308220808b 0x1de14e8c4c80df 0x212c03784ad02cd) (w 0x6440b3406f837e 0x256037876704ce 0x59c45f818f0099 0x1d2c2cb82670a5a))) (q (q (w 0x1c5c04a85990106 0x3f4026c02900de 0x29644aa826880df 0x178c0ce82f300e2) (w 0x2561568cc904aa 0xab404a886f075d 0x1bc12a804d0462 0x21c0318692812b)) (q (w 0x1a45d08a130112 0x21415982ad04ae 0x284c34f40638052 0x6d4664806280d3) (w 0x25401487d900ee 0x13403781b504aa 0x7c2037c25f00c7 0xadc15f81c90a26)))) (q (q (q (w 0xc6c064817911de 0xa40fd89830632 0x7141ac827c80ef 0xedc03b824f054a) (w 0x4bc18d89830b3e 0x19ca03bc02903f6 0x7140a283af09ee 0x1dfc3b78d770d26)) (q (w 0x149438c877d074a 0x13428c806f00ee 0x1ba03bc02900c6 0x1242037c07702ce) (w 0x136c13d84130482 0xa4031806f00c2 0x22b429180bc80c3 0x632031c26b0eb6))) (q (q (w 0x7fc0fd827d0546 0x1d3c6bb8691035e 0xcb408b828b0ed6 0x1be3b383270012) (w 0x45c0378a2900e1 0x3c009871700c6 0x1841968009064e 0x932026c04d0a32)) (q (w 0x1c42030c04d1032 0x1bd41d1849116c2 0xa400b80638d16 0x1c3c0308413009a) (w 0x152437a4061809a 0x134037c11b0e12 0x76c65e85de80ef 0x46c38880770e02))))) (q (q (q (q (w 0x184014804d0dea 0x148c2c6857c80ef 0x149c13780cb0e22 0x13438486f500ee) (w 0x18c0b3406180c2 0xa4026801700c2 0x15f2031c04d0e1e 0x1c04388880b042e)) (q (w 0x5c34586f502ce 0xa4026806302be 0x85c380402980c2 0xce0678032809b) (w 0xa32030c1650cad 0x17dc351406381f6 0x339c636806280ef 0x58410782dd051e))) (q (q (w 0x1d0c2dd81e880c7 0x21606780290e26 0x21e14485f70d49 0x13f2044c0cf09fd) (w 0x2140448c91019e 0xa5432540859096 0x27d418880d30756 0x1cbc02d81d10e62)) (q (w 0x30940a340898e76 0x69a04ac10f0556 0x1cec3a180890b76 0x149c01480cf0e26) (w 0x21402d84170442 0x9ac03383208113 0x744031c0630157 0x25402940b38a4e)))) (q (q (q (w 0x18f413f80d301b6 0xa24184821b032a 0x2cc067848a80a7 0xa411080850112) (w 0x31b461c40899096 0x1d4c14782dd0d8a 0x215c4fa8770812b 0x540e88095038e)) (q (w 0xb5c02987a700b6 0x1e8c3d38baf0f5e 0x16c044871f0e6e 0x8840678029010a) (w 0x22663f87d080a7 0x2ce0678c0304a1 0x1aca029c0531b62 0x2ee14781ed01ba))) (q (q (w 0xa5415c829310a5 0x2f2c0c140bd8c92 0x3243ca83ae818f 0x7a206dc72f0072) (w 0x19ca07dc0cf0052 0x35dc27b8693024a 0x14845d28db90ae2 0x194204bc0971b2a)) (q (w 0x49416e869302ae 0x2fc02f828481fb 0x54c3288693017f 0x148407e867302ba) (w 0x196a07ec0cf04a2 0x3b416e81d502ae 0x196c05f869c81ff 0x3fc33e815d02a6))))))) (q (q (q (q (q (q (w 0x88407d81b901fa 0x4d205fc053010a 0xca4135875b012e 0x88402d80bf065a) (w 0x2164258053010a 0x1cea019c84b0066 0x25e04280290472 0x196a05fc2390109)) (q (w 0x86410e859f077a 0x1f1416b83090eb6 0x25c14480bf0e4a 0x14c0198527010a) (w 0xce42580b31096 0xae2029c2871bfd 0x58c147864910a6 0x1c7c3898bc50056))) (q (q (w 0x15042f3402b8052 0x2162178c150922 0x19b46a880d901c9 0x9e204bc71f075e) (w 0x2ce38f871d1b72 0x1a4c1478c6d0d75 0x28c33940bf9426 0x99205fc255017e)) (q (w 0x28c33e40e5851e 0x2fc290826101ca 0x9445ce8ba51b2a 0x33c01480b304aa) (w 0x30e2051c1d11096 0x1adc33782dd0176 0x16c00a87371796 0x73414381328167)))) (q (q (q (w 0xa40598063012a 0x74405180ab00b6 0x28e11085270052 0x28c14589e10441) (w 0x33c425848a8147 0x7743ad40a38146 0x95450981a507da 0x12b46dc8d95174a)) (q (w 0xcc11080a31096 0xce11085270196 0x2ea051c5bf01d5 0x2d0c0d640ab85ca) (w 0x89405e81268167 0x1c9c17d830b0432 0x2ee014872b0f02 0x7fc17982e50165))) (q (q (w 0x8fc6bb82b28167 0x2cc03a8251055a 0x14b430382f10176 0x2ce01480331a4e) (w 0x2ee3038d2702a1 0x11643c85bf0089 0x286172828f0141 0x2f6113890b0ce5)) (q (w 0x147433f84830251 0xab41e780a1017a 0x21a05ec385047e 0x1de05e807718fe) (w 0xe1403b8289047d 0xa469380bb008a 0x88a022c0b3075e 0x8dc022407782b6))))) (q (q (q (q (w 0x13dc10840878176 0x2ce11f80a10462 0xae45c980b50245 0x2d600a85e5052a) (w 0x8c415984eb00e9 0x2ec04380b3055a 0x214a022c04500b6 0x349c1778835051e)) (q (w 0x12ec1d740878e3e 0x1e04395871f010e 0x36ec34640878052 0x15c404385b1024e) (w 0x1c7c39587130e5a 0x11c1d740878052 0xa42023c2f10e86 0x11e3a080470156))) (q (q (w 0x11c34784650e85 0xa401987410e6e 0x6cc4274047810e 0xb9441a82f31686) (w 0x2ae00f813f0b86 0xb941478c6d109d 0xebc14482c7033e 0x21c01481a30156)) (q (w 0x21ec31840ab808e 0x2444172828f1a5e 0xeac3be40898112 0x244416e86610912) (w 0x2243e88d3518fe 0x21c02380ab0f5a 0x56c1144047808a 0xad426340878e6e)))) (q (q (q (w 0x25c402f80670572 0xb940438063012a 0xb7404840638a5a 0xac2df80631872) (w 0x1140198029008e 0x19b409583ae808f 0x11406480390e5a 0xc32031c72b008e)) (q (w 0x1c4c3c08063024e 0x19ba043c0290e56 0x2263a080db0c22 0x2460a186370f41) (w 0x24414f8a991605 0x24402986828123 0xe414883af0112 0x35dc39a40398192))) (q (q (w 0x44c048c68f0e86 0x11c0438039024e 0x1e7a04ac029008a 0x25435187d11426) (w 0xa404382550072 0x192201cc047008a 0x1b2434682dd02ae 0x114014871300c6)) (q (w 0x32404440638072 0x21e02d87410122 0x3640a483070b35 0xa4458182e501a6) (w 0x55c33140898192 0x251434b40918d4a 0x16fc01e82ec812b 0x2541b88384807b)))))) (q (q (q (q (q (w 0x2d416e80cd0122 0x16c03180870112 0xa469380470072 0x13546b14039808a) (w 0x1d9c3b58cdb0ae2 0x349c29680391252 0xb0a01cc0290066 0xa242df81fd03ee)) (q (w 0x11e66489aa808b 0xe12022c0450071 0xa4693871310f2 0x1c9c28f821480c7) (w 0x7d431d40878072 0x147c3e5808985ae 0xa243038087070a 0x18e03180391a4e))) (q (q (w 0x18c395809b0f91 0x1c4a031c0391a4e 0xe445d80290146 0x32433740878052) (w 0x1cd46bb84f70d1e 0x1df204dc7430ae2 0x21c38c80450a4a 0x11601c818b0a4a)) (q (w 0xe40c585250e31 0x1c7c0ad84a8810f 0x56c39b40ab8052 0x2d60cd87928167) (w 0xa240ad80890f5d 0x2ac05180b30b7e 0xcc02280391a4e 0x56c3d640b38052)))) (q (q (q (w 0x349c05580a30166 0x2ae02280290066 0x1dfa051c0a3010d 0x16c04d82890112) (w 0x14943be85250b7e 0x11405580870146 0x7cc01c802900c6 0x59c019852d0072)) (q (w 0x130c2bf40398066 0x18e0b38032808b 0xa4389819b0e69 0x17c1e040878066) (w 0x17e52986d70a82 0x1cda044c1f90e3d 0x104406b409b97c2 0x2ae2c881548147))) (q (q (w 0x40c16483f70421 0x88c15982c105ae 0x782059c2f1095a 0x284c02982110142) (w 0x26c05584ad0566 0x22412a80b3075e 0x22642580330052 0xb5c4b48c8f0571)) (q (w 0x26422a87a10f26 0xac03b825500b6 0x212c01980290112 0x1644425803e8057) (w 0x212c01f802a80ef 0xfcc09e402b8b22 0x8341248107147a 0x137204cc2130e72))))) (q (q (q (q (w 0x136c04c833f17ee 0x1164222812705a6 0x13e40f740998052 0x14b404c88530562) (w 0x1c7c22c8445024e 0x77c01487130e5a 0xb7420883008133 0x1c7404c80970c86)) (q (w 0xac39c871f0e5a 0xbe204bc0330072 0xbc36b409988b2 0x29c32184f10822) (w 0x1cdc3a182f10e6a 0xb5204dc1df0a5a 0x17b4180840900fe 0xbfc331402f805e))) (q (q (w 0xbc208824901ee 0x29a017c7af0e72 0xbc03fc3af0336 0x26c04b852d0f42) (w 0xa401980390056 0x7ac0518300805f 0x7645c7401f803e 0x17c077838b0147)) (q (w 0x13c427c867714a6 0x7c1d780a700a6 0xbe404c845700ba 0x7e0ef84db0a5a) (w 0x26616484370601 0x26433c82870079 0x7c3c9807f05ae 0xa404b809b005e)))) (q (q (q (w 0xe401580330a5a 0x25c40518c38803f 0x3bc2a08cd10716 0x13e4529805f00ce) (w 0x5405381df09e2 0x136c2968029003e 0x7e01c80330056 0x336457f82970769)) (q (w 0x1dfa017c73904e2 0x7c2c8884b09be 0xed414b8614807b 0xe7c2088aed19b2) (w 0x1cdc39a81bb0c86 0xa6c38c405f89b6 0x2fcc17c40679096 0x19c12885250ee2))) (q (q (w 0x14b4014803d00be 0x164401c884b0066 0x192200fc01f0056 0x2f140b1802f196a) (w 0xd2017c0290e3e 0x21c01780b502b6 0x7c00a805b014e 0xcc29680290056)) (q (w 0x1dc044401f8072 0x9442708cb0805f 0xebc0a0808700ba 0x2d5c15084370202) (w 0xf1c26e841f0822 0x13c11e81e70742 0x2ac464c8541005a 0x1ce426d8aa50a26)))))))) (q (q (q (q (q (q (q (w 0xe44258029005e 0x6040c385910066 0x21e4128402d803e 0xbe2c8884b0052) (w 0x2d5a01ec84b02a1 0x50420f84dd0202 0xe844b88c39078e 0x32642a0823d03ce)) (q (w 0x1ce426d8aa51562 0x7c0c3802d0056 0x7e01980390052 0x1d1a015c5910079) (w 0x212c004800f00fa 0x10bc1d7402d8b22 0x15041e1805311e6 0x28419e83950422))) (q (q (w 0x1a412a8280807b 0x2ac01a82b3007a 0xb4015803f04aa 0x7c2c8884b005e) (w 0x159c1e9402b8072 0xac39c84db04f6 0x18c01c801f0066 0x1c0422c8536803f)) (q (w 0x1bd438587030e22 0xae00f80290dee 0x1c2a016c01f0041 0x7c01486f70162) (w 0x1a2c10f80ac805f 0x1bdc37a870b002e 0x2072019c01f0052 0x101c35d4035843e)))) (q (q (q (w 0x7c03740398d86 0x1714020825a807b 0xf601e816c809f 0xce01e80330055) (w 0x7c405823b0be5 0xfc01ec0330362 0x14c2df816680a7 0x2c401980290e26)) (q (w 0x59c0194053807a 0x14e02985b100bf 0x14c0178d9b00bd 0x12dc0b6402f807a) (w 0x13440b3403d805e 0x14e019802f0052 0x17c2c28cad0e55 0xf6017803d00a6))) (q (q (w 0xcc01e8d3302cd 0x13437a4033805e 0x39c09180c30d16 0x7c14a82b9072a) (w 0x412b858f0002 0xac019802f0b1e 0xa401a86f68003 0x1c2c02f8001003e)) (q (w 0x600f86fb003e 0xae398865f0e75 0xbe2f280a90cdd 0x600f80210001) (w 0x1bda019c01f14dd 0x1bd2014c01f0052 0xa4000801f00a2 0x1c445ff8da2806b))))) (q (q (q (q (w 0x7c37a87030e02 0x7c00b40298052 0x8b434540298052 0xa400f86f50e02) (w 0x82200fc01f0e1e 0xcc00f802d006a 0x7e00f802d006a 0x600f84130001)) (q (w 0x1f1200fc5290195 0xa9c00040298382 0xce1708000805b 0x201ac2e70001) (w 0x72c000403d8b8e 0x1462268000809b 0x2029c1210001 0x47c000405f8232))) (q (q (w 0x19e165800080c7 0x2034c2d10001 0x21f4000406f85c6 0x1f6442800080ef) (w 0x203fca9f0001 0xe4c00040878ae6 0x25e12c80008113 0x2f5204cc2010001)) (q (w 0x2efc000402d805a 0x28658580008137 0x2051cd5f0001 0xa6400040a79a96) (w 0x2ae68c80008153 0x2056cdb30001 0x319400040b39b52 0x2ee6d58000816b)))) (q (q (q (w 0x205eca6b0001 0x17fc00040bf859e 0x32e56d80008187 0x2067c60f0001) (w 0x2e400040d78d5e 0x3660e180008173 0x206dcda70001 0x35400040e5936e)) (q (w 0x15602a800081ab 0x1dfa000c3970001 0xb2014c7af0052 0x106405740db81b6) (w 0x3be0198a5e81d7 0x1a2c38882df05b1 0x1b0207bc6f7002e 0x3ee16283b9094a))) (q (q (w 0x1bf2063c0c70e81 0x81459840fd8942 0x122c05440ff91d2 0x201c0558a3e8203) (w 0x40e33b865501de 0x33a083c033062d 0x8c045410982e2 0x2a42085c14b0292)) (q (w 0xd5c013410d81d2 0x53c03980248227 0x74059402581ce 0x76016807d0136) (w 0x741ab80e9004d 0x22c5f4401d80c6 0x1e541d340278152 0xfd439b8bcb0cde)))))) (q (q (q (q (q (w 0x33c0de81b6822b 0x963038024822f 0x23943888d39040d 0x340c2db86250f5e) (w 0x4540588119875e 0x16403b8025075e 0x46412840259a06 0x940848acb021a)) (q (w 0x340c054803d0186 0x35343624025814e 0x1b0c42786bb0c4e 0x1a4005802680b3) (w 0x29c0db81bd019e 0x8ec05480250faa 0x45a005c0a71a06 0x2c002823b0faa))) (q (q (w 0x2a40538d03004a 0x213c06086ba800b 0x14c01680b30176 0x74681400b80c6) (w 0x16441d7870306f2 0x1430382510b1e 0x7606a873c800b 0x1a1433f81d70cc9)) (q (w 0x12012c2fd050e 0xea002c0a91992 0x9e38186791662 0x422002c0a30009) (w 0x3d2016c03d0186 0x44a01dc3af120a 0xb2058c0e900c6 0x16740cb40c18142)))) (q (q (q (w 0xcc02e80111a6e 0x33e05480bf0132 0x2fc06781770579 0x28c0548005075e) (w 0x21c03b80c1014e 0x33e002803d005a 0x1dc206ac2451be5 0x122407f87a905b6)) (q (w 0x3d61df805d0312 0xc08580810295 0x2a001c0a9019e 0x402005c0030146) (w 0xc0588d030c0e 0x11540c240cf8016 0x41a07fccc9077e 0x5e403f80070702))) (q (q (w 0x19da07fcacb01fe 0x32cc22a879301d6 0x3fc075c0a70b1e 0x2c06783af00ba) (w 0x14054800300be 0x4469b803a8007 0x26408580770066 0xf40618087005a)) (q (w 0x52c01180150152 0x1600180050292 0x1aec005c52508a9 0x46031805300fa) (w 0x115434b81590ca9 0x1e4a011c05b0332 0x2b2c01187710016 0x17c02d80eb0022))))) (q (q (q (q (w 0xe00180050152 0x2a403689e11991 0x1a2002c0c1007a 0x9407b400b82e2) (w 0x13ec00240118faa 0x1c041c8879e800b 0xbdc03340238c0e 0x5cc0be817102fe)) (q (w 0x14031805f00a6 0x12441de85e6804b 0x34c4078411092a 0x2a24681814d075e) (w 0x294427780250102 0xc01e800500be 0x12dc4f08046805b 0xb401e86070152))) (q (q (w 0x26c0a98666805b 0xce03180530166 0x118c1d78ccd0055 0xbc3ea80850022) (w 0xc01e8a510146 0xb4002805f0152 0x192c6c4873c8023 0x122a015c7310e76)) (q (w 0x181c05480a70b4a 0x29cc3b740118022 0xb6349877d0efe 0x16441d780b10111) (w 0x1082017c58f1a06 0x2fe4070814d0036 0x17c2218491004a 0xf40018011000a)))) (q (q (q (w 0x149401688ba8023 0x17c05480110606 0x28c5bc4011800a 0xf341a087f709ca) (w 0x1402980ab1a6e 0x29c24f80030172 0x28c04240258022 0x14c054808b1bf6)) (q (w 0x940538003000a 0x19dc3da8684805b 0x104400c80af013a 0x13bc12b824b075e) (w 0x1a00cc6071966 0xb400c8c2700fe 0x43c05480a7004a 0x2e4002802f00be))) (q (q (w 0x312003c0030022 0x35c06a8cf505a6 0x5ec0bf884f015a 0x17c029807d02e2) (w 0x2ac003800500c6 0x1ed46b940198022 0xef466480750046 0x5341d78d6f01a6)) (q (w 0x2a400c80811512 0xc2778607021e 0x66003800500be 0x5fc15280a304ed) (w 0x18c02980a902f6 0x640038011000a 0xb63bd8d708047 0x11cc1f4840b0299))))))) (q (q (q (q (q (q (w 0x9b4074856915be 0xc002805f1406 0x4e4339402f807a 0xebc03585250dfa) (w 0x64011802d005e 0x17c00184ef0152 0x792003c007000a 0x1c0088003004a)) (q (w 0x35c22f8c128033 0x2cc0b8884f015a 0x14031805300fa 0x64008800701de) (w 0x1bc02680d68033 0x10ec06881050702 0x3840a6801b1186 0x14031805f0032))) (q (q (w 0x44001800701de 0x104a002c1670007 0xc7434540078006 0x2008c711002e) (w 0x1b9c3b84017969a 0x6e57b80008033 0x54001841317c1 0x10644de40238e6e)) (q (w 0x1cdc3378023075e 0x940788734804b 0x8c42f80030826 0x247a011c66f0e6e) (w 0x13c012c7d5199a 0x1cec00184130152 0x3ec24a402d814e 0x1e540158c630822)))) (q (q (q (w 0x104c053802d075e 0x8c37b80030152 0x7404d814a8047 0x1240508a890057) (w 0x2a40b3873b032a 0x59c063402d8006 0x1cc4001802d075e 0xa2c4f080230dee)) (q (w 0x116422540238006 0x23c3618c1705aa 0x32a016c0e701d2 0xb600a802d0406) (w 0x53c03480731681 0xbe001828b0152 0x94467d844b17e9 0xee664805f00ba))) (q (q (w 0x33241b085eb005d 0x2a40118001043e 0x267201ec003000a 0xec02e80478942) (w 0x2a4016803d00be 0x1400080150046 0x410f80190006 0x6600180a90046)) (q (w 0xc2016c1610399 0x2f341a0833909c6 0x25c296828b009a 0x101402a8045080a) (w 0x180a018c28b0a5a 0x9c011802d0752 0x2dc54b80a90046 0x2da013c0a91992))))) (q (q (q (q (w 0x32f426780270076 0xc00c83af0062 0x660548cc90046 0x8c0018015002d) (w 0x5e00c82910152 0x19fc5fe841b0f91 0xb40548b4d0e16 0x8c0548005032e)) (q (w 0x5c1d780190522 0x5bc3d34017800e 0xba200cc6790f5a 0x5c20980230036) (w 0x33ea00dc0030152 0x32f412887e315ee 0x104c05380230036 0x6e00180a90a02))) (q (q (w 0x16e468983950d2d 0x33ec025815302ba 0x29c011801b048e 0xc05480170a02) (w 0x1c2c10f80f6804f 0x2a420980270042 0x9e00b80230006 0x16e43b780f30f3d)) (q (w 0x94402d804b12c2 0xb60548cb31a4e 0x1a0c33f84d70cf9 0x2a402d802d0ce6) (w 0x2d401a8242805b 0x16e41de89770b3e 0xc145804b1a26 0x5c011825102ba)))) (q (q (q (w 0xb40548cb31a4e 0x179404080328063 0x34c0728149029a 0xc433e819504fe) (w 0x6c0b3802d0a4e 0x8c00180a91a4e 0x4200dc0270522 0x9c148801b0042)) (q (w 0x192008c0170046 0xebc4b08cfb02de 0x1f8c2508bf4802f 0x2fc209813100ba) (w 0x6e00880030516 0x2584098813b0fc5 0x104c0ed83af01be 0xc0b3828b0152))) (q (q (w 0x78c68940238022 0x10409887e30646 0x59c054841317a6 0x8c00b80278006) (w 0x5e00180a902ce 0x11c30d401b8036 0x2fc000805d04a2 0x146420980a70036)) (q (w 0xc14580110be6 0xb669b835e8047 0x8c07a80ab0172 0x2fc05480a70826) (w 0xc600880030516 0xc054801f007d 0x7e0188d270036 0x241400f86dd0031)))))) (q (q (q (q (q (w 0x2a40188023075e 0x44001828b017e 0x59c0ed812c8033 0xc14585f30a32) (w 0xa2c23885f2803f 0x7e00f8d270006 0x1c2a00cc01b0032 0x1c0422d841301fa)) (q (w 0xc14580bf0d16 0x6438180110032 0x8e00181da8037 0x1c24291802704a1) (w 0x6401188190152 0x11ea00dc0050036 0x2a400c87090a46 0x66002801b197a))) (q (q (w 0x2e414580ab0059 0x6c61982bc8037 0x16c00a80a90826 0x4400c828b017e) (w 0x2582008c0050006 0x2fd40988cfb01f2 0x2a428082510b2e 0x14010805b0b2e)) (q (w 0x5400889050006 0x5c00f40118032 0x4600c80210022 0x7f200bcc5f00c9) (w 0x261c31340198faa 0x6e0e98acb0176 0x188435d807318e9 0x1dc56589870296)))) (q (q (q (w 0xf6a00fc3af0022 0xa2c029805102ea 0x7c36240238006 0x9439d401f930e) (w 0x21ac03040258dee 0x1e7c1318660804f 0xc1437e402d8d46 0x9c016816b18be)) (q (w 0x4400180bd0002 0x60548005004a 0xbc03480dd02e1 0xc02880110516) (w 0x6e00d8010804f 0x10a420683650bad 0xc07180bd086e 0xb600880771596))) (q (q (w 0xb40118987004d 0x87c00880771596 0x2b2c03b802b0036 0x9e05482350022) (w 0x1742448bf50415 0x1411a8011017a 0x11fc3b7402d8152 0xaf40dd87991a7a)) (q (w 0x2a401683af0052 0xb60028027077e 0x1940c982890891 0xac1c1821f17ea) (w 0x4456580770036 0x1dba017c0050152 0x16e431c8d3d0086 0xebc01482bd00ae))))) (q (q (q (q (w 0xefc01280010706 0xbc3ea80051032 0x7a000c0a9005a 0x6c06d80111596) (w 0x1dc00a80051596 0x281a00fc0110002 0x252c1df847f00be 0x16c00f80371872)) (q (w 0x2a000c0050002 0x1c000400b80a2 0x344c56080648003 0x1f246c4877c803f) (w 0x38401140258f86 0x4403b814d0296 0xac00e88088053 0xa0c00c401d80ee))) (q (q (w 0x104c626801d004e 0x400280110006 0x5c07b40198152 0x74054801b043e) (w 0x3da00bc0110002 0xe0c00b87d5003e 0x640548011003a 0x1cca00bc001000a)) (q (w 0x2a40028cb3195e 0x5e00380168033 0x2a4045809f0195 0x1944413865a8037) (w 0x1a4a00fc65d08ba 0x55c34f869d1b12 0x7e00f802780b6 0x2b2c01189870015)))) (q (q (q (w 0x4403b80030516 0x394013400b802a 0xe7c00d8c7b01c2 0x110c62684950506) (w 0x1cc02d80110152 0x332011c0150052 0x9200fc05b003e 0x38400d83670512)) (q (w 0xa4011801f01ca 0x74010805b002a 0x2c3ea80050022 0x6e0548001002e) (w 0x64048811d0129 0x8402d8597002a 0x4406480170016 0x2a4000801b0a02))) (q (q (w 0x3d405440018006 0x1640298986802b 0x5e00880771596 0x2fc00b80050029) (w 0x5600080030516 0xa7413b822f0ac5 0x5e00880010152 0x2a4689807904a5)) (q (w 0x2cdc01286608033 0xefc00282bd002e 0x5402d805d0016 0xc14580bf0152) (w 0x1b4a002c0070002 0x201c05581030b72 0x407780ed011a 0xeb400c40078022))))))))) (q (q (q (q (w 0x1f8c68983af02ce 0xc00280070126 0x73a005c1310022 0x1fc2938adf001a) (w 0x79400583df02f2 0x140778167000e 0x4001828b0022 0x2ac088835e800f)) (q (w 0x4400280ef100e 0x2e00080030516 0x24c40b800704a1 0x1400581e50006) (w 0x2a428080010022 0xe00480018006 0x2002c00f0001 0x1ad400040078026))) (q (q (w 0x2e3aa80008013 0x1c001800500b1 0x3e13a8000801b 0x1ec0a680d30829) (w 0x3402d8c7500e6 0x1c431387470ea6 0x1d3c053875b001e 0x14000800b0012)) (q (w 0x1daa004c0070006 0x2e000874f0b72 0x189c3a584470105 0x29c3ad800b0012) (w 0x1c00280030002 0x11fc29c891e8013 0xe414580a48017 0x2c039814d01a6)))) (q (w 0x1d1c0048b87069a 0x29c3ad800f0c4e 0x40018005000e 0x406c80010df6) (w 0x146 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h79 h80 h91 h95 h103 h109 h111 h117 h123 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2576621 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1156,Z2200,(R u63 Z3271 63)⟩,⟨(R u79 Z331 79),(R Z1367 u155 155),Z2435,Z3937⟩,⟨Z607,(R u63 Z1568 63),(R u117 Z2749 117),(R (R Z4040 u91 91) u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R Z3016 u126 126),(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z118 65),Z1192,Z2240,Z3613⟩,⟨(R Z400 u80 80),(R Z1441 u91 91),(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1666 1) 34),(R u63 Z2823 63),Z4057⟩,⟨(R Z967 u91 91),Z2013,(R Z3096 u188 188),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z1226,Z2267,Z3896⟩,⟨Z460,Z1490,Z2624,(R Z3997 u109 109)⟩,⟨(R Z723 u80 80),(R u98 Z1740 98),Z2901,Z4077⟩,⟨Z1037,(R Z2059 u103 103),(R u63 Z3140 63),Z4155⟩⟩,⟨⟨Z276,Z1288,Z2341,Z3916⟩,⟨(R u79 Z543 79),Z1527,Z2681,Z4023⟩,⟨Z796,(R u98 Z1827 98),Z2958,Z4097⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),(R u63 Z3240 63),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1165,(R (R Z2219 u111 111) u123 123),Z3317⟩,⟨(R u79 Z343 79),Z1401,(R Z2459 u176 176),Z3943⟩,⟨(R Z614 u80 80),(R Z1628 u160 160),Z2753,(R Z4044 u91 91)⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R u63 Z3024 63),Z4118⟩⟩,⟨⟨(R u65 Z128 65),Z1211,Z2252,Z3641⟩,⟨(R Z405 u80 80),Z1453,(R u98 (R u82 Z2577 82) 98),Z3982⟩,⟨(R Z695 u142 142),(R u98 (R u65 Z1692 65) 98),(R u127 Z2837 127),Z4062⟩,⟨(R u82 Z997 82),Z2019,Z3117,Z4137⟩⟩,⟨⟨(R u65 Z226 65),Z1230,Z2273,Z3902⟩,⟨Z491,(R Z1494 u95 95),(R Z2641 u123 123),Z4006⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1751,(R Z2909 u128 128),Z4081⟩,⟨(R u117 Z1053 117),Z2064,(R Z3198 u190 190),Z4163⟩⟩,⟨⟨Z287,(R u82 Z1322 82),Z2370,Z3922⟩,⟨(R u79 Z556 79),Z1534,Z2696,Z4027⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R Z2962 u123 123),(R Z4101 u126 126)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),(R u63 Z3244 63),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1177 u95 95),Z2223,Z3473⟩,⟨(R Z378 u136 136),Z1413,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3948⟩,⟨Z625,Z1643,(R u117 Z2782 117),(R (R Z4049 u91 91) u126 126)⟩,⟨Z922,(R u98 Z1950 98),(R u63 Z3031 63),(R Z4123 u126 126)⟩⟩,⟨⟨Z158,Z1215,Z2256,Z3756⟩,⟨(R u65 Z434 65),(R Z1471 u157 157),Z2594,Z3986⟩,⟨Z705,(R u34 (R Z1729 u2 2) 34),(R u127 Z2850 127),(R Z4067 u103 103)⟩,⟨(R u82 Z1007 82),Z2051,(R (R Z3122 u123 123) u128 128),Z4142⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R Z2299 u173 173),(R Z3906 u103 103)⟩,⟨(R Z510 u66 66),(R Z1499 u95 95),(R Z2645 u123 123),Z4014⟩,⟨Z788,Z1765,Z2916,Z4085⟩,⟨(R u117 Z1065 117),Z2077,(R u63 Z3232 63),(R Z4167 u126 126)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1329 82),(R (R Z2379 u109 109) u126 126),Z3927⟩,⟨(R Z588 u140 140),(R Z1549 u126 126),(R u117 Z2731 117),Z4032⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z2966,(R Z4105 u103 103)⟩,⟨Z1126,(R u98 Z2161 98),(R u127 Z3254 127),Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1182,Z2230,Z3496⟩,⟨Z386,Z1437,Z2488,Z3952⟩,⟨(R u79 Z647 79),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2806,(R Z4053 u103 103)⟩,⟨Z950,(R Z1982 u167 167),Z3071,(R Z4127 u109 109)⟩⟩,⟨⟨Z184,Z1222,Z2261,Z3854⟩,⟨(R u65 Z447 65),Z1480,(R Z2619 u179 179),(R Z3993 u103 103)⟩,⟨(R Z718 u80 80),(R u98 Z1735 98),Z2878,Z4072⟩,⟨(R u82 Z1011 82),Z2055,(R u63 Z3127 63),Z4149⟩⟩,⟨⟨Z249,Z1268,Z2332,Z3911⟩,⟨Z522,Z1507,Z2670,Z4019⟩,⟨Z792,(R Z1794 u103 103),(R Z2935 u185 185),Z4091⟩,⟨(R u18 Z1093 18),Z2106,(R u63 Z3236 63),(R u18 Z1093 18)⟩⟩,⟨⟨Z310,Z1349,(R u63 Z2390 63),Z3931⟩,⟨Z595,(R u63 Z1557 63),(R u117 Z2744 117),(R Z4036 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u53 53),Z2994,(R Z4110 u103 103)⟩,⟨(R Z1151 u151 151),(R Z2193 u171 171),(R u63 Z3267 63),(R Z1151 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,Z2205,(R u63 Z3272 63)⟩,⟨Z332,Z1394,Z2453,Z3938⟩,⟨Z611,(R u63 Z1571 63),(R u117 Z2750 117),(R Z4041 u91 91)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R Z3017 u126 126),Z4115⟩⟩,⟨⟨(R u65 Z125 65),Z1200,Z2242,Z3632⟩,⟨(R Z401 u80 80),(R Z1442 u91 91),(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R Z669 u109 109),(R u34 (R u1 Z1668 1) 34),(R u63 Z2824 63),Z4058⟩,⟨Z970,Z2016,Z3111,Z4133⟩⟩,⟨⟨(R u1 Z213 1),Z1227,Z2268,Z3899⟩,⟨Z471,Z1491,Z2630,(R Z3998 u109 109)⟩,⟨(R u79 Z761 79),(R u98 Z1742 98),Z2904,(R Z4078 u126 126)⟩,⟨(R Z1046 u53 53),(R Z2060 u103 103),(R u127 (R u117 Z3161 117) 127),Z4156⟩⟩,⟨⟨Z277,(R u18 Z1299 18),Z2343,(R Z3917 u126 126)⟩,⟨(R u79 Z545 79),Z1528,Z2682,(R Z4024 u109 109)⟩,⟨Z797,(R u98 Z1828 98),(R Z2959 u123 123),Z4098⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),(R u63 Z3241 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1167,(R Z2220 u123 123),Z3318⟩,⟨(R Z349 u103 103),Z1403,(R Z2460 u176 176),(R Z3944 u91 91)⟩,⟨(R Z616 u80 80),(R Z1629 u160 160),Z2767,(R Z4046 u91 91)⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),(R u63 Z3025 63),Z4120⟩⟩,⟨⟨(R u65 Z129 65),Z1212,Z2253,Z3665⟩,⟨Z406,Z1464,(R u98 (R u82 Z2583 82) 98),(R Z3983 u91 91)⟩,⟨Z702,(R u98 (R u65 Z1694 65) 98),(R u127 Z2841 127),Z4063⟩,⟨(R u82 Z998 82),Z2020,(R (R Z3118 u123 123) u128 128),Z4138⟩⟩,⟨⟨(R u65 Z227 65),Z1231,Z2275,Z3903⟩,⟨Z492,(R Z1495 u95 95),(R Z2642 u123 123),Z4010⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1752,(R Z2910 u128 128),Z4082⟩,⟨(R u117 Z1058 117),Z2065,(R Z3199 u190 190),(R Z4164 u126 126)⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R (R Z2376 u109 109) u126 126),(R Z3923 u91 91)⟩,⟨(R Z562 u91 91),Z1538,Z2697,Z4028⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2963,(R Z4102 u126 126)⟩,⟨(R u82 Z1119 82),(R u98 Z2157 98),(R u63 Z3245 63),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1179 u95 95),Z2224,Z3488⟩,⟨Z382,Z1432,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3949 u103 103)⟩,⟨Z628,(R (R Z1653 u80 80) u95 95),(R u117 Z2783 117),Z4050⟩,⟨Z934,Z1959,(R u63 Z3035 63),(R Z4124 u109 109)⟩⟩,⟨⟨Z159,Z1216,Z2257,Z3774⟩,⟨(R u65 Z437 65),(R Z1473 u157 157),Z2614,Z3988⟩,⟨Z707,(R u98 Z1730 98),Z2859,Z4068⟩,⟨(R u82 Z1008 82),Z2052,(R Z3123 u128 128),Z4146⟩⟩,⟨⟨(R u65 Z237 65),Z1247,(R Z2300 u173 173),Z3907⟩,⟨Z512,Z1500,(R Z2646 u123 123),(R Z4016 u126 126)⟩,⟨Z789,Z1780,Z2932,Z4086⟩,⟨(R u117 Z1069 117),Z2083,(R u63 Z3233 63),(R u117 Z1069 117)⟩⟩,⟨⟨Z300,(R u82 Z1331 82),(R (R Z2380 u109 109) u126 126),(R Z3928 u103 103)⟩,⟨(R Z590 u140 140),(R Z1550 u126 126),(R u117 Z2733 117),(R Z4033 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2977,(R Z4106 u103 103)⟩,⟨Z1129,(R u98 Z2163 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1187,Z2233,Z3517⟩,⟨Z389,Z1438,(R Z2511 u53 53),Z3954⟩,⟨Z650,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2811 63),Z4054⟩,⟨Z953,(R Z1983 u167 167),(R Z3092 u188 188),(R Z4129 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),Z1223,Z2262,Z3866⟩,⟨(R u65 Z449 65),Z1481,(R Z2620 u179 179),(R Z3994 u103 103)⟩,⟨(R Z719 u80 80),(R u98 Z1736 98),Z2891,Z4073⟩,⟨(R u82 Z1012 82),Z2056,(R u63 Z3128 63),Z4150⟩⟩,⟨⟨Z261,Z1280,Z2333,Z3912⟩,⟨Z532,Z1509,Z2678,Z4020⟩,⟨Z793,(R Z1795 u103 103),(R Z2938 u185 185),Z4092⟩,⟨(R u18 Z1094 18),(R Z2112 u109 109),(R u63 Z3237 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z319,(R Z1363 u155 155),(R u63 Z2394 63),Z3933⟩,⟨Z599,(R u63 Z1560 63),(R u117 Z2745 117),(R Z4037 u91 91)⟩,⟨(R u82 Z901 82),(R (R Z1900 u103 103) u109 109),Z2995,(R Z4111 u103 103)⟩,⟨(R Z1153 u151 151),(R Z2195 u171 171),(R u63 Z3268 63),(R Z1153 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1159,(R (R Z2217 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨(R u79 Z334 79),Z1398,(R Z2456 u176 176),(R Z3939 u126 126)⟩,⟨(R Z612 u80 80),Z1606,(R u117 Z2751 117),(R Z4042 u91 91)⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R u63 Z3019 63),Z4116⟩⟩,⟨⟨(R u65 Z126 65),Z1202,Z2243,Z3633⟩,⟨(R Z403 u80 80),(R Z1444 u91 91),(R u34 (R u18 Z2560 18) 34),(R Z3960 u126 126)⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R u63 Z2826 63),Z4059⟩,⟨(R u18 Z984 18),Z2017,Z3112,Z4134⟩⟩,⟨⟨(R u65 Z221 65),Z1228,Z2269,Z3900⟩,⟨Z472,Z1492,Z2632,Z4000⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 (R Z1745 u66 66) 98),(R Z2906 u128 128),(R Z4079 u103 103)⟩,⟨(R Z1048 u53 53),(R Z2061 u103 103),(R u127 Z3163 127),(R Z4157 u126 126)⟩⟩,⟨⟨Z281,(R u82 Z1316 82),Z2345,Z3918⟩,⟨Z547,Z1529,Z2690,Z4025⟩,⟨(R Z802 u15 15),(R u98 Z1829 98),(R Z2960 u123 123),Z4099⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),(R u63 Z3242 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1171,(R (R Z2221 u111 111) u123 123),Z3327⟩,⟨Z353,Z1404,Z2472,Z3945⟩,⟨(R Z617 u80 80),(R Z1630 u160 160),Z2768,(R Z4047 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R u63 Z3029 63),Z4121⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2254,Z3668⟩,⟨(R u1 Z417 1),(R Z1469 u157 157),(R u98 (R u82 Z2586 82) 98),(R Z3984 u91 91)⟩,⟨Z703,(R u98 (R u65 Z1695 65) 98),(R u127 (R u117 Z2843 117) 127),(R Z4064 u126 126)⟩,⟨(R u82 Z999 82),Z2021,(R (R Z3119 u123 123) u128 128),Z4139⟩⟩,⟨⟨(R u65 Z231 65),Z1234,Z2283,Z3904⟩,⟨Z497,(R Z1496 u95 95),Z2643,Z4011⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1763,(R Z2911 u128 128),(R Z4083 u109 109)⟩,⟨Z1063,Z2070,(R Z3200 u190 190),Z4165⟩⟩,⟨⟨Z289,(R u82 Z1325 82),(R Z2377 u109 109),Z3924⟩,⟨Z565,Z1540,Z2699,Z4030⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R Z2964 u123 123),(R Z4103 u103 103)⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),(R u63 Z3246 63),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1180 u95 95),Z2228,Z3491⟩,⟨Z383,Z1433,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3950⟩,⟨(R u79 Z645 79),(R (R Z1654 u95 95) u128 128),Z2795,Z4051⟩,⟨Z935,Z1961,(R u63 Z3036 63),(R Z4125 u109 109)⟩⟩,⟨⟨Z172,Z1217,Z2258,Z3794⟩,⟨(R u65 Z443 65),Z1478,(R Z2615 u179 179),Z3990⟩,⟨Z716,(R u98 Z1731 98),Z2862,(R Z4069 u109 109)⟩,⟨(R u82 Z1009 82),Z2053,Z3124,Z4147⟩⟩,⟨⟨(R u65 Z238 65),Z1248,(R Z2302 u173 173),(R Z3908 u109 109)⟩,⟨Z516,Z1503,Z2647,(R Z4017 u91 91)⟩,⟨Z790,Z1781,(R Z2933 u185 185),Z4089⟩,⟨Z1070,Z2093,(R u63 Z3234 63),Z1070⟩⟩,⟨⟨Z304,(R u82 Z1332 82),(R u63 Z2385 63),Z3929⟩,⟨Z593,(R Z1551 u126 126),(R u117 Z2735 117),(R Z4034 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,Z2978,(R Z4107 u103 103)⟩,⟨Z1130,Z2170,(R u63 Z3265 63),Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1190,Z2235,Z3521⟩,⟨Z395,Z1439,(R u117 Z2525 117),Z3955⟩,⟨Z652,Z1659,(R u63 Z2814 63),(R Z4055 u109 109)⟩,⟨Z962,(R Z1984 u167 167),(R Z3093 u188 188),(R Z4130 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1224,Z2265,Z3868⟩,⟨(R u65 Z450 65),Z1482,Z2621,Z3995⟩,⟨(R Z720 u80 80),(R u98 Z1737 98),Z2897,Z4075⟩,⟨Z1023,Z2057,(R u63 Z3136 63),(R Z4152 u126 126)⟩⟩,⟨⟨Z262,(R Z1282 u91 91),Z2336,Z3914⟩,⟨(R u79 Z539 79),Z1510,Z2679,Z4021⟩,⟨Z794,Z1799,Z2946,Z4095⟩,⟨(R u82 Z1103 82),(R Z2115 u109 109),(R u63 Z3238 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1364 u155 155),(R u63 Z2396 63),Z3934⟩,⟨Z600,(R u63 Z1562 63),(R u117 Z2747 117),(R (R Z4038 u91 91) u103 103)⟩,⟨(R u82 Z902 82),Z1905,Z3001,(R Z4112 u103 103)⟩,⟨(R Z1154 u151 151),(R Z2196 u171 171),(R u63 Z3269 63),(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1161,(R Z2218 u111 111),(R u63 Z3274 63)⟩,⟨(R u79 Z340 79),Z1400,(R Z2458 u176 176),Z3942⟩,⟨(R Z613 u80 80),Z1620,(R u117 Z2752 117),(R Z4043 u91 91)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R u63 Z3023 63),Z4117⟩⟩,⟨⟨(R u65 Z127 65),Z1210,Z2250,Z3635⟩,⟨(R Z404 u80 80),Z1447,(R u34 (R u18 Z2561 18) 34),Z3981⟩,⟨(R Z694 u142 142),(R u98 (R u65 Z1689 65) 98),(R u127 (R u117 Z2834 117) 127),Z4061⟩,⟨(R u18 Z985 18),Z2018,Z3113,Z4135⟩⟩,⟨⟨(R u65 Z225 65),Z1229,Z2270,(R Z3901 u91 91)⟩,⟨Z486,Z1493,Z2636,Z4004⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1746,(R Z2907 u128 128),(R Z4080 u103 103)⟩,⟨Z1052,(R Z2062 u103 103),(R u127 (R u117 Z3165 117) 127),Z4162⟩⟩,⟨⟨Z282,(R u82 Z1319 82),Z2368,Z3921⟩,⟨(R u79 Z551 79),Z1532,Z2691,Z4026⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R Z2961 u123 123),Z4100⟩,⟨(R u82 Z1114 82),(R u98 Z2152 98),(R u63 Z3243 63),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1176 u95 95),(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨(R Z377 u136 136),Z1412,(R (R Z2482 u111 111) u128 128),Z3946⟩,⟨Z618,(R Z1631 u160 160),(R Z2776 u53 53),(R Z4048 u91 91)⟩,⟨Z917,(R u98 Z1949 98),(R u63 Z3030 63),Z4122⟩⟩,⟨⟨Z146,Z1214,Z2255,Z3670⟩,⟨(R u1 Z424 1),(R Z1470 u157 157),(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨Z704,(R u34 Z1719 34),(R u127 (R u117 Z2847 117) 127),Z4066⟩,⟨(R u82 Z1000 82),Z2031,(R (R Z3120 u123 123) u128 128),(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R Z2297 u173 173),Z3905⟩,⟨(R Z509 u66 66),(R Z1497 u95 95),(R Z2644 u123 123),Z4012⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1764,Z2912,(R Z4084 u109 109)⟩,⟨(R u117 Z1064 117),Z2076,(R Z3201 u190 190),(R Z4166 u126 126)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1328 82),(R (R Z2378 u109 109) u126 126),Z3925⟩,⟨Z571,(R Z1548 u126 126),(R u117 Z2727 117),Z4031⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2965,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),(R (R u63 Z3247 63) u191 191),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1181 u95 95),Z2229,Z3495⟩,⟨Z385,Z1436,(R (R Z2487 u80 80) u128 128),(R Z3951 u109 109)⟩,⟨(R u79 Z646 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2805 u126 126),Z4052⟩,⟨Z949,(R Z1979 u167 167),(R u63 Z3037 63),(R Z4126 u109 109)⟩⟩,⟨⟨Z175,Z1218,Z2259,Z3813⟩,⟨(R u65 Z446 65),Z1479,(R Z2616 u179 179),Z3992⟩,⟨Z717,(R u98 Z1732 98),Z2875,Z4070⟩,⟨(R u82 Z1010 82),Z2054,(R u63 Z3125 63),Z4148⟩⟩,⟨⟨(R u65 Z239 65),Z1267,Z2329,Z3909⟩,⟨Z521,Z1504,Z2652,Z4018⟩,⟨Z791,Z1792,(R Z2934 u185 185),Z4090⟩,⟨(R u18 Z1083 18),Z2094,(R u63 Z3235 63),(R u18 Z1083 18)⟩⟩,⟨⟨Z307,Z1347,(R u63 Z2388 63),(R Z3930 u109 109)⟩,⟨Z594,(R Z1552 u126 126),(R u117 Z2739 117),(R Z4035 u91 91)⟩,⟨(R u18 Z896 18),Z1867,Z2984,(R Z4108 u103 103)⟩,⟨Z1136,(R Z2191 u171 171),(R u63 Z3266 63),Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1191,Z2239,Z3525⟩,⟨Z398,Z1440,Z2538,Z3957⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z2815 63),Z4056⟩,⟨(R Z964 u91 91),Z2011,(R Z3094 u188 188),(R Z4131 u109 109)⟩⟩,⟨⟨Z194,Z1225,Z2266,Z3895⟩,⟨(R u65 Z452 65),Z1483,Z2623,Z3996⟩,⟨(R Z721 u80 80),(R u98 Z1739 98),Z2898,Z4076⟩,⟨Z1025,(R Z2058 u103 103),(R u63 Z3137 63),Z4154⟩⟩,⟨⟨Z275,(R Z1285 u91 91),Z2339,Z3915⟩,⟨Z542,Z1516,Z2680,(R Z4022 u103 103)⟩,⟨Z795,(R u98 Z1826 98),Z2948,Z4096⟩,⟨(R u82 Z1107 82),Z2117,(R u63 Z3239 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z329,(R Z1366 u155 155),(R u63 Z2399 63),Z3936⟩,⟨Z601,(R u63 Z1566 63),(R u117 Z2748 117),(R Z4039 u91 91)⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3007,(R (R Z4113 u103 103) u126 126)⟩,⟨(R Z1155 u151 151),Z2198,(R u63 Z3270 63),(R Z1155 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
