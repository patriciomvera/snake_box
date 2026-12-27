import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 90119) (lf 32439284424723) (lf 136903762043081) (lf 3309929)) (node (lf 11879456911) (lf 136901614182553) (lf 1612345848116297766) (lf 105563585773596)) (node (lf 1269899) (lf 1646787) (lf 9298262528114529304756) (lf 13087752250)) (node (lf 92370185240710) (lf 62128917192777) (lf 3440943) (lf 16912449638))) (node (node (lf 4764852231) (lf 7852171315) (lf 14765670554) (lf 3424633)) (node (lf 15944596496403) (lf 103366643761306) (lf 15906660523) (lf 12885426211)) (node (lf 1286297) (lf 117661167575234) (lf 942139) (lf 12885819456)) (node (lf 15637881001) (lf 16309215443) (lf 3440961) (lf 15637881001))) (node (node (lf 92919001391241) (lf 1396146674501730326) (lf 15101304989) (lf 102264245534736)) (node (lf 14429659287) (lf 139101174472891) (lf 1657386792527921200) (lf 16644333688)) (node (lf 15101075601) (lf 15638012041) (lf 139104060407996) (lf 16643981379)) (node (lf 7315234829) (lf 16443482325) (lf 3440975) (lf 7315234829))) (node (node (lf 112711552868493) (lf 66524816023605) (lf 193520556769360) (lf 102264782405656)) (node (lf 10330573028832560988168) (lf 175926223011888) (lf 134156727763122) (lf 16912449582)) (node (lf 1876137) (lf 15906513101) (lf 3522833) (lf 133055940280416)) (node (lf 35737416622125) (lf 48934106603545) (lf 3440993) (lf 35737416622125)))) (node (node (node (lf 1335431) (lf 133602945179827) (lf 136903762026649) (lf 3285391)) (node (lf 5570207763) (lf 1531963) (lf 66528037642343) (lf 15369207836)) (node (lf 1286173) (lf 1876169) (lf 1693419988130267224) (lf 15369453626)) (node (lf 2751782921) (lf 114912656949392) (lf 3309875) (lf 136355683172466))) (node (node (lf 10134610055) (lf 93091568025198314593337364) (lf 1810525) (lf 3187075)) (node (lf 1237015) (lf 35738222026781) (lf 1663147) (lf 14362001443)) (node (lf 1253521) (lf 7047159881) (lf 8389566557) (lf 14362001475)) (node (lf 32438747504683) (lf 8929188018558074372242) (lf 3547567) (lf 32438747504683))) (node (node (lf 1812045835) (lf 828762948696850582) (lf 14832738461) (lf 117657408552976)) (node (lf 12282159251) (lf 139100906021021) (lf 7852679267) (lf 12482723886)) (node (lf 417827) (lf 1679563) (lf 3260675) (lf 123159664394326)) (node (lf 15906218155) (lf 1540279456911474710) (lf 3277139) (lf 15906218155))) (node (node (lf 1140973575) (lf 106115288719541) (lf 1859683) (lf 117657945423896)) (node (lf 7969822186296669536392) (lf 12953526449) (lf 68727597867093) (lf 13087719478)) (node (lf 1026919682631073954) (lf 183623811153990) (lf 3522845) (lf 1876070)) (node (lf 62125695688745) (lf 66526426882121) (lf 3539297) (lf 62125695688745)))) (node (node (node (lf 1597579) (lf 133603213631667) (lf 136903761928345) (lf 3482023)) (node (lf 14161191059) (lf 3959840795) (lf 108807751456828358694338600) (lf 136349911810076)) (node (lf 10478164998020038557708) (lf 1630279) (lf 136905641238713) (lf 136351925076026)) (node (lf 7046897705) (lf 63227757764691) (lf 3424567) (lf 7046897705))) (node (node (lf 13355901063) (lf 16443154611) (lf 53332555702301) (lf 3416479)) (node (lf 47832447000599) (lf 68723839311925) (lf 68727060930637) (lf 1876131)) (node (lf 1843345) (lf 14564270279) (lf 8389369917) (lf 827459)) (node (lf 12550774955) (lf 7852433491) (lf 3293509) (lf 12550774955))) (node (node (lf 11476787339) (lf 100617260679318) (lf 139103053717661) (lf 133050571571216)) (node (lf 14429642887) (lf 139100905971869) (lf 7718330451) (lf 14362001454)) (node (lf 1466531) (lf 7315497035) (lf 3449251) (lf 14362214486)) (node (lf 15906349229) (lf 972895731106496662) (lf 3424599) (lf 15906349229))) (node (node (lf 9731956875) (lf 136902151184567) (lf 860261) (lf 10201382936)) (node (lf 1286299) (lf 680003) (lf 136905641320661) (lf 15369420854)) (node (lf 30239724199943) (lf 1712209) (lf 3309861) (lf 16242221170)) (node (lf 62126769446957) (lf 66526963769417) (lf 3309923) (lf 62126769446957)))) (node (node (node (lf 1543577607) (lf 8929043885775664726162) (lf 14832787611) (lf 3309941)) (node (lf 12013756563) (lf 103916399583387) (lf 1941731) (lf 12214255651)) (node (lf 1269911) (lf 5839052807) (lf 136905573990584) (lf 117660629778496)) (node (lf 11342766217) (lf 14430150867) (lf 3277117) (lf 11342766217))) (node (node (lf 9740205152083120300038) (lf 16443220149) (lf 12839492372788570325020) (lf 9663963152)) (node (lf 100615582834835) (lf 95509714816837451367415836) (lf 16980484269) (lf 1335408)) (node (lf 15100780689) (lf 15638077641) (lf 139104127525053) (lf 917571)) (node (lf 1417261) (lf 14832804051) (lf 3244363) (lf 1417261))) (node (node (lf 13624500363) (lf 35737953558553) (lf 53332555800657) (lf 10200834072)) (node (lf 48929945346057) (lf 1581121) (lf 134706483585203) (lf 835630)) (node (lf 1417379) (lf 7315496973) (lf 3383707) (lf 15033213024)) (node (lf 1360113478899417102) (lf 118211594469526) (lf 3244381) (lf 1360113478899417102))) (node (node (lf 10035389090457605750796) (lf 136902151184565) (lf 1908965) (lf 138548666662936)) (node (lf 12550643867) (lf 1728707) (lf 139104933028053) (lf 136351656640566)) (node (lf 88858040197222780681601030) (lf 7584096337) (lf 3309863) (lf 16913309820)) (node (lf 97318323159184) (lf 136903762043093) (lf 3457383) (lf 97318323159184))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225610002451) (lf 119311441666201) (lf 3342697)) (node (lf 7674638247921714299016) (lf 7084382990303170461848) (lf 1612345848116068390) (lf 10469531676)) (node (lf 1532059) (lf 1745091) (lf 9298276040562678857908) (lf 117660227125306)) (node (lf 100066766635142) (lf 62128917192721) (lf 3457327) (lf 16241279088))) (node (node (lf 4765048839) (lf 4094107701) (lf 14765605018) (lf 3449251)) (node (lf 29139004497941) (lf 846779546229620890) (lf 15906463915) (lf 12886237248)) (node (lf 1286289) (lf 109964519030918) (lf 207816020082746) (lf 133053792796736)) (node (lf 15637749897) (lf 14430134419) (lf 3473729) (lf 15637749897))) (node (node (lf 110512261243017) (lf 1396146124410372118) (lf 16980353237) (lf 105562780467216)) (node (lf 100615582834823) (lf 139100906021045) (lf 1657386792527724592) (lf 16912449571)) (node (lf 1008911880117485712) (lf 8560262142083443769480) (lf 1139544861982818492) (lf 16644595832)) (node (lf 11879686315) (lf 1761367) (lf 3457359) (lf 11879686315))) (node (node (lf 1171471) (lf 35737953443865) (lf 15101305049) (lf 105563317338136)) (node (lf 14563877015) (lf 175926222979120) (lf 133605831098546) (lf 102266795671606)) (node (lf 1482925) (lf 15906611405) (lf 3522841) (lf 136354475212896)) (node (lf 26941189365777) (lf 53332287348809) (lf 3473761) (lf 26941189365777)))) (node (node (node (lf 1597575) (lf 102816485367955) (lf 136904298930377) (lf 3375473)) (node (lf 3422740499) (lf 4094124083) (lf 62129454243913) (lf 10469818396)) (node (lf 10478020865789331144716) (lf 1745101) (lf 1693419988130267192) (lf 12483084346)) (node (lf 7046766631) (lf 123159329734800) (lf 3326259) (lf 138554706460786))) (node (node (lf 11208351879) (lf 12416622771) (lf 68725987057749) (lf 3309947)) (node (lf 47830433718291) (lf 68723839311931) (lf 15235375275) (lf 14362632278)) (node (lf 1581209) (lf 5973286921) (lf 8389566525) (lf 14362894422)) (node (lf 32438747488267) (lf 1744981) (lf 3178821) (lf 32438747488267))) (node (node (lf 2885804043) (lf 101167352135846) (lf 16980353181) (lf 123154966773776)) (node (lf 14429642899) (lf 139101174472885) (lf 7852679251) (lf 12885426222)) (node (lf 811043) (lf 1663115) (lf 3293443) (lf 14362124374)) (node (lf 12685025453) (lf 1540279456911376406) (lf 3293523) (lf 12685025453))) (node (node (lf 3154255887) (lf 136901614297269) (lf 13060808269526108487714) (lf 123155503644696)) (node (lf 1269787) (lf 106115490054320) (lf 68727597867061) (lf 117659958689846)) (node (lf 1368103) (lf 183623811153934) (lf 3178789) (lf 917605)) (node (lf 35737416622097) (lf 66526426882073) (lf 3162467) (lf 35737416622097)))) (node (node (node (lf 1335443) (lf 133602945163411) (lf 8265118743802991411352) (lf 3506545)) (node (lf 10403111059) (lf 3959775259) (lf 108807751488355205353373736) (lf 138548935098396)) (node (lf 10537361557) (lf 5839069255) (lf 136904835801273) (lf 138550948364346)) (node (lf 7046766601) (lf 47834460741651) (lf 3473719) (lf 7046766601))) (node (node (lf 13356032135) (lf 12685090997) (lf 68725987057693) (lf 3383707)) (node (lf 47832446984211) (lf 35738221912093) (lf 68727060930605) (lf 835619)) (node (lf 1843393) (lf 15638012103) (lf 14020088509751603462204) (lf 1876163)) (node (lf 11611234443) (lf 6241853525) (lf 3342661) (lf 11611234443))) (node (node (lf 13624270987) (lf 1515577) (lf 139103053652125) (lf 136349106503696)) (node (lf 14429905047) (lf 139100905906333) (lf 7718330419) (lf 15033172014)) (node (lf 1859747) (lf 6241787981) (lf 3482023) (lf 133055269191766)) (node (lf 15906218125) (lf 118761685926038) (lf 3473751) (lf 15906218125))) (node (node (lf 9731956871) (lf 101717107875993) (lf 893029) (lf 10201464856)) (node (lf 10537361555) (lf 811075) (lf 136905641320629) (lf 12214648886)) (node (lf 56628540203047) (lf 6510223437) (lf 3326245) (lf 16643981413)) (node (lf 62126769446953) (lf 53332287234073) (lf 3342691) (lf 62126769446953)))) (node (node (node (lf 2617319431) (lf 8929061900174174208146) (lf 14832722075) (lf 3342709)) (node (lf 14161240211) (lf 102816351084699) (lf 1941707) (lf 12215148598)) (node (lf 1269903) (lf 6912794631) (lf 136904768684216) (lf 123158187999296)) (node (lf 15637749927) (lf 133605092925651) (lf 3350935) (lf 15637749927))) (node (node (lf 9740205152083657170950) (lf 1499191) (lf 15101305045) (lf 10939924496)) (node (lf 118207768879251) (lf 106115557187765) (lf 15906480301) (lf 16241279011)) (node (lf 15101075613) (lf 14027399305) (lf 139104597410012) (lf 1597552)) (node (lf 7315234859) (lf 16443416787) (lf 3293515) (lf 7315234859))) (node (node (lf 15944059559947) (lf 66524816023607) (lf 1585320401323098192) (lf 10939990040)) (node (lf 48929945329673) (lf 35738222010417) (lf 133605898215603) (lf 917550)) (node (lf 1482915) (lf 14832738507) (lf 3326217) (lf 15369764960)) (node (lf 1360113478899384334) (lf 1777753) (lf 3318163) (lf 1360113478899384334))) (node (node (lf 10035389090457605750792) (lf 136901614280857) (lf 1941733) (lf 10469359644)) (node (lf 12550627475) (lf 1859779) (lf 139104933028021) (lf 138550679928886)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 3326247) (lf 917606)) (node (lf 1466419) (lf 119311441764505) (lf 3506535) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3244397)) (node (lf 1204243) (lf 9150418326558640242840) (lf 1612345298024710182) (lf 117658213859356)) (node (lf 12550627475) (lf 1679561) (lf 2039929) (lf 123157785346106)) (node (lf 1384489) (lf 123709085556881) (lf 3506479) (lf 16643981424))) (node (node (lf 9597689991) (lf 7852204085) (lf 120960373571738) (lf 3506553)) (node (lf 46732801187861) (lf 102816283967642) (lf 1859787) (lf 548899)) (node (lf 1581213) (lf 1646665) (lf 2072701) (lf 136352327729216)) (node (lf 8560118009301034123400) (lf 133605092909203) (lf 3506497) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 101717107957927) (lf 14832803997) (lf 9664225296)) (node (lf 118207768879239) (lf 103916399599773) (lf 1657386792259289136) (lf 16912769148)) (node (lf 319523) (lf 1663051) (lf 3162371) (lf 16912449603)) (node (lf 12684992683) (lf 48934106488855) (lf 3490127) (lf 12684992683))) (node (node (lf 25839664226315) (lf 66524816023593) (lf 15101305041) (lf 10201096216)) (node (lf 12416393365) (lf 12953559225) (lf 2007157) (lf 105565330604086)) (node (lf 1876141) (lf 14832738445) (lf 3277083) (lf 138553498501216)) (node (lf 62125695688749) (lf 66526963769431) (lf 3490145) (lf 62125695688749)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 123709622395033) (lf 3441009)) (node (lf 5570224147) (lf 4094124075) (lf 62129454243881) (lf 10469900316)) (node (lf 10478164998020038606868) (lf 1876181) (lf 1693419988130136120) (lf 12483166266)) (node (lf 3825606697) (lf 123159329702032) (lf 3424565) (lf 138555109113976))) (node (node (lf 13355835527) (lf 12685058227) (lf 53332555767837) (lf 3342715)) (node (lf 30238247673863) (lf 68723570860061) (lf 129757540335786) (lf 15033172003)) (node (lf 1843353) (lf 7047028745) (lf 8389501021) (lf 15033172035)) (node (lf 10994520700901422022666) (lf 5973385299) (lf 3227973) (lf 10994520700901422022666))) (node (node (lf 5033287691) (lf 101167352135830) (lf 139103322218709) (lf 9664512016)) (node (lf 118209782145171) (lf 139101174472877) (lf 7852679219) (lf 548910)) (node (lf 1368227) (lf 1679437) (lf 3326211) (lf 15369683030)) (node (lf 15906250925) (lf 1540278906820018198) (lf 3342675) (lf 15906250925))) (node (node (lf 3154239499) (lf 106115288719529) (lf 1089996469384528034) (lf 10201374744)) (node (lf 1270046982567772170) (lf 581699) (lf 112434676543674628493180980) (lf 123157516910646)) (node (lf 30239724216359) (lf 183623811121166) (lf 3227941) (lf 1876080)) (node (lf 62126769446959) (lf 66526963769429) (lf 3228003) (lf 62126769446959)))) (node (node (node (lf 1597587) (lf 133603213598867) (lf 9150593986187708924056) (lf 3539313)) (node (lf 12013723795) (lf 103916399648939) (lf 136904835670185) (lf 376867)) (node (lf 12684861595) (lf 6912811079) (lf 136905574121688) (lf 12885450816)) (node (lf 11879653543) (lf 63227757748243) (lf 3506487) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 12416622741) (lf 68725718556701) (lf 83572547584016)) (node (lf 47832446984199) (lf 68723839311917) (lf 13429788191944442740780) (lf 1335398)) (node (lf 10537345169) (lf 13490512009) (lf 139104664527069) (lf 835651)) (node (lf 12550758539) (lf 7852433429) (lf 3162439) (lf 12550758539))) (node (node (lf 11476885643) (lf 35737953558581) (lf 9298167940976408625308) (lf 138548129792016)) (node (lf 118209782145159) (lf 7084401006900703232156) (lf 63228563054643) (lf 827438)) (node (lf 10773348927599370633250) (lf 7315529805) (lf 3514795) (lf 136353804124246)) (node (lf 26941189316623) (lf 972895731106496662) (lf 3490135) (lf 26941189316623))) (node (node (lf 79174434898054) (lf 136901614297257) (lf 958565) (lf 133051108442136)) (node (lf 102814874558603) (lf 1630403) (lf 139104664576213) (lf 12214730806)) (node (lf 56628003266567) (lf 7583965261) (lf 3162407) (lf 16644874360)) (node (lf 62126769446929) (lf 66526963769369) (lf 3359079) (lf 62126769446929)))) (node (node (node (lf 1543626759) (lf 3825639475) (lf 14161633435) (lf 3252619)) (node (lf 14161436819) (lf 103366643826858) (lf 1941675) (lf 12482723875)) (node (lf 1237135) (lf 98531217821732469624815622) (lf 1024115) (lf 15369502784)) (node (lf 12416589993) (lf 16309199059) (lf 3375425) (lf 12416589993))) (node (node (lf 110511187370119) (lf 1396146674501828646) (lf 15101305037) (lf 9664053264)) (node (lf 10268893319) (lf 106115557187757) (lf 1135037413527748780) (lf 16241680498)) (node (lf 15100747921) (lf 15638143177) (lf 139104597409980) (lf 16241279043)) (node (lf 7315267629) (lf 14832836821) (lf 3342667) (lf 7315267629))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 193520556802136) (lf 10200924184)) (node (lf 48932092846089) (lf 1441187618913452080) (lf 134156727894226) (lf 16241279022)) (node (lf 1417385) (lf 15906480331) (lf 3457297) (lf 15033221216)) (node (lf 1360112928808026126) (lf 53332287348821) (lf 3375457) (lf 1360112928808026126))) (node (node (lf 10035389090457605734408) (lf 136902151184553) (lf 2007269) (lf 100066027552796)) (node (lf 1269907) (lf 696397) (lf 9298276040563618513076) (lf 105565599039546)) (node (lf 100616656707719) (lf 7583965201) (lf 3162411) (lf 16241279078)) (node (lf 32439284441139) (lf 123709622509769) (lf 3539303) (lf 32439284441139))))) (node (node (node (node (lf 1204359) (lf 102816619602099) (lf 136904298930389) (lf 3342701)) (node (lf 3422724115) (lf 9150449853405299277976) (lf 1908841) (lf 123155772080156)) (node (lf 12550627467) (lf 1745097) (lf 66527500640313) (lf 12483076154)) (node (lf 3825541159) (lf 123709085524113) (lf 3522863) (lf 16912449648))) (node (node (lf 13355786375) (lf 7852236853) (lf 14094516378) (lf 3539321)) (node (lf 954862087519248530) (lf 1548349) (lf 1859755) (lf 1597603)) (node (lf 1843357) (lf 4899528713) (lf 8389566573) (lf 138551351017536)) (node (lf 1400875) (lf 16309182611) (lf 3522881) (lf 1400875))) (node (node (lf 1006739467) (lf 101717107957911) (lf 16980353229) (lf 13087408144)) (node (lf 118209782161559) (lf 139100906021037) (lf 1990771) (lf 12214255662)) (node (lf 352291) (lf 1486229663507824650) (lf 3187075) (lf 16913031292)) (node (lf 11611234445) (lf 1540279456911474758) (lf 3539279) (lf 11611234445))) (node (node (lf 1140973579) (lf 66524816023577) (lf 123709823844560) (lf 13087473688)) (node (lf 14564139161) (lf 12953559217) (lf 66528306159669) (lf 12214362166)) (node (lf 1876149) (lf 8707854109071898132620) (lf 3391773) (lf 835685)) (node (lf 35737416622121) (lf 53332287348761) (lf 3514795) (lf 35737416622121)))) (node (node (node (lf 1335435) (lf 102816619585683) (lf 136904298930329) (lf 3457393)) (node (lf 12013707411) (lf 3959840811) (lf 66528037642281) (lf 133051376877596)) (node (lf 10478164998020038606860) (lf 1026937276964864194) (lf 1693419987324829752) (lf 133053390143546)) (node (lf 7046832169) (lf 1728595) (lf 3359031) (lf 7046832169))) (node (node (lf 11208417415) (lf 12148170901) (lf 68725987057741) (lf 3391869)) (node (lf 47830433718279) (lf 35738221977629) (lf 1941613) (lf 15033720928)) (node (lf 1581201) (lf 14027399367) (lf 8389500989) (lf 15033983072)) (node (lf 102815948431499) (lf 6241820755) (lf 3260741) (lf 102815948431499))) (node (node (lf 5033517067) (lf 101167352037526) (lf 139103322218701) (lf 9664593936)) (node (lf 12282159239) (lf 139101174472861) (lf 64329148424243) (lf 1597486)) (node (lf 1400995) (lf 6241755211) (lf 3350935) (lf 14362132566)) (node (lf 12684992653) (lf 118761685926086) (lf 3359063) (lf 12684992653))) (node (node (lf 3154239495) (lf 106115288719513) (lf 827491) (lf 15369175064)) (node (lf 12550643867) (lf 614467) (lf 139104933028083) (lf 12214640694)) (node (lf 56628540153895) (lf 183623408467982) (lf 3260709) (lf 16241279077)) (node (lf 62125695688721) (lf 53332287332377) (lf 3260771) (lf 62125695688721)))) (node (node (node (lf 873787397950750854) (lf 6863008549520194945170) (lf 14832787659) (lf 3277173)) (node (lf 14161207443) (lf 103916399648923) (lf 128108407095464) (lf 1335342)) (node (lf 14832607389) (lf 6912925767) (lf 136905574121656) (lf 13087801408)) (node (lf 12416524455) (lf 12470512450370236071954) (lf 3522871) (lf 12416524455))) (node (node (lf 1122313) (lf 16443187381) (lf 68725718491165) (lf 85771570872336)) (node (lf 10268893331) (lf 68723839311901) (lf 16980484301) (lf 917539)) (node (lf 15100780697) (lf 14564335817) (lf 139104664395965) (lf 1597542)) (node (lf 837764100167843978) (lf 14564368595) (lf 3162443) (lf 837764100167843978))) (node (node (lf 13624369291) (lf 31339772813337) (lf 1843297) (lf 85772107743256)) (node (lf 1253401) (lf 9298023808193998979228) (lf 134706483716307) (lf 1876014)) (node (lf 1384611) (lf 7315628109) (lf 3547567) (lf 138552827412566)) (node (lf 1360113478899417126) (lf 118761685827734) (lf 3539287) (lf 1360113478899417126))) (node (node (lf 1187857) (lf 136901614297241) (lf 1876195) (lf 136349643374616)) (node (lf 10537361547) (lf 1663171) (lf 139104664576181) (lf 133053121708086)) (node (lf 56628540137479) (lf 6510223433) (lf 3227943) (lf 16912449637)) (node (lf 106114751766673) (lf 123709622509781) (lf 3424615) (lf 106114751766673)))) (node (node (node (lf 2617368583) (lf 3557187605) (lf 14765670602) (lf 3375481)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 15906660555) (lf 12483584058)) (node (lf 10335993998) (lf 118210990497927) (lf 1024059) (lf 12885737536)) (node (lf 15637815465) (lf 14295916691) (lf 3408193) (lf 15637815465))) (node (node (lf 110512261111943) (lf 1396146674501828630) (lf 16980386013) (lf 100065222246416)) (node (lf 12282175639) (lf 106115557187741) (lf 1657386792527921232) (lf 16643981347)) (node (lf 15101075609) (lf 14564270217) (lf 139104597278908) (lf 16241942642)) (node (lf 7315365933) (lf 16443449557) (lf 3359055) (lf 7315365933))) (node (node (lf 42333143965709) (lf 35737953542169) (lf 193520556802128) (lf 100065759117336)) (node (lf 10330573028832560988180) (lf 175926223011896) (lf 134156727894194) (lf 16643981358)) (node (lf 1482921) (lf 14832771277) (lf 3490065) (lf 15033303136)) (node (lf 1450033) (lf 66526426882133) (lf 3408225) (lf 1450033))) (node (node (lf 9731956873) (lf 136902151184537) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 9150688575524852891828) (lf 12482797626)) (node (lf 100066833784994) (lf 62128917192781) (lf 3359023) (lf 16643981414)) (node (lf 30240126951443) (lf 136904298930391) (lf 3178857) (lf 30240126951443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4a3c7c3a1079d 0x12d23c8c64b03de 0x7d4365479388e6 0x7b4321479583de) (w 0xda23cac7950c7a 0xbcc23f479786f2 0x52c240479985da 0x1e54262479b828a)) (q (w 0x1e7e31985f48f3b 0x1d8a3d0c6230b01 0x19c23d1c75d0912 0x1e9e24487a587ea) (w 0x19ca3d4c6330b39 0x1eae3c2875f07ea 0x169a3d6c093053d 0x1e943ae47af8aae))) (q (q (w 0x188c31047a58efe 0x18323d9c5a10f63 0xc3a3dac6210c46 0x18cc2bf47b78806) (w 0x188431185e08f73 0x14343ddc4610c43 0x1efe24485088f7b 0x17723e0c6330c3d)) (q (w 0x1e7c30f47c38c66 0x1dec1c1864c8f8b 0x16c42ed85708f8f 0xb8a3e4c2ff02aa) (w 0x17e23e5c50d0f66 0x1ea42bf47cd8aa6 0x1f3e3e0858e8aff 0x182a3e8c3a1083d)))) (q (q (q (w 0x187430247d38c66 0x55425a856d0fab 0x12d43ea85ac8faf 0x179c2af44b585fe) (w 0x1f560b981d68abf 0xa723ecc7b90c15 0x7b417147db8422 0x1f7e154868c8fbb)) (q (w 0xf5a3f0c38308c1 0x12243ce47e3818a 0x118428384c48f3b 0x54410a80168fcb) (w 0x1fa6069811e8fcf 0x140a3f5c25b0479 0xcdc1eb47ed846e 0x1f4c2fa47ef865e))) (q (q (w 0x1fce11582168fe3 0x1fd60e281c90a79 0x1fde38d843f0e4d 0x160e2a9858303b5) (w 0x13823fcc4050a35 0xafc38947fb89de 0xb2437e47fd8e4e 0x5a3fec7fd059e)) (q (w 0x17923ffc72b0d56 0x200e2d288018bce 0x201e170880588be 0x17122e1c6110b85) (w 0x20262c285c58bce 0x5a405c5510b21 0x5a406c6c50e8e 0x5a351c7170d46))))) (q (q (q (q (w 0x5a357c6af0e5e 0xc3a34fc7010d3e 0x1eda226c44f089a 0x200c17043fb87f6) (w 0x160e2c185a2889f 0x107a358c6b1002d 0x163a3dbc2f705f2 0x1ecc286480f8c66)) (q (w 0x204e407859c9023 0x15542ca48158482 0x11ec23e853a8aab 0x174631185d0902f) (w 0x187c40cc6330b9d 0x13142ab86149037 0x175a2d3c5a7103b 0x1a6c00b481f8aae))) (q (q (w 0x155c2c3469b8dd2 0x20862e885c08aaf 0x1c64375825b0ea9 0x2096223830e9047) (w 0x1bb437583e50df1 0x20a640c85dc904f 0x18ba415c45f0796 0x66c0b4462f8c62)) (q (w 0x173e3d485ce905b 0x1bb438d825b0ec5 0x1d3435581688f53 0x20be2d582fe8d57) (w 0x20c623d847d0a79 0x1b163bc86c502d1 0x153e0aa854f0ae5 0x14622b9c5bf06d9)))) (q (q (q (w 0x13cc416483389de 0x53428c851b08fa 0x20d623e84de905b 0xb0414f483788ee) (w 0x20ee3dc85dc9073 0x40c08f483d83b6 0x21061d183d2907f 0x210e0a6815104a1)) (q (w 0x211617a82f907b1 0x117c2ee85590ae5 0x15ce27784de8ab3 0x5a423c58305c1) (w 0x18cc2df484981fa 0x120a426c5dd1097 0x13bc28a484f8bee 0x15462a8884e90a3))) (q (q (w 0x207e2cb881f0795 0x1642427c7cd0ba5 0x188c2e045918f42 0xaac15486928f43) (w 0x1c2c154868a8557 0x1a3c154870e90a7 0x19ec15b86e090ab 0x1a5c367801690af)) (q (w 0x2114421801690b3 0x8be11780a69087 0x216e23b847d09b9 0x145a0c0c14d0301) (w 0x93242ec47908fa 0x183a42fc0b9041e 0xf9436f48618aa6 0x58c14248638da2)))))) (q (q (q (q (q (w 0x7ac171428582ba 0x1f663ec84c090cb 0xc3a433c19702fd 0x8cc14f48698732) (w 0x18a42a2486b8456 0x554001856b10db 0x21c61fa850c90df 0x1ea4095825d0cd5)) (q (w 0x19a2439c23b0ec6 0x15fc17048758256 0x1514001487783b2 0x3f435745458a8e) (w 0x9043e7850e8a8f 0x96412d86768f9f 0x5fe0a6817e90f3 0x108243dc25b0d95))) (q (q (w 0x164213487d8206 0x220612e850c90ff 0x47a438c25d10e1 0x5cc24248838152) (w 0x54c23b846c910b 0xb8c40987ea88db 0xe0c0f784c4910f 0x222e244850e9113)) (q (w 0x168a3e9c7d30b7d 0x139429d45538aa6 0x154e2a9860e911b 0x2246261888f85c6) (w 0x107c412c4431049 0x1f663ec81d89127 0x225608283a3084d 0x8fa44bc3bf09fd)))) (q (q (q (w 0x226e16f88999026 0x541fd80bb07a1 0x2236257888c913b 0x108244fc4190541) (w 0x8e429d48a1820a 0x8e427f48a38a82 0x21d2452c5410a76 0x21d611d882304ba)) (q (w 0x1502453c3bb0751 0xa92454c2a7095e 0x5cc11e48ab8206 0x22be1e08540915b) (w 0x22c617b82f9084d 0x21222dbc6290b6d 0x119421148498e86 0x22ce160853e88cb))) (q (q (w 0x22d636d81eb0c9d 0x1e5445a48b783da 0x22e612e8724916b 0xb5a45dc3a1084d) (w 0x188c2fb48bd82ba 0x230621e8422917f 0x107a461c43d061d 0xab434048c5887a)) (q (w 0xbc01983d8855b 0x231e1de830e8d03 0x10822dfc7c10b7d 0xff418747c186b6) (w 0xef421048c987ee 0x102c18748cb861e 0x233e0ae8286919b 0x1402468c11b0069))))) (q (q (q (q (w 0x234e28a851b046e 0x143246ac43b1185 0x7ec15248d787d6 0x236e407860a91b3) (w 0x145428c81a1092d 0x237e1a5842691bb 0x6022c3c81d0b0d 0x2386126881d832e)) (q (w 0x196c00b48e384a2 0x21b42d5465b8cce 0x21ba436c2ff0006 0x140a472c1fd0402) (w 0x5a473c5370472 0x11f4469415782ae 0x11a426f48e98a2a 0x23b6108825091d7))) (q (q (w 0xa92477c4870a2d 0xaf415048f18422 0x23d61db841e91e7 0x23de36382590cb9) (w 0x184a227c44f08b9 0xe841e948f98bce 0x111c1a4842291f7 0x1f8e1fd87e291fb)) (q (w 0x117247fc3c109b9 0x10fc29f490187ce 0x125420085149207 0x14540d08518920b) (w 0xf6419883d28343 0x14841d08782920f 0xd7c1b280829213 0xd960e087c886bf)))) (q (q (q (w 0x1f2629d849f09b9 0x138a3e0c7c1084d 0xadc16f490b8422 0x8c426c84fe921b) (w 0x204640882de921f 0xa92488c103053d 0x40c21389138956 0x245e426845a922b)) (q (w 0x118248cc37906d6 0x2332414c3cb1052 0x1eec28748cd880e 0x21a23ddc48907ea) (w 0x1e54171486985ee 0x23e647c85e49237 0x12fa48ec21109bd 0xda21c0c48b0702))) (q (q (w 0x175248fc461109a 0x248611f85558aaa 0x23c2491c379097d 0xddc2304925836a) (w 0x5f4139824e924f 0x117447c84be9253 0x16ce2d982fe9257 0x122423f87c50a1d)) (q (w 0x163a496c6d90db6 0x2c4414458f8f86 0x24c62ee845e925f 0x1f9a2eac5e70ba9) (w 0x4c41c44933836a 0xde448f493588ce 0x165e2d48596926f 0x24e61e7803107a5))))))) (q (q (q (q (q (q (w 0x107c1e0849909b9 0xc8c1e7493b8936 0xde422f493d9272 0x25061bc84c2927f) (w 0x92c126802f0301 0xd8c1ae841e9287 0x1b3c49d830f128b 0xe0c22f493b8dae)) (q (w 0x18442f1845e928f 0x252e25f89498c1e 0x183c30885e308c1 0x40c364460f897e) (w 0x253e211894d8a3e 0x12dc370836306ba 0x1b3c49d839d061e 0xd84233435d8dae))) (q (q (w 0xeec46e436186c6 0x197249dc30f119a 0x18a42d54951827a 0x11fa2d5c2ff0bd6) (w 0x17441e449538912 0x82426f49558bc2 0x16b417f495789e6 0x2566277853a8b5b)) (q (w 0x1f024adc90d0d95 0x1b5c367830f129a 0x23161a488c4929b 0x1b844aec82512b1) (w 0xd7436b86cf129a 0x257e0cd8496929b 0x2586279820909c1 0x10524b1c46908fd)))) (q (q (q (w 0x25961e783d9018e 0xc542d8c5b105fd 0x11a42b8847f0bb6 0x13ac0c684dd02aa) (w 0x143c26284e509d2 0x18942fd86130f7e 0x116c25985e50bce 0xc561bc84891256)) (q (w 0xc542148349083d 0x1b34369893d07b6 0xd3436c86d50d2a 0x1b6c36b86cf061e) (w 0x140a275c94d0dbe 0x259e26e84e30462 0x1b3c18788c509d5 0x218c18a44eb8dae))) (q (q (w 0x107c214843d0da6 0x1a5436684eb0692 0xc3c1a686d90daa 0x1b7c36d86d70d9e) (w 0x99c16f4315929a 0x1b841a4889289d7 0x1b5c367830f062a 0x25360de84b4862b)) (q (w 0x116c4b4c6210a11 0x150429e842909ca 0x12140c5849292d7 0x2ec32e418b88fe) (w 0x2ee1ed83f507a6 0x107a4b6c84d08bd 0x129446e896f877a 0x25ce083842692e3))))) (q (q (q (q (w 0x13c426e86d712e1 0x245c3cb4971862a 0x25d616686ca922f 0x16fe3cb85bf0f7d) (w 0x1b4443183170db6 0x1b3c20f8345127a 0x139436c89710dbe 0x25de18a83c1077e)) (q (w 0xc2c4bb89350da5 0x25de18a83c1077e 0x13744bcc4a5083d 0x25ee4bb8315077a) (w 0x1b4c431837908b5 0x177420f84290876 0xc5c23f85f50c66 0x24f436d86d10912))) (q (q (w 0xc5436c86cf094a 0x137423489710dbe 0x1b6a18ac97b12ee 0x17da4b8c6d912a6) (w 0x25c43cb85f78f42 0x1f0c2fa47a18db6 0x3bc15f829e8f87 0xc5c1bc8916857f)) (q (w 0x109c21083450852 0x189429387be922f 0x24ac22d85e50bce 0x1796226853a8a4f) (w 0xc3a2f3c3170f2d 0xe7418a49778692 0x1b5c36788c312f7 0xe1409f879c92fb)))) (q (q (q (w 0xfac233865d06e2 0x182c2e983c707b6 0x17d42fc86330c22 0xe84368831712e2) (w 0xe3c4bd830f12fa 0x1b3c18a84690db2 0x253a09fc6db0dae 0x4fc36f893b087a)) (q (w 0x135c25285e50dc2 0xc541ae86cf0dae 0x179640d83c6827f 0xb8a2fac31106d9) (w 0x150437045f984b2 0x1b240db851f038a 0x15421e86970206 0xd2421e84ad0846))) (q (q (w 0x1b3c36b839d061e 0x4fe09f831506ba 0x8ba236c2fb08d9 0x54410d422f811e) (w 0x60e0a681828437 0x140227fc47d09fd 0xbd4190450188fa 0x8660a882188643)) (q (w 0xea20dbc14f036d 0xbd419143a985f2 0x13f623e84fc8647 0x1fb210bc151042d) (w 0x11f4281463388fa 0x125e23c84968a07 0x1fca25ec47b0979 0xb6445a469782a2)))))) (q (q (q (q (q (w 0x1fb60a6886685b3 0x225a3f9c2f9114d 0x11f4487486788fa 0x229e1e088e6912f) (w 0xc72276c47509d9 0xbbc1a3431d85da 0x51e0a381ac868f 0x124a0d6c4710921)) (q (w 0x524102449188e2 0x5e60a28178840b 0x5ea1cbc2f1072d 0x52c235417b828a) (w 0x124e061892888d7 0x212243ac8750ea9 0xf9c49748498d82 0x152e2a58002916b))) (q (q (w 0xa2a6c54d0005 0x15ac0aa40038a92 0x15ae2b681548a93 0x5522b6c56f02a9) (w 0x163411441558ae2 0xbfe2d782fe8453 0x148a2b7c62b0a45 0x18c42b345238c5a)) (q (w 0x8a631182288acf 0x15822aec6110ab9 0x16a42b145618b52 0x15a62d485688ac7) (w 0x16d22b8c6290bd5 0x18a42ba458d8c52 0x15f6314857c8aeb 0x15da2d4c61d0bd9)))) (q (q (q (w 0x18742b545778c3a 0x16b630e85ac8ad7 0xa2d7c6090bdd 0x18242b640038c12) (w 0xbfe30482fe8adb 0x172a2dac5db0b75 0x176c2a545bb8bb6 0x16c62ed85b08a97)) (q (w 0x15ea2adc59b0ab5 0x166c2c5457b8b36 0x15362cd854c8b17 0x5a0a6c14d002d) (w 0x54c00b415b82b6 0x53e0a7801682a7 0x5a0a8c151002d 0x1ad400b415982b2))) (q (q (w 0x172e35e80168b37 0x5a2edc6b9002d 0x18ec00b45eb8d82 0x260048168802f) (w 0x5a2007c00f02d1 0x1a9c0b440138026 0x11bc179846a82d3 0x11be39986b088d7)) (q (w 0x229a2f6c3bb112d 0xbec0a945ef88fa 0x5a6399816882a7 0x172a2cdc7370b35) (w 0x1cec2ed45cb8e7e 0x17ae3a185ea8bb7 0x11fa00bc647002d 0xf7c2d84609909e))))) (q (q (q (q (w 0x17943df43df87d2 0x91e123869687d3 0x1796007800902a1 0xb8a308c2a905bd) (w 0x25c471461d84ce 0x154c2614623800e 0xee447f455385c2 0x137c1dd84e28c53)) (q (w 0x18b6077829e8c57 0xb8215ac2b50a9d 0x54a318c79510ae 0x130a31dc0cf0192) (w 0x1ecc287464790c2 0x2442c46a785c6 0x23aa358c00f0026 0x32412646b583f6))) (q (q (w 0xb042a046b98426 0x1b060ca824a8d7b 0x1a6034831b06d9 0xc3a399c31106d1) (w 0x10ee36786d70876 0x1b5c13c827d0d61 0x1cce39983ce8f67 0x12fa427c0b10791)) (q (w 0x16c43004897895e 0x229e08184228c03 0xf4c49c809310b1 0x107c210805711cf) (w 0x23fe21d893491d7 0x243e11f84cf0a19 0x1b22494c51d0db9 0xedc21081030a42)))) (q (q (q (w 0x1b3c36b830f11fe 0x10ee09f86dd0876 0x227644e80c510b1 0xb8a47fc4f90a75) (w 0xc5c23f45a78b4e 0x188e04e8622926b 0x1b2c3ca861d0cb9 0x13fa30ec13b026e)) (q (w 0x4e430e493b8472 0x187601683d88273 0x24ee29d893b0a81 0x16944a7c80108c1) (w 0x1ac636b86b092f7 0xc3a010c0210639 0xf5a228c45108a6 0x16ec2f844538182))) (q (q (w 0xdac010836892fb 0x143c11284ec8043 0x13dc26f497f8a12 0xd4c1a7836889ef) (w 0x13400e854c86a7 0xe5a4c0c36d06d2 0x260e1e383cb011a 0x2341cb89810b99)) (q (w 0xbfa2e6c3c70796 0xe3c2e48315064a 0x1b3436a83c71306 0x176421c42ff8dba) (w 0x1341a345c98b5a 0x11824c1c36d06d2 0xd5c4a6498586f2 0x253624484bf098a)))))))) (q (q (q (q (q (q (q (w 0x1b7c36686d50db6 0x23ae1d088ea930f 0x262645d80f708a9 0x262e16f880308b9) (w 0xd2c18283071311 0x6da4c4c3a1062a 0x22741e8498d838a 0x263e06388fa913b)) (q (w 0x237a4c8c42910f9 0x14843648993820e 0x265e1a58422932b 0x132c3df4999820e) (w 0x178440c87b1078e 0x1f344b8499b8bba 0xf1c1f485d30992 0x266c22d8991071e))) (q (q (w 0x1b6418b86db06f2 0x1b2443186d10dbe 0x16f24c8c6dd0a42 0x26764c1899b9302) (w 0xf224cfc22f01d1 0x40421149a18996 0xb0415049a38696 0x269e4aa845c934b)) (q (w 0x1b6c3e484e50b7d 0x1b8436c841f068a 0x1b6418b86c90a3e 0x1b44431899110fa) (w 0xaa422745bf8dbe 0xf1c1d887be8f93 0x212c40c87b10b9a 0xde422d85dd0bc2)))) (q (q (q (w 0x17bc31649a9862e 0xc1418384e108aa 0x147c36483150422 0x26a436d49ab8dc2) (w 0x1a5436685bf0852 0x264426388630dbe 0x11722dfc6d10db2 0x16d44c149ad8866)) (q (w 0x26a423583530be2 0x1b3436d897106f2 0x1f342e184c70d2a 0xc5c1c783c70ba6) (w 0x16fc4c886df0db2 0xf622dfc6d110c6 0x12bc30748638152 0x1b6424483791276))) (q (q (w 0x21f41cc86df0db6 0x147437085210d92 0x117a4c8c5bf0dba 0x212c2f1860b130e) (w 0xf4418883690b86 0xd1436c8859018a 0xde4210841f020a 0x8621e8c9990db6)) (q (w 0x26a61508987845a 0xc7c1eb49af854a 0x1b3c25b830f1363 0xf6c28e86e10dae) (w 0x1484364899910b2 0x216406288a50dba 0x19741e883a30732 0xf6c1f883ed07ea))))) (q (q (q (q (w 0x1b8436489991322 0x1b5c36e851d0a42 0x21621e8c5bf0dbe 0xcc41ec809301a2) (w 0x108420f8057062a 0x16fc1e883a111d6 0x1e4c17e897e87a3 0x8942a786070c36)) (q (w 0x1efc28781bd031a 0x178443087b1098a 0x122422d892b0bc6 0xf4c060865c844b) (w 0xde411283db07ea 0x1b741d086d90db6 0x1a5436a85210a3e 0x21ec0bc46078852))) (q (q (w 0x15244b585750582 0x6f4257818d0636 0x12fc28789710902 0x122426484e7098a) (w 0x1a5436a86d90f7e 0x1b6c1bc851d0dc2 0x17843cf88610f62 0x63622d85dd0bc6)) (q (w 0x22720dec6db06f2 0x25b43cb431b8dae 0x21640828427068a 0x197418d8311063e) (w 0x26540de83db07ea 0x6320dec6db06f2 0x1b6c1bc86dd0852 0x6d43f18858831b)))) (q (q (q (w 0x122425f84af095a 0x1b5c36786d908da 0x10a422f85e310c2 0x122444b84ac8637) (w 0x216436c846d036a 0x178c430831b063e 0x6341fa865d08be 0xde40de83a3082e)) (q (w 0x1b8441284470db6 0x1b5c36786dd0a3a 0xf4430386c90852 0xa920c6c6df0b7e) (w 0x8fa0dec31f0fce 0x7ec10886c704ba 0x139e12e87ba8637 0xc441e784030cba))) (q (q (w 0x3e445d83450f42 0x1b644b3845508d2 0x1b1c18a8305060e 0x115c36f86d71356) (w 0x15d636d83790742 0x138427287bf0db1 0x17842cb87b10636 0x2a422d865d0bd2)) (q (w 0xf3c1ec83db0806 0x89218dc3790852 0x1b641bc86950daa 0xd2c45d42258db6) (w 0x2ec42c81070807 0x209418d831f044a 0xe8436d85750a4a 0x181c364818d098e)))))) (q (q (q (q (q (w 0x1b5c36783d10852 0xa8205dc5bf0dbe 0xea207ac1b501ea 0x23140c6c4230136) (w 0x896185843d0692 0xf1a18dc317078d 0x18c436543d1871e 0x254442b84ea8aeb)) (q (w 0x4e609c86cb0aea 0x16fe15e81b10541 0x181e1ba84b1097d 0xf7c17f84e90f7d) (w 0x25c423585f10c0e 0x218436c83170912 0x168c40c879f0f62 0x1b5409c859d0b42))) (q (q (w 0x147436886df0d9a 0x1b6c05d86d30dc2 0xf7e05d86d30266 0x239a274c9290dc1) (w 0xc444b84631820e 0xe844b383cf08d2 0x1e7c18386df0dae 0xff436d81390b3a)) (q (w 0xf7c36f84e9027e 0x1b4c09980bb0da6 0x12dc49d41398176 0x10ec185813907bf) (w 0x1972274c0bb0da6 0x1ebc1718267025a 0x1b2c3ca84c30c2a 0xdf405d86d30dbe)))) (q (q (q (w 0x24ec25781310c7a 0x1b4c27483070272 0x1b4c36d81330176 0x1b4c09c843f0176) (w 0x84412544e98176 0x2c405781788f43 0xf2c241857b03e6 0x20643cf85f305c6)) (q (w 0x189c30f846b0f5e 0x1224133850f125a 0x1b2c1f586db0db2 0xc5c09681330cba) (w 0x13a426386df0db2 0x1b420f9c0bb0da6 0x7ce27481f311d6 0x2184286888d0985))) (q (q (w 0xb8c2d085a30f62 0x1b2c3ca837d04ce 0xf6c09881330c7a 0x197436f81390db6) (w 0x13a409f81f3081a 0x4e421f80bb0da6 0xc3a05dc0bb0da6 0xf5a09cc449088a)) (q (w 0x21640f9c31f01a2 0x20ba206c34b10d2 0x13a64c184458b6e 0x179c1f18317069e) (w 0x10322bdc3b306f2 0x108421188fd0746 0xde436d440d8dae 0x6b630081ac90f7))))) (q (q (q (q (w 0x86a300c27105d5 0x2276128824f0456 0xc3c06984011361 0x21641d48219114b) (w 0x14ec116809d09f2 0x12a424d82a1054a 0x108421186d70d9e 0x2ec08188fd1332)) (q (w 0xc5c1e889169253 0xf4c065885887a3 0x17d2496c9951272 0x17d608f83d700c6) (w 0x12b44a8c5390541 0x17d40688859036a 0x1b8449684170746 0x148436481030a3a))) (q (q (w 0x47c05b83a890b3 0xf9c03184270cba 0x179c1e8836d068a 0x206442586d1062e) (w 0xf44200885887a3 0x11b436c81030db6 0x21ec22185210d92 0x1b8436786d7104a)) (q (w 0x24c442586dd0a3a 0x1b24494842910f6 0x2ec28e85210dc2 0xc3a1e8c6d30dba) (w 0x6da1fcc40107f2 0xf7422d444380aa 0x102418748598856 0x16f41a344098822)))) (q (q (q (w 0xd1420b87329253 0x6360c6841e8e67 0x146a496c2330d61 0x63c0d6493184fe) (w 0x6b625f84c30652 0x25ae27d826b0a2d 0x15022bcc54b0af1 0x14fa4b8c4b9058e)) (q (w 0x1b1a4bfc4fb0586 0xa0413a865d116a 0x150414c84ac916b 0xa661a488fd096e) (w 0xa7415080990431 0x121c25f86da9323 0x22d645a86b0932b 0x6324d5c46d0531))) (q (q (w 0x10ec1b48307068a 0x26ce3688225062e 0x10324dac54d0b79 0x19c2bc440d8232) (w 0xdac011817b0406 0x90411f89b306d2 0x2c42ce880f1096 0x1e54363865d05c6)) (q (w 0x1ecc13a82810d96 0x1b6c34a86cd04a6 0x25c4358818506e2 0x1b4429086c912fe) (w 0x2ec23383870c7a 0x10ec183818d068a 0x1474370843f044a 0xce428d83d10dba))))))) (q (q (q (q (q (q (w 0x10fc23382250876 0x2ec36e851d0dc2 0x10343f7402387a2 0x119c01189ab0876) (w 0x148437086c9087e 0x8e1e886dd0a3a 0x2334033c3ff0449 0x1b5c36783d10046)) (q (w 0x83c12840238176 0x80e11c850082f7 0x1402112c2750a35 0x1b2a1e8c49702be) (w 0xccc1e7440d9236 0xa722bcc3150877 0x15e248dc2110362 0xd744ae45798742))) (q (q (w 0x14fa1aec6d70d9e 0x111c4ac49ab83a2 0xe844a283f89367 0x26de108829e928b) (w 0x23ac1d0843b1049 0xc5221dc6d70d9e 0x8c05d83a10802 0xf6c08189168daf)) (q (w 0x260c1c08444922f 0x116c42c834f0a5a 0x170c43085e10bce 0xe3c1e385d30ba2) (w 0xde428f86c9122e 0xf6c36986cd0daa 0x1b5c36886d9062e 0x13cc10684e0888b)))) (q (q (q (w 0x111622286da8daf 0x1b8248bc8590b99 0x10041ae4445888a 0x26e601184450176) (w 0x17342de82fd1305 0x2ac42588191302 0x2ae22d882b0bba 0x14fc25c82331169)) (q (w 0xc5c055842912b2 0x21ec32e85170db2 0x1b441ae8411067a 0x131c34a86cd1372) (w 0x2ec27783db0da6 0x26ca055c023088a 0xa821aec3f9128a 0xc5c36c44458206))) (q (q (w 0x16e41f185ac90f7 0x1b5443d898305fe 0xbfa45ac4c70d9a 0x131c43d88b508b2) (w 0xf1c1c9899a88b3 0x212c40c82ff1306 0x20ac49585dd0962 0xde434a86cd08b6)) (q (w 0x13a44a48606916b 0x16ae2d5846a928b 0x22fc305847f0c0e 0xf744a285c11096) (w 0x1b6418b88b507c6 0x131c36686d506f2 0x15e436884870dc2 0x20042bd89168c0f))))) (q (q (q (q (w 0x182c309884b1032 0x1b642968317097e 0x1b4436d83790c0e 0x1b3436a84870af2) (w 0x15ee37084c70d2a 0x22ec27184ab0379 0xc541e788e70fce 0x23ac1d089891272)) (q (w 0x26d41a341bd8d9e 0x13400e82fd0726 0x1e5c1b685cd078e 0x20ac2ee884b1032) (w 0x215a18ac37908b6 0x9fc3658795026a 0x145427285330a36 0x177c430862f0986))) (q (q (w 0x12c422f86e10bc6 0xf8c1bc86d509d2 0xc541f3865d07ba 0x1b3434a84c710f6) (w 0x147c36481bd0da2 0x2ac369857b0dc2 0xde44b680bb0046 0x1b6209ac6db0da6)) (q (w 0x170c43084e90702 0x6f61bc86cd0daa 0x94c12a87a10d8d 0x7c416f816b0a9e) (w 0x11ac365848d090a 0x24c425f84c3035a 0x197445f860b0be2 0x170442585b30b62)))) (q (q (q (w 0xbfc22c83e307ce 0xde40de85a30ba6 0x141434a86cd0daa 0x14c428f86c9098e) (w 0x21ec217842b0a5a 0x4d421488eb0da2 0x1b4c055857b0dc2 0x4d636d80230176)) (q (w 0x1ac20d6c4af1295 0xa9c11982df12ea 0x17a425787af0a7a 0x6f6129845b1256) (w 0x94c153880505bd 0x7c40d6853c83e3 0xf9c32e827f0d96 0xde421d86d1037a))) (q (q (w 0x121c28c81a10da6 0x8c05584ef0a2a 0x6b636d80bb026a 0x256429f81d11259) (w 0x68428c81ad0852 0x8c055813509de 0x8ac35840ab8176 0x11a425684df0362)) (q (w 0x1e7c1b4847f068a 0x40c2df41359096 0x218444b41ad8f66 0x24342ce85a3026a) (w 0x146412981ad0d96 0x2ac011813f0816 0x11a425641358176 0x1e7c1b4847f068a)))))) (q (q (q (q (q (w 0xaf417541bd9096 0x956108894283e3 0x15d4486813d11ed 0x13140ef81f10d96) (w 0x19ec370859d0c16 0x18543d7857485ff 0x18c4ca81f10106 0xdb425781cd03a6)) (q (w 0x95417f884b037a 0x13cc28886b10362 0xd0424386e1026a 0x15e43688317092a) (w 0x119c220867b0db2 0x8c09f840b0672 0x18f209ac0ab0176 0x4d40dec37d0262))) (q (q (w 0x1b84055851f0d92 0x1ccc31888ba826b 0x1b2c486859d1096 0x23ac220867b035a) (w 0x94c09f840b0742 0x2940ff822883a7 0x7c2b581790a9a 0x11ac23f8485091a)) (q (w 0x16e42de85a90aee 0x12c4259898309d2 0x167c2d0862f0a66 0x6b43658857121a) (w 0x1b5423384410cf6 0xc9426386950d9a 0x1b64129851509ca 0xda41b6804d0f3e)))) (q (q (q (w 0x74c368887b1096 0x102c28d851f0d92 0x1b8405d80ab027e 0x119200fc023026a) (w 0xda41a2801f0206 0x74c368887b1096 0x102c28d851f0d92 0x1b8405d80ab027e)) (q (w 0x256a00fc023026a 0x119c220867b035a 0x6b42ba404d84a6 0x5e609d840c814b) (w 0x16740268387014a 0x4d428d8253003e 0x2ec011813f0816 0x2ac370851f0d92))) (q (q (w 0x7e36d80ab037a 0x136233838702f1 0x4ec2d187950c8d 0x136233804d070e) (w 0x10d421b884b09d1 0x134052867b0b3a 0x21ec28f852d0d92 0x1b8419286cd0daa)) (q (w 0xe1c1b888eb0da2 0x119c19c851b04a6 0x102c00f84290db6 0x2ec01180ab027e) (w 0xce421f8466803f 0x102c00f84ef0a2a 0x2ec01180ab027e 0x8e0cf8496803f))))) (q (q (q (q (w 0x213a026c4b90a79 0x23fc18740a587ce 0x23e426140ab904a 0x4d609c84228177) (w 0x117209dc3df061d 0x133c11f41798c42 0x6f61d084dc835b 0x14fa0e9c35b118d)) (q (w 0x41c49241ff8896 0xe9406683d28453 0xbfe27884dc84ab 0xa921c0c22d042d) (w 0xf9423043df842a 0x10d61cf8420881b 0x131221bc96908c1 0xe0c3f0843b91f2))) (q (q (w 0x114e1fd845288b3 0x632232c4890989 0x12ae46683ff087a 0x146209dc44d0275) (w 0x77c175444d89f6 0xe0c05d87e083bf 0x12c621d84608177 0x12ce01780970299)) (q (w 0x51e2a4857d028d 0xa82267c429132d 0x4bc31f4533836a 0x15ae13386f88a93) (w 0xb822bac51f0dc5 0x6d41524577856e 0xfd4133898a8af3 0x7840f381548af7)))) (q (q (q (w 0x15f6081842682ab 0x16e6150822d0549 0x13722dec0f90541 0xa822efc3bf076e) (w 0x2dc08f46078592 0xef446140b781fa 0x108c04d841e8c43 0x18c6106829c8c5f)) (q (w 0x1a9a31ec84d06d5 0x120a323c1ed0912 0x149a33dc50f0f8a 0x147c27645278912) (w 0x8842c48619040a 0xda41a884be8b13 0x182c2fd85c506ea 0x8443b044bf8f3e))) (q (q (w 0x186628f851d0e0a 0x237234ac8250841 0x8621e8c8d307a2 0x12cc1eb46a78462) (w 0x161c0ed44b3879e 0x1ac63e088ca8b0f 0xb5a364c2591135 0x205417146cf845a)) (q (w 0x1b6604a81508dab 0x138c26e8231042d 0xc8e19883228db7 0xe8c399c3d907a6) (w 0x1f161d084e28f67 0xe8426e823109c5 0x8c410b84e28463 0x39c0a142318742))))))))) (q (q (q (q (q (q (q (q (w 0x1b5612c86d4902b 0x8622a3c1010a8d 0x213e15082a50576 0x196a42bc3630979) (w 0x93243dc6690196 0x6040af81970436 0x69c46c48b5913a 0x1dd2461c1d70486)) (q (w 0x7b42fc48cb90ba 0x234e2bf81d68bf3 0x236619e833307ad 0x239e2ce880f0479) (w 0x80a475c4a512dd 0xb419142038a6e 0x12b2191c3d907a6 0xd8e1a4842306c6))) (q (q (w 0x21da29bc1d10979 0xa9c43b48f783da 0x245e1b8807a91ff 0x24ae07e8097023d) (w 0x24b6078844b0845 0x251606780c90ffd 0x25cc1d483b90845 0x252e4a2811e9293)) (q (w 0x93c12580cf0db1 0x25a61dc83a892b7 0x75a4b7c1730eb9 0x18c08f497382d6) (w 0x16c02e886e92eb 0x12b414a821680b7 0x14ec29e835b045a 0xa54256405d896e)))) (q (q (q (w 0x8b629d853d082e 0x108a1adc539113d 0x12741ad853f052e 0x145c34b822d0936) (w 0x17417c830f067a 0x13bc26f84dd013a 0x8b410b405d8bbe 0x27402e816708f6)) (q (w 0x17627784df09ba 0x179425c82c70a79 0x145434b822b08f2 0x27402e85190342) (w 0x13bc26f84dd05f2 0x1c3428f878680bb 0xa5e0f687d8845b 0x23da1adc35f0845))) (q (q (w 0x1d94343871b056e 0x1f6618b836c86bf 0x1312437c3790989 0x22ec3a8489f86fa) (w 0x160445f8483062e 0xb64031835a91ef 0x5cc47b81d703ba 0xd6e37a87210ef6)) (q (w 0x2f4211843d0825 0xbe419e830f01a2 0x11241af48f788f2 0x182c4378423087a) (w 0xd6c3ca81d90f72 0x11e417c830f090e 0xcf424b819f0346 0x23dc08f807300c6))))) (q (q (q (q (w 0xd2400f84dd0bbe 0xa6c499829505d6 0xc3c289805d034e 0x67c23c82f90bbe) (w 0xcf424b815f042e 0x68e26f84dd013a 0x1bb21adc3790c1d 0x18f4230435f92de)) (q (w 0xc3a289c379087b 0xbe42ef833d06c6 0x85a307c47909ba 0x137404e815f0206) (w 0x68c24b860f09be 0xd2446041a3867a 0x2c440f82428c1f 0x19bc3a68173062e))) (q (q (w 0x183a31ec6f10ed2 0x4fc31e88cd0206 0xbe40fd840b081e 0x68c28b869707b6) (w 0x13741d084df013a 0x18f60738412827f 0xde411e894f0b29 0x1b443a8874902e6)) (q (w 0x2484052481f8dd6 0x1d7437986710162 0x22b400f48c18e9e 0x216421784e8915b) (w 0x1bb437d8379062a 0x1a6437386ef0dea 0x165c2e185dd115a 0xf1c2eb85d31032)))) (q (q (q (w 0x230440f83db062e 0x4fc31e83250822 0x7ec02e84c70742 0x94c2ef83db071e) (w 0x137c26e81a30a2e 0x16fc13e85e4827f 0x147c3b241a38456 0x1e54437463d8e0a)) (q (w 0xdaa377c7210e36 0xc5c1b7481f86f2 0x21be40f88598ef6 0x1ebc30582df0ddd) (w 0x1d42377c5c71096 0x21be377886f103e 0x1d2418b86ef06dd 0x18c039886f0eba))) (q (q (w 0xa0c15380bd006a 0x68c150846702a2 0xd1420e84170696 0x17940d8848704a6) (w 0x1a5c17c84790456 0x11120d1c7ed013a 0x6f40d184ad03a2 0x237419983410672)) (q (w 0x8ac23c85e50362 0x14640d085150d2e 0x137404e82f9027e 0x14dc150413f89be) (w 0x179c2a885c08347 0x134423f4551862e 0xc5c40c879f078e 0x3c00485ca89a3)))))) (q (q (q (q (q (w 0x2434f46978ee2 0x1bbe0098709001e 0x13fa3f6c0ff0541 0x1504437c53d0782) (w 0x3c00986a2915b 0x18ca460c71d0012 0x143247bc4df0c56 0x3fc351417982f2)) (q (w 0xc5c38c492181f6 0x21bc4b849338e3e 0x1202437c2c70972 0xb1c4c8494f8f3e) (w 0x22be45784fe92df 0x13f24c0c9ab0a75 0xffc14344fd915e 0xe0c3dd48af8286))) (q (q (w 0x2656425836a9313 0x210a4cbc12f0c81 0x1cc421499b81a6 0x47a4d5c0d300e2) (w 0x86414f49b3805a 0x1b6403a811e936b 0x26ce06889b29373 0x14f24dac86b1369)) (q (w 0xc5c37949bb89de 0x26fe02988ba937b 0x2ea415c3e71055 0x239c16e49c187ea) (w 0xe141c3830e9387 0x146419e895e870b 0x257c28d49c58a2e 0x271428083bf060e)))) (q (q (q (w 0xd2c07b84228a03 0xcac00d803a81ef 0xe2c182838c8037 0xe2e24484c08657) (w 0x20841b4438d83da 0xb242de4821878e 0x271e16082ea8b7b 0x272627d82c30a79)) (q (w 0x14fa4e5c27d138d 0x3e421049cd904a 0x274640481da939f 0x197a4e9c4290a81) (w 0x146a4eac6f907d6 0xfac33549d784e2 0xf9c3b149d987ca 0x19a24ecc9d90cee))) (q (q (w 0x86a4edc74907ea 0x276c3aa49dd813a 0x210c3ff49db93b2 0xf3c199893c93bf) (w 0x19d41f3876093c3 0x92c04a821a93c7 0x3ec4ef49e5849e 0x34c3f480ff13cf)) (q (w 0x11e4209851493d3 0x27ae184847d061a 0x1bd24f6c4290841 0xaa440349ef86f2) (w 0x18861fe8620900f 0x257a101c3c10405 0x34c4a2495f88f2 0x74e17b81d2928b))))) (q (q (q (q (w 0x179200dc1890035 0x13342c441898026 0x17963f4894a8b13 0x1f8a437c16310dd) (w 0x216c4b347e38016 0x259e42e89c49297 0x12aa073c0e7115d 0x22c43584407880e)) (q (w 0x6260b481888957 0xdb214cc4470531 0x1ac618b837b00d6 0x137a377c7090ddd) (w 0x187226fc62b0a06 0x18c44145038052 0xa1614282ea8c3b 0xbaa315c37b0ca9))) (q (q (w 0xc5c241488384d2 0x86c0038180915f 0x27c618b8780938b 0x1d6a4f9c029049d) (w 0x12243c649f58266 0xe2423349f78f02 0xe26183830b0772 0x192a11cc2390a2d)) (q (w 0x12243c449f986fa 0x4c2f549fb8efa 0x27f63ba8009001e 0x2c3ff89451089) (w 0x27fe1dd83d28017 0x23da500c0c70499 0x4c0a948f78422 0x280e23b8009001e)))) (q (q (q (w 0x532502c2070311 0xdf43284a078026 0x15b62b685989413 0xf422ccc9d50dd5) (w 0x122428543d18782 0x284051805a93ab 0x1592050c10f021a 0x24e2001c0ed0006)) (q (w 0xb1415040a38742 0x12b2076c2a5140a 0xc4127456588da 0x1e84017824c8063) (w 0x28141264a0b8422 0x231a017c02f02fa 0xf4c1ec88450662 0x6c43ed886e908b))) (q (q (w 0xac4f9486f857a 0xce419b851a918f 0x27ce066824c866f 0x12024f6c38f13d9) (w 0x3541274a0d8912 0x284618b8484941f 0x1f3a2e6c3170b99 0x1f3e12e83eb0162)) (q (w 0x284e13582751405 0x22ea50ac2c3053d 0x18d250bc05500b2 0x34443d4a198262) (w 0x240a7487b8786 0x280c26f4a1b8026 0x1bba50ec27104da 0x13bc28b4a1f8a42))))))) (q (q (q (q (q (q (w 0x172c290869e9443 0xa76160829c9447 0x1df2512c2c10a79 0x1bda513c70b0a42) (w 0x1aba514c6e30a42 0x1d6c00780130012 0x20ee41d81d89457 0x3c00980090b35)) (q (w 0x4c34b4a2d8ed2 0x764404836a8d2f 0x1f044228420945f 0xcf43c74a318742) (w 0x13242404a338666 0x1ad251ac50b0993 0x142c3f5848109ca 0x1ad63d8880b117e))) (q (q (w 0x191a447c88f113d 0x19ac4ed8a3784ce 0x28ee0f682e09473 0x1d8251ec2710495) (w 0x14743b04a3f8a42 0x162c30d4a418eca 0x1d5c0ff86848b17 0x11f423c851483ff)) (q (w 0x22dc3ca872088f3 0xbe4181894a8c37 0xa642214a4385f6 0x22642fc4299895a) (w 0x58c467444384b2 0x233e28f87029133 0x19a2158c2b10569 0x4bc3244137826e)))) (q (q (q (w 0x99c09e8668856b 0x10bc21585b2827b 0xfc61f889268857 0x2184261852d08bd) (w 0x249e2d288010b46 0x12d2467c8cf0ead 0x14843a944b586ae 0x291e0fa889e948b)) (q (w 0x292627982790a31 0x130c22f84af13a5 0x168c2d288611002 0x11e023810e93a7) (w 0x1694087c801127d 0x142c44684c09497 0x2914381488d8912 0x293e277853e949b))) (q (q (w 0x225a528c3790f75 0x1394233853b06e2 0xb34355489787b6 0x1d4c25c89ba94a7) (w 0x239252ac6ab0a42 0x6a40d5817102da 0x5c60f6875082db 0x5cc2ce87b903ae)) (q (w 0x203c14787ea8353 0x208c16f859d0352 0x1bac0b987190eaa 0x121c1298a208353) (w 0x22fc2ce848105be 0x5c40eb85810f72 0x11a43758173051e 0x6a4290875300ba))))) (q (q (q (q (w 0x1c0c36888cf0e32 0x102425b895c8357 0x96441986690822 0x6ac0b889c304a6) (w 0x5cc0d485210ea6 0x1bac381872b0e9a 0x1d3c38c88cf0da2 0xe3446d87ea8353)) (q (w 0x12bc3a8874f02e6 0x1d54145844b0a82 0xa9c46786d10dd6 0x1c0c0d482a90d0a) (w 0x13bc3a941ab8e32 0xaa40d5852103fe 0x1c0c38c81a9054e 0x294a0d4c8cf0a4a))) (q (q (w 0x7943a841ab8596 0x19603282b483ff 0x19447281e90ea1 0x7740eb801d03fe) (w 0x5cc354874b0e52 0x7fe244875080cb 0xfb42d7861709d9 0x1204285850f08d6)) (q (w 0xe363d888bf056b 0x1960b980650481 0x203c3e6861f0569 0xe342c080650b26) (w 0x7f40b987550a4a 0x14840ff828f10ea 0x1b4446787490352 0x19637587550e06)))) (q (q (q (w 0x187c287812b13b5 0x1bac0b9823d101e 0x6a43aa81ff0da2 0x1d3c375887500ca) (w 0x9f40d58a5480cb 0x182c49141ab84f2 0x12044ae879f095e 0x20cc5108487067a)) (q (w 0x11a43a781730356 0x1d44290875300ba 0x1c0c395874d00ca 0x1d2446786d10dd6) (w 0x27410b40658352 0x7fe24c89588357 0x19603281330351 0x6a613582750d55))) (q (q (w 0x85e11b82330a79 0x8a15ac0b90ffd 0x8e4198a21067a 0x2884527833d08a1) (w 0xcf428c438d9066 0x25ac27d84970903 0x13de10484f68b5f 0x256230bc16b0905)) (q (w 0x113c2608429095e 0x20cc51083db090e 0x208e214893e8fff 0x1ffc3a9487592b2) (w 0xb842d1852110c2 0xe361c68a448fff 0x150446dc49b1259 0xa9c15484290d0a)))))) (q (q (q (q (q (w 0x1ebc40082e1127e 0x122426286150c26 0x1b440f6874f0eaa 0x1d4a309c75106f2) (w 0x148440084b910ea 0xb843ff85a50352 0xe323ffc0650e06 0x274c34282e304a6)) (q (w 0x184c3ff82a70552 0x1b443a881ed06f2 0x1d24381872b0e9a 0x19221c6c8cf0e32) (w 0x4dc342413d827a 0xb8417182a904ce 0x2334419413782e2 0x22320d4c4b70352))) (q (q (w 0x1ec4430889f027a 0x1d3c2d085a30912 0x1d443688755026e 0x233c1c6843f0e06) (w 0x5c436841378e32 0x6a209bc719026e 0x1d4c27789591302 0x1c0c395874d0a42)) (q (w 0x233c09b843f00ca 0x1ac0ec4137871a 0x96c16f413d83d6 0x6a6294881082e3) (w 0xb5a076c0f901d9 0xb5e14f82a5038a 0xf321c6c93f0f09 0xae2309c2ed05e2)))) (q (q (q (w 0xc5c44242b98ada 0x1cae0f6801e8adb 0x4fa2b7c5b10add 0x20a23ffc4d909b6) (w 0xc4e18983e306ee 0x21d61bd83790c9d 0x7c60f881c311e5 0x2236406851d0b95)) (q (w 0x226a2c7c58f047d 0x104a44dc2590162 0x146428b83bd067a 0x23ce0588442919f) (w 0x15ae43c856b0cbd 0x21e643c88b90cc5 0x19d245cc51d0cf1 0x294e33c89c38a3a))) (q (q (w 0x286a52ac51d0d89 0x14f250dc169001e 0xa04074447b88f6 0x253c2ee40418082) (w 0x295e42d8770929f 0xb842d188611281 0x1dc434b4a5983da 0x7ac03588768d2f)) (q (w 0x17b4251842494b7 0x3e429f829f0a82 0x1f7207cc44b0592 0x10960f6837913a6) (w 0x92a2f6c1ed1281 0x1ac32149d3829a 0x25561c7895494bb 0x297e2f688f9127d))))) (q (q (q (q (w 0x23e649f88f91245 0xde421dc43b127d 0x1a3415b878694c3 0x24fc40187dc94c7) (w 0x10c421685b29007 0xabe15782de94cb 0x299e0ee85910fd5 0x1f62534c51f0e09)) (q (w 0x262a4e8c17313a2 0x1422535c3e504b6 0x93a23ac47508e2 0x76c171816b04a6) (w 0x6a629881a894db 0x29be16f87dd14c5 0x29c60078a051429 0x1dfa4e9c15113a5))) (q (q (w 0x13cc28c4a738d62 0x20642e64a7584f6 0x5cc45745cd9096 0x292e52582e0915f) (w 0xb4616982d10ddd 0x176a53bc44b0a81 0x4e00780090026 0x20642e683af078d)) (q (w 0x122418a84c50c16 0xc5618b83e506f2 0x145a53cc1fb0485 0xe444364a7b89e6) (w 0x29f629086fc90db 0x286a53fc51f0df9 0x1ac43204a818386 0xb2c5014a838e16)))) (q (q (q (w 0x267c5004a85859a 0x58c0fc499f818e 0x147c3624a0182be 0x147c3c546ef8dde) (w 0x14743874a878a42 0xdaa387ca870e26 0x1ac43bd4a878b8e 0x2a2e071824e9513)) (q (w 0x1e0a009c76d0025 0x1dea546c70d0a42 0x7542414a8f862e 0x2a461fa871083ab) (w 0xa72549c48908b1 0x20c4502829d9436 0x2a5e244871e952b 0x2a6633c83f50f19))) (q (q (w 0x1a42548ca910cc1 0x147c3204a9b8866 0x19842908674953b 0x19e41f38756953f) (w 0x2a6e54d878c9543 0x1eaa551c51d0d2d 0x115c22e845f06f2 0x2a961f386708f57)) (q (w 0x29ce3298a730ea9 0x62253fca7f0e4d 0x6242b94aa79196 0x177c24a84128ae7) (w 0x242a554ca211066 0x188c04983df094e 0x104c54285de87bf 0x20cc467833d149e)))))))) (q (q (q (q (q (q (q (w 0x246a555c4ef1442 0xcc3994aad857a 0x1d1a557c24f07b2 0x2872558c7010a3e) (w 0x2a8c3624a1d84d2 0x2ace1bd86509547 0x2ad6388851f0f19 0x2ade3c3851d0f05)) (q (w 0x188c44e80331169 0x22761ed83d307ae 0x2ada45ac2071545 0x14743ab4aa386f2) (w 0x17741bd89949573 0x62400488e2932b 0x2af61d08aae9577 0x3c0b48009140d))) (q (q (w 0x136166804c801f 0x10520b4c9090e19 0x10561e983d90662 0x132503c4ef12cd) (w 0x13f616684b909fa 0x86a55fca1f0d2d 0x66c0c08943000e 0x275c28c84fb13ca)) (q (w 0x275e29087888337 0x219e43389ff09fd 0x188c1368a0b029d 0x13dc4858a1b05f2) (w 0x1544188aad094e 0xb043ed8211053e 0x27fe214899889ef 0x93412781951409)))) (q (q (q (w 0x2b061608831138e 0x1772561c26d1575 0x2b161bc846109a2 0x2b1e330851f0cf1) (w 0x22220fcc1cd03f1 0xc543c048898912 0x1b0c3a287870f1a 0x215c2114ac98a3e)) (q (w 0x250c4e289e49597 0x20cc5038a8a938b 0x7bc22c4a8b84de 0x275e4eb871088b3) (w 0x264a566c2290299 0x1592567c99912d2 0x34c55e4ad18836 0x19cc1f3875095a7))) (q (q (w 0x2a0e541870295ab 0x19543ab86b10f01 0x17744258a830a3e 0x1c0a56bc87508c2) (w 0x2a8428f866107ce 0x1e1a56bcad315ae 0x1c3a56cc65508b2 0x10cc2934ad795ae)) (q (w 0x1c34388870b0706 0x2b6e28f86410cfe 0x27de3c389f715b1 0x4bc56b4ad995b6) (w 0x276c56c4ad78256 0x9c422b80d315b3 0x2b6e56b826f024a 0x9c456cc45715b1))))) (q (q (q (q (w 0x2b7656b826f024a 0x2b74421821311c5 0x216c5184add95b6 0x2b7456c83a10202) (w 0x9bc092827115b6 0x23ac2ef485b95ae 0x23ae1d080a3082a 0x216c56c80cf08ae)) (q (w 0x49456b827104de 0x194a42dc70f025e 0x1ac3284ad780d6 0x21ee060887a95b3) (w 0x2a168c2c905a1 0xf0c4f4400b8022 0x13f60b184fc93d3 0x2b3a3d6c0950f59))) (q (q (w 0xedc1c44acf801a 0x12d623984b48713 0x4d20b6c14902d9 0x52447241359162) (w 0x106e20d82a08293 0x2a280c85d0a01 0x2b3c387400b802a 0xa6625b829891cb)) (q (w 0xdaa56dc8e51119 0x24944e94add86f6 0x259c27884130602 0xaf43d08a0b105a) (w 0x137a15ec211053e 0xa9415d82bd094e 0x93435c8119053e 0x246a15ec2110256)))) (q (q (q (w 0xaf426fca1d05ca 0x32456d42bd8422 0x216c22b82bd019e 0x231c472807489e3) (w 0xaf409784f1023e 0x53a278c85b08ae 0x13c2416c0cf0192 0x22d2278c85b0206)) (q (w 0x9b4081829f0b7e 0xaf427888b585ca 0x1592278c45710b6 0x14402985bf1596) (w 0xf0c00588c7029a 0x93410781030fd2 0x216c45a80d3049e 0x137c12645bf89e2))) (q (q (w 0x13c406985bf0422 0x127445644df90b6 0xb044d2829f040e 0x21bc56044f189be) (w 0x13c626f84f10232 0x104c180887f12b5 0x145c28d87f309f2 0x286c1078195033e)) (q (w 0x20c44d2829f03e2 0x40c4e3812b0582 0x115c4e384f11402 0x286a0cfc12f09be) (w 0x9c445684450392 0x20c40cf826d04d2 0xa720cfc4df0582 0x7bc54941c98312)))))) (q (q (q (q (q (w 0x1c3438587110c82 0x1e24444877c853b 0x148443086510f06 0xa7443a84610bc6) (w 0x276c097819f09e3 0x220a2dfc4570256 0x1df23f9c2cb1402 0x293429086510d62)) (q (w 0x11842ee884b1506 0x4bc0cd887507b6 0x137c2df8271033e 0xc5c0ea83148337) (w 0x18e432684890fb2 0x21d4324864f0c8a 0xa3414980a0833f 0xdb40ec84290632))) (q (q (w 0x1a2c257806b0a82 0x2ec33887350d66 0x155c4448459091e 0x177442585e90ad2) (w 0x2a2423085e310c2 0x75623085dd1096 0xa4e3a888890e9d 0xdc25681a51509)) (q (w 0x1ec1a2816b034e 0x1ac1b581db03b2 0x7bc05d8487095e 0x17a42b0855708b2) (w 0xb9c23085dd1096 0x2a240f781d505ca 0x29cc23a819f0526 0x212c3cf88610f62)))) (q (q (q (w 0x11842ee85e30bc2 0x115c4ed829d10ea 0x4ac0978125098e 0xde26f819b09ee) (w 0x2aac46781ff1551 0xdc138819f89de 0x137c0cd84570256 0x21bc5618ac0806f)) (q (w 0x13c40cdc2c11062 0xdc069812f0fe6 0x1fcc0cd889d09be 0x137c01b80d3025e) (w 0xe8447587328337 0x34c22b819b03ab 0x2aba0cdc12b006e 0x2aea0ffc24d13ba))) (q (q (w 0x7fc13682e508f6 0x40c0f841ff90ce 0x26e20f8c0d31582 0x86c003800d0132) (w 0x9341e1800b03e2 0x4bc3f980d304e2 0x66c138824f140e 0x2e01b80d309be)) (q (w 0x4cc52040379482 0x86e29087048337 0xa4e26287d30fb1 0x27e43ae87a300d6) (w 0x1d243af864b0f22 0xb960058133025e 0x1902173c3170e15 0x11d632883198a42))))) (q (q (q (q (w 0xf1a23dc5210cc1 0x18141ed85ad0722 0xd6424387930a36 0x227c261832d0382) (w 0x1744305807b00f2 0x171c2e0884b0ac2 0x27e403583170fb2 0x9c432587910eba)) (q (w 0x1d843a487590e5a 0xb9401b875f0a4a 0x29a201bc12f0016 0x2c01b8765057a) (w 0x704545819e8383 0x4cc1728271006e 0x67e17c84dc806f 0x1ca20e0c37d0fb1))) (q (q (w 0x2b5c0e042bd8c26 0x10fc40b42e58ca6 0xe2c3da87be86b3 0x123e10781508723) (w 0x137e38183e50e09 0x1d5a278c037003d 0x1d7a2dfc76507ca 0x184e09781330f22)) (q (w 0x1e3231cc51d0f0d 0x2c0cd47038a3a 0x142c06e85088337 0x18342b087b100f6) (w 0x3761be889f0c2a 0x19320cdc19b003d 0x2b32284c77b03de 0x287450587a113e6)))) (q (q (q (w 0x66c1088a43155a 0xc0c4b2419b89e2 0x6544e2450b85ea 0x1c12306ca0113ca) (w 0x24f23c8c51f0266 0x1ed61d088c51192 0x66c00f800b0f21 0x66c09987648337)) (q (w 0x1d920cdc01f0016 0x7c2370c6e10016 0x7c60cd84f105d2 0x271c441826d1529) (w 0x66c16084fd03e2 0x1c120f8c19b09ee 0x18340a084f1947e 0x50600f800b05d2))) (q (q (w 0xbac441826d157d 0x66c0f884fd0282 0x13f406981fe8283 0xb2c0f8801f006e) (w 0x250a0a0c19b0282 0x2b4c01b41f18d82 0x37201bc141003e 0x1e8c026806b09ca)) (q (w 0x1d8c3358a2b0c96 0x4cc09786130ebe 0xdc134826f04da 0xde0cd801f0016) (w 0x28aa026c2cb1105 0x37635589fd07ca 0x1c320a0c5210e15 0xf943af419b8a42))))))) (q (q (q (q (q (q (w 0x1c420ffc7850ea2 0x291426f426d8a42 0x9be27889d707ca 0x29a2165c20f13e5) (w 0xba6370801f0016 0x13de18082f90a15 0x33427083bf0829 0xe961d282550426)) (q (w 0x196a20ac0cd1081 0x166c35185db146e 0x276c01b88e509fb 0x602285c01f08ae) (w 0xc543a941998332 0x147435d873d0efa 0x7c4fb861b156e 0xa7c0af88bc862b))) (q (q (w 0x3ec12481230302 0x261207dc20f0192 0x184e2c2860d9002 0x142c01b80fb0629) (w 0x143a07dc45713b6 0x1ebc3d887dd152e 0xc5623085e90bc2 0x94c00f8ab71546)) (q (w 0x276c01b870f01f6 0x238447640fb88ae 0x8a427e450b8422 0x7c28583df0d83) (w 0x3ec22b89db006e 0x27dc28f829c87bf 0x2554213429d803e 0x47c1a580a9130a)))) (q (q (q (w 0x8b409b829d00e2 0x115c4ed83df006e 0x18cc35c429d8202 0xe9c27084210782) (w 0xa7427e80fd0426 0x276c07d8037003e 0xd8c0d140fb88ae 0x41c1a581b50aca)) (q (w 0x33447141a388da 0x68c27e429d841e 0x270c54c43c1803e 0xdc14e83c107ea) (w 0x8a432d43c181f6 0xe9400f86c107ea 0x3ec01b84570782 0x115c06981d4874b))) (q (q (w 0x3ee1d280fb0e1e 0x2e442f881d02f5 0x2e40d1888c8173 0x14a422741a381f6) (w 0x23dc4e941d58a56 0x2e41148a4302a6 0x1c3c0d1c0fb0346 0x14bc296844e874b)) (q (w 0x147c0ea870b0722 0x31c564813683ab 0x4da1c8c713006e 0x131c01b8ac9157a) (w 0x1c4c32382530722 0x7b426381d50f02 0xe9401b801f14fe 0x68c11681a301f6))))) (q (q (q (q (w 0xf944c7813683ab 0x68c1d281d507b6 0x5ea07dc03701f6 0xb1c53841a391c2) (w 0xd2c4a441d58542 0x34c35189250723 0x15921d2c9210192 0x6d44cc834b12a2)) (q (w 0xe9435183c18a16 0x1c621efc6a3020e 0x1c8c1ef829d158a 0x1c7c24483a50a16) (w 0x1c621d2c66307ea 0xf6c1f2884b0bea 0xe0c44484590c16 0x248405f81290c86))) (q (q (w 0x29c21efc71f0912 0x7a0d7c1d5035e 0x3ec01b83a507be 0x1164133863483ab) (w 0xc521d2c4890c8e 0xe9433887c704ce 0x7b44ff844e862b 0xe941538532874b)) (q (w 0x47a1d2c1d5003e 0xa9c43b80630192 0x83c152829f034e 0x7b401b83a509fa) (w 0x13f21efc01f03aa 0xdc1ef8107020a 0x34c4ed43df803e 0x181c0a144fd88ae)))) (q (q (q (w 0x115c08f807100a2 0xa7432d84fd020e 0xdc1ef83f513b6 0x23fa1efc0fb08ae) (w 0xa9414f84fd834e 0xe4600683908c0f 0x1b060638633924a 0xa8414f820f029d)) (q (w 0x1e4630685a48dc3 0x22c437082a705c2 0x7c0ea81ed074a 0x2fc1e043a58206) (w 0xad21e0c3df01f6 0x1ee44b942b5818e 0xb84139859d0492 0xa9c16381a71436))) (q (q (w 0x1b841528a150e9a 0x277c00a820f053a 0x7b407d83c1056a 0xf941ef801f03aa) (w 0xad44f341d5874a 0xe941f281d5020e 0x27fc2bd41d587be 0x19cc0da82a1054e)) (q (w 0x9260ea80370e42 0xe644cf88fd07f5 0x440da85bd0e66 0x142c1c8824f0332) (w 0x1b043b681af04e6 0x460ea80fb0492 0x15ec21486230841 0x6be46982e08333)))))) (q (q (q (q (q (w 0xa9c0cc80b90ce5 0x442ed80150dc2 0x460ea80370e42 0x2e608381050bb5) (w 0x20a2008c1d50022 0x4dc05483791266 0x133c3e4419981a6 0x99c330865703ab)) (q (w 0x1a2a124c1ed0c8e 0x48c124870b03aa 0x276c0cc81ed062a 0x7c22b803701a6) (w 0x10a44d341998022 0x7562138423071e 0x31c09b83e50696 0x4401b80a90332))) (q (q (w 0x6663d787dc818f 0x1e7438f885305c1 0x17a42f187af10c2 0x24b4211842908be) (w 0x1c4029879510ea 0x1c8a124c037023e 0xde425843158a42 0x113a1c8c48903da)) (q (w 0xe96214844b10a6 0x4407d80c70491 0x148435c8722818f 0xde433187bb04a6) (w 0x32408f80750252 0x1c7c01b86a30dfa 0x9260638011006e 0x2afa1e0c391003d)))) (q (q (q (w 0x5640ad82b51462 0x105432d846f02ae 0xf941fa813709ee 0x115c01b83c107b6) (w 0xf9412a81368783 0xe9c21083a507b6 0x1c2c2cd85210efa 0x4407d80370782)) (q (w 0x7c12481ed018e 0xf941e98136818f 0xde421b40fb87b6 0x148439184e109ca) (w 0x264049809b01f6 0x122437e81010d46 0x40406342498e3e 0xe4407e859a84ab))) (q (q (w 0x25144214391803e 0xad432d43a581fa 0xe8451142b58126 0x4dc15a80fb0136) (w 0x9541c883e507ea 0xdc00880c70492 0x177440c831a818f 0x7fc1c7842908ba)) (q (w 0x22ec2138423026e 0x115c29087830696 0x1dec008870d006e 0x109a124c101018e) (w 0x84c1d384e3094a 0x176c38685210f06 0x2044129824c84ab 0x138434684e50552))))) (q (q (q (w 0x3ec290878301e6 0x95404c80930136 0xdc39082490bb6 0x4606380110e1a) (w 0x1082063c39b09c1 0x7b436f40fb8896 0x1a441bc88070493 0x1e3421184290896)) (q (w 0x18cc388851f0696 0xd4c49442558e4a 0xc5c49f85e70a9a 0x1694425880100da) (w 0x6bc17081750b3a 0x1afc36f81ed0c0e 0x2143aa877f0e82 0xa9c15281a70bd6))) (q (w 0x17ac3a186e1041e 0x1e1401b872504aa 0x21342f341758022 0x109c2148345127e) (w 0x5d44eb83a70842 0x1e143aa82550bd6 0x5d601b80110efe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949415999091163636252678),(4,1026919682631073927),(5,106115153797167),(7,1026919682631073959),(8,1116993321895403617),(9,98967590600816),(11,657604719695413264),(13,1188999232510689289),(15,46),(16,100957333674372041076719688),(17,1139547611231355057),(23,68915671629080378624761991),(24,896317493198766215),(27,16644579511),(32,75263602025642968384438417),(35,85837127663780156267421707),(38,1139516820879220912),(45,16616688715103144019930474951534026758),(46,1139547611231699126),(50,117660227911766),(51,1121529363223486669),(52,1504258905759424519),(80,3166841946425577600608726120151796729356886022),(81,133605160050823),(82,12618009843415447429145),(85,76473745632148872733720770),(91,10268860558),(92,102814740168816),(93,4169450602750334599185),(99,1099011914171326642),(110,74961665921321318558793817),(115,537330963897042314827213799568),(118,8412557571358597644445),(122,103366643654795),(123,14765236363),(124,1139547057717338269),(125,139102315061402),(135,235852828254300),(154,1026931779137937562),(155,117660630597718),(156,1026942224498704541),(157,626472622208469602207538938050),(158,1360122824748253201),(159,1121530463943147702),(160,12483190886),(163,247605539200120032794440384522),(164,2028404386284037923462673126735878),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,122105197422654854925770786),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(180,118211661480048),(182,247607957310063223079140941863),(184,1441218405574606903),(186,9150548931495844692065),(188,4464634536726975152184),(189,842273746773524627),(191,12215189671),(192,11275657350),(193,12215181446),(196,1026919683100868776),(197,7302553858654636807934968194465862),(198,1089992070465749194),(204,1950120765420929071),(205,12483190896),(207,134156727894211),(208,136905573990569),(209,6899906540165783511174),(212,4612231005115496538168),(213,950361788171845811),(214,93696068076206599713513494),(215,2398346971951317467174),(219,102266125508746),(222,134156727894231),(224,12322934004626560786446),(228,76472970675220451356410024),(233,1026942225639629000),(234,7453178213453494149142),(239,106115490054193),(248,101167352135857),(249,118761685852295),(252,130304007536784),(255,1117015867252408409),(257,134706416558269),(258,11289920815357093109778),(267,139104060121269),(268,1089971177462849682),(269,123157785501792),(274,1121523865061089449),(276,133603213631627),(278,16912957552),(279,116560246309013),(280,8966135551548611543186),(284,1121523863249158325),(291,837771247530205330),(292,1116958685869383729),(310,136351925076083),(311,9150675054829426393177),(322,74960522106096258035064984),(329,34155991790799201516257294),(331,34156139369243293977493518),(332,9335070427526318096539),(334,968376736503980166),(341,1134992872366907451),(342,7084252354570109820987),(343,1441187618644992029),(344,123617277192009961460531234),(348,2515266397298923014271456770277404),(350,188030850195478),(351,106115422896285),(357,968376736571383955),(360,1139514620849135674),(363,76169411027718040785748122),(364,9664208945),(370,827018904956652917954401984559),(371,102260420436026),(372,1135030264353210551),(383,1121529913046376658),(393,53332153016342),(394,133053792387131),(396,102264246001680),(397,1540287703315832914),(398,12027736550504451858438),(400,14362935495),(401,118211594076303),(405,15034097808),(411,136903225057464),(419,181424519471114),(425,183624683593798),(428,16980418785),(429,508966138500882520),(430,76473745663674070997852354),(431,1008906378531954727),(432,130307229155533),(433,124258572648602),(434,18112759891526742782501742838389424141),(448,851282596369686674),(450,8412728724089973784721),(452,123709354041488),(453,13577348635934797389872),(454,1585403416330117212),(459,1522279351851835410),(466,7932924195648329269334),(468,1089988771796639890),(488,623997044472097261801946415304),(500,299616552525258930575983132742),(504,193522167455817),(508,9187505488733838868674),(509,8412692696941886718105),(513,133605092442251),(515,75264561522086766211317954),(516,9187505488733100589209),(518,1585333595798167632),(522,118761685704851),(525,995407130697097386),(530,76471494575357098660921391),(533,123315045737123898500644930),(538,120960574505107),(539,4464634540575601393744),(541,4169432588352093814832),(542,436897547735875598),(545,34154552728568326877552662),(546,12617998506),(550,1139547609419415733),(552,9335079443521531822237),(553,8412683683694915371161),(556,4169432588351825109009),(562,13577348635934461657136),(565,23757471843),(566,1982691),(570,133053390389264),(572,16711983320),(573,102264782872600),(576,1121530463271854264),(583,7158178974346951868550),(584,13282196226605859799080),(585,100616656593031),(587,15638003880),(597,1026940026146586778),(600,4169432588351825379376),(601,7969961822627082592394),(602,37480722217142522764345388),(606,138554371571884),(607,1616854395612930118),(612,13208395741161340067878),(616,15237528576022754820183),(623,8265105217604838694970),(627,36574175471427284195794969),(628,826974172487537723501651214402),(629,1441218405574606873),(630,13724936101522781667380),(632,133055940870240),(638,6973639411135840378894),(639,1117027414004367540),(640,9298280542510085734567),(641,118211594018951),(644,79171682705455),(649,508960090112999438),(657,224308694499386),(659,309521583996816496009782427728),(665,103366643630219),(667,138554371571901),(674,14351864145614343323654),(675,123155705282656),(676,106115086336016),(677,14942159955973048975366),(678,15089733908562725388294),(679,15089887040847405711394),(680,34155991790804699544371238),(681,4169450593402942357552),(682,2810167),(683,3547439),(684,436899746759098382),(685,3350793),(686,3481873),(687,3514641),(688,3547409),(689,3547417),(690,133056746307754),(691,3416349),(692,3547421),(693,1116992773347090489),(694,13208332681419566800943),(695,307043587818360484003345612858),(696,3187043),(697,626472924476817994559859818664),(698,102266796220470),(699,1441220604597764125),(700,102816283836555),(701,4464548965583463874585),(702,14094516411),(703,2629935),(705,1445681871819423758),(707,34155991687194967395319822),(708,1819518576525467666),(709,3055923),(710,3187015),(711,1589801458478759958),(712,2548015),(715,3547447),(716,9150548930945954291766),(723,4169432579004432842800),(724,3252579),(725,34458075653734221088358466),(726,14647165200672710262850),(727,9335173998771600531624),(728,14942313105852063088706),(729,15052993570294320398402),(730,3318091),(731,3187019),(732,102816485294234),(733,3318099),(734,139100771664029),(735,9298167937122211668057),(737,3481935),(738,3514703),(740,307039356319737415769300418588),(741,1089951383434608754),(742,8376917447770183825685918350065698),(743,2810177),(744,3449175),(746,3514711),(749,80273610948720),(751,133605831155925),(754,824243403734728790),(755,12322934004627232448586),(757,1116972981198831736),(758,13577312604388260847663),(759,136355885326525),(762,12323397936965328486480),(763,2941263),(764,11806425149669825175577),(768,1121502422705299632),(772,1544791853705740358),(774,235852828254296),(775,15101173914),(776,1441187618846343197),(777,166583595704408),(779,1612380482799722566),(780,1008906933858443360),(781,105562780344367),(782,10334953487),(784,8412728729038313152706),(785,14161469587),(788,133605831188693),(789,1134986279256858705),(790,103366643826845),(791,14765605011),(792,1094478076094881962),(796,16912375920),(797,124806851911818),(798,138553499009120),(803,36574175471422335386845231),(813,684627416971264024),(829,36573843430029008950460454),(832,118211594215559),(842,9335079437474217869466),(843,1089970077414260850),(845,819735405792378934),(847,837749804301860922),(849,864771402066083904),(851,1103514961828012178),(853,963869287847886934),(855,1008886590141939808),(856,12322888965331752443921),(858,8539496118570289373311757392994342),(860,133603012305043),(862,1139540462862344379),(866,1135006073687965820),(868,2398346975799809351702),(871,9298023808193931870364),(874,2398324453952576495638),(875,1121529911972421813),(876,873796744135131270),(877,8966135548799832473746),(880,58639839069354975732777094),(887,1135009372759752872),(897,138555109081203),(903,16913416378),(917,7583834161),(921,118211594076294),(967,133605160050886),(968,176479200354392),(969,1639378441399271468),(970,105562780868657),(971,1504264404458881094),(972,196819561537603),(973,196819561537571),(975,3383655),(976,1094477526137757862),(977,1117015860474355808),(978,1117015863091576921),(979,5608355196092069716057),(980,9150593972441799458873),(981,1585403418477600860),(982,103366643605651),(983,3547457),(984,3449209),(985,118207567519878),(986,8966144564247370727618),(987,1802435),(988,3383599),(990,4464634536726706651192),(991,13872496542763753201752),(992,14094540954),(993,2941281),(994,133605831139506),(997,4464634531777360625712),(998,3481959),(999,4464580488031405129753),(1000,133605428486346),(1001,3023183),(1002,11142297321521979711530),(1003,307042076661049923723839471650),(1004,1504258906229702670),(1005,1094478076094898346),(1006,1441214007528063023),(1007,702623118883528763),(1008,1585329197751664657),(1009,8412683683694915035271),(1010,911230258850786995620417052720),(1011,8965991420966902775942),(1012,118209782169742),(1013,11437526296992653131814),(1014,103366643761291),(1015,118211527385238),(1016,3023207),(1018,139104596893867),(1019,995401079087431744),(1020,1121523864993988761),(1021,1139547611231568050),(1022,851266649557827642),(1023,1121529912039489715),(1024,3514721),(1025,4169401060404111015983),(1026,176478126571600),(1027,29319845686888028321480733),(1028,2744623),(1029,3449143),(1030,1134987379708313724),(1031,3383607),(1033,2629943),(1034,8265118731706551206032),(1035,16980418780),(1036,3383639),(1037,3088727),(1039,1504264404458881038),(1040,3247018815225808371782),(1041,193528878473313),(1042,1139536064882999490),(1043,9150593984536427307062),(1044,3579064714900986707990),(1045,29319845718421472788291606),(1046,873798944500670602),(1047,14315123807345938333762),(1048,16980418748),(1049,1139547611231617208),(1050,133606032556210),(1051,16309330098),(1052,1139516821147631770),(1053,1589797059895312398),(1054,1589797059895279630),(1055,12550586510),(1057,7932924192900087103622),(1058,8412710711340798935190),(1059,2398346971951317434382),(1060,1116977929001156728),(1061,3383631),(1063,73147133372170714242826386),(1064,1139547611231748312),(1065,837755299443515453),(1066,8929061886975671803965),(1067,138554371711148),(1068,1504263854031978510),(1070,16711983288),(1071,842274297670213779),(1072,3481969),(1073,118211594469399),(1074,1441187618644942865),(1076,8412683687543608795336),(1077,102816753819802),(1078,156546505898354161178027518096747805097990),(1080,13872496542762679066649),(1081,1117015859333111863),(1082,9664471121),(1083,2398346971951317467150),(1084,1116998270905163831),(1085,118207634554904),(1086,14765670587),(1088,13872496542762075086873),(1090,13208332681418425950255),(1091,36572404372303933834919974),(1092,111225640025575111036100625),(1093,13872496541113814548536),(1095,4169432570757491589137),(1096,4169450593402942324784),(1097,9335079437474352136386),(1098,118211057508499),(1099,911200341774156197037389709401),(1100,1116998273120706712),(1101,3210026235790281293849),(1103,1657386792259026961),(1104,120960373448851),(1105,139104060407989),(1106,616563056268892237742038507655),(1107,14765605051),(1108,139102985756733),(1109,12550815914),(1111,13208337187767973240879),(1112,1597594),(1113,1139544860908855483),(1115,79169199677487),(1116,138548666589208),(1117,133605092835482),(1119,3449191),(1120,864790096045736000),(1121,6288294749438710112992674367979542),(1122,15101214925),(1123,101167351849095),(1124,8412728726839155589314),(1125,15369437304),(1126,9187505493132019597506),(1127,75264635291046463315312792),(1128,7305658335949344538759),(1130,1026944424931295426),(1131,13872496542762007986201),(1132,128107534688406),(1133,16980484253),(1134,1121530462936432840),(1135,14094123147),(1137,100617260548230),(1139,1445686270402904102),(1140,9298280542513307254996),(1142,1094477526070509718),(1143,136905573728361),(1144,1094477526070542490),(1145,34155364430346315352104985),(1146,120960843423946),(1147,76171477315281164759933111),(1148,508966138500882524),(1149,133605160050838),(1150,16980222106),(1152,1585320401323089945),(1153,139104597319868),(1154,1121530462063894697),(1155,118211594494102),(1156,118211660873787),(1157,1094498968359362743),(1158,1441220604597829661),(1159,7626953570371634206016490371997718),(1160,12617998514),(1161,1022428728394137754),(1162,124808664146098),(1163,10035970054809536544776),(1164,4169401060405654667278),(1166,1099011914909311159),(1167,436897547735875654),(1168,864793943195304000),(1169,1657386792527921249),(1171,11843372707403870634032),(1173,14161174670),(1174,16980197533),(1175,29319698144468883112124441),(1176,1121523865061171353),(1177,117660629655616),(1178,1612345848116297815),(1179,508960090112999494),(1180,118761685926023),(1181,9335169527061367455956),(1182,972895731106513090),(1183,193521630584924),(1184,1657386792527863856),(1185,101167352135848),(1186,100615448510550),(1187,1585329197751697425),(1188,73147908202978552159813771),(1189,9298276039463033012434),(1190,500916249596007452038377671161135122415682),(1191,1589827849979445286),(1192,9335119975917305544858),(1193,13208413754460270772294),(1195,1121529913046130869),(1196,1139547611231781084),(1197,873799495061913738),(1198,76473745663678469782438082),(1199,15638003879),(1200,1121529911972389045),(1201,1612413468148555846),(1204,1089992620221554834),(1205,1139547610493149365),(1206,184174707966032),(1207,76473487157030168680571050),(1208,139102986395821),(1210,10335993871),(1211,1026937276897755330),(1212,15235514578),(1213,176478126538832),(1214,2908499),(1215,1139547609687875765),(1216,139104597278893),(1217,1504383700329660486),(1218,193521630584920),(1219,1089975025887764626),(1220,36574175471427282584936465),(1221,3579082729848245289016),(1222,103916332474506),(1224,8929070911221921120426),(1225,14094393483),(1226,1589823999741927438),(1227,106115354804240),(1228,14765482123),(1229,968374534997622918),(1230,826968127563246703680042491922),(1232,12618099930801560543254),(1233,1802379),(1234,1139516821147566234),(1236,73146911988722182323912850),(1237,968374534997680271),(1238,1585335794821431325),(1239,8929066404872709161106),(1240,972895730502123655),(1241,118210855911559),(1242,73146948904731627220058258),(1243,1094478076094898330),(1244,7158142929604665491590),(1245,1139547611231781052),(1246,100061397180470),(1247,1094492917286953099),(1248,36574175493945280184918033),(1250,8929061902373466046632),(1251,1139516821147680944),(1252,1139547610761617589),(1253,9335174003719671251113),(1254,9335151504963860447420),(1255,120960373448861),(1256,31133049948863736691679246),(1257,7158165463545855164550),(1258,13872496542763753201720),(1259,136355683713144),(1260,1117015863091470423),(1261,1117015867252736089),(1263,6752183951195412414550),(1264,1049457474863251650),(1265,8929233021562488823895),(1266,8929061902373466046630),(1268,968376736503939206),(1269,1121522216330772632),(1270,10335526995),(1271,100062068351030),(1272,138546787311687),(1274,15369511008),(1276,1008885488952279121),(1277,1117025756146180201),(1280,12148154512),(1281,124806650757288),(1282,8412557571359201657000),(1283,1139547611231355047),(1284,1089950282312196177),(1285,1094477526137757831),(1286,13208413754460270772262),(1287,968375087236694151),(1288,1612345298024849446),(1289,1121521114201645228),(1290,1139513522210095258),(1291,133605092581515),(1292,123705258868752),(1293,1026919682631098536),(1295,837768498281513075),(1296,1139547611231748280),(1298,1139544861982597307),(1299,16241868902),(1300,133053390700598),(1302,98967590600806),(1303,2951812344557387202574),(1304,1094500068206264470),(1305,133606300901577),(1306,931039112868091513011654033446),(1308,41210611658967890494102125845338923055),(1309,1441214007528095791),(1310,1121502422369714342),(1315,1657386792259166225),(1316,1121529912375124149),(1317,4169401060404111048752),(1318,133055269781590),(1319,1139547611231649980),(1320,4464621029226963206169),(1321,138554706690072),(1322,1135006073687965811),(1323,15369650290),(1324,4169450602748791193647),(1325,292766964282376209),(1326,864770297587687439),(1327,4169450602750603173935),(1328,508963939007823920),(1329,1134992875521056829),(1330,123314123386407213708361757),(1331,299601136580997818180438376462),(1333,36573585126071831024336951),(1334,792372905794208187097280798734),(1335,11807051200046479900719),(1338,1121529912375025817),(1339,139104060145821),(1340,1396214294466838550),(1341,1121529913448792245),(1342,105565599457344),(1343,138551351525440),(1344,1026919682966642856),(1347,237499880914958),(1350,16241868912),(1351,7516905543),(1352,9150422813660022513722),(1356,9298275989428407902297),(1357,9298275991627162722397),(1358,102264246083600),(1359,133053390454808),(1360,9298122867041077305433),(1362,684603224963620951),(1363,6789212565475876470904),(1364,5132066197314019215469570044534936),(1367,968389380955103382),(1368,16913031354),(1369,1089950282312065105),(1370,138555109621880),(1372,138552827338838),(1375,1089973376486047912),(1379,138550948593688),(1383,133055269789835),(1384,1090000867028189339),(1386,963853890657984601),(1387,1116971880478531599),(1388,1089950282311655439),(1390,1504255606821888014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a43d7824905c1 0xa9c4cc8429127e 0x100c4eb42498a66 0x28c44eb42498492) (w 0x9242f580cd053a 0x1c943c2877502ea 0x21220bac0370022 0x4600881750202)) (q (w 0x25220bac20f0345 0x11143708059001a 0x42416a40599162 0x27c428f82e68347) (w 0xf0c08083a48493 0x26404d84e284ab 0xe3c214841e853b 0x111402887e8856b))) (q (q (w 0xe54436439180b2 0x260416a853e872b 0x256c44c82d48737 0x6c425d8564874b) (w 0x31e27a80c68783 0xf7e00681071291 0xbd617c82f5079d 0x210a21ac0fd0869)) (q (w 0x47c21183a300a6 0x95606982550e66 0x160a066c0cd0f65 0x2282227c7dd03da) (w 0x7d42d3446f8746 0xf461e888dc899f 0x13d646483a11189 0x13de1fb88170276)))) (q (q (q (w 0x59c0b0828310b9 0x14ce0fa86408a17 0xbec17c80150db5 0x166e0f685a68b07) (w 0x15922f5c10111bd 0x1b9214cc299038a 0xa41eb460790f2 0x34436c4633805a)) (q (w 0x14ce09185328d83 0x1ac36fc99508bd 0x25412346e186f6 0x5e0358016848f) (w 0x26c23a6c31f0fc5 0x7b416e475581aa 0x1e763ef872085bb 0x18fa3d9c56b05c5))) (q (q (w 0x26123ddc64d02e6 0x96c35a47c78bba 0xee41de893c8d6b 0x1dec0b986f48773) (w 0x12240fa888e8f93 0xdf403585868fbf 0x1fce39086430c36 0x11ac3c985a90c09)) (q (w 0x1816234894e8b53 0x15ca0cec19d0045 0x1543ed45739406 0xbec0cf4793936e) (w 0xbee30483c6833f 0x1952018c0330061 0x941a146098262 0xfcc2d94343805a))))) (q (q (q (q (w 0x8dc141481187de 0x117c1ab84c2903b 0xdfe1bf85dd0c16 0x125a420c38300f5) (w 0x155c536484391b2 0x273c38748498f5e 0x15e607f8578909b 0xedc42680f101f5)) (q (w 0x2b645598a2e909b 0x1b740f58423068a 0x1d8409181a70ca2 0x1c8c07781270542) (w 0x7ac00f40ef824a 0x11842f487af05c2 0x1d8242dc6511566 0x48c42d885d824e))) (q (q (w 0x1c8c1ed80ef054e 0x126c2a040ef824a 0x1e243c884ea90b7 0x23241fc86750ec2) (w 0xf6c39f877107f6 0x1d844ba851290cf 0x219c1d48097024e 0x216c15382cf0e46)) (q (w 0xd141a480fb0f06 0x3bc387892d01e2 0xfe2077c84d07b6 0x1e443ee42cf8692) (w 0x12dc14c85408a27 0x107c2118399061e 0xa663b8873f104a 0x816276858b0409)))) (q (q (q (w 0xb7a276c2b71475 0x4b4331458b8b9e 0x1e4613a824c8b9f 0x1a8a36fc37b0dbd) (w 0x20ca426c0d10196 0x8cc29f435d86ba 0x219e49583a890b7 0x1b92404c80903b9)) (q (w 0x181a436c6630162 0x8cc481456b8ad6 0x209421a460789f6 0x18443434435861e) (w 0x1cfa437c71b0e0a 0x250a43cc7010a42 0x17c3eb487f8a22 0x130c11182b3030e))) (q (q (w 0x1f7417081db00f2 0x155c2b0860b09da 0x17e2e3884b0f5e 0x29ea0c3c2330471) (w 0x207428d423984f2 0x2a441f42b38a2a 0x18c33486d5103b 0x1ac324488383da)) (q (w 0x1bac0b988830252 0x230a441c0650da2 0x1d5a446c5570b2e 0x10a421984af0d7a) (w 0x17a430a845f0986 0x19240f78383111a 0x47c34280a9025e 0x220c38c8103024a)))))) (q (q (q (q (q (w 0x1b44375817300ca 0x1b54334468580c6 0x40c08f80a9025a 0x4cc38c81ed00c6) (w 0x5cc03286850e92 0x19a2032c6d10dd6 0x1c6422782590252 0x4bc36886eb02e6)) (q (w 0xcb401d444f80ca 0xe0c42085870326 0x7bc0ed85850abe 0x17e409987188077) (w 0x1b44342c12d0cd2 0xec2ad85b29107 0x6419680d90766 0x21043f0858708be))) (q (q (w 0x220c3a4838306fe 0x20042af87290e96 0x76c3dc859d0b0a 0x1b440b9864903de) (w 0xcb41d983648033 0x130c22f80790326 0xdfc42087e10b0e 0x1614400855f0706)) (q (w 0x7bc0ed87b90c16 0xec34287488077 0x641208243043a 0x16043dc880b0b3a) (w 0x113c32481ef03b6 0x1aa43a5817300ca 0x1d3c36886eb0e52 0xee04e82188033)))) (q (q (q (w 0xb7a032c4af1449 0x106427040798562 0x156c53241939166 0x13c0f181468563) (w 0x1ac56e81db03ba 0x6600c8750809f 0x51e37c888b0de5 0x78e1d183a10431)) (q (w 0x1b8a196c3e708c1 0xe4c4ce43658a42 0x20642e683c705fa 0xc5c23085dd1096) (w 0xdfe1fe84f685fb 0xe4e388825b0df9 0x1c8c3c4825b0fb9 0x6d44d4444f8dee))) (q (q (w 0x7b40eb44f78af2 0xf341d6839683af 0x10fc38743ad8796 0x200449f87608abf) (w 0x10a451d85a50abe 0xb8414687d48b67 0xc3a2e6c7af0aae 0x19263b8873f11fa)) (q (w 0xf22342c1231565 0x212c40c836b0c3a 0x4844f184610bba 0xd143a984570d0a) (w 0x1c3c4e78135071e 0x21743b8873f0272 0x114421041358c92 0x14ea30ec73f0ee2))))) (q (q (q (q (w 0x4d41dd892d0936 0x1cfc3b884510c3a 0x114601e80e8826b 0x112c077841d1271) (w 0x3ec0f988688c3b 0x112c07787710c3a 0x3ea077c92d0692 0x3bc2e580f30746)) (q (w 0x219c091807481df 0x4d418383a9000e 0x3be07880fb01de 0x1edc18784b70a81) (w 0x1082079c7090896 0x14fc22583bb01e2 0x3bc290844b01e6 0x112c24d842281e7))) (q (q (w 0xeec29d4135822a 0x112c09a811501f6 0x45447e413581e6 0x1edc0798135061e) (w 0x3bc29087090896 0x25c04880e881e7 0x102414087f90752 0x125418383050086)) (q (w 0x18cc06880348087 0xfc18f83f90966 0xc14384869f0752 0x162c052403f860e) (w 0x146c27886e304a6 0x28ea048c127044a 0x13c4386837912f6 0x7c04883db0816)))) (q (q (q (w 0xe8c5268495153e 0xa9c183893b007e 0x4841c785250ffa 0x3cc168811501f6) (w 0x112c3db80ef0a42 0xfe46d844b0a82 0x221a048c2c914ed 0xac400d40a584b6)) (q (w 0x1ec22f8461064e 0x157440081db06da 0x168c2d287b91096 0x18b200dc37b0b3a) (w 0x6d43f640ef8592 0x17e42bf81d681e7 0x17f43138a3481f7 0xdcc2d5847e822b))) (q (q (w 0x170c3e6836d06ee 0xbdc17c857c826b 0x33c107815103e7 0xb4656a875e8563) (w 0xac410880d3159d 0x1c8453182e08563 0x1e1c0f68726864f 0x21d44fc875e8777)) (q (w 0x12ce28e87268937 0x1c2c2c5c51f0f01 0x6540ce89e48b57 0x18761be836c8b97) (w 0x18b60cb886b1435 0xf9c324c0b10795 0xb340fb86008d0b 0x81c13481f083ef))))))) (q (q (q (q (q (q (w 0xac412741f1809a 0x18061388a3d04d3 0x7143168a031069 0x8cc0cb821111e2) (w 0x54c17c890a8d53 0x1b463ed87ad029e 0x93412886a9136d 0x102422846a98422)) (q (w 0x125443f445184ee 0x1d260b1896e8dd7 0x27323a5c8e70fb9 0x11723a9c30709f2) (w 0x9a412547ed87ca 0x1fe640c89a084d3 0x1a5618383990d29 0x1ff60be827504d1))) (q (q (w 0x13263df84890991 0x20d614f803b0841 0x21ba368c7930da1 0x13bc26e47939202) (w 0x33600380cc9083 0x5d23a9c30d0ea5 0xc143a64175800e 0xc3618686948e9b)) (q (w 0x16217ac2f513c1 0xc1c1dc40598206 0x10e0b080428773 0xe521c8c0ff0721) (w 0x3427b439585e2 0x1146180845089ef 0x6a1e8c47907a1 0xc0c3a9401b80d6)))) (q (q (q (w 0x1d4e28280108d2b 0xee23a6c3090e99 0xc0402143038606 0xee613585ae8087) (w 0x11421bfc3ff06fd 0x17bc27040c38186 0xed4043820488a3 0x220406f823f0442)) (q (w 0x158c1f580b104ba 0x206430f85d70b2e 0xb040c9829e810f 0x8161f281788327) (w 0x88616382c31405 0x722053c113014d 0x172a089c2c11062 0x7260af803704e2))) (q (q (w 0x92a1dac13313f1 0x14144658aa7001e 0x193a007c03704e2 0xd74554424b80d6) (w 0xd7424c895c86bb 0x27944198a21067a 0xdc13885051196 0xbac0fc89ba86bb)) (q (w 0x57416681f713ca 0xdc300827102c6 0x67c071835c83ef 0x279400784ef1066) (w 0x18040fb8271049e 0xee44e240e3806e 0xdc13880230392 0x2c50384f08047))))) (q (q (q (q (w 0x134099801f01c6 0x13601b8271138e 0x2b4435e40238046 0x3c4d287db039a) (w 0xb040ca81f11502 0x232c026802304d2 0x3e01b82710a0a 0x5f428086b90d5d)) (q (w 0xdc138800f02be 0x18644a140238266 0x1d9401b82710046 0x4cc007801f0016) (w 0x8c30c8a3c8047 0x7c0058765006e 0x1402005c00f0266 0x3c0c0815f0452))) (q (q (w 0x9c4134800b000a 0x3c09982e9006e 0x3e09786548017 0x92423f402380d6) (w 0xf9c48f40378f3e 0x19841338710809b 0x21604286da81c7 0x1e120cac3930dc5)) (q (w 0x72637a872104b6 0x73652781d112b1 0x7c61b5881f13f1 0x1c4a0fbc25d14a1) (w 0x8a6155867f056e 0x9c62118969084d 0xaae08080fd0d45 0xba612185550799)))) (q (q (q (w 0x8cc55f827d05a9 0x5840b28abe86bb 0xde4497439382ce 0x140640c87c68773) (w 0xc2c1a484470319 0x11b41a482988b5f 0xa6639f83f90802 0x289c18b82fd1051)) (q (w 0x16bc46684f106f2 0x1aec14c8a4d0f06 0xe4c387873f0e7a 0x122c1ca429987b6) (w 0x17b4037806d06a2 0x1f642f3831b09a2 0x1a741ed8a27003e 0xde414c85210e0e))) (q (q (w 0x21842ee88191096 0x148400586fd0bc6 0xfc16a43518532 0x15044518055038a) (w 0x12dc22388fd0aca 0x26121cac70f0692 0xfe452683db06a2 0x1484380800b072a)) (q (w 0x13c438683930532 0xe4c0058395119a 0xd4614c85210e02 0x1c341bc82e71051) (w 0x112c07b803e85cf 0x12dc1fc403f8e1e 0xedc02a818d0aca 0x3de1a5841f0846)))))) (q (q (q (q (q (w 0x12dc2a0898d0ac9 0x2c4173418d8692 0xfe42048a4d153e 0x28a438083db0726) (w 0xb9e14c852106a2 0x3de22380f70319 0x3dc46682e709e1 0x148438083930e1e)) (q (w 0x1540c640f78532 0x12dc2b2844711fa 0x2a3202ac3490e1e 0x12bc278842911f2) (w 0x85c30384870a7e 0x3dc22685150466 0x14620c6c70f09f6 0x13e434a84b906ba))) (q (q (w 0xce414cc30f0156 0xe4c387855f08ce 0xfc43c805501ee 0xe4c14c870e85cf) (w 0xfc43c805501ee 0x9dc1f38a9e8533 0x5cc2ee8a2908b6 0x29342f385511096)) (q (w 0x10a41a28417079e 0x1fd44c085190aca 0xde438784b901ee 0xe8c068815886a3) (w 0x6417ac2f51086 0x271451481730aa2 0x21e42b283450696 0x289c2788487151a)))) (q (q (q (w 0x1c3c55f801f0972 0x6cc43c82f4872b 0x1ac04184748367 0x25b43ec42f580c6) (w 0x10a40d98a4d05ea 0x2a040e281c70a82 0x7c1a88511072a 0x289c55f84b906f2)) (q (w 0xce41998341092a 0x121c17384f10532 0x63407b83930e1e 0x2c441541b3951a) (w 0xb9e40186fc8533 0xd4639188550b65 0xfc1a8852105cd 0x1c3c21f84f10852))) (q (q (w 0x1ac0f7883a85cf 0xb9c0978475128e 0x2a3407b851b04a6 0x10fc27884290366) (w 0x150400f81a70e1e 0x63455f84b9038a 0xbd44e841c58e1e 0x72c0e7849b0f2a)) (q (w 0xacc23385410252 0x6cc54680f705ce 0xcbc00f8a271452 0x12e40558a4d066a) (w 0x154387818d157e 0xa6217ac39310f2 0x10a421f84f106f2 0xb344988541153e))))) (q (q (q (q (w 0x2a3407b8a4d05ea 0x63455f84b90366 0xa661888a290e1e 0xbd61d180cb07a5) (w 0x3dc14c831f02b2 0xe4c43c80550156 0x12e40e285650696 0xa660c68abf0e1e)) (q (w 0x56416680c50565 0xf3c20b83a30a82 0x157c23340c587ae 0x179c1b484f106e2) (w 0x1c8a159c317068a 0x134c54f827f0fba 0x90411e856d0162 0x17043d78597117e))) (q (q (w 0x31452682b30b8e 0x289c00f81730532 0x2a3443c80f71452 0x7142b2834b0366) (w 0x1c3c0c68abf0972 0xc5437e40c584a6 0x150415382dc8533 0xb7614c870f05ce)) (q (w 0x293420a875502b1 0x16744258a270566 0x314005801f05ba 0x1540558a8d01ee) (w 0x15941a5839310f2 0x63455f84b9038a 0x3dc28d82530e1e 0xb9c00f40c58366)))) (q (q (q (w 0x7a0c6c70f0a82 0x22420e2c70f084a 0xe1c1b8847503ea 0x12bc0e284f108ce) (w 0x94c07b8a8d0a82 0x5741ae8695061e 0x21e402a870f007e 0x31413e82990726)) (q (w 0x145429a818c80ab 0x94c0d98a8d01ee 0x3140ae835d04fa 0x146c02a870f007e) (w 0x1bea02ac0f70366 0x1ac00f40c58aea 0x636204893081ef 0x6ce2d5824905f5))) (q (q (w 0x4de09b800b0031 0x71641284770379 0x20c4465827f05a9 0x7140b3816513d6) (w 0x141421f844b104a 0x61a0e2c4ef033e 0x15214cc15f092e 0x8ac50141c5838a)) (q (w 0x1302159c8410ff6 0xf34168886d0e56 0x1e7c2ea860b078e 0xb7618b847f0bf6) (w 0xb743bd88f90eb9 0x9ac13d805d08d2 0x4dc1c785731492 0x6842438a330566)))))))) (q (q (q (q (q (q (q (w 0x15427788511066 0x1174437427b8612 0x175c40c87af0bba 0x1bcc058867085bb) (w 0xb74173c31b0792 0x8e44b582b3071e 0x10fc214805502be 0x126402e423984a6)) (q (w 0x233c11c857304ea 0x1044200833d026e 0x10a425c827b07b6 0x714184805509de) (w 0x1544dd843f095e 0x45c16a42398896 0x85c02a857304fa 0x1cc325427b8a72))) (q (q (w 0x3ac2a380a1006a 0x91423f8427091a 0x21043fd8469094a 0xf2c1c780a9015e) (w 0x1d7c3ae83170636 0x1a1c3ac872d0d5a 0x1e7c2b3880108ba 0x16742cf85a51032)) (q (w 0x102c19883db00aa 0xd62008137067e 0x2861bc82fd0795 0x177440c871f1266) (w 0x1e4c39087150d42 0x131c01a82df10de 0x102c1ed825300aa 0x19aa01ac401026e)))) (q (q (q (w 0xa0c01a86631316 0x9ec0ae82d3059a 0x10a41ed84110816 0x94c15381c50612) (w 0xd611c8539042e 0x198c3358803003d 0xdd42d440eb8ce6 0x7b42cd847f0982)) (q (w 0x1d7c3ae801f062e 0x1e7c43088011202 0xb7c2ce85a30b4a 0x21442438525098e) (w 0x2064050427b80aa 0x24041f385dd1266 0x1c543fb86a10e3e 0x131c075827b0e42))) (q (q (w 0x94c15385250852 0x6842b982cd0372 0xc2429c821709de 0x28cc09b843f0472) (w 0x15401a8851038a 0x24fc3e1847e8143 0x1c7c02e84691266 0x149421487210fee)) (q (w 0x3ae02a8851090e 0x1dec54780630269 0xde4041876b0e72 0x117422f83dd0936) (w 0x4d449a875c826b 0x168c2d2879f1002 0x131c07582df0b3a 0x10fc42884870852))))) (q (q (q (q (w 0x15402e8469026e 0xa9c51980a104ee 0x21441a0833904a6 0x15cc16681cf0396) (w 0x85c27780350342 0x1540e283090a72 0xcf441940358472 0x71401a8a210143)) (q (w 0x1e5c37a403580aa 0x114213895b068a 0x5ac2f8854b01e2 0x11ac04680af071e) (w 0xf1c3cc879b0906 0x1e7c01b86850796 0x24042ee884b1032 0x131c22b83e708aa))) (q (q (w 0xc1c18283010852 0x4dc12485ab090e 0xd456380551466 0xeb41c78084806f) (w 0x11602a84c7079a 0x16c402284bf12c5 0x4c432040458b76 0x12fc2e284e906fa)) (q (w 0x17c4235847f0bf6 0x131c383870d008a 0x1822042c32500aa 0x12fc2e284e906fa) (w 0x17c4235847f0bf6 0x147c3bb8787008a 0xaf41e583e1010a 0x2c41928055098e)))) (q (q (q (w 0x7a022c137018a 0x174c3e6848302e6 0x11601a80c5008a 0x1bac1a584d9084d) (w 0x120c0b5895b0202 0x121c18085d30f9a 0x28cc09b82490b56 0x17ac4ad408580aa)) (q (w 0xe3c180848302d6 0x2a7432a40af879a 0x4d6193889f01d7 0x1ebc30581310c36) (w 0x21405785fd0f3e 0x4dc12485ab090e 0x15400f800b1466 0x1ebc3058134810b))) (q (q (w 0x5ac24185fd0f3e 0x2a4098861b049e 0x114005801f010a 0x2b1c01b863d0882) (w 0x4dc12485ab090e 0xd402a84811466 0x1152022c12d006f 0xc1c18280450242)) (q (w 0x1c1a01bc037006a 0x16aa022c7770a3e 0x1c82042c46908fe 0x10043c740af86f2) (w 0x1541888249026e 0x7161bc822c826b 0x47c1a2806306dd 0x2a41c780f1084e)))))) (q (q (q (q (q (w 0x212c40c83cb078e 0x100422e81370bba 0x18f422a851b07b6 0x4d418383050852) (w 0x146a0e5c035006e 0xdc0e581cf919a 0xde18083050612 0x72e39383bb100d)) (q (w 0x155c0ed81ef001d 0x5cc011893f0bd2 0x16ac0e5800b018a 0x1a4c1168379003e) (w 0x1d1c3bc81390a3e 0x18f401b84290a3e 0x13c4cb400f806a 0x17a42ab869d008a))) (q (q (w 0x2b1a027c5dd1096 0x2c06282570256 0x12340f48a608397 0x5cc0e5804f03d3) (w 0x1bf400580c50b56 0x19fc389801f09da 0x8b449f85e90f5e 0x190403480028397)) (q (w 0x434088812f0092 0x8f4045804f043e 0x16ac0b981e90482 0x1bf400580c5003e) (w 0x1a741bc81cb121a 0x1ebc33f87130dfe 0x212c2f485970ad2 0xe116893f0bba)))) (q (q (q (w 0x14bc37e81df0985 0xde400182a70452 0x24fc2f188610e26 0x1c2409c863d045a) (w 0xd4214800f0e02 0x11c0ee4003806e 0xa3c148828b0292 0x6e4120823d015a)) (q (w 0x2b1c362817303d2 0x9fc13e80c5003e 0x1844393800b04f2 0x1ebc2ab85690b2e) (w 0x1d14022893f0bd2 0xc2d582530a3e 0x4e446a86930c7a 0x1de4558822d0852))) (q (q (w 0x1952007c0350a3e 0x147c17181f50246 0x24fc2f487af04a6 0x11c0928726808f) (w 0x115431e851f045a 0xdc18383050852 0x2742023c035001e 0x1e5400f80f706fa)) (q (w 0x4dc09881330caa 0xc143bc822d108a 0x16ac28f8047001e 0x138a024c035082e) (w 0x1540248247094a 0x12620b800f006e 0xe8442281191175 0x3dc1be89d1026e))))) (q (q (q (q (w 0x4c432a801f03de 0x147c3bc822d00aa 0x16ac0078047060a 0x4da024c049006a) (w 0x13e18882490f1e 0x212c32a80f70c39 0x7c537859d0262 0x124062800b0e4e)) (q (w 0x11c220840b009e 0x147c01a822d00aa 0x3e007803704a6 0x17a43d7853305c5) (w 0x10a409286fd127e 0xd431e800f045a 0x218a01bc00304a6 0x5cc09b82410742))) (q (q (w 0x31400f85ab0492 0xdb437e83110016 0x1ebc2cb884b121a 0xde449f85e90bba) (w 0x265a023c71300aa 0x1ebc48686fd01ee 0x19fc023893f0bd2 0x1c4c1168429006e)) (q (w 0x94c01a863d001e 0x4d430e40038006 0x11409986fd00be 0x7c0f7867f0d3a) (w 0x3dc098864106fa 0x110411681310c82 0xd4558800311aa 0x1c32001c00f0e12)))) (q (q (q (w 0x594377400f86f2 0xf1a01ac16702c2 0x11842ee88190492 0x140418d403786f2) (w 0x8b401b8136808f 0xc1a4841f071e 0x12647781b2806f 0x18f420283db006d)) (q (w 0xd45588409081e 0x1a64c2822c806f 0x2b62798957027d 0x314086c56d003d) (w 0x145c2e98a130f9a 0x6cc2d584870636 0x23141c780ad08d2 0xf6c182830b0826))) (q (q (w 0xdc1e1816309e6 0x156c301411180aa 0xc4c1bd80390316 0x94c4c2846101c2) (w 0x121c0b781770a2e 0x1f342ee8085090a 0x175c2e988190ac6 0x11428280b10d0a)) (q (w 0x16ac2798ac707b6 0x233431e80370492 0x11a455880350222 0x12201cc055015a) (w 0x3144b08a13071e 0xf6c05684690072 0xe602a816309e6 0x3c452e82291475))))))) (q (q (q (q (q (q (w 0x46442440498262 0xd9c030861b0c86 0x1241b681c106e2 0x92430783490016) (w 0x8b425d85d70f5e 0xc6c2e985c3003e 0x16ac1ed88c5071e 0xc5588035119a)) (q (w 0x17cc10e854e80c3 0x11ac1218241091a 0x15b40b988af0296 0x7c03080c50162) (w 0x11426381b9045a 0x1f342eb8597158e 0xe3c2d5831b0ba6 0xdc1ed88cd118a))) (q (q (w 0x18602a8ab1006a 0x76c024812f0769 0x16d42a7898303ca 0x17c42f9821d045a) (w 0x52c23582430482 0x154263856d02e6 0xd343078457008a 0x1ebc563801f0162)) (q (w 0x170c2eb85970aae 0xe3c18d85d30f9a 0xdc1ed88cd118a 0x1bbc0c28ab1006a) (w 0x5f44e940498072 0x31413a810112b6 0x92403086ef0092 0x183c04d80390b56)))) (q (q (q (w 0x2ac401a88cd118a 0xe744bc82fe8073 0xdc1e180390826 0x247a01bc0550006) (w 0x102c31e83db038a 0x107c1a28037026a 0x177403440398006 0xe3c18d80499032)) (q (w 0x102c31e83db0072 0x1f4201bc0370b56 0x15401b8137059e 0xde01a8ab10006) (w 0x1b64049815309c5 0x24e41a583d30842 0x2b1a01cc7d10742 0x71431e404d809a))) (q (q (w 0xc1b4837108ce 0x132030c345006e 0x30a026c63d068a 0x7140264069814e) (w 0xdc01c81370c7a 0x13602a80031562 0xcdc123824511a1 0x134233833b065e)) (q (w 0x4da026c003006e 0x2ac401b80390492 0x134042c0550006 0xc3c279815100d2) (w 0xbfc26e84e30db6 0x1545588035094a 0xc210834b0692 0x136001842101fa))))) (q (q (q (q (w 0x186c0758063122d 0x4c408f8467003e 0x364062863d0016 0xf1c05480b107ce) (w 0x17042b085d1079a 0xe409b80610b8e 0x10741c78003006e 0x2ac402a804d010a)) (q (w 0x121c30b409b958e 0x9dc28d824f0b56 0x22bc2d540a7806e 0xdc01c8137090e) (w 0x30e02a80031562 0x7f40ed81ed0df9 0x12440b9848d0a9e 0x1b40ed818f0256))) (q (q (w 0x17cc2b8854b0bfe 0xbcc235823d0be2 0x22bc0b981b90296 0xa042d586ef0ada) (w 0x145428d84f304a6 0x2cc05a801f0186 0xf3405480a7018a 0x155c2cb85d1117e)) (q (w 0x26c03085c70b82 0xe741878325010a 0x131c282804d071e 0xe409b8035008a) (w 0x1540018ab1006e 0x1241e3404d8692 0xf9c026841f071e 0xdc01c81370c7a)))) (q (q (q (w 0x2b1c02a80031562 0xf1c06c83cc8093 0x15842e8879500f6 0x18742e385c10266) (w 0xe1411680eb01ee 0x107c1b8838f073a 0x4dc01a804908ce 0xc55880370072)) (q (w 0x13c563804d00aa 0x1bba024c055006e 0x3dc4e8404f82b6 0x20c075879500c3) (w 0x70c0e380c506f2 0x7c0db80690c7a 0x6340568467045a 0x9c1828333065e))) (q (q (w 0x4dc01a8321005a 0x12455880370072 0x107c1ce862f0846 0x16ac02a8003009a) (w 0x5fc05e88d0804f 0xd4182803d00d2 0xe74211862f0092 0x154001804d083e)) (q (w 0x4a4096832a807b 0x71c01e830f06ce 0x127405681b702ba 0xe740248ab1006a) (w 0x154001804d083e 0xdc28c4027804e 0xc026841f09ae 0x4a4075403d80aa)))))) (q (q (q (q (q (w 0x155c0ee806b00f7 0x7c2b681730bfa 0x11a401e8277018a 0xe409b81a7004e) (w 0x12402a8ab1006e 0x13a2013c5ab0006 0x20e1b4834f05de 0xf8c1ee837b08be)) (q (w 0x4a4075812d0c7a 0x17142ea8801078e 0xdc01c8137008a 0x107c1c780851562) (w 0x12402a8003009a 0x1142fd810c808b 0x4dc01e8277018a 0x12455880370072))) (q (q (w 0x15400184690b56 0x22bc3f88922807b 0x3141b084870c7a 0xa0424984bd0a36) (w 0xdc01c813702ba 0x12402a80031562 0x11611684af0b56 0x126c030c1ef00c1)) (q (w 0x314096812901d6 0x1bbc25d830f00d2 0x7c056822d008a 0xd4013803d095a) (w 0x2ac401b8039026e 0xe74211862f0092 0x154001804d083e 0x56402740278b56)))) (q (q (q (w 0x18bc558802702ae 0x108c0808003009a 0x24b2013c04d0006 0x9d416a805d093e) (w 0x57c52781cd04fa 0x9c001805512b2 0x127c47a830e806f 0xdc5108aa9067a)) (q (w 0x68420483f9119a 0x12dc277819f102e 0xc02a802712b2 0x61c0508298806f) (w 0x205c01b85730466 0xc01381cd149e 0x27443bd400380aa 0x11841bb842a804f))) (q (q (w 0x28c09b403788ba 0xa4a01ec3db07ca 0x119439240458912 0x702024c7210e3e) (w 0x1bcc37a863f00d6 0x13e27781a0809b 0x7b426140558ae6 0x21621f897080d3)) (q (w 0xb8a04dc23710b5 0x8d414340a1924e 0x65c005809f01ca 0x27e35c80c904a2) (w 0x206440781ad0791 0x2b619484b4814f 0x13c23c82330ae5 0x119a05aca4f1066))))) (q (q (q (q (w 0x1c5c39387f706fe 0x6c431640c38e36 0x241400887f681b3 0x1b3c5028525104a) (w 0xe4415281170406 0x1aa438b871d114e 0x1fa4029802b01a6 0x18cc02986a281c3)) (q (w 0x3b40e880e70aca 0x1c7450281b10542 0x12bc04840e5840e 0x30c22b89c10286) (w 0x1c8430d830f0fde 0x147439388fd061a 0x9d413987250cc6 0x1c8c38b871d01ca))) (q (q (w 0x7c12782510d52 0x34c0bd89ab0c86 0x7442b240918fd2 0x14402980e101e6) (w 0x24406986a90fd2 0x83c06c82a48187 0xac06186a30596 0x2463f4871d0122)) (q (w 0xaaa061c81f0e41 0x24cc45d83a10a06 0xdec21480630ab2 0x1b7a06cc71b0c86) (w 0x18c32180d9068a 0x138a06cc71b0852 0x1c82070c7e7122a 0x28c438c83e51232)))) (q (q (q (w 0x15b2072c71d012a 0x30e38c80c30bee 0x30c073c84d1461 0x1b9427184690e3e) (w 0xc39280e5013e 0xe9c213834501c2 0x1c435182ab003e 0x1c5c38e80d900e6)) (q (w 0x27e38d842900c6 0xa061c71d01cd 0x11437287250d52 0x1c8430d837d00c2) (w 0xa4039871f0c86 0x27a022c063003e 0x11438c40d9887e 0xaac4df80c2808b))) (q (q (w 0x12b2061c3a10a06 0x3cc26d86cf03a2 0x1c9c28f86fd0af2 0x108c04f80d90882) (w 0x27e0288053084e 0x108407080d914fd 0x11404f86a3074e 0x11608d80c30e2e)) (q (w 0x18c204fc1cd0169 0x6744e540b58576 0x13bc0c980b50312 0x1dfc206875c816b) (w 0x66431340c38e9e 0x7b425840d98a1e 0x99c1f580d881c3 0xa9c150822881b3))))))))) (q (q (q (q (q (q (q (q (w 0x39e1c0845081cb 0x227a07bcaa50eb9 0x1f3c3b1410d8fa6 0xe5a088c6ed0cd6) (w 0x1d8208bc5890b76 0x108c0998429128e 0x28bc2c283451002 0x282456c81ef03b2)) (q (w 0x40c36e87830ca2 0x1c0d3884e8237 0x40c27b89b90236 0x46e39f812f0016) (w 0x117a09ac3e51359 0x20f44a341399566 0x4bc328414983de 0x1df421981730292))) (q (q (w 0x40c34788390f16 0x1d8400586f7057e 0x1b743c1811b0266 0x1b740978ad88237) (w 0x27ec3c1411b8236 0x11842f087b10a1e 0x2acc33a83f504ba 0x2c37b812f0256)) (q (w 0x46e08d80030f12 0x46e08d81330ec1 0x1c8c13385130db9 0x19d43c183f50236) (w 0x55e2a785228293 0x97c52f852f037e 0x1aec3ee8a3b04c6 0x46c39186dd0ede)))) (q (q (q (w 0xc14487af0f06 0x17a449f878282b3 0x5243c4867502b2 0xbc12a805882b3) (w 0xa9c298878b12e2 0xc13484290ee2 0x14b40dd815680b3 0x5ac02c81af14b2)) (q (w 0x94c131825f04d2 0xc144876f0d76 0x1b7408d872303da 0x1a5c1ed822482af) (w 0x20044bf8971130a 0x169c2d2878b090e 0x1c8c0f687dd0142 0x55c1bc86dd0236))) (q (q (w 0x55e3c180030852 0xd5c1f783f30add 0xde42f689850142 0x1c8c0f6876f0e7a) (w 0x218440086dd0236 0x1e0c2fc85a30b4a 0xa240ab86f704b2 0x5243c481590006)) (q (w 0x46c39186750dba 0x12bc03487828143 0xdac0d383450aca 0x1ee4425886103b2) (w 0x7ac432859d0b46 0x52636e811b0e46 0x121c28d8067039d 0x9a43c1816b0b0e))))) (q (q (q (q (w 0x1b7439f87710006 0x96413386f70f12 0x1d8456c814904a6 0x194436e81eb0142) (w 0x19e08d87230cea 0x4c40338a090f05 0x4b4033c0a10ec2 0xc5c1f283ca8143)) (q (w 0x55e090868e8293 0x55a0acc12900cd 0x19c08d8723056e 0x56e090806682af) (w 0xb842d288010271 0x1b740ac865103d6 0x10cc0ab811b0e46 0x2843b0815b0d1e))) (q (q (w 0xca400d85c88273 0x13143f083570766 0x1e0c1c18553128e 0x168c2d288611002) (w 0x56432881eb05c2 0x35c36e876f0e7a 0x1c8c050876100ce 0x2b20abc1390236)) (q (w 0x1a426283b3037e 0x17a430a89470fc2 0x1e22056c38303d6 0x94c1ed85070a36) (w 0x1e0c05687af10ca 0x1cf43b0813902ae 0x1b7408d87230142 0x56e24381590ca2)))) (q (q (q (w 0x2ec0df83570fad 0x7ac3b786bb02b6 0x1ebc43281910446 0x4e40ab8783015a) (w 0x1c8c050873d0ec2 0x56432886dd0236 0xa2401f88548177 0x1a40df854f0a46)) (q (w 0x2ec22f85e310c2 0xe0c3b786bb0322 0x2b43d788650446 0x1cf43b081390f06) (w 0x1b7408d87230142 0x1a60ab81590ca2 0x113c05f8ad91091 0x1c8c32881eb00ce))) (q (q (w 0x19e3d786dd0236 0xc27d81031069 0x10a4033853f00b2 0x219412980690876) (w 0x1e0c1c180ad0f5e 0xa9c05087610e7a 0x7ac09c878b02ae 0x46c39181590ca2)) (q (w 0xd543eb40598dba 0x1a6251854080cf 0x1922050c25d0481 0x9dc12640ad87d6) (w 0x46e1e2836c8177 0xc740108001068d 0x20bc274858d0b6e 0xfc41f68431129a)))))) (q (q (q (q (q (w 0x2184400846108be 0x16742d185a51096 0x2484048400186f2 0x43430e40218016) (w 0x19bc33384f4821b 0x19bc09d8a528273 0xfdc1fe81390cce 0x18cc03a413987fe)) (q (w 0x47c00380748277 0x1de43d80770206 0x47c03b86330cb5 0x286443d81390206) (w 0xa944058a7880ef 0x26ba0abc1db0b02 0x171c2fa41599176 0xdf40ac815b9092))) (q (q (w 0x18c029811d00a2 0x3fc006866303da 0x5660068158823b 0xdf4035805f06d5) (w 0x19b432c8159068a 0x195c339866303da 0x49c08e89e9036a 0x1407f81310c6a)) (q (w 0x19cc09c865d00ee 0x1dc2018a9e80ef 0x34c0ad411d8202 0x21ec47d8a9e82b3) (w 0x4cc09c8077023a 0x47602e805880ef 0xdb209cc7c500b1 0x6c43a4415b8b8e)))) (q (q (q (w 0x13bc142415d8016 0xb0400587f50386 0xb040ae812b088a 0x17425080b482bb) (w 0xb04418800b1376 0xb04488405d82ba 0xec251857c816b 0xb04512800b1322)) (q (w 0x271c09781f882bb 0x2d40ae815f0456 0x344dc40b5944a 0x1a9c14d8007002a) (w 0x13ec4c8812f1222 0x174160800b016a 0x192c030875e80bb 0x126c369875d0dda))) (q (q (w 0x1962728064816b 0x1d743af84890221 0x1bd2088c76306be 0x19c20aec6730162) (w 0x57e33b86351112 0x1be437988890c7d 0x5ee0ae815f0162 0x142444080651281)) (q (w 0xc5c0af86f30efe 0x1ec40bd8829151e 0x11842f185e110c2 0x7c088812f0936) (w 0x1744ed800b0032 0xc5c1e5405d8266 0xc5c1bd882880cb 0x118405385dc82bf))))) (q (q (q (q (w 0x4ac02e417b8f7a 0x193c035802680bb 0xc8c08f40278dea 0x61621f842082ff) (w 0x1eda0c3c4e300b1 0x13540c3418b887e 0x1620c6c38f08d2 0xdf4030418f8ff6)) (q (w 0x646035899680c3 0x1620c9c3a100b1 0x83402c41998412 0x67e2708058833b) (w 0x1620d0c4c709fd 0x136c02c41ad8fce 0x6de26382188367 0x1620dcc4ef00b1))) (q (q (w 0x131c1d441c1873a 0x7161d380588387 0x1620e3c4d900b1 0x85402c41cb8422) (w 0x73e1098058839b 0x11b20efc8bb00b1 0x131c47441e5898e 0x7be4a5805883d3)) (q (w 0x1620fcc95900b1 0x131c49d420791da 0x83635c80588413 0x162108c62900b1) (w 0x177c02c42138f1e 0x85e2638406842b 0x16210cc23100b1 0x131c101413f827e)))) (q (q (q (w 0x87626389b48407 0x16210fc8f700b1 0x6f402c40a38146 0x88e5058058837b) (w 0x162115c91d00b1 0x26ec02c42318f42 0x8d636b80588467 0x16211bca1700b1)) (q (w 0x28c402c423992ba 0x9162638564847b 0x162123ca4f00b1 0x131c4c842499066) (w 0x95e263870e84ab 0x162131c7b500b1 0x131c13740c7818e 0x9e626383de84df))) (q (q (w 0x16213dc4c70781 0x1f4402c427d853a 0xa06263898684ff 0x162142c6b500b1) (w 0x131c1e842878b06 0xa4e3ff80588517 0x16214cc4c7159d 0x210402c429b91e2)) (q (w 0xaae263855e853b 0x10a159c4c709ed 0x1aa402c4043898e 0xafe36880588577) (w 0x162166c4c7135d 0x131c3a442cf906e 0xb5617f805885a7 0x162138c4c704e1))))))) (q (q (q (q (q (q (w 0xe402c405580aa 0x13e02780588073 0x16201fc4c7007d 0x131c43c403d807a) (w 0x39e073805885bb 0x16204fc09f00b1 0x131c01d42fb91f6 0x11602280588077)) (q (w 0x1f5202cca7500b1 0x1e7438641bb8376 0xc0654c876485ff 0xc2609681330ad5) (w 0x122185c1eb13a1 0x182c16388c10ffa 0xdac0d3884b088a 0x2441388345145e))) (q (q (w 0x1474081872710d6 0xac0148063040e 0x190c1be86cb0c36 0x118c0a1404980e6) (w 0x9c421183d70fc6 0x23f45178345125a 0x14741668727034e 0x18c02281030e3a)) (q (w 0x1b2c30d802d0052 0xb6039864306fa 0xac0168049049d 0x9e414d40298052) (w 0x1c92010c9210042 0xa9416687330526 0x1fcc0ab84890152 0x1c7c03081730e32)))) (q (q (q (w 0x190c30d80210dca 0x2484038805300a2 0x18c36580290d46 0x11a427281bc8043) (w 0xc4437989530f7e 0x25407340298426 0x12bc0cf8a250a7a 0x12243df835b09ca)) (q (w 0xfec37981470ad6 0x64c42286f50052 0x1e7c37486f1088e 0x11742f087b10bba) (w 0x8f2014c6f90852 0x86409c827d012a 0xb40c9887c805b 0x264c34d40458de2))) (q (q (w 0x1ba43e083f90146 0xb409c81cd0326 0x40c01640498de2 0xf6c01440518de2) (w 0x7bc21f86ed0146 0x14e0c982110092 0x14c34d82370835 0x6f40ef80490bde)) (q (w 0x1bc40168139039a 0x27bc48f404980a2 0x12402240518dda 0xc7c1318050808b) (w 0x1bc437483d90622 0xf6c13f83450326 0x25da024c0d10146 0xbec0cf8331077e))))) (q (q (q (q (w 0x1a6c049809907b2 0x9fc21080570092 0x1260c986f10dd2 0x74c0ef81030189) (w 0x1ba43788049104a 0x424014845480a3 0x1ba431086ed077a 0x144182840107b6)) (q (w 0x1bca014c6f10092 0x19f422586fb0a4e 0x1bb41bc84290052 0x1241ed86e90c42) (w 0x14420086f90de2 0x40434d40298dea 0xa417d80a30126 0xd2c06581528093))) (q (q (w 0x28c022804903be 0x1c9a014c02905f6 0x2952022c229055a 0x103c23c404986b2) (w 0x5cc3b440518a16 0xb3c0fd87eb003e 0x5c42ce8a55101e 0x59c0b281611182)) (q (w 0xadc093868880a7 0x1dd41ac86c500a6 0x594460823b00a2 0x8aa028c16102ce) (w 0x59423e84770092 0x144378816102ce 0x1241ac86ee8093 0x1260b2816702c2)))) (q (q (q (w 0xc5c031881d05d1 0x28b40f689d102e6 0xe3c378801f06f2 0x295c11586ab03f6) (w 0x295401a81bd059e 0x584460847d08ee 0x1243ad816502ce 0x10a452540358eda)) (q (w 0x23044188817054e 0x1d6c0b2816702c2 0x230400f81ed0092 0x1db40b2816702c2) (w 0x6ac52b4035806a 0x44c50f8167059e 0x59c0b280350016 0x14a4293404982c2))) (q (q (w 0x28b418b837907d2 0x78c3ba86ab01ba 0xb3c52b838f0526 0x115c01a800b14aa) (w 0x5940b080490d8a 0xd44fa876d02ce 0x12640d850e806b 0x1e32028c2d905c1)) (q (w 0x8a437e40538b7e 0xd41874045808a 0x1c601a83fa80af 0x2322048c0351049) (w 0xd44664093806a 0x2601a80088133 0xfe2055c0350155 0xd420440dd806a)))))) (q (q (q (q (q (w 0x44e01a821681cf 0x62209cc03508a5 0xd42554147806a 0x58601a889282af) (w 0x2112017c035005d 0xd411c4165806a 0x62601a823c82cf 0x98a0cfc0351435)) (q (w 0xd407641ab806a 0x6f601a843481db 0x1520e6c0351149 0xd40164055806a) (w 0xd605880a0805b 0x58c135802f04d1 0x58e00187408143 0x74e17982ed1109))) (q (q (w 0x191409485f90cc9 0x1ebc2ab81db00d6 0x1cd40b981d30bfa 0x1ce4366871503da) (w 0x1914098872c83c7 0x846098864483df 0xdbc3cb806b03dd 0x1cb20f7c2ef05da)) (q (w 0x1cd2109c7970266 0x84c2e088bf03a6 0x1b3439c82ef05da 0xdf410841d383c6) (w 0x1e7c30584c503c7 0xbcc17689530912 0x2c38a81ed0e6a 0x84e36681d30dce)))) (q (q (q (w 0x1b342fd85c503dd 0xc129823083df 0x2c38a85a30fba 0xda210bc1d30dce) (w 0xbb410b85c303c6 0x84c3a086cd05de 0xbb40f7848502d6 0x78e39c82f30e6a)) (q (w 0x19943a080a90175 0x17441f383e5057a 0x1e5c1bc85c11042 0x1b9c17882ef05da) (w 0x1b9c0e5872903a6 0x7be0f1872d03a6 0xde441083e502c5 0x7bc17882ef05da))) (q (q (w 0x1ce439481e30e5a 0x64c069873282c7 0x24da0f7c1d30dce 0xbbc17680a307b6) (w 0x1ce40b181e30e5a 0x78c0f7816283c7 0x78e08182ba82c7 0xf6c36681eb02b1)) (q (w 0x48c322837b123e 0xbbc17687e900c6 0x74c373800b0e2a 0x48c32241ef81e2) (w 0xbbc176882106f6 0x84e0f7872905e2 0x84c1f381210cc9 0x7be39681ef0e52))))) (q (q (q (q (w 0xbbc17689370e71 0x22fc24287348427 0xbb439c87970b82 0x93c0b582f305de) (w 0x1d0433280bf04ee 0x1b9c10983e507ce 0x17c322421383a6 0x26ac45b879706f2)) (q (w 0x1fa4366873900c6 0x148437f8103041e 0x1a9439882ef05da 0x1b9c0b1800b0e2a) (w 0x1a0c109872903a6 0x67a02fc72d03de 0x24444558a15058e 0x147437f87450206))) (q (q (w 0x9440cb81630a42 0x1ca4069805f049a 0x1cb40e986e70426 0x21240f6873880bf) (w 0x74c373800b0e2a 0x2a406982bc82c7 0x171c2e085d102c6 0x1b9c17782ed06de)) (q (w 0x1ac108416383a6 0x17e366805f02c6 0x122402384cb086d 0x1ff4004404786f2) (w 0x41c0da82cc82c7 0x1474068880c832f 0xf4a0f7c0cb03a7 0x26cc1eb421187b6)))) (q (q (q (w 0x8441d1880d07b6 0x95c081851d03de 0x7bc006819683df 0x14dc256419784ae) (w 0x6d41a583630542 0x58c139830083df 0xd24307827b0012 0xe64018805710d6)) (q (w 0x3543aa893907ae 0x14743a381ef101a 0x65c20a825703ca 0x2612b810307b6) (w 0xa92018c10304ad 0x35440681b50562 0x94c16580310a3a 0xbc0a7419784ae))) (q (q (w 0x211a017c1b50362 0x2c39380e50776 0x65c127802f02d6 0x14743a382530596) (w 0x7ba072c2570062 0x3b40be880d03ca 0x65c127802f01ca 0x14743a382530596)) (q (w 0x1d92017c03104ae 0x10a422082a71316 0x2c393899901ea 0x1c0c323863881cb) (w 0x2c3938349039a 0x394066880d0f02 0x14743a38009005e 0x89c0bc40ed84ae)))))))) (q (q (q (q (q (q (w 0xb7c0f382b90e06 0x1ebc42481e1039a 0x11043b2845d0bd2 0x1d1c29084290892) (w 0x2c39387770d86 0x33440680d50212 0x95c004802f01ca 0x108206ac3990a3a)) (q (w 0x108a072c3990606 0x394076842701aa 0xdf40ac40d58062 0x18e41dd80930caa) (w 0x1c9c3a3860f0262 0x14743f480630016 0x35c00d40e58062 0x19540a181eb10ca))) (q (q (w 0x1a4c00587270eee 0x26aa00dc05f0eca 0x354072801b019a 0x14743f48063005e) (w 0x11ba00dc01f0062 0xb3404a803b02ca 0x6c12b82a50b72 0xbe12b81030692)) (q (w 0x225400d80310599 0x163a017c257005e 0xc60bc845d099a 0x15c18f81d307ad) (w 0x1d1c0a789390732 0xbc12b81b50a3a 0x1d940fb88b881ab 0x1d1c06a809300e2)))) (q (q (q (w 0x95c3c08639112a 0x35628e801b0df6 0x15c0f480d111b1 0x1c0c06e89390732) (w 0x1d1c44a814f01aa 0xbc12b81b50a3a 0x35e453825681ab 0x35406b83050515)) (q (w 0x8e01181dc81af 0x3ec393861302e6 0x22e431c878102e6 0x35c08984050eca) (w 0x69c00d86fb0012 0xbc28e8747003e 0x1ec4264863881af 0x14740048781117e))) (q (q (w 0x3962c080d70e06 0x394076c1730f01 0x147400f801b0df6 0x6c07686fa81cb) (w 0x394011851d003e 0xbc28e801f034e 0x5e42668a668047 0x47c214876500c6)) (q (w 0x40c45380d10c1e 0x53c00f81a70012 0x95c0da8747112a 0x1c9c12d80d5005e) (w 0x147400d86fb0046 0x47a011c0d70e06 0x35e06880d580e6 0x3b401140e58206))))) (q (q (q (q (w 0x147400d86fb003e 0x20341d183228037 0x2421e862b00e6 0x6c0178345036a) (w 0x147412b8103023e 0x4c4049813a8013 0x1d1c08f80090eca 0x6d400d81030692)) (q (w 0x2628e8257005e 0x6e06880cb1019 0x6c08f80630011 0x95c01781b50206) (w 0x43ee40098a3a 0xc136851d0436 0x29f4290867f0e0e 0x4a409880e300be))) (q (q (w 0x66c0358a7d0c82 0xc1e1801f0322 0x18c290883f007e 0x22c40a782cc8037) (w 0x32c34f40238206 0x12a4152402f8a42 0x41444a809500e7 0x2544cd8022812b)) (q (w 0x6c068801b005e 0x86c54880308047 0x10a4155836504ba 0x268c3f480a908f6) (w 0x9b4080801b0182 0x8c03185210006 0xbe4a882448037 0x6c0da81071332)))) (q (q (q (w 0x6e00480230696 0x64c01c88c50125 0x1bc03685448047 0xd1421e403180be) (w 0x7dc22c86c680db 0x58a037c48907ea 0x128c10440958142 0x3b616382a08143)) (q (w 0x5140a58a110d65 0x57416881d481eb 0xba07dc75f0786 0x41c1a58999036a) (w 0x1a02017c6390336 0x72c10388e30326 0x68c21c410581a6 0x93c2bd85d91132))) (q (q (w 0xddc1b982a70b5a 0x127c0cc891f0a86 0x8541df80c70ce6 0xd2402b80710756) (w 0xc44019875f068a 0xf6c04881ab02c2 0xbec48383d90e66 0x8b40b487850a3e)) (q (w 0x1dac08280030e1a 0x34c00587210e76 0xc8c41f403380be 0x10f40728874818f) (w 0x1d541fe83db0ebe 0x6c1a2834900ae 0x66c017873b091e 0x31c1cc88a70066)))))) (q (q (q (w 0x31e01980d30336 0x17a442480e505b1 0x1d543a684010f56 0x10a421f80910ebe) (w 0x7c00587210e76 0x6c31c80d3018e 0x66c017873b091e 0xac41f40918066)) (q (w 0xcc0cd809104a2 0x3340a640c781a6 0xbc0488251018e 0xbe39d80d30066) (w 0x3f4019c0cb0311 0x18c05b86728123 0xd1454788590d0a 0x1d4407e81c5084e))) (q (w 0x177440c884b0122 0x3f421084290fda 0x1d7c3c28751038a 0x10fc00186f50122) (w 0x8b40e280fd0842 0x123 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6510960528476104438311728362045469),(1,2039994),(4,16913195123),(5,1581239),(7,102261091606586),(8,136351723864161),(9,98967590600816),(11,5387097863744825712655),(12,14362787926),(13,14429347855),(15,46),(16,7084391977708732424256),(17,1013430876867412082),(19,55011437959209848190402607),(20,118209714733110),(22,1017931725769457778),(23,14429905008),(24,1751926095852224527),(25,118207835955314),(26,11437526309087280939033),(27,123323420671525002857349186),(28,990910679707304050),(29,950359589014364275),(30,6862796847897752903769),(31,12483534963),(32,75263602025642968384438417),(33,9187428918740993122419),(34,1135012671697158205),(35,36574249303442874983710807),(36,1544801199621603384),(38,12323244775540838023215),(39,1139547609419292786),(40,175931524653116),(41,9298276029016866521177),(42,9335174016363585175666),(43,116561924391106),(44,1121515066619011186),(45,16616688715103144019930474951534026758),(46,139102583791803),(47,67),(48,4169428079252425007121),(50,1540287703315832854),(51,307042076661072441721976324130),(52,1139531665628430507),(54,914284056576393230),(55,55010589413494854412083217),(56,977399330331181209),(57,111612981035162),(59,123709487775768),(60,1012731670813146649329471389730),(61,138550948601872),(65,100948995705517228201410630),(66,139103321940141),(67,849264348114804446113095409689),(72,837769596114976880),(73,1013429227600052418),(74,1121499123834781831),(76,1121520016837673154),(77,139102986379445),(79,1139547609688113266),(80,76473708666594335116320883),(81,118761685311602),(82,4464404830053416173606),(83,1022573837773095336522956595222),(85,9335174027360312295618),(86,12618117929805699014681),(87,105559626489920),(90,1008906381753581655),(91,10268860558),(92,102814740168816),(93,1121496924475826326),(97,12987624843758776664144),(98,138550948839478),(106,84672462856327),(107,118207835938951),(108,36574175475925385258328089),(110,1121515618656944322),(112,34155991763778153507987503),(113,9150422813657874776121),(114,118210050531463),(115,1121515617918664857),(117,138550948528144),(118,1139513521673158810),(119,139100771729565),(121,12617998475),(122,24025686051),(123,1008889886260535383),(124,1139547057717338269),(125,67707299202764817220632663),(134,4169432573505733533710),(135,235852828254300),(136,74961665777190732219211823),(138,130568453148416927244681254),(139,4317051569790614134802),(141,12322825909438941159438),(142,1139547610090487922),(154,12987070844371909402653),(155,14362820694),(156,968386083359834265),(157,972895726676861066),(158,1360122824748253201),(159,1121530462801936498),(160,12483190886),(163,98968060395688),(164,12618117938603604238358),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,122105197422654854925770786),(171,119311106113690),(173,237499880882190),(174,819738702582046743),(175,3800466176732372844561),(176,1139526168003281090),(178,995413729243398294),(179,9335174027360043810930),(182,247607957310063223079140941863),(184,1441218405574606903),(186,102816619348115),(189,2454456317570585903229726376779798),(191,118211594109078),(192,11275657350),(193,12215181446),(194,139103322128538),(195,124258908258418),(196,118207835979890),(197,16980385987),(198,97863179329587),(199,1139547609016713330),(201,14430134386),(202,9150449853955188408377),(205,12483190896),(206,102816485367922),(207,98967590625448),(208,1117027411990839411),(212,4612231005115496538168),(213,1013428127081709682),(214,7158178972145177116786),(215,2398346971951317467174),(217,124808731189362),(219,819754100241612915),(220,139104933027954),(221,91277921235013572783104045),(222,1139522869334130835),(224,14295916658),(225,963886882650996851),(226,14161174642),(227,134704335839346),(228,1116998272918880313),(229,102816619585650),(231,100617327632498),(234,7453178213453494149142),(235,11142342363015744405542),(239,118211057238130),(241,102816619348082),(248,12323433926726932578318),(249,1597627),(251,4464621029226963197977),(252,1139547610761887858),(255,1117015867252408409),(257,134705007009907),(258,4464634536726975143992),(262,101167351881842),(269,123157785501792),(270,56826413437437135541125235),(271,76171477238698530483658866),(272,1139535512979595432),(273,842274297670066290),(274,1121523865061089449),(278,16912957552),(279,116560246309013),(280,842274297670320242),(281,1139547610761625714),(282,1121511768487010418),(283,118208976740466),(290,129755929460851),(291,1139547609687883890),(292,1139547609419415666),(293,79172353777679),(298,6936818044912748806259),(299,16912957555),(308,102816686727334),(310,136351925076083),(311,9150593984536695955545),(312,963881381267652723),(320,851280397144834163),(322,1042382087290659613793833115686),(323,107214867447922),(329,1121512317907263602),(331,34156139369243293977493518),(332,117660294668403),(333,842273747041992818),(334,1139547610090717298),(343,1441187618644992029),(345,842273196212314227),(346,13556752467),(349,842273745968218226),(351,6936818045460558168178),(358,6899902032168378056819),(361,9334894774494520754291),(362,1121520566325100658),(363,76169411027718040785748122),(366,13087752307),(370,827018904956652917954401984559),(371,12618392685118304739410),(378,14497276051),(381,118761685434482),(382,2312449739784081361135498709712919),(383,864793393506418749),(385,14832820437),(388,136354542829625),(389,255041945181136770822800809998),(390,1139528917520498842),(393,53332153016342),(396,102264246001680),(397,1540287703315832914),(405,15034097808),(406,1585320400987488281),(417,8560262142083443318919),(425,183624683593798),(431,1008906378531954727),(434,102266796138550),(452,123709354041488),(453,13577348635934797389872),(454,1585403416330117212),(459,1522279351851835410),(461,76473561092630749182853276),(466,337592345659159381423359054185747161743498),(476,34155733468828174500945945),(477,1135012667535532079),(504,193522167455817),(518,1585333595798167632),(522,118761685704851),(545,34154552728568326877552662),(546,12617998506),(565,23757471843),(567,120960708993171),(573,102264782872600),(583,7158178974346951868550),(589,15033565265),(601,138551350943808),(602,37480722217142522764345388),(615,4169432579004432842769),(623,8265105217604838694970),(627,36574175471427284195794969),(629,1441218405574606873),(630,11806479219254303776797),(638,6973639411135840378894),(649,4169401058205087760431),(676,106115086336016),(678,15089733908562725388294),(679,15089887040847405711394),(681,4169450593402942357552),(682,2810167),(683,3547439),(686,3481873),(689,3547417),(691,3416349),(693,1116998272919207993),(694,13208332681419566800943),(699,1441220604597764125),(700,12550815883),(701,4464548965583463874585),(702,14094516411),(703,2629935),(709,16912269371),(712,2548015),(715,3547447),(716,9150548930945954291766),(723,4169432579004432842800),(725,16912957542),(728,14942313105852063088706),(732,102816485294234),(734,139100771664029),(742,130870020295329207393058863),(743,123707943551000),(744,3449175),(746,3514711),(749,80273610948720),(754,824243403734728790),(757,1720459),(770,1589895470011703334),(774,235852828254296),(775,15101173914),(776,1441187618846343197),(781,105562780344367),(782,1504264402646474766),(785,14161469587),(793,118761685377159),(796,16912375920),(797,124806851911818),(798,138553499009120),(803,36574175471422335386845231),(829,36573843430029008950460454),(847,837749804301860922),(856,12322888965331752443921),(864,968380584526274698),(866,1135006073687965820),(868,2398346975799809351702),(874,2398324453952576495638),(876,873796744135131270),(880,436899746356256785),(897,138555109081203),(933,34154552733074675485499430),(937,100614307520609),(968,1121496924475957398),(974,864776897878794299),(975,3383655),(977,1117015860474355808),(978,1117015863091576921),(979,5608355196092069716057),(980,9150593972441799458873),(981,1585403418477600860),(982,103366643605651),(983,3547457),(984,3449209),(985,11807033199947460124720),(988,3383599),(989,819734300173066256),(990,4464634536726706651192),(992,14094540954),(996,100063074705447),(997,4464634531777360625712),(998,3481959),(999,4464580488031405129753),(1002,11142297321521979711530),(1004,1504258906229702670),(1006,1441214007528063023),(1007,4464621029224815722513),(1010,911230258850786995620417052720),(1014,1585333595798208599),(1017,7084198299829709168678),(1019,995401079087431744),(1020,15237537589268316872726),(1024,3514721),(1025,4169401060404111015983),(1026,176478126571600),(1028,1508731716511252494),(1029,3449143),(1030,1134987379708313724),(1031,3383607),(1032,123314123386405014953541657),(1033,2629943),(1034,8265118731706551206032),(1036,3383639),(1041,193528878473313),(1043,9150593984536427307062),(1044,3579064714900986707990),(1046,873798944500670602),(1047,14315123807345938333762),(1052,1139516821147631770),(1055,12550586510),(1059,2398346971951317434382),(1060,130872972157190267312922638),(1061,3383631),(1062,968379483135492160),(1065,837755299443515453),(1067,138554371711148),(1068,1504263854031978510),(1071,842274297670213779),(1072,3481969),(1074,1441187618644942865),(1078,7084369463005371957271),(1080,13872496542762679066649),(1081,1117015859333111863),(1083,2398346971951317467150),(1086,14765670587),(1090,13208332681418425950255),(1099,911200341774156197037389709401),(1101,3210026235790281293849),(1104,120960373448851),(1105,139104060407989),(1107,14765605051),(1108,139102985756733),(1109,12550815914),(1112,1597594),(1115,79169199677487),(1116,138548666589208),(1119,3449191),(1123,101167351849095),(1131,13872496542762007986201),(1145,34155364430346315352104985),(1150,16980222106),(1152,1585320401323089945),(1155,118211594494102),(1156,118211660873787),(1159,7626953570371634206016490371997718),(1160,12617998514),(1161,1022428728394137754),(1167,436897547735875654),(1169,1657386792527921249),(1173,14161174670),(1174,16980197533),(1177,117660629655616),(1183,193521630584924),(1184,1657386792527863856),(1186,100615448510550),(1197,873799495061913738),(1199,15638003879),(1214,2908499),(1218,193521630584920),(1220,36574175471427282584936465),(1229,968374534997622918),(1233,1802379),(1234,1139516821147566234),(1241,118210855911559),(1244,7158142929604665491590),(1246,100061397180470),(1252,1139547610761617589),(1258,13872496542763753201720),(1260,1117015863091470423),(1261,1117015867252736089),(1263,6752183951195412414550),(1270,10335526995),(1271,100062068351030),(1272,138546787311687),(1280,12148154512),(1286,13208413754460270772262),(1287,968375087236694151),(1290,1139513522210095258),(1303,2951812344557387202574),(1308,41210611658967890494102125845338923055),(1309,1441214007528095791),(1315,1657386792259166225),(1320,4464621029226963206169),(1324,4169450602748791193647),(1325,292766964282376209),(1326,864770297587687439),(1327,4169450602750603173935),(1333,36573585126071831024336951),(1335,11807051200046479900719),(1342,105565599457344),(1343,138551351525440),(1347,237499880914958),(1351,7516905543),(1357,9298275991627162722397),(1360,9298122867041077305433),(1367,968389380955103382),(1368,16913031354),(1370,138555109621880),(1372,138552827338838),(1379,138550948593688),(1386,963853890657984601),(1387,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x63c21f80110ebd 0x3f42108007045a 0x2460e28091039e 0x1c0d68913030d) (w 0x7142138091002a 0x66c048c00d01fa 0x3f43e08164818f 0x1c00a86d91142)) (q (w 0x336063809d001a 0x19cc3c280e70081 0xa9c009889b14d6 0x18e437a825505a6) (w 0xa54251853c8083 0x109c3e081fb0082 0x1c840c2875f0852 0x7c370864f0c72))) (q (q (w 0x18e40c2805d0ebe 0x10a41a280cd0ea2 0x2284107820b084e 0x23c36c809d018e) (w 0x3f40068015000e 0x1cc21340418122 0x1bd2039c04101fa 0x3ea047ca6b0ea6)) (q (w 0x23c3c280430f22 0x10e22b82a7082e 0x23e21184a30a75 0x10404880070086) (w 0x15c1d18751012e 0x3f447e8015073e 0x10e21f808e802b 0x1d7c00a8429011d)))) (q (q (q (w 0x28540d880130086 0x1c8402082a5053e 0x3f403983a300ba 0x109a00ac0910c72) (w 0xa8404e80fd0952 0x10e07e829f01fa 0x108202bc13308a9 0x24400a80738406)) (q (w 0x2162047c0fd0086 0x69c1a287c91012 0x22ac453879100c6 0xe8c3a880971256) (w 0xe7c00a81a10406 0xb0c009801f011e 0x10c0488639058e 0x27403980408027))) (q (q (w 0x24407e80430026 0x2192009c0910336 0x5cc01a401584b2 0x10e02f854c8083) (w 0x20ba039c05f0b61 0x17c02d408f80be 0x24602f84b480b7 0x204204ec05f02d9)) (q (w 0x17c17e40c780be 0xde02f8036819b 0x15a000c05f0001 0x10843e089a50606) (w 0x2e42ed8193046e 0x62202bc013024a 0xff40d5405f8172 0x40c068818881f7))))) (q (q (q (q (w 0x1b2202bc05701fb 0x111433981fb054e 0x15c39080c11156 0xa6c37a805f0152) (w 0x2e400985db046e 0x3ec17d405781fa 0x18ec0f1871280bf 0x1c4c0e5821f0af2)) (q (w 0x88c15f824c8173 0x3fc16b40fb8396 0x33c15f880d058a 0x78c0e5800b0192) (w 0x2e413582750d8a 0xeec0d740b98512 0x3fc15281a7003e 0x3ec0b5880d054e))) (q (q (w 0x2e410682310446 0x2e600587270396 0x3263ab8aa102bd 0x3ee3ab86790162) (w 0x14a07ec06b0615 0x212c2ee84610006 0x3f400f40ff88ae 0x1d5c1bd812b0e4e)) (q (w 0x217c0a840fb81f6 0xa6413b80bb118e 0x118433c8053107e 0x1d1c42585dd065a) (w 0x2e605c84570eae 0x2e43ec8063107d 0x3ec37d875706f6 0x3fc358801e8173)))) (q (q (q (w 0x1d5c1bd80a90172 0x14c05c80028177 0x2ec064815f017e 0x115c3ab80fb0df6) (w 0x2e612d890e80a7 0x117205dc3890385 0x206440083c913da 0x53a064c59d0b4a)) (q (w 0x62c39740fb83e6 0x147c3a3829d0022 0x1a7c17c8153050e 0x3ee0a780fb05ba) (w 0x2b207ec18b1561 0x1b0207fc673151e 0x164412041059162 0x41608288aa8213))) (q (q (w 0x632089c12f0c69 0x5cc2b6824303f6 0x8143fc85dc828b 0x334414414d9202) (w 0x15ec2958204819b 0xf220a8c2670352 0x1ec440585d10172 0x54e0e082d48173)) (q (w 0x104407384b702cd 0x11ac02185f282b3 0xdcc217845e8087 0xde063803682bf) (w 0x31e0af825f0a9e 0x169400088010819 0x1fb41c6400186f2 0x11c4239892282c7)))))) (q (q (q (q (q (w 0x14e029865482cb 0xe2c26281bf00cd 0x1224130826505b6 0x19cc33686590ce2) (w 0x225c287406784ce 0x168c3d8886113aa 0x59e24482df0b42 0x133a0b4ca5b0ca9)) (q (w 0xa142d0416d8706 0x10fc01141798fba 0x1fb415a831a82fb 0xe20c3c753007a) (w 0x261449f83db0852 0x62e3d786108073 0x7b443b88a9052d 0x10e0a58042831b))) (q (q (w 0x20a024c0490159 0xde449f831702ca 0x9c2041c3e307ba 0x52e00681010696) (w 0x59601c86050059 0x37c11f8089022d 0x26240a040898762 0x1904001826d04ba)) (q (w 0x4ac290870d0cc2 0x241a06fc21b025e 0x129421381610232 0x45e0168193050e) (w 0x21c2066c3170199 0x1dfc12e80b10112 0x3d406682e70ce2 0x165c40c879f0f62)))) (q (q (q (w 0x17a42ee85e10ac6 0x45c09b89db08c2 0x4bc24d812b0016 0x2b1a044c00301be) (w 0x3d62d58ab509ce 0x8b407a838301d5 0xc044812b025e 0x276c18b80488113)) (q (w 0x19ac0058117026e 0x1d7443987630256 0xc31e875f0f46 0x19ca024c0df0112) (w 0x1bca044c0410912 0x4ac32f86f500de 0x124376812f0c7e 0xc37c406f8016))) (q (q (w 0x4cc024800b00de 0x143c30686248093 0x12453e406f8912 0x11ec094831881bf) (w 0x1c3424481f702da 0x37c12d87050e16 0x1bf2075c26d0a42 0x12411d819502f2)) (q (w 0x3d60b987110912 0x20e01c80830031 0x1c6408bc3e50199 0x2bc244817302ca) (w 0x1c5c38f871b0e42 0x46611d80490d42 0x3d43ea828f0e95 0x16743dc81ed02e6))))) (q (q (q (q (w 0xe406140f58fba 0x200407a873706f2 0x7c07587dd0b4a 0x1a340c585fc8073) (w 0x55c18880f1110a 0x3441ec890708d2 0x8ec484802d0146 0xb600985db0e1a)) (q (w 0x1dec044855501fd 0x33433d849b0252 0xf40168019062e 0x4c35b825b0bb6) (w 0xb611d87c90ef6 0x77c3ce8a6b0031 0x268c1a584290896 0xe4386802d0202))) (q (q (w 0x3ac08c825b0092 0x1d7a016c23b003e 0x96c016875d01ea 0xb600f80eb0232) (w 0x17a430a80831309 0x1c4411d85cd0b8e 0x1e140f6877f0e86 0xb43b180490e4a)) (q (w 0x29fa016c0eb003e 0x20e01680398092 0x29440b6807b158d 0x18f411685ab0912) (w 0x2ad4016808304b6 0x25f41cb402d805a 0x143423580b30762 0x187c2b683cb078e)))) (q (q (q (w 0x165440787cd0baa 0x1f7c320407b8b26 0x173a041c70b0e1a 0x12240be80190f9e) (w 0x1c7c3908a7d02e6 0x22611d80490e2e 0x22c38680431419 0x904147801d0096)) (q (w 0x5cc3ea80a503b6 0x16743cf880f0f72 0x45200ec25b05c6 0x66c24487dd0f5e) (w 0x7409888b68087 0x22412d81730086 0x226c04e813c803b 0x4c4338864d006a))) (q (q (w 0x214c3dc880f025a 0x5f4093859d0032 0x1cdc3bd81410fba 0x96c00e870b0ece) (w 0xb411d801f0112 0x64054805e803b 0x167440780350482 0x49c563804502e2)) (q (w 0x96c00f8173025a 0x95c55885ab0072 0xb411d8049003a 0xf2c06d807c803b) (w 0x16c085831706fa 0x159c2ae817702de 0x7f414886d51032 0x16742cf85a30402))))))) (q (q (q (q (q (q (w 0x1844058889b03ea 0x1a4433b86530552 0x6409681310612 0x9b455a817d024e) (w 0x1c44016823b0f0a 0x1dcc35f80490e4a 0xc00e877f0e86 0xb605880b8803b)) (q (w 0x7e201aca470c69 0x169425788011046 0x297a01cca3b14b2 0x91c1198429095e) (w 0xd9201cc039054e 0x28e43ae4043803a 0x4b4071404b8ebe 0x1f600e80c480b7))) (q (q (w 0x17a430a87e50fb9 0x3c33f88490002 0xfc28e801b0e0e 0x37c0f6826d0a42) (w 0xc02180d3003e 0x3e424815a8003 0x9b413780470281 0x2da000c001026e)) (q (w 0x201fc12900ea 0x13ac33940018006 0x1c8409181290f3a 0x6000819a8087) (w 0x126c325806b001d 0x86a023c75f03da 0x7401440018002 0x1bc1298aae8053)))) (q (q (q (w 0x12438f803d0326 0x4406980490e4a 0xf6c1298512807b 0x34c0c982fb155e) (w 0x7c0008029007a 0xe441340298006 0x27bc37980cd00fa 0x7402486e50d32)) (q (w 0xa409b801f0002 0x1c7c08b87248073 0xf602486a1015e 0x137c385848901c1) (w 0x4a456b406f8e22 0x1afa044c3e513b6 0x22406680e10912 0x7b40678317001e))) (q (q (w 0x147c033400f86f2 0x218451d88530242 0x17a42f185130f5e 0x3c3bf80c307ca) (w 0x4401e837900de 0xa409b801f0002 0x2122007c0030072 0x1ebc021861b0496)) (q (w 0x33c38680490e42 0x23a014c01d0dea 0x2341d7836f0062 0x58c1e3834506a6) (w 0x7fc54781870292 0x17a41f8802f026e 0x4401485c70bae 0x1bd43b586b70ef6))))) (q (q (q (q (w 0x1e1400f8001003a 0x191a007c003001e 0xbec55783db04a6 0x4a402340298326) (w 0xa409b804b062e 0x1bb43af80490e36 0x7c3ae8001003a 0x12a000c00f0ec6)) (q (w 0x1d8c00080d3017e 0x3c38d801d0dda 0x6001801f0092 0x4388805b0105) (w 0x59a014c521001f 0xc21f86f90612 0x19f415486f300fa 0x12437286e3024e))) (q (q (w 0x76000801d0dea 0x147c49987f70045 0x190c52e810d0a42 0x1c9424481310c36) (w 0x12437e87210e3e 0x4c4000402388ae 0x400f80230052 0xbe069805e8053)) (q (w 0x4b424480d90069 0x168c425886105ca 0x1ac0c640318b3a 0x1a4431b843f0912) (w 0x28ec14682a9008a 0x12400f80010062 0x228c1d285408063 0x268c257816b025a)))) (q (q (q (w 0xdf40358553108e 0x162c429864d087e 0x3c024861b0062 0x49c01781370046) (w 0x7c00e80290262 0x139446b40318002 0x94c04d86730736 0x268c3d8895b025a)) (q (w 0x211c21f85a102d6 0xbfc125878700a2 0x4dc09380310f0a 0x186c007851f005e) (w 0x12401180290262 0xc00e801f0002 0xda000c00101fa 0x1cc0aa400382be))) (q (q (w 0x109c3118270801f 0x8e0298780803b 0x2014c13100e9 0x3e4000402f8512) (w 0xd610580008063 0x201bc19d0001 0x6d400040398362 0x10e0d68000807b)) (q (w 0x2022c1070001 0xa8400040478206 0x12e15180008093 0x2028c29f0001) (w 0xa9400040538592 0x17e0e5800080b7 0x2033c2c10001 0x874000406f888a)))))) (q (q (q (q (q (w 0x1f64e4800080e7 0x2041c5bd0001 0x8d400040898f5a 0x2360ba80008117) (w 0x2047c2550001 0x21f4000409b8af2 0x28e4538000813b 0x2052c2b30001)) (q (w 0x11bc00040b381e6 0x3162be80008187 0x2066c2210001 0xaec00040d984d2) (w 0x37e166800081b7 0x2070c0ef0001 0xbc04340e39222 0x21e1698000805f))) (q (q (w 0x2042c0850001 0x17400040eb9072 0x3be2dc800080bb 0x2078c8ab0001) (w 0x123c00040218042 0x25604a800081e7 0x2072c0e50001 0x3b400040f5907e)) (q (w 0x15e02b800081db 0x1a2000c1050001 0x14e029892d0896 0x1474011c0230ec9) (w 0xbe01780ac80d3 0x47a029c0530105 0x28421140ad905a 0x15dc37d40a1887e)))) (q (q (q (w 0x3e637281270cfa 0x16c04380ef028d 0x3be0a283cc810f 0x3f61a5803d0489) (w 0x215a018c0310105 0xf407e804903a2 0x122041c9a3008a 0x268c02280fd0a72)) (q (w 0xe40764045807a 0x36424a895e8093 0xaba076c275044a 0x31c03c40fd84c2) (w 0x177400181e103ce 0x4438d40038b3a 0x9dc06c40118016 0x31e0a780de80f3))) (q (q (w 0x6407280dd05ea 0x2344ef40d9808e 0x11c06c894501aa 0x47c4d98074811b) (w 0x602060c0c10272 0x1e42f280ed118e 0x39c060801904ee 0x23f4022808d0286)) (q (w 0x20a203cc04700a6 0x198c43680af07ce 0x2361e1871b1266 0x3062d2810f06bd) (w 0x69c17081af0852 0x25c07882a7013a 0x7c0f686d90112 0x3c427e80508113))))) (q (q (q (q (w 0x94c401835e812f 0xa9c24a81a5108e 0x12a40f6808f010e 0xec04e80c50852) (w 0x25c01a81ed012e 0x47c031807f0102 0x6f404681ed0112 0x60c06380130252)) (q (w 0x23f40528079003e 0x28ec06081ae806b 0x32416f403b83da 0x19cc37a8ad504b2) (w 0x274214803b0ebe 0xc1c02881c3054e 0x128c03e80ab036e 0x9c4054808d034e))) (q (q (w 0x1c06a812901be 0xf0c00f88fd006a 0x50a01ac04700f2 0x1d406380e1016e) (w 0x12540cf407f9372 0x1f4055811f0686 0x50c25180bd01ce 0xe402988fd04e2)) (q (w 0x29403f800701be 0xd419580790786 0x12a402d4035808e 0xe6022801d01e6) (w 0x11c01c80490129 0xd603c83c3006a 0x1d406380cb023d 0x2a841dc4039814a)))) (q (q (q (w 0x22e43b289f10df6 0x24024c0190a3a 0x18e2029c0130252 0x4a406b80498092) (w 0xd40528053018e 0xd4004806880a7 0x1c82029c04700a6 0x4a455040758042)) (q (w 0xde418b8345123e 0x1e043ab801d0046 0x147431c80090eca 0x760238053006a) (w 0x19e433984ed0cad 0x31a01aca6f04b2 0xe8c0bf4053814a 0x29c3de40798196))) (q (q (w 0x1fc094886d0ad6 0xf9428e85dd0e4e 0x1b940578725081a 0x1f6006801d0e36) (w 0x1fe4ec856b0a25 0x19aa006c00d007d 0x16843b186ed005a 0x7b44ec87b300fe)) (q (w 0x34009801d00fa 0x1e400c402d803e 0x5ea016c053005a 0x2f400c89db0ad6) (w 0x8408f80a901a2 0x1c6c37280af0e4a 0x3a2010c0070e42 0x1c4140822f00e6)))))))) (q (q (q (q (q (q (w 0xc3404b80250286 0x6c08f803111fa 0x7c06880d70012 0x18c5174025800e) (w 0x4a405e849b023e 0xfe01081ed00fe 0x4a405489d90171 0x4f4031864b023e)) (q (w 0x16742d087b903b2 0x1d8c3d486ed0fba 0x641388345007e 0x8400f81ed004a) (w 0x1c06f81a7003a 0x186c012403f805a 0xb4010801f01ae 0x3f40074025803a))) (q (q (w 0x324218842d0f66 0x5743398313029a 0x3e3c286b70ed6 0x186c24d824b145d) (w 0xc4346800f0252 0x9c40ff83450c72 0x1d7c0e480250032 0x7c06f81a7007e)) (q (w 0x740168021000e 0x74008400f808e 0x3cc04b4011801e 0x7c004801b008a) (w 0x3c403180ac8037 0x6c0a580f3012e 0x1142ed401b803e 0x6c0f683bb0026)))) (q (q (q (w 0x44007801f0a3a 0x283c01888148023 0x4e01580090c66 0x76415381a700dd) (w 0x6e3d785571476 0x4c1388345150e 0x47c03180d5000e 0x35424d861b019e)) (q (w 0x1c067811f00ea 0x7fc03682708043 0x126c03180070026 0x47c06a80210ebe) (w 0x7400f8011019e 0x3ba007c047001e 0x4bc01c4011862e 0x17402440138016))) (q (q (w 0x34009800f0016 0x4e007800b00a6 0x1cc1758a01036d 0x24005806701d6) (w 0x3c009800701ae 0x4c02e80688027 0x3e023800f025e 0x30c4d1899b00a5)) (q (w 0x3c09880388027 0x105404189de803b 0x4c21f801d01a6 0x3c30783c30126) (w 0x76014892a8027 0x1c9a010c131001d 0xa9c0d3851d02d2 0x844dc805100b6))))) (q (q (q (q (w 0x7c029801d030a 0x76009814b001e 0x16c4168029023d 0x4c0a5801d01e6) (w 0xd407c4013801e 0xffc319401d8c36 0xe6405080088043 0x26cc307809307aa)) (q (w 0x47c010800701be 0x26009800f01a2 0x195400a857f0279 0x12cc28e88b90df6) (w 0x9605d8184802b 0x4c09880070012 0x4c400f8015001e 0x1c06f81a7001e))) (q (q (w 0x27c430e40098026 0x2ae431c85c70caa 0x186c03a88490a3a 0x84042811f00c6) (w 0x47c0988007012a 0x183c0494015819e 0x8608f800f0276 0x132c40c89f1078d)) (q (w 0x7ac43287cb0b3a 0x1c9c32a826707d6 0x14743818ab91172 0x1c0028021004a) (w 0x2400a80cf0262 0x4b400f800f0026 0x4cc0074005801e 0x1843904005800a)))) (q (q (q (w 0x1e372871f0c86 0x11c00240098032 0x128420c804a800b 0xa0c29e80370116) (w 0x924027809f019a 0xa007c11d0372 0xe36a8241101e 0x7c12c80110ce1)) (q (w 0x4645f85d11016 0x96400880770cd1 0x6242f5884c8027 0x5600280470326) (w 0x8600a808d0031 0x5400c8131000d 0x36a003c021003e 0x20b406d4021808e))) (q (q (w 0x1402f804701e2 0x1c012c05f0136 0x10a40514007800a 0x34407d80008053) (w 0x64c01981890bd6 0x18c27e4001808e 0x7c08f805100b6 0xb600280008057)) (q (w 0x11c213829301e1 0xc608e84a5094e 0x2964064852d1541 0x6400f803b1476) (w 0x3c40d38047000e 0x75a019c0e3054e 0x1bb41af82590212 0x3c40d380330cd6)))))) (q (q (q (q (q (w 0x20a2019c007003e 0xde41f38443137a 0x442d08034806f 0x5cc31a874b0246) (w 0xdc32f867100c2 0x1bb2008c019003e 0x7ec008866b0886 0x2a400f80070066)) (q (w 0x1e1c12c80028067 0x1dac35b80038f92 0xcc37a875f0ce6 0xce003801f0152) (w 0xde4008811b1309 0x6c2f485c70032 0x1bb2008c01f03da 0x7ec008866b11e6))) (q (q (w 0x6400f81ed0056 0x4602380f500c6 0x1dac35b815d0005 0x4437a875f0ce6) (w 0x64003801f0066 0xe002802d0062 0x1e9c04881bb0df1 0x169c3d283b30652)) (q (w 0x1eac1bc85131282 0x21842ce87b903da 0x1f742d288010b46 0x2a3c01787848023) (w 0x1400886f50ce6 0x1e12008c01f0222 0x44289867302a2 0xb400c89db0222)))) (q (q (q (w 0x7c00380030ad6 0x10418b807a8007 0x7c33587630eba 0x1ac04b4011800a) (w 0x8fc12081fb0f76 0x18d2015c047003e 0x574058867100c2 0xbc009802a805f)) (q (w 0x212c0268131003e 0x742ce85a1101e 0x186c04c8019001e 0x4c430781270002) (w 0xc003801f008e 0x204c015400f800a 0x1c30d802f0f66 0x64098801f0ad6))) (q (q (w 0xc00780050002 0x166432386f48007 0x1bcc37c801f0002 0x3c2b58003000a) (w 0x60028025000e 0x115407881c70139 0xd242548153027e 0xc5c07b4003894a)) (q (w 0x206401781d5079a 0x126c05a845f0bba 0x314214838f025e 0x7c02380030146) (w 0x6402e8005024a 0xe01680010016 0x10cc09786e10c99 0x102003c68b0f02))))) (q (q (q (q (w 0x2a6c18b825d00f6 0x192007c005003e 0x3c48085dd1032 0x2c40ea8345000e) (w 0x6402e8125003e 0xb44ed80010016 0x44a003c0470006 0x4d42ee884b0d62)) (q (w 0x19e433b86710cae 0x174092801f000e 0xb4000800b0032 0x97400840078006) (w 0x64003866b0ec6 0xb44ed80010016 0xe00081330006 0x1bcc00586b10a91))) (q (q (w 0x10cc22e85dd1096 0x17400c86fb07ce 0x197c00f86ed005a 0x2c09280030cfa) (w 0x600081330002 0x15406684b90465 0x40028059009e 0x4002811d02b2)) (q (w 0x10cc40284ec8007 0x1c8424487f2800f 0x117c1a280288017 0x6c2e385e903e2) (w 0xe0c035800f83da 0x4e09480008023 0x1c7c39281730015 0x10c04b400b8dca)))) (q (q (q (w 0x340238005002e 0x12b2006c01f0002 0x268c01e81b30a72 0x26c05985eb0696) (w 0x3d4031800e802f 0x7c00b800d017a 0x126c30d8001000a 0xb400c80b50016)) (q (w 0x9c009801f0006 0x186c24d802d0032 0x22001c01f0026 0x26009801f002a) (w 0x409080110c6d 0x8c05a801f000e 0x126c004802d0032 0x62001c0030026))) (q (w 0x126c0018057004e 0x7c009861b000a 0x82001c001025a 0x40028003017e) (w 0xc09580008007 0x2001c2f90003 0x180c505ee 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h79 h80 h95 h109 h117 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1247,Z2257,Z3799⟩,⟨(R u80 Z387 80),Z1440,(R (R Z2616 u55 55) u59 59),Z3946⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z1730 98),Z3016,Z4052⟩,⟨(R (R Z966 u87 87) u115 115),Z2028,Z3539,(R Z4157 u115 115)⟩⟩,⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3860⟩,⟨Z460,(R (R Z1497 u95 95) u125 125),(R u117 Z2733 117),Z3987⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z1793 u103 103) u115 115),(R u63 (R u61 Z3137 61) 63),(R Z4075 u120 120)⟩,⟨(R u82 Z1011 82),(R u109 Z2102 109),Z3616,(R u82 Z1011 82)⟩⟩,⟨⟨Z184,(R (R Z1366 u31 31) u59 59),(R u109 Z2359 109),Z3902⟩,⟨(R u79 Z545 79),Z1530,(R (R Z2881 u55 55) u64 64),Z4014⟩,⟨(R u80 Z823 80),(R u98 Z1841 98),(R (R Z3227 u125 125) u128 128),Z4099⟩,⟨(R u18 Z1095 18),(R u98 Z2160 98),Z3683,(R u18 Z1095 18)⟩⟩,⟨⟨Z289,Z1407,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3924⟩,⟨(R Z590 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2961 u123 123) u125 125),(R Z4033 u87 87)⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z3399,Z4138⟩,⟨Z1184,Z2227,Z3760,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1265,Z2265,Z3823⟩,⟨(R u1 Z415 1),Z1447,Z2652,Z3954⟩,⟨Z671,(R u98 Z1737 98),(R (R Z3092 u59 59) u64 64),Z4058⟩,⟨(R u18 Z973 18),(R (R Z2060 u103 103) u120 120),Z3560,Z4165⟩⟩,⟨⟨(R u65 Z125 65),Z1311,Z2329,Z3866⟩,⟨Z512,Z1503,(R u119 (R u117 Z2742 117) 119),Z3995⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1813 34),(R u61 Z3183 61),Z4081⟩,⟨Z1025,Z2114,Z3620,Z1025⟩⟩,⟨⟨(R u1 Z199 1),(R Z1388 u95 95),(R u109 Z2364 109),Z3907⟩,⟨(R u79 Z550 79),Z1536,(R u61 Z2917 61),(R Z4018 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 (R u109 Z1886 109) 117),Z3323,Z4115⟩,⟨(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3703,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1421,Z2488,Z3929⟩,⟨Z615,(R u80 Z1649 80),Z2977,Z4037⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3458,(R Z4142 u115 115)⟩,⟨Z1189,Z2231,Z3764,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1274,Z2269,Z3830⟩,⟨(R u65 Z441 65),(R u61 Z1466 61),Z2671,Z3959⟩,⟨(R Z697 u16 16),Z1746,Z3112,Z4063⟩,⟨(R u18 Z985 18),Z2067,Z3575,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),Z2344,Z3875⟩,⟨Z522,Z1513,Z2767,Z4004⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1827 98),(R u61 Z3187 61),Z4087⟩,⟨(R u117 Z1058 117),(R u34 Z2125 34),Z3639,(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),Z2374,Z3915⟩,⟨(R u79 Z556 79),Z1545,(R u61 Z2929 61),(R Z4023 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z3333,(R Z4120 u120 120)⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),Z3719,(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1427,(R u34 (R u18 Z2557 18) 34),(R Z3934 u115 115)⟩,⟨(R u109 (R u79 Z648 79) 109),(R u34 (R u1 Z1668 1) 34),Z2994,Z4043⟩,⟨Z934,Z2011,Z3495,Z4148⟩,⟨Z1197,Z2240,Z3773,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1285,(R u109 Z2309 109),Z3848⟩,⟨(R u65 Z449 65),Z1481,(R u119 (R u117 Z2727 117) 119),Z3983⟩,⟨(R u80 (R u79 Z751 79) 80),(R u39 Z1764 39),(R (R Z3120 u123 123) u128 128),Z4068⟩,⟨(R u82 Z999 82),(R u109 Z2091 109),Z3602,(R u82 Z999 82)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1332 82),(R Z2354 u45 45),Z3898⟩,⟨Z541,Z1525,(R u117 Z2788 117),(R Z4010 u120 120)⟩,⟨(R u80 Z818 80),(R u98 Z1837 98),Z3223,(R Z4095 u120 120)⟩,⟨Z1076,(R u98 Z2148 98),Z3665,Z1076⟩⟩,⟨⟨(R u65 Z239 65),Z1400,Z2446,Z3920⟩,⟨Z574,Z1606,Z2948,(R (R Z4028 u87 87) u115 115)⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),Z3341,Z4133⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3745,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z377 u16 16),Z1433,(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨(R u109 Z654 109),(R u98 (R u65 Z1694 65) 98),Z3003,Z4048⟩,⟨Z938,(R u39 Z2019 39),Z3505,Z4152⟩,⟨(R (R Z1231 u87 87) u120 120),Z2252,Z3789,(R (R Z1231 u87 87) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1251,Z2258,Z3800⟩,⟨Z402,Z1441,(R (R Z2619 u55 55) u59 59),Z3947⟩,⟨(R u109 (R u79 Z660 79) 109),(R u98 Z1732 98),Z3017,Z4054⟩,⟨(R (R Z969 u87 87) u115 115),Z2031,Z3540,(R Z4162 u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1299 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3861⟩,⟨Z471,(R Z1498 u125 125),(R u117 Z2736 117),Z3988⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z1795 u103 103) u115 115),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4076⟩,⟨(R u82 Z1012 82),(R u109 Z2103 109),Z3617,(R u82 Z1012 82)⟩⟩,⟨⟨Z187,(R (R Z1367 u31 31) u59 59),(R u109 Z2361 109),Z3903⟩,⟨Z546,Z1533,(R (R Z2883 u55 55) u64 64),Z4015⟩,⟨(R u80 Z829 80),Z1850,(R Z3228 u125 125),Z4100⟩,⟨(R u82 Z1103 82),Z2170,Z3684,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,Z1411,(R u80 Z2474 80),Z3925⟩,⟨(R u80 Z598 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4034⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3439,Z4139⟩,⟨Z1185,Z2228,Z3761,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1267,Z2266,Z3826⟩,⟨(R u1 Z420 1),(R u61 Z1454 61),Z2653,(R Z3955 u115 115)⟩,⟨(R Z692 u16 16),(R u98 Z1739 98),(R (R Z3093 u59 59) u64 64),(R Z4059 u115 115)⟩,⟨(R u18 Z974 18),(R (R Z2061 u103 103) u120 120),Z3561,Z4166⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1316 82),Z2341,Z3871⟩,⟨Z516,Z1504,(R u117 Z2745 117),Z3996⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1814 34),(R u61 Z3184 61),Z4082⟩,⟨Z1037,Z2117,Z3632,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1389 u95 95) u123 123),(R u109 Z2365 109),Z3909⟩,⟨(R u79 Z551 79),Z1539,(R u61 Z2918 61),(R Z4019 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 (R u109 Z1898 109) 117),Z3325,Z4116⟩,⟨(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),Z3704,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1424,(R Z2513 u53 53),Z3931⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),Z2978,Z4039⟩,⟨Z917,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3488,(R Z4145 u120 120)⟩,⟨Z1190,Z2233,Z3765,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,Z2271,Z3831⟩,⟨(R u65 Z443 65),(R u61 Z1467 61),Z2673,Z3960⟩,⟨(R u80 Z698 80),(R u39 Z1751 39),Z3117,Z4064⟩,⟨(R u18 Z986 18),Z2068,Z3577,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),Z2345,Z3881⟩,⟨Z528,Z1514,Z2768,(R Z4005 u115 115)⟩,⟨(R u80 (R u79 Z813 79) 80),(R u98 Z1828 98),(R Z3203 u64 64),Z4090⟩,⟨(R u117 Z1059 117),(R u34 Z2128 34),Z3641,(R u117 Z1059 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,Z2375,Z3916⟩,⟨(R u79 Z557 79),Z1546,(R u61 Z2930 61),(R Z4025 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z3335,Z4121⟩,⟨(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),Z3721,(R u82 Z1121 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1428,(R u34 (R u18 Z2560 18) 34),(R Z3936 u120 120)⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1669 1) 34),Z2995,(R Z4044 u115 115)⟩,⟨Z935,(R u39 Z2013 39),Z3496,Z4149⟩,⟨Z1200,Z2241,Z3774,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1286,(R u109 Z2311 109),Z3849⟩,⟨(R u65 Z450 65),Z1490,(R u119 (R u117 Z2729 117) 119),Z3984⟩,⟨(R u80 (R u79 Z752 79) 80),(R u39 Z1765 39),(R (R Z3122 u123 123) u128 128),Z4070⟩,⟨(R u82 Z1000 82),Z2093,Z3613,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1341,(R u109 Z2356 109),Z3899⟩,⟨Z542,Z1527,(R u117 Z2789 117),Z4011⟩,⟨(R u80 Z819 80),(R u98 Z1838 98),(R (R Z3224 u125 125) u128 128),(R Z4096 u120 120)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3668,(R u18 Z1083 18)⟩⟩,⟨⟨Z249,Z1401,(R (R Z2456 u47 47) u64 64),Z3921⟩,⟨Z580,Z1617,Z2958,(R (R Z4030 u87 87) u120 120)⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z3359,Z4134⟩,⟨(R (R Z1154 u31 31) u55 55),Z2223,Z3756,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z378 u16 16),Z1436,(R u98 (R u82 Z2586 82) 98),(R Z3943 u87 87)⟩,⟨(R u79 Z656 79),(R u98 (R u65 Z1695 65) 98),Z3004,Z4049⟩,⟨Z940,(R u39 Z2020 39),Z3506,(R (R Z4154 u115 115) u120 120)⟩,⟨Z1235,Z2253,Z3791,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1260,Z2259,Z3813⟩,⟨Z406,Z1444,(R (R Z2620 u55 55) u59 59),Z3950⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),Z3071,Z4056⟩,⟨Z970,Z2052,Z3542,(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1303 18),(R (R u109 Z2327 109) u125 125),Z3863⟩,⟨Z478,(R (R Z1499 u95 95) u125 125),(R u119 (R u117 Z2738 117) 119),Z3989⟩,⟨(R u80 (R u79 Z806 79) 80),Z1799,Z3177,Z4077⟩,⟨Z1021,Z2106,Z3618,Z1021⟩⟩,⟨⟨Z194,Z1369,(R u109 Z2362 109),Z3904⟩,⟨Z547,Z1534,(R (R Z2884 u55 55) u64 64),Z4016⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3317,Z4101⟩,⟨(R u82 Z1107 82),Z2179,Z3686,(R u82 Z1107 82)⟩⟩,⟨⟨Z303,Z1412,(R u80 Z2476 80),Z3926⟩,⟨(R u80 Z603 80),(R u80 Z1644 80),Z2965,Z4035⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z3446,Z4140⟩,⟨Z1186,Z2229,Z3762,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,Z2267,Z3828⟩,⟨(R u1 Z421 1),(R u61 Z1456 61),Z2654,(R Z3957 u120 120)⟩,⟨(R Z694 u16 16),(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),(R Z4061 u120 120)⟩,⟨(R u18 Z981 18),(R (R Z2062 u103 103) u120 120),Z3566,Z4167⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1319 82),Z2342,Z3872⟩,⟨Z520,Z1510,(R (R u117 Z2751 117) u125 125),Z3999⟩,⟨(R u80 (R u79 Z810 79) 80),(R u34 Z1815 34),(R u61 Z3185 61),Z4085⟩,⟨(R Z1048 u53 53),(R u34 Z2119 34),Z3635,(R Z1048 u53 53)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),Z2367,(R Z3912 u115 115)⟩,⟨Z554,Z1541,(R u61 Z2919 61),(R Z4020 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3327,Z4117⟩,⟨(R u82 Z1115 82),(R (R Z2196 u47 47) u59 59),Z3706,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1425,(R Z2538 u115 115),Z3932⟩,⟨(R (R Z644 u15 15) u45 45),(R u34 (R u1 Z1663 1) 34),Z2990,Z4041⟩,⟨Z922,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3491,(R Z4146 u120 120)⟩,⟨Z1191,Z2235,Z3769,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1280,Z2275,Z3832⟩,⟨(R u65 Z446 65),Z1478,Z2693,(R Z3981 u87 87)⟩,⟨(R u80 Z700 80),(R u39 Z1752 39),(R (R Z3118 u123 123) u128 128),Z4065⟩,⟨(R u82 Z997 82),Z2080,Z3578,(R u82 Z997 82)⟩⟩,⟨⟨Z139,(R u82 Z1328 82),Z2348,Z3895⟩,⟨Z532,Z1515,(R Z2778 u53 53),(R Z4006 u115 115)⟩,⟨(R u80 Z814 80),(R u98 Z1829 98),Z3220,(R Z4091 u115 115)⟩,⟨(R u117 Z1069 117),(R u34 Z2137 34),Z3642,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1395,Z2381,Z3917⟩,⟨Z558,Z1547,Z2932,(R Z4026 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1917 34),Z3337,Z4122⟩,⟨Z1135,(R Z2220 u123 123),Z3722,Z1135⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1429,(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),Z2997,(R Z4046 u120 120)⟩,⟨Z936,(R u39 Z2014 39),Z3498,Z4150⟩,⟨Z1202,Z2242,Z3784,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),(R u109 Z2320 109),Z3854⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),(R u119 (R u117 Z2730 117) 119),Z3985⟩,⟨(R u80 (R u79 Z755 79) 80),Z1770,(R u63 (R u61 Z3125 61) 63),Z4072⟩,⟨(R u82 Z1007 82),(R u109 Z2096 109),Z3614,(R u82 Z1007 82)⟩⟩,⟨⟨Z176,(R (R Z1363 u31 31) u59 59),(R u109 Z2357 109),(R Z3900 u87 87)⟩,⟨(R u79 Z543 79),Z1528,(R Z2805 u120 120),Z4012⟩,⟨(R u80 Z821 80),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),Z4097⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3670,(R u18 Z1089 18)⟩⟩,⟨⟨Z261,Z1404,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3922 u87 87)⟩,⟨Z585,(R (R Z1628 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3395,(R Z4135 u115 115)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2224,Z3758,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z379 u16 16),Z1438,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨(R u109 (R u79 Z657 79) 109),(R u34 Z1723 34),Z3013,Z4050⟩,⟨Z951,(R u39 Z2021 39),Z3517,(R Z4155 u115 115)⟩,⟨Z1236,Z2254,Z3792,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1262,Z2261,Z3817⟩,⟨(R u1 Z414 1),Z1446,Z2647,Z3952⟩,⟨(R u109 Z664 109),(R u98 Z1736 98),Z3091,Z4057⟩,⟨(R u18 Z972 18),Z2055,Z3543,(R Z4164 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1306 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3864⟩,⟨(R Z510 u66 66),Z1500,(R u119 (R u117 Z2739 117) 119),Z3992⟩,⟨(R u80 (R u79 Z807 79) 80),(R u34 Z1803 34),(R u61 Z3182 61),Z4078⟩,⟨Z1023,(R u109 Z2109 109),Z3619,Z1023⟩⟩,⟨⟨(R u1 Z195 1),Z1370,(R u109 Z2363 109),Z3905⟩,⟨Z548,Z1535,Z2912,(R Z4017 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1877 u45 45) u53 53),Z3318,Z4102⟩,⟨(R u82 Z1108 82),(R (R Z2191 u47 47) u59 59),Z3688,(R u82 Z1108 82)⟩⟩,⟨⟨(R u39 Z304 39),Z1413,(R (R Z2482 u111 111) u128 128),Z3927⟩,⟨(R u80 Z610 80),(R u80 Z1646 80),Z2969,Z4036⟩,⟨(R u82 Z914 82),Z1955,Z3452,(R Z4141 u115 115)⟩,⟨Z1187,Z2230,Z3763,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1273,Z2268,Z3829⟩,⟨(R u65 Z440 65),(R u61 Z1465 61),Z2665,Z3958⟩,⟨(R Z695 u16 16),(R u98 (R Z1745 u66 66) 98),(R (R Z3096 u59 59) u64 64),Z4062⟩,⟨(R u18 Z983 18),Z2064,Z3572,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1322 82),Z2343,Z3874⟩,⟨Z521,Z1512,Z2753,Z4000⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1826 98),(R u61 Z3186 61),Z4086⟩,⟨Z1057,(R u34 Z2122 34),Z3637,Z1057⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1392 u95 95) u123 123),Z2369,(R Z3914 u120 120)⟩,⟨(R u79 Z555 79),Z1542,Z2922,(R Z4021 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z3328,(R Z4118 u115 115)⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),Z3716,(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1426,(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1666 1) 34),Z2992,Z4042⟩,⟨Z926,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3493,Z4147⟩,⟨Z1192,Z2236,Z3771,Z1192⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1282,(R u109 Z2307 109),Z3847⟩,⟨(R u65 Z447 65),Z1479,(R (R Z2696 u115 115) u120 120),(R Z3982 u87 87)⟩,⟨(R u80 Z713 80),(R u39 Z1763 39),(R (R Z3119 u123 123) u128 128),Z4066⟩,⟨(R u82 Z998 82),(R Z2089 u45 45),Z3579,(R u82 Z998 82)⟩⟩,⟨⟨Z141,(R u82 Z1329 82),Z2349,Z3896⟩,⟨(R u79 Z539 79),Z1516,(R u117 Z2787 117),(R Z4009 u120 120)⟩,⟨(R u80 Z816 80),(R u98 Z1836 98),Z3222,(R Z4092 u115 115)⟩,⟨(R Z1070 u87 87),(R u98 Z2145 98),Z3661,(R Z1070 u87 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1397,Z2435,Z3918⟩,⟨Z565,Z1552,Z2946,(R Z4027 u87 87)⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z3339,Z4123⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3724,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1430,(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1692 65) 98),Z2998,Z4047⟩,⟨Z937,(R u39 Z2016 39),Z3501,Z4151⟩,⟨Z1222,Z2250,Z3787,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1296 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3858⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),(R u117 Z2732 117),Z3986⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1781,(R u63 (R u61 Z3128 61) 63),(R Z4073 u115 115)⟩,⟨(R u82 Z1009 82),(R u109 Z2097 109),Z3615,(R u82 Z1009 82)⟩⟩,⟨⟨Z177,(R (R Z1364 u31 31) u59 59),(R u109 Z2358 109),Z3901⟩,⟨(R u79 Z544 79),Z1529,(R (R Z2880 u55 55) u64 64),Z4013⟩,⟨(R u80 Z822 80),(R u98 Z1840 98),(R (R Z3226 u125 125) u128 128),Z4098⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3680,(R u18 Z1094 18)⟩⟩,⟨⟨Z262,Z1406,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3923⟩,⟨(R Z588 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2960 u123 123) u125 125),(R Z4032 u87 87)⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3397,(R Z4137 u120 120)⟩,⟨Z1182,Z2226,Z3759,Z1182⟩⟩,⟨⟨(R u80 Z384 80),Z1439,(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨(R u79 Z658 79),(R u34 (R Z1729 u2 2) 34),Z3015,Z4051⟩,⟨(R (R Z965 u87 87) u115 115),Z2025,Z3536,(R Z4156 u115 115)⟩,⟨Z1238,Z2255,Z3793,Z1238⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
