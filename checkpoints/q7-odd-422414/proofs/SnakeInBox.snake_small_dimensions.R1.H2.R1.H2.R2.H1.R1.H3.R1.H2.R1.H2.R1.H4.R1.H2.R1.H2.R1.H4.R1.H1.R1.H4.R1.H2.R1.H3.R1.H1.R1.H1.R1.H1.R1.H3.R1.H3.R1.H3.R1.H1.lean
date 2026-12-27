import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2441590 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106390194929471083827036192) (lf 141838208024582) (lf 141838208024582)) (node (lf 100616656707719) (lf 139104597278908) (lf 100616656707719) (lf 100616656707719)) (node (lf 139100906021037) (lf 1179664) (lf 139100906021037) (lf 139100906021037)) (lf 1540282755513507910)) (node (node (lf 1187983) (lf 199018853187658) (lf 1187983) (lf 1187983)) (node (lf 96768433111182) (lf 3522871) (lf 96768433111182) (lf 96768433111182)) (node (lf 15638012103) (lf 136351656640566) (lf 15638012103) (lf 15638012103)) (lf 136903762043081)) (node (node (lf 14429659271) (lf 1666395090623021106) (lf 14429659271) (lf 14429659271)) (node (lf 7852204085) (lf 3440987) (lf 7852204085) (lf 7852204085)) (node (lf 1504253957957566534) (lf 136354475212896) (lf 1504253957957566534) (lf 1504253957957566534)) (lf 1810525)) (node (node (lf 12550627467) (lf 139104933028021) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297241) (lf 3309941) (lf 136901614297241) (lf 136901614297241)) (lf 133605092909203) (lf 139103053717661))) (node (node (node (lf 9799024774) (lf 15101264080) (lf 9799024774) (lf 9799024774)) (node (lf 1400875) (lf 1056893) (lf 1400875) (lf 1400875)) (node (lf 4228341815) (lf 1245208) (lf 4228341815) (lf 4228341815)) (lf 1777753)) (node (node (lf 936845489248256140) (lf 1024109) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 3293509) (lf 1466419) (lf 1466419)) (node (lf 15638012041) (lf 1785946) (lf 15638012041) (lf 15638012041)) (lf 123709622395033)) (node (node (lf 1761415) (lf 16309174450) (lf 1761415) (lf 1761415)) (node (lf 12685090997) (lf 3318163) (lf 12685090997) (lf 12685090997)) (lf 794705) (lf 68725718605853)) (node (node (lf 1261710) (lf 13872528070710125199416) (lf 1261710) (lf 1261710)) (node (lf 32439015923739) (lf 3375485) (lf 32439015923739) (lf 32439015923739)) (lf 1089990970819895442) (lf 9298167940976811344028))) (node (node (node (lf 900812294652502150) (lf 1908841) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550774955) (lf 1056865) (lf 12550774955) (lf 12550774955)) (node (lf 1745101) (lf 136349643374616) (lf 1745101) (lf 1745101)) (lf 66526426865689)) (node (node (lf 1728659) (lf 15906472108) (lf 1728659) (lf 1728659)) (node (lf 133603213615283) (lf 3457359) (lf 133603213615283) (lf 133603213615283)) (node (lf 614411) (lf 2064508) (lf 614411) (lf 614411)) (lf 12765570287955625000986)) (node (node (lf 1269787) (lf 68727329415221) (lf 1269787) (lf 1269787)) (node (lf 12416639155) (lf 3457383) (lf 12416639155) (lf 12416639155)) (lf 123709085556881) (lf 139103322218715)) (node (node (lf 53328528744465) (lf 136905574121656) (lf 53328528744465) (lf 53328528744465)) (node (lf 103366643826858) (lf 3383707) (lf 103366643826858) (lf 103366643826858)) (lf 14832804051) (lf 794719))) (node (node (node (lf 1171471) (lf 136904835670185) (lf 1171471) (lf 1171471)) (node (lf 12684992683) (lf 3547567) (lf 12684992683) (lf 12684992683)) (node (lf 712775) (lf 123155772080156) (lf 712775) (lf 712775)) (lf 136903762043093)) (node (node (lf 1253523) (lf 1657395038864932912) (lf 1253523) (lf 1253523)) (node (lf 133603213598867) (lf 3473751) (lf 133603213598867) (lf 133603213598867)) (node (lf 15906480331) (lf 138552827412566) (lf 15906480331) (lf 15906480331)) (lf 120960977617050)) (node (node (lf 14698127515) (lf 136905641320629) (lf 14698127515) (lf 14698127515)) (node (lf 66524279119897) (lf 3457393) (lf 66524279119897) (lf 66524279119897)) (lf 63227757764691) (lf 123709890928797)) (node (node (lf 12081004712) (lf 14020102025498824900668) (lf 12081004712) (lf 12081004712)) (node (lf 1548349) (lf 3506559) (lf 1548349) (lf 1548349)) (lf 16443482325) (lf 1843297)))) (node (node (node (node (lf 1138823) (lf 123709823844560) (lf 1138823) (lf 1138823)) (node (lf 11879653513) (lf 139104060407996) (lf 11879653513) (lf 11879653513)) (node (lf 139100906021021) (lf 123154966773776) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755446358086)) (node (node (lf 1171595) (lf 199018853187626) (lf 1171595) (lf 1171595)) (node (lf 3288670225) (lf 3522875) (lf 3288670225) (lf 3288670225)) (node (lf 14564335817) (lf 1523770) (lf 14564335817) (lf 14564335817)) (lf 136904298930389)) (node (node (lf 1499283) (lf 16376553682) (lf 1499283) (lf 1499283)) (node (lf 12416622771) (lf 3473755) (lf 12416622771) (lf 12416622771)) (node (lf 1504253957957566478) (lf 138553498501216) (lf 1504253957957566478) (lf 1504253957957566478)) (lf 68725987057755)) (node (node (lf 14698111115) (lf 1117027414004367540) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 3375481) (lf 833265998702641304) (lf 833265998702641304)) (lf 133605361344659) (lf 139103053652125))) (node (node (node (lf 1171591) (lf 942179) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 8658067553) (lf 3959791659) (lf 3959791659)) (node (lf 178126521466952) (lf 117657945423896) (lf 178126521466952) (lf 178126521466952)) (lf 66526963769431)) (node (node (lf 3422773267) (lf 893005) (lf 3422773267) (lf 3422773267)) (node (lf 63225878470707) (lf 3359055) (lf 63225878470707) (lf 63225878470707)) (node (lf 1663051) (lf 1835104) (lf 1663051) (lf 1663051)) (lf 136904298930329)) (node (node (lf 1761463) (lf 2007157) (lf 1761463) (lf 1761463)) (node (lf 16443220149) (lf 3375457) (lf 16443220149) (lf 16443220149)) (lf 663569) (lf 68725987057693)) (node (node (lf 18143888220177) (lf 13872528070709319761976) (lf 18143888220177) (lf 18143888220177)) (node (lf 11584834534455804051482) (lf 3391869) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7852433491) (lf 9298167940976811278492))) (node (node (node (lf 2885902347) (lf 991337) (lf 2885902347) (lf 2885902347)) (node (lf 11611234443) (lf 3162371) (lf 11611234443) (lf 11611234443)) (node (lf 14228750536) (lf 138548666662936) (lf 14228750536) (lf 14228750536)) (lf 66526963769369)) (node (node (lf 12013756563) (lf 8657936489) (lf 12013756563) (lf 12013756563)) (node (lf 102816619585683) (lf 3490127) (lf 102816619585683) (lf 102816619585683)) (node (lf 13691871370) (lf 119861129461846) (lf 13691871370) (lf 13691871370)) (lf 12765570287955624935450)) (node (node (lf 50031738724379) (lf 13724936101522781667380) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639143) (lf 3391851) (lf 12416639143) (lf 12416639143)) (lf 123709085524113) (lf 123709890977949)) (node (node (lf 160532187676712) (lf 136905573990584) (lf 160532187676712) (lf 160532187676712)) (node (lf 103366643826842) (lf 3408255) (lf 103366643826842) (lf 103366643826842)) (lf 16443416787) (lf 6376087639))) (node (node (node (lf 1140973575) (lf 15638003880) (lf 1140973575) (lf 1140973575)) (node (lf 15906349229) (lf 3383707) (lf 15906349229) (lf 15906349229)) (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 123709622509769)) (node (node (lf 1253511) (lf 1990771) (lf 1253511) (lf 1253511)) (node (lf 837769598330101906) (lf 3490135) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14832771277) (lf 123159932829786) (lf 14832771277) (lf 14832771277)) (lf 120960977551514)) (node (node (lf 102814874558603) (lf 139104664576213) (lf 102814874558603) (lf 102814874558603)) (node (lf 66524279021593) (lf 3482023) (lf 66524279021593) (lf 66524279021593)) (lf 63228026216531) (lf 139103322218701)) (node (node (lf 3691323431) (lf 14020102025498287898684) (lf 3691323431) (lf 3691323431)) (node (lf 33539064438813) (lf 3539327) (lf 33539064438813) (lf 33539064438813)) (lf 1761367) (lf 106390194929471084095537232)))) (node (node (node (node (lf 1204359) (lf 15101296856) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 778303) (lf 15637881001) (lf 15637881001)) (node (lf 851282596235411612) (lf 85772107743256) (lf 851282596235411612) (lf 851282596235411612)) (lf 14564384979)) (node (node (lf 1171591) (lf 199018852991018) (lf 1171591) (lf 1171591)) (node (lf 11879686289) (lf 3547567) (lf 11879686289) (lf 11879686289)) (node (lf 15638077641) (lf 123157785346106) (lf 15638077641) (lf 15638077641)) (lf 123709622493337)) (node (node (lf 1761427) (lf 16376553650) (lf 1761427) (lf 1761427)) (node (lf 12685058227) (lf 3490139) (lf 12685058227) (lf 12685058227)) (lf 1504253957957533710) (lf 53332555816989)) (node (node (lf 14698373275) (lf 1135043461982617780) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 3449251) (lf 1531963) (lf 1531963)) (lf 981902380739747986) (lf 9298167940976811344076))) (node (node (node (lf 1368199) (lf 196819561496646) (lf 1368199) (lf 1368199)) (node (lf 3959775243) (lf 1056889) (lf 3959775243) (lf 3959775243)) (node (lf 1679561) (lf 119856968712216) (lf 1679561) (lf 1679561)) (lf 53332287348761)) (node (node (lf 1269907) (lf 892973) (lf 1269907) (lf 1269907)) (node (lf 102816619602099) (lf 3408207) (lf 102816619602099) (lf 102816619602099)) (node (lf 630859) (lf 1982578) (lf 630859) (lf 630859)) (lf 1794139)) (node (node (lf 963870386017157254) (lf 66528306159669) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 1499191) (lf 3514795) (lf 1499191) (lf 1499191)) (lf 6510223437) (lf 123709890978005)) (node (node (lf 53328528777241) (lf 136905641107641) (lf 53328528777241) (lf 53328528777241)) (node (lf 11584834534455803985946) (lf 3416479) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 7852499029) (lf 9298154428528259072156))) (node (node (node (lf 10403029131) (lf 860233) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 3293443) (lf 12550758539) (lf 12550758539)) (node (lf 1630279) (lf 1277980) (lf 1630279) (lf 1630279)) (lf 66526426767385)) (node (node (lf 14161240211) (lf 8657936465) (lf 14161240211) (lf 14161240211)) (node (lf 133603213631667) (lf 3408215) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432139) (lf 123159664394326) (lf 14027432139) (lf 14027432139)) (lf 12765570287405265141786)) (node (node (lf 10537361547) (lf 139104933028083) (lf 10537361547) (lf 10537361547)) (node (lf 101167352135846) (lf 3457387) (lf 101167352135846) (lf 101167352135846)) (lf 114912656949392) (lf 139103053766813)) (node (node (lf 1482921) (lf 136904768684216) (lf 1482921) (lf 1482921)) (node (lf 103366643761306) (lf 3441023) (lf 103366643761306) (lf 103366643761306)) (lf 14832836821) (lf 778331))) (node (node (node (lf 9731956875) (lf 7315677259) (lf 9731956875) (lf 9731956875)) (node (lf 15906218125) (lf 3309861) (lf 15906218125) (lf 15906218125)) (node (lf 13423403142) (lf 1490998) (lf 13423403142) (lf 13423403142)) (lf 136904298930391)) (node (node (lf 1499289) (lf 1666395641519816786) (lf 1499289) (lf 1499289)) (node (lf 1089971177462849682) (lf 3359067) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15906513101) (lf 136354072559706) (lf 15906513101) (lf 15906513101)) (lf 990912328639266970)) (node (node (lf 12550627475) (lf 139104664576181) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297269) (lf 3391859) (lf 136901614297269) (lf 136901614297269)) (lf 63227757748243) (lf 123709890863261)) (node (node (lf 12282306727) (lf 139104597410012) (lf 12282306727) (lf 12282306727)) (node (lf 68723570860061) (lf 83572547584016) (lf 68723570860061) (lf 68723570860061)) (lf 12617996333166656897094) (lf 106390194929471084095537184)))) (node (node (node (node (lf 1204363) (lf 15101296848) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 210015311609918) (lf 15637749897) (lf 15637749897)) (node (lf 1135011022027194524) (lf 100065759117336) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 118761685926086)) (node (node (lf 936828446616682632) (lf 199018181902378) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11879653521) (lf 3178821) (lf 11879653521) (lf 11879653521)) (node (lf 15638143177) (lf 1753174) (lf 15638143177) (lf 15638143177)) (lf 136904298930377)) (node (node (lf 1499271) (lf 134156727763122) (lf 1499271) (lf 1499271)) (node (lf 16443154611) (lf 3539291) (lf 16443154611) (lf 16443154611)) (lf 1712209) (lf 51133398229021)) (node (node (lf 846763051944411276) (lf 13872528070710125199448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33539064422427) (lf 3187075) (lf 33539064422427) (lf 33539064422427)) (lf 1089988771796639890) (lf 8265136760400524181660))) (node (node (node (lf 1630343) (lf 196819561496614) (lf 1630343) (lf 1630343)) (node (lf 1342104577746755594) (lf 8658034785) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1745097) (lf 123155503644696) (lf 1745097) (lf 1745097)) (lf 66526426882073)) (node (node (lf 1466515) (lf 8389500973) (lf 1466515) (lf 1466515)) (node (lf 133602945179827) (lf 3440975) (lf 133602945179827) (lf 133602945179827)) (node (lf 745547) (lf 2031736) (lf 745547) (lf 745547)) (lf 12765570287955625001034)) (node (node (lf 12416393365) (lf 68727329415253) (lf 12416393365) (lf 12416393365)) (node (lf 1396149973103861810) (lf 3424615) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 6510223433) (lf 123709890977997)) (node (node (lf 53328528777233) (lf 136905574121688) (lf 53328528777233) (lf 53328528777233)) (node (lf 102816351084699) (lf 3359103) (lf 102816351084699) (lf 102816351084699)) (lf 14564368595) (lf 6510338139))) (node (node (node (lf 112709673787531) (lf 8121032745) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315234859) (lf 3482023) (lf 7315234859) (lf 7315234859)) (node (lf 598087) (lf 119857237147676) (lf 598087) (lf 598087)) (lf 123709622509781)) (node (node (lf 14161436819) (lf 1657395038865129552) (lf 14161436819) (lf 14161436819)) (node (lf 133602945163411) (lf 3424599) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832738507) (lf 136353804124246) (lf 14832738507) (lf 14832738507)) (lf 120960977617098)) (node (node (lf 12550643867) (lf 136905641320661) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136281) (lf 3375473) (lf 66524279136281) (lf 66524279136281)) (lf 1728595) (lf 139103322218709)) (node (node (lf 1482925) (lf 2072701) (lf 1482925) (lf 1482925)) (node (lf 102816283967642) (lf 3473791) (lf 102816283967642) (lf 102816283967642)) (lf 16443449557) (lf 778327))) (node (node (node (lf 9731956871) (lf 7315480619) (lf 9731956871) (lf 9731956871)) (node (lf 1400975) (lf 3309867) (lf 1400975) (lf 1400975)) (node (lf 14027399367) (lf 117659958689846) (lf 14027399367) (lf 14027399367)) (lf 123709622509721)) (node (node (lf 1761433) (lf 1666395641519816754) (lf 1761433) (lf 1761433)) (node (lf 1089973376486105234) (lf 3391835) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 15906611405) (lf 138553095848026) (lf 15906611405) (lf 15906611405)) (lf 120410617757850)) (node (node (lf 14698111123) (lf 139104933028053) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297257) (lf 3424627) (lf 136901614297257) (lf 136901614297257)) (lf 133605361377491) (lf 139103322218653)) (node (node (lf 11342766215) (lf 139104597409980) (lf 11342766215) (lf 11342766215)) (node (lf 139100906021045) (lf 85771570872336) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755513507922) (lf 106390194929471084095471648)))))
set_option maxRecDepth 65536 in
private def p2441590 : Prog := (q (q (q (q (q (q (q (q (w 0xd160a481f10281 0x99a1a3c1230225 0xbbc14343498426 0xbc4165429b8536) (w 0xd3617882ee8697 0x8041a7c2870596 0xaa4164829c86a3 0xb42039c10b00e6)) (q (w 0xd34171429d852e 0xd1a168c349050e 0xbc416b4347826a 0xbe4143434985de) (w 0xd3605c800885f3 0xd1a1a9c0c30175 0x6e4102820702de 0xb6c15843558376))) (q (q (w 0xace16682b28563 0xba415ec2f10579 0xbd617a828686af 0xd660ed81d70225) (w 0xabc15bc2e5056d 0xbaa1aec18106b7 0x8c03442eb85da 0xd8612a827286bf)) (q (w 0xd8e030805d0011 0xaaa1b2c2550489 0xafa155c2cb05e2 0xa3419742bf85da) (w 0xa34148834085e3 0xca40ad832c86cf 0xa5e14b82d886d3 0xc641a181c90675)))) (q (q (q (w 0xb7e17282de85b3 0x6e40df81370265 0x1240228008826f 0xa4e1738292837f) (w 0x6e216ec2ed05b9 0xa6415141b980ca 0xa8e109826a8533 0xb4a16ac2db05a9)) (q (w 0x8a413d42d385da 0xb9e0fb832685b7 0x81a06bc0d7065d 0xb9416742ed868e) (w 0xb960e78112859f 0x44a1a3c0fd0629 0x44a1b5c1970336 0x734172436d834e))) (q (q (w 0xb96031835e839b 0x92c137436f837e 0x7d419443718422 0x30c071436f86de) (w 0x9cc042821a8187 0xdbc17340e384de 0x414982a685cf 0x7403442938216)) (q (w 0x82409d8204854f 0x81c09182048277 0xdbe0bb827c8247 0x7a60f4811103d5) (w 0x9ca0f5c1790485 0x922042c26f010a 0x5441034373816a 0x7f61a781fc86eb))))) (q (q (q (q (w 0x6bc1bbc2bf05e5 0x3a41204379850e 0xaac0fd40e9844e 0x882155c1490286) (w 0x68c1b6437b8452 0xdf605a824486db 0xa1a1bfc05900d1 0xd2c0fd42f385e6)) (q (w 0xb3415d42ef85de 0xd2e14c82fa8577 0xbec150c2a50541 0x61a152c287019e) (w 0x4740c3400f801e 0x37c13a400f801e 0x80e0ce8202823b 0x8321a4c349050d))) (q (q (w 0x95413e43818426 0xe160c482088707 0x42a1c3c1c10409 0x31c132410b8552) (w 0xa1a132c2430492 0xb3416242a985de 0x3ac1a58286858b 0xbbe0eb827c859b)) (q (w 0xd2e14383770361 0x5921bbc1190281 0x4ec08943898062 0xaae14882aa8717) (w 0xa1a000c2950001 0xbdc143429585f6 0x61648000850f 0xaaa085c2c90215)))) (q (q (q (w 0x4bc1bb42ab83e2 0xbde15f82ac8593 0x91217dc0d106a5 0xdde1218165006e) (w 0xe3614d82e30545 0xde21c7c2bf05e5 0x2c0264379825e 0xd2411c439180d2)) (q (w 0x7ae0b881ea8473 0xe4e12281730491 0xa041cac09b0461 0x6ca177c2ef072f) (w 0x724029827b06ae 0xd2411b435781fa 0xdd60ee83748693 0x6da11cc2290471))) (q (q (w 0x73c101815f026a 0x8f416f82ae839f 0x6c08d81448407 0x8f617b81ae8037) (w 0x5f411082d50571 0x56c09781190416 0xbde03281ba8573 0x98a1cbc39704f9)) (q (w 0x32e13e82830196 0x44a131c1490551 0xdba141c1e103c6 0x5fa065c0cb02ea) (w 0xc40b4417f82b6 0x30412942a9830e 0x912060c26704d6 0x4640c0425384ba)))))) (q (q (q (q (q (w 0x3d406280bc84bb 0x2a4067426781ee 0x9ae1a680f6819f 0xd60dd803502cd) (w 0x7fa099c1330375 0x5240ff434f869e 0x6840cc811286df 0xd601a81b68333)) (q (w 0xe6613080dd04e1 0xd21cdc1d10409 0xd6410242ed85da 0xe7e04d8280873b) (w 0x6de09f8139036d 0xe0c13f810303cd 0x97c07143a184aa 0x43c0f3425f821e))) (q (q (w 0x85c03d820e8747 0x83e05c80f680f7 0x89a085c10b05c1 0x4f41ca408d811a) (w 0x81a10bc28104fa 0x44a170c1a706b2 0xb84104417982f2 0x4bc11e82c885c3)) (q (w 0xe560e88206847b 0x3d21d2c0530361 0x3f413d43a7812a 0x7740ec81128753) (w 0x3d406280f68757 0xebe0b78164875b 0xe221d8c05700d1 0x42c060416f82de)))) (q (q (q (w 0x2c412c82448183 0x3d401980f08163 0x2e00580088067 0xbc004410b805e) (w 0x90c06380ba84b3 0x57c12443898492 0x90c06382488767 0x2ec12443b582be)) (q (w 0x99a1dac15f076a 0x4fc0f343b7812a 0x9ba0f3c28104fe 0x95412143b98312) (w 0x1640ea81ba8777 0x11c02180088377 0xdf612a837c83ab 0xa7a1dec289046d))) (q (q (w 0x3da000c08f0002 0x254004408f80ca 0xa7e01d8008812b 0x2a134c21304d1) (w 0x464193400b8046 0xf060b88164877f 0xa0413f813f0461 0x8c601c829e827f)) (q (w 0x3da13fc39f04f9 0x71418d439f813e 0xd8c192431b8386 0x426084831c864b) (w 0x4bc0a043c38646 0x50e0978142878b 0xd8a1e3c04b0785 0x11400580690092))))) (q (q (q (q (w 0xcfa1e3c3c70793 0xc5e18d83170396 0x7b218dc061074d 0x3ca1d3c2050276) (w 0x42e18d80690216 0xe7a078c0ff01e1 0x17403440ff80ba 0xe7e00580688637)) (q (w 0xe1419543cb80ae 0x5041a28181028e 0xb0c16082b1056e 0xd7416442c18366) (w 0x8141038189028e 0xa140e081c50656 0x46416082c38232 0x1941948285025e))) (q (q (w 0xc5402883c9064e 0xc6c160c39f0796 0xcb40ad823c8637 0x8f614283270652) (w 0x3fe18d80ff0581 0x1c18dc031026d 0x43408781ec868b 0xb0401780fe83db)) (q (w 0xb0618b82d881ff 0x282091c1ed0245 0x29c03f801f803e 0x5440a9811280ff) (w 0x5f41ad8140814f 0xb6609781b282fb 0xc5e14482290691 0xc1e190818f060d)))) (q (q (q (w 0xd260c5818f061d 0xd24188818d0681 0xcd40c9830a8623 0x95c10c838a8617) (w 0xcbc1958273023a 0x2fc193818f031a 0x62406a80430096 0x63c19740bf80ea)) (q (w 0x2fc1e380df064e 0x59412440bf80fa 0x1a40688063047a 0x43c1e380090016) (w 0x24c05080a502aa 0x10c00580470012 0x8140e080d3028e 0x37403c82090276))) (q (q (w 0x63c0c6832f0656 0x24e0c483c7064e 0x4ec102812502f1 0x28613982750412) (w 0x63c0c6832f0656 0x2fc049804b064e 0x42407281890612 0xc4418583368127)) (q (w 0x61c090800e817f 0x39401e83c281a7 0x74c1aa40938126 0x4860c2816e823b) (w 0x5fa09dc28905b5 0x7d4164415583e6 0x5e6148836e82df 0xb420bfc05f0689))))))) (q (q (q (q (q (q (w 0xa441314185851a 0x5f60fb817c83a7 0xeda0bcc1f102f1 0x7c40e94007800e) (w 0x7c60fa837883a7 0xd5a0f9c1f70571 0xb0c0d94219825e 0x18c18a8329025e)) (q (w 0x1a4142805100aa 0x4640c082b5057e 0x10c193800b0012 0x24c14280470096) (w 0x11c00440938212 0x8f6031805f0213 0x1a2131c06d0629 0xc0a142c02300aa))) (q (q (w 0x4bc0da42b58296 0x89e09782268573 0x1ca094c1290021 0x2b403c40db81b6) (w 0xb0e183831e815b 0x9c2019c0910065 0x1b417e42c984aa 0xa3c1a8406f80de)) (q (w 0x24c1448286851f 0xb3604982cc85a3 0x8e2050c1ab0141 0x42a0d5c2890296) (w 0x84034410b80ae 0xb6e02a82a68473 0x76610281d9014d 0xbf6124839302c9)))) (q (q (q (w 0x6ce13d821f0365 0xe9210fc0a70411 0x31c140427b838a 0x69405340c7818a) (w 0xa020d2c205040e 0xa34134430384aa 0x24c0e2834e84d3 0x8240ee836c838b)) (q (w 0xdc05d41dd840e 0x84610883b8860f 0xa0a185c20b0481 0xd841648303024e) (w 0x86c09382728593 0x94a093c39904c2 0xdb40ec40af815e 0x8120ecc37503ba))) (q (q (w 0x81e103815106da 0x3cc07b8099020d 0x35e06b83088133 0xb32079c25506ed) (w 0xdc1a941078156 0x6f210dc243048a 0x56414941bd8382 0xc1403882fe82b3)) (q (w 0x63419c406f80de 0x5b406042538626 0x5b60a483508183 0xb8c0a6814f0181) (w 0xa6c14781fd030a 0x21c09440c18426 0x3ae04980ea810f 0xf12076c09301d9))))) (q (q (q (q (w 0x7bc13d412983ea 0x53e0eb82ee829b 0x53a0f7c1f505b1 0x7dc12e414f84b6) (w 0x5c4088813283eb 0x22099c13702ce 0x2cc00441f785b6 0x7f602981ee8167)) (q (w 0x1a2038c0710601 0x96e021800b06c6 0x96e12d80930645 0x42a12ec06106bd) (w 0x1c4184410b8206 0xf4036830880e3 0x5b202ac055062a 0x7e4025803d017e))) (q (q (w 0xb4004406d84b6 0x7e61af81d4805b 0xb212dc2b90651 0xb603681f900aa) (w 0x89a02ac15b0615 0x5740ac406d8416 0x9fc082828082b3 0x7520aec25503a2)) (q (w 0x484132427b85ca 0x9220cbc19d032e 0xc6a05bc0b702c2 0x32a132c00900be) (w 0x32e0ce836b027a 0x9cc04280c30489 0x4f606b831c8187 0x7ba13fc1ef067d)))) (q (q (q (w 0xa2410c4281871e 0xc5419483310452 0xb9c1c7421985ce 0x7bc073813a851f) (w 0xb5416282e9044a 0x24c16882f90536 0x4bc17382290512 0x43408781e481cf)) (q (w 0x79617382808277 0x89619481c101cd 0xe2a140c1530411 0x7b40b8c00f02e2) (w 0x124142800883db 0x82408f818702c2 0xe7a0f6c1ed0756 0xbcc15f81b100a2))) (q (q (w 0x58417380930382 0xd0c007829102ae 0x89419f81ed0276 0x4ee173834e801f) (w 0xdea0d8c197001d 0x14413f41ed825e 0x641658069057a 0x7040a482ab03f6)) (q (w 0xa44173833f025e 0x8940d883430312 0x24c0f8400f801e 0x11402583888363) (w 0x55c0d88328844b 0x704104811f030e 0x47e178800f06b2 0xd9c19481c103e1)))))) (q (q (q (q (q (w 0x6c60fe8318830f 0x55c08f8093030d 0x92208fc0e5044a 0xe8a0c3c389005e) (w 0x2a41b2410d821a 0x7bc163829901d6 0xd6409282e081d7 0xbea092c25504de)) (q (w 0x394069824502c2 0x47c12a826f06c2 0x1c4195411f801e 0x5860cd835880e3) (w 0xbcc0b082bf0361 0x47c17380930382 0x24c0e94161801e 0xbc40e081610312))) (q (q (w 0xcaa0b0c329023e 0x586007816103be 0x7040b0818903a5 0x3aa0b0c11f0126) (w 0x3ae0ce831900a6 0xb9c148814903f5 0x55c09781ae8363 0x6c416582bd0486)) (q (w 0x79c07c80eb0312 0x5840ce825502ea 0xb9c0e0800f023e 0x3ac0e9833a81d7) (w 0x6740c480930382 0x3c1418161023e 0x3e08f81610342 0x7ac0f48197074d)))) (q (q (q (w 0x3e60cf820881d7 0xd7c012809f04d5 0x3c19180570762 0xa24198402581d6) (w 0x3e007832281d7 0xa5412482a1019d 0xb9c0e081f102ae 0xbc401f80d70652)) (q (w 0x33e00780ff063a 0x49206bc2e70695 0x484071411f833a 0x47c08682550486) (w 0x19a086c025019e 0x104027800900b6 0x2741b280c30172 0x40c0cc82c9027e))) (q (q (w 0x77c1d081e304aa 0x33c08681e303c2 0x3e0258025001e 0x7fa012c2e70401) (w 0xb9c0c0404185ce 0x16e1738182809f 0x512033c2e70369 0xb9c0a0409d85ce)) (q (w 0x33e17382a48187 0xa52081c2e70535 0xb9c17a410d85ce 0x49617382f2823f) (w 0xa1a0a0c2e705f1 0xb9c00d414585ce 0x58617383508037 0x6120bac2e7062d))))) (q (q (q (q (w 0xb9c0a1418185ce 0x60e17382cc8287 0x6ca0c2c2e70355 0xb9c0e2419785ce) (w 0x41e17381068333 0xe32060c2e70181 0xb9c016419f85ce 0x686173825a805b)) (q (w 0x13a0b6c2e702d9 0x6a414041ab8576 0x6be17581248353 0xc8a0aac1550651) (w 0x35a07fc09301fe 0xc40b340d782b6 0xac08d800082cf 0x8340748013012e))) (q (q (w 0x19c11382210482 0xafc16982dd059e 0x4bc10582ad055e 0x4e148832a8003) (w 0x882015c2f1034e 0x3ca033c20d0466 0x4c17881a3033a 0x5f204bc1ad01d6)) (q (w 0x6741938189077e 0x3a6097801305e2 0x624074823503e5 0xc9c04b832d02b6) (w 0x25e00982f1033a 0x6e409c838302cd 0x4d417040e985ee 0x4c0d1802b0226)))) (q (q (q (w 0x91208dc0eb05e2 0x6ec12a815d018e 0x674074811b006a 0xbc40d1811303b6) (w 0x25c19480130056 0xe6c075402b81d6 0x19a01ac0130056 0xb4c167812f0416)) (q (w 0x52c09482ad055e 0xcb41548301022a 0xd640eb800f0502 0xca4009802b01d6) (w 0x4c0158205006a 0x5bc105820280cf 0xdc4000409782b6 0xbc4015816f012e))) (q (q (w 0xcb40ad83010296 0xd41948067064e 0xd412f80f28003 0x407582f10056) (w 0xa041ce400180ce 0x3ac01580130002 0x4e069826e8003 0x47a015c15b00b5)) (q (w 0x16a01ac23f05be 0x6bc13c405b8576 0x2f2033c2290512 0x6a41ac4037806e) (w 0x5240124097834a 0x3a60008102817b 0x1de03b8261027d 0x4ea075c2b30281)))))))) (q (q (q (q (q (q (q (w 0xda40d041038386 0xc8414682a28227 0x3ae075816e822b 0x46e08c81ab0281) (w 0xd2049c09302c1 0x46401540358416 0x4a60aa83268057 0x2ce12e80470165)) (q (w 0x46e00080ff0235 0x9d209ac1490569 0x154194413986da 0xcb202ac327065a) (w 0x35201ac001006a 0x20406f80b38166 0x5dc06582ec8103 0x53a065c205072a))) (q (q (w 0xa4405e40d58222 0xd607f8034817b 0x49a088c28d033d 0xa440b6412781ba) (w 0x27408c8332827f 0x70c186409d8286 0x94020818d04a6 0x26c1c1404182f6)) (q (w 0x36406d409b8606 0x2206cc191032a 0x45202fc06300be 0x409240638586) (w 0x464105838081b7 0x49611483bc822b 0x44a042c2550109 0x882089c001051e)))) (q (q (q (w 0xca4097814505aa 0x454199412f8002 0x32403c4143867a 0x2161818361010a) (w 0x412064c21b04e5 0x2bc04d830306fa 0x21604d8084815f 0x2d41b9803105f9)) (q (w 0x2d614581028137 0x40e08c818b009d 0x13a082c2850461 0x14c18a414f831e) (w 0x57610581ec82ab 0xcb20b0c3b30659 0x83c19641678492 0x5be10c832282db))) (q (q (w 0x33a0a0c0010281 0x57c19640cf8002 0x5de122832c82bf 0xcb20bdc2430659) (w 0xd34196417d848e 0x5a611d81688323 0xcb2012c0010049 0x58c196419584aa)) (q (w 0x67e000823682c7 0xcb20d2c2570659 0x35419640b98172 0x6a60e7832c81ab) (w 0x47a086c0010219 0x40a2411f8002 0x6ae1da832c828b 0x1a058c0b10659))))) (q (q (q (q (w 0xd9419640078476 0x4ee000813a835b 0x65a0c1c0010305 0xbf419641978002) (w 0x6660008198835f 0x302083c001020d 0x41d440c18002 0xb6000802c8363)) (q (w 0xcb205bc0b70659 0x61c196400f801e 0x35e00080d6830f 0xcb2099c23b0265) (w 0xeec19640f381e6 0x24e00080928367 0x102075c00101d5 0x8ec02a40418002))) (q (q (w 0xd611d803480ab 0x32a0dac23b04cd 0x8ec08940cb8476 0x600081e48227) (w 0xda042c0850659 0x32419640378476 0x2be057832c8193 0xca204dc09b0659)) (q (w 0x65c076406d80da 0x14e02981c901fa 0xd203ac075024d 0x47201ac31d0156) (w 0x55419440ed80b2 0x3260c480c881fb 0x47618482630655 0x49e0d5802f02c1)))) (q (q (q (w 0xcc20aac061000d 0x16c0a04197868e 0x65e0cb832280b7 0x594087817301c5) (w 0x2ea071c0310242 0x5a400740bb818e 0x37400680b2818f 0x374040807881bb)) (q (w 0x10c02381f68103 0x43e089832681bb 0x50200fc0a5003d 0x3fc08640a581fe) (w 0x960c68024821b 0x2b603c80ad01e1 0x35a074c0ff01d1 0x3fc06740d781fe))) (q (q (w 0x3c607f811e819f 0x51206dc0ff01b5 0x3fc0ba411f81fe 0x4ee07f813a8243) (w 0x6120a0c0ff0301 0x3fc060414581fe 0x44607f81108183 0x4fa0b2c0ff03a5)) (q (w 0x3fc033413f81fe 0x3ae07f80ea80cf 0x4ba089c0ff0225 0x3fc000412f81fe) (w 0x16e07f805a8003 0x43a05ac0ff0169 0x31c1e040ff81fe 0x236098808c818f)))))) (q (q (q (q (q (w 0x1ae180806b0629 0x472087c285037d 0x41a098c10f007e 0x20c0084107832e) (w 0xc22008c0270052 0x43c01f802980d6 0x54c0b8820480d7 0x4c4035815106d6)) (q (w 0xdac00b80108107 0x12407c82090336 0x1ac0df8083003a 0xadc09440178262) (w 0x1ae0ac805a8093 0xe52041c18b0181 0x32e0e880cb042e 0x88a000c0010675))) (q (q (w 0x9f2045c08b045e 0x92c0ab8397036e 0x73207cc23f0482 0x732087c2050502) (w 0x43e0878207034e 0x4fa094c1570379 0x72c0d841318316 0x55c00941518452)) (q (w 0x6b418381b282a7 0x94093832682b3 0x5a60a580ea804b 0x1ba0b8c017064d) (w 0x2fc0b2406f853e 0x63c0df8326817f 0x1ca0b2c2310612 0x2d41944173842a)))) (q (q (q (w 0xc2205ac3310292 0x6640c98315020a 0xcac0a48329027e 0x4c4195413f865e) (w 0x2d41954131865e 0x4ec0e080f8816b 0xb7c19581490416 0x3e619180ab01e2)) (q (w 0x904125818902a5 0x82c01a8055017a 0x3a4165832b027e 0x33407c80f105be) (w 0x41a05ec3230156 0x4a202cc05100b2 0xdec0bc82410256 0xb2c19583310416))) (q (q (w 0xb4c07882df01d2 0xc8c055805901b6 0x2f605e80b5017a 0x2c1bf829f0239) (w 0x15207cc2e502fe 0x2ac00b80f105be 0x2f605e832301f2 0x28c0b940cb8196)) (q (w 0x52c0a2812d0242 0x22c1bd8251049e 0xcc410580350602 0x16411c80db05a6) (w 0x16619180cb019a 0x1ca009c19d0025 0xe0403d824d022e 0x55c0b58013065e))))) (q (q (q (q (w 0x904125822d0456 0x82c01a812f00aa 0xb7c05582cf019a 0x2f402c832301e2) (w 0xcc40ae83288027 0x2c01c8070806b 0x31403b40218042 0x4c06681ad02b2)) (q (w 0x4140a6831480ab 0x61c184832902ae 0x3041938193024e 0x9dc195832f0106) (w 0xb140098323019a 0x40c1974059814a 0x29415d81710656 0x9202cc05500b2))) (q (q (w 0x41418480b50292 0xb2c1748151062a 0xc8c00980cd01d2 0x9619580590662) (w 0xc24039c18d0235 0x54418a8171020a 0xc8c01280e905d2 0x9602c83310656)) (q (w 0x1661c0821d0185 0x52c0cf803f077e 0xcbc10980970602 0x5dc00780ba807f) (w 0x63c1938127008a 0x4f413481110496 0x334197803f0612 0xb8c16b80250026)))) (q (q (q (w 0xb3c05282b301d2 0x992007c05501e2 0x41401d821905ca 0xa140b240458646) (w 0x49c1948053062a 0x4f4088818f064e 0xc8c00980450612 0x3a4174832f0662)) (q (w 0x294162810d0532 0x322022c00f019a 0xefc033804f0496 0x3b40938197064e) (w 0x3ac193404f8662 0x7741028147033a 0xca410c80e70382 0xcc419180cd009e))) (q (q (w 0x940228013001e 0xc74007c0a50576 0xebc1e080848027 0x11607080a0804b) (w 0x13e007804b0639 0x24c0c6803d0611 0xc740a4804f064e 0x14e195800f0646)) (q (w 0xcbc08f829d0229 0x156009804b064e 0x1aa03bc23d0471 0x52c00d80c3025a) (w 0x85402f82390602 0x82c046820d008e 0xa741588327077e 0xc8c009811f05aa))))))) (q (q (q (q (q (q (w 0xac194401b809e 0x29415d804b064e 0xca40b483008097 0x6c025801280bf) (w 0x34c06881388037 0x6740af81a902c2 0x1ae0e880ae8097 0x67a03dc0d501e5)) (q (w 0xa5c158829d00b2 0x1dc180814b023e 0x13c19783bf0426 0x7d202cc013009f) (w 0x52c12581250422 0x1dc198830100ce 0x1ac0cb804b064e 0xaec08f829701da))) (q (q (w 0x14c02c8013014a 0xa14084404b8036 0x3ec06c40598086 0x92c0c1814104d2) (w 0x71c0b3817b0152 0x6840f7830902ae 0x5bc18a80fd007e 0xc8c197832900b2)) (q (w 0x47c14e82b1052e 0x29416280e905c6 0x19e05481ae807f 0x4c025801b007d) (w 0x2dc063406b80a6 0x6cc06a80af00f6 0x6c029805902de 0x4e03580130096)))) (q (q (q (w 0x6e023802d0655 0xc72016c03d00e1 0xfa00dc00f0036 0x154007831d009e) (w 0x37408e401b8036 0x3c18e802d007a 0xa9c0288112805b 0x43c0b880430012)) (q (w 0xc7400d8047005a 0x9a01fc013001e 0x9cc04381a3014e 0x48c008402784e2) (w 0x9c0d28195014e 0x2400e82a7002a 0xf40ec810f0086 0x9b410f4011808e))) (q (q (w 0x3440be4015834a 0xfc008801501c6 0x3c18e810f002e 0x46009801b005a) (w 0xa400780590639 0x6c0168011008a 0x3e0078013063a 0x6ca008c02b0619)) (q (w 0x3940074013804a 0x1c01b8136802b 0x1e00783ad01ee 0x3a00bc191001d) (w 0x184007401b80ca 0x96077800e803b 0x3a013c057001d 0x3d4007402980ba))))) (q (q (q (q (w 0xb607b800e8057 0x3a01bc091001d 0x404007403d8172 0x10e1b1800e807f) (w 0x3a022c3b1001d 0x2c4007404782da 0x5600a83248097 0x3a019c033001d)) (q (w 0x2cc007404f8132 0x1560da800e80a7 0x3a02bc09b001d 0x23c00740598216) (w 0x18604a800e80bb 0x3a032c3c9001d 0x554007406b84ba 0x1de040800e80e3))) (q (q (w 0x3e01f80ad001d 0x14e06f807d00a5 0xde01b807700c1 0xce03c803f0065) (w 0x6c09b80310265 0xc9a01fc06500e2 0x2a03bc0650262 0x2e00d806902fe)) (q (w 0x10a03ec03900c1 0x47403480818076 0x1a202cc0590042 0x20e03b80218042) (w 0x194021803b017d 0x2c04180270582 0x2203bc07700b2 0xe401d801506be)))) (q (q (q (w 0x46415d814f061e 0xc9c03b8341014a 0xc6c030400980ca 0x1e00d800700e2) (w 0x17200ac01b00d1 0x4dc00b816300c2 0x6c00380150046 0xc9c08c805a800f)) (q (w 0x1c001813702ae 0xb2001c01b00ca 0x1c412c801100fa 0xc03980a50576) (w 0x5a003c065064e 0x19401c81af00d6 0xf40188166802b 0x1940038015009a))) (q (q (w 0x1cc00840078006 0x10411c81348023 0x1401d80110026 0x29400382cb0576) (w 0x194193800901d2 0xec00840058006 0x29402182bb000f 0x1941938003000a)) (q (w 0xb040a4813a8023 0x19400480110026 0x1401480270006 0xcec0ad805a8007) (w 0xc19540058232 0x616080008007 0xaec01080070085 0x1941938005014a)))))) (q (q (q (q (w 0x1e0108002800b 0x1fc006801f00f1 0x12c0d78025002e 0x2c002806500de) (w 0x7401380090006 0x9c00080070052 0x164005800700a2 0x3c01540018006)) (q (w 0x14c03a8033006e 0xd2001c0090002 0x19402b811f05aa 0xe001800104f6) (w 0xc002c01d03a9 0x6404e40018002 0x1941048069028e 0x401f80a50566))) (q (q (w 0x1441c380d68007 0x50c19380010006 0x19401f811f053a 0xc0c480488007) (w 0xe032803f01e2 0xe7a003c0650721 0xefc0a740098072 0xaec0048309065e)) (q (w 0x3e0328327014a 0x4f40318067019d 0x20403280e905c6 0x3c014800b0006) (w 0x3e044806c8007 0x2c08f82d500aa 0xbc007802c8023 0x2c008811f05aa)))) (q (q (w 0x1e0048006801f 0x11c027809f0089 0x12c03d8007007a 0x2c0328001001e) (w 0x14407f40018006 0x1e03280010036 0xc9c03c807f00bd 0x6bc00b80250096)) (q (w 0xa400d800300ca 0xe000801d000e 0xc006801f00bd 0x6bc00b8025064e) (w 0x6c003801d0052 0x7e4000c0650002 0x1000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2441590 : (runProg 5 (evenMask 217) (s2441590,get4 s2441590 0) p2441590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h23 h32 h56 h59 h61 h75 h79 h80 h95 h96 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u117 := (R u127 (R u119 (R u87 Z2847 87) 119) 127)
  have u115 := (R u127 (R u119 (R u87 Z2850 87) 119) 127)
  have u103 := (R u127 (R u119 (R u87 Z2852 87) 119) 127)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2441590 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2460,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z951,(R (R Z3226 u125 125) u128 128),Z951,Z951⟩,⟨Z1535,(R (R Z3903 u32 32) u96 96),Z1535,Z1535⟩,(R (R Z2195 u11 11) u59 59)⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R u87 Z1176 87) u95 95),Z3579,(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨(R u98 Z1828 98),Z4048,(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2257⟩,⟨⟨(R u75 Z547 75),(R (R Z2938 u59 59) u61 61),(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u18 Z1303 18),Z3737,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u39 Z1979 39) u55 55),Z4139,(R (R u39 Z1979 39) u55 55),(R (R u39 Z1979 39) u55 55)⟩,Z2329⟩,⟨⟨(R u79 Z658 79),Z3004,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1430,Z3848,Z1430,Z1430⟩,Z2106,Z2374⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1023,(R u63 (R u56 Z3266 56) 63),Z1023,Z1023⟩,⟨(R u63 Z1566 63),(R (R Z3925 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2223⟩,⟨⟨(R Z403 u80 80),(R u56 (R u53 Z2755 53) 56),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1235,Z3639,Z1235,Z1235⟩,⟨(R u98 Z1841 98),(R (R Z4069 u32 32) u96 96),(R u98 Z1841 98),(R u98 Z1841 98)⟩,Z2267⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R (R (R Z2964 u113 113) u123 123) u125 125),(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,⟨(R u82 Z1325 82),Z3756,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u56 (R u39 Z2019 39) 56),Z2339⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z3093 u59 59),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1464,Z3873,Z1464,Z1464⟩,(R Z2115 u97 97),Z2378⟩⟩,⟨⟨⟨(R Z191 u66 66),Z2647,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u87 Z1051 87),(R u63 (R u56 Z3272 56) 63),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u98 Z1739 98),Z3938,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2239⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R (R Z2802 u114 114) u117 117) u120 120),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1268,Z3684,Z1268,Z1268⟩,⟨(R u53 (R u39 Z1868 39) 53),(R (R Z4078 u32 32) u96 96),(R u53 (R u39 Z1868 39) 53),(R u53 (R u39 Z1868 39) 53)⟩,(R Z2299 u61 61)⟩,⟨⟨Z618,Z2972,Z618,Z618⟩,⟨(R u75 Z1370 75),Z3789,(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2052,Z2358⟩,⟨⟨Z795,(R (R Z3119 u123 123) u128 128),Z795,Z795⟩,⟨(R (R Z1495 u95 95) u125 125),Z3881,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2148 98),(R u63 (R u39 Z2390 39) 63)⟩⟩,⟨⟨⟨Z300,Z2693,Z300,Z300⟩,⟨(R u82 Z1107 82),Z3339,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u51 (R u39 Z1763 39) 51),Z3952,(R u51 (R u39 Z1763 39) 51),(R u51 (R u39 Z1763 39) 51)⟩,Z2252⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R u56 (R Z2883 u55 55) 56),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1280,Z3721,Z1280,Z1280⟩,⟨(R u98 Z1937 98),Z4123,(R u98 Z1937 98),(R u98 Z1937 98)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u79 Z648 79),Z2995,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1410,Z3829,Z1410,Z1410⟩,Z2067,Z2368⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z3199 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1500,Z3885,Z1500,Z1500⟩,(R u98 Z2160 98),Z2435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2482 u111 111) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1008 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1536,Z3909,Z1536,Z1536⟩,(R (R Z2196 u11 11) u59 59)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u56 Z1201 56),Z3596,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u98 Z1836 98),(R (R Z4050 u32 32) u96 96),(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2261⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R (R (R Z2959 u113 113) u123 123) u125 125),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u82 Z1316 82),Z3738,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R u39 Z1982 39) u55 55),Z4140,(R (R u39 Z1982 39) u55 55),(R (R u39 Z1982 39) u55 55)⟩,Z2332⟩,⟨⟨(R u79 Z659 79),(R Z3015 u114 114),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1441 u96 96),Z3858,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2109,Z2375⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R u53 (R u51 Z2499 51) 53),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u53 Z1032 53),(R u63 Z3267 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3929,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2229⟩,⟨⟨(R u1 Z423 1),(R u56 (R u53 Z2756 53) 56),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1248,Z3680,Z1248,Z1248⟩,⟨Z1852,(R (R Z4070 u32 32) u96 96),Z1852,Z1852⟩,Z2268⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z2965,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u82 Z1332 82),Z3758,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u56 (R u39 Z2021 39) 56),Z2345⟩,⟨⟨Z788,(R Z3096 u59 59),Z788,Z788⟩,⟨(R Z1470 u61 61),Z3874,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u34 Z2125 34),Z2379⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u56 (R u51 Z2652 51) 56),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1052 87),Z3317,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3939,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,Z2242⟩,⟨⟨(R u65 Z449 65),(R u56 Z2870 56),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1273,Z3686,Z1273,Z1273⟩,⟨(R (R (R Z1901 u97 97) u103 103) u117 117),Z4114,(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R (R Z1901 u97 97) u103 103) u117 117)⟩,(R Z2300 u61 61)⟩,⟨⟨Z628,(R Z2990 u50 50),Z628,Z628⟩,⟨(R u75 Z1375 75),Z3803,(R u75 Z1375 75),(R u75 Z1375 75)⟩,Z2055,Z2359⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z3120 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3882,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u98 Z2151 98),(R u63 Z2394 63)⟩⟩,⟨⟨⟨(R u39 Z307 39),(R (R (R Z2696 u114 114) u115 115) u120 120),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u82 Z1120 82),Z3341,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u51 (R u39 Z1765 39) 51),Z3960,(R u51 (R u39 Z1765 39) 51),(R u51 (R u39 Z1765 39) 51)⟩,Z2254⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z2912,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,⟨(R Z1282 u81 81),Z3722,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u98 Z1942 98),Z4124,(R u98 Z1942 98),(R u98 Z1942 98)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z652,Z2997,Z652,Z652⟩,⟨Z1414,Z3830,Z1414,Z1414⟩,Z2076,Z2369⟩,⟨⟨(R u51 Z926 51),(R Z3201 u61 61),(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1508,Z3886,Z1508,Z1508⟩,Z2170,Z2456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1011 82),(R u63 Z3246 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1547 u96 96),Z3918,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u75 Z2200 75)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u87 Z1211 87),Z3620,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u98 Z1837 98),Z4056,(R u98 Z1837 98),(R u98 Z1837 98)⟩,Z2262⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R (R (R Z2960 u113 113) u123 123) u125 125),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨(R u82 Z1319 82),Z3739,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R u39 Z1983 39) u55 55),Z2333⟩,⟨⟨(R u79 Z660 79),(R Z3017 u114 114),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,Z3861,Z1447,Z1447⟩,(R Z2112 u97 97),Z2376⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u53 Z1043 53),(R u63 (R u56 Z3269 56) 63),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u98 Z1735 98),Z3930,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2230⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u56 (R u53 Z2757 53) 56),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1262,Z3682,Z1262,Z1262⟩,⟨(R u53 (R u39 Z1855 39) 53),(R (R Z4076 u32 32) u96 96),(R u53 (R u39 Z1855 39) 53),(R u53 (R u39 Z1855 39) 53)⟩,Z2276⟩,⟨⟨(R u75 Z562 75),Z2969,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨Z1341,Z3763,Z1341,Z1341⟩,(R u56 Z2025 56),Z2356⟩,⟨⟨Z790,Z3113,Z790,Z790⟩,⟨(R Z1471 u61 61),Z3875,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u34 Z2134 34),Z2380⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u56 (R u51 Z2653 51) 56),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1063 87),Z3325,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1746,(R (R Z3946 u32 32) u96 96),Z1746,Z1746⟩,Z2243⟩,⟨⟨(R u65 Z450 65),(R u56 Z2873 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1274,Z3718,Z1274,Z1274⟩,⟨(R u98 Z1932 98),Z4115,(R u98 Z1932 98),(R u98 Z1932 98)⟩,(R Z2302 u61 61)⟩,⟨⟨(R u79 Z646 79),Z2992,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3806,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R Z2060 u103 103) u120 120),Z2365⟩,⟨⟨(R u82 Z907 82),(R (R Z3122 u123 123) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3883,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u98 Z2154 98),(R u63 (R u39 Z2396 39) 63)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R u53 Z2706 53),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u82 Z1121 82),Z3495,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z4035 u32 32) u96 96),(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R (R Z1795 u97 97) u103 103) u115 115)⟩,Z2255⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R (R Z2933 u59 59) u61 61),(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R Z1285 u81 81),Z3733,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1943 98),Z4131,(R u98 Z1943 98),(R u98 Z1943 98)⟩,(R Z2327 u125 125)⟩,⟨⟨(R u79 Z656 79),Z2998,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1424,Z3835,Z1424,Z1424⟩,Z2080,Z2370⟩,⟨⟨(R u87 Z948 87),(R (R Z3224 u125 125) u128 128),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1510,Z3895,Z1510,Z1510⟩,(R Z2191 u59 59),Z2458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1012 82),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1552 u96 96),Z3923,(R Z1552 u96 96),(R Z1552 u96 96)⟩,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨(R Z401 u80 80),(R (R (R u53 Z2726 53) u55 55) u61 61),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u87 Z1214 87),Z3632,(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨(R u98 Z1839 98),(R (R Z4068 u32 32) u96 96),(R u98 Z1839 98),(R u98 Z1839 98)⟩,Z2266⟩,⟨⟨(R u79 (R u75 Z555 75) 79),(R (R Z2961 u123 123) u125 125),(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,⟨(R u82 Z1323 82),Z3741,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2011,Z2338⟩,⟨⟨(R Z718 u80 80),(R Z3092 u59 59),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1455,Z3866,Z1455,Z1455⟩,(R Z2114 u97 97),Z2377⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R Z1044 u17 17) u23 23),(R u63 Z3270 63),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨(R u98 Z1736 98),Z3931,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2233⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u53 Z2762 53),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1265,Z3683,Z1265,Z1265⟩,⟨(R u53 (R u39 Z1866 39) 53),(R (R Z4077 u32 32) u96 96),(R u53 (R u39 Z1866 39) 53),(R u53 (R u39 Z1866 39) 53)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u75 Z594 75),Z2971,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R (R Z1364 u11 11) u59 59),Z3787,(R (R Z1364 u11 11) u59 59),(R (R Z1364 u11 11) u59 59)⟩,(R u56 Z2028 56),Z2357⟩,⟨⟨Z792,(R (R Z3118 u123 123) u128 128),Z792,Z792⟩,⟨Z1490,Z3880,Z1490,Z1490⟩,(R u98 Z2145 98),(R u63 Z2385 63)⟩⟩,⟨⟨⟨Z277,(R u51 Z2656 51),Z277,Z277⟩,⟨(R u18 Z1083 18),Z3335,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u51 (R u39 Z1752 39) 51),Z3951,(R u51 (R u39 Z1752 39) 51),(R u51 (R u39 Z1752 39) 51)⟩,Z2250⟩,⟨⟨(R u65 Z452 65),(R u56 (R Z2880 u55 55) 56),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1277,Z3719,Z1277,Z1277⟩,⟨(R u98 Z1936 98),Z4122,(R u98 Z1936 98),(R u98 Z1936 98)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u79 Z647 79),Z2994,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1404,Z3826,Z1404,Z1404⟩,Z2064,Z2367⟩,⟨⟨(R u82 Z910 82),Z3177,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3884,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u98 Z2157 98),(R u63 (R u39 Z2399 39) 63)⟩⟩,⟨⟨⟨(R u87 Z332 87),(R u53 Z2710 53),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u119 (R u87 Z1171 87) 119),Z3524,(R u119 (R u87 Z1171 87) 119),(R u119 (R u87 Z1171 87) 119)⟩,⟨(R u98 Z1826 98),Z4039,(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2256⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R (R Z2934 u59 59) u61 61),(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R Z1286 u81 81),Z3735,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u98 Z1948 98),Z4132,(R u98 Z1948 98),(R u98 Z1948 98)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u79 Z657 79),Z3003,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1429,Z3837,Z1429,Z1429⟩,Z2102,Z2371⟩,⟨⟨(R u87 Z949 87),(R (R Z3225 u125 125) u128 128),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1533,Z3896,Z1533,Z1533⟩,(R (R Z2193 u11 11) u59 59),Z2459⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2441590 ok2441590)
