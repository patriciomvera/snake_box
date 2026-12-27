import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15637881001) (lf 14832738445) (lf 1121530463204868280)) (node (lf 25840603750407) (lf 132504104607919) (lf 6241853525) (lf 3473723)) (node (lf 30238650327047) (lf 35737953443865) (lf 14832787659) (lf 3506545)) (node (lf 12953313437) (lf 1679561) (lf 136904835915945) (lf 126454441230366))) (node (node (lf 11208351879) (lf 7315365933) (lf 114363102478478) (lf 3326211)) (node (lf 113811198697607) (lf 434227) (lf 12617996333166656897094) (lf 3342661)) (node (lf 118209782210711) (lf 136902151184565) (lf 14832803997) (lf 3359103)) (node (lf 15101075609) (lf 118211393151111) (lf 7584194605) (lf 123157516910646))) (node (node (lf 2885902347) (lf 11142112669538808283150) (lf 62128917192721) (lf 3490079)) (node (lf 14026940553) (lf 16443154611) (lf 48934106603545) (lf 3408215)) (node (lf 2080612379) (lf 4362575925) (lf 15101305049) (lf 126453501706256)) (node (lf 56628540153895) (lf 13490512009) (lf 132506990739664) (lf 136353267253326))) (node (node (lf 86321394720907) (lf 35737416605713) (lf 8265082710607389065360) (lf 3522863)) (node (lf 29139004497941) (lf 100617327796375) (lf 123709622509721) (lf 3424615)) (node (lf 10478164980977407000588) (lf 516143) (lf 15503769766) (lf 86871887822876)) (node (lf 1035923583082487942) (lf 1679437) (lf 16645005492) (lf 2031736)))) (node (node (node (lf 9799024774) (lf 385067) (lf 52232104534087) (lf 210015311609918)) (node (lf 113809185431691) (lf 106114751733905) (lf 14832804051) (lf 3375425)) (node (lf 87421443301523) (lf 94300641436780481776877608) (lf 1728715) (lf 3178869)) (node (lf 15100797081) (lf 1630279) (lf 136904835670185) (lf 100067235512366))) (node (node (lf 13356032135) (lf 12685025453) (lf 53331750412365) (lf 3482023)) (node (lf 7600842263877932630150) (lf 100617462112403) (lf 12617996332616565440534) (lf 3342667)) (node (lf 7896026205551422750854) (lf 7084382990303170461848) (lf 6510338135) (lf 3473791)) (node (lf 1008911880251736216) (lf 963883583378350214) (lf 16108069036) (lf 1490998))) (node (node (lf 11476770955) (lf 96218744414351) (lf 114912858316945) (lf 3260709)) (node (lf 1812127763) (lf 16443154581) (lf 66526426882073) (lf 3539287)) (node (lf 87421711769747) (lf 4094009373) (lf 843875) (lf 85772107743256)) (node (lf 10846928735012546469894) (lf 15638143177) (lf 7852548179) (lf 131955757547606))) (node (node (lf 774704907479523466) (lf 62126769446953) (lf 5839167571) (lf 3359031)) (node (lf 954862087250813074) (lf 101167352037526) (lf 136904298930389) (lf 3211625)) (node (lf 17044242358287) (lf 4228243487) (lf 62129454243881) (lf 117658213859356)) (node (lf 3825541159) (lf 6241787981) (lf 66527500640313) (lf 3825541159)))) (node (node (node (lf 2617368583) (lf 11544125578) (lf 12322848423588720590862) (lf 8657969249)) (node (lf 96217938927759) (lf 8855234388183685070992) (lf 16443449557) (lf 3506497)) (node (lf 118208171548823) (lf 101717107974297) (lf 120960373571738) (lf 3375481)) (node (lf 10537345169) (lf 47834057990151) (lf 7315677259) (lf 123156980039726))) (node (node (lf 84122371432583) (lf 8707709976289488486540) (lf 62128917192783) (lf 3457297)) (node (lf 10035389090457605750796) (lf 7852171315) (lf 118211661586583) (lf 3457359)) (node (lf 10330573028832560988180) (lf 4094058523) (lf 6376054815) (lf 85771570872336)) (node (lf 160532187676712) (lf 5973286983) (lf 62129454063665) (lf 126456722931776))) (node (node (lf 11476885643) (lf 96768768655502) (lf 132506252353743) (lf 3211559)) (node (lf 10403111059) (lf 31339772796951) (lf 53332287234073) (lf 3375457)) (node (lf 10537361547) (lf 105565801316508) (lf 1612345848116297766) (lf 105563317338136)) (node (lf 127005338443943) (lf 1663051) (lf 203417436569650) (lf 131956428636256))) (node (node (lf 17043571204107) (lf 91882494649641645356941328) (lf 118211795902611) (lf 3506487)) (node (lf 17044108140563) (lf 31339772813337) (lf 123709622395033) (lf 3457387)) (node (lf 10551960982613777367054) (lf 11806492703664705601592) (lf 66528037642281) (lf 136349911810076)) (node (lf 7046897705) (lf 14027432139) (lf 13872496542763149099064) (lf 7046897705)))) (node (node (node (lf 9597689991) (lf 4094009387) (lf 114912858267791) (lf 3187075)) (node (lf 113810124955787) (lf 1466419) (lf 9003002018649834406036) (lf 3195205)) (node (lf 118208171532435) (lf 136902151184567) (lf 1567303803253391388) (lf 3539321)) (node (lf 15100780689) (lf 118211393167559) (lf 199018852991018) (lf 1425454))) (node (node (lf 1138699) (lf 26941189316623) (lf 62127843418129) (lf 3359007)) (node (lf 11879456911) (lf 93091568025198314593337364) (lf 118761685827734) (lf 3162451)) (node (lf 12416393353) (lf 1414164371881738266) (lf 12987084341976450695248) (lf 105562780467216)) (node (lf 12081004712) (lf 99135754527527676485877768) (lf 13577380161131920359472) (lf 117661569302606))) (node (node (lf 1155085) (lf 35737416622121) (lf 132505178579089) (lf 3408175)) (node (lf 14161240211) (lf 11437260579116744491030) (lf 136903762043093) (lf 3514795)) (node (lf 1286173) (lf 4362592311) (lf 15571148998) (lf 126454038577176)) (node (lf 127005875364007) (lf 13893214411) (lf 8121131093) (lf 136354877866086))) (node (node (lf 43432789811215) (lf 106114751783081) (lf 1744981) (lf 3309881)) (node (lf 47830836387863) (lf 66524279136297) (lf 9150593986187843240088) (lf 3375473)) (node (lf 10671546511) (lf 12953559217) (lf 136905372803303) (lf 105563719991326)) (node (lf 15637749927) (lf 14832771277) (lf 136905574121688) (lf 15637749927))))) (node (node (node (node (lf 1138823) (lf 15637749897) (lf 8707854109071898132620) (lf 1056863)) (node (lf 43432789794823) (lf 132503030849681) (lf 7852466261) (lf 3506491)) (node (lf 47830836371463) (lf 66524816023593) (lf 1810643) (lf 3539313)) (node (lf 15100797085) (lf 1745097) (lf 136905372803273) (lf 131951999451166))) (node (node (lf 13355835527) (lf 11879686315) (lf 114363102445710) (lf 3350935)) (node (lf 113811198828687) (lf 3691405331) (lf 12617996333166656897046) (lf 3211591)) (node (lf 118209782145159) (lf 106115288604825) (lf 14832738461) (lf 3383707)) (node (lf 15101075601) (lf 127007486173319) (lf 1639371844329504812) (lf 126456051843126))) (node (node (lf 5033385995) (lf 97318524510375) (lf 101553310987325458780586000) (lf 3522847)) (node (lf 14027202705) (lf 12685090997) (lf 53332287348809) (lf 3424599)) (node (lf 1946378259) (lf 4362575917) (lf 15101305041) (lf 131951059927056)) (node (lf 56628540203047) (lf 14564335817) (lf 132506990739632) (lf 1687630))) (node (node (lf 95117487743115) (lf 62126769446957) (lf 8855378520966094717072) (lf 3178801)) (node (lf 117108257235091) (lf 828762948696850582) (lf 136903762043081) (lf 3457383)) (node (lf 10537361549) (lf 516127) (lf 1908841) (lf 100066027552796)) (node (lf 1035927981128999046) (lf 5436448843) (lf 16443408564) (lf 1035927981128999046)))) (node (node (node (lf 1105927) (lf 352267) (lf 12322848423588720623686) (lf 8658034801)) (node (lf 87420906365063) (lf 132504104607913) (lf 16443416787) (lf 3408193)) (node (lf 100615582834835) (lf 94300641405253634983526424) (lf 14161633435) (lf 3277173)) (node (lf 12953313425) (lf 47834058006599) (lf 1080992019110232232) (lf 105564793733166))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 62127843434573) (lf 3514795)) (node (lf 1187857) (lf 12081062034) (lf 119311441748167) (lf 3359055)) (node (lf 1253401) (lf 9150418326558640242840) (lf 6510338127) (lf 3506559)) (node (lf 1008911880251736208) (lf 1035941177416278150) (lf 15906472108) (lf 113262583201856))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 123709085573321) (lf 3309861)) (node (lf 5570224147) (lf 9002857885867424759956) (lf 53332287332377) (lf 3244381)) (node (lf 87421711769739) (lf 35738221977629) (lf 1892455) (lf 86871619387416)) (node (lf 10847144907794660253702) (lf 14564270217) (lf 7852417075) (lf 136353804124246))) (node (node (lf 918820095555379338) (lf 62126769446929) (lf 5839151123) (lf 3408183)) (node (lf 954862087519248530) (lf 100617260679318) (lf 123709622493337) (lf 3309929)) (node (lf 10551816850382935736334) (lf 1581121) (lf 66527500755017) (lf 123155772080156)) (node (lf 7046766631) (lf 7315529805) (lf 13872528070710125199448) (lf 7046766631)))) (node (node (node (lf 4764852231) (lf 11678343306) (lf 12322848423038629232654) (lf 8657969217)) (node (lf 113810124972175) (lf 8855301943827497320592) (lf 14564368533) (lf 3522881)) (node (lf 100615582834823) (lf 136901614297269) (lf 1810525) (lf 3424633)) (node (lf 12953297049) (lf 56630151012359) (lf 6644391979) (lf 126455514972206))) (node (node (lf 756688309946753158) (lf 1433647) (lf 53331750412305) (lf 3424537)) (node (lf 10035389090457605750792) (lf 4094107701) (lf 118761685926086) (lf 3490127)) (node (lf 10330573028832560988168) (lf 4093992987) (lf 6375989279) (lf 86871082516496)) (node (lf 1417385) (lf 7047028807) (lf 13577380161132188991568) (lf 131954281152576))) (node (node (lf 13624369291) (lf 96218677297294) (lf 123709085573265) (lf 3309863)) (node (lf 12013723795) (lf 11437260579666835947558) (lf 66526963769369) (lf 3440993)) (node (lf 10671579283) (lf 105565801250972) (lf 1612345848116068390) (lf 113259898847256)) (node (lf 100616656707719) (lf 5302231115) (lf 203417436438578) (lf 136354475212896))) (node (node (lf 17043571204103) (lf 106114751783085) (lf 14295916691) (lf 3522871)) (node (lf 47830433718291) (lf 35737953558569) (lf 136904298930329) (lf 3178861)) (node (lf 86441664369572064459407374) (lf 11806492703664705601584) (lf 13282160193960348811304) (lf 1277980)) (node (lf 11879653543) (lf 14832738507) (lf 13872528070709319761976) (lf 11879653543)))) (node (node (node (lf 11208302727) (lf 7315234859) (lf 113813078204559) (lf 3195139)) (node (lf 113811198697611) (lf 3691421747) (lf 1761367) (lf 3227973)) (node (lf 118209782145171) (lf 136901614297257) (lf 15101305045) (lf 3187075)) (node (lf 15101075613) (lf 127007486189767) (lf 199018181902378) (lf 105565330604086))) (node (node (lf 1812062219) (lf 11142112670088899674150) (lf 62128917192777) (lf 3408159)) (node (lf 14026940559) (lf 12416622771) (lf 118211594469526) (lf 3277139)) (node (lf 14564139161) (lf 1414164371881672730) (lf 12987084341976450662480) (lf 113259361976336)) (node (lf 1368103) (lf 14027399367) (lf 132507057856721) (lf 123159127523406))) (node (node (lf 15944059559947) (lf 35737416622097) (lf 132506252353737) (lf 3440943)) (node (lf 14161436819) (lf 101717107957927) (lf 119311441764505) (lf 3539297)) (node (lf 51131384569883) (lf 4362592303) (lf 15571148966) (lf 131951596797976)) (node (lf 127005338427527) (lf 13758980235) (lf 8121131061) (lf 1884262))) (node (node (lf 43433863553039) (lf 97318524493969) (lf 6241820755) (lf 3326265)) (node (lf 47832447000599) (lf 66524279136281) (lf 9150562459341049888920) (lf 3441009)) (node (lf 87421510402190) (lf 12953526449) (lf 132506789404873) (lf 113260301500446)) (node (lf 12416589993) (lf 15906513101) (lf 136905574121656) (lf 12416589993))))) (node (node (node (node (lf 1204359) (lf 1400875) (lf 1695823) (lf 1056831)) (node (lf 43433863667727) (lf 106114751766673) (lf 7852499029) (lf 3522875)) (node (lf 47832447049751) (lf 66524816023577) (lf 1810635) (lf 3391859)) (node (lf 10671562897) (lf 1745101) (lf 136905372803241) (lf 136350046027806))) (node (node (lf 11208417415) (lf 12684992683) (lf 113813011087502) (lf 3416479)) (node (lf 6420178585566483398790) (lf 450611) (lf 12617969311018801217558) (lf 3342663)) (node (lf 6715326495144419672198) (lf 136902151184553) (lf 123709890928797) (lf 3408255)) (node (lf 864778000343957648) (lf 127008023044231) (lf 132507057627309) (lf 131953610063926))) (node (node (lf 9597722763) (lf 97318524510351) (lf 123709085573325) (lf 3178789)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 66526963769431) (lf 3473751)) (node (lf 2080595987) (lf 4362575901) (lf 15101272273) (lf 136349106503696)) (node (lf 56628003266567) (lf 15638077641) (lf 132506990543024) (lf 123159664394326))) (node (node (lf 112709673787531) (lf 62125695672337) (lf 8855446076609772716176) (lf 3211569)) (node (lf 117110136316053) (lf 101167352135846) (lf 119311441666201) (lf 3506535)) (node (lf 8117414155484147122316) (lf 4228309039) (lf 66528037642343) (lf 105563585773596)) (node (lf 1035927981531652230) (lf 6241755211) (lf 2039929) (lf 1035927981531652230)))) (node (node (node (lf 2617319431) (lf 96218878664843) (lf 12322785372643846045710) (lf 8658034785)) (node (lf 96216999387271) (lf 132504104607889) (lf 14295916693) (lf 3440961)) (node (lf 118207768879251) (lf 94300641436780481642561560) (lf 1728667) (lf 3342709)) (node (lf 15100797073) (lf 56630151028807) (lf 1117020816129196200) (lf 113261375242286))) (node (node (lf 22541666230281) (lf 15906250925) (lf 53331750412361) (lf 3547567)) (node (lf 44533509398543) (lf 1482805) (lf 119311441748119) (lf 3408207)) (node (lf 31337759301641) (lf 9150449853405299277976) (lf 6510338079) (lf 3539327)) (node (lf 1008911880251703440) (lf 1035945575462789254) (lf 1974385) (lf 117660629778496))) (node (node (lf 11476787339) (lf 96768768688294) (lf 132505178595529) (lf 3326245)) (node (lf 5570256915) (lf 1499191) (lf 66526426865689) (lf 3342685)) (node (lf 10671595675) (lf 106115557138589) (lf 57731273252903) (lf 95667712540696)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 6644457523) (lf 1753174))) (node (node (lf 918828892453732493) (lf 91880723694654925561987088) (lf 1522263958689046546) (lf 3424567)) (node (lf 954862087519273109) (lf 1515577) (lf 136903762026649) (lf 3342697)) (node (lf 10551960982613777399830) (lf 35738222010417) (lf 66527500754985) (lf 126454307012636)) (node (lf 3825606697) (lf 7315628109) (lf 13872528070710125199416) (lf 3825606697)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 114912858300615) (lf 8657838145)) (node (lf 113811198713999) (lf 8855301943827497287824) (lf 16443482325) (lf 3547567)) (node (lf 118209782161559) (lf 106115288719529) (lf 53332555767837) (lf 3449251)) (node (lf 15100780697) (lf 56630687883271) (lf 199018853187658) (lf 131953073193006))) (node (node (lf 900812294115631238) (lf 26941189349415) (lf 62127843434513) (lf 3490073)) (node (lf 9731956873) (lf 7852204085) (lf 972895731106496662) (lf 3539279)) (node (lf 12416393367) (lf 3422904347) (lf 1843297) (lf 95667175669776)) (node (lf 1482921) (lf 7047094345) (lf 13577380161132188991536) (lf 136352327729216))) (node (node (lf 13624500363) (lf 1450033) (lf 132505178595473) (lf 3326247)) (node (lf 14161207443) (lf 11437260579666835947542) (lf 66526426767385) (lf 3473761)) (node (lf 10671579275) (lf 103915929829532) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 127005875314855) (lf 5302214667) (lf 203416228479026) (lf 1835104))) (node (node (lf 43431850270727) (lf 97318524526737) (lf 14430134419) (lf 3178809)) (node (lf 17044108140551) (lf 35737953558553) (lf 136903761928345) (lf 3342701)) (node (lf 10671579287) (lf 11806492703664705568816) (lf 13282196222757367775272) (lf 95668115193886)) (node (lf 12416524455) (lf 15906480331) (lf 136905641238745) (lf 12416524455)))) (node (node (node (lf 13355786375) (lf 4094042157) (lf 114363102478534) (lf 3260675)) (node (lf 96217938911367) (lf 3691421747) (lf 48934106587207) (lf 3260741)) (node (lf 100615985488007) (lf 136901614297241) (lf 15101305037) (lf 3219847)) (node (lf 12953264273) (lf 127008023060679) (lf 1941613) (lf 113261912113206))) (node (node (lf 2885804043) (lf 11142112670088899674126) (lf 53331750363153) (lf 3440927)) (node (lf 11879456909) (lf 12685058227) (lf 1777753) (lf 3342675)) (node (lf 7969822186296669536392) (lf 1414164371210584090) (lf 12987084341976316444752) (lf 117657408552976)) (node (lf 30239724216359) (lf 14564270279) (lf 132507057856689) (lf 126457662455886))) (node (node (lf 24740957921293) (lf 62126769446959) (lf 132505178546321) (lf 3457327)) (node (lf 7748434236364146507923) (lf 101717107957911) (lf 123709622509769) (lf 3359079)) (node (lf 33537050976269) (lf 4362592287) (lf 127558852591782) (lf 136349643374616)) (node (lf 127005875298439) (lf 13893197963) (lf 1675405039931916340) (lf 136355548954736))) (node (node (lf 25840603750411) (lf 132503030849705) (lf 7852433491) (lf 3359035)) (node (lf 30238650327059) (lf 35737953542169) (lf 9150593986187843141784) (lf 3457393)) (node (lf 10671595673) (lf 106115490054320) (lf 132506789404841) (lf 117658348077086)) (node (lf 11879653513) (lf 14027432077) (lf 136905573990584) (lf 11879653513))))) (node (node (node (node (lf 1204363) (lf 368683) (lf 44535523106831) (lf 778303)) (node (lf 96216999387275) (lf 132504104607917) (lf 14564368595) (lf 3350935)) (node (lf 47832446984199) (lf 94298575369917379513745432) (lf 1810587) (lf 3424627)) (node (lf 12953313433) (lf 14228750536) (lf 132506789159081) (lf 1294366))) (node (node (lf 13355901063) (lf 15906218155) (lf 1712209) (lf 3449251)) (node (lf 7600770206283894702214) (lf 417811) (lf 12617996333166656798742) (lf 3490121)) (node (lf 7895918115861830975622) (lf 136902151184537) (lf 123709890863261) (lf 3441023)) (node (lf 1008893188419813520) (lf 1035945575865450695) (lf 16108069068) (lf 136351656640566))) (node (node (lf 10403029131) (lf 97318524477583) (lf 132505178595533) (lf 3195173)) (node (lf 1204243) (lf 16443220149) (lf 53332287348761) (lf 3490135)) (node (lf 2080595979) (lf 4094074909) (lf 123709823844560) (lf 1179664)) (node (lf 56628540137479) (lf 14027399305) (lf 132506722107568) (lf 126458199326806))) (node (node (lf 112711552835723) (lf 35737416572945) (lf 1728595) (lf 3391797)) (node (lf 117110136348821) (lf 101167352135830) (lf 136903762043033) (lf 3539303)) (node (lf 1302559) (lf 4228309023) (lf 62129454243913) (lf 113260167282716)) (node (lf 3288670247) (lf 7315497035) (lf 66528306077785) (lf 3288670247)))) (node (node (node (lf 1543626759) (lf 11678351531) (lf 12322848423588720623630) (lf 8658034753)) (node (lf 113809185431687) (lf 7084346957107568115856) (lf 14832836821) (lf 3473729)) (node (lf 100615985504407) (lf 106115288719541) (lf 1663131) (lf 3252619)) (node (lf 15101075615) (lf 56630687948871) (lf 1117024664621220008) (lf 117659421818926))) (node (node (lf 40133852274697) (lf 15906349229) (lf 44535523123217) (lf 3383707)) (node (lf 10035244958226898321416) (lf 3825639475) (lf 119311441649815) (lf 3440975)) (node (lf 10330573011789929414664) (lf 4094058539) (lf 6376054863) (lf 83572547584016)) (node (lf 1008911880117485712) (lf 5436416071) (lf 62129722695729) (lf 123158187999296))) (node (node (lf 13624270987) (lf 96768768688270) (lf 114912858284177) (lf 3162407)) (node (lf 12013707411) (lf 31339772796967) (lf 66526963769417) (lf 3318163)) (node (lf 10537361555) (lf 106115557073053) (lf 1612345848116297798) (lf 100065759117336)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 203417436569682) (lf 126458870415456))) (node (node (lf 1171471) (lf 91882494582086001678942224) (lf 14430150867) (lf 3473719)) (node (lf 1237015) (lf 35737953558581) (lf 136904298930377) (lf 3391851)) (node (lf 10551960982613777399822) (lf 11806208975238779568176) (lf 66528037642313) (lf 131951865233436)) (node (lf 7046832169) (lf 7315496973) (lf 13872528070710125068344) (lf 7046832169)))) (node (node (node (lf 4765048839) (lf 3288703019) (lf 114912858300559) (lf 3162371)) (node (lf 96217938911371) (lf 8855301943827363070096) (lf 16443416725) (lf 3178821)) (node (lf 100615985488019) (lf 106115288719513) (lf 53332555702301) (lf 3506553)) (node (lf 12953297041) (lf 12027664488512367419398) (lf 199018853187626) (lf 136351119769646))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 62128917192781) (lf 3522845)) (node (lf 114908697059465) (lf 7852236853) (lf 118761685926038) (lf 3342673)) (node (lf 14563877015) (lf 1414164371881738282) (lf 12987084341976450695256) (lf 100065222246416)) (node (lf 1482925) (lf 7047159881) (lf 13577380161132188794928) (lf 1572928))) (node (node (lf 7453250302387237781643) (lf 35737416622125) (lf 132506252353741) (lf 3359023)) (node (lf 12013756563) (lf 11437260579666835849238) (lf 123709622509781) (lf 3490145)) (node (lf 711654513434574986) (lf 532543) (lf 128108608413863) (lf 123155503644696)) (node (lf 100617059360903) (lf 1486230763086635018) (lf 2007157) (lf 131956831289446))) (node (node (lf 25840603766799) (lf 132503030849709) (lf 117661972979858) (lf 3211577)) (node (lf 30238650343447) (lf 66524816023607) (lf 8265118743802991411352) (lf 3285391)) (node (lf 10671579279) (lf 12953559225) (lf 13282196226605859799080) (lf 100066161770526)) (node (lf 11342766217) (lf 13758980237) (lf 136904835801273) (lf 11342766217)))) (node (node (node (lf 10134610055) (lf 7315267629) (lf 936862535504150670) (lf 3293443)) (node (lf 113810124955783) (lf 3557187603) (lf 48934106488855) (lf 3293509)) (node (lf 118208171532423) (lf 106115288703129) (lf 15101304989) (lf 3416479)) (node (lf 15100747921) (lf 127008023109831) (lf 7584194637) (lf 117659958689846))) (node (node (lf 5033287691) (lf 11142112670088899641358) (lf 62127843385361) (lf 3473695)) (node (lf 114910844559501) (lf 12148170901) (lf 53332287348821) (lf 3359063)) (node (lf 1269787) (lf 1548349) (lf 123709890961617) (lf 123154966773776)) (node (lf 56628003282983) (lf 15638012103) (lf 132506789224625) (lf 131955220676686))) (node (node (lf 42333143965709) (lf 62125695688721) (lf 132506252353681) (lf 3506479)) (node (lf 15944596496403) (lf 101717107859607) (lf 136904298930391) (lf 3408231)) (node (lf 10478020865789331144716) (lf 516151) (lf 127558852591782) (lf 1245208)) (node (lf 819750800968704134) (lf 113263389532298) (lf 136905641074869) (lf 1966192))) (node (node (lf 43432789794827) (lf 106114751783057) (lf 5704933397) (lf 3391803)) (node (lf 47830836371475) (lf 66524816023605) (lf 9150593986187708924056) (lf 3482023)) (node (lf 10671595665) (lf 178126521466952) (lf 136904835915977) (lf 123155906297886)) (node (lf 15637815465) (lf 15906611405) (lf 136904768684216) (lf 15637815465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8e39f825f0f21 0x1f9612f826b0f15 0x1f9439a825d0e71 0x1f961e183868e6b) (w 0x1f9e21283bb0841 0x8f23f4c7350b71 0x1c8c36e47eb80ee 0x18e639186388dbb)) (q (w 0x1c5432d47ed8d12 0x15943e947ef8dc2 0x134c3ac47f18f9e 0x1fd639186888fe7) (w 0x1f743e884d30eb5 0x25422484208fef 0x1a4e31686928ff3 0x1fee37087150c79))) (q (q (w 0x1fce3ec87f30f9d 0x19041ba862b0d21 0x1ffe38a87128ffb 0x1c5437d48018d1a) (w 0x20162dc88038e26 0x13fa403c26b06e9 0x13941c348098786 0x202e391865689cb)) (q (w 0x1c4e38987150da5 0x14ea406c5ef0a76 0x15942f5480f8a5a 0x18bc39086089023) (w 0x204e39187108c5f 0x1b4440ac7230e41 0x206629d88178c12 0x19f240dc6dd0e21)))) (q (q (q (w 0x1104399467d8e46 0x18a4371481d8f06 0x1c4240fc5550dc7 0x20863048815902a) (w 0x19a232bc7f50cad 0xbb417348139026 0x20960fc858e9047 0x108c413c3f10fc9)) (q (w 0x20ae39186f89053 0x18242dc882d8e42 0x11242278386905f 0x113e31686428893) (w 0x2042418c1c30475 0x1cac3044805900a 0x1824316872c9067 0x1bfc31f46438c86))) (q (q (w 0xd143b748358cba 0x20e61c48422906f 0x14ea41dc0ef05cd 0x20a4212483d8882) (w 0x1fa62b287e89053 0x1dd441fc2090479 0x17a62f485b89083 0x1b4437c83750a76)) (q (w 0x114c21148438d12 0x211e090817a908b 0x1632424c2f705a5 0x170a425c3bf0aae) (w 0x12e2426c5c707f6 0xe1a427c3bb0786 0x21461dd83ab088e 0x1a22429c83502dd))))) (q (q (q (q (w 0x15e42e148558cfa 0x209e243882690af 0x15e442cc1d90ab5 0x1ecc3c5879b0f62) (w 0x139c2ff485b8f6a 0x1e6404b800890bb 0x218635f84a690bf 0x1b5a431c35706e5)) (q (w 0x1a4634888658db2 0x1aca358c6ff0d61 0x189c33646b38db2 0x219e0a880088cdb) (w 0x18ec434c71f0cfd 0xdfc31186a090d7 0x112c1c3486d8c9a 0x21c61cf841c90df))) (q (q (w 0x1822437c51d10dd 0x136c27247278e4e 0x21ce314865c89cb 0x1e4243ac68f047e) (w 0xb5a43bc7bb0146 0x11141c3487985da 0x1e1c29887cc90f7 0x1dec29887b890fb)) (q (w 0x14cc297877c90ff 0x554004487f90fe 0x1c8c334488182a6 0xb5c441c6890cd3) (w 0x221e3158670910b 0x18f4444c7150d85 0x1afa446c4a71117 0x19b431e46bf8e46)))) (q (q (q (w 0x16e43168702911f 0x190444382d89123 0xd8c3bc4887854a 0x1bfc394489386ae) (w 0x8fc44ac6090cba 0x22663168660912f 0xbaa44dc8890d5d 0xa9416c489d83b2)) (q (w 0x1e7c26287a6913f 0x1afc36848a18f42 0x18ae31586409147 0x1f4a452c4e70bf9) (w 0x229e3d087af05ee 0x191a454c35f113d 0x22ae0d886770e3a 0x6e2456c0a302f5))) (q (q (w 0x22c63cc88af84e6 0x1e62459c0a3049d 0xdfa458c8b104f2 0x188c32648b58d2e) (w 0x1c142e946238362 0x9e4457464d8c4a 0x22de2588424915f 0x2245cc475096d)) (q (w 0x25c0bd48bb8132 0x22fe140837c917b 0xdca460c2a50671 0x54c00448c390ea) (w 0x231e39186aa918b 0x232e20888c98da2 0x1f7a466c88f02d5 0x23463ed88cf8af2)))))) (q (q (q (q (q (w 0x1f7a469c6e10aa5 0x18fa46ac7990502 0x236620888d78d62 0x1b12469c62711a5) (w 0x129c2a988db8dc6 0x237e17685fc91bb 0x108c20e804f0149 0x129c0b8877c91c3)) (q (w 0x189c31486c30c7e 0x5c232ec65b0cba 0xd8c3ba46c3911a 0x1c54357477586c2) (w 0x23960ec855e91c7 0x154473c1d904a5 0x26c2118421075a 0x23ae1a2877291d3))) (q (q (w 0x18241b987f50e41 0x1fd61a2876c8e43 0x9dc2e282270499 0x15942a948ed88a2) (w 0xd743fe817091df 0x22ae455830a8ffb 0x5c215fc2bf01d5 0x23c61b4823f106a)) (q (w 0x12da479c8510b8d 0xf142c648f588e2 0xaaa47bc5c50b86 0x9e412848f98582) (w 0x5043b648fb839e 0x1b6439548fd8f02 0x5c2320c6410e57 0xf242e348ff8c86)))) (q (q (q (w 0xfc423249018786 0x240e21184250786 0xf3a482c6290df9 0x1192483c44d0af6) (w 0x17ca484c383070a 0x1fc42d988039006 0x24361d184229217 0xcae0d981b70655)) (q (w 0xdd2487c25b06e9 0x181c301825b10ea 0xe2423384b490eb 0x1c1e38a87069223) (w 0x170a25ac4bd0969 0xfec2d549138b3a 0x80448ac5c70b86 0x24660fd828e922f))) (q (q (w 0xe1a43ac1c310e9 0x1c7c335491b88de 0x1c442f9491d8e0a 0x47c08c8008923f) (w 0x248e21384229243 0x185a42ac8550671 0x432289258e36 0x17642f749278362)) (q (w 0x24ae38f87049253 0x2496c2090481 0xeb230bc6190c2e 0x45c00446198776) (w 0x14f2498c11d125f 0x9c211453d89a6 0x24d615283369267 0x186621286190841))))) (q (q (q (q (w 0x15242cd493787ba 0x24ee11182109273 0x19fc49ec71f0cb1 0x24fe15282d48cff) (w 0x250617a82f70eb9 0xa2c4a1c35506f9 0x251e0d981b5128b 0x1f524a4c2090f2d)) (q (w 0x10924a5c7c30a56 0x11341c3494d87b2 0x25460e18240929f 0x5ea316c62d0d09) (w 0x70c2aa468581de 0x255617b837492a7 0x255e220825f0b71 0x1aaa4acc5650be5))) (q (q (w 0x18a434746ab9056 0x200c2dc46298dfa 0x200e17b87788dfb 0xb52415c60712a1) (w 0xb524a8c3711106 0x233617d80f7119a 0x19124adc2810f05 0x1ae60d886b90e36)) (q (w 0x1bc2382c93d0e09 0x8a412746f18dfe 0x7cc127493d844a 0x257e38f86ee92bb) (w 0x15242aa49618cd6 0x2596245847692c7 0xcda4b3c31506f9 0x158c2a749698c5a)))) (q (q (q (w 0x21be28d886e92d7 0x224b6c4510a8d 0x158c2f9496f813e 0x180c40349718b8e) (w 0x96c3a148078c0e 0x8cc12e87958f2a 0x1e5639a879492e7 0x1ed24acc60312b1)) (q (w 0xf641c3497585f6 0x25e626b84dd12ef 0xeaa4bdc3dd0011 0x12ec25b897d877a) (w 0x166c204855492ff 0x189431386ef0dc2 0x82412086590cb6 0x5ea204c6070a92))) (q (q (w 0x1c5437046258a1a 0x1bbe1cf84248c4f 0xe1a4c0c399070d 0xa425d49838a3a) (w 0x123c1c34985804a 0x26260518420930f 0x1ed24c5c3990839 0x54c0bd498d8bfe)) (q (w 0x24860048921131f 0xa5a4c8c88102f5 0x209c25c4993836e 0x17140ff858c904f) (w 0x13741c349958b82 0xe8425d499789ae 0x266e27783869333 0x265a4cec29905d5))))))) (q (q (q (q (q (q (w 0xb142f1499f8a3a 0x260a4d0c5f90bfe 0x140c25b49a38a36 0xa540d98292934b) (w 0x15942a4854e8527 0x22de45b8510852b 0x162a4d3c5490f61 0x26a62fc85fd0402)) (q (w 0xa5c0fd81ff0bfd 0x26ae1288253041a 0x109243dc44b10f5 0x114420e49ad8146) (w 0x19864488660935f 0xb9c448c1f503c1 0x249434b49b185d6 0x249a34bc37f0002))) (q (q (w 0xe1a14dc29b0546 0x21b40d842a388b6 0x1cf4297873a90db 0x1e34297878e924b) (w 0x1f2429787be8f1b 0x26d630a87b69367 0x1c024dbc3bd0751 0x215443149b98db2)) (q (w 0xb54441837490ab 0x1e2403b87369377 0x14c407c816c937b 0x270618788ae937f) (w 0x17ba4e1c2a905cd 0x14da40ac609102a 0x21ac19d49c5902e 0x12da4e3c141137e)))) (q (q (q (w 0x223c0b849c989be 0xffc2d549cb85aa 0x741e08036939b 0x273e2bc85c6803b) (w 0x228e25388a30a75 0x13ae27884eb070d 0x954278c5630b8d 0x274618283750be6)) (q (w 0xa8a4cdc4e91335 0x8b44e642a388ae 0x6e24e9c5c70b82 0x76c0e88009041a) (w 0x170c2d2838693ab 0x5040b649d79202 0xe7c25d49d986c6 0x25764ae825293b7))) (q (q (w 0x2776211802111c1 0x277e029804b0841 0x1906304864102dd 0xb5236bc9b90dad) (w 0x222c0b8488f911e 0x10c42d9488b8946 0x2236446816c9373 0x156a4f0c367020a)) (q (w 0x14ea4f1c1d50afa 0x1cac36349e5885a 0x1822395c4a70c12 0x1c8c43047258e4a) (w 0x1a86350837e8e47 0x1caa363c6d90d8d 0x1cb2395c10506ce 0x182419e88618c5a))))) (q (q (q (q (w 0x19ce34a867293cf 0x27a630482d50e5a 0x12da4f5c19f0149 0x10724f6c4b3004e) (w 0x12ca4f7c4210046 0xeb24f8c9ed0756 0x26a24f9c41d13de 0x137c2a349f589be)) (q (w 0x2086410881093ef 0xb94173802503c1 0x27ee082816c93f3 0x153a416c82d0c11) (w 0x35417349fd8aca 0x156c0fa85fe93ff 0x7542ad4a018b02 0xdfa502c5811407))) (q (q (w 0xa41d4469b8d36 0x1582503c5590ab6 0x20942b043a38746 0x15e42fc48258ab2) (w 0x282e01084229413 0xdfa506c1f90b15 0x1c4c2f5469f8d3e 0x283e22c85c48e27)) (q (w 0x153c2aa81eb0aed 0x284626f89f083d7 0x1822465c8cb0a75 0x41416a486190c2) (w 0x218643083389427 0x12ca370c8e30dc1 0x15e42e048e3873e 0x285e0dd8550942b)))) (q (q (q (w 0x1e2418c83570f15 0x1e40b7478986be 0x286e1c484109433 0x5ba50ec2f506e9) (w 0x17f246cc07911b2 0x33c15f4a1f8632 0x1e561b58794857f 0x20424b7c09912dd)) (q (w 0x185440748118c16 0x241e1cd8906901f 0x212241ec6111079 0xd9c4fd484986b2) (w 0x21063ba884093f7 0x272a466c3671199 0x14a445149cb86ce 0x271e1b189c69147))) (q (q (w 0x210a46cc53311b1 0x25c4d548438c1e 0x187e30f80009357 0x2310c6210001) (w 0x1874000461b8c36 0x187632281b08003 0x6c2322c6470361 0x192c0d846478c92)) (q (w 0xae633382b88363 0xdfa324c69906fd 0x1a9c1dc437f8d3a 0x192e39686088773) (w 0xae2304c7290c11 0x1c5431942b98e3e 0x18c637f86308c67 0xee231ac6d90c69)))))) (q (q (q (q (q (w 0x1a5431b43b98db2 0x193e38d864e8c6f 0x191230dc71d0c35 0x1c7432446458e3a) (w 0x199e387869a8c93 0x191a000c6f70001 0x1bdc1bf46478dee 0x187e367861e86ff)) (q (w 0x195234ac6cf0d3d 0x1a1c33d46558d0e 0x188634386208cf7 0x27ea343c1f91095) (w 0x182c3f446998a62 0x1a7600188e88d37 0x153a34fc5310e55 0x16342e346a791b6))) (q (q (w 0x1b3e2d5822d0366 0xd141b846d9932a 0x1bfe1ff85c48def 0x15ae2b5856d10d9) (w 0x1c3e00280d51361 0x27ca38ac62f0d11 0x235c0b7471b87b2 0x171c11685aa8e3b)) (q (w 0x3fc310471f8b82 0x1cae0b881030e53 0x17ca396c71506e9 0x158c3f4c3751002) (w 0x212e2e285c104aa 0x1e421a871d081d 0x236e14c88228e3b 0x1082474c1f305c9)))) (q (q (q (w 0x18ac0b649fb87b2 0xe4c2084a219066 0x1c541b8407580ea 0x1c5607784b88727) (w 0x20ea511c0210011 0x175c2e7483b8532 0x1bae34a86ea944b 0x222e26480f91115)) (q (w 0x15ca44dc89b0941 0x27c2374c6450dd2 0x1bc41c4a2788de 0x190c50c4839894e) (w 0x28ae07c88fe9453 0x16e2516c579140d 0x17fa314c3750c52 0x36c3874a2f8632))) (q (q (w 0x28c61c484ba8e1f 0x12ca519c111096d 0x156251ac38908ce 0x156251bc39d0af6) (w 0xeec2e04a39873a 0xf142e14a3b877e 0x44425c4a3d8b8a 0x290614685c6947f)) (q (w 0xe44253800f0825 0x291608a84b89487 0x291e1f483e50815 0x102c01f800f0c41) (w 0xfd41ef4a498822 0x293621888189497 0x199e33386cb0a31 0x12e2365c34d0371))))) (q (q (q (q (w 0xf942ca4a4f8712 0x188c3764a5187da 0x295615f813c94a7 0x295e2b083bf0ab5) (w 0xdd252cc3a50971 0x35c1734a5b8d12 0x297e1e4871e94bb 0x29861c0857b0e3d)) (q (w 0xe1a531c4670ba5 0x17ea290c5230a42 0x2962532c2ed0bae 0x47c25c4a59823e) (w 0x29a61df89a094cf 0x174a535c8170a71 0xc641be4a6d854e 0x156401481de94df))) (q (q (w 0xaec1554a718ab6 0x774539c2eb05d2 0x138c25c4a75823a 0x1bc50d439d873a) (w 0x12a250dc17b0972 0xe1a07fc46b01fe 0x13641c34a778b06 0x15fc2ac4a7989c6)) (q (w 0x28e62bf8a3894f7 0x29f62ac83bd140d 0x13b627a84ed070d 0x282427ac4951341) (w 0xfe43f24a7f8af2 0x160c4d047e5891e 0xc9c2ff4a818706 0x7d416f81de9507)))) (q (q (q (w 0x17fc25c855d004a 0xe0c1e289a08abb 0x1c9c38385ce950b 0x2a262b18558950f) (w 0x17fa545c2c70bc5 0xfcc4fb4a8d8636 0x6d42f143f387e2 0x9c4db4a8f8b16)) (q (w 0x2a4e21385c49523 0x298254aca0114e1 0xc742fe4a978786 0x2a6e1cf85589533) (w 0x2a7620e83bd13e5 0x199254fc5df0bf9 0xe1a137c26f0c8a 0x15e40f04aa18916))) (q (q (w 0xac42ee4aa38b0a 0x2a52158c5cf0baa 0x180254ac5ff063a 0x1342104aa58bae) (w 0x192632486a2954f 0x1a8e13182690c45 0x15b62b681c10aa1 0x1072554c10502e1)) (q (w 0xfd42e04aab877e 0x253e223894e955b 0xe1c22685830e3d 0x262e226898a955f) (w 0x1c7a367c3f50d9d 0x1b3c4ca4aad955a 0x2ac6262853a8d9f 0xf642a785630e3d)))))))) (q (q (q (q (q (q (q (w 0x2ace21184210712 0x2ad625d841b0a21 0x5ea55bc9fb0e3d 0x166a55cc5110836) (w 0x7741d14abb8416 0x15641e48824957b 0x1c4e389853a957f 0x206253dc39b14f5)) (q (w 0x7cc0ef4ac1884e 0x2b161fd83869587 0xdd2563c5690391 0x1a2429d85f30b62) (w 0x1c9c31788650ffe 0x1b5c2dc45b19066 0x28fa36bc441107a 0x141420e44e589ca))) (q (q (w 0xf241de8558947f 0x2b2e23b85109593 0x272a566c39b147d 0x18b419d4acf81ee) (w 0xe1c1ff85c095a3 0x2b562bc855895a7 0x17fa56bc4451335 0x12545454ad9864a)) (q (w 0x2b7612a837c95b7 0x17ec56fc4910bc5 0x2b8e16385fa95c3 0x22402c5651009) (w 0x12e2572c02501aa 0x17242a74ae78742 0x1e9a574c8110942 0x142c2124aeb860a)))) (q (q (q (w 0x20a2285c9990742 0x26641d084b9090e 0x5140a3862095db 0x95c12c861c95df) (w 0x149c292838695e3 0xbf41b845258a8e 0x9640d845278682 0x91c5614af384ae)) (q (w 0xa0c1274ac38042 0x2bde13b824e95eb 0x4260a9810902f5 0x94a57cc09b0849) (w 0x260a57dc95d03c6 0x24ec1294983891e 0x3e43614afd84a2 0x2bfe14182508d87))) (q (q (w 0x17aa580c1d10ab5 0x28c2114b038ffe 0x2c1e464840e960b 0x13e627c838309f9) (w 0x13f612e85650fd1 0x1fa62f9881b0aa5 0x93240dc1f903c5 0xf9c2d94b0983a2)) (q (w 0x1b94359842b0816 0x1d5a215c6dd0df2 0x2c2e17a88a709ce 0x2c361d0808f083d) (w 0x1b3a587c1bb047d 0x12c2884a5f94be 0xf7420e84250fca 0x13d627a85f89623))))) (q (q (q (q (w 0x2a3e4d08a8f1351 0x2c4e04d80a10011 0xb5a587c899161d 0x175c17685cf123a) (w 0x12e248ec5f90bfe 0x158258ac4b315ca 0x14b43ea4b17873e 0x9dc47b4b198f0e)) (q (w 0x16fc1274b1b8366 0x1986330823e963b 0xa042e3884d08c1 0xfc61f88460963f) (w 0x2bf2590c119131d 0x2542591c009130a 0xd14303860305ea 0x26ee17a89ba92a3))) (q (q (w 0x22592c88506e9 0x9457e4b2781a6 0x6cc1084b298006 0x2cae57e8afb03c6) (w 0x2bf4014850f1359 0x2cb60aa81530012 0x2cae57d80511655 0xdc2413c8270845)) (q (w 0xd1417a8885910a 0x25fa597c6070c06 0x8644934b3188ea 0x181c30189ba8433) (w 0x2cce4408b189377 0x123c59ac3df0a21 0x2bf259bc4ff070a 0x7641744b3983ae)))) (q (q (q (w 0x11dc1fc85109677 0x156c2df890908ca 0xeb40ec82510186 0xf744d689890776) (w 0x48408b811d0012 0x2c644a580a302f6 0x2cfe29487cc967b 0xa944dd4b418faa)) (q (w 0x2d0e29081ae9377 0x14441fc84650502 0x30c5a081110962 0xeec051817b04a2) (w 0x252c1ee89ad1312 0x25044424b459632 0x1ea447586070c06 0x13d41aa837d0f6e))) (q (q (w 0x90c0da81f50a42 0x206c0f18511041a 0xe7c25884af15f6 0x28c0bd80ef0222) (w 0xf744d689890776 0x14a45a287cd0376 0x2cf458c894b0faa 0x22144908b40910b)) (q (w 0x2ca458c894b0146 0x252c58c80a302f6 0x2c644a580a3165a 0x2ca611385c2910b) (w 0x2c92596c281035d 0x7e40ef4b2585ea 0xb4a59ec5590ac2 0xd144314b41854a)))))) (q (q (q (q (q (w 0x2c2e58587a0968b 0xe844cc84870971 0x1f4422a873e9333 0x24325a3c25d04b6) (w 0xe942b0490d813e 0x19fe33f83369693 0xbac174830f0555 0x2d361cf8b3c9697)) (q (w 0x6d40fa82ab05cd 0x249a5a7ca7303c2 0x2cca0dfc1c5037e 0x71658c81750a16) (w 0xe5a285c399151d 0x97459246498c92 0x2cce1fc8464964b 0x2d4621284210732))) (q (q (w 0x22dc59287b70316 0x1e643af83dd0386 0x221430386030012 0x44408c80ef0b5a) (w 0x2c640e2817b023e 0x2c640e288470f52 0x2d4e44c823a964b 0x62c3db825d1375)) (q (w 0x1e8c07785ad16a2 0x22dc08887590f26 0x211c5a6800907ba 0x5ec590811f110a) (w 0x1e4e0e28b19164a 0x276a4ddc25d1439 0x209e1cf86ef104e 0x287624384ab1051)))) (q (q (q (w 0x166a32bc6570475 0x2cbc3db4b2587a2 0x2d44290818b0ede 0x44407787930eb6) (w 0xe640e288b71632 0x14f43ea4793884a 0xbec16b867110ca 0x14f628986070c06)) (q (w 0x19bc37185530fb5 0x17e4176856305ae 0x181c29e87e10bfa 0x109c1c48851092a) (w 0x44407787930ebe 0x2214423811f169a 0x109421084af1632 0x211c3d481c5116e))) (q (q (w 0x1e6229ec1c51632 0x22143ed87938386 0x47c5a6853d0f52 0x71458c8885108e) (w 0x2c6408c811f12f6 0x71658c81c502f6 0x14f61e483bf0971 0x25f20e2c1c51295)) (q (w 0x214625d84b70046 0x22de5a7802114e5 0x293a33fc67f0481 0x8c2b0497d897a) (w 0x25bc4a54a4f8042 0x258a4b7cb19038a 0x20ac32d89638c4e 0x70c0e2806f0412))))) (q (q (q (q (w 0xe243ed88850f32 0x5e44b784750976 0x20ae3d48b19038a 0x4ec27f83191685) (w 0x123c1cc882b05d2 0x11d455a84bb096e 0x252c049817902ee 0x20ae4b78b19038a)) (q (w 0x25be238848f096d 0x20ae4a58b171055 0x1a24597c8eb06e5 0x181c301880b1687) (w 0xd541be87b70f2a 0xaa40d983990a42 0x23cc0fa81e51362 0x12ec0f98ab512de))) (q (q (w 0x11d44ed81e103f2 0x27c04c882b0012 0x252c049817902ee 0x2d4644281c51632) (w 0x2d445aac23f0f31 0xd541be87b70f2a 0x7e40f988f30a42 0x26c415481b303ea)) (q (w 0x7940f0896f0732 0x11d44ed8ab50976 0x27c41581bb0012 0x5e44a580990126) (w 0x181c0e2806f02ee 0x71659f88851632 0x1f52415c93102f5 0x47459341c5838a)))) (q (q (q (w 0x108a442c2e905ca 0x23ce226871f077e 0x250a4a5c5790ab5 0x7840da81b303e6) (w 0x250e17382e5023a 0x13c24b7c44d0759 0x15242cb44f1884e 0xa944a84b198412)) (q (w 0x26760dd899c92a3 0xaaa59fc3bf0759 0xef41d64b51857a 0xdd4400895896af) (w 0x181c30183050992 0x16c02e892696b3 0x2d762c185c096b7 0x2d7e03d80850e65))) (q (q (w 0x2d7c3bd80770e75 0x71426f887e96c3 0x2d961c7841096c7 0x16e25b3c4310e75) (w 0x21447f4b69886a 0x10c4583853a96d7 0x5043b34b078c22 0x5043b74b6d8ef6)) (q (w 0x5043b54b6f8f06 0x2dce30987de96e3 0x1aba4dcc6111371 0x25a432548d391a6) (w 0x1eac042877892d3 0x2dde1af877696eb 0x93c126804b1445 0xd8c0c38b769447))))))) (q (q (q (q (q (q (w 0x2740044b77862e 0x2dee1b0878a96f3 0x2de25bec35f0f35 0x8345bc4b7f812e) (w 0x2de613b824d04a2 0x2e0601080a303c1 0xea25c1c4c50f59 0xe3c3d64b8594ae)) (q (w 0x7d41264b878f62 0x2e142b04b8983f6 0x2dde5bb87b6970b 0x5ea44dc89b0821) (w 0xd5c5bb4b8b813a 0x10cc22087be96ef 0x2e3e0eb8a72971b 0xcb25c8c9091311))) (q (q (w 0x14ea5c9c1af09be 0x181c302883d16ce 0x2dee1ab8b7a96cf 0x16325cac47510a1) (w 0xa8c2e34b978a7a 0x181421988ca9733 0x22e400448cb8c0e 0x211c5cec0971737)) (q (w 0xef459b4b9f8242 0x1ce418c84750976 0x24051809116ee 0xd5c0908847012e) (w 0x2cda5d0c881173e 0xef446587ab0632 0xbac06d84bb0712 0x2e5425e8b7703b2)))) (q (q (q (w 0x25c051812100de 0x242a59bc357108e 0x8c43e8859d086a 0xe04124806b0b8e) (w 0x36c27f880905d6 0x18144288b9708e2 0x1eec25e8b7705da 0xc3c0dc83190fa6)) (q (w 0x11842e24471862a 0x13fc2c78809870a 0x89c25d83bd0ab6 0x764175824d01b6) (w 0xdec1bb81b908e2 0x60418c830f062a 0x2e7c5d08b370f5e 0x24051809116ee))) (q (q (w 0x4844408847012e 0x844584447186ae 0xaec19681b303f6 0x2e54428c1d905d6) (w 0x28c04b8b7709be 0x22e4090818f108e 0x211c04b800908e2 0xaaa238c1211102)) (q (w 0x11d44ed490b81b6 0x2e561b08798966f 0x2e525cfc4190975 0x1453a447188e2) (w 0x75c15d82ea94eb 0x2e865bb8b7b065a 0x7d45bd809d04a1 0x2d2a5d1c31503f6))))) (q (q (q (q (w 0x11c45d18ba1000a 0x18944c24b4b8242 0x11c40908b4b0042 0xc645c78b7a9697) (w 0x48423880051696 0x2d2e1ab8b7c88e3 0x11c45bec35f0f51 0x2740fa81e288e3)) (q (w 0x2e2a5d1c24f049a 0x2a40bd4b8b823e 0x176c2b587da974b 0x18142f985ef0ad7) (w 0x15243d14ba785da 0x12dc4f681249753 0x7c01282509757 0x17f41e48a0c975b))) (q (q (w 0x28342ff4baf8bf6 0x2ebc2f184910706 0x2ece1c284609763 0x8425dac4310a71) (w 0x2e245dbc251009a 0x2e260fd81f50366 0x29822dac5650b69 0x151a5dcc3830546)) (q (w 0x11741c34bbb8546 0x2ef6245887a88bb 0x165a370c6e10a9d 0xb9c40d4bbf8412) (w 0x21b25e0c00501aa 0x1082017c02f005a 0x1e125e1c453012a 0x2f1625e84c50bfe)))) (q (q (q (w 0xd461a881b706a5 0xd4e3ea860d0fc1 0xb924dac9b50fa9 0xbd43964bc78632) (w 0x207c3044bc98c2a 0xa458a481f8a92 0xf142c74bcb8006 0x2f3e28184b2979b)) (q (w 0x2f4626284c90ead 0x2f443ae84c70fa5 0x1f14269875497a3 0x242e160890a97a7) (w 0x162a5eac4950bc5 0x1eda58ec3c5163a 0x160c4d14bd786ae 0xe0c1c2846297b3))) (q (q (w 0x2f445e987ca97b7 0x1d4c26387b897a7 0x2f7e16082e497bb 0x2f8625b890b05cd) (w 0x1f2a5f1c319143e 0x75c17484710632 0x5d40a981550012 0x69c13f824e97cb)) (q (w 0x240a880510096 0x287c5f081230236 0x2f943c2877d0632 0x2f9e25e84d3098e) (w 0x11c418c8bd10ea9 0x55400481d705d2 0x2fa63a5817502a6 0x11c418c8bd10f89)))))) (q (q (q (q (q (w 0x5d444081d705d2 0x2f9e5f48be70efe 0x2fa617380d711f1 0x1e1a5f5c5490aa1) (w 0xd8c5f38bed831e 0x1e1a5f3cbd716fa 0xefc4f84bef86c6 0x2e2c5ce4bf18966)) (q (w 0x20225cec121108e 0x28bc5d885e30b06 0x131c3af4809943e 0x2e745f9c7cd0faa) (w 0x63c25e8b7d17ce 0x20225cecbd717de 0xb041be81b9045e 0x28c12381cf03b2))) (q (q (w 0x287c0bd82e905ce 0x2f9e026824c9013 0xb945fac0d30555 0x73c0dc4bf785d2) (w 0x10641d54bf997ee 0x287c0908be097f7 0x131c3cb878f0f12 0x1d340c7879109a6)) (q (w 0x2df45ce8b7b0eea 0x2dea3c4c361097a 0x13943d6478f830e 0xf042ff87b5098a) (w 0x75c01a8381079a 0x43c25e82e9039e 0x17f45c187b48783 0xafc24684971466)))) (q (q (q (w 0x6140be83c1027a 0x1ebc08782e7097a 0x1e3c0c38b771696 0x1e240c4878906ae) (w 0xd3c36542bf97de 0x13965f382508783 0x1b2e228845f16c1 0x1e260ff81f904a1)) (q (w 0x1e3e59f8b1d0845 0x24523c8c38111e5 0xe3c45147978b0a 0x28ce1c284f691e7) (w 0x2862226c44d16b9 0x14c407f4a198a66 0x149e1ab852681ff 0x2c2a554c5311551))) (q (q (w 0x18445da4b0b86d6 0x2d7630a83709697 0x1e5a4ddc3591375 0x182c41047978366) (w 0x290e2978a429043 0x222a38dc3810e35 0x14c4361488b8a62 0x1c4e30687128d87)) (q (w 0x2e4a5c1c3591791 0x17642b54b938276 0x1cae298872a8ad7 0x212a27ec35b09f9) (w 0x183c4e8484b8c1e 0x2aa61b38aa893a3 0x2c1a5a5c52b1695 0x184c4dd4b078a56))))) (q (q (q (q (w 0x1c76299871c9377 0x1e3a27ec61309f9 0x1ec208478f92ba 0x2e76294838f0866) (w 0x55e001800502ad 0x1a125dac5f70b85 0x181446588a300de 0x2f2616381b88d0b)) (q (w 0x145428b822110d9 0x50c06f816102be 0x57e0bb824e8287 0x5862d0859f10d9) (w 0x206a195c32b06f9 0x6e2436c0290aae 0x1d1a5f0c5c5045e 0x8425f3c7c30866))) (q (q (w 0x93c02a8bfd844e 0x287a5ffc0a31312 0x1442c6884709ee 0x16ac1088381070a) (w 0x2f9c3ea4c01844e 0x63c2e28b9517fe 0x2ff25ffc4270316 0xdf2601c24d09ca)) (q (w 0x2ffc5f74c05861e 0x301e59f841c97ff 0xc54604c30f0371 0x30361c085aa9817) (w 0x154a5ffcbff17ad 0x45c4e14c0f871e 0x226e1c7889a9823 0x224c4c7c117131d)))) (q (q (q (w 0x300c2e14c1396fa 0x15542a781bb0ac6 0x104435786270a92 0x1eac1c78bff00de) (w 0x2dec4498c130146 0xd5c3d8860706ae 0x30540ec8b84982b 0x2dec24d8c130146)) (q (w 0x304e5be8893000a 0x7640bd80a312fd 0xb9c44280db01ae 0x45c60987ad08e2) (w 0x2df41ab8005000e 0x224a609cb7b1126 0x158c48a4c1582f6 0x129c36286e30aa6))) (q (q (w 0x181c1c78c1501de 0x7643d881bb057e 0x14442387ad041a 0x93c12881d70012) (w 0x2dec6098b7f16fa 0x26b260ac3571126 0x1eaa4b7c98912de 0x154423896f182a)) (q (w 0x7640eb800900a2 0x304c5bf8251049e 0x2df41ab889316f6 0x17f451984609827) (w 0x300447b85c5147a 0x63c0dc82c7122a 0xb7c087837d0316 0x9440ec8c1311f6))))))))) (q (q (q (q (q (q (q (q (w 0x3006127820d16fa 0xdf460ac2bd05cd 0x5ea60bcc0b0372 0x30065be88471802) (w 0x89c49e8a6f11ed 0x9440ec88fb049e 0x2df4600882a9833 0x2202415c3610f32)) (q (w 0x25fa600cb7d03ae 0x11c4173800901b6 0x20ac60082509837 0x140f0482b972a) (w 0xaf4600cbf70556 0x2402a896e983b 0x93c60b8c110242 0x75c0ec8c1911f6))) (q (q (w 0x60460c835504a2 0x3064605837d06ee 0x304c5be882b172a 0xdf40bc8c149057) (w 0x304c4158b7d061e 0x306c519880892df 0x63c0bb817908c2 0x7642c68319030e)) (q (w 0x8bc12685c3147a 0x28c5be8be1044a 0x20ac0488097013a 0x2026609896f0372) (w 0xea4519c1d90ac1 0x2c7a5f0ca3d1636 0xe3c3ed4b1f8b1a 0x1afc2508c158f86)))) (q (q (q (w 0x181c302853b0da2 0x226c3e74c17857e 0x3742338c1710ee 0x2c7c1c1800901da) (w 0x1f3460181d905b6 0x5e4238831917c2 0x61c0c7818102ee 0x25bc0dc880906fa)) (q (w 0x2df415f83610c0e 0x28c609806f17fe 0x20ac0488097013a 0xdf40c0835481db) (w 0x3b40da81b3062a 0xba2076cc1316fa 0x3b45ca480982f2 0x73c47b40ed97de))) (q (q (w 0x2d44171482b83b2 0x93244dc005003e 0x30342c6496f976e 0xb9444d8b26963f) (w 0x226e12884e505d2 0x9425dbc1d9175d 0xe3c34248099012 0x2fa65f4817a97c3)) (q (w 0x2ec25ffc0550c31 0x226c5db81d9058e 0x2f5c18c8a6f172a 0x2d4244dcb7d01da) (w 0x2d4617482e501a6 0xba2606c1b517ed 0x1445114c13976e 0x237630388dc982f))))) (q (q (q (q (w 0x163e2ad8a570b1d 0x3b41748c19862a 0x307e5be8bd71136 0x7c5938c1905c9) (w 0x2df412884e5183e 0x30665eb889b01da 0x10d4208838f0f89 0x63c5b3873f10ee)) (q (w 0x1bc15f83610c0e 0x231c432847117ae 0x15942f987110e2e 0x1c5e17682bf0c0a) (w 0xf4c2ec87ff174d 0x14ec583880d0da6 0x1ef421a818f0f9e 0x181c30287170e82))) (q (q (w 0xbb40378bd7057e 0x1b4441e87d28e2f 0xe3c20888c7031e 0x1f643e58745086a) (w 0xafc30387170f82 0x11c40378bd71136 0x63c46587d08e2f 0x1efc3e487d7071e)) (q (w 0x28c23887170e86 0xafc10a8bef0122 0x1bc60c8bd701da 0x2f5c5be8c0b04a2) (w 0xb9400f8b268e2f 0x9445be871705d2 0x189c574471789ca 0x104435787ff1112)))) (q (q (q (w 0x1f4c3e28435071e 0x181c3f8873f10ee 0x203603782bf06c2 0x5d40908be10f91) (w 0x232e2198b7d057e 0x1cca479c60511e5 0x6e2574c77f0346 0x15943f04b079822)) (q (w 0x2d943e44b678fb6 0x1fa25d3c6070f7e 0x54c45647e98c0a 0x1540048be1822e) (w 0x21dc605c989049e 0xd8439f84350f76 0x63c5be871703ae 0x21de2138bd70316))) (q (q (w 0x1cec605c0a31815 0x75c43b84310882 0x2f5c0c58b7d0e2e 0x302c5c64877884e) (w 0x109c43b87d10e86 0x2df438b81d701da 0x21de5eb818b031e 0x5ec60d806f174d)) (q (w 0x1c08b8be102a6 0x1c5c0ec87d703ae 0x14ec36888c716fa 0x3b45eb818f0fa2) (w 0x21dc3038605057e 0x2204465817a974f 0x7643eb81d70f7e 0x2f863a187d116fa)))))) (q (q (q (q (q (w 0x10943f388470759 0x93c605c05500a2 0x2e9c004809717c2 0x1c5c0ec81d701da) (w 0x2f5c0c5818f16fa 0x302c4c7800881db 0x7640eb80a3049e 0x306a4c7cb7d0e2e)) (q (w 0x1a825d3c117000e 0xee452484a108d2 0x10ac09686b30d8e 0x1fa42a988dd0dca) (w 0x1d5c3dd87c5071e 0x18143e987f10f9e 0x4b606382bf0c0e 0x1f6c1dcc56517d5))) (q (q (w 0xafc29d86d10dba 0x1a12215c6070c0a 0x1f043a2838f118a 0x62c003842b0fb2) (w 0x263c0eb8ba7025a 0x2f5c0c7818701da 0x1c5c0dd8b7d03b2 0x10ae43b82bf1136)) (q (w 0x10ac3e383b90f95 0x4b429d86d10dba 0xafc3038605174e 0x7640eb81bb1136) (w 0x61c0c78b7d0e2e 0x263c076887717ae 0x1a841f78142825b 0x2401c85d90c3e)))) (q (q (q (w 0x25c44088468287 0x75c0908c1b07df 0x1d40a1442b83b2 0xc1c21587b9071a) (w 0x1914332867704da 0x7b415a81b10c46 0x16e42d985f3043e 0x1b7448287ff11de)) (q (w 0x1b543698637118e 0x14ec38986db0da2 0xafc1b086070c0a 0x75c0dd835f06ae) (w 0x1f120a1c56516fa 0xfbc3e3426d8856 0x1c5c0ec81d70012 0x2f94423430796fa))) (q (q (w 0x50c00487cb012e 0x75c44d826d060e 0x2f5c0c78b7d0e2e 0x4b44c780ed10ee) (w 0x9b607789908287 0x1f043e9809711e6 0x75c15f87d90012 0x128a183cb7d03b2)) (q (w 0x172401c861f01e6 0xad43a980090362 0xe3c1ca821f03da 0x15442dc85b30be6) (w 0x18142b288ef1022 0x1b4436e86bf0c0e 0x1b4c3ff86d5120a 0x181c302853b0fb6))))) (q (q (q (q (w 0x7640eb81bb057e 0x9b446e40f396fa 0x1f3c3dd880d071e 0x126c18380f30fe2) (w 0x7640dd82bf0286 0x1c5c0c381d71136 0x263c076887716fa 0x4b45eb818f0316)) (q (w 0xe3c215876881e7 0x14ec36886dd11de 0x1dc43b687670ed6 0x21dc076898f01e6) (w 0x181c302818f0302 0x6ec5eb889b057e 0x3b65be871703b2 0xe1424484630a8d))) (q (q (w 0x46c59840f38706 0x50e04a8422825b 0x2e541b180ed0f0d 0x87e0ea8bf681db) (w 0x722136c1bb17d5 0x294c2ba43078ca2 0xe362bc85fa86bf 0xe5644281d70011)) (q (w 0x2df460883ef87ba 0x9d40dc88930f56 0xd5c0768b9504f6 0x22b416f82528857) (w 0x12264c489df00aa 0x224c5be811d1741 0x1ec42b287e88aeb 0x45c17588510376)))) (q (q (q (w 0x2df415f85750012 0x2ddc1768893172a 0xaec24483570f6a 0x6e40488b7d0626) (w 0xe24076827b04ea 0x10ac4498b95160a 0x224c39c87ab1312 0xfba215cb9506ae)) (q (w 0x9e41398b7d160e 0x3b413f87330e76 0x26241bd8363172a 0x10ac13f87330e76) (w 0x3b41b184410862 0xe521f7c427172a 0x9e41bd842b960e 0x3b45be8bd704e6))) (q (q (w 0x15944c64637972a 0x1e3c0dd83bd11ba 0x3bc3d6869d0f62 0x22b442388e704a6) (w 0x12244ef838900aa 0x10d43d58b051312 0xafc3d7818d0e72 0xfbc2138b7d06ae)) (q (w 0x12265ca80970006 0x1fc2332c637031e 0x6ec1de88dd145e 0x1f1434e878f0f9e) (w 0x211c473825301de 0x277c1c48055115a 0x10d43dd8b051312 0x122413f86650e7e))))))) (q (q (q (q (q (q (w 0xafc31b8003012e 0x109c5ca80ed16fa 0x10d43dd43ef87de 0xc3c17144898e7e) (w 0x199604d800885c7 0xfbe1b183ef0f0d 0xb92342c0a11265 0xb0417346d38552)) (q (w 0x7c57e47138bf6 0x1ee60ec858e8e2f 0x201237dcb030df5 0x3b412a82bf0c0a) (w 0x1bec2dc47e987de 0x3b412a82bf0c0a 0x181437e46fb87de 0xfbc0768255057e))) (q (q (w 0x20164e087b08dfb 0x2f5a406c11d14e5 0x2e540768b7d1382 0x214608b8a5c9023) (w 0x21de1ca8931115a 0x83444dca05052d 0x18644c488e70186 0xc0aa83dd108e)) (q (w 0x23763d580a310ee 0x1ebc0c68c0d052d 0x1eb45c287b111e6 0xba4001884701de) (w 0x90c111893b00a2 0x10141f782bf048a 0x2e542d68bef11ba 0x24ee1ab8b7d01da)))) (q (q (q (w 0x16dc20585910aa9 0x1b1448286b10dc6 0x5ec0dd80ef094e 0x181404b815504a6) (w 0x3b412a82bf0c0e 0xe3c5f783ef172a 0x263608b817a8b23 0x221400482471102)) (q (w 0x263c0028394931f 0x239c2c887b0931f 0x1eb42d688dd1276 0x263c04b8155108e) (w 0x2fbc5ca8b7d01da 0x20441ab87b506ae 0x1444200806c91bb 0x25943e183dd00ae))) (q (q (w 0x94c3ed8bb70b22 0x9cc003827f11ce 0x6043e685ad1022 0x2df40aa884711ba) (w 0x3b45f78b95012e 0x13dc5c88b848803 0x287c2fd83c90b16 0x90c02a82e511f2)) (q (w 0x1c001827f0802 0x63c0bd810f108e 0x25c0aa881104f2 0x16b407688dd17de) (w 0x1f02200cb7d172a 0x23943ec88f3126e 0x1b5448285b90ac6 0x1f4c451853b0712))))) (q (q (q (q (w 0x3bc0c784010f96 0x25c0aa884702f6 0xafc30386050006 0x2e54076825516fa) (w 0x10ac5f788dd07de 0x9cc4088bef16fa 0x3b45ca88dd04f2 0x25c0aa817a8803)) (q (w 0x2012215cbef172a 0x1bf42b1856510b2 0x10045be835705da 0x5ea2c8c0ed172a) (w 0xba41ca824710a2 0x2e545f78b7d0b22 0x228a215c42b01da 0x63447287af0712))) (q (q (w 0x158c2b282970f62 0x7ec19686fd036e 0x3b415f860505da 0x179407783ef0b5a) (w 0x1eb45ca810f0802 0x2fbc5be842b0242 0x6d4155459186ae 0x164417285ad0b1e)) (q (w 0x10ac08b84010bca 0x1be22c8cb7d17de 0x1eac2dc838f0e46 0x16443d88c0b0aca) (w 0xafc303860504a6 0x3bc1f780ed04aa 0x245ca8b7f0802 0x4843d68117023a)))) (q (q (q (w 0xd5c5f78b7d0856 0x1b562e485508b23 0x1be435f86dd0946 0x1ec43f485650b72) (w 0x1eb42c881bb03b2 0xd5c15f86070c0a 0xfbc5ca80ed04aa 0x10ac09080ef0802)) (q (w 0x1b522c8cbef16fa 0x1afc25186dd0376 0x181c21580ef0df2 0x1b5620086fb057e) (w 0x1d0441e818f0f9d 0x164413f8bef0daa 0x2df45ca80ed03b2 0xafc303870110ca))) (q (q (w 0x20f40c787f08dab 0x219436a85650e82 0x179415f86070e02 0x164413f8bef0802) (w 0x2df45ca80ed03b2 0x1bee2f28b668dab 0x95430286d50b72 0x3b40ec840107de)) (q (w 0x1f1236acb7d172a 0x1c04432883d031e 0x1cf43e385650b72 0x181c30281d90daa) (w 0x10041f78255057e 0x2fbc5be842b0242 0x3b45ca859104fe 0x305460582528dab)))))) (q (q (q (q (q (w 0x1f34253800910be 0x2e5415f83610c0e 0x48408e811701de 0x1b545f78b7d0856) (w 0x9542dc86f90d7e 0x163c30283ef01da 0x164413c85e50b5a 0x1b5420080ed172a)) (q (w 0x1b542c784010df6 0x10042f2859104f2 0xafe5ca80ed0b5a 0x2b5c1f7c90909ed) (w 0x163c5c28a1f1312 0x211c08782c114ae 0x1540288b3b05ca 0x25c0dc8253061e))) (q (q (w 0x2212200c1d90006 0x9cc13c84011812 0x10060ec827f0502 0xc4c1758575125d) (w 0x6e45be88850576 0xafc3d9827d04ee 0x10ae1ab80ed172a 0x156c5c285bf1311)) (q (w 0x15402888470aeb 0x10ac001809704a6 0xd5c0ec84010f66 0xafc5ca80ed16fa) (w 0xc3c0aa88768803 0x2df40768b95115e 0x24dc498442b97ae 0x10ac423817b023a)))) (q (q (q (w 0x2e542008b7d0146 0x232c0c787d08857 0x1f5c13f874302f6 0xa0421587bf0802) (w 0xafc0768b9517ae 0x10ae5ca80970803 0x45c0dc82a905c5 0x100404e82470012)) (q (w 0x9e41398b7d0856 0xb8e0768b9517ae 0xb8e17181550c6d 0xafc171895b1125) (w 0x3b61b180ed172a 0x944272801f014d 0xb8e19f88be857f 0x69a1b1cc030b89))) (q (q (w 0x108a200c45508a2 0x25b2215c2510d0e 0x24042c8c41d0a0a 0x18de2e386d90d0e) (w 0x259a36acae1145d 0x45417346fb8516 0x1ae03582308dfb 0x122c2f145a78b4e)) (q (w 0x123424582ca8e03 0xc9413c837c8597 0x162c1e28aaa8e47 0x20162a28a9c8fd3) (w 0x108a408c5650bd9 0x3d431048858052 0x232e26086a09127 0x49a46ec02705d1))))) (q (q (q (q (w 0xef44c348e5895e 0xba2479c4b70976 0x17fa497c021003e 0x49a49dc3c50786) (w 0x1cca4adc4df09e6 0x1914183496784be 0x261e58f8914860f 0xb924c7c11b05cd)) (q (w 0x161436a49c183b2 0x17ec56f85fe9493 0x2976192858114a7 0x15d2555c1211675) (w 0x239c1288afd00aa 0x29d40ec8b850146 0x2c0e56683868aeb 0x2c7e25985010839))) (q (q (w 0x1e72215c0a30855 0x29c2598c7bd0386 0x1c1411d4a718af2 0x258416947058ba2) (w 0xd942a481c3177e 0x11f43754961854a 0xecc0f7857707ce 0x15542cd85d50ba2)) (q (w 0x8244b0823b0aa2 0x1bc437188730a92 0xb4c335892b0cde 0x1bae1b281c3054a) (w 0x1d52035c21300d5 0x29aa4b0c10501ee 0x183440c4b778c1a 0x2d060768b4096fb)))) (q (q (q (w 0xc0108211049d 0x1d3c07c879e96ff 0x2d4c325496192c2 0x2e4622a85c696a7) (w 0x8625cac10505ad 0x2e8611f823b007a 0xdca430c0ed10c1 0xbd41b84ba784ba)) (q (w 0x7a415a81b097af 0x2f8604287ba856b 0x2f9612d80770ff9 0x2de1e380b70069) (w 0x25ce4b987350f65 0x2bd2396c2f70e59 0x1dc3be4bef8122 0x302e33988489813))) (q (q (w 0xba24f2c4cf13c9 0x76c1d14c0d8226 0x8f400881cc8747 0x540e54c198476) (w 0x156c3c4858e9837 0x18743278c188f13 0x1b4e3698bf69833 0x93a60fc6f10b2d)) (q (w 0x1ae42364c218136 0x308e0eb82508d73 0x1082572c3dd15c9 0x309e0448c2587ba) (w 0x17f2614c1470c2d 0x5043b44c2b89e6 0x215c1138914985b 0x2b46568864a985f)))))))) (q (q (q (q (q (q (q (w 0x27ca1c9c52d0725 0x158c489444d889a 0x244e28d8aae8a5b 0x1c6a618c26b16d1) (w 0x11444e74c33888a 0xcec4358172986b 0x40430b4c3781da 0xaf415d88be9873)) (q (w 0xf341e385c69877 0x30f6010881a878f 0x151a61fc0ed0c5d 0x11f42ee4c4190f6) (w 0x310e327861c8bbb 0x2e62531c5d714c5 0x3b44604c458b06 0x311e15288609183))) (q (q (w 0x2cce3f38b330841 0x275a408c60b1021 0xe3448a85ff0922 0x15541d985769893) (w 0xffc1c345778aa2 0x24d21ffc5c51202 0xa345c8493581da 0x9040b482d89897)) (q (w 0x30a60a28c28989b 0x3f461c4c4f8c3a 0x314628e899a9873 0x25a6076820912d1) (w 0x17762e885dd0ba9 0x1ae2629c255047d 0x1f430f46b988fa 0x25843be4c558102)))) (q (q (q (w 0xffe24783fe98af 0x8f262cc4510b8d 0x18541c94c5b906a 0x171c2d28a768727) (w 0x116422e4a778b8a 0x3176104833688bb 0xb942728bad164d 0x2ec262fc1d91676)) (q (w 0x318e5d78c618582 0x280a632c10b0011 0x6ec2a94a038402 0x31a61f385a298cf) (w 0x168a635c3d1083d 0x15944174c6d8dea 0x1c944af859a905f 0x73c5fb4c6f8a92))) (q (q (w 0xaf416182e498e3 0x2bce62a8af298e7 0x2fda2c3c587070d 0x27e263ac23f0376) (w 0x31de18c85790502 0x255263cc2f70ec5 0x20d4120495584b6 0x9443cc483582e2)) (q (w 0x1bc0dd823918f7 0x223c34c423984aa 0xe3c4a9488f820a 0x31f6177861c92a7) (w 0x8a6117822910ad 0x23fa63fc07911fd 0x1dc3984c8180ee 0x1f845f38ab09907))))) (q (q (q (q (w 0xf361e680349563 0x2e3439d84310e85 0x18bc344890e971b 0x123c1e484f6990b) (w 0x1d3a643c5fd0bf6 0x1d42575c94115d6 0x1d2a4bac94112ea 0x322624d896101f6)) (q (w 0x322e07c808502e1 0x9ee13d81cf04a1 0x225a646c25d0e41 0xbdc39b4c8f8386) (w 0xdc412d8c918e8a 0x1545254c9386e6 0x1eac03d87389497 0x325e1fc8460992b))) (q (q (w 0x1a8264cc6170de5 0xba228ac5170a2a 0x2db45104b0f961e 0x3bc5874c9b96d6) (w 0x2df2587c8ff0c96 0xbb41744c9d8882 0x327e11f83750376 0x2fda650c5790bfd)) (q (w 0x22541204ca383f2 0x32961a28730912b 0x329e307825d0e59 0x32a6578864f0399) (w 0x303a646c6131919 0x25ac2ff4cab8386 0x32b601e861e92d7 0x1f0263ccc790ee1)))) (q (q (q (w 0x188a657c79d05ee 0xd6c4614cb185de 0x25c621389709187 0x32ce2e1822f1229) (w 0x26e61c48a891371 0x1a5a544c2091649 0x8bc2e14b2588d2 0x32de11181b8996b)) (q (w 0x5ba65cc1c317d5 0x259c3c14cbb8282 0x32f630887de92cf 0x295608a8a550df9) (w 0x32fe0da81b70521 0x1cea33fc2090cfd 0x2862660c7bf04be 0x5043984cc38282))) (q (q (w 0x331e5b7825f198b 0x69a664cc810e79 0x1f02665c37d051a 0x1f82666c75309a6) (w 0x33463af8ccf89a6 0x334e3a98b6d137d 0x33563af84c70f99 0x5bc4df80770e5d)) (q (w 0x336620085c499af 0x1c9c47f88891071 0x20e640c842701f2 0x3e466dcb6b0f85) (w 0x20e61b087871072 0x20e264dc3611935 0xa240d34839898e 0x6cc0da835506fa)))))) (q (q (q (q (q (w 0x17ec271858a8513 0x59266ec319143e 0x337e1a7837d0456 0x69c478834f15b9) (w 0x17d42ac4add96c2 0x32d41be45f58966 0x155c4264cb5850e 0xa1c27f83870972)) (q (w 0x65c1444ce1946e 0x338e5e688e08513 0x3012672cabf0971 0x6dc14881a7069a) (w 0x2b542578a2e8523 0x21441a4ce78af2 0x2b740dc4ce98412 0x1f0a56ec2330522))) (q (q (w 0x2f1c0dd836119d2 0x12b45884ce981de 0x24242f18009143e 0x2c4601288e10522) (w 0x241ee80890ddd 0x263c673839f1622 0x27e40128ce90f9a 0x4ac29a8233178e)) (q (w 0x20fa588c3191072 0x2d840b8863f10e6 0xa342df88e119cf 0x48c257856119ba) (w 0x287c2fd82550f9a 0xaac15e82c114de 0xc6458880d305c2 0x3bc41c83610466)))) (q (q (q (w 0xdf41e081a69623 0x33765b088f104aa 0x3374674c1971935 0x3376077812b0a6a) (w 0x16ec1be83c119b1 0xe7c54d88e10b7e 0x20e409582330f9a 0xf6420e4ceb804a)) (q (w 0xdf42ab822f0b56 0x11541468c4b0b8a 0x312e0dd8cdd19d6 0x33a4095853515b9) (w 0x2a6a56ec1bb01de 0x8cc664839f19c6 0x30b45104cdd86c2 0x14244384ce3832e))) (q (q (w 0x2a6c55f84b3179a 0x2b7466e8ce3073e 0xb944fc80251896 0x3bc41c83610466) (w 0x2c5c3e64add9622 0x5c403b87469897 0x134c640874499bb 0xd843218cdc9903)) (q (w 0x74062464381de 0x18c40c8427083e 0xa1400483dd0112 0x33a466883610372) (w 0x190c671811b0246 0x4ac1b08add061e 0x7658880ef1072 0x1f0c29d84310fbd))))) (q (q (q (q (w 0x3bc1b08ce680c7 0x2b760a885108c87 0xe6425880090d9e 0x14ec289842711c2) (w 0x205c64080d30a6e 0x190c6258cc90246 0x14d41198ccb051a 0x3bc41c812b06c2)) (q (w 0x31cc602825505ba 0xb7606982ab05c2 0x48c0048c251935 0x338c06180b9032e) (w 0x31cc60282dd0522 0x7406982e10556 0x14d411980ef1622 0x7641c812b06c2))) (q (q (w 0x337c25d8bd5190d 0x155c06b80cf01b6 0x69c36a81b90556 0xba41738c630522) (w 0x1c4c36a40b98632 0x2d8444b42918632 0x95414685bf13ba 0xa415582bd14de)) (q (w 0xd841198aa3000a 0x30c20142dd8376 0x6dc15e85a914de 0x29e4155800900ca) (w 0x12e406d85090a06 0x1f3418c82e70976 0x318c05c81dd0aae 0xb9c174829105ba)))) (q (q (q (w 0x19629a82330632 0xaf46028255112d 0xba40dd82e706c2 0x32d40dc40b996c2) (w 0x11d40f084bb0aae 0x2e415587cd000a 0xba417388390466 0x8245a940b9803a)) (q (w 0xaf460282dd84aa 0x276c0f046438376 0xaac3e6800508ea 0xb9c17482330c86) (w 0x12ec2ab85c2912f 0x1406d822f03c2 0xaf415587cd06aa 0x2e4146819706fa))) (q (q (w 0x8cc17382e9112e 0x2e641c801d06c2 0x277425c8487129d 0x2cd244bc9db073e) (w 0x10542884b11962e 0x25fc5cb85c717ab 0xe140dc82871622 0x12dc1de84ff091e)) (q (w 0x1c06b80db0976 0x13fe53982eb000a 0x118425d85570b8d 0xa1c670838508de) (w 0x14d411988970372 0x290244bca370256 0x12dc2ab84bd1582 0x6e4670846f0976))))))) (q (q (q (q (q (q (w 0x225c09583610a6a 0x14d4095830f09fe 0x12e424389d6912f 0x6e40148985050e) (w 0x13fc44b81e1172e 0x8cc05c830f0f9a 0x20e400e80650a6a 0x2143e140b98256)) (q (w 0x205c6678062912f 0x20e400e806506c2 0x3392031c0b90256 0x1f340318817873e) (w 0x20e400e80650172 0x11043a340638256 0x17ca4ebc7df1032 0x290639387ff16ce))) (q (q (w 0xaac15e82dd06f9 0xba40dd81e1000a 0x1f7a16ec23305ce 0x2b063f08a419482) (w 0x18c16e82ed19a2 0xd8400e80650172 0x21c200ec8390256 0x2afc5e688e315ca)) (q (w 0x18e2c7839f1536 0x29cc45b8885169d 0x2e60da821e80cb 0x22643a380771259) (w 0xd8429a82890c96 0x6d45fb81bb0256 0xdf200ec01d062a 0xc5405c421f98a6)))) (q (q (q (w 0xc540da8a488513 0x20e61cf84b885bb 0xdf2442c62f123d 0x247e17289f903e6) (w 0x1e1a524c39f1051 0x15f448a401d803a 0x2b960d9828b0afb 0x26de01384af136d)) (q (w 0x504320c0770c81 0x64c0ce87730e8e 0x7600e83610ebe 0x28ba4e1c10b1385) (w 0x13143e64b118af2 0x32fc1638a6e984b 0x97c4168b689897 0x314e5d88bf6905b))) (q (q (w 0x7824abc56512ad 0x1dc65d4c818052 0x300660089f8990f 0x1b5a00ec01d0f0d) (w 0x1dc58746d784be 0x1b4455887cc961f 0x214c11e4cc98c5e 0x1d1c22087de90a7)) (q (w 0x333e61289d69997 0x13da4a2c1b31289 0x2a5c1488491095e 0x2c442bc838d15aa) (w 0x25ec45d84208523 0x12644bb8510952f 0xb9c2f080cf01b6 0x2a5c0a981171822))))) (q (q (q (q (w 0x271448384270a26 0x2f4c27c8cc91032 0x741448a750066 0x87a067c5350522) (w 0xaaa10fc899057a 0xa464ed864308ea 0x1c155821f0c95 0x5ec03782910152)) (q (w 0xb9c17481bb1102 0x29d411980cf0242 0x2a5a067c0ed003a 0x206210fc065023a) (w 0x87c076829197ce 0x287c2fd84bd0b7e 0xaf41be82c11822 0x6044a189471802))) (q (q (w 0xa4224cc01d0466 0x334440c44f999a2 0x3b427c821f084e 0x251c6008c110932) (w 0x33c00e82330302 0x1d6c26387c8819f 0x1d242638768843f 0x17860c0801c8933)) (q (w 0x250c65f82bd06f9 0x255c397464398a6 0x1fcc3fb890509a6 0x1fde4eb86090fc2) (w 0x241e36a8c4b0bf5 0x1b5e3a386d70fbd 0x155c24585f519a9 0x17f46258bf70bc6)))) (q (q (q (w 0x241c2b186d7097a 0x1f7a2fac0cf0466 0x33443a387e1193a 0x17d606780ed0bea) (w 0x3b42fa86430fed 0x14d411980cf0bc2 0x205c27c40cf803a 0x740c580ce8bc3)) (q (w 0x1f82067c01d030e 0x18bc40c871112e2 0xdec29a8bd30beb 0xbb418b831901da) (w 0x13c0544643819e 0x11bc47989db0a22 0x33840dc46d7870a 0x13fc440817b0dae))) (q (q (w 0x8cc321812114ea 0xc6418b830f0a6a 0x1b5e00e80cf062a 0x241e29a8bd313ad) (w 0x1b5c48381210bc1 0x33c18b831901da 0x28745e545e1803a 0x13e444889851702)) (q (w 0xc3c29a823309fe 0x17843218121062a 0xc5c18c801d01da 0x3b42f087f7019e) (w 0x33c18c83170a6a 0x1f0200ec01d0316 0x5ea067c74500f6 0x6405b44f98132)))))) (q (q (q (q (q (w 0x17861198972816f 0xce2321c2cd1911 0x3b419d433981da 0xcf6076833c8677) (w 0x20fa19bc0ed066d 0x14bc5b246d781da 0x20fe3098c308fef 0x2972389c3130e25)) (q (w 0xd645eb4891836a 0x14ae29589e4920f 0x16d24a1c58518ed 0xd6c48745b58c16) (w 0x255e3058956921f 0x3112079c48701e5 0xd9c44749718706 0x25ce2978c8a911f))) (q (q (w 0x25524ebc53113c1 0xd94647495586b6 0x27861b28ca693b7 0x279a4f2ccc712cd) (w 0xd6439649e781da 0x1cb62998b6a86b3 0x1b5252ec0ed15a1 0x14cc51446d58632)) (q (w 0x14a62948ab09453 0x2e5254bc3691899 0x3b449f4ab186ce 0x14ae306852a927f) (w 0x31721b3c3671425 0xf0c5424a1381da 0x2b4606d8bc0950b 0x25524b9c36912e5)))) (q (q (q (w 0x183c1ac49558c1e 0xe4e1ae839286b3 0x1fda396c3690e59 0xe0c5d94b658866) (w 0x2e0611381b896d7 0x328a5cac59d1631 0x2ece5cb81b5062a 0x63c5e0c01d0fa9)) (q (w 0x1d2403b8a2a9797 0x1e1c66b81410e62 0x1f341b0864b089e 0x2f040cd81a30342) (w 0x13243974a2b9796 0x3e44ec4bcb8e8a 0x30c635887f697af 0x1442622c4870a21))) (q (q (w 0x10d43fb4c4d809e 0x6d4638879898bb 0x333a63bc3151456 0x9fc644c7d501da) (w 0x323e66787d49917 0x28ac3cc8c8b06f9 0x3b45604c8b8fc2 0x322c18b8bd305da)) (q (w 0x28ac3cc8c770f72 0x1d7c0a089be9583 0x322e07687cd0f0e 0x3b4419862b0ee6) (w 0x63c0d0819b193b 0x1f82560cac11947 0x323a644c18b1912 0xf040768c9d033a))))) (q (q (q (q (w 0x2d421e0c7e11912 0x31dc1e04c8983b2 0x2f5c3b743c19582 0x2b063e4875b0f06) (w 0xf0263bcc5f0f31 0x22fc3cc43c19946 0x17d43ea4c8f862e 0x1f6c60a881e8beb)) (q (w 0x2f4c07685f4993b 0x1e6445f828105da 0x17d651583c1191e 0x8bc4c3c98711ed) (w 0x251c1bc8c8f91ee 0x328e1e085f506ee 0x328c1a6834f17f1 0xddc51587991912))) (q (q (w 0xf1c01a45f58bea 0x2fe64a38c8e878f 0x89c0538a4f1635 0x93412884e511da) (w 0x18de2008636991f 0x169431b8c9d0f99 0x323c0dd882b03b2 0x66c37d8c050372)) (q (w 0x1e6414081a30342 0x17d4515818f01da 0x1e436146fb8782 0x1d1c3af87c3182a) (w 0x1324647c7cd0f0e 0xddc6448bf8993b 0x66c3cc82810df6 0xdde51583c10bea)))) (q (q (q (w 0x1d643b68bd70f01 0x10fc34a43c18f8e 0x1bee61287d48beb 0x1f1e1408bf9117d) (w 0x24544c381f912dd 0x1d1c58787869457 0x1f540c781a306c2 0x285c1724b0f803a)) (q (w 0x1f7c12f8746942f 0x2c3c00e87d50346 0x1e0c1dc8780961f 0x1c561c4871497f3) (w 0x1922587cb0f0f31 0x167c21f80110bb2 0x23fc2e889fd0aa2 0x15242da8b690b72))) (q (q (w 0x1f6c5b387870e8e 0x1be424d80ef0242 0x1f7c39386270c5e 0x2faa21fc7251256) (w 0x6ec612c7db16ce 0xaa43ef843f14e6 0x9fc12a83770532 0x10fe3938627115e)) (q (w 0x15441d986a5072d 0x207c63f807315de 0x189c3eb87430a92 0x309451088ff0e4e) (w 0x3bc09081bb17f2 0x126c21f82e705ca 0x1c9c3138b0f04fe 0xe5e3f0837701da)))))))))) (q (q (w 0xb8406d8a310aa5 0xaf45fb82ab0376 0x3b43938627142e 0x1f7c3ed8b670a92) (w 0xe5e1cb837706fa 0x1e1a21fc4710ee9 0x12e4077812113b2 0x27f40cd83890ee6)) (q (w 0xddc66885490faa 0x189c325844f062e 0x3b452084bd0e4e 0x1f6c3ef839705da) (w 0x3978fc2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,7121267441558950232111),(23,25390246351217788077613065),(49,74962256293712114732040343),(50,69520909405721580576882834),(53,4787153802823830214726680507973770),(58,100949106390483070995275783),(91,114910240563337),(92,127005942538409),(103,9150512881256066572303),(118,63),(121,8855450582408893153424),(127,1540278906014392339),(132,87421443268750),(150,8486470661088258187398),(161,936862535235526801),(171,86871888846983),(175,792729753094447259),(176,4169455099202062680104),(216,222104838832168),(223,31131758528153741401669642),(226,1835103),(245,891425031574052344718489616454),(268,18438037404183536125165574),(271,8855401009271242760281),(276,1121528813870096557),(284,3288653839),(310,196823789404263),(311,33851841631294956146851856),(317,824254950418817166),(324,127006546518185),(328,62264992948960715774558270),(329,1080969475564880016),(330,1612355194636263494),(333,2029371555880986820614),(337,132506252378321),(344,13726043988679308509266),(346,1819518574713471015),(348,126034796609696959604080660),(351,62266173752288553118916752),(357,7859263338288086687922),(366,1121528811319910569),(369,1085473625417834557),(387,16322417233370934451429382),(405,74960522106096258035064984),(411,172627352502314),(412,172627352502298),(413,172627352436762),(414,172626681348122),(424,12886450332),(425,16644833409),(428,544987236320862256),(431,36271648864101102147436584),(433,1085481871218172070),(435,11437373169657520209951),(443,9150548936995348938846),(447,220457719136328),(454,1121530463808970936),(457,436884902009831455),(458,6789226074074862731402),(459,74962256289196418865823838),(462,1121523315238314134),(465,127007485976711),(476,1612355194636263462),(480,708171223601783476480765640798),(483,8892123369431062618246),(486,1049431081818857606),(503,594278926709731764407953981584),(504,8265082710607321956496),(505,1121520016703463627),(511,1085489020795486384),(512,8892272009660182266008),(516,3800457164582631555086),(533,74961997935707891241967775),(543,118209916551231),(548,116562259992721),(550,616566986052650306674447999178),(551,3547423),(558,132505379938449),(580,8265069165717538734161),(588,7895909108658951888924),(602,968389381894357081),(626,96768768655499),(629,123709622419609),(630,136903761952921),(632,132502963167313),(634,136904768725208),(636,932332544376094859),(638,36574175471422335386845231),(639,337600155522736100118628841719534342832278),(645,616566683599771424287880765639),(650,1837521980522823709),(656,14832697501),(658,1013428677374443677),(659,1441222253865246745),(660,106394622638968623977996375),(661,1585333595798102089),(662,132502963200105),(670,128107534688406),(686,75264192600711142965821614),(693,8486047273789782851628),(694,13208413748962376736809),(698,8892371092701952991391),(699,891425031574052344718489354278),(702,1085494515601866921),(707,1085495617529675945),(711,1117024664486740134),(712,8892344072205378379974),(723,4868283441238436891917220618305674),(728,2596448044912654372142095438168120),(730,13577348635934797389872),(750,13726043988679308247090),(752,1080969473349263407),(756,911162559004888571988586995760),(762,14942371652647554482193),(772,233105055793214),(779,213856219643910),(780,8486466158039661658246),(781,216055242899462),(782,213308745809960),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,116009148268686),(787,3449191),(788,316946806048744554688426737712),(789,3514655),(790,3547451),(791,227057741840446),(792,3481873),(793,3449113),(794,3514649),(795,337600155644455320773339685756064943538328),(796,3383583),(800,38689094494803008487112721),(801,711652309847171095),(802,216057524879400),(803,220455571390504),(804,25995004526041467670028294),(805,237503102304318),(806,229255959691314),(807,3186983),(810,3350823),(811,11843088944889862635558),(814,6146099995999308540232638037934094),(816,2596428235151315378489095767769102),(818,932341339932188806),(819,418880949934686236),(820,3383607),(822,3449143),(825,3547447),(829,3350841),(830,3383611),(831,2287666508608571752462),(834,936862533691826311),(835,136355079839911),(840,2892097),(841,3547457),(842,222656742391880),(843,3099395317538511470598),(844,1288077325875011610),(845,911181903773496907051444265040),(846,64685206127272410331078795),(847,4722762847470307696671),(848,224306009833544),(849,1842034374364004401),(851,1544791853705740358),(853,3023183),(856,3481935),(857,3514703),(860,35364253437535940730224658),(863,3383639),(865,26599578080276728162492430),(867,3514711),(869,8892344068353730928655),(871,9150670554527931392200),(873,101167352037523),(874,1121523863517585588),(875,166029477404686),(876,9150670554527931400392),(878,3383655),(880,1508763056686776390),(881,3481959),(884,33853797224871843798024232),(885,4427723037477165260847),(887,1040449725315760270),(888,3481963),(891,11806492703664705568797),(893,123159664599129),(894,968375087236792473),(895,1085489020191482032),(896,16443400372),(898,287231710084410253704163573798),(899,3449203),(903,1035943925054292115),(905,1121523862846480534),(906,118761684787223),(907,788221204389511303),(909,1035945575999725773),(910,34155069322977379661070353),(911,132506722107596),(912,4722789856972907184176),(913,1121502422705234089),(914,228707009282110),(915,230906032537662),(916,15089828482505968271366),(917,123623216985053249499414538),(918,576504186167091222),(922,864786795631353905),(954,11678236735),(964,9150666051475844939918),(966,963883581632667694),(967,576949579437753854169768378502),(968,132505044328590),(969,95664424280103),(970,1080959577744744497),(971,136905372336297),(988,9150666051476381884584),(995,74962293182684566352421020),(1009,8264925050529462878257),(1010,14832836817),(1011,113813011112078),(1012,8855486620551492485288),(1013,91276186993368266130579473),(1014,2629919),(1015,2941231),(1016,9150621011627119288416),(1017,9150621011629736509529),(1018,1035913683047817277),(1019,12322888959833724805134),(1020,932357836364963985),(1021,2941215),(1022,316941062212147251711515475982),(1023,3449209),(1024,3088705),(1025,7084261359569871495198),(1026,8486515703133926711498),(1027,11806425166163170754577),(1028,6789226074625692450975),(1029,3383599),(1030,824250001945411719),(1031,12986944725439260139551),(1032,13872496542763753201720),(1033,3088695),(1034,38690090862203211029659704),(1035,9150666051478529630358),(1036,4722803383716452892734),(1037,1049465169229701254),(1038,8855148803293056737310),(1039,4722830405313009008678),(1040,36574286196931022201487422),(1041,100617260548153),(1042,1117024664487002310),(1043,1040449725315334286),(1044,977397681265098894),(1045,74962293209700666021634215),(1046,316946806048807612779791245329),(1047,316949224232528776009104212016),(1048,91277699689437103546294314),(1049,235304079048766),(1050,232751467470038633439092195342),(1051,1080949679992610877),(1052,1040450275608486038),(1053,101167351095319),(1054,12987016787982040104977),(1055,13577312602188029632529),(1056,11142617133720371707918),(1057,8356652372349728772538716756885552),(1058,1013423728900579470),(1059,968374535870169230),(1060,11437526296992653131814),(1061,596758433233301074223645048888),(1062,132506722082992),(1063,118211527385238),(1064,828762947421692051),(1065,232751467506954641783671439374),(1066,38688024583653881433948186),(1067,1121528814205984944),(1068,127558852468911),(1069,58032867064539128332206126),(1070,1121523864993988761),(1071,716152614698401838),(1072,576512433376870426),(1073,1441222253865304112),(1074,3514721),(1075,86322065850502),(1076,3416379),(1077,2580767),(1078,128106460790951),(1079,123709890896079),(1080,1040449725382910154),(1081,3481903),(1082,255044362479333145473217339406),(1083,7637780809464249835658),(1084,11437814525719537303574),(1085,123709286916303),(1086,14362591327),(1087,117661569892447),(1088,10671579270),(1089,2629943),(1090,38690090808160015501213752),(1091,1292567181607092246),(1092,3449175),(1093,36573216146140614382264334),(1094,232759326963731768409197854742),(1095,3209985700644520189978),(1096,136904701386921),(1097,15089576277628300705802),(1098,38689094494803009225408526),(1099,113252852031503),(1100,3547439),(1101,616566683636556808449707835536),(1102,1040432131183337622),(1103,1396149973036613654),(1104,9150593984536427307062),(1105,38689205292383034577305622),(1106,1121530462063755417),(1107,9150593972441799458873),(1108,170427993604118),(1109,36269877760486248263516184),(1110,932341340804694166),(1111,106114953126063),(1112,106114953125934),(1113,932341891634380959),(1114,213310893555784),(1115,8486326528305781686415),(1116,118761685434515),(1117,932332543839166598),(1118,788217356300238987),(1119,1085473625686343855),(1120,172627352543258),(1121,38688024574640084908032014),(1122,87421577412742),(1123,3383631),(1124,2892111),(1125,15052944032347686764569),(1126,36572035410387666129330190),(1127,136904835915888),(1128,136904834941030),(1129,1508763056686546982),(1130,106114751266862),(1131,2744607),(1132,24181431293142290460262417),(1133,100615380738099),(1134,896317493198766215),(1135,136905573990457),(1136,62871780463815627174445190),(1137,1040450275608510671),(1138,65591568229887283272237190),(1139,1040432130981970062),(1140,828762948696940713),(1141,10469515325),(1142,8892344067255361183910),(1143,13208413754460270542886),(1144,28411527860064937010446350),(1145,995413729243398294),(1146,972895731307430035),(1147,9150670557827942449320),(1148,16443138194),(1149,869295345141883022),(1150,1035914786183626779),(1151,4722789855321559056398),(1152,132505715417264),(1153,72543814295617704243101838),(1154,3481969),(1155,11806492703664571342873),(1156,1080987070167130256),(1157,16443400371),(1158,1040445877024710791),(1159,11806492703664302841873),(1160,972895727079022663),(1161,9187564039927443873996),(1162,132506721845420),(1163,1085469226834428073),(1164,7084382987553988771984),(1165,118211661627592),(1166,5050894460773104542368099266248726),(1167,69520355917831526730317998),(1168,968361340589654150),(1169,113812742193233),(1170,963883579619401744),(1171,1918659564040838266886),(1172,13872528070708245995576),(1173,3416435),(1174,1360121175480778766),(1175,101167351849095),(1176,100615985488010),(1177,936862532081139847),(1178,172627352543274),(1179,8486466158035635101830),(1180,199018517446698),(1181,136903225057464),(1182,103915594293390),(1183,170428060852246),(1184,1116976274834137143),(1185,75264524651099022461124785),(1186,8892199939423237120156),(1187,1085473625417785500),(1188,136351119769643),(1189,136905372786854),(1190,113813212414094),(1191,132505379938511),(1192,3505174138219110014998),(1193,108202661326189092844003375),(1194,11806461178466844139537),(1195,111225640025575111036100625),(1196,113643491664804369251631160),(1197,75263934283211826116313222),(1198,96218677321870),(1199,3416427),(1200,963870386016215063),(1201,231454110433318),(1202,134704537428114),(1203,8855148803289835233310),(1204,576512433376870447),(1205,108208048306936699987705926),(1206,1085491220020134095),(1207,96768768704678),(1208,1121528813467541680),(1209,10551929466763308425241),(1210,1116998270905163831),(1211,116562125742280),(1212,1013429227600077003),(1213,113813077770374),(1214,118207567044679),(1215,8486470663288824971398),(1216,968390482010407111),(1217,123709890961608),(1218,118211594215559),(1219,9150670554525783654568),(1220,936862535503962271),(1221,1085485721589465289),(1222,824246153319178382),(1223,968375087236792467),(1224,87421241901190),(1225,8855301946026721869968),(1226,9150670557827942711496),(1227,123709622509772),(1228,968391031765778567),(1229,136904298930380),(1230,100615380688935),(1231,123709890961623),(1232,136904768684244),(1233,15101305032),(1234,121510532145302),(1235,126456722907200),(1236,9187577558973267247304),(1237,5050914267817201515230301978230923),(1238,932356186829086879),(1239,1085491219147604166),(1240,8486326530506415587462),(1241,1080981572138434655),(1242,15033958529),(1243,119310837670039),(1244,111229698309274075916787783),(1245,11806425149669825175577),(1246,6715398548333900587023),(1247,10551929457416385806361),(1248,1040432681274720431),(1249,828762948898070675),(1250,4722803383716721393726),(1251,3210003707894929006617),(1252,1121520016703504534),(1253,28411823044005510452002830),(1254,15906611372),(1255,1121528813870252208),(1256,7626978365443625745080110658600985),(1257,132506722214096),(1258,8523206506205483950226),(1259,3247018808627060531226),(1260,1288081172555079702),(1261,38689426680315922522431502),(1262,62871780463815627778539664),(1263,114363102093451),(1264,4464621024277013389359),(1265,132506654793897),(1266,72541379050645752696397851),(1267,576512432705716250),(1268,38689094494807957900247062),(1269,68008497531913405362946182),(1270,118761685926023),(1271,114363102478471),(1272,8486475169637500305608),(1273,8486466158589753508040),(1274,75264635363109005894017224),(1275,1121520017039089872),(1276,8486331036855090659496),(1277,114363102503054),(1278,13208413754460270772294),(1279,950360688727310483),(1280,136904701575337),(1281,127006009647273),(1282,136904701305001),(1283,1044962121505947848),(1284,1121530463808970968),(1285,936862535235461255),(1286,1080992019110232231),(1287,1085497266327126161),(1288,75264118786712700272099528),(1289,172627352502319),(1290,1121528814205984976),(1292,10551893428619366842385),(1293,6774859662702258768415708425093199),(1294,977399330801049742),(1295,1121530462130938039),(1296,4722789855321559089174),(1297,792729753094414482),(1298,203426093613138),(1299,8486475169637701632200),(1300,4722722301327148531729),(1301,9150670554525783679148),(1302,9187564043225508987080),(1303,1121523865061171383),(1305,127006882062511),(1306,118761684885575),(1307,132506655056073),(1308,136904701567177),(1309,132506990485703),(1310,132506990485680),(1311,121509995208902),(1312,5030631862442428786982154953801784),(1313,103375480398456633684475911),(1314,972895730301067417),(1315,12322848430735546228806),(1316,8523373161384681005198),(1317,130305953980587),(1318,38689795628729638756933694),(1319,15503319175),(1320,199018182058061),(1321,136904768422068),(1322,534855084556336815274632355976),(1323,15503794342),(1324,1040450275608092807),(1325,15200693613227263066160),(1326,576512433376804890),(1327,74962293182697762102804683),(1328,132506654998729),(1329,203426094538802),(1330,136904767873081),(1331,972895730300870791),(1332,1121515068699779271),(1333,4722803383716721328190),(1334,203417436438547),(1335,1121502422705299632),(1336,9187564043223361241256),(1337,100616455241874),(1338,127005875232903),(1339,9187564032779745624237),(1340,136903762043084),(1341,136904701501641),(1342,1044962121707339982),(1343,1121528813870358744),(1344,136905372664009),(1345,1121523865061171353),(1346,16711819465),(1347,4722888954308798857278),(1348,199025228529711),(1349,16443408573),(1350,1121523865061089449),(1351,9187559539076260069576),(1352,977398780709626007),(1353,132506990280785),(1354,9187523510828996608153),(1355,6288294709540321106910483858055195),(1356,1121530462130856089),(1357,127558852731087),(1358,8486479672687237652682),(1359,1121515068766748853),(1360,134704336044232),(1361,9187564044322335940742),(1362,1121523865061097589),(1363,936862535503929483),(1364,1288077325875011598),(1365,8523364137141049614495),(1366,132506722107595),(1367,1121528812595175628),(1368,11437373169657520111647),(1369,108207753123015370616922210),(1370,66498853124626031253307535),(1371,1085495067505451150),(1372,66498668643670097564745878),(1373,199018181902347),(1374,127007486042247),(1375,1117024664487141574),(1376,708174245916332513053702488158),(1377,100067437764751),(1378,130306356682952),(1379,727942899128487870845396770822),(1380,15503925449),(1381,8117531279314249793682),(1382,1040453023917793481),(1383,28411823044005510452027406),(1384,8597218682273772396691),(1385,8892375600151817486536),(1386,136905372786886),(1387,1121520016837714127),(1388,1121523865061171369),(1389,16443482301),(1390,990907380299702411),(1391,16443449524),(1392,1121523865128206516),(1393,1121523863249158325),(1394,132506654875817),(1395,972895730904776839),(1396,869281595943796752),(1397,1116992773347090489),(1398,968387729405624455),(1399,224852208476166),(1400,1747432393037717551),(1401,19646963250823612227272719),(1402,1085463728873414798),(1403,1085463729074946190),(1404,932356186829086859),(1405,8486322025257252274310),(1406,96218408665226),(1407,1085463728604979342),(1408,127558852403369),(1409,8523391174133654610124),(1410,936862535235526815),(1411,6789226072426199376019),(1412,1040428282691272873),(1413,67707852753721205614714937),(1414,7933036814230610911367),(1416,9187564043225643098295),(1417,113811198722191),(1418,972895730300936330),(1419,127008023109798),(1420,199018853228591),(1421,9150670557827942441133),(1422,70428415436174596618125454),(1423,8154433776310594166982),(1424,118208171499662),(1425,7933045803833921486986),(1426,26297199078447575642226694),(1427,98416425255046),(1428,1085495065357689003),(1429,8486322025256245641350),(1430,72846045570359781437407376),(1431,11806618839089089593392),(1432,8486430115490425069607),(1433,72543814313632103021019278),(1434,8117513261617339646090),(1435,1040449725315334291),(1436,824254948606820487),(1437,1040432681274695830),(1438,1040440377788973190),(1439,1049465171377447046),(1440,170428060852262),(1441,15200819748651647090736),(1442,1441222253865205789),(1443,67707557569739948162424879),(1444,127008022773895),(1445,1585329197751697487),(1446,8523364149785366216838),(1447,8486326528305781686406),(1448,103916198355110),(1449,38689094494803559316799526),(1450,11142617080943813640206),(1451,1035947225669755014),(1452,299615645461923308781659619353),(1453,15717511525130361974661126),(1454,11806353092076257116216),(1455,711647911263723535),(1456,927828394320977935),(1457,1121515618052587615),(1458,100949106403997718168084494),(1459,136354877808745),(1460,111225898279992691517685777),(1461,1008923428546789520),(1462,927828395126538267),(1463,1080950782457413659),(1464,1008892084880662555),(1465,16107184193),(1466,7600923336362504347663),(1467,4464548966684787605566),(1468,8892118868581690892434),(1469,12886327359),(1470,4464548966684519170110),(1471,792729753228730503),(1472,130304208887976),(1473,3579091724402445123609),(1474,1040449175492542598),(1475,8486466149785069477952),(1476,12416573609),(1477,968370137823658119),(1478,1080977169931051089),(1479,824254949143756935),(1480,1085495067438088337),(1481,537330963897042314827213799568),(1482,199027510272047),(1483,9150634525731381903510),(1484,1085495068646342832),(1485,972895727079473286),(1486,100949106403997718168330257),(1487,7933045822529712865423),(1488,50179614501320403205255507223513284614),(1489,69520060742900351029821599),(1490,510083890325488161882828259462),(1491,96718788444595699803717679),(1492,126456051818550),(1493,65289927304997658451706002),(1494,96768768532615),(1495,9187577558973266985127),(1496,9187559539074112323751),(1497,74961998034791482231546006),(1498,9187564045974489211056),(1499,75264635363083714307678375),(1500,132506655137993),(1501,1085491220020134100),(1502,1103505617925578959),(1503,199018853187631),(1504,8265010640363866275887),(1505,1013423729169260689),(1506,70124486651089690659840030),(1507,1121502422369714342),(1508,134702859387048),(1509,9150269686874108518416),(1510,1117024664621293736),(1511,121510532145350),(1512,1117015863091470423),(1513,1117015867252736089),(1514,8117513263266808783002),(1515,10551960996357672771609),(1516,1121528814004609245),(1517,1080981022584717456),(1518,7896134288640320413774),(1519,1103483076057931942),(1520,8265069139324829949967),(1521,9187451444437322227862),(1522,316941062212147251161759662097),(1523,113259362132049),(1524,9039733359065101942926),(1525,196819561537574),(1526,15101075486),(1527,1085463728873529489),(1528,8597218685024632193230),(1529,123159664853081),(1530,12081062039),(1531,101167352152230),(1533,8486443636193032790150),(1534,15906201738),(1535,69521130766643865874161798),(1536,8486331036855224877224),(1537,130303940485286),(1538,869298094457921712),(1539,70428415458710739180142726),(1540,7895918079570966880271),(1541,15975425339125202829350),(1542,828762947891437703),(1543,13208337187767973437478),(1544,828762948898119827),(1545,75264635363083714307678358),(1546,126457662332999),(1547,792729752087707787),(1548,50180425800181033961131493015947657256),(1549,10847144907794660253719),(1550,69520208325863988520140968),(1551,233653469462570),(1552,932341891634380939),(1553,824255500577259655),(1555,114363102011531),(1556,213857092198406),(1557,1121530462734844057),(1558,963856087935868955),(1559,9187564043776405405867),(1560,15680196381248863199246),(1561,1035951623716331725),(1562,9187564043226247192752),(1563,28411970559400859276591118),(1564,1751930493697449994),(1565,1085473625216540847),(1566,1049465169229701263),(1567,27717009502),(1568,1013430876934668495),(1569,162181455118376),(1570,990911229328965786),(1571,576512433376911386),(1572,9187564043776405471408),(1573,616568195125877223662843969680),(1574,990907377078362251),(1575,1918659564041710821382),(1576,136904298963161),(1577,9187559539074112348340),(1578,1823983689688825871),(1579,7896026205551489368087),(1580,1085495068646301872),(1581,10588710347877613125646),(1582,100949475365900790123339790),(1583,1040432681274704047),(1584,75264672256597150561362087),(1585,9187559539074112315559),(1586,824242854582894726),(1587,1612380482799722566),(1588,1639371844329496620),(1589,936862535235256395),(1590,1837530227933806636),(1591,4722830405313277444138),(1592,828762948831142057),(1593,103916131229862),(1594,747771401068390971979812167694),(1595,1040432681274703918),(1596,9150404801458388541468),(1597,96768164479022),(1598,14314966166514163875880),(1599,38689094571372448489586705),(1600,1035937327380496551),(1601,5756032695184325312527),(1602,38689094508322055384326161),(1603,86441664369580860888031249),(1605,1288147151776579613),(1606,4169387534761620635695),(1607,569517103203394519796451835966),(1608,9150404794861318774800),(1609,6490985146439458115534816769703983),(1610,7600923328665922953231),(1611,8265136755452319170704),(1612,200662080110598),(1613,510079054511412114540724477974),(1614,38219645824550567167365412086012690457),(1615,53175245572228331539964294621739474958),(1616,1121528813870317752),(1618,702640711069573136),(1620,2068966728099994729561739118305286),(1621,108202698242195238399959087),(1622,1823981489793130502),(1623,9150512902143969075257),(1624,15089729417609965043752),(1625,132506721951920),(1626,1085495066498629805),(1627,98967926169768),(1628,1612345848115945519),(1629,10551960982613777424398),(1630,16107184225),(1631,1080963428250927248),(1632,8855364976073895190575),(1633,10551893428619366866961),(1634,702640708787593232),(1637,131951059804241),(1638,9150512885652569923662),(1640,136349643186265),(1641,5801279225698889261445999439101983),(1642,117657945514073),(1644,72846488427326089177825432),(1645,62264402500008725130240022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc3c389d90ee5 0x6ec174818f0336 0x11c622788990476 0x11c412f81a30e8d) (w 0x17d2238c2090faa 0x6d463844398872 0xd3c139837c8beb 0x205c0fc80628d4b)) (q (w 0x192a031ca9b162e 0x1e64076801d08e2 0x1d1c0a08a2888e3 0x18c3b987c30f0e) (w 0x10fc3ea818f0346 0xddc3cc801d08e2 0x21ac19c443f872e 0xa243dc843e88e3))) (q (q (w 0x19043a1443f872e 0x63c0d18b6f0f06 0x3b43cc801d0fa2 0xe5c144843f0f72) (w 0x10fe0a083388513 0x74144819b0fa9 0x226436b42898f32 0xc5413c8c5e8c83)) (q (w 0xa241cb87b9102f 0xe5e5e087988513 0xe5a50bc46713e1 0x321c3a34a31831e) (w 0x66c0d187730f0e 0x1e64419862b072e 0x27721cbca3101da 0x11bc5cc4a31831e)))) (q (q (q (w 0x1dcc65d8786961f 0x14745dc83869783 0xc544a24bf98a36 0x1445fe4945836a) (w 0x118445680a3049e 0x2ecc2e3884d109e 0xa04090818f0316 0x2ecc05d85c697fb)) (q (w 0xc5c16f824f034e 0x28ac3e38c03044e 0xa044a288f717fa 0x30961448377072e) (w 0x18dc5d98b0f12fd 0x300c2d281d705be 0x23dc5fe8a2b0f8e 0x30940d08281128a))) (q (q (w 0x18de1bb8289072e 0xe1c230846f173d 0xb7c5d985c7109e 0x89c2d28c03049e) (w 0xa045158b1b0d4a 0x213e18a85f48f8f 0x18dc0cd81970f8d 0x18de144839706ee)) (q (w 0x29c090818f09fd 0x171405d8b17149e 0x317c18783171702 0x93412884e5102e) (w 0xe5c140863703b2 0x27e2144c3770512 0x19c201431791d2 0xdde669877a80cf))))) (q (q (q (q (w 0xe242ea899d0aa9 0xe5e25b84b908ce 0xae227fc1bb15f9 0x27643b642b981c2) (w 0x15241cb46378f02 0x1f1e0e784e4872f 0x22e240bccd11481 0x10c43fb48b98236)) (q (w 0x13f618284fc91d3 0x18606280610351 0x1edc47bc3050ebd 0x205e14480ed102e) (w 0x1c821cbc115072d 0x1a840d886a30686 0x1f6c41084850d2a 0xc0c17f84370876))) (q (q (w 0x1edc5208b7d138a 0x20863ef828901da 0x267617580db14e5 0x1c9c31388ef0fb5) (w 0x26740dd84b90712 0x1f3408a84bd096e 0x208440b80ed098a 0x23bc40f87d691df)) (q (w 0x12e41c4899d0376 0x13143e68115096e 0x205c0768821097a 0x208604881ae902f) (w 0x32b232bc65706e5 0x1f82477c1b1001e 0x25c4234817902e 0x2c6e08b88ac961f)))) (q (q (q (w 0x1b25cfc35b1909 0x154553406d888e 0x2ece0438af4954f 0x1b5a5fec81f0f61) (w 0x9f43e34c2584b6 0x3096612872e8f8f 0x15ac31183030be5 0x128c3e6456b8bb6)) (q (w 0x1f6c1cb8cd098e3 0x3bc66d8786872f 0x1f6c1048938990b 0x48420e8c849273) (w 0x2d3c0778c710962 0x1e6428884670e1e 0x271428988330d8e 0x24e2638c819084e))) (q (q (w 0x1c944af8c7107a2 0x24e61448b7b0f32 0x22e45a7811519a1 0x24e425e84c50f9a) (w 0x1084237894e9273 0x36c4ff4b7b8c32 0x128423a87cc93ff 0x107404d83890012)) (q (w 0x15aa5bdc46716f6 0xa0c3508a2b042a 0x2dec3e18be7085a 0x14442338a87090a) (w 0x18bc38887db0a92 0x109c28988330d8e 0x15ac636448587d2 0x166c2b1821b0bd6)))))) (q (q (q (q (q (w 0x12141e88aad0b2a 0x1c444af842707d2 0x1c944e288190a92 0x16b407687db0c5e) (w 0xa2440b89390f6e 0x189c3838396890b 0x13143e680ed0e4e 0x2d3a1cbc485097a)) (q (w 0x2e1c3d544858e1e 0x17ae4a7841c8ad7 0x1edc475820914b9 0xa4421389de9273) (w 0x24e43cc8bb31032 0x4fc028815101da 0x93c0378bc08523 0x1c8452e8255040a))) (q (q (w 0x20cc31587b711d6 0x240a789390f32 0x4fc14880ed118a 0x1e645d981aa829f) (w 0x14429a813f1272 0x240aa81510512 0x12f426287cd1172 0xe5c40b8289029e)) (q (w 0x14c0258618829f 0x6ae2358b2480a7 0x29ca148c455184d 0xe5e00280030e2e) (w 0x143c212471783ae 0x169e1a885a69273 0x1453980291271 0x181c30188549273)))) (q (q (q (w 0x2c960c681c490ab 0x284a5bdc50d096d 0x1a24175867d0532 0x180c32b83730376) (w 0x266a33ec2090c0e 0xd1433e4bc187b2 0x60c12d852f0ece 0x1e340c787b70f9a)) (q (w 0x140e28a7303ae 0x1e365928925023a 0x1dc43b78b590e91 0x19f633e87f5068a) (w 0x1e3404f893902f5 0x2d643af478d823a 0x14c43c349398fc2 0x107a298c7cd0f1a))) (q (q (w 0x7123c6c3d9116e 0x11143c64b25932e 0x12e40e28005164a 0x1e3629881230742) (w 0x1e340eb80a115f9 0x14cc3e1478d8006 0x1e363c685338f0e 0x2c960918005171d)) (q (w 0x26164c2850d108d 0x48c0028a73116e 0x1e363c68531164a 0x10225c7c2090475) (w 0x10263e1874700f6 0x1e345a4c1dd1691 0x23ac42a45318a62 0x215603d87468f1b))))) (q (q (q (q (w 0x202c3cc87c3047e 0x181c30183750d12 0x23ac5094c278f2a 0x13e60aa84f898db) (w 0x135c257887b0839 0x3a40b24c71838a 0xdc44038ca481d3 0x3216298800882cb)) (q (w 0x1392643ca27151d 0x35c4114c898376 0x12c388800912b2 0x12ac4fe85110dba) (w 0x1084638841d0712 0x7144cb854907b2 0x135c43d84bd0a62 0x13744c187e1038a))) (q (q (w 0x21f43ed87df038a 0x328e12787989047 0x5ac2dc807704aa 0x1b9c36e844f0df2) (w 0x1e1c3a3854913fa 0x1f7c2b286070c06 0x144409f8c8500a2 0x3bc1c484150832)) (q (w 0x22e423784b70966 0x151c229842710fa 0x151c43d8823038a 0x12ca36ec823038a) (w 0x147428d85031302 0x1b743f04981838a 0x1f6c43e88231302 0x219c0d246dd8a66)))) (q (q (q (w 0x45420a83190a22 0x177c25b84b318a6 0x112c43d89f508de 0x137c4fb88b908a6) (w 0x1b7429881c510fa 0x266c60389a09047 0x12ca433c1c510f6 0x141443384df0a16)) (q (w 0x208c28e851b0a06 0x142e36e8531038a 0x151c411c50317e1 0x321c1c18a851342) (w 0x1b74285887f16c6 0x2d643a9450b838a 0x1e5433e87988dbb 0x60c0c687b70f9a))) (q (q (w 0x54c58d818f0312 0x19f628581c5022e 0x24433c099126d 0x19f628585310cfa) (w 0x1c3c45c85411569 0x13e4456817b0012 0x71433e81211102 0x1f0233ec50b0a62)) (q (w 0x1f3429787bd0dba 0x6343db892504d6 0x142c0e2818f0312 0x2d3a36ec67d1366) (w 0x25fc23a8009161e 0x1b7443fc1211102 0x19f628585310cfa 0x142c29888671909))))))) (q (q (q (q (q (q (w 0x30cc2d381b88dbb 0xa4c1548c530636 0x63c0c1818d0426 0x45c0a98b1b1362) (w 0x142c29886dd000e 0x2e6a109c1c50cfa 0x84c09084df09f2 0x19f42858531038a)) (q (w 0x1f3429787c28427 0xeaa2d3c2130527 0x25fc25c846f14d2 0x84c2d3812109be) (w 0x142c29881c50cfa 0x181c30181648427 0x266c52f880482cb 0x16440e284510e36))) (q (q (w 0x14c438d871f167e 0x142e10981c508a2 0x26c417582471455 0x2ad4025800901ae) (w 0x31c44ca84ab0b4a 0x1b3c28e89af0842 0x14c426f84dd0db2 0x142c10981c508a2)) (q (w 0x14144c583868b23 0x16444b6851d0a36 0x84e2858213038a 0x2ab2285c31d14a9) (w 0x164654e86cf0792 0x7122d3c2130525 0x84c299467d8a8a 0x84c2d3853110fe)))) (q (q (q (w 0x13ec09d89fe8427 0x14422d3c48708ee 0x1ee236cc3dd13be 0x11dc36c46dd9406) (w 0x1c7e42c80a5000e 0x2408b81531571 0x20161cd85a70db2 0x202c5aa4867957e)) (q (w 0xbb40dd83750d12 0x144423b89ff133a 0x1e54037817902ee 0x180c5e089890842) (w 0x13a43db818d0c0e 0x7142a3818f10ce 0x219e109887d0a62 0xa6430388eb0cfd))) (q (q (w 0x5e40dd800901ba 0x1e6436c850f00de 0x26bc21185610926 0x14c440284fb0b4e) (w 0x84c530857512da 0x63c3db81830312 0x124e0e2887d10ce 0x15e42e3822d051d)) (q (w 0x63c4f18493142a 0x714433818d0aea 0x84a249c21310fa 0x71428d851d1606) (w 0x2c5a249c2930926 0x13c4bc839f162a 0x714438839f0846 0x20922bac4930426))))) (q (q (q (q (w 0x15d429945a78956 0x2a436e8aaa8db3 0x2afc2558511009e 0x211c0e2818d0a8e) (w 0x15d424986d91102 0x269236ec5310426 0x1b6409086dd0a82 0x13d236ec493038a)) (q (w 0x147428d83870afe 0x71436e84df13ee 0x230a36ec4930426 0x1d1c3cc88eb04b6) (w 0x201653981bb0c06 0x6340908007012e 0x7140c787b70306 0x14c4440884700de))) (q (q (w 0xaec5c948678926 0x2a40ec8aab05d6 0x220442389e310ce 0x6342a38183031e) (w 0x124c09085750a62 0x2fe436e81c50426 0x1b6410986dd038a 0x71422885328927)) (q (w 0x11bc43d45758926 0x18c26f88e30db3 0x84c2ba8493038a 0x14428845758a66) (w 0x15d443e46dd95fa 0x219e43781c48aeb 0x22e40048b0f1009 0x2ec2a281830f6e)))) (q (q (q (w 0x2204423818f00de 0x4842498531038a 0x19f424948058aea 0x21be40282928cfb) (w 0x195a05cca030171 0x163c0dd820911d6 0x180c3cc82130c0e 0x71422984510f2a)) (q (w 0x18a43ef46578926 0x17e42fe856305da 0x181c30187950cae 0x124c2298451084e) (w 0x84c43780b9038a 0x7644d587b88caf 0xf7428889650cae 0x124c229845102aa))) (q (q (w 0x19f40c787b70306 0x21bc05c8805038a 0x14c400482130aea 0x1444239887a8427) (w 0x45c0a9817b082e 0x15d424981c50426 0x714249854310de 0x1c0688b348427)) (q (w 0x1d7c15288cc8927 0x4fc3c387a90fc2 0x108403782130a22 0x25e420e84ab0a66) (w 0x71427084df0a66 0x21ec0e2453190fa 0x14c443e81c509ae 0x18e40b545318a66)))))) (q (q (q (q (q (w 0xa943448777137a 0x180c475878d10c6 0x14420b5c2130c0e 0x17840b5454381a2) (w 0x1e640d081950f6e 0x4fc0688b2b1756 0x3bc20c84150a22 0x27b447184b70966)) (q (w 0x25b4109887b08de 0x14c4299854708a6 0x315a0b5c87d038a 0x15fc41145318c86) (w 0xe1c1cc8b1e8aeb 0x7144cf816a8c73 0x146c28e86388c87 0x7140b585330c86))) (q (q (w 0xeec29f8bce8a67 0x5ac28d851d070e 0x5ae43e8533038a 0x14ce2c485050fd1) (w 0x1442280c501083d 0x248229fc16b1102 0x12ac29f83db0152 0x5ac0c68213167a)) (q (w 0x212a2c4c1c5132e 0x181c3d3874f060a 0x189425d46398426 0x16241d28a4f023e) (w 0x84c3d4458982d6 0x6340e184088c4b 0x1f6c3cc81c502d6 0x2c8a204c5890c4a)))) (q (q (q (w 0x5ec59081550a1a 0x12b429f450d82d6 0x217a2c4c16b023e 0x143404e853f08ea) (w 0x1436119816b0b12 0x18e44ba884b0fc1 0x181c204850d07ea 0x63c3db84e1097a)) (q (w 0x10260e2899702d6 0x6343ed88750e8d 0x7140b5818f0f6e 0x143c0bd45898f32) (w 0xe9429f83db0152 0x5ac0c688250b4e 0x22054c1c5132e 0x1e4c61345a787b6))) (q (q (w 0x5ac0c787b7031a 0x18944ba87db038a 0x2a40e2816b031e 0x1032054c1c509c2) (w 0x231c3e18747086a 0x60c3ef81650d12 0x5ac0c787b7031a 0x1bc3d48975038a)) (q (w 0x143c25d817b0712 0x2a428683d10a12 0x5ac0c784e10426 0x169c28840a9838a) (w 0x46408f84ad02ea 0x7144cb816b0152 0x256440081648153 0x1edc0c681830fbe))))) (q (q (q (q (w 0x47e0e2816b031e 0x1a2054c4090151 0x15040e24047808e 0x63c0e240a98152) (w 0x176c0b0440982d6 0x15bc2f789290b6e 0x18a43ff89050ae2 0x201c21a868d0d1e)) (q (w 0x1f7c3a387c304d6 0x5ac0c686070c06 0x151c0e24161838a 0xa4c0e289a30152) (w 0x10364d185468153 0x12ac29f44bb838a 0x25e44c1841d13de 0x143625d80a9038a))) (q (q (w 0x1e64349890f0e8d 0x16f42f9842b0e32 0x180c4258aad0ac6 0x2a40c684bd0c0e) (w 0x63c3db8aeb0976 0x84c0e2816b0312 0x6ec16b87a88857 0x1ffc2f985630ab6)) (q (w 0x1a2434680ef0cd2 0x1f7c20d816502f6 0x180c287842b104a 0x2bac0c681830c0e) (w 0x14fc109818f0f6e 0x143427d8487121a 0x5ac05489a30312 0x59625d84bd038a)))) (q (q (q (w 0x5942c8811f0fb5 0x2bac25d850d097a 0x5ac0c4818f0f6e 0x2a60e280a90426) (w 0x1dc408fc0fb12a1 0x2a43e587a70eba 0x60c0c4818f0f6e 0x14340b58213038a)) (q (w 0x59607789508153 0x140c3d488f30ee6 0x10243db81830702 0x5ac0c4875f0426) (w 0x2a40e284dd0a8e 0x1d9a25dc2930857 0x24e2286c7690a5e 0x14fe3ed87df04d6))) (q (q (w 0x15be25d8acd0151 0x2a44e983bf147d 0x14fc3e645918976 0x63c3db818d0e8e) (w 0x16440e2816b0312 0x1d32215c42b0ade 0x1624312453f984a 0x2c14414806f1592)) (q (w 0xe0c2158547077a 0x1edc57584bb0152 0x7140b58189031e 0x38401740a98426) (w 0x1e72017c1310266 0x4ce109879f0a5e 0xef63a9852f0ea9 0x268a215c3a114cd)))))))) (q (q (q (q (q (q (q (w 0x7142a084f50aea 0x29f2149c0a90526 0x47c3e644bb8af2 0x27dc28683bd0266) (w 0x6240c180a90526 0x7140b5818f0f6e 0x268c2bf85328267 0x146c557854109ea)) (q (w 0x2a409981c50a3a 0x156c0f987968527 0x14fa1deca710af2 0x202c35f84a501f6) (w 0x119c1de87951686 0x1bc0bb86250a22 0x107421087cd0712 0x180c5e0898913e6))) (q (q (w 0x6240c182130c0e 0x5ac0c787b7031a 0x13bc25e89f70266 0x71405482930a8e) (w 0x5ac0c481c48153 0x177c19485fe8267 0xa4e5048a010af2 0x12dc3b981650ebd)) (q (w 0x265c23781830312 0x1ea43ef84570546 0x2a40b58213038a 0x12961dd84b282cb) (w 0x594286c4090f6d 0xa741a582b882cb 0x16842cf86a10c46 0x24142b885e70b6e)))) (q (q (q (w 0x1334345868f0c52 0x58440384d504d6 0x6343b9875f0e8e 0x181c30181830312) (w 0x2a4213816b038a 0x84c3d482f70b5a 0x58628681650fc2 0x144214ec8670151)) (q (w 0x12dc259841502ea 0x5ac1c3899708de 0x2a40e2844b088a 0x5860b0829d853a) (w 0x7140548a851345 0x118c14983868573 0x12dc0ba851107e6 0xa7405482131422))) (q (q (w 0xae40c684090266 0xa760e2816b09be 0x1d7c13582f50c51 0x158c0b287a90e8e) (w 0x2a1414e846f1342 0x109c10986070c06 0x10243db81330152 0x5ac0b084df031a)) (q (w 0x47c3b940a9838a 0x5ac0c187a90ebe 0x71410980a90f9a 0x2a40c787b68153) (w 0x7140c481c502d6 0x47e31780a982d6 0x1f7a099c9750f35 0x8ac14b41618c16))))) (q (q (q (q (w 0x5ae03c874682cb 0x71605481c31129 0x2a32109c3f90dfd 0xc7437e429d8b0a) (w 0xd2e0b087e08573 0xcf21f9c2ff0c39 0x20dc3d9440990d6 0x1f8430787b6882b)) (q (w 0x13361ad8ba688c7 0x13563a081c30e6d 0x1582286c1b30af9 0x1eda0edc3a503b6) (w 0x70c3d243a596e6 0x32f43ea452f8fae 0x14fe24a89a88a67 0x5b22b7c82102f5))) (q (q (w 0x2a40b8416d8152 0x128605484a082e3 0x14da29dc0a90a75 0x2a40b745378152) (w 0x5ce054817282df 0x14e22b8c0a91079 0x2a425345398152 0x12a605484a8894f)) (q (w 0x210a251c0a90945 0x2a420745758152 0x10460548410881f 0x104a205c0a90815) (w 0x2a447f44138152 0x1626054865c8afb 0x1ff22c8c0a911e1 0x2a44e545a78152)))) (q (q (q (w 0x179e05489c48bb7 0x27a2301c0a913b1 0x2a440a46078152 0x1896054864a8c1f) (w 0x1c92314c0a90e4d 0x2a4419462f8152 0x182605486088c73 0x2882321c0a913cd)) (q (w 0x2a403a464b8152 0x195e0548a4680eb 0x30fa32ec0a91435 0x2a440c467d8152) (w 0x1a36054881e8d17 0x2e0a347c0a9150d 0x2a453546bf8152 0x1bfe05488608dfb))) (q (q (w 0x2df21acc0a906b1 0x2a45bb47198152 0x1c9e05489688e4b 0x30da390c0a90e41) (w 0x2a4637474d8152 0x1e360548b528eab 0x29723c9c0a913b5 0x2a45f2479f8152)) (q (w 0x20160548c7e8ffb 0x2b3a403c0a913c1 0x2a464648158152 0x207e0548c469033) (w 0x72410c0a910a5 0x2a4520401d8152 0x20b6054882c904b 0x2b02419c0a91069)))))) (q (q (q (q (q (w 0x2a41e048358152 0x20de0548bd68783 0x326a41ec0a91109 0x2a414448438152) (w 0x53e054814e8513 0x2ff2425c0a9173d 0x2a440b48538152 0x217e0548a4c902f)) (q (w 0x20ba2d8c0a90b61 0x2a4446482f8152 0x2a6054863690c3 0x18de30280f910c1) (w 0x2186037807b1945 0x2a7a433c58515b1 0x2b84433486f8642 0x21d60da8585064a))) (q (q (w 0x1dda43ec6c7094d 0x1282298c9610a62 0x1a9e60a87db0d4e 0x137c2288bc11539) (w 0x8ac0b1804690ff 0x11e2e28403017a 0x29bc2a2822f0b89 0x108c5b04163850e)) (q (w 0x129c1c486d700de 0x18f431f888910e6 0x223601488dc910b 0x29da42ac8550f85) (w 0x1b842094895850e 0x6ec63d46e1871e 0x1fdc2a9806f0d96 0xe3c21386b10dc6)))) (q (q (q (w 0x1814475836e9187 0x231e60e89f886df 0x233659885910ef5 0x230c1c786c50951) (w 0x1e0410489c69187 0x78a46ec7590eda 0x15142ff48f18042 0x16221bdc5bf06f6)) (q (w 0x233436b83c1071e 0x66c2988b61110a 0x12f426f87cd031e 0x2a0420645898c0a) (w 0x9540d08589110b 0x22122c4c37b051a 0xdec2c488cd90fe 0x1ddc2a4895286f7))) (q (q (w 0x1abc227862702e2 0x1f0c3ed87f70d6a 0x289c30287cd0a62 0x63c0d1842716c2) (w 0x268c5dd896d0a8e 0x5c465587768b13 0x1b24362844f0dc6 0x2374302838f094e)) (q (w 0x2d84298833f0f86 0x17dc0c7819b06fa 0x1f345cc81a30ac6 0x12f427484df10fe) (w 0xef41bd89710b12 0x323a1bdc7990342 0x231c537828d031e 0x68443a84bd0976))))) (q (q (q (q (w 0x129e1bd83190c0a 0x287c4fc82c11801 0x1c7a2c4c3191622 0x774210828d031e) (w 0x30d42bc855b17f2 0x129c228887f1782 0xdec2c484e909be 0x268c4b6437b90ea)) (q (w 0x129e4b88c3510fe 0x75c053804b1899 0x287c5fb893d0916 0x9422c4c31914de) (w 0x1b160f184e5014e 0x1f343e188c30fb5 0x17e42b1846f0a62 0xf7c28884670916))) (q (q (w 0x1624362800302ae 0x68c1c2886f0372 0x2eec2a3818f0336 0x25c40d088751346) (w 0x55e1bd8281094e 0x49c1fa8ad10a85 0xaf42e282e70b56 0x2dfc2a2818f0a82)) (q (w 0x58c5a881b9122a 0x68443a831914de 0xd8a0b1c4df0502 0x22522a0c2810a8a) (w 0x15040f18b7f0546 0x21d40ab84e902c6 0x2eaa0abc37b0502 0x11bc25b818f0926)))) (q (q (q (w 0x281c4d18b991336 0x15e42ad81d9109a 0xa044b884a702ae 0x6e20abc1a106f6) (w 0x93a0b1c3250642 0x154a192c24d187a 0x302439e437b8ff6 0x150e03c81708a83)) (q (w 0x16e42db822106bd 0x1b1638a84108b13 0x282465082c50e01 0x132c26886a08e2b) (w 0xca616283288997 0x1c7e176825518ed 0x1fee12a825f18ed 0xdcc266871f06e1))) (q (q (w 0x88e111889a899b 0x17f2437c0ef0a85 0xba244ac31317be 0x1c0c0dd844f10de) (w 0x19860428b690cc2 0x764272822311cd 0x2d143f6816e8447 0x22421147ed8282)) (q (w 0x226e154898e90df 0x16da461c11b11e9 0x1b4437c853907da 0x48c57348dd886e) (w 0x17f42c18aa091eb 0x21420848ff8bfe 0x19e2d28066921f 0x17fa05fc0bf052d))))))) (q (q (q (q (q (q (w 0x235c2084921895e 0x24a629e858a924b 0x188249bc14102dd 0x7ec2fa493981e2) (w 0x1dc62d817092a3 0xc4c5ef838c92b3 0xc003812692c3 0x11ec066869692d3)) (q (w 0x1a5e0f4823a819b 0x10400a81e90431 0x5bc11f823d0192 0xacc227889902e2) (w 0x285411689ce8083 0x14387897e8433 0x25d60f8835e845b 0xdca34bc6971831))) (q (q (w 0x10634983750082 0x25e63498899193d 0x5cc4c0c44f0c49 0x260e517828882e7) (w 0x305a4cfc09715ed 0x1a4c31249a5800e 0x20661ad88189357 0x190a1e5c3cb006d)) (q (w 0x232420849b38412 0x1faa464c4310a76 0x1ed21b0c36104be 0x1b402b47eb829e) (w 0xe1423b406d8842 0x272e2288218938b 0x223e1528141111d 0x12f430284bb191d)))) (q (q (q (w 0x1b0a4ecc4f309be 0x26bc210838900de 0x1e1c4ec89db9782 0x12f430281990306) (w 0x13cc3af84df0f9a 0xe94231899b08ae 0x18144ed49d9936a 0x115c26f87cd097a)) (q (w 0x13cc3af83a51336 0x118a4edc9b508c6 0x2b7a4f0c9b51782 0x246414785fb036a) (w 0x26242bc89cb139e 0x137c0c689e113e6 0x118c4cd845709de 0x276c3c383a5136a))) (q (q (w 0x26d462884629313 0x1a40038aca93b7 0x1714201822b017a 0x115c26f84e9008e) (w 0x26d41d284631336 0x8140af8798808f 0x20dc19d8bbf0f0e 0x113c316895f027e)) (q (w 0x119c37386df0a22 0x158c2de86a70a9e 0xd142a484f30ebe 0x3054023859d074a) (w 0x26d423184df0f9a 0x262425e89db0fb6 0x1a64ec87730f6e 0xbb43d483950f31))))) (q (q (q (q (w 0x257c1b788c1177e 0x1b9c36f86930c5a 0xa3a05ec773068a 0x6ec129802b03fa) (w 0x84400480bd0aaa 0x5540bb817502a6 0x4fc31b8787031a 0x1edc279875f13b2)) (q (w 0x118c26f87cd0a92 0x2f612a84bd136a 0x24ac1b78a650b9d 0x128436486c10d26) (w 0x95405e851108ce 0x16942a48069109a 0x30541d380470b3a 0x1f3427784bd0fb6))) (q (q (w 0x26243db89d909be 0xe94231899b13b6 0x137c1d284bb136a 0x11e4c489b508c6) (w 0x86c01e8c990b45 0x257c52185950b36 0x1b9436f86b30d8e 0x1a9c2a786e108d6)) (q (w 0x16b42a485c10ac6 0xf443e183e1097a 0xfd450a8c150fb6 0xe944cd8457008e) (w 0x26d423184df0f9a 0x13d44b640479312 0x26d423183a5008e 0x118c1d2896d17b2)))) (q (q (q (w 0x26d2034c047136a 0x118c1d28047110a 0x26d422d89a2817b 0x2b543ed415f874a) (w 0x118c1d28389071e 0x7f603487c30f9a 0xbac0ba8a890a21 0x17444b982990f0e)) (q (w 0xc742eb848b0ebe 0x1ea40dd815f0bf2 0x153c4a985550ac6 0xa8c3e680470a92) (w 0x24ac4af86b5089e 0x104435786270d5a 0x21543e1846303fa 0x1a44da83a508be))) (q (q (w 0x6e20afc0bd084e 0xbac249812716f2 0x6ec3d48397063a 0x17442aa8299054a) (w 0x1ab4357892b0c4e 0x13d42a481fd08ae 0x17e424585df0bae 0x1e645c482a3008e)) (q (w 0x116c51687db02be 0x118c03489b5017a 0x2ca457b421b874a 0x104403781b904ee) (w 0x109c3e18b890436 0x1f6c0af879903fa 0x177c034845b145a 0xa8c23180470bf2)))))) (q (q (q (q (q (w 0x86e4da83a5017a 0x1ea40eb82df1321 0x9443c381bb1682 0x1acc208806f00f2) (w 0x153c37386e50ce6 0x1e6410d85630b7e 0x109c3e182ed02be 0x15240fe845f0e8e)) (q (w 0x2f422d8a2d0fb6 0x26d423183a500d2 0x54c1ca87a882bf 0x6e428882a5041a) (w 0x21841e887990f0e 0x102c2e8885500f2 0x1b7c359892b0822 0x12542ef854f0dca))) (q (q (w 0x158c2c285bf0bae 0x57c2ff88ff0bfa 0x7f451687db0a92 0x109c03487c3008e) (w 0x1d1c151845b08ae 0x118c1d280bd08be 0x11bc5084069936a 0x118c02380691502)) (q (w 0x26d41d282a308a2 0x1e44928542817b 0x484149415f8c0a 0x4d41c4815f0f0e) (w 0x328425b84b301de 0x11c03480bd0e2a 0x1d1c151842708c6 0xe9422887c308be)))) (q (q (q (w 0x11c540840d136a 0x11e4da83a508c6 0x844001809b17fd 0x26c02b4069841e) (w 0x2f61ee89df154e 0x18140e182a50e09 0x1d4407d879a83fb 0x4ce57581328437)) (q (w 0x57a175c25b0e89 0x2fc42fc415f81f2 0xe5e1c7815e86df 0xcea1d2c11f14b5) (w 0x1bdc3b543a790d6 0xdc21fac0470f5e 0x1440644039356 0x16e408f86f8881b))) (q (q (w 0x281c1dd855888b7 0x118e65787aa8777 0x18241d289050bd1 0x124e36384a888d7) (w 0x18ba2e0c25d0749 0x139405345cf8c9a 0x157a2f4c8fb039e 0x11c39046378712)) (q (w 0x1a9e35886088c9b 0x1ab61748a910bfd 0x17fa161c2c315c5 0x1822194c5f90652) (w 0x23c412646af8de2 0x184c2e046c1849e 0x1b7e218853a8b83 0x15da370c1ef0dd1))))) (q (q (q (q (w 0xbec30742cf859e 0x1cdc66187628aef 0x63c0d1819b0eee 0x1b9e4fe87b08dcb) (w 0xf40078207124d 0x18ac325816f0676 0x3b431788690c72 0x12fc26186a0807b)) (q (w 0x1a2438889d08dd3 0x20364c0816e8e0b 0x19361b583450c99 0xe3c42ac87d0c71) (w 0x21ae0c7804690c3 0x4be07c84c1025d 0xca43ec9a313ed 0x7d405a80190272))) (q (q (w 0x17fc1e7855f0846 0x66277857f0736 0x239a019c0ed0ded 0x12f44b540b5949e) (w 0x11c076862e8273 0x13be357859a879f 0x3b402383a50ef1 0x8fc44c86248d5f)) (q (w 0x8bc4e646f78376 0x23c61528642910b 0x249639782fb0e89 0x28c4ef80511639) (w 0x211c034878e92a7 0xc4c43b800312a6 0x1a60db81b50146 0x162a0dbc3c308c9)))) (q (q (q (w 0x17ec0da83c38792 0x3b43f6495398a6 0xd0c627816e8fdb 0x113c08082ef05e6) (w 0x18942be83a50e42 0x18724b5c36b008e 0x5a461c83390682 0x181c6148c7c9303)) (q (w 0x18b414d89810c96 0xa6e1b580470c4a 0xd0c179807f0106 0x1a241b9837512d6) (w 0xdce1b58047023e 0x3192410c0771041 0x1f941ff496b8226 0x137c615812687ff))) (q (q (w 0x262613b81b89303 0x1cba4c8c5490f9d 0x1c743e149ab898e 0x8c238ec7df0e8e) (w 0x218439e42318b4a 0x151448149b58e82 0x3b431c49d98846 0x87c3e849db808e)) (q (w 0x1f7c12e87b6843f 0x278640c878293bf 0x1f424c0c9810bf9 0x1dfa244cb8d0912) (w 0x12bc1d649e78c96 0x27b6077857c93d3 0x27ce3b989370f0d 0x31d24fac0f902e1))))))))) (q (q (q (q (q (q (q (q (w 0x1bfa500c63f10e6 0x280e07782e70532 0x16e250dcb610b21 0x1042510c04713be) (w 0x13cc2ff4a2b886a 0x293c57e4a2f863a 0x28fe0ec8b850006 0x124448082a309ed)) (q (w 0x29061c68ca1139e 0x163a0b9c0ed02e5 0x88e0ec80b90446 0x20a2521c99b0bfd) (w 0x291e2fd8b570922 0x260a029c00300a5 0xc0518069148e 0x21de144831910ee))) (q (q (w 0x239609b88e513b1 0x2cec1748c6105cd 0x291e14483191826 0x25be0dc81cf12dd) (w 0x2edc526c2c718a5 0xc6462f837d16a2 0x48443b4a558512 0x260c5ab882890ef)) (q (w 0x25ec3f4478f8f1e 0x1e3c4c788e51306 0x91c62985df10ee 0xb840ec8bb70486) (w 0x9fc1448319004a 0x63c1f7478f84f2 0xe7c00488e5154e 0x4dc12989d9004e)))) (q (q (q (w 0xfbc00f866487df 0xb042fd89530792 0x2f1c5fb80d3112a 0x9fc14483190f1e) (w 0xf2652387c314aa 0x287c2fd855713b1 0x1df21f7c2890632 0x63c42a85410b22)) (q (w 0x29241c4839b09ee 0x12f409b849113b2 0x20d2332c0ef0f32 0x18e437c862b0b72) (w 0x66c0d088e3023e 0xe1c232848b031e 0x155c211894d084e 0x19944c185630afe))) (q (q (w 0x7cc0dc828507de 0xa2418c8255062e 0x1e0a142c2e10376 0x1dbc3e88603031e) (w 0x62c0c787e288cb 0x27940d187d48f1f 0x97c3c78ae902da 0x1be431584650b72)) (q (w 0xd3c3cc811f0c72 0x155c211842706fa 0x1e6400e89830ac6 0xfba232c2890632) (w 0x1fa60d184e90bc6 0x3bc0ea81b908ca 0x192a41ac289050a 0x23963b588778282))))) (q (q (q (q (w 0xd3c00e88350efe 0xa1407781b906fa 0x1e640ea82890632 0x1e3c33283ee906b) (w 0x1e6400e88350316 0x7540dc84650376 0x1f42332c0ef050a 0x6e423286650fd2)) (q (w 0x3bc3cc801d03aa 0x294a142c289050a 0xc6414289f903f2 0xfba142c2e10512) (w 0x2ba21f7c2891896 0x68c0cb846591ca 0x199600e818b0156 0xa140da81e107de))) (q (q (w 0xa1601280ef0f32 0x314a1f7c1a308c9 0x16443bf44658632 0x238a2c8c7d10fc6) (w 0x26044b48871177a 0x13c2c881a112b6 0xc640bc80a5000e 0x1bc01281bb01de)) (q (w 0x2ebc16384648b23 0x7418c8591123e 0xfba2c8c2e10f32 0x65c05580ef003a) (w 0xa2414285910126 0x3bc33242858f32 0x1d1c4ac878687df 0x9c41445918412)))) (q (q (q (w 0x287c4c084e9125e 0x32fc5fb44e991f2 0xa2418c866594de 0xfbe3cc828507de) (w 0x34c144831909d1 0xc645a883ee89d3 0x284a142c2850512 0xfbe5c7865910d2)) (q (w 0x196614484df17c5 0x1d243b4807713e9 0x322c3b4c7610e62 0x63c5c7865f0c56) (w 0x29bc12a81a30336 0x27943cf478f8342 0xd3c0d183ef0412 0x318c0ea818f0372))) (q (q (w 0x1e643c7833f057a 0xb9c14c82e90376 0xa1432c82890632 0xd3e00e87d4850b) (w 0x1e6400e82850fa9 0x2d845008936850b 0x66c0c787670ef6 0x743dd82890632)) (q (w 0xf243cc82851982 0x11c449b43ef81da 0x1d9c3bd8b6d16c2 0xdf40cd818f067e) (w 0xfba238c31901da 0xa2414c8471197e 0x1e64142801d0f76 0x1dea14cc0ed0792)))))) (q (q (q (q (q (w 0x3bc0dd818f1436 0x330414c82e7178e 0xa143dd82890632 0x3b41e48799003a) (w 0x7414287bb0346 0xa1607683c90f32 0xa6614281a30a65 0xa121e4c18f12b5)) (q (w 0x258c31e43ef8696 0x108c3c383890c06 0x21ec0778247031e 0xb1c2ef82e714de) (w 0xc640dd8baf18c6 0x11c60cd87730fb6 0x2f1c44a82c112a5 0x14cc18c846508e2))) (q (q (w 0x2b5c34283c888cb 0x2f1c45880d3112a 0x11940ec8b3b18be 0x119629983190466) (w 0x8fc0dd8b510cc9 0x1dc4f9863f10e6 0x97c0cd818f0f0e 0x1f0c3a384650f32)) (q (w 0xfbc18c87df0a66 0xa1607682850532 0x10340bc89e90845 0xa342df85910533) (w 0x3b46398a6f04aa 0x160c50f838d01de 0xba406988f90bf6 0x2fdc1428319178e)))) (q (q (q (w 0x21c43e643ef8632 0x17341e887db1116 0x16745df85990a92 0x1b5c19e82550b8a) (w 0x21a44af88730412 0x5044f9863b0c7e 0x1d1c3af877300ee 0x66c0c787870fc2)) (q (w 0xd4c22881a30342 0xfbe14280ed07de 0x1cfc3bf80770af9 0xa342df829909d2) (w 0x160c5fa8c7314de 0x23e41c68a1f0bf6 0x2f1c17480d301de 0xfbc144801d0632))) (q (q (w 0x19214cc28501da 0xb04389838d0b7e 0x19618c82e10552 0xaa609384af11c1) (w 0x5e4090879109ed 0x253c09b83c90552 0x45c0528ab68553 0x177c4a782a9000e)) (q (w 0x250c0128b11071a 0xa3403282e7062e 0xe344fc40658632 0x19453782bd058e) (w 0x8a40dc40658632 0x6e411488c68553 0x6e21f7c31914de 0x19603283ef050e))))) (q (q (q (q (w 0x197c31589370ed1 0x1bc55b43ef847e 0x1a1c6408a9b07de 0x66c0c7878713ba) (w 0x1e6412a828d0342 0xa241a984510376 0x68c518446580ca 0x11442328c590d0e)) (q (w 0xa64032828906a6 0x19614280ed0f32 0x7860f08c811415 0xa6603b8bcb0a81) (w 0x21d4232c3530511 0xa1403289450336 0x11c60a0882080cb 0x192a032c0650f85))) (q (q (w 0x24044b644e99406 0x7644d7858d0a0a 0xc6462c88ed0d0e 0xa0418783150372) (w 0xc5618c828906a6 0x27a42008143034d 0x160c0348a1f026e 0xb1c1a681d705ce)) (q (w 0x22fc6398c3b0586 0x1194140831518be 0x288c068813c80d3 0x178c56d8511092e) (w 0x105c2768a1f0e02 0x171466c83c7088e 0x8bc45980950142 0x6e43528225127a)))) (q (q (q (w 0xc5445f846500d2 0x6cc4b740698502 0x1a61408069036a 0x8bc4a284a7130d) (w 0x1a4228819b0b8a 0x1f0c18a88bf18be 0x19614280650502 0x1282034c5571419)) (q (w 0x161c5cc40d188ce 0x2841d0894c8287 0xc562628536850b 0x11a1e3c86f11c1) (w 0x112c00c415782ae 0xc4618889c28033 0x267a096c0050259 0xd944184401841a))) (q (q (w 0x129e1ae89be882f 0x1b7a29bc0ed126d 0x3b433f45418c22 0x53e306814e8b0f) (w 0x20ca2e6c61111b9 0x3b4429460d86d2 0x142e273850a8ccb 0x1faa33fc36912b1)) (q (w 0x36c25b4685808e 0x1936076864c81b7 0xa62343c0ed0c49 0xc1e3429982ce) (w 0x182e305882e878f 0x324a266c6130999 0x18542d8461386b6 0xb7616e88c68b63))))))) (q (q (q (q (q (q (w 0x1020b0c1611049 0xd6c4bc404186ba 0x114c049842086b7 0x53e2f2814e86bb) (w 0x71230ac0470cc9 0x184446441c586ca 0x36e06980da86cb 0x8b2332c61110bd)) (q (w 0x3b41bb422d8236 0x17a613c85e886ef 0x58216ec31905b9 0xda41f741618bca) (w 0xfbe2bc891486d3 0x108236fc8030eed 0x1dfa3b4c7e7158a 0x1dee0428b5f0346))) (q (q (w 0x1dec29b8141074d 0xe9e29a818f0f0e 0x11943cc8065067e 0xe415381be8f1f) (w 0x1f8c5ca806a8fc7 0x1ae3cc851d0a3e 0x6e23f1cc9d0f99 0x301419e824100d6)) (q (w 0x954434895f10e6 0x11c40a0863b0c7e 0x1d1c1a483470a6e 0x68c1d387870ef6) (w 0x2514104878f031e 0x18143cc853500ca 0x2ee43ed851f0ee6 0xd2c28e851b070e)))) (q (q (q (w 0x1f8a035c4650512 0x20da120c75f0c0a 0x14f43e5838f06f6 0x1d743c381bb05be) (w 0x6840c7824d117e 0x1f644c38227110a 0x50c5dc8a3d0ac6 0x1943b889a31732)) (q (w 0xa0428e851f0a36 0x1194144834b00d6 0x22fc16f8b9686f7 0x6840c78241049a) (w 0x68c4c38227110a 0x2e640a18bb9147a 0x1ac140837b1346 0x147428d8065080a))) (q (q (w 0x1ae23282890696 0x6840c781a30481 0x1e642e48bbe8287 0x1f3451f85f11116) (w 0x158c1be899705da 0x171c2ce822f0b4a 0x181420282870b8a 0x9060328079097a)) (q (w 0xdee12a86d711a9 0xcfc3cc82090675 0xc3c1bd8c0518be 0x1ffc43982410372) (w 0x18f431f886912be 0x1e429b81410c76 0x1d7c3c387730e8e 0x63c0cd81a30a8a))))) (q (q (q (q (w 0x1f842d680650342 0x1194144834b15ca 0x76449687988483 0x21cc1c485610376) (w 0x14dc0a0863f11b2 0x1dcc3a3878700f2 0x66c213845f031e 0x181403282410a8e)) (q (w 0x1194144834b00d6 0xe0c51381428483 0xc3e03284051776 0x2e6219dc19b13e5) (w 0x163426b85ad06f6 0x2514202814309ba 0x5040b7863f10e6 0x1d1c03c819b0ee6))) (q (q (w 0xd2c120830f0346 0x181403287e100d6 0x1192035c4650512 0x1ae0358787031e) (w 0x1e1c3a38435072d 0x6840c781a30ebe 0x50e30880650faa 0x1a5418484c10261)) (q (w 0x19140d880df0cee 0x17602e805f16b6 0xabc31088cb0261 0x5041a38339053e) (w 0x16c02e80e101f2 0x2cc058802d00be 0xe2c43486330c62 0x18ec31e863f0722)))) (q (q (q (w 0x10d43fd817102be 0x1d7c3c3874701f2 0x1f6c0d0818f0346 0xdac16681430faa) (w 0x1ac18c85e500ca 0x1a2016c6110c0a 0x141c4fb405b877e 0x90c1238b1d00ae)) (q (w 0x2c43cc805903b2 0x2a2c1be8255047e 0x2417281bb03f2 0x46c09180f31216) (w 0xf441c484b90966 0x1c7446c863110e6 0x10d431f8a1f0bfe 0x1d1c19d84df0282))) (q (q (w 0x63c0d187cd0f0e 0xc6403284050a66 0xb6016860500d6 0x68c02cc16b0f0d) (w 0x184403287d5031e 0x27fc288402d805a 0xb601687de80bb 0x14cc016819b0ee5)) (q (w 0x17e0cd8532805b 0x1a63ed88610f99 0x19439e88050ef9 0x23f451487808163) (w 0xb405888610e82 0x1940cd81a3031e 0x2c603584df097a 0x3bc1738c6305d1)))))) (q (q (q (q (q (w 0x2c603583190162 0x10145ed83c5151d 0x1ac18c85ff00ca 0x3bc60780a881bf) (w 0xb9c0dd862b0dc6 0xb0444a86390c12 0x287c032802d18a6 0x1ac18c85ff0ac6)) (q (w 0x2a6058819b031e 0x66c61689ed0cb1 0x1d1c03280791452 0x38601681a30152) (w 0x3843be882313ed 0x2a418c85ff080a 0x63c0d180b101be 0x2a6076806500d6))) (q (q (w 0x1c0c22785430f0d 0x1fec077856316d2 0x19426f86590bfe 0x63c016806b0632) (w 0x2cea058c7df0152 0x37e035831913da 0x158c0dd86ad0abd 0x1e6412f866106d2)) (q (w 0x2c45f6807901be 0x6840168319080a 0x66c0d1818f00d6 0x1943ef84350152) (w 0x37e4978afc8163 0x34c47c89810006 0x1dd40ec89c11676 0x1d1a069c06b0632)))) (q (q (q (w 0x63c05480d30162 0xd3c3cc40a98346 0x34e054802d0163 0x270459d80df164d) (w 0x37e035831903b2 0xb0444a83c30bf5 0x37c18c8c53109e 0x3860358bc701a6)) (q (w 0x1d1c3c380ed1009 0x3bc13f80091822 0x318c16382e706fa 0x2ebc032802d1762) (w 0x75c03580df0632 0x2eba06fc0d301c2 0xb9c174897f1216 0xc6403284050242))) (q (q (w 0x38606f800300d6 0x3b4079ccd50d15 0x10140168b8d030e 0x2a43ea80e100ca) (w 0x50e3538c5c81c3 0x15f407789290e25 0x1ac18c8c53036a 0x50c3e2815f805a)) (q (w 0x1f3c3bf807901da 0x2a401687d10e7e 0x57a0b5c0e100ca 0x7e6032807901da) (w 0x7e43ed81430f99 0x19403c80ed005a 0x1f24618860883f3 0x1e40fc815f0fae))))) (q (q (q (q (w 0x5ac0328405171a 0x1e1c3a380ed005a 0x29345d740e181c2 0x1ac18c827f14de) (w 0x8341aa415f81c2 0x65c0af8c730496 0x1ac13f808714de 0xb405880e101be)) (q (w 0x26dc2b040df8152 0x34c62f88af112a 0xc64032840505d2 0x2c2069c0df00d6) (w 0xb406f80d303b2 0x62c3a3402d8152 0x2a6042807b0f0e 0xb9c4fc81211481))) (q (q (w 0x1ac18c8187005a 0xd5411482dc8163 0x6044a380b1057a 0xb418c8a6f0466) (w 0x8a41f740b180d6 0x161c41d860c81a7 0x2a405887870412 0xc64537833f00ca)) (q (w 0xb0c36a40b180d6 0x2c60dd80b081bf 0x250c58889b70ab1 0x19420282e7062e) (w 0x386016806b0632 0x158c3e789910aa1 0xb841608713071a 0x8fc32d862701c2)))) (q (q (q (w 0xc6439f80ed00f6 0x9540dd80650466 0xa1c14581b9051a 0x57e03580b1005a) (w 0x1c4c2b18beb11a1 0x8cc2d680e105c2 0x2a411f865b0c4e 0xb4143828b0372)) (q (w 0x18140dd825500d6 0x2c40af8065003a 0x1acc5ce87cc8163 0x16443a3865f0242) (w 0x954146837b0fb6 0x2fdc1be89610152 0x3bc03285ad16a2 0x74302831905d2))) (q (q (w 0x1f54058806b005a 0x17602e8008803b 0x1f341c788d30fed 0x2dac0d3850b0fb6) (w 0x6ec21380bb016e 0x1bc12685c50ac6 0x24f4112822f196a 0x19420281b30d4a)) (q (w 0x1e641408c5f117e 0xb40358319003a 0x244c787cc8153 0x2c60358319125e) (w 0x126c27b83850b55 0x21c05d85c50162 0x160c50f8137034e 0x30ec16182c705ce)))))))) (q (q (q (q (q (q (w 0x1e6414088bf06aa 0xb40358319003a 0x17a40dc40b18152 0x24bc0588197069a) (w 0x1e6445f8065080a 0x1ac18c802d003a 0x116406240b18152 0x8444b4804914f2)) (q (w 0x287c09b83cb034e 0x30ec1a682c705ce 0x93c47d81d70372 0x22fc05480b104a2) (w 0xb400e87990502 0x1712054c06b0632 0x13dc1c28b6b0b56 0xb9c2c18a1f0242))) (q (q (w 0x6e461d82c3058e 0x22fc0328405127a 0x6044a381870316 0x743cc82810152) (w 0x2c6016806b0632 0xfc4230821300b9 0x6e411785c5147a 0x5dc04b82e71876)) (q (w 0x251c058892f02f2 0x22fc054818b0302 0x101400e87990502 0x1ac016831900ca) (w 0xb461d82aa803b 0x284422b88fe80bb 0xb9c1e4812710fa 0x63c053800700ba)))) (q (q (q (w 0xa040d1897118be 0x6840168065080a 0x1ac18c892f003a 0xb414080e080bb) (w 0x12f426f80688153 0x3bc1708961112a 0x6e4035815700ca 0x74076828b050e)) (q (w 0xba2034c0a9005a 0x1e645b080690dee 0x19420282550502 0x1ac0ab83190346) (w 0xb400e818f01da 0xb402e8af680cb 0x1ac0328a6f044a 0xc644a38c0080d3))) (q (q (w 0xaf40cd835500d2 0x74032806b14de 0xaf41aa8229005a 0x29bc00e819b005a) (w 0x29ba054c06b00ca 0x2c6035806501be 0x93c4c080070421 0x2a8c0dc805d058e)) (q (w 0x63c01680b10b0a 0x940328a6f003a 0xc6405482e705ca 0x1a44fc401d80d6) (w 0x2a4069801d0366 0xc64016806514de 0x96c39f401d80d6 0xb65f3868a804b))))) (q (q (q (q (w 0x1f4c17d80f70c0d 0xd202ec77f0eae 0x1432032c13d033a 0x2c22034c1df03e6) (w 0x1e82035cb0103fe 0x1c053405d80ba 0x1b7c3c240a9800a 0x1ecc17b87dc8163)) (q (w 0x9ac39940b78f4a 0x2f843bf40bb8f06 0x1f0466684fc818b 0x37e3de87bf0ea6) (w 0x3863af87050fbd 0x128209bc27d1311 0x6ec44f415f871e 0x5de2768a8282d7))) (q (q (w 0x69e24787e515a5 0x77e3d984310f55 0x14fa0f9c06f0825 0x158c63341f9891e) (w 0x84e3ca872083ff 0x8be3a583050f09 0x29fa120c0bb0e41 0x104a0d3c579034e)) (q (w 0xa52123c6090d62 0xd143d5424b871e 0x13cc65042898ece 0xa5612d864c8517) (w 0x180a14fc2090f3d 0x178402042ab910e 0x1de215ec7b3008e 0x90607680470482)))) (q (q (q (w 0xb1e3d589730ea1 0xc143b1801d0ec9 0x130c28a42dd85f6 0x1d22172c539101e) (w 0x2a044f842dd85ba 0xf8c1f5859485cf 0x7c40f485508613 0x215c1fd89ce861f)) (q (w 0xc66262868a862f 0x10cc03c8c310c7d 0x82420b43398a86 0xd1e35984128677) (w 0x3b40238b87048d 0x80e10183cc848f 0x1a2a1a6c82b04a1 0x743db434f8866))) (q (q (w 0xdee03b804086d3 0xdea1c1c07d0e51 0x1dc3c1437b84b6 0x1e541d2438b8e86) (w 0x2840018b388723 0xe9e1bd8624872f 0xe1a1e1c31d1819 0x4f449d85fd092e)) (q (w 0x44c0f0894d09da 0x7740108397063a 0xf0c00d802903a6 0x1e0c61484a68037) (w 0x1054293817f15e2 0x18ac349825d0eb6 0x18941c88403074a 0x2c00e804713b6)))))) (q (q (q (q (q (w 0x74e17680218f32 0x26fa0eec88d0845 0x2fa45d741e19852 0x1dfc04f811d081a) (w 0x20641a1861d03c2 0x1d5c3e885270602 0x2c00e804701da 0x108c21380f283c3)) (q (w 0x11c00d809f111a 0x102180c0ed003a 0x1d2c350864b0706 0x130c10f84c70b9a) (w 0xe0e08f8625097e 0x3b4345842703b9 0x1ba20eec01d008e 0xe0c2e6874b15de))) (q (q (w 0x87e08f821f098e 0xdb410f892f03b9 0xda4005801d008e 0x3b41cb87990f9a) (w 0x26fa0eec3010036 0x96412b8527189e 0x2064390875b0f06 0xc040ee86250d26)) (q (w 0xda4005802103c2 0x276c315801b0f9a 0x189434983970f32 0x74c076801d008e) (w 0xe5c00d87cd06d2 0x1b1c251402181da 0x77626f88f483a7 0x78612a8c230f29)))) (q (q (q (w 0x87e2a38bc113dd 0x177c1d282ed18a5 0x3b44cd83871352 0x1114225801d008e) (w 0x87c28f8b2e8603 0xda431286930602 0x3b400e8047157a 0xc0628289ee843f)) (q (w 0xc042a38c331335 0x1e52180c1dd157a 0xc0422981e10142 0x244a0f0c369043e) (w 0x78443f896d1866 0x1d520eecabd03ba 0x24ca0f0c7db0412 0x11c0f0421f803e))) (q (q (w 0x2af44f783d1003a 0x78607683970f32 0x7842238a7911e9 0x2fcc34587d48603) (w 0x78421383010036 0x77400e804701da 0x109c4bb89ee8037 0x23d427181231332)) (q (w 0x2af400d81dd0042 0x7402380ed0d16 0x77401088f5097a 0x2bb20f0cabd0036) (w 0xf6458643018246 0x29e409189990892 0x6c481412391ea 0x48c0ee88f50742))))) (q (w 0x7402386868707 0xe0c04f877f06f6 0x7402381230e7e 0xe5c3cc81dd03c2) (w 0x2af400d81dd0042 0x1b86d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,1121523315909451977),(13,136903090692231),(14,1581239),(18,8264789916149141086255),(22,7600707147089931075646),(23,46524764912514075155380629188968103953),(25,1441222253865271325),(30,38687840071166151673200658),(32,130870942632526845019676686),(35,1572993),(41,1035945575932190859),(44,86871082917903),(45,131957033328807),(46,5030592233855168763712511341477938),(47,131954348630145),(48,37222603098597377640259602120770150536),(49,1117024664487125199),(50,4381495708741934918596408827347078),(51,72845898136035275971076235),(52,8892371075109162901638),(53,127005338452137),(54,40047192331988312521137636160897663115),(58,12322888955985366491143),(84,927828394523099279),(88,9150449851754554531870),(90,1040432130981970055),(91,9150666030035837517881),(92,15503646889),(93,8855148803290908991518),(94,936862533691736203),(95,72543260780689007853240461),(98,8265069173412978876431),(102,28110587807869520008265734),(103,9150512881256066572303),(104,1540347076943732806),(105,1121528813870096560),(109,118761685672083),(111,5030631862445306618670890688716847),(112,1020125462122128502775135871038),(116,4462655056206179551408873255616652),(118,63),(121,7895891081066302799934),(127,1540278906014392339),(132,87421443268750),(143,27717009470),(150,1035946125621125267),(151,84628017489315880126021640),(153,1116998272919207993),(155,132503232192687),(156,108208048162776981355307078),(161,316946806011882599434980302862),(167,1035928528602734689),(171,136905372737665),(175,12618036865563303231567),(176,8855473049821239558200),(177,136902151184556),(178,8855301943827094438029),(181,1396207697866973206),(182,1288063580369010710),(183,1288063580369010702),(184,1288063580368977934),(185,576477796478664718),(187,1121523864255864985),(211,1121528813870358728),(213,3210107309380807507974),(216,222104838832168),(219,8855446081008154804368),(223,31131758528153741401669642),(226,4722830383870988599310),(233,1932092624492707862),(237,127008022847623),(239,8855365002463449587776),(245,891425031574052344718489616454),(249,1504280895925338182),(252,9187559539076595622088),(254,319423592784867597357481844778),(255,1612416770911297606),(257,128102769434758),(265,72541969292404120854446140),(268,1121528813870252205),(269,7084369463005371957271),(271,114363102060679),(273,594281041407439256039627800715),(276,1121528813870096557),(278,8486470661088258408595),(279,9150296712868308394014),(280,72845344643625127272333452),(284,3288653839),(288,8855301933380122673182),(291,69521130699039289364709390),(293,13208413754460270682191),(310,196823789404263),(311,33851841631294956146851856),(317,824254950418817166),(322,968387733096882311),(324,927847086824210493),(325,9187564043226247004313),(328,132505043869835),(329,616566985868119814991739535512),(330,35737282256913),(332,614082942625356764696279244815),(333,1318510145426583478051324949512198),(334,1121528812863414441),(335,70372771094554),(337,132506252378321),(340,9187564043223831052456),(341,2287643984012291317782),(344,13726043988679308509266),(346,1819518574713471015),(348,1121514516997619865),(350,1072128616654514500039738646542),(351,62266173752288553118916752),(353,136904768463029),(355,708163969235181989925675720735),(357,7859263338288086687922),(359,59822521210098784730594229708680224808),(366,702645112874147868),(369,1085473625417834557),(370,8276094666766743728559593160433693),(371,75264524637600870110478542),(373,9150233644881339097135),(384,968387731620216967),(387,16322417233370934451429382),(388,199018181959757),(391,1612345298024603689),(392,100617461899411),(394,12987084355170791555159),(395,1121528813870227632),(396,4722911471756710117438),(402,8597218666330316988586),(404,75264192533143952200892568),(405,74960522106096258035064984),(411,172627352502314),(412,255044967754003278669671481361),(413,1360143716006101039),(414,172626681348122),(419,1932087675817869326),(421,16644964481),(422,74962293209700666021634190),(423,4722803380417313882129),(424,12886450332),(425,16644833409),(428,66524816007216),(429,1072111387911986405949902807054),(430,1013423729169129617),(431,36271648864101102147436584),(432,11142342353119804121105),(433,1085481871218172070),(434,4169401058206027399182),(435,11437373169657520209951),(436,1499200),(439,75264635318065312367788238),(441,2914878331710440079391),(443,86445796872658867559522382),(447,220457719136328),(453,8855148803294063091727),(454,1121530463808970936),(456,72541969292404120854446136),(457,436884902009831455),(458,6789226074074862731402),(459,113811735830663),(462,1121523315238314134),(465,127007485976711),(466,576496490592534576),(467,4722659250933439127569),(476,1612355194636263462),(477,1044962121505972430),(478,1121528813870039214),(480,86446682568577084531343462),(483,7674777888649368551563),(487,3408064),(505,14315218372491477352488),(506,96722330575292252660678712),(511,132505983983792),(512,1085463729074856075),(513,576496490592567352),(516,157783274373146),(517,1504246261309063238),(518,100616455315591),(519,1504246261309063182),(520,1504246261309030414),(522,1080969474155085885),(523,11142297321521979711530),(533,972895730904850567),(540,1824019977129828369),(543,1414163271698866205),(548,116562259992721),(550,616566986052650306674447999178),(551,3547423),(557,4722875446807511941168),(558,132505379938449),(561,9150512907648506642489),(565,316949224232465717916732997680),(578,8486452634044761030790),(580,1080987069696835665),(585,1932092074401251350),(588,7895909108658951888924),(592,1540279456911474758),(593,1540279456911474710),(594,972895731106586825),(596,1540278906820018198),(602,968389381894357081),(605,9187564043225710379214),(613,1837521980254421017),(614,96722588789153246367694908),(618,8486322008206566809616),(626,96768768655499),(628,55617339787098760923045914),(629,123709622419609),(630,136903761952921),(631,576514633339748394),(632,132502963167313),(634,136904768725208),(636,113810125013131),(639,96216798019623),(640,8154411254464099434638),(650,1837521980522823709),(656,14832697501),(658,1013428677374443677),(659,1441222253865246745),(660,106394622638968623977996375),(661,1585333595798102089),(662,132502963200105),(663,8855473083357954695207),(664,963870386419859479),(665,16107962497),(667,157232243384334),(669,1585337444088873040),(672,1585329197751664719),(673,10551893428619366809617),(686,75264192600711142965821614),(693,8486466157489234174016),(694,13208413748962376736809),(695,554655172496268449266531500182),(696,1585329197751664657),(698,1020099166546597742856454520880),(699,38690090862199910749888537),(702,576494839244439566),(708,500916914189722934589693033385873897816104),(711,1117024664486740134),(723,38688024556625685324677134),(728,36574175444400737622671416),(730,13577348635934797389872),(736,508942496181977135),(742,1855545175393804336),(743,576524529481269298),(749,2066283061724846407694),(750,13726043988679308247090),(752,1080969473349263407),(755,576514084792107070),(757,1085484072322023622),(762,101167352111273),(769,157232243384342),(771,4722645736836559159318),(772,28455206974),(773,4464621029225822404656),(775,4722911482202137542712),(777,792356585258722914493996171311),(778,1035933472109625382),(779,213856219643910),(780,8486466158039661658246),(781,216055242899462),(782,213308745809960),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,28992077886),(787,3449191),(788,28186771518),(789,3514655),(790,3547451),(791,27918336062),(792,3481873),(793,3449113),(794,3514649),(795,127558852329543),(796,28723642430),(800,238047489024014),(801,70372099964954),(802,216057524879400),(803,220455571390504),(804,25995004526041467670028294),(805,576494839244472342),(806,4362469405),(807,3186983),(810,3350823),(811,1504253408134668358),(814,827009236169709322316370542671),(818,508960090113040446),(819,418880949934686236),(820,3383607),(822,3449143),(825,3547447),(829,3350841),(830,3383424),(831,1771099123350428106769),(834,74961887183172657987985472),(837,576514084523606078),(838,576517381850382374),(839,576524530555174974),(840,2892097),(841,3547457),(843,50180425800181940729301195231133532202),(844,1288077325875011610),(845,911181903773496907051444265040),(846,64685206127272410331078795),(847,4722762847470307696671),(848,224306009833544),(849,1842034374364004401),(853,3023183),(855,864777993632219166),(856,3481935),(857,3514703),(860,35364253437535940730224658),(863,436884901674221593),(864,8486322025807343861928),(865,26599578080276728162492430),(866,100953275899579284265820174),(867,3514711),(869,8892344068353730928655),(871,9150670554527931392200),(873,101167352037523),(875,166029477404686),(876,1013428127820030159),(878,66498668621138906093764750),(880,33853797224871843798065196),(881,3481959),(882,86446498006573944232460342),(883,886434588447054839993682411584),(884,1837521980254511180),(885,4427723037477165260847),(887,1040449725315760270),(888,3481963),(893,123159664599129),(894,576514084792041534),(895,70372771119130),(896,16443400372),(898,1020135437826175646525613916185),(899,3449203),(903,1035943925054292115),(905,1121523862846480534),(906,1121528813870317779),(907,12282355847),(908,544988887132012606),(909,1035945575999725773),(910,72543149883995151250219034),(911,1040432123062132782),(912,576496490592567344),(913,1121502422705234089),(914,544988887400448062),(915,70372771119151),(917,123623216985053249499414538),(918,576504186167091222),(922,864786795631353905),(934,2213798457073670995982),(938,576517382118817834),(948,1067469673812541582),(964,9150666051475844939918),(966,4722645732437975711782),(968,132505044328590),(969,4722830383871055749134),(971,136905372336297),(975,70372771053594),(988,9150666051476381884584),(995,1085468127255666827),(1010,14832836817),(1011,113813011112078),(1014,4722659243235783974926),(1015,2941231),(1016,9150621011627119288416),(1017,9150621011629736509529),(1018,1035913683047817277),(1019,12322888959833724805134),(1020,932357836364963985),(1022,38688024556625135568863249),(1023,3449209),(1024,3088705),(1026,4722722301327148498961),(1027,544997681681326127),(1028,6789226074625692450975),(1029,3383599),(1030,576494839244472334),(1031,12986944725439260139551),(1032,13872496542763753201720),(1033,3088695),(1034,2066283061724846432270),(1035,9150666050926625685601),(1036,62126769537071),(1037,1049465169229701254),(1038,8855148803293056737310),(1039,70372771160090),(1043,1040449725315334286),(1044,977397681265098894),(1046,38689795660246588066226193),(1051,1288077324264382489),(1052,1040450275608486038),(1054,4722911475605067776056),(1055,13577312602188029632529),(1056,11142617133720371707918),(1057,62265509583912608484024342),(1058,1013423728900579470),(1059,968374535870169230),(1060,11437526296992653131814),(1061,576496490189807633),(1062,132506722082992),(1064,828762947421692051),(1066,4722762847470307754006),(1067,1121528814205984944),(1068,127558852468911),(1069,58032867064539128332206126),(1070,1121523864993988761),(1072,38689426653311919024750614),(1073,1441222253865304112),(1074,3514721),(1075,1121528812863496361),(1076,3416379),(1077,15100797057),(1078,128106460790951),(1080,1040449725382910154),(1081,3481903),(1082,136905372475561),(1083,576494839244496918),(1084,11437814525719537303574),(1085,123709286916303),(1086,1121520016703488200),(1088,10671579270),(1089,2629943),(1091,1292567181607092246),(1092,3449175),(1094,109413756493959),(1095,391843957598052381),(1096,136904701386921),(1097,15089576277628300705802),(1098,1121515066753458342),(1099,113252852031503),(1100,3547439),(1101,968375087236817043),(1102,1040432131183337622),(1104,9150593984536427307062),(1105,38689205292383034577305622),(1106,1121530462063755417),(1107,9150593972441799458873),(1108,170427993604118),(1109,36269877760486248263516184),(1110,932341340804694166),(1113,932341891634380959),(1114,213310893555784),(1115,8486326528305781686415),(1116,118761685704851),(1117,932332543839166598),(1118,788217356300238987),(1119,1085473625686343855),(1120,172627352543258),(1121,972895731307700371),(1122,87421577412742),(1126,9187564042676491387087),(1127,136904835915888),(1130,106114751266862),(1131,2744607),(1133,100615380738099),(1135,136905573990457),(1137,1040450275608510671),(1139,1040432130981970062),(1140,100949475365906288218857486),(1141,10469515325),(1143,15717659162145441464860687),(1144,70372435509274),(1145,995413729243398294),(1146,972895730905047175),(1147,83571004416057),(1148,16443138194),(1150,1035914786183626779),(1152,132505715417264),(1154,3481969),(1155,11806492703664571342873),(1156,1080987070167130256),(1157,16443400371),(1158,1040445877024710791),(1159,12322785372643577421855),(1160,972895727079022663),(1162,132506721845420),(1163,1085469226834428073),(1164,7084382987553988771984),(1165,118211661627592),(1166,5050894460773104542368099266248726),(1168,9187523502031762817175),(1169,113812742193233),(1170,9150269686871960772624),(1171,1918659564040838266886),(1172,8855486620552029077654),(1173,3416435),(1174,1360121175480778766),(1176,100615985488010),(1178,172627352543274),(1180,15089576277628300640262),(1183,170428060852246),(1184,1116976274834137143),(1187,1085473625417785500),(1188,136351119769643),(1189,136905372786854),(1190,113813212414094),(1191,132505379938511),(1192,100617193644201),(1194,11806461178466844139537),(1195,111225640025575111036100625),(1198,96218677321870),(1199,3416427),(1202,134704537428114),(1203,8855148803289835233310),(1205,100615582834826),(1206,1085491220020134095),(1208,1121528813467541680),(1209,10551929466763308425241),(1210,36271648864101102483046444),(1213,113813077770374),(1214,118207567044679),(1215,8486470663288824971398),(1218,7932924202246808387719),(1219,9150670554525783654568),(1221,1085485721589465289),(1222,824246153319178382),(1224,126458870390880),(1225,8855301946026721869968),(1226,9150670557827942711496),(1227,123709622509772),(1229,136904298930380),(1230,116010759012502),(1232,136904768684244),(1233,15101305032),(1234,96768768565387),(1235,126456722907200),(1236,9187577558973267247304),(1237,5608458770086332391440),(1238,932356186829086879),(1239,1085491219147604166),(1240,8486326530506415587462),(1241,70372100005914),(1242,4665484090702750609235246634418192),(1243,119310837670039),(1244,111229698309274075916787783),(1245,11806425149669825175577),(1246,6715398548333900587023),(1250,117661905821842),(1251,3210003707894929006617),(1252,1121520016703504534),(1253,9187564043226247192749),(1254,15906611372),(1255,1121528813870252208),(1256,7626978365443625745080110658600985),(1257,132506722214096),(1258,8523206506205483950226),(1259,3247018808627060531226),(1261,3506368),(1263,131954280636463),(1264,8855148759859864133662),(1265,132506654793897),(1267,67705675646060059024375830),(1269,68008497531913405362946182),(1271,114363102478471),(1272,8486475169637500305608),(1274,10551929457416385798158),(1275,1121520017039089872),(1276,8486331036855090659496),(1277,114363102503054),(1278,13208413754460270772294),(1279,116010826260627),(1282,136904701305001),(1283,1044962121505947848),(1284,1121530463808970968),(1287,1085497266327126161),(1289,172627352502319),(1290,1121528814205984976),(1291,8486475169637231820883),(1292,10551893428619366842385),(1294,977399330801049742),(1296,111230030706454522499825711),(1298,203426093613138),(1301,12322933991431280402446),(1302,9187564043225508987080),(1303,1121523865665069209),(1305,127006882062511),(1306,118761684885575),(1307,132506655056073),(1308,136904701567177),(1309,132506990485703),(1310,132506990485680),(1313,1121523865665241272),(1314,972895730301067417),(1317,130305953980587),(1319,15503319175),(1320,199018182058061),(1321,136904768422068),(1323,15503794342),(1324,1040450275608092807),(1328,132506654998729),(1329,203426094538802),(1334,203417436438547),(1337,100616455241874),(1338,127005875232903),(1339,9187564032779745624237),(1340,136903762043084),(1341,136904701501641),(1343,1121528813870358744),(1344,136905372664009),(1346,16711819465),(1351,9187559539076260069576),(1353,132506990280785),(1354,9187523510828996608153),(1355,6288294709540321106910483858055195),(1356,1121530462130856089),(1357,127558852731087),(1362,1121523865061097589),(1363,114363102224523),(1364,1288077325875011598),(1365,8523364137141049614495),(1366,132506722107595),(1367,1121528812595175628),(1368,11437373169657520111647),(1369,108207753123015370616922210),(1370,66498853124626031253307535),(1373,199018181902347),(1374,127007486042247),(1377,100067437764751),(1379,727942899128487870845396770822),(1381,8117531279314249793682),(1386,136905372786886),(1390,990907380299702411),(1394,132506654875817),(1397,1116992773347090489),(1398,968387729405624455),(1399,224852208476166),(1400,1747432393037717551),(1401,19646963250823612227272719),(1402,1085463728873414798),(1404,932356186829086859),(1405,8486322025257252274310),(1406,96218408665226),(1407,1085463728604979342),(1410,936862535235526815),(1411,6789226072426199376019),(1413,67707852753721205614714937),(1417,113811198722191),(1419,127008023109798),(1420,199018853228591),(1426,118209782341767),(1430,72846045570359781437407376),(1433,72543814313632103021019278),(1435,1040449725315334291),(1437,1040432681274695830),(1440,170428060852262),(1442,1441222253865205789),(1443,67707557569739948162424879),(1444,127008022913159),(1445,1585329197751697487),(1446,8523364149785366216838),(1447,8486326528305781686406),(1450,11142617080943813640206),(1451,1035947225669755014),(1454,11806353092076257116216),(1456,927828394320977935),(1458,100949106403997718168084494),(1459,136354877808745),(1460,111225898279992691517685777),(1461,1008923428546789520),(1462,927828395126538267),(1463,1080950782457413659),(1464,1008892084880662555),(1466,7600923336362504347663),(1469,118761685475478),(1472,130304208887976),(1474,1040449175492542598),(1477,968370137823658119),(1480,1085495067438088337),(1484,1085495068646342832),(1486,100949106403997718168330257),(1488,50179614501320403205255507223513284614),(1489,69520060742900351029821599),(1490,510083890325488161882828259462),(1492,126456051818550),(1494,96768768532615),(1496,9187559539074112323751),(1497,1085463728873414795),(1498,9187564045974489211056),(1500,132506655137993),(1501,1085491220020134100),(1503,199018853187631),(1504,1121520016837697739),(1505,1013423729169260689),(1506,70124486651089690659840030),(1508,134702859387048),(1510,1117024664621293736),(1512,1117015863091470423),(1513,1117015867252736089),(1514,8117513263266808783002),(1518,7896134288640320413774),(1523,113259362132049),(1525,196819561537574),(1526,15101075486),(1527,1085463728873529489),(1531,101167352152230),(1533,8486443636193032790150),(1536,8486331036855224877224),(1537,130303940485286),(1541,15975425339125202829350),(1543,13208337187767973437478),(1546,126457662332999),(1549,10847144907794660253719),(1551,233653469462570),(1552,932341891634380939),(1554,91279507839656994017574926),(1556,213857092198406),(1557,1121530462734844057),(1559,9187564043776405405867),(1561,1035951623716331725),(1568,1013430876934668495),(1569,162181455118376),(1570,990911229328965786),(1572,9187564043776405471408),(1575,1918659564041710821382),(1578,1823983689688825871),(1580,1085495068646301872),(1582,100949475365900790123339790),(1583,1040432681274704047),(1588,1639371844329496620),(1589,936862535235256395),(1590,1414216049263788079),(1596,9150404801458388541468),(1597,96768164479022),(1600,1035937327380496551),(1601,5756032695184325312527),(1604,96768768434215),(1608,9150404794861318774800),(1610,7600923328665922953231),(1611,8265136755452319170704),(1616,1121528813870317752),(1617,96768432914478),(1620,2068966728099994729561739118305286),(1624,15089729417609965043752),(1625,132506721951920),(1627,98967926169768),(1628,1612345848115945519),(1634,702640708787593232),(1637,131951059804241),(1640,136349643186265),(1642,117657945514073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2454001881b09c9 0x1e5c36082250422 0x12e2010c8bf0502 0x6d44c941239902) (w 0x3b4235871883bb 0x8042c741e184ba 0x25341c342018ab6 0xe0e25289f086f7)) (q (w 0xdea1e1c26b0e8d 0x29d45c2437b873e 0x1aac5b443c583b2 0x5b40398c288793) (w 0x4c2039c0ed02e2 0x313a017c02f08fe 0x36c47c41318a4e 0x36e65089f90bfa))) (q (q (w 0x3dc325833105a9 0x2cb20b6c6250ce6 0x24521e5c25115fe 0x15e41dd43cd8486) (w 0xaec44e43e38432 0xfbe0878b3a87d7 0x30ba1f8c9390995 0x7640a744138af2)) (q (w 0x21b4211444583ae 0x1562225c5c704a2 0x115e4e785790832 0x15e44e78c590775) (w 0x100c198860688b3 0x11961b580470c96 0x80451984190b89 0x1042238cc5f03b2)))) (q (q (q (w 0x1eac30486b11526 0x3b4023820108e2 0x1bc519838903b2 0x11c600e878b18be) (w 0x1e2c0ec88b91709 0x27d43d6447f803a 0x11fc0518b170ef2 0x17dc3a88625089e)) (q (w 0x3b40238471063a 0x293c037885903b2 0x2400e878b18be 0x9140268a4f1806) (w 0x91600e878b03b2 0x28cc0ec89b71129 0x215425e889488e3 0x11c2388b170f5a))) (q (q (w 0x764519838901da 0x11c6077801d0f16 0x211c22785430ef1 0x2f43d58b850c4a) (w 0x163c14185bf0e72 0x12453980ef08e2 0x32dc001800700a2 0x2e4122825115fa)) (q (w 0x21640ec80ed008e 0x1de2024c01d0f16 0x26c04b87ab100a 0x3bc47380ed008e) (w 0x1ac2c782830e72 0x1e2c0ec8049049a 0x13243614097803a 0x45c3d687510ef2))))) (q (q (q (q (w 0x25c004811b0216 0x28cc1c480ed0f6a 0x124473806f016a 0x1de204bc01d0f16) (w 0x3b402381170afa 0x2f6077806f003a 0x1ce4122c3c91455 0x2404d80870f56)) (q (w 0x25c2f2885b017a 0x158c2a58047059a 0x2d4519838910b2 0x93412a88e700de) (w 0x743c581d90092 0x1eb407c857c812f 0x1eac0518b170ef2 0x1ce418e8751048a))) (q (q (w 0x4dc13a87b30402 0x2cec44e82bb0372 0x1ac0378255012e 0xe2402488e7049a) (w 0x11c42c8a330ac6 0x743c581d901da 0x1ae2f086d68093 0xa04659832b1229)) (q (w 0x11bc1c14097803a 0x2f612d872e816b 0x150a09bc1d909c9 0x2f42100c0790d8a) (w 0x1e72122c4bd0652 0x228a13ac73700f2 0x320a15dc38f0866 0x1ea2194c57d10ee)))) (q (q (q (w 0xe0e023832b803a 0x11c1a981a10ebd 0x11c600e83bc8793 0x32e223fc3d10849) (w 0x1ea2247c4170fde 0x1e1c3a3867f01ee 0x740c781570792 0x3dc3af44a5808e)) (q (w 0x196c33682d5094f 0x13063028077047a 0x1dc12f88150eb5 0x20543d444c18982) (w 0x1e1c3a383c900ee 0x11c0d1818f003a 0x1e1c26087468993 0x68c26481570706))) (q (q (w 0x130602381a1031e 0x12da264c38918d5 0x2b9415444dd9216 0x32ca154c353008e) (w 0x1a043718cb90ac6 0x11c1bc82a5066e 0xde61c1833f0412 0x1f6c2bc82c30551)) (q (w 0x7f2154c35306f2 0x1f6c2a485fb0bae 0xdf412a823308e2 0x11c15483530642) (w 0x123a0fec2090706 0x11c43ed81fd0ac6 0x8cc190837d04aa 0x11c1c183530412)))))) (q (q (q (q (q (w 0xbb437541fd8552 0x6e43ed828706fa 0x8cc00e8875077a 0xd4c2f283830b5a) (w 0x7f60fe82a9008e 0x7f2143c8691269 0x3dc3a642a982ae 0x1dcc3c380770282)) (q (w 0x11c0cd83c9031e 0x82415487470706 0x11a154c33f03fa 0xaa60fe82a90346) (w 0xbb426082a50705 0x7f4104804706fa 0x114421042a98552 0x7f412a84a48587))) (q (q (w 0x11c154828d0412 0x1e1c29b877283fb 0x11c0c7819b051b 0x1dc3c342a98a66) (w 0x50420443798e8e 0x10261b087de8793 0x824154863f10e6 0x63c1bc87870e8e)) (q (w 0x11c0fe85330346 0xaa630282aa83fb 0x11a155c1870f0d 0x1e462e416382c6) (w 0x1f0c228844a86f3 0xd4c00e806f00f2 0x7f43cc834b0502 0x5ac1264471808e)))) (q (q (q (w 0x5c4143863a82d7 0x11c0d1874708e2 0x18141c18353094e 0xa1c102816a850f) (w 0x1e641a58281067e 0x5c431e866d03fa 0x11c0d1874708e2 0x18141c18353094e)) (q (w 0x22fc176893e82d7 0x5c431e866d02d6 0x129c0d1874708e2 0x1e641a5838306a6) (w 0x684023860503fa 0xd4c5f6804706a6 0xaac023416b808e 0xaae5f68532850f))) (q (q (w 0x11c0fe87990502 0xaae15580468697 0xc5c4e78a8508c1 0x2404300435382d6) (w 0x2dac1fd85e308c2 0x2e8c2e385c3036a 0x22cc1a983250d82 0xaac0ab87870316)) (q (w 0x7f43cc801d0696 0x1b020abc16b008e 0xa040b5801d0f2e 0xaae02381fd0f32) (w 0xb5c17680d306f9 0x3dc0b8863d0cda 0x15e418b81770ebe 0x6ec0ab816b0556))))) (q (q (q (q (w 0xa04127806f049a 0x11c30281fd0f32 0x221c0b841778706 0x93412781bb00de) (w 0x7f43cc81a1094e 0x14cc0ab80470c0a 0x55a155c1770706 0x1dcc154c3830552)) (q (w 0x6ec0d084a70336 0x5dc1c1853302ae 0x4bc3e642d7808e 0x1c7421c815d162e) (w 0x342c980b3015e 0x193c38681cb0bba 0xd2430e81b10c46 0x504460833d11aa))) (q (q (w 0xab412a816b0bca 0x152c13c82730372 0xa9416b825300de 0x9fc3a3875f0706) (w 0x7f43cc80470556 0x360ab81770c0a 0x17e023817700bd 0x176c16c81e90019)) (q (w 0x19b4319892b054a 0x68431f86310c7a 0x1bc29b863b10d2 0x1dcc1c182d704a6) (w 0x5dc299815700be 0x11c30281fd0f32 0xe0c29981a1094e 0x36023815702ee)))) (q (q (q (w 0x1c34057c5490bb9 0x24ac46083490c46 0xaa431d81c110d2 0x179415286030282) (w 0x1dcc0dc82ad02d6 0x3413c87db00be 0x7f43cc82ab04e6 0xe0c0ab84a7008e)) (q (w 0x5dc02385330342 0xa941e48602801b 0x66c3b9800d040a 0x6840c78787094e) (w 0x17e1c180470a66 0x1b8c03784ff17d5 0x24fc152866f102a 0x170c2b182ed041a))) (q (q (w 0xa0411388570fb6 0x22fc193875f01ee 0x7f43cc800d044a 0x17c0b58383008e) (w 0x17f44338bc88167 0xa040b5816306fa 0x11c0fe879900be 0x4ba059c0b3025f)) (q (w 0xba097c00d044a 0x165c2ea849d07ce 0x18d4495854f0b36 0x19c433586e30de2) (w 0x81407d82d50cde 0x6043b982870ebe 0x2cc3c3818b0e8e 0x170c2b1821505da))))))) (q (q (q (q (q (q (w 0x1f6c2a48383054a 0x1c8c1908b8110ae 0x4bc45f81630502 0x18140fe8799008e) (w 0xbe0b5805f001a 0x24ac2a78a350ba9 0x158c337866b0dc6 0x15241c182a50b86)) (q (w 0xc845c088570fb6 0x4bc45f82810e46 0x1f3400681fd0f32 0x5ac02f8047005e) (w 0x9440118bfa8167 0xb4c07781bb0972 0xbc3e680b3127e 0x17141768383054a))) (q (q (w 0xc845c08857147a 0x22fc140800d0e46 0x7f43cc805f025e 0x8e0b580470c0a) (w 0x8941138bb5117d 0x5ac0fe8799008e 0x1dca017c023001a 0xdf419f819b138e)) (q (w 0x11c3e6800d040a 0x8c29984f30ebe 0x14cc0238bed02d6 0x740698020801b) (w 0x1e64017816306fa 0x860b5804703fa 0x66c3c3888f0ee5 0x1f3400682ed10d6)))) (q (q (q (w 0x84299838309be 0x36011816b008e 0x1e64006828100bd 0x1d12006c04703fa) (w 0x2440bd402184fe 0x1de405d86ae8047 0x1c82023c0b1005f 0x17e00687b3082a)) (q (w 0x2ce00680851019 0x116a05dc00d0c71 0x1b9c3d9412f801a 0xf742908adc82af) (w 0x58e006837482bb 0x17ba0b5c00d0a75 0x342f94177801a 0x7f600685ec8383))) (q (q (w 0x16ca10ac00d0b6d 0x341b84225801a 0xa1e00685b884f3 0x15f2154c00d10c5) (w 0x342d342ab801a 0xb5e00685e6855b 0x1a7a190c00d0c0d 0x3408f4349801a)) (q (w 0xd2e006860e823f 0x18a21a9c00d0c49 0x343174371801a 0xe0e006860886eb) (w 0x192a1e4c00d0c85 0x3433e43fb801a 0x116e00685268873 0x2d12230c00d0d15))))) (q (q (q (q (w 0x343464471801a 0x1276006868e891f 0x1bf2252c00d16d1 0x3437f44c1801a) (w 0x13f6006890689ef 0x1c82283c00d0e4d 0x343aa450b801a 0x1476006878c8a1b)) (q (w 0x1cb2293c00d0f25 0x343cf4533801a 0x14ee00687fc8a73 0x14a229ec00d1009) (w 0x3440f4529801a 0x1546006882c8a7f 0x210a2bec00d1079 0x344254587801a))) (q (q (w 0x164600688168b1f 0x1020e2c00d0389 0x342c44041801a 0xe9600683a48b13) (w 0xca1adc00d06b5 0x343f64033801a 0x166e00688f08b27 0x184a01ec00d0079)) (q (w 0x3423545a5801a 0x169e006886088d7 0xc52277c00d09dd 0x340b94315801a) (w 0x16ce00689e682e7 0x26d22dbc00d10a9 0x3427445b9801a 0x3ce00680f289d3)))) (q (q (q (w 0x173a016c00d0059 0x340a145c3801a 0x84e00682128287 0x26ca201c00d0805) (w 0x342bb45c9801a 0x176006805c8aef 0xe9a172c00d05c9 0x3414f43a7801a)) (q (w 0xe460068390853f 0x4c20f0c00d03c1 0x341a74131801a 0x5b6006816c869f) (w 0xaea18cc00d0631 0x3419442bb801a 0xca639a8b54801b 0x13722e7cc910e71))) (q (q (w 0x229415c811509ce 0xd1420142b9863a 0xa0406988be89bb 0x176e0d9891681a7) (w 0x1f522efccd10fa9 0xbd420145e78982 0x2e2c45e80088bd3 0x17be17a875e8bdb)) (q (w 0x307a2f8c2a50641 0x1f6a2f9c3830a92 0x1bc42cb85fb8a92 0x8142ce80ed0706) (w 0x16ac4e285108c03 0x1440038227139a 0x16f444a87b88c0b 0x94453984af1702)))))) (q (q (q (q (q (w 0x76442c8a330172 0x89c107804d000e 0xcdc17682e2809b 0xb8e339862d1682) (w 0x12be4a582430825 0xd4a1e6c3cd0ab5 0x1ea43f082a51816 0xb8c1a9435786ae)) (q (w 0x1ea43db80ed054a 0x16f427281bb06ae 0x181402684af079a 0x180452582050b52) (w 0x156a026c227041e 0x2d02107cc030b7a 0x13410842e385ee 0x2a9c108404d844e))) (q (q (w 0x13411385ab088e 0x16ae247876c86af 0x89e11383570b51 0x129a1abcb190f01) (w 0x1bc49145a98342 0x1ec465c879a8b7b 0x172615285c88c03 0x1f62302c6650f49)) (q (w 0x1dc29346078676 0x1ce43d887790a4f 0x13743b3460986b2 0x83461044dd8f56) (w 0x1bb416785dc8c1b 0xbcc32386230e16 0x229c1fa42cf85de 0x7f440082788c1f)))) (q (q (q (w 0x306c16941fd85ee 0xc8c0dc461185aa 0x157c3d8431f863e 0x158c1948a2b0a9a) (w 0x2ec09788990d66 0x16b42f080ed06a6 0xc8e39c84350f16 0x28aa1dac3b50ccd)) (q (w 0x18143d0455f8712 0x2f743dd46058f3a 0x18964d5873e8c27 0x328450482c50371) (w 0x9e2314c27d04ee 0x124c05d462f85ee 0x28b425d8a808927 0x18ce47587b68c63))) (q (q (w 0x2fda31ac397029d 0x97c293463985da 0x149e07683a484bf 0x18ee0448449083d) (w 0x3bc31ec0ed0555 0x190e03787870c7f 0x1092323c0770555 0x23d44bd86438c86)) (q (w 0x190a325c0d5095a 0x114c5e9464387ba 0xdc444484a30532 0x1f341cb87990556) (w 0x3b4093801b043e 0x1e1c06a846701de 0x151a093c96b0c96 0x190c093421f8a02))))) (q (q (q (q (w 0x3b424987cc824f 0xe2423380ef0a03 0x124a093c1270962 0x1424212449381da) (w 0x354094801f004e 0x32e43a04027824e 0x1bec3f046438e6e 0x1ebc18c87b48c97)) (q (w 0x196434485a48cb3 0x2232dc799023e 0x247232fc0d5003e 0x197c21246618ac6) (w 0x1e1232fc0270962 0x4bc2a481c30cc2 0x20744b3878112ae 0x1ddc399877f0f06))) (q (q (w 0x127455287448cc3 0x190c2a483b90ac6 0x70c1b8862704be 0xe2e1c5817084bf) (w 0x19cc0e1887904bd 0x191c3a0425f86a6 0x97c4de82aa893b 0x18ac330838b093a)) (q (w 0x2d3408f80bb0df2 0xc31d8af90f32 0x3bc07685eb0cbe 0x12c4256812708ce) (w 0x47e284802708de 0x97e3ef820906c1 0x108a1c5c0d51625 0x9c258838b0db2)))) (q (q (q (w 0x21ec10f438b823e 0x27ac092421f88de 0x3541c5821f003e 0x9c25884ad024e) (w 0x12c41e34125823e 0x9c36c8027024a 0x26c10f4127823e 0x12c408f8125024e)) (q (w 0xa5a013c027095a 0x3bc249411f92a2 0x12c425487cc824b 0x49e23380ef0712) (w 0x49c212801f1175 0x35407680bb0d8e 0xd8200fc509004e 0x2172013c52f046a))) (q (q (w 0x192c0e040d58b0a 0x1e5c20981e2824f 0x3b42f8421f803a 0xe2e2558b5686c3) (w 0xf1e471801f1071 0x942209ca3b1329 0xd1421f427d84fa 0xf1c3f28870887f)) (q (w 0x12ae03782ac893b 0xe7c1e384d71051 0xab607c82ac895b 0x9f226bc0f11125) (w 0x269c277427d83a2 0x11742e2452f81da 0xe9613583a48b0b 0x17ae2a789110ba9)))))))) (q (q (q (q (q (q (q (w 0x23ca045c08b02f5 0xd243e645f19236 0x2cda1a4c389073e 0x5fc5d2463b8236) (w 0x45c0a48007000a 0x1efc23185c08293 0x191e4ce85108c87 0x189218dc31b0be9)) (q (w 0x3b4079802d0866 0x3b418c87c08beb 0x198607680ba8cbf 0x3b41a9466b8c56) (w 0x19be263816a86a7 0x3b43d7830507e9 0x19de076846087eb 0x6da1e4c2050791))) (q (q (w 0x10742598089132e 0x139c03141b7884a 0x1054201467d878e 0x14da33fc0ed0f66) (w 0x17c29c862b046e 0x10543b787830176 0x23bc29b423781da 0x18ac150821703da)) (q (w 0x13dc29c867f00be 0x1dbc3c180bb07f6 0xc8202fc0ed082a 0x101c230432181da) (w 0x17a20ac0ed0b6e 0x106c57e405f96de 0x147220dca3303b2 0xe0c439892d15e6)))) (q (q (q (w 0x3b41ba446181da 0x17a607685e886eb 0x10a41c786570981 0x188432986e90396) (w 0x51c04184150c3e 0x1acc29983fb0556 0x2ee0f480ed0176 0x12da155c0ed05ad)) (q (w 0x3b411f410d821a 0x8f6076823c847f 0x58a11dc0ed0475 0x3b40b8416381da) (w 0x5be076816e82e3 0x9e216ac0ed05a9 0x3b42ba427981da 0xb4e07682d285af))) (q (q (w 0x274216cc0ed05b1 0x3b41a5457581da 0xdc607683708697 0x1caa1c1c0ed0705) (w 0x3b41fd467f81da 0x1a060768a1887f7 0x1302247c0ed091d 0x3b45ae44c181da)) (q (w 0x1a2e0768ba08d0f 0x1c92346c0ed0e31 0x3b4285468f81da 0x1436076850c8a17) (w 0x14f228ec0ed0a39 0x3b40b0453d81da 0x1546076855082c3 0x19922bec0ed0af9))))) (q (q (q (q (w 0x3b42d8466581da 0x182e076860a8b63 0x150a34ac0ed0d2d 0x3b4266454381da) (w 0x1a5e076892c899b 0x1c1214dc0ed0535 0x3b4235469f81da 0x169e07685a688d7)) (q (w 0x13ba1b9c0ed06e5 0x3b437244ef81da 0x16ce07685b28d4b 0x16e22dbc0ed0b6d) (w 0x3b427445b981da 0x3ce07680f289d3 0x170a016c0ed0059 0x3b40a145c381da))) (q (q (w 0x38607680e08287 0x100a109c0ed0425 0x3b42bb440381da 0x176076805c8aef) (w 0x17021d3c0ed074d 0x3b41c845c181da 0x4be076812e8723 0xce21a7c0ed069d)) (q (w 0x3b40b6433981da 0x36076800c82db 0x1192059c0ed0165 0x3b4194446581da) (w 0xc6607683188653 0x16aa100c0ed0401 0x3b432c45ab81da 0x137607684dc8cb3)))) (q (q (q (w 0x18ba0fec0ed03f9 0x3b432d462f81da 0x17ce07685f28cb7 0x1812308c0ed0c21) (w 0x3b42f3460581da 0xe9607683a48bcf 0x190a307c0ed0c1d 0x7435240ed81da)) (q (w 0x1a603481e48c87 0x161a0f2c5ad1441 0x19ac29b458782ce 0x1a963bc866b8eca) (w 0x8f2353c3a70e61 0x5bc355c2a90666 0xd4c31586931132 0x16fc21046ad93b6))) (q (q (w 0x76404d885909ca 0xe24068815c8d5f 0x252c16187cd0c96 0x1bc58b856114ae) (w 0x147436b87730376 0x22643db825b0c9a 0x82433083530d8e 0xf743578799003a)) (q (w 0x1b0e23384928d5f 0x1abe14886af0e8d 0x109c26081710efd 0x18ac03789af083a) (w 0xefc4e946c58cc2 0x144c3628419075a 0x2d3c077801f0a22 0x14c30c80990136)))))) (q (q (q (q (q (w 0xf7400380030936 0x1ccc12d884080a7 0x22da1dfc7990ef2 0x22641df817101de) (w 0x26c33083530c56 0x74003806f0132 0x1d5a362c6af0522 0x136c0b587d307ea)) (q (w 0x16ca1fac4bd14f2 0x36a26dc77f16e2 0xa7412a82ed134a 0x1f84288850b04f2) (w 0x53c26085130f6e 0xd4c349801d0006 0x36c09084da81b7 0x1a4c1fa84b701de))) (q (q (w 0x11bc330835310ca 0x11bc0ae801d0c66 0x1084213894f088e 0x14c3e6898b0586) (w 0x14e36283dd0d5e 0x185206dc9e10ef1 0xe2412a81bb0a16 0x2be447389a504a6)) (q (w 0x12c028801d07ba 0x12c14f87988097 0x12e09f801d0c66 0x19aa06dc63301b5) (w 0x1dba1fac01d1032 0x36c1fa87b30b26 0x26404d87990bc2 0x18cc029806f0112)))) (q (q (q (w 0x20643db43f5803a 0x19ae00e86330b67 0x47a111c01d0445 0xc4c490411f803a) (w 0x50429c46af8e26 0x6ec2d582410a73 0x814106811f09ca 0x30822d5c389003a)) (q (w 0x16ac02b895d02ca 0x2be41118619108e 0x59600e83dd0006 0x1e6433582130f65) (w 0x74319805302ca 0x1f7a0b2c04b07ea 0x1e6400e86330b66 0xc30c421380a6))) (q (q (w 0x164426d422387ba 0x144447980ef03f2 0xf74111884708de 0x95428541f9870e) (w 0x7e402481d909ca 0x8cc3fc8bc30fce 0x12c1fa81650426 0x14c00e83dd0c66)) (q (w 0x2a3c2c887d48097 0x88c1c5846f1882 0x148400f899d03b2 0x26c57c87e702ba) (w 0x12c02983dd0006 0xe041cc81b682cb 0x12120dbc3dd02ba 0x7e600181b7003e))))) (q (q (q (q (w 0x178407781711081 0x26445b862b1132 0x19841a9806f0112 0x7400381f90446) (w 0x2f342ac41f98f32 0x84e1cd8a7b083a 0x25221c0c06f0d2d 0x17843db851d08d6)) (q (w 0x2f421ccc4270f32 0x17e41cc81990322 0x10841c485570942 0x121c0dd8381084a) (w 0x7c23b8965133a 0x2264109815d08ce 0x1f7c33083530d8e 0xf7400387cd0172))) (q (q (w 0x5940fc8799003a 0x6b2109c0530096 0x264243887b0cfa 0xf1c43881b70112) (w 0x5940fc82130dde 0x14c00e83dd0096 0x14e0d981e28097 0x596285853f0f35)) (q (w 0x1bbc025805115f5 0x6ce04d800307ba 0x6de28885130bcd 0x1084213894f08de) (w 0x7e604d83dd0366 0xf7421080c31665 0x2d9c14342138136 0x2a3c21c86f90fbe)))) (q (q (q (w 0x84c288846f0716 0x1f9c57c800303f2 0x6cc3778421084e 0x7e612a809b07ba) (w 0x268c43d846f0a21 0xf7404d84210fce 0xdf4260860e8427 0x57428883550a26)) (q (w 0x108421387e708de 0x78c0da81f51762 0x21b448a83530d26 0x2bec1068af909ca) (w 0x6cc10981f90006 0x12c04d83dd0dde 0x185409986868733 0xdf409e86330faa))) (q (q (w 0xd4c349835501d6 0x1ea417187e081d7 0xb8e1a986730c2a 0x64c0b5848f0fe5) (w 0xe2c07582e30faa 0xe1c1fc8511003e 0x2ec433088650732 0x7dc0fa81b5122a)) (q (w 0x13940dd81e310da 0x2bec106821303f2 0x1f9c00380030366 0x10842138af90712) (w 0x12c04d83dd0dde 0x4fc319816481d7 0x269412a804b02a2 0x5961fd878682a3))))))) (q (q (q (q (q (q (w 0x18ac5e286990f51 0x6843ea86610cee 0x1f340b28531063e 0x94c436815104e6) (w 0x4fc0288155134a 0x10842138af90096 0x14607583dd0136 0x1c4848b331595)) (q (w 0xf7404d81518842 0x3ca0b2c05101d6 0x109c3ea8165033a 0x3ac04d83dd0842) (w 0x144429886c282d7 0x5ac4d181a1031e 0x14457c83890fce 0x3ac3e6809b07ba))) (q (q (w 0x21b448a416b8096 0xa04272860d033b 0xf7457c804b02d6 0x6760ce84e482d7) (w 0x58c3c38ab10f35 0x12820d9c6930ce6 0x6d63e686c90c96 0x6cc176813d0265)) (q (w 0x121c4568715036a 0x5740738467003e 0xf342ad806d0376 0x6e40ce82550b7e) (w 0x12c3e68af90712 0x9f401a8421129e 0xc3f380eb0c32 0x144148816b0586)))) (q (q (q (w 0x183201ac09b07ba 0x15a01ac03504ee 0x2fa036c20d0456 0x26c036805712ba) (w 0x39e3f28c44817f 0x1e242c080c3052d 0x1b405f82430ab6 0x3ac00186190842)) (q (w 0x5ac04d805107ba 0x9142db406d806a 0x1f340c8817f0a62 0x394060813c817f) (w 0x2baa060c1290352 0xbb42ff80c1030a 0x2fc31987b70806 0xe245e1844901ce))) (q (q (w 0x12c436816b0842 0x13944ea81d115f2 0xc0758619000e 0xf74028806d049e) (w 0x41424940bf8136 0x1ea445685f9008e 0x39c233801f12ca 0x5944d1887b0a22)) (q (w 0x1b4272886d017e 0x1f34028816b006a 0x1f9c210838901d6 0xf74003809b15f2) (w 0x65406d40358096 0x1ea42498531020a 0x13e43e684250712 0x1444233801f08de))))) (q (q (q (q (w 0xb0c3cc804b0a36 0x1082023c03507ba 0x11e1ee804710f6 0x126c028c3dd02a1) (w 0x2a3c303406d808e 0x14443d48a1d0c12 0x1f9c2108b331212 0x1f3437783531132)) (q (w 0x11c02583dd00da 0x1b601a87990bc2 0x13e400f8b330a21 0x1b602383dd00da) (w 0x1f341118ca10cb5 0x13e40d78111026a 0x109c02380350096 0x18cc210894f01ce))) (q (q (w 0xf7403687e70a42 0x3bc26084da817f 0x88c504865a8183 0x2fc06085f10f9a) (w 0x144c29084950c66 0x1f9c02380350096 0x253c0738447084e 0x2fe1ee806d0842)) (q (w 0x1c442c781270e89 0x4f417684390cb2 0x1c542b18203035a 0x13e43e682230ab6) (w 0x144400f848d08de 0x253c0738069017e 0xc0368421084e 0xd43cc804b07ba)))) (q (q (q (w 0x10243c34047808e 0x14c4280406d8e8e 0x14440d0846f08ce 0x11c02589a310f6) (w 0x10941c484210fce 0x81403640bf87ba 0xd4c1fe889900ae 0x1e64237894f070e)) (q (w 0xf743f38421006a 0xbb409387e080af 0x124c388853100ca 0x12343e684670872) (w 0x39c2ad87150ac6 0x11dc1118ae500d2 0xc00f805700a2 0x10840238035000e))) (q (q (w 0xf743f384250712 0x2aa2003c0bf0096 0x1e8439f877f00ee 0x1f3433084c10c56) (w 0x144c1fc80c10be2 0x2fc003851102ba 0x108421380350f32 0x1e02583dd0fce)) (q (w 0x13e40c7801f036d 0x11c2108427000e 0x109c260400787ba 0x144c023c4210faa) (w 0x13e41ae801f0a22 0x11a028c00707ba 0xf7428885131346 0x158c19381e4808f)))))) (q (q (q (q (q (w 0x1f7c3f08a950bfa 0x10e437c87990632 0x1e84082877e80af 0x88c254853100ae) (w 0x122c23786c70f9a 0x109c224866101ce 0xf7421284210712 0xd400382910096)) (q (w 0x11e023846700a2 0x1c1ee84530841 0x1e1ee87e7008e 0x188435483d70b31) (w 0x32434b8235002a 0x18ac1ab863d02de 0x1b5c1ba895f0cc2 0x1352023c3531132))) (q (q (w 0x2241c08967004e 0xf8402340278132 0x262c2e283870b3a 0x1b5c12a8027129e) (w 0x11bc5a683531132 0x12c01c8003080a 0x26403780350f32 0xd5a01cc3dd000e)) (q (w 0x3bc2e281710b3a 0xffc25984b70832 0x257c36b8255004e 0xd4c1ba862b1132) (w 0xe4288849d0cc2 0xd43cc804b07ba 0x9e003809900de 0x1ea201cc5db128d)))) (q (q (q (w 0x1e1c330862b1552 0x1f34003809900de 0x1ea2003c04b004e 0x1e6409f85c90096) (w 0x9b2003c007006a 0x17fc36980278ac6 0x130c25f8666806b 0x1ac4260880f0cae)) (q (w 0x11e21c86d10706 0x1b82025c0ef02e1 0x149c21682b7043a 0xc641a5857d0726) (w 0x15e359866080a3 0x1c02034c97d0821 0x284576406d8592 0x96c03d823c8113))) (q (q (w 0x2fac37183828133 0x1f3466a82ba8143 0x1f343af80fb017f 0x99c65886e88183) (w 0xf4c201867704c2 0x102c31984330c9a 0x1edc0be8773071e 0x1f3421980c1030e)) (q (w 0x15c3fb40c180ae 0x1e1c08283388193 0x322060c7cd0182 0x1f3421980ab00b2) (w 0x4240aa83948193 0x1f8466a817b063a 0x1bc3e683190cee 0x15c5ce87f70f32))))) (q (q (q (q (w 0x1f3421980ef00af 0x36e06480c10f52 0x36c05f810f00ad 0x1f3406087a90192) (w 0xd042c440578866 0x149c28586f903e2 0x74a05fc439025e 0x15dc19086610b96)) (q (w 0xb52060c2fb01f6 0x32617b81770b96 0x1ce206dc4150c79 0x1ec43d9877906f2) (w 0x39e12a823e81cb 0x8da046c08d15fd 0xf5455d40eb96de 0x13dc16883fa81f7))) (q (q (w 0x8440298afc8223 0x4a62ce85f280a7 0x5461c783470cc1 0x25d20aec2a50f49) (w 0x58c2a082b3076e 0x59634486d10552 0x5ae18b8a791411 0x32820bbc5791891)) (q (w 0x5aa0c8c31714f2 0x2cea0c8c191058a 0x6ec169419d87d6 0xdf412681a985da) (w 0x230419e833f040a 0x6ce15286710d06 0x10a420783e50981 0x5920dac6610d66)))) (q (q (q (w 0x6de14382150442 0xd041a181e704dd 0x74631783591092 0xb620e9c04106a5) (w 0x19041a941e38376 0x7d657e879883cb 0x94412981fb196d 0x7e6319853e83ef)) (q (w 0x7ee12a85c50bc1 0x243a108cbef0f31 0x3bc1b0421391ae 0x25604a8798842b) (w 0xc742ff805b14e5 0x1e6202dc115148a 0x1a433242218506 0x1ebc3d581df00d3))) (q (q (w 0x74a111c6610d66 0x46425b41d384ba 0x20c577411988ea 0x1bc27f82d88457) (w 0x8d61a9863d0ce6 0xa042578457049d 0x19dc278857c846f 0x44009848e8487)) (q (w 0x7b40f4823a8027 0x91613b87988477 0xaa2126c3430d29 0x1a44266426d8686) (w 0x222406484a284e7 0xaaa064c7ff0cda 0x109c33b42778a26 0x5bc021815084fb))))))))) (q (q (q (q (q (q (q (q (w 0x10b40af81ab00fe 0x113c44486b10cae 0xe0c15586770206 0xe3c2d3835306e2) (w 0xa4630f86528087 0x51c0b942978396 0x72c328861b00fe 0xa9449f82d905f2)) (q (w 0x1ee20b9c3530ce6 0x204c5a040b98172 0x22a20e5c5630382 0x95412142b7820a) (w 0x2c42d887828577 0x1f5a162c7790f0a 0x282164c7bd0cca 0x8140dd85f30a5a))) (q (q (w 0x1ce42af832285a3 0x198435982bd0082 0x1e642f0823f0376 0x2cea15ec3531132) (w 0xc741f741f783ee 0x9e413585ce85a7 0x310c30842e38552 0x7640ce81f685f3)) (q (w 0xbee182803283ef 0x5bc077806f03ed 0xc7e330862b07f6 0x7320e8c2a503a1) (w 0x15cc2ec834103fa 0x1bb43508af10ca2 0x5431086170c36 0x2a453941fd84b2)))) (q (q (q (w 0x9542558afc8153 0x672191c3630d3a 0x6ec1c0433981de 0x72a19ec5610846) (w 0x2c5c54d84bd0376 0xc7c3cc41cb878e 0xb5a1a3c0b3067f 0xa1a16bc26b0882)) (q (w 0x1a520b2c43102ca 0x22842d8434b8412 0x2a40fb43558f42 0xd643d440a983b2) (w 0x1acc25e820083ef 0xd4c3308677089e 0x59637c81648403 0xfec06585d914d9))) (q (q (w 0x188c61486170d42 0x1f41a1892b0c3a 0xc0c21b843b0102 0x74c40c83cf05fe) (w 0x1e621abc5c103c2 0x9a417c437d8172 0xfca1c0c3430682 0x96412b80511852)) (q (w 0x36c05986ad0206 0x131433284c5010a 0x1a24136816480a3 0x32608280c881b7) (w 0x6543a983050559 0x1cec12d85930ece 0x5960b386cb08be 0xd8212cc6330805))))) (q (q (q (q (w 0xa32136c8a7020a 0x317c3cc87c3010a 0x100c315825505da 0x18cc0b386610a16) (w 0x50446087a8851b 0xd4c201862d18f2 0xe2e14682ad8c66 0x1b443f083150fa9)) (q (w 0xe5651b87cd0872 0x1f521ccca330f31 0x1b443e187df1696 0xe2c29083950872) (w 0x12c44ce43958a26 0x239c02a8afc8737 0xf7c1418a0e876f 0x83c1db804f014e))) (q (q (w 0x111409f839b0a22 0x2d240b3831f1466 0x5414881cc809f 0x51c0a286d703ce) (w 0x21400ac5330d2e 0x2264166854b068e 0xeda053c7c306a6 0x1eec28883d103e6)) (q (w 0x13c09f83890736 0x1e6418f8a3303b2 0x1acc1ca87e1014e 0x22341d4404f8cc2) (w 0x49c3cc82ed1466 0x281c2b187e1014e 0x13e21c8711009e 0x28dc2bd83bb14c1)))) (q (q (q (w 0x10cc100404f809e 0x7460e887a8814f 0x6d40a3814503f9 0x21429986970166) (w 0x1a2429580a703a2 0xdc433684390da2 0x1f540fb83531132 0x16b42a587c30fc2)) (q (w 0x10cc0e841f3809e 0x10e434480510632 0x1f843ea83710cda 0x13c0f987cd0f86) (w 0x8f2027c54b0b5a 0x21412e80db1016 0x1f043e987dd1292 0x7f434b40518f32))) (q (q (w 0x6d40a3814504ba 0xd1c299852b0d5a 0xd4c44c854b010a 0x1efa0f9c4390da2) (w 0x74a0f9c1f306ae 0x1440f987d1018a 0x152c0b380b90f32 0x2cc3084051809e)) (q (w 0x79c30e864f1852 0x2d041a183410202 0x5741ac862f08ca 0x1a243df87a5016e) (w 0x2de1b8866d0872 0x3161f689b90cad 0x31415681590ccd 0x14ac5a586650902)))))) (q (q (q (q (q (w 0x1acc21c86f90da2 0x3162a580b70cc2 0xe4c0b182a50701 0x314231879d01da) (w 0xdc433684390d12 0x18ba062c54b016e 0x201c1ac82a50702 0x2dc06287a1114e)) (q (w 0xdc4344866d0fc2 0x152c02780510872 0xd1c5ba8014809f 0x152c0b382cd0092) (w 0x561a988990f56 0xcda027c04f0f6d 0x194c0e64051840e 0x2de0408c550d16))) (q (q (w 0x2af4003863b0011 0x1ab405b850a818b 0x4fc0688510816f 0x28cc18f841b0712) (w 0x34633086c7000e 0xbfc05b8ca908c1 0x49a05bc2090606 0x2dc1f48033076a)) (q (w 0x16dc250810308d2 0x1e6419e838901fe 0xc54213851301a2 0x1a4c2a584c50632) (w 0x1c4436883531132 0xb3433086c70872 0x13c06287cd0fc2 0xbdc0e540b78faa)))) (q (q (q (w 0x3243d440d18f52 0x3443e68371098a 0x32413687a08193 0x1f8405b80d10f9a) (w 0x1b4c004404f809e 0x13c3db40b783b2 0x3262398bd4809f 0x5041a281110065)) (q (w 0x5c2068c4390d12 0x8ac1fd40ed8202 0x147c14641118c7a 0x11bc151415d809e) (w 0x138408a8547096e 0x2409b8798822b 0x12dc07781710d96 0x151c45c8bbb08de))) (q (q (w 0x15142ba413782ce 0x149c12a8137097a 0x2d2408a875f060a 0x18ac21c87110d12) (w 0xd343cc41158cc2 0x1e6209bc06f0d96 0x127c054841102ca 0x16fc09b863d01de)) (q (w 0x151c213845f0b76 0x19843598167097a 0x6540a08772826f 0xc143e1875f068e) (w 0x281c2b181370afa 0x2ee40ae81150f9a 0x74a08ac04f0fc2 0x6645b04137810a))))) (q (q (q (q (w 0x59c0b8858702bb 0x2bc20b2c6610c56 0x72e0b786ab1852 0x225c0b789df0d55) (w 0x226408a80b90f32 0x19841a986890c56 0xc8a08ac0150872 0xbb409d832d0672)) (q (w 0x2af400381d9016e 0x268c4b680c513c6 0x45402784511772 0x16b427580e0839b) (w 0x27ac16140e1897a 0x1c1c283d909f6 0x10e407087e083e7 0x25b422881cd03e6))) (q (q (w 0x2af45dc80c51346 0x1edc0b3804f022a 0x226412f8746818b 0x2064319819906a6) (w 0x2e43cc87df009e 0xd8205cc7b7018a 0x1ea40ca8133094e 0x1edc05c804f0716)) (q (w 0xb544418278818b 0x275a070c133094e 0x10743b983890282 0x13ac27083d90f9a) (w 0x12f4228863301c2 0x268c4b687a9054a 0x2e402780c51772 0x1f8434f875e81c3)))) (q (q (q (w 0x4cc25382d50cd2 0x1ea415280e1032a 0x2ee44d1896d097a 0x2e4062804f08a2) (w 0x2e605c87a8809f 0x41423282f70fc1 0x13c03187cd0172 0x14e2027c7b7018a)) (q (w 0xc040a740b9868a 0x386592814e818b 0x11e42678a510c91 0x112433b83190d1e) (w 0x1d1a08ac405084e 0x1114070808d00ae 0x1f6c31a87c3029e 0x1bcc12b85a2811b))) (q (q (w 0x2cc0428c290d5a 0x1f0c22a89ee81c3 0x1d1c1f383d101c2 0x8241d38bbf09de) (w 0x53c005808d0f32 0x257c3ed85490b5a 0x3f435c400b879e 0x17542e883410686)) (q (w 0x18bc2b6832106ce 0x2c3d482a505ee 0x1a4c33986270e0e 0x1f841a9854906e2) (w 0x1e62005c04f0fb6 0x29142ef408d8c6a 0xaa070c4bd0c96 0x1d7c04780310226))))))) (q (q (q (q (q (q (w 0x70433283050f86 0x2d9c3f0814f01c2 0x3bc23384b48057 0xc842ea85b1024e) (w 0xac3d482a505ee 0x27f43a381bb0712 0x15245b382d70772 0x1c443ed87e10fbe)) (q (w 0xdc438386270872 0x1f54027800b0057 0x165c63484ee8017 0x1bd438685dd065e) (w 0x1c1c1a083430c46 0x79c050403186e2 0x100c293803103de 0xfc30f40e18a92))) (q (q (w 0xfec0b784ef001e 0x17741538331065e 0xd0c31181b10e1a 0x1c1c330862b0682) (w 0x6543ac403f86e2 0x1c40b741138eda 0x3d407881310c3e 0x6c430e826f00e6)) (q (w 0x1ce0cc874680e3 0xe9c03940f184ce 0xc1429380f100e2 0xd041a181950ebe) (w 0x10e434485ad0c66 0xf2038c6610c56 0x1dcc0a0843f054e 0xc14181875f032a)))) (q (q (q (w 0x18b4038840305fe 0xf63f0800b06a6 0x724059825f0885 0x1944614859f075e) (w 0x18742da82870d6e 0xc0c1b686230c8a 0x226421c86f905ee 0xd0400b87df06a6)) (q (w 0x167c11240718686 0xec435040738612 0x58440886a30906 0x1c441a080710a4e) (w 0x15244fe83b90872 0x1f7c1b886270fb6 0xc0c131830680e3 0x142c317881905fe))) (q (q (w 0x5c03980710806 0x2d9c2a483b913fa 0x189c4af87db0fbe 0xdc41e786890df2) (w 0x2c29a804f0872 0x2e3db803d0fc2 0x1fc13482630535 0x2243cc403d86e6)) (q (w 0x1ce1cb879880e3 0x11443c886cf0585 0x167c1f482248113 0x246207ac6a101e3) (w 0x12ec4e78ca10c52 0x49e2bc83bb07c6 0x4c636681b50a31 0x5c20b0c26902c5))))) (q (q (q (q (w 0x51c57784d70106 0x586179816082c7 0x226a076c08301d9 0x138c53f41b18626) (w 0x1c0425b41c1834e 0x5ae18b816b14f2 0x1ad40b582550081 0xb7c10c8427121e)) (q (w 0x252c3578a530372 0xe2442c8799140a 0x1e6404285790ab2 0x2c318857910b2) (w 0x18cc13941c98f86 0x73628985211696 0x97414380410e05 0x113c02541ef810a))) (q (q (w 0x104425e86b5096e 0x1b72025c43106ca 0x12c03788e7076e 0xe241cd88cf039a) (w 0x2c2bf81d91466 0x7361cd85608097 0x7ba0f9c8cf0015 0x12c3cc81f30862)) (q (w 0x12f42ae404b8ac6 0x1b6c48785410712 0x10c412e80410d6a 0x21643cc80850fbe) (w 0x1060e4800b0096 0x199c1e983ed0b31 0x2d2c25f84c30666 0x1a243ef8665099a)))) (q (q (q (w 0xd1c0a084390da2 0x1041e7895f0f9a 0x282020c7c30392 0x89c2c2404b8ac6) (w 0x1d040048bb30506 0xaac25e82e68143 0x27c20e4c5130a06 0x6b20f7c46f09b2)) (q (w 0x2860f780a10156 0x282055c4e31501 0x1c4a050c00b02ce 0x109c03381b90096) (w 0x73c1ed84bd0cee 0x29cc00484b90376 0x12e592863d01de 0x18622e828300c1))) (q (q (w 0x243e380370e8e 0x284053804b00de 0x2c9415c81c90756 0x7bc1c3812d02ce) (w 0x12e00580410156 0x3bc53981bb0d2d 0x2141a985331132 0x104096804b0f32)) (q (w 0x19e37482aa8097 0x123c1e881bb0c8d 0x144c3ed838f02a2 0x40c09f8aef00ce) (w 0x6d431e816f01de 0x1882050c6610c56 0x10a4203806701fe 0x20c33086c70982)))))) (q (q (q (q (q (w 0x1ba4021406780fe 0x195c07f862102a3 0x1fc03387db071e 0x1b1c35980a10106) (w 0x10402587cd0cc2 0x1a8c1af80f48097 0x16c3ac845b09a2 0x12f4240826904c6)) (q (w 0x1f5c16480db1696 0x1b44344812d0bca 0x1a2033c4390df2 0x18f407787df0862) (w 0x1f7a034c6610d66 0x28621c86d11696 0x1d7c1f881110995 0x12f402d854914a2))) (q (q (w 0x1fc05087df0cca 0x257c09680690106 0x1040258067079e 0x2bbc0a8405b8016) (w 0x6d431e816f0206 0x11a033c6610c56 0x17c0a881590852 0x1b1c1c780ff02ce)) (q (w 0xb94023405f8cc2 0x10e4368805f0862 0x20c03f8621071e 0x1b1c1c780ff00ce) (w 0x16c3e687db0cc2 0x284a020c0410096 0x40c0e582a10682 0x2264330862b0c7a)))) (q (q (q (w 0x1f0a023c3530c5a 0x852020c7d50082 0x5dc0c8816b05da 0x1f0c05387470506) (w 0x18c400583bd0f52 0x51405d404b8016 0x41434c82b706ce 0x19b4330862b054a)) (q (w 0x81c167405b86e2 0x1f6c2f9854901c2 0x16741b887070c4e 0x1ea43a382830b0a) (w 0x1f6a02fc5ad0bca 0x2143d48209038a 0x7bc053805f0f32 0x1ea202fc7c30156))) (q (q (w 0x17c3e687c300b6 0x2c02583cf12be 0x6dc285404b8082 0x5ba02dc4390df2) (w 0x18ac076803d15de 0xd0c14d405f8cc2 0x74c40c81470102 0x10e434481610b92)) (q (w 0x26a42338a2480cf 0x1204098406993e2 0x19945a5803d00be 0x3b406884390da2) (w 0x1ea201ec6610c56 0xf43ef405f8082 0x1f0c025805f007b 0x1f0c01e87a88097))))) (q (q (q (q (w 0x17e0f48296807b 0x24fc16c807f028a 0x16a40b2863d07f6 0xdc433682a50a96) (w 0x286330862b01da 0x16a41fd819b16d9 0x190a050c0a102ce 0x2843ce86610c56)) (q (w 0x2ee3ea80a1803a 0x1bc127827f00b1 0x59c2cd816f040a 0x1663cc86610c56) (w 0x22d407ac5d90fc1 0x174c2088c29085a 0x12dc25c84670712 0xdc438386610d66))) (q (q (w 0x1a8407a85d281ff 0xaac2168aef019a 0x6d407f84bd0cee 0x3bc02c814702d2) (w 0xdc438382a50202 0x2d2c240851880b3 0x6f410e82710cca 0x198c28386970dae)) (q (w 0x14dc5778c290d9a 0x33604280b3036a 0x1b44315889900b2 0x10e43308353014e) (w 0x1f34080836b054a 0x8202cc0bb020a 0xb640dd825102e6 0x1e404181450f32)))) (q (q (q (w 0xfec299866d00de 0x152c15283710c7a 0x12da010c7c300b2 0xc9c27388a514c6) (w 0x20e3ab82a500b3 0x229425b806d00c9 0x76c3af832709ce 0x1e62032c39d1122)) (q (w 0xdac1528065019a 0xd4c44c84390da2 0x29c330862b01da 0x3dc3e680830f9a) (w 0x1c1c05080ef020a 0xb62032c02106e2 0xa9449f814500be 0xfec299807f00bf))) (q (q (w 0x152c07680650c7a 0xdc433686610c56 0x1f3402c875280cb 0xa94077810501ee) (w 0x17c0cb8b6080b3 0xb6401d8b6d0022 0xa9402c863d07f6 0xdc4336870700ca)) (q (w 0xcac010854b02ce 0x2cdc52780088043 0x4143e68827000e 0x1f5202cc02101de) (w 0x12b4211806584fa 0x12f41cf863d00de 0x16f433b406d878e 0x1b4010407f8c7a)))))))) (q (q (q (q (q (q (w 0x20e152823480db 0xd2403f40a1800e 0x164050802080ff 0x1740c9876a8143) (w 0x59c00e82a50282 0x68c0d0829880bb 0xd2442287468177 0x1bc03b805d0176)) (q (w 0x1b4010863d07f6 0x176050879900b2 0x315415986790619 0x51410485070476) (w 0x131426382a5127e 0x19b444c807f0f9a 0xdc41a9863d07f6 0x164036802106d6))) (q (q (w 0x17602e80a10f32 0xdea036c5cd0dd1 0x1e6205dc3c709b2 0x66c0d1800d0106) (w 0x20e0108059000e 0xacc30b86750619 0x51415b850703d2 0x1e6404082a5127e)) (q (w 0x1f5403f84c70142 0x29ec05d87cd0106 0x18f41fd806f0076 0x17941b8866d00b2) (w 0xcac010836b00ba 0x7411b83bc8043 0x6ec2b186368077 0x16611f84a51456)))) (q (q (q (w 0x172454b81c30fb5 0x19b410487a9054a 0x841a9889906e2 0x1d6202ec799003a) (w 0x840b388fd0326 0x174423e846c80ff 0x1fc2a480818baa 0x40407b8aef0d7a)) (q (w 0xdc4383807f820a 0x17ca041c2a5028a 0x174415a85a1040e 0x4430f805f0a92) (w 0x20c31e893f05b2 0xdc4383866d0466 0x1f7c1528145028e 0x202041c32b00ba))) (q (q (w 0x82c00086bb0bf6 0xdc438382a50b36 0x1a641fd80fd0202 0xcac330862b0106) (w 0xf4428640018042 0x2861f383d68107 0x1fe0a282a500fd 0x1fc11a8c8905b1)) (q (w 0xa041b8866d0e0e 0x336000807f854a 0x5bc03783c9049d 0xa9406681b30c56) (w 0x132a066c0010502 0x9d40da834f02c6 0x198431587370f3a 0x17cc05084ee81db))))) (q (q (q (q (w 0x1aa435e8081066a 0xdc438380f909ae 0x13ba040c145028e 0x14c102802908fe) (w 0x18f4037824f04a2 0x3b420280070102 0x5043b181930e9e 0x745d487a30502)) (q (w 0x127c32440538042 0x19dc23c83e70766 0x17cc277848f17d6 0x8140dd8427129e) (w 0x9d412782510896 0x5bc340806f001e 0x18ac313805307f6 0x2ea439b866106e2))) (q (q (w 0x8400e80cd0f46 0x2bd2007c0010502 0x18ac0b7806f0792 0xa04152807f0366) (w 0x2bfc1688af480a7 0x65c3b1853700de 0x14c3d186610c56 0x3c1408021003a)) (q (w 0xaaa007c05d0002 0x3c3ea405388f6 0x3a02ec5a9001f 0x68c006407f8336) (w 0xc92006c07f001e 0xd8c62c844b0492 0x1144010801d0502 0x26f429b4021801e)))) (q (q (q (w 0x66c006805d0ec6 0x198431587990346 0x3c00e80010042 0x2db42a18cc48003) (w 0x1984315816707f6 0x16a4321879c801b 0x198431581a3001a 0x1fc007801d0002)) (q (w 0x3e25e82768003 0x712010c5130981 0x176104833b015a 0xac203fc4750219) (w 0x2062f2836f08ce 0x28625e83c70fe5 0x22000c0010f0d 0x10ac00440ad8746))) (q (q (w 0x1d1a066c0070232 0x219406684bd0ae2 0x3ca066c7df0cc2 0x62c0c380cd1996) (w 0x202066c7d50002 0xdfc2e8870b0bae 0x1d7c3ed84d10a92 0xdc438387730a2e)) (q (w 0x334407984bd0902 0x188a040c4c10cee 0x1d1c13284cb05e2 0x158c09780f10ebe) (w 0xb6417681e90bfe 0x55432e80ef127e 0x4640408a590012 0x1f0c3ef82a519a2)))))) (q (q (q (q (q (w 0x130433b84bd01e6 0x62c2448181030e 0x19cc33086b30002 0x33421c86f906a6) (w 0x28c1e540818faa 0x3b614088b2819b 0x7414080a30895 0x249415d874481e3)) (q (w 0x19dc104805d082e 0x163202ec3531132 0x28c04b80390f22 0x334402e40978502) (w 0x17604b87990fb6 0xa407984d90971 0x87c213894f175a 0xa0406680ed01e2))) (q (q (w 0x14b2014c181030e 0xcec65c85f304aa 0xa43cc87db0412 0x62c0c3808100ba) (w 0xd4c44c80010302 0xb2014c3710c4e 0x285c2ea405d99a2 0x1db424c85490156)) (q (w 0x2f9c2604097897a 0x18b42cd833702b6 0x1b02066c2a506a6 0x1e64140801d0072) (w 0x25a01cc2050412 0x1c1c01682a5019a 0x60402e803906e2 0xa400081870316)))) (q (q (q (w 0x2845e940298102 0x252c0d480d28073 0x25e00e82a5077a 0x1f340ad80c10e91) (w 0x1e645a685c90a0e 0x109c48680f1054a 0xe415586770fc2 0x204014854b003a)) (q (w 0xec0008181030e 0x25a01cc0290102 0xe402e83530ce6 0x62c0c380290102) (w 0x17aa014c7d50002 0x1524152893f01de 0x1c1c31383530ce6 0x63c000403986e2))) (q (q (w 0xee22888cc8003 0x1e62040c1d70f31 0x8cc0524097813a 0x286119828e813b) (w 0x1e62052c2530f31 0x2443cc40c183b2 0x33612487988123 0x1e6204dc09b0f31)) (q (w 0x21c3cc40a38146 0x34e119869a810f 0x1e62076c20d0f31 0x26b43cc40f18d3a) (w 0x3de119870e81eb 0x26c207ec233169d 0x8cc45b40ff8466 0x40e5e187988203))))) (q (q (q (q (w 0x1e62086c4e50f31 0x22b43cc41119626 0x51658287988263 0x1e620a8c8e70f31) (w 0x2aac3cc415590b2 0x58e404879882b7 0x1e620b3c23313f1 0x8cc600416984f6)) (q (w 0x606119848482e7 0x1e620c3c7170f31 0x8cc1de418b917a 0x64e2b78798831f) (w 0x8b20cbc3630f31 0x10043cc419b8466 0x68e14287988343 0x1e620d4c2330721))) (q (q (w 0x8cc09141b3878a 0x8e01187988247 0x1e620dbc2330651 0x18a43cc41bd8bda) (w 0x5261198148838b 0xefa08fc11f0f31 0xb4c3cc41c98466 0x73e11982bc8397)) (q (w 0x1e620e9c2350f31 0x1843cc419d833a 0x2a6054879880c3 0x1e620ebc31b0f31) (w 0xafc3cc41d9876e 0x2de05b879883b7 0x1e62056c0ad0f31 0xa43d441e9964a)))) (q (w 0x31ea000c001003a 0x2d0429381bb04aa 0x250200ec3530ce6 0x76051801d02fa) (w 0x10cc346817d0bbd 0x10e434482cd03a2 0x14c3530ce6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(3,1695883),(5,16644571167),(6,927827294809219094),(7,14832836705),(9,6912335879),(10,8523323609142448881695),(12,1121523315909451977),(13,136903090692231),(14,74961038484312181363367982),(15,14161666199),(16,14831853648),(17,716157013214765102),(18,8264789916149141086255),(19,196828219105383),(20,337597329594744810127198674891575596081198),(21,9150666050929376895041),(22,113259362132056),(23,8855301933380122640414),(24,109412214398158669301129256),(25,175926222979101),(26,108208048306936705356816487),(28,7969961770943928270903),(29,1121528813803282639),(30,8855364996965891317791),(31,4427659966191996567583),(32,8265069192110515167263),(33,3800466176732373311519),(35,11806308056078976540686),(36,127005874454574),(37,8265069192104743804959),(38,15906488491),(39,136354945564703),(40,172627352502317),(41,53332220223571),(43,963826951616323601),(44,61151262878699353175269125449089949710),(45,297139765346468063436345974832),(46,1117005967487271009),(47,6287799533524459308782093082902534),(48,328069424396012909130552482140571669954606),(49,1117024664487125199),(50,15034097752),(51,508942495712141343),(52,7505108120034717828284770453880930),(53,11142914389993918423054),(54,124534412472431042169069616),(56,968387729405567022),(57,113811735502894),(58,12322888955985366491143),(63,118761685459091),(64,100616522227758),(65,13623943210),(67,79724190720046),(68,9150670554529072275598),(69,716157013214765191),(70,8486434619642694344750),(72,87420906364974),(74,113809185431598),(75,87420772081710),(76,11142189240628413808657),(77,113809051181102),(78,5829819724262903169071),(80,7084346956007787855919),(81,113810124955694),(82,93469629595694),(83,968327251500458001),(84,69823066965548806469451822),(85,136905372655817),(86,1040445323175084078),(87,13726043988679643791410),(88,9150449851754554531870),(89,43433863667738),(90,8486475169637701656782),(91,8523224524999825080366),(92,35736946728989),(93,9187518998432672448654),(94,5608458752491461664792),(95,36271944012010680889122864),(96,127005875298350),(98,69521167660138610362884193),(100,66498779333146139807662227),(102,94019452526638),(103,9150512881256066572303),(104,35737819144221),(105,911181902666588675438723858479),(106,9187564034427402395801),(109,1020098864315165366544086081584),(111,5030631862445306618670890688716847),(112,13355983202900563730488),(114,6774919088358833793343727323439168),(115,1360184397399375886),(116,4462655056206179551408873255616652),(117,8855301933380928405551),(118,95119232557102),(120,64685206127272410330783790),(121,117657945514064),(122,932356186828955694),(123,1035943925054070831),(125,199018181943307),(126,8486326515111373619247),(127,8486326530504804843567),(128,8486326515111373692975),(129,1013423729169014830),(132,87421443268750),(134,96768164454446),(136,113809252540462),(137,1035951616198672408),(138,7342749798025587248251685852209158),(140,118761685508243),(143,8855261411430716538926),(145,69521204589647310141702191),(146,83018967040070),(147,75264524642103369622093968),(148,15905644586),(150,1035946125621125267),(151,62129386946608),(152,932332544376094766),(153,1116998272919207993),(155,508950192964624415),(156,108208048162776981355307078),(161,4169428079254035374094),(162,936862535235395630),(164,7600882804521855770671),(167,1035928528602734689),(168,1040432130646196270),(170,127558852468782),(171,886437612163876186140134916160),(173,8523364137141049483310),(174,8301962661564491620367),(175,12618036865563303231567),(176,1441214007528054825),(177,6789226074625088413742),(178,1013423169010393110),(179,8486331036855090610223),(180,824251650273296430),(181,75264524642103917632946326),(182,274750367286419481),(183,157232243359758),(184,157232243326990),(185,8486331036855224827951),(187,1121528813870055600),(192,8486452634043150286895),(195,12282028078),(197,716157013214715950),(199,1121528813870039087),(200,9187564043225575891120),(201,554655171905959127009297874990),(203,1085481871218098222),(205,8486470661088258187311),(206,1040432131384459310),(208,1085462628623540270),(209,968387733096554542),(211,1121528813870358728),(212,1080943079768653871),(213,3210107309380807507974),(216,1121514516997644435),(217,8523359645636050018350),(218,53331616178190),(219,91280983579209279060885518),(222,7932816108708321968174),(223,31131758528153741401669642),(224,1121528813870358743),(226,9187564043225642967086),(228,91280983642276716274237454),(229,9187518980837264793646),(230,1040449725584040102),(231,72542633375163835155210254),(233,5091549089814219579414),(235,136901479964718),(236,8523310093394624233518),(237,62266173711751757956251694),(238,1080969475833340048),(239,8855365002463449587776),(240,4464621025927287545903),(241,1396207697397170198),(242,3221610510),(244,118209782013998),(245,891425031574052344718489616454),(247,9187514494833447780552),(250,91268995694638),(252,105563585699866),(253,8707800057076181770287),(255,1612416770911297606),(257,128102769434758),(264,1085460979356147758),(265,10588791429714879569951),(268,1121528813870252205),(269,7084369463005371957271),(272,132503030603822),(273,4868332967001364479728781003063310),(276,1121528813870096557),(279,9150296712868308394014),(280,72845344643625127272333452),(284,3288653839),(286,1360113478899417102),(288,8855301933380122673182),(289,8892123343589384847416),(290,132503030833198),(291,69521130699039289364709390),(293,13208413754460270682191),(294,50180425807610790001522565350305423402),(300,105563585781816),(311,33851841631294956146851856),(324,927847086824210493),(325,9187564043226247004313),(329,616566985868119814991739535512),(330,35737282256913),(334,1121528812863414441),(335,4026916890),(337,132506252378321),(340,175926223011888),(341,6510313560),(347,1396163716931960863),(348,136903627563161),(353,1085491219147604110),(354,614090802119094960405026111518),(355,708163969235181989925675720735),(357,7859263338288086687922),(359,61484056204829929571723992932211417132),(363,15200662114420499423249),(364,1396146124410372118),(366,702645112874147868),(369,792356585627828941553341571132),(373,9150233644881339097135),(380,6287799533827022899667315317899304),(381,1441218405574352921),(384,968387731620216967),(391,1612345298024603689),(392,100617461899411),(396,66526963753040),(411,172627352502314),(413,1360143716006101039),(415,1040432122323787802),(421,747746613439941906456316862508),(424,12886450332),(425,432),(426,5030592243527460624725245931487286),(429,130872972157190267312922638),(430,1013423729169129617),(435,11437373169657520209951),(436,1499200),(440,420),(442,416),(443,86445796872658867559522382),(444,100949475365900790123454481),(446,1117024664486862894),(449,424),(454,1121530463808970936),(460,127006882062382),(462,1121523315238314134),(466,62126769504273),(467,35737282273297),(476,1612355194636263462),(480,86446682568577084531343462),(481,79172421034033),(483,127008090284239),(509,2080587798),(513,4362567736),(517,1504246261309063238),(518,100616455315591),(521,9150670557827942711495),(540,413),(550,616566986052650306674447999178),(551,3547423),(555,9187564043225038979215),(556,9187564043226247250096),(568,175926222913565),(580,1080987069696835665),(583,6912786470),(593,1540279456911474710),(608,6510313552),(612,936862531476611143),(614,11806956639300933394492),(622,927847086824210488),(628,828762940776898586),(630,136903761952921),(634,136904768725208),(635,4026941466),(638,1441187618913443865),(643,4026941487),(645,4362567728),(646,6912819242),(650,1837521980522823709),(654,26391433527334),(658,1013428677374443677),(659,4362534960),(660,12987624833858474352727),(661,1585333595798102089),(663,1035933472378060842),(665,43433863667734),(667,157232243384334),(669,2398328957001978265617),(670,43432789852177),(672,1585329197751664719),(673,1288072926217814033),(680,508963937799495697),(693,8486466157489234174016),(696,1585329197751664657),(711,35737886384145),(712,1117024664419754081),(722,96723215973965195295293487),(723,463919145969901590),(732,69521130482871455388450832),(736,62126769504303),(737,7785300018),(742,1855545175393804336),(752,1080969473349263407),(756,35738154885145),(759,83567246254135),(761,7248601130),(762,554661822731942930498697486415),(768,108207347222574408523055151),(769,157232243384342),(770,8855446074959027961910),(773,544997684231667760),(777,8265105228602035347534),(778,1035933472109625382),(780,8486466158039661658246),(785,224853617901608),(786,8264825971336050040848),(787,3449191),(789,3514655),(790,3547451),(791,1441218405574606903),(792,1121528813870301390),(793,12886179901),(796,100617394896953),(798,2080555022),(799,10133692430),(803,8117477220173386825878),(806,4362469405),(810,3350823),(814,827009236169709322316370542671),(815,9150512855415328997454),(816,428),(818,62128917250127),(819,418880949934686236),(823,1585320400987488281),(825,3547447),(827,6510280784),(829,3350841),(830,1080990918592028825),(831,15090724729618677481482),(832,1288072926217846801),(834,74961887183172657987985472),(838,66526963761232),(839,66526963794000),(841,3547457),(843,166029410222094),(844,1288077325875011610),(848,224306009833544),(849,1842034374364004401),(850,864778000343236622),(851,5756032705081003728924),(854,7083842484671680339982),(855,9187523502031762809013),(856,3481935),(857,3514703),(863,436884901674221593),(867,3514711),(869,8892344068353730928655),(875,166029477404686),(881,3481959),(884,1837521980254511180),(888,3481963),(899,3449203),(905,1121523862846480534),(906,1121528813870317779),(909,1035945575999725773),(911,1040432123062132782),(948,1067469673812541582),(968,132505044328590),(1016,9150621011627119288416),(1018,1035913683047817277),(1019,12322888959833724805134),(1036,62126769537071),(1051,1288077324264382489),(1055,13577312602188029632529),(1059,968374535870169230),(1062,132506722082992),(1064,828762947421692051),(1069,58032867064539128332206126),(1070,1121523864993988761),(1074,3514721),(1081,3481903),(1086,1121520016703488200),(1088,10671579270),(1098,1121515066753458342),(1100,3547439),(1106,1121530462063755417),(1109,36269877760486248263516184),(1116,118761685704851),(1121,972895731307700371),(1122,87421577412742),(1133,100615380738099),(1135,136905573990457),(1140,100949475365906288218857486),(1147,83571004416057),(1150,1035914786183626779),(1154,3481969),(1171,1918659564040838266886),(1172,8855486620552029077654),(1176,100615985488010),(1183,170428060852246),(1184,1116976274834137143),(1189,136905372786854),(1191,132505379938511),(1194,11806461178466844139537),(1199,3416427),(1208,1121528813467541680),(1209,10551929466763308425241),(1215,8486470663288824971398),(1218,7932924202246808387719),(1219,9150670554525783654568),(1222,824246153319178382),(1224,126458870390880),(1229,136904298930380),(1232,136904768684244),(1233,15101305032),(1235,126456722907200),(1236,9187577558973267247304),(1245,11806425149669825175577),(1252,1121520016703504534),(1253,9187564043226247192749),(1255,1121528813870252208),(1257,132506722214096),(1261,3506368),(1263,131954280636463),(1265,132506654793897),(1271,114363102478471),(1275,1121520017039089872),(1277,114363102503054),(1278,13208413754460270772294),(1279,116010826260627),(1282,136904701305001),(1290,1121528814205984976),(1301,12322933991431280402446),(1303,1121523865665069209),(1308,136904701567177),(1313,1121523865665241272),(1320,199018182058061),(1321,136904768422068),(1323,15503794342),(1337,100616455241874),(1338,127005875232903),(1339,9187564032779745624237),(1340,136903762043084),(1341,136904701501641),(1344,136905372664009),(1346,16711819465),(1356,1121530462130856089),(1363,114363102224523),(1364,1288077325875011598),(1366,132506722107595),(1367,1121528812595175628),(1369,108207753123015370616922210),(1370,66498853124626031253307535),(1377,100067437764751),(1379,727942899128487870845396770822),(1386,136905372786886),(1397,1116992773347090489),(1411,6789226072426199376019),(1413,67707852753721205614714937),(1419,127008023109798),(1440,170428060852262),(1443,67707557569739948162424879),(1445,1585329197751697487),(1456,927828394320977935),(1458,100949106403997718168084494),(1461,1008923428546789520),(1462,927828395126538267),(1463,1080950782457413659),(1466,7600923336362504347663),(1469,118761685475478),(1480,1085495067438088337),(1484,1085495068646342832),(1492,126456051818550),(1501,1085491220020134100),(1503,199018853187631),(1504,1121520016837697739),(1523,113259362132049),(1525,196819561537574),(1531,101167352152230),(1543,13208337187767973437478),(1546,126457662332999),(1554,91279507839656994017574926),(1556,213857092198406),(1557,1121530462734844057),(1561,1035951623716331725),(1568,1013430876934668495),(1575,1918659564041710821382),(1590,1414216049263788079),(1597,96768164479022),(1610,7600923328665922953231),(1611,8265136755452319170704),(1616,1121528813870317752),(1617,96768432914478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394387 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xadc34c8011189d 0x7bc1c341d19552 0x1d7a0f7ca791502 0x5b427e41f38d7e) (w 0x1a243c3875f05ea 0x18cc2f4416d8872 0x40c481830ebe 0x1dfc26282c483ef)) (q (w 0xb143bf41fd8f0a 0xd040f382f88403 0x100c2938b410686 0x79e15283530ce6) (w 0x4c2102c1830c65 0x6243af420782a6 0x83626f87cc8417 0x1f3425e85650071))) (q (q (w 0x2c40fe82010f06 0x400587850f02 0x29e42594039859a 0x1c41d081a3003e) (w 0x1c6273807e803f 0x24038816d0f6d 0x1c01c8001003e 0xbbc38480ae803f)) (q (w 0xd9c614814700be 0x19cc22781050d32 0xdc438382a506a6 0x1e02038c7b70f0e) (w 0x41c16c81c703a6 0x7c3e682a500e2 0xd4c3398001000e 0x1f5200fc0390bca)))) (q (q (q (w 0x1edc3c382cd007a 0x249a00fc01f0002 0x71c06582630682 0x2d0449f85270806) (w 0x1a240b083530ce6 0x5340fc40398872 0x78a01ec001027e 0x1c09881f501de)) (q (w 0x237c01c40718146 0x1b442a080fb097a 0x17541ba895f0872 0x1c1c2a485d10bae) (w 0x1f6c3e182a506e2 0x1c43db802b0fbe 0x7c01e83530ce6 0x7e3ea8001054a))) (q (q (w 0x44a015c0010f6d 0x79c3c082f501a2 0x98c0e887cc80ff 0x90417682ef114a) (w 0x18cc20182e30a16 0xb340008195033e 0x5841a98673089e 0x1e1a057c4390d12)) (q (w 0x5b2065c0010016 0x15242e885d7015e 0x1f7c15283710e0e 0x1fe015801f00fe) (w 0x1fc01ec03d00e1 0x1c615283530ce6 0x1d7c07d82f50071 0x17541ba895f0f86))))) (q (q (q (q (w 0xa941b887070a92 0x7c3db87db0312 0x1f7c000807100fe 0x1a2431787e0803f) (w 0x16bc5df40398872 0x1ecc4d386010676 0x2d02038c2cd0f62 0x141c0e1833b06da)) (q (w 0x4038407f854a 0xdc431383531132 0x1c600f837512be 0x1c403fc07f0fb5) (w 0xd4c44c8673003e 0x51c008805e803f 0x41455486990023 0x5f43b8405f856e))) (q (q (w 0x2504058834500e3 0xb34000804f0072 0x13e2a581e705ee 0x1d6c04a85710e5d) (w 0x19f405d84bd1616 0x1f52057ca39078e 0x1e1c058c0010096 0x1f3402f87868177)) (q (w 0xb3405d80af00bf 0x19cc22784390da2 0x152c0f382f506a6 0x2ee00f802b009e) (w 0xb6431e801107f5 0x1e1c1a98673054a 0x170c23389c901de 0xa943af8c2b0bae)))) (q (q (q (w 0x17c0f382f505da 0x152c015804f0176 0xd4c339844f003e 0x36c0c283c28023) (w 0x10e43ea87c30ebe 0x1f7c0f382f505ee 0x10e436882cd015e 0x17e2a581e705ea)) (q (w 0xa941a986730079 0x1a8c28a8772807b 0x2d2c06d817d0986 0x1f543e1875f0a82) (w 0xbdc21c803d0da2 0x1f7c0f382f505de 0x1edc027805f0f9a 0x4400f854b0002))) (q (q (w 0x79c17a820a807b 0x152c008803d0056 0x19c3ef4011803e 0x7e008802b0f0e) (w 0x7c3ea817d03e5 0xa944ef862d18da 0x441a9802b0002 0xac3ef89bb0416)) (q (w 0x4421c8689003e 0x1c08480ac8023 0x3840f3401f8146 0xb3a01ec37512be) (w 0x18b42a4803100a2 0xdd44af862706a6 0xbcc1b88707054a 0xa400e87c28063)))))) (q (q (q (q (q (w 0xe431987d50fc2 0x1e1c00885ad0f6e 0x1eda00ec0010016 0x400e802980fe) (w 0x761a986731132 0xc601e80310fb5 0x742f285ad0f6e 0x19cc01480010022)) (q (w 0x7600083531132 0x16b406585e50061 0x740fb802b0022 0x4014401d8056) (w 0x741a986731132 0xa61228a76803b 0xc64a7871b155d 0xf600e804f0055))) (q (q (w 0x1f844aa817f0e8d 0x10e434480390c66 0xac065803d0002 0x2ab43b487aa8073) (w 0x1ce42138433142a 0x12441108ac30cee 0x32841c68177097a 0x252c0dd8b4105da)) (q (w 0xd4c3398579059a 0x1ebc008801d0072 0x86c106403d8002 0xb64176828b1942) (w 0xa944a581bb1682 0x7401c803d059a 0x4400083530ce6 0x7400882cd031e)))) (q (q (q (w 0x109c4fd403d8072 0x217427686770c62 0x5dc3af84bd1586 0x1f5417682f51942) (w 0x15e42a582cd03ce 0x74008894b007a 0x74008818f0072 0x5aa027c039059a)) (q (w 0x137c0c88293026a 0x15e422c81771732 0x149c27985ee80a3 0x63c0288255038a) (w 0xf401c82cd0002 0x46008801d009e 0x1dfa00ec0c9129d 0x443bb8785011a))) (q (q (w 0x51201cc0010016 0x1cdc00b8389022a 0xb5c1dc85650a9e 0x1e843d387a31752) (w 0x44000879b0f4a 0x257c1b886270872 0x3d200bc03906ea 0x6ec1c481f507ba)) (q (w 0x26443f883b90a9e 0x16443e887cf0fa6 0x189c01c80a3002e 0x7c575401786e2) (w 0x1e943d3877706aa 0x441be80630f36 0x5e00b80010016 0x15a42d7803f0a15))))) (q (q (q (q (w 0x443d4401f8b2a 0xf6403284208073 0x2445c84bd14f2 0xe400b801b000e) (w 0x13e187803e807b 0x11d445c800f1569 0x1f54077813f0012 0x1bc04d863d02de)) (q (w 0xd4c227801b007a 0x7a007c0170072 0x1edc3ed8beb0a92 0x1c3ef81f50376) (w 0xdc431385e50002 0x18641e8837512be 0x3c00b80390036 0x9ac0368570803f))) (q (q (w 0x19fc3db86d10e8e 0x113c0b781470872 0x2543ea87df06a6 0x3c3e6801f00de) (w 0x22007c7870002 0x7e0038931040e 0xe400b801b001e 0x2a9c061811e801f)) (q (w 0x5440fa8c7b01da 0xe943a3403d8182 0x26c05b82ed0fbe 0x6c024803d012a) (w 0x3e00b800f0072 0x1d8200bc00703e9 0xbc1a2822f032a 0x6ec00b80950482)))) (q (q (q (w 0xdc42b2862717d6 0x1e143bc87810f06 0x5e00780010016 0xbe08d84751391) (w 0x125c16d82df01b9 0x2a142c589a91486 0x142428285471882 0x18646198bc10a1e)) (q (w 0x1c0fa8009005e 0x14600781d700e6 0x1d7a02fc09b0011 0xd431e831d01f2) (w 0x266c31387db0f0e 0xbc3e68c3306e2 0x5c028806f00be 0x7c01c8073001e))) (q (q (w 0xe200bc03900e6 0x692017c01706fa 0x2dc18e85f70a4a 0x55404a809b0832) (w 0x1cc000803d0732 0x3c01780190072 0x40c08f4019802e 0x7d463d81d901da)) (q (w 0x30400c80a3014a 0x3e00b800f0072 0x2ac53c88c3070d 0x80c071813c802f) (w 0xc440858a530bc6 0x6618e84ed1532 0xf442ca859d0825 0xbe22882c30846))))))) (q (q (q (q (q (q (w 0x115400cc0190359 0x400b83ad0846 0x32c00380090f22 0xd601c8073001e) (w 0x3c01a844713f5 0xf629b8748806b 0x6e200cc0010031 0x111c01880290362)) (q (w 0x2540888019070a 0x32c0eb8073006a 0x32c01d8039001e 0x1cc00f4019801e) (w 0x3c200cc0190072 0x32a00fc10d0b7e 0x295c00f81f50146 0x3040078155162e))) (q (q (w 0x3c4a580390032 0x3e01c80190182 0x6607f80d701f9 0x132200fc121108e) (w 0x27f4104850d084e 0x1f3c4c8825d0c16 0x43d787d10fa6 0xc600783710c4e)) (q (w 0xd7420f842701a5 0x14340ab83d10712 0x1ec43da89a70412 0x10e437c80010f66) (w 0xd600783710c4e 0x17840d4864d05b9 0x40c18189031a 0xe42c88031006a)))) (q (q (q (w 0x1dc2028c0cb001e 0x1f7412e864d0306 0x3c018803500a2 0xc601c85910196) (w 0xd6037809300d5 0x226406580010062 0x5ea018c00f06a6 0x66439940198032)) (q (w 0x1de40ca822f0b1e 0x1cca028c0010016 0xaa43a5825b033e 0x1443b0834505f6) (w 0x1a243bc8785001e 0x146000800b0872 0xc64213808313dd 0x1dfc0a780c50f9a))) (q (q (w 0x1ddc3c2878100a2 0x2c00782090022 0x23c0e4405f8002 0x1dfc0a7805f00de) (w 0x1e141a9889900a2 0x2c00780110eee 0x4cc2c7400b8002 0x1e6c0bf817d0e6e)) (q (w 0x1d3a028c0110002 0xbec2d2805f830a 0x1e6c0288763068a 0x1a2400887a70002) (w 0x146005800f0872 0xdd44af89a7005d 0x1b5c09481fa805f 0x824017806f0126))))) (q (q (q (q (w 0x1ebc1a984511132 0x3c00087b10d0a 0xbe00580510062 0x24c031c2eb0dad) (w 0x2314004898d00de 0xd4c44c814f000e 0x7c041861880cb 0x224033c7cf0412)) (q (w 0x14401780650062 0x792035c00f0016 0x163c3984025804a 0x10e4344830505f6) (w 0x1b40c48c2480db 0x24c01280630306 0x2264032806b00de 0xbc028800b06a6))) (q (q (w 0x1934038402f801e 0x19bc3a2875d04b6 0x219421384550632 0x82428640658cc2) (w 0x1944f783d10fb6 0xc041b4800f0f9a 0x144018800b013e 0x2243ea4051805e)) (q (w 0xc4005809f00a2 0xd04126400b805e 0xd4c40c85c11132 0x96c3a3402f84ba) (w 0x2634037809306b6 0x24018c11702a6 0x29d4007802b06a6 0x1c01c80cb0016)))) (q (q (q (w 0x1460cc86328017 0x1f410481bf0a39 0x1ab41a1834b018e 0x170444c82b30012) (w 0x4400083531032 0xac3c3800f04ba 0xe4005801b0fbe 0x8240174065800e)) (q (w 0x27400b8618805f 0x1ae00d8455088e 0x171403782550479 0xf442ce806b1566) (w 0x269c29780090be6 0x2264003801b0f62 0x1b61b8862706a6 0x1ac1e8850d0fb5))) (q (q (w 0x1ae104801b0012 0x1bc2e282550d59 0x15242f98ab30b3a 0x1f6c10483710c4e) (w 0x4104806d00d6 0x3c00580650072 0x2e4439c406b800e 0x1a5c28e807704aa)) (q (w 0x226400780010412 0x9545c8406d86a6 0x8241d3851d0e8e 0x252c0dd800f00da) (w 0x194035800b0af2 0xf4422640658f0e 0x1ae2f9850d0b3a 0x45c036c0070011)))))) (q (q (q (q (q (w 0x19400080350032 0x3c1a988990036 0x263200cc0390016 0xd6c176806f10a2) (w 0x6c03640358b82 0xd4a036c00b0072 0xac12e8117006a 0xe403687df001e)) (q (w 0x148c0d7403580ca 0x6040498017156a 0xae400f88810012 0x6c00780010242) (w 0x5e003800b00ca 0xf4421380210a21 0x24297806b01ee 0x410487b11102))) (q (q (w 0x5c00780070036 0xd401c800b00ca 0x5c018806c802f 0x19401c800f06a6) (w 0x115c10c80a0802f 0x69c4c6801d0126 0x2b5453d88810012 0x40038017140a)) (q (w 0xd401c801b001e 0x92003c00b00ca 0x194033806f0126 0x1ebc00580390036) (w 0x5e00780070002 0x6e12a8b47139d 0x6c4a581bb0a39 0x1c3d78209002e)))) (q (q (q (w 0x2c0078001006a 0x6401d800a800f 0x20643ef4017800e 0x28200cc1830c66) (w 0x40c78a05031a 0x273c4e58065001e 0x2c00b800708a2 0x12c3d04007806a)) (q (w 0x44000879b0eee 0x1204333400b800e 0xac0208786801f 0x2e0058001000e) (w 0x7a409088810cb9 0x198435980070f56 0x5e00080110f36 0x153c32a8013158d))) (q (q (w 0x15ac37488e90c2a 0x269c52880170f9a 0x1acc313895f097a 0xdc41ba86650982) (w 0x77c02487b10cc2 0x43d987ab0f36 0x4e00580070022 0xb5c269805f0e6d)) (q (w 0x1e943d384390c0a 0x4c00580070022 0x5e1be85908027 0xc040809703e9) (w 0x4e00b80128007 0x1d7c02b81850e8d 0x22040de40178fb6 0x1c00dc121025a))))) (q (q (q (q (w 0xe4005801d83d2 0x7342fb84b6803f 0x7c060815b02aa 0x4c01c800b0242) (w 0x7e00387c28027 0x7c218866f002d 0x1f340d984390da2 0xe400580070026)) (q (w 0x29cc060801a8027 0x6e00381e90242 0x4e3ea80130fbd 0x1bc25e8b7b108d) (w 0x4843d582230cca 0x1c00080390016 0x40a686328043 0x20641ad806f108e))) (q (q (w 0x4c1a9802104ba 0x8600580390242 0x197c06f81850911 0x1f3400580070026) (w 0x22aa005c02b0042 0x7c415984c70686 0x206433281e1025e 0x4400584310b82)) (q (w 0xac12e80210f9a 0x44017400b8026 0xac009800b0a96 0x15a433d830a8017) (w 0x4bc337805b0dd2 0xacc2e684310cca 0x97421c85c11032 0x17944ed8865003e)))) (q (q (q (w 0x843e6802b0016 0x1f7c00980110002 0x19343b8400b8faa 0x1b8c12587c28027) (w 0x1c3ed87e10706 0xe4065801d0f9a 0x11bc4d040218fbe 0xc626f89c91252)) (q (w 0x6643c386030ee5 0x151a01ac353089e 0x1c1c26f8069150a 0x343c3403b86e2) (w 0xd42a4803b0a3e 0xe40eb803101de 0x36010800b000e 0x14f447e81990e81))) (q (q (w 0x1c3de878107f6 0xc4077800d0016 0x2c010803903ae 0x20dc0cc8764801b) (w 0x1eac072819f0ea2 0xc600380010ef2 0xd6003819f06ed 0x417482ed04b1)) (q (w 0xcc01f87608077 0x12f42ff82ed0806 0x15a401d80ef0b4e 0x123c2a781bb0ac6) (w 0x6642a48035071e 0x1a4c1c186e30bca 0xd601c8353089e 0xe942a4804f0a15)))))))) (q (q (q (q (q (q (q (w 0xe0c371873b04d6 0xfc1bc8746807f 0x17941c186b1000e 0x1f3401880350f0e) (w 0xd4c22783830d62 0xc60058021001a 0xd60cc819f0781 0x20fc51583b3017d)) (q (w 0x1d041358079086a 0x1e043d887bd006a 0x179400580010062 0x113c1c186b1120a) (w 0x1c010800d06a6 0x743d4400d8fbe 0x492010c00d0022 0x1bc1e9817b0356))) (q (q (w 0x10d40a180750816 0x159c440818d0e72 0x6ec07d854f081a 0x1eac2b58615134e) (w 0x1ac43e680070002 0xc61c186f10dc6 0x60c31983c30a15 0x401c8031031a)) (q (w 0x86010800d0016 0x60c13587f50a15 0x843d8818d0e82 0x1f7c006800b0002) (w 0x1de40e787aa801b 0x1c000800d16c2 0x8435687868043 0x40cc85e116c2)))) (q (q (q (w 0x86003800d0016 0x1de45ba85370ec9 0x1d82018c0070002 0x20641448345026e) (w 0x18ac01080eb0062 0x3400380010cc2 0x6dc2a68a2a8043 0x63439c8c950aa2)) (q (w 0x43d987ab0f62 0x21cc3588019000e 0x3400580010706 0x4028400d8042) (w 0x18e429340198016 0x2a40ed825503ba 0x12406080070002 0x64010c00d0072))) (q (q (w 0x12421c8689099a 0x8200cc00d0072 0x3419f8b6f0332 0x643c180390016) (w 0x133400082048033 0x2c02484390d12 0x1f7c00680390032 0x1ce464a80588033)) (q (w 0x86005818d0bc2 0x2dd40188199039d 0x18ac00587790f56 0x1c00c800113b6) (w 0x342a58011005e 0x84006402f8032 0x21cc48289db0d66 0x1eac01780190706))))) (q (q (q (q (w 0x2062006c001000e 0x2c017800d040a 0x2e3ef80190002 0x364b980850079) (w 0x66201871f0a15 0x154c0dd889517ed 0x10c25e85ff0ac6 0x1f342b583830dc6)) (q (w 0x1ebc3d8831d0572 0x4400087ab0f36 0x1c0584021800e 0x13a2010c021005f) (w 0x1d9418e81410c66 0x65400880010f36 0xabc340826e8063 0x13dc227821703da))) (q (q (w 0xd4c05c84030a16 0x1e743b18141068a 0x2c2d680070022 0x8e431f82e8807b) (w 0x303c47e403f8376 0x1b8c01f84e916da 0x1f3400383830a16 0x28bc15c85630c66)) (q (w 0x654000803d063a 0x8606580210062 0x139c06a812305d1 0x14c0af4031863a) (w 0x19fc21686e90d42 0x51c01887cd0fee 0x3bc22786b10d8e 0xe0c33080b3036a)))) (q (q (q (w 0x1ec4005853306a6 0x1eac3cd87af16ea 0x1c0088001005e 0x45ba86a48063) (w 0x67c39d403d800e 0x67c353403f800e 0x96c01f80850a6e 0x18cc1a9850b089e)) (q (w 0x840188195007a 0x182010c0010196 0x241c28037010e 0x4b40f780ab0e72) (w 0x75c0c387af014e 0x2c00387ab0042 0x32c00880010f36 0x1f3426380428063))) (q (q (w 0x1d443d787ab0062 0x43d880070042 0x160c27a4031805e 0x2c4fb803790fa) (w 0x2d4151403d89be 0x137c0058007007a 0x7aa01ec0cb0062 0xe3c3768549085e)) (q (w 0x3e43ac867f0fee 0x1e43408543028e 0x113c00585ad0e8e 0xe0c37186b106a6) (w 0x7fc0cb403f8f9a 0xd422f85c7071e 0xe0c371803f0442 0x1f341a9844f003e)))))) (q (q (q (q (q (w 0x8406585e50016 0xaa018c03d0062 0xdc5dd4035805e 0x137c005846f0546) (w 0x32c0b280ef1392 0xde01a80070062 0xf60038001058d 0x1c1bb815d008d)) (q (w 0x18ac01e84390d12 0x2f201fc00113b6 0x344b986ad0332 0xfc4ed862b010a) (w 0x44ed862b007a 0xd40188021001b 0x863c380370f9a 0x1e6a018c84d1485))) (q (q (w 0x40038011002a 0xbe01780158042 0x2c2bc81550071 0x3600687cc806b) (w 0x14ec0b882130e75 0x272425980ef0712 0x109c22f86cb05da 0x137c4fb8ca10e2a)) (q (w 0xbc01a80070382 0x5400580cb0042 0xd401c8a2f001a 0x2c01080cb0af2) (w 0x90a006c787005e 0x1e9c099874f09a6 0x2c00880010f42 0x24c40d08986802b)))) (q (q (q (w 0x2040b488810046 0x2c048822118f6 0x6141108015001a 0x14a200ac00b001a) (w 0x1f3400384390da2 0x543ea8039003a 0x4fc14f4015801a 0x4740bf808b0c66)) (q (w 0x863f08001029e 0x8e39d82950ecd 0xd1401988db066d 0x82401180990e62) (w 0x18b444c84390d12 0x18a017c00706a6 0x1c00087b5019e 0x534080817a8067))) (q (q (w 0x474015802f006f 0x84019814f000a 0xe41a988990faa 0xcb2002c00d002a) (w 0x56c0ce81190276 0x278c0d981210036 0x3400380010072 0x1d7a00ac00b000a)) (q (w 0x1f842018305030a 0x40bf86330056 0x14ac0074021801a 0x6d4238868d0d1e) (w 0x96c21986890da2 0x1e9c39b843900f6 0x43cd87a10f3a 0x1972007c0070022))))) (q (q (q (q (w 0x1f3425e888117ce 0x5f4294802d0046 0x10e43688007021e 0x1c02e83830d62) (w 0x3c53a802b001e 0x1400a8021001a 0x60c00640058faa 0x4044c28a72801f)) (q (w 0x100a00ac12101fa 0xac000863311ee 0x3400281890306 0x8e421787f68047) (w 0x1bb42a4848f03d6 0x1f6431187cd071e 0x99c13082fd003a 0x100c00c86b10dc6))) (q (q (w 0x1f042d683830c9a 0x1d740108745000e 0xe40c18771068a 0x34002800b0312) (w 0x4a00cc0230056 0x1d1400c800f04b6 0x14010802b0046 0x2ea45288666800b)) (q (w 0x12040be874f09a2 0x1cdc21986770982 0x1c3ce815902fe 0x1e841c186f10022) (w 0x1d62007c0350022 0x4e3a9872f16ca 0x1d4a00ccbe70cdd 0x860038757002e)))) (q (q (q (w 0x10e436880070031 0x743e680210faa 0x60c007817d006a 0x3e006817f000a) (w 0x8a45b58c9701d1 0x1c4c02281b90432 0x15e41ce81d502f6 0x2407e8a730296)) (q (w 0x524005817f0242 0x11a43334019800e 0x19dc251843d07d2 0x1b1c309873b0556) (w 0x763e680070cc2 0x4a010c6250b71 0x8403d84330cde 0x1b440ac817f003a))) (q (q (w 0x1c1c186b10872 0x1ec01240138f9a 0x1f3c2d3817f0c4a 0x3bc00987af0f76) (w 0x1c0a4800101fa 0x49a009c0190f9a 0x5f400c801302fe 0x1400581830002)) (q (w 0x3c00680070072 0x29d408e80368027 0x3c01c81490026 0x5a007c00d000e) (w 0x72c15c801f0256 0x1f54002800d0072 0x64a009c00d0312 0x48400d897f01b2))))))) (q (q (q (q (q (w 0x5e00180070002 0x3401c80031101 0x88402685c48033 0x3cc2fa84270422) (w 0x1f3429a800b000e 0xe429a8017003e 0x76009800d001e 0x58c0dd89910aa9)) (q (w 0x100c371825505da 0xd141c783830a16 0x1eec3b587cf0f9a 0x1c00080170f5e) (w 0x4c006800f0072 0xa8c0144013803a 0x137c0d888c30372 0xe40eb800b0036))) (q (q (w 0xc200bc005001a 0xbb412a8163004e 0x1ef414484dd0a16 0xe400380010f56) (w 0x1b8c005800d001e 0x6e00980050706 0x6ec2b189d30c8d 0xf4430a854f084e)) (q (w 0x91c2b589a70fee 0x1c008800110b6 0x1ac43e6800b0b5a 0x8c200ec3830dc6) (w 0x268c28883df07ee 0x3344b88b0713fe 0x100c01d825505da 0x24037801d0a16)))) (q (q (q (w 0x1c00c818b02f6 0x5c00181d70bca 0x18cc1a8801b0026 0x3400280390016) (w 0x169a001c001001e 0x216c2b589a70272 0x16b400380110002 0x1b8c3e6800b0bca)) (q (w 0xb2c15140098706 0x13402a85c50a22 0x25c465182e11346 0x24285825502c6) (w 0x5e40d081b90626 0xc077893102ea 0x1c00083510c66 0x3c01c81d70016))) (q (q (w 0x4c00b8005001a 0xe00280350036 0x17f40b382c102e5 0x52004c00b053a) (w 0xc00680390336 0x169c3ed4011800e 0x4e17682e901de 0x6ec3ed8c15091d)) (q (w 0x2425e87c30026 0x1f34319840305da 0xac00380010022 0x1400780030072) (w 0x5ac03780e68003 0x1abc0908899108e 0x18c41a981bb1102 0xc003894b15aa))))) (w 0x40028a750af2 0x1c800b001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h55 h57 h59 h61 h62 h80 h95 h97 h109 h111 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u53 := (R (R (R Z4161 u62 62) u117 117) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1011 82),(R u98 Z1949 98),(R Z3123 u128 128)⟩,⟨Z317,Z1217,(R u34 Z2128 34),Z3594⟩,⟨Z529,Z1411,(R u109 Z2307 109),Z3831⟩,⟨(R u80 Z806 80),(R u98 Z1735 98),Z2682,Z3975⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1094 18),(R (R Z2008 u111 111) u119 119),Z3327⟩,⟨Z345,(R u57 (R u29 Z1242 29) 57),(R Z2191 u59 59),Z3641⟩,⟨Z557,Z1433,(R u109 Z2362 109),Z3880⟩,⟨(R u80 Z822 80),Z1790,(R u53 Z2757 53),Z4041⟩⟩,⟨⟨(R u1 Z211 1),(R Z1155 u55 55),Z2031,Z3465⟩,⟨(R u80 Z397 80),(R u82 Z1323 82),Z2227,Z3718⟩,⟨(R u29 Z621 29),(R u29 Z1501 29),(R u80 Z2474 80),Z3912⟩,⟨Z926,(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z4112⟩⟩,⟨⟨Z275,Z1196,Z2059,Z3543⟩,⟨Z471,Z1381,Z2256,Z3787⟩,⟨(R Z693 u16 16),(R u63 (R u29 Z1568 29) 63),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3940⟩,⟨(R Z966 u81 81),Z1905,(R (R (R Z3013 u114 114) u121 121) u126 126),(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u53 (R u29 Z1038 29) 53),Z1969,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z330,Z1225,(R u98 Z2148 98),Z3614⟩,⟨Z539,Z1416,(R u125 (R u109 Z2319 109) 125),Z3842⟩,⟨(R u80 Z810 80),Z1746,Z2693,Z4017⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),Z2013,Z3335⟩,⟨Z349,Z1264,(R Z2196 u59 59),Z3670⟩,⟨Z564,Z1441,(R u63 Z2388 63),Z3884⟩,⟨(R u80 Z826 80),(R Z1794 u97 97),(R (R (R Z2801 u114 114) u117 117) u126 126),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z1167,Z2041,Z3493⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),Z2233,Z3724⟩,⟨Z645,(R u29 Z1508 29),(R u57 (R u53 Z2499 53) 57),Z3918⟩,⟨(R Z938 u17 17),(R u98 Z1839 98),(R u57 Z2920 57),Z4120⟩⟩,⟨⟨(R Z294 u66 66),Z1200,(R u57 Z2067 57),Z3572⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),Z2261,Z3794⟩,⟨Z735,(R u63 Z1573 63),Z2654,Z3950⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z3091,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1074 u81 81) u93 93) u117 117),(R Z1983 u55 55),(R u63 Z3272 63)⟩,⟨Z334,Z1231,(R u98 Z2157 98),Z3618⟩,⟨Z545,Z1423,(R (R u109 Z2324 109) u111 111),Z3858⟩,⟨(R u80 Z814 80),Z1764,(R u53 Z2706 53),Z4025⟩⟩,⟨⟨Z172,Z1126,Z2019,Z3395⟩,⟨(R Z377 u16 16),(R u18 Z1297 18),Z2211,Z3684⟩,⟨(R Z588 u16 16),(R u29 Z1453 29),(R u63 Z2401 63),Z3896⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),Z2878,Z4073⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1180 u95 95) u119 119),Z2045,Z3500⟩,⟨(R u65 Z443 65),Z1344,Z2241,Z3758⟩,⟨(R u109 Z653 109),(R (R Z1549 u93 93) u126 126),(R (R Z2616 u55 55) u59 59),Z3925⟩,⟨Z950,Z1852,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4137⟩⟩,⟨⟨Z302,Z1208,Z2094,Z3578⟩,⟨Z513,Z1397,Z2267,Z3806⟩,⟨(R Z749 u16 16),(R Z1629 u16 16),Z2665,Z3959⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R Z3095 u59 59),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1081 18),Z1991,Z3318⟩,⟨Z341,Z1235,Z2166,Z3633⟩,⟨Z551,Z1427,(R (R Z2354 u45 45) u62 62),Z3864⟩,⟨(R u80 Z818 80),Z1777,(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z4033 u62 62) u126 126)⟩⟩,⟨⟨Z194,Z1135,Z2027,Z3460⟩,⟨(R u80 Z387 80),Z1311,(R (R Z2221 u111 111) u123 123),Z3697⟩,⟨(R u80 Z608 80),(R (R u29 Z1470 29) u61 61),(R Z2459 u16 16),Z3903⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1824,(R Z2884 u55 55),Z4103⟩⟩,⟨⟨Z247,Z1187,Z2053,Z3538⟩,⟨(R u65 Z450 65),(R Z1367 u59 59),Z2252,Z3763⟩,⟨Z671,(R u63 Z1560 63),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3934⟩,⟨Z961,(R u109 Z1880 109),(R u57 Z2968 57),Z4156⟩⟩,⟨⟨Z309,Z1213,Z2117,Z3586⟩,⟨Z519,Z1403,Z2272,Z3826⟩,⟨(R u80 Z755 80),(R u80 Z1646 80),Z2678,Z3966⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1012 82),Z1955,(R u63 Z3235 63)⟩,⟨Z318,Z1218,(R u34 Z2131 34),Z3595⟩,⟨Z530,Z1412,(R u125 (R u109 Z2308 109) 125),Z3832⟩,⟨(R u80 Z807 80),(R u98 Z1736 98),Z2690,Z3977⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),Z3328⟩,⟨Z346,(R u29 Z1247 29),(R Z2193 u59 59),Z3644⟩,⟨Z558,Z1437,(R u109 Z2364 109),Z3881⟩,⟨(R u80 Z823 80),Z1791,(R (R Z2779 u50 50) u62 62),Z4044⟩⟩,⟨⟨(R u1 Z212 1),Z1156,Z2033,Z3467⟩,⟨(R u80 Z399 80),(R u82 Z1325 82),Z2228,Z3719⟩,⟨(R u29 Z624 29),(R u29 Z1502 29),(R u80 Z2476 80),Z3914⟩,⟨Z935,(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨Z276,Z1197,Z2060,Z3545⟩,⟨Z489,(R Z1388 u95 95),Z2257,Z3789⟩,⟨(R u80 Z699 80),(R u63 (R u29 Z1569 29) 63),Z2647,Z3944⟩,⟨(R Z967 u81 81),(R u34 Z1906 34),(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R u53 (R u29 Z1043 29) 53),(R Z1979 u55 55),(R u63 Z3269 63)⟩,⟨Z331,Z1226,(R u98 Z2151 98),Z3615⟩,⟨Z541,Z1418,(R u109 Z2320 109),Z3847⟩,⟨(R u80 Z811 80),Z1751,(R Z2696 u114 114),Z4019⟩⟩,⟨⟨Z139,(R u82 Z1114 82),Z2014,Z3337⟩,⟨Z353,(R (R (R Z1286 u81 81) u93 93) u121 121),Z2198,Z3680⟩,⟨Z565,Z1444,(R u63 Z2390 63),Z3885⟩,⟨(R u80 Z827 80),(R Z1795 u97 97),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4067⟩⟩,⟨⟨(R u65 Z231 65),(R Z1176 u95 95),Z2042,Z3495⟩,⟨(R u1 Z421 1),Z1337,Z2236,Z3745⟩,⟨Z646,Z1512,Z2594,Z3919⟩,⟨(R Z940 u17 17),(R u98 Z1840 98),(R u57 Z2922 57),Z4122⟩⟩,⟨⟨(R Z295 u66 66),Z1202,(R u57 Z2080 57),Z3574⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),Z2262,Z3799⟩,⟨(R Z745 u16 16),Z1606,Z2655,Z3952⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R Z3092 u59 59),(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1075 u81 81) u93 93) u117 117),(R Z1984 u55 55),(R u63 Z3273 63)⟩,⟨Z335,Z1232,(R u98 Z2158 98),Z3619⟩,⟨Z546,Z1424,Z2329,Z3860⟩,⟨(R u80 Z815 80),Z1765,(R u53 Z2719 53),Z4028⟩⟩,⟨⟨(R Z188 u66 66),Z1129,Z2020,Z3434⟩,⟨(R Z378 u16 16),(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3686⟩,⟨(R Z590 u16 16),(R u29 Z1455 29),(R u63 Z2402 63),Z3897⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R Z2880 u55 55),Z4075⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1181 u95 95) u119 119),Z2046,Z3505⟩,⟨(R u65 Z446 65),(R Z1363 u59 59),Z2242,Z3760⟩,⟨(R u109 Z657 109),(R (R Z1550 u93 93) u126 126),(R (R Z2619 u55 55) u59 59),Z3928⟩,⟨Z951,(R u53 Z1855 53),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4139⟩⟩,⟨⟨Z305,Z1210,(R u109 Z2097 109),Z3579⟩,⟨Z516,Z1399,Z2268,Z3810⟩,⟨Z750,(R Z1630 u16 16),(R Z2670 u50 50),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R Z3096 u59 59),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1083 18),Z1997,Z3319⟩,⟨Z342,(R u29 Z1236 29),Z2170,Z3635⟩,⟨Z554,Z1429,(R u109 Z2356 109),Z3866⟩,⟨(R u80 Z819 80),Z1778,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4035⟩⟩,⟨⟨(R u1 Z205 1),(R Z1151 u55 55),Z2028,Z3462⟩,⟨(R u80 Z388 80),(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3703⟩,⟨(R u80 Z610 80),(R (R u29 Z1471 29) u61 61),(R Z2460 u16 16),Z3906⟩,⟨Z917,(R u98 Z1826 98),Z2897,Z4105⟩⟩,⟨⟨Z249,Z1190,Z2054,Z3539⟩,⟨(R u65 Z452 65),Z1369,Z2253,Z3764⟩,⟨Z681,(R u63 Z1562 63),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3936⟩,⟨Z962,(R u109 Z1887 109),(R u57 Z2969 57),(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨Z310,Z1214,(R u34 Z2122 34),Z3587⟩,⟨Z522,Z1404,Z2273,Z3828⟩,⟨(R (R Z776 u95 95) u111 111),(R u80 Z1649 80),Z2679,Z3969⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1023,Z1958,(R u63 Z3236 63)⟩,⟨Z320,Z1222,(R u34 Z2134 34),Z3596⟩,⟨Z531,Z1413,(R u125 (R u109 Z2310 109) 125),Z3835⟩,⟨(R u80 Z808 80),(R u98 Z1739 98),Z2691,Z3979⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),Z3331⟩,⟨Z347,(R u57 (R u29 Z1248 29) 57),(R Z2194 u59 59),Z3651⟩,⟨Z559,Z1438,Z2368,Z3882⟩,⟨(R u80 Z824 80),Z1792,Z2795,Z4046⟩⟩,⟨⟨(R u65 Z221 65),Z1158,Z2039,Z3488⟩,⟨Z402,(R u82 Z1329 82),Z2229,Z3721⟩,⟨(R u29 Z630 29),(R u29 Z1503 29),(R u80 Z2479 80),Z3916⟩,⟨Z936,(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z4115⟩⟩,⟨⟨Z277,Z1198,Z2063,Z3546⟩,⟨Z501,(R (R Z1389 u95 95) u123 123),Z2258,Z3791⟩,⟨Z722,(R u63 Z1571 63),Z2652,Z3946⟩,⟨(R Z969 u81 81),(R u34 Z1910 34),Z3071,(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1052,(R Z1981 u55 55),(R u63 Z3270 63)⟩,⟨Z332,Z1228,(R u98 Z2152 98),Z3616⟩,⟨Z542,Z1420,(R u125 (R u109 Z2321 109) 125),Z3849⟩,⟨(R u80 Z812 80),Z1752,(R Z2697 u114 114),Z4022⟩⟩,⟨⟨Z158,(R u82 Z1115 82),Z2016,Z3339⟩,⟨Z363,Z1288,Z2200,Z3682⟩,⟨Z573,Z1446,(R u63 Z2392 63),Z3886⟩,⟨(R u80 Z828 80),(R Z1796 u97 97),Z2859,Z4068⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1177 u95 95) u119 119),Z2043,Z3496⟩,⟨(R u1 Z424 1),Z1341,Z2239,Z3749⟩,⟨(R u109 Z648 109),Z1538,Z2604,Z3922⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),(R u57 Z2932 57),(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨(R Z299 u66 66),Z1203,(R (R Z2086 u33 33) u45 45),Z3575⟩,⟨(R Z511 u66 66),Z1394,Z2265,Z3800⟩,⟨(R Z747 u16 16),Z1617,Z2656,Z3955⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R Z3093 u59 59),(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,Z1985,(R u63 Z3274 63)⟩,⟨Z336,Z1233,(R u98 Z2160 98),Z3620⟩,⟨Z548,Z1425,Z2342,Z3861⟩,⟨(R u80 Z816 80),Z1766,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4030⟩⟩,⟨⟨(R Z190 u66 66),Z1130,Z2021,Z3437⟩,⟨(R u80 Z384 80),(R u18 Z1303 18),(R Z2218 u111 111),Z3688⟩,⟨(R u80 Z597 80),(R u29 Z1464 29),Z2435,Z3900⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R Z2881 u55 55),Z4077⟩⟩,⟨⟨(R u65 Z239 65),Z1182,Z2047,Z3506⟩,⟨(R u65 Z447 65),(R Z1364 u59 59),Z2243,Z3761⟩,⟨(R u109 Z659 109),(R (R Z1551 u93 93) u126 126),(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨Z952,(R u53 Z1868 53),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨Z307,Z1211,(R u109 Z2103 109),Z3581⟩,⟨Z517,Z1400,Z2269,Z3817⟩,⟨(R u80 Z751 80),(R Z1631 u16 16),(R Z2671 u50 50),Z3963⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3111,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),Z3323⟩,⟨Z343,(R u57 Z1239 57),Z2172,Z3637⟩,⟨Z555,Z1430,(R u109 Z2357 109),Z3868⟩,⟨(R u80 Z820 80),Z1780,Z2753,Z4038⟩⟩,⟨⟨(R u1 Z206 1),(R Z1153 u55 55),Z2029,Z3463⟩,⟨(R u80 Z393 80),(R u82 Z1319 82),Z2223,Z3706⟩,⟨Z615,(R (R u29 Z1473 29) u61 61),(R Z2461 u16 16),Z3907⟩,⟨Z922,(R u98 Z1827 98),Z2898,Z4108⟩⟩,⟨⟨Z261,Z1191,Z2056,Z3540⟩,⟨Z455,Z1370,Z2254,Z3784⟩,⟨Z688,(R u63 Z1563 63),(R (R Z2644 u113 113) u123 123),Z3938⟩,⟨Z963,(R u109 Z1893 109),(R (R Z2991 u50 50) u62 62),Z4163⟩⟩,⟨⟨Z314,Z1215,(R u34 Z2125 34),Z3589⟩,⟨Z524,Z1406,Z2274,Z3829⟩,⟨(R u80 Z804 80),(R (R Z1654 u95 95) u128 128),Z2680,Z3970⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u53 (R u29 Z1032 29) 53),Z1965,(R u63 Z3246 63)⟩,⟨Z329,Z1223,(R u98 Z2145 98),Z3613⟩,⟨Z532,Z1415,(R u125 (R u109 Z2312 109) 125),Z3837⟩,⟨(R u80 Z809 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2692,(R (R Z3980 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),Z2011,Z3333⟩,⟨Z348,(R u57 (R u29 Z1254 29) 57),(R Z2195 u59 59),Z3658⟩,⟨Z560,Z1439,Z2370,Z3883⟩,⟨(R u80 Z825 80),(R Z1793 u97 97),(R (R (R Z2800 u114 114) u117 117) u126 126),Z4048⟩⟩,⟨⟨(R u65 Z225 65),Z1161,Z2040,Z3489⟩,⟨Z406,(R u82 Z1332 82),Z2230,Z3722⟩,⟨(R u29 Z632 29),(R u29 Z1506 29),(R (R Z2482 u111 111) u128 128),(R (R Z3917 u62 62) u126 126)⟩,⟨Z937,(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128),Z4118⟩⟩,⟨⟨Z283,Z1199,Z2064,Z3564⟩,⟨Z504,(R (R Z1390 u95 95) u123 123),Z2259,Z3792⟩,⟨Z724,(R u63 Z1572 63),Z2653,Z3949⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z3085,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1071 u81 81) u93 93) u117 117),(R Z1982 u55 55),(R u63 Z3271 63)⟩,⟨Z333,Z1229,(R u98 Z2154 98),Z3617⟩,⟨Z544,Z1421,(R u125 (R u109 Z2322 109) 125),Z3854⟩,⟨(R u80 Z813 80),Z1763,(R Z2699 u114 114),Z4023⟩⟩,⟨⟨Z159,(R u82 Z1120 82),Z2018,Z3341⟩,⟨(R Z374 u16 16),(R u18 Z1290 18),Z2205,Z3683⟩,⟨(R Z587 u16 16),(R u29 Z1452 29),(R u63 Z2399 63),Z3895⟩,⟨(R u80 Z829 80),(R u34 Z1800 34),Z2872,Z4070⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1179 u95 95) u119 119),Z2044,Z3498⟩,⟨(R u65 Z440 65),Z1343,Z2240,Z3756⟩,⟨(R u109 Z651 109),Z1540,(R (R Z2615 u55 55) u59 59),Z3923⟩,⟨Z948,Z1850,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4135⟩⟩,⟨⟨Z300,Z1205,(R u109 Z2091 109),Z3577⟩,⟨Z512,Z1395,Z2266,Z3803⟩,⟨(R Z748 u16 16),(R Z1627 u16 16),Z2664,Z3957⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),(R Z3094 u59 59),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1077 18),Z1988,Z3317⟩,⟨Z340,Z1234,(R u98 Z2163 98),Z3632⟩,⟨Z550,Z1426,Z2344,Z3863⟩,⟨(R u80 Z817 80),(R Z1768 u33 33),(R (R (R u53 Z2722 53) u55 55) u61 61),Z4032⟩⟩,⟨⟨(R Z191 u66 66),Z1132,Z2025,Z3458⟩,⟨Z386,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3696⟩,⟨(R u80 Z598 80),(R (R u29 Z1469 29) u61 61),(R Z2458 u16 16),Z3901⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R Z2883 u55 55),(R (R Z4078 u62 62) u126 126)⟩⟩,⟨⟨Z244,Z1184,Z2051,Z3536⟩,⟨(R u65 Z449 65),(R Z1366 u59 59),Z2250,Z3762⟩,⟨(R Z665 u93 93),(R u63 (R u29 Z1557 29) 63),Z2630,Z3931⟩,⟨Z960,(R (R Z1874 u33 33) u45 45),Z2965,Z4154⟩⟩,⟨⟨Z308,Z1212,(R (R Z2114 u97 97) u121 121),Z3582⟩,⟨Z518,Z1401,Z2271,Z3823⟩,⟨(R u80 Z752 80),(R u80 Z1644 80),(R Z2673 u50 50),Z3964⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3117,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1089 18),(R Z2006 u111 111),Z3325⟩,⟨Z344,(R u29 Z1241 29),Z2179,Z3639⟩,⟨Z556,Z1432,(R u109 Z2359 109),Z3875⟩,⟨(R u80 Z821 80),Z1789,(R u53 Z2756 53),Z4039⟩⟩,⟨⟨(R u1 Z207 1),(R Z1154 u55 55),Z2030,Z3464⟩,⟨Z395,(R u82 Z1322 82),Z2224,Z3716⟩,⟨Z618,Z1500,Z2472,Z3909⟩,⟨Z924,(R u98 Z1828 98),Z2904,Z4110⟩⟩,⟨⟨Z262,Z1192,Z2057,Z3542⟩,⟨Z460,Z1375,Z2255,Z3786⟩,⟨(R Z692 u16 16),(R u63 (R u29 Z1566 29) 63),(R (R Z2645 u119 119) u123 123),(R (R Z3939 u62 62) u126 126)⟩,⟨(R Z964 u81 81),(R (R Z1901 u97 97) u117 117),Z3007,(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨Z315,Z1216,(R u34 Z2126 34),Z3591⟩,⟨Z525,Z1407,Z2275,Z3830⟩,⟨(R u80 Z805 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2681,Z3972⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),(R u82 Z1009 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
