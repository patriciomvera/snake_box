import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12685058205) (lf 16712016101) (lf 3441023)) (node (lf 1220629) (lf 119311039013063) (lf 141303956185305) (lf 12080144436)) (node (lf 1319071) (lf 119311307415701) (lf 3547567) (lf 16644735060)) (node (lf 10920940892388331913224) (lf 53332690034775) (lf 3195211) (lf 10920940892388331913224))) (node (node (lf 13221666949) (lf 1441187619047702576) (lf 68726792429645) (lf 16912449543)) (node (lf 86321931657349) (lf 1925339) (lf 1711436585126035516) (lf 116561118134336)) (node (lf 35736342700049) (lf 1117015867454554312) (lf 3375385) (lf 138553766936676)) (node (lf 7449600047) (lf 1585320401457348640) (lf 3473751) (lf 7449600047))) (node (node (lf 110511187435657) (lf 55530236715013) (lf 17114718443) (lf 138548666662936)) (node (lf 153933305774088) (lf 647239) (lf 140754603065566) (lf 16912449603)) (node (lf 106113677861009) (lf 53332555816989) (lf 3522857) (lf 106113677861009)) (node (lf 3557187619) (lf 1876069) (lf 3457381) (lf 3557187619))) (node (node (lf 1695919) (lf 1630279) (lf 1153052362330144976) (lf 139648446742556)) (node (lf 1286173) (lf 15101206673) (lf 17249018081) (lf 15033172047)) (node (lf 55528894308389) (lf 139103053766813) (lf 3350935) (lf 55528894308389)) (node (lf 12617859226) (lf 13208400238713586335814) (lf 3391859) (lf 12617859226)))) (node (node (node (lf 1409359877) (lf 139101174472885) (lf 1925227) (lf 10469212167)) (node (lf 46731190509587) (lf 8560226109437932765320) (lf 16712007896) (lf 116560312827956)) (node (lf 1826975) (lf 188024407908422) (lf 3227913) (lf 15301640278)) (node (lf 1342130966160039970) (lf 69825498701855) (lf 3178833) (lf 1342130966160039970))) (node (node (lf 581639) (lf 106115489988768) (lf 16980484331) (lf 98966247473176)) (node (lf 117108257235077) (lf 7315497029) (lf 140754468700348) (lf 126456722931776)) (node (lf 87045020344130017658339344) (lf 1794139) (lf 3490073) (lf 139653412798566)) (node (lf 16040452267) (lf 141302345375905) (lf 3277149) (lf 16040452267))) (node (node (lf 1946296333) (lf 97926681079912863791333380) (lf 17114718383) (lf 105563585773596)) (node (lf 14563877013) (lf 1695943) (lf 141304359002337) (lf 116561655005256)) (node (lf 8265006124671624773776) (lf 68725987057749) (lf 3440941) (lf 8265006124671624773776)) (node (lf 1387141674136125460) (lf 13134568224772871192612) (lf 3408231) (lf 1387141674136125460))) (node (node (lf 2214731789) (lf 126457663258823) (lf 1153052362061512880) (lf 13422362664)) (node (lf 85837127663781805736280084) (lf 1744981) (lf 3162371) (lf 15435874383)) (node (lf 125906229436579) (lf 139103322218701) (lf 3506497) (lf 125906229436579)) (node (lf 35738221977629) (lf 130857454854342) (lf 3187075) (lf 35738221977629)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 109412288176133265261609002) (lf 13422362631)) (node (lf 29138736029701) (lf 745551) (lf 8389615707) (lf 126455917625396)) (node (lf 35736342749209) (lf 123709622493337) (lf 3326221) (lf 17046683734)) (node (lf 7315267621) (lf 140202833862875) (lf 3391829) (lf 7315267621))) (node (node (lf 40134925950981) (lf 140750441808032) (lf 16980484301) (lf 10201194520)) (node (lf 117110136348821) (lf 14027432133) (lf 69826975096895) (lf 13422362691)) (node (lf 106113677910169) (lf 1810651) (lf 3391773) (lf 106113677910169)) (node (lf 35737416622121) (lf 9445746397716005126304) (lf 3440993) (lf 35737416622121))) (node (node (lf 647199) (lf 112713432342661) (lf 16040960209) (lf 13892812828)) (node (lf 88520954912905) (lf 53331750395977) (lf 17249067233) (lf 126457259802696)) (node (lf 1400995) (lf 68725718556749) (lf 3391797) (lf 1400995)) (node (lf 103366241058964) (lf 129757943210148) (lf 3539303) (lf 103366241058964))) (node (node (lf 5436219409) (lf 44535120453641) (lf 974899) (lf 704552)) (node (lf 121508719763613) (lf 186923151433748) (lf 3252619) (lf 16912449615)) (node (lf 1892515) (lf 121510330736797) (lf 3227975) (lf 1892515)) (node (lf 68723839311901) (lf 57731273269289) (lf 3416479) (lf 68723839311901)))) (node (node (node (lf 10000375941) (lf 1581121) (lf 130857723322538) (lf 15033171975)) (node (lf 46731190509573) (lf 1794253) (lf 1711436586065690716) (lf 12885450816)) (node (lf 53328528777241) (lf 136904298930377) (lf 3260687) (lf 138553498501216)) (node (lf 11068532865974057336844) (lf 1144036915530023070) (lf 3539285) (lf 11068532865974057336844))) (node (node (lf 40134926082057) (lf 1613893) (lf 69826438324327) (lf 123155503644696)) (node (lf 1302681) (lf 13758931085) (lf 14093884496544902398014) (lf 15033172035)) (node (lf 123705863938201) (lf 1794203) (lf 3375401) (lf 123705863938201)) (node (lf 35737416572945) (lf 7181475939) (lf 3539297) (lf 35737416572945))) (node (node (lf 1433745) (lf 125908377247941) (lf 17248919729) (lf 125354795368476)) (node (lf 1270064574955216914) (lf 14027432137) (lf 141304224751841) (lf 14227767375)) (node (lf 3557072931) (lf 123709890978005) (lf 3522869) (lf 3557072931)) (node (lf 103366241058964) (lf 1892455) (lf 3309935) (lf 103366241058964))) (node (node (lf 14027071633) (lf 12101532526851584983048) (lf 1666398940256026674) (lf 2031656)) (node (lf 8117414157133615890572) (lf 14564368581) (lf 3350935) (lf 14227783764)) (node (lf 1333091880732491784) (lf 8265136760400524181660) (lf 3457353) (lf 1333091880732491784)) (node (lf 8389107741) (lf 128108608659657) (lf 3539325) (lf 8389107741))))) (node (node (node (node (lf 1327236) (lf 16980091061) (lf 15638241481) (lf 3506559)) (node (lf 29138736029715) (lf 114912455598217) (lf 140754200363224) (lf 109963242962996)) (node (lf 14966595743) (lf 990910679573102740) (lf 3383707) (lf 138552693194836)) (node (lf 1400875) (lf 69825498701915) (lf 3244363) (lf 1400875))) (node (node (lf 13221798021) (lf 1441187619047702560) (lf 8389501029) (lf 17046683655)) (node (lf 99516339658901) (lf 128657491869900) (lf 141304224653501) (lf 12885606464)) (node (lf 53328528744465) (lf 1008925627771322520) (lf 3408153) (lf 139653278580836)) (node (lf 1450159) (lf 12986944728738600452128) (lf 3490135) (lf 1450159))) (node (node (lf 83572548509828) (lf 55531042086981) (lf 16040943791) (lf 139648178307096)) (node (lf 153933775577096) (lf 778319) (lf 17114710238) (lf 17046683715)) (node (lf 123705863905425) (lf 68725718605909) (lf 3309867) (lf 123705863905425)) (node (lf 3557187603) (lf 13134568226422340206660) (lf 3506533) (lf 3557187603))) (node (node (lf 113261375897744) (lf 56630687899719) (lf 1153052362330144944) (lf 12080021544)) (node (lf 18143888187405) (lf 8265082710607389065360) (lf 17249018049) (lf 15034081376)) (node (lf 3557072901) (lf 123709890928845) (lf 3375425) (lf 3557072901)) (node (lf 1392794) (lf 13208400242012188368966) (lf 3539315) (lf 1392794)))) (node (node (node (lf 2483101701) (lf 139101174472861) (lf 7449976939) (lf 327687)) (node (lf 46732801122323) (lf 8560262142083443769480) (lf 140754200363224) (lf 12080300084)) (node (lf 1318945) (lf 1540295950055694406) (lf 3178765) (lf 15435874390)) (node (lf 15771984035) (lf 69825364451415) (lf 3211601) (lf 15771984035))) (node (node (lf 1122313) (lf 140750441906352) (lf 139104127639781) (lf 105563317338136)) (node (lf 117110136316053) (lf 5167947789) (lf 1153060608667254972) (lf 16644571200)) (node (lf 87046200935750735069642768) (lf 6376104027) (lf 3522841) (lf 16913465468)) (node (lf 1958063) (lf 9445746397716005191888) (lf 3318163) (lf 1958063))) (node (node (lf 1946263557) (lf 97926681115943859833552900) (lf 140203773485287) (lf 10469531676)) (node (lf 10805780617) (lf 1827023) (lf 17249067257) (lf 13422477384)) (node (lf 1335331) (lf 53332555767837) (lf 3457325) (lf 1335331)) (node (lf 1387137825643986964) (lf 13134568226422339960868) (lf 3424615) (lf 1387137825643986964))) (node (node (lf 2214731785) (lf 15436726471) (lf 1153051262549885104) (lf 647208)) (node (lf 85837127663781805736280076) (lf 51132995510293) (lf 3187075) (lf 15436734566)) (node (lf 125906229436549) (lf 123709890863261) (lf 3522881) (lf 125906229436549)) (node (lf 68723839311925) (lf 1908841) (lf 3219847) (lf 68723839311925)))) (node (node (node (lf 10000343173) (lf 69823350956063) (lf 16040960235) (lf 1695751)) (node (lf 46730922074117) (lf 876623) (lf 8523833451) (lf 16644472884)) (node (lf 53328528793625) (lf 136903762026697) (lf 3162383) (lf 125359358771296)) (node (lf 11068316686594471133196) (lf 140202833862815) (lf 3424597) (lf 11068316686594471133196))) (node (node (lf 22541666230281) (lf 565315) (lf 139104127590605) (lf 13892780056)) (node (lf 117110136283269) (lf 14832771277) (lf 69826438225983) (lf 1695811)) (node (lf 123705863954585) (lf 14832853147) (lf 3490077) (lf 123705863954585)) (node (lf 4362477609) (lf 9445746397715736690848) (lf 3473761) (lf 4362477609))) (node (node (lf 647215) (lf 125908377215173) (lf 16040927409) (lf 116558702215196)) (node (lf 972865490711117960) (lf 53331750363153) (lf 17249067201) (lf 16644636744)) (node (lf 1351717) (lf 68725718556701) (lf 3424565) (lf 1351717)) (node (lf 12617949348) (lf 127558718357668) (lf 3457387) (lf 12617949348))) (node (node (lf 10805715081) (lf 57729796874309) (lf 1007715) (lf 15033172008)) (node (lf 8117288054694580748428) (lf 186922681532436) (lf 3285391) (lf 16913129596)) (node (lf 1892527) (lf 139103053717661) (lf 3375433) (lf 1892527)) (node (lf 4094074909) (lf 57731139051561) (lf 3441021) (lf 4094074909)))) (node (node (node (lf 11074117765) (lf 35738356260897) (lf 1941613) (lf 15301640199)) (node (lf 46732801187861) (lf 1925325) (lf 1711436586065690684) (lf 109964048269376)) (node (lf 35736342732817) (lf 123709622395033) (lf 3293455) (lf 139653010145376)) (node (lf 4228259887) (lf 1843297) (lf 3359063) (lf 4228259887))) (node (node (lf 79791760533807327459983364) (lf 55530505183301) (lf 69826438291503) (lf 125354526933016)) (node (lf 1294488) (lf 15906611405) (lf 140754603065566) (lf 15301640259)) (node (lf 106113677893777) (lf 1810525) (lf 3408169) (lf 106113677893777)) (node (lf 12953460911) (lf 6778806307) (lf 3375461) (lf 12953460911))) (node (node (lf 1695889) (lf 125908377182341) (lf 15906513073) (lf 126454307012636)) (node (lf 10671595675) (lf 15101206733) (lf 141304224751809) (lf 14228774996)) (node (lf 3557105701) (lf 139103322218715) (lf 3211583) (lf 3557105701)) (node (lf 1540266) (lf 61029942616135) (lf 3342703) (lf 1540266))) (node (node (lf 14027202705) (lf 12101532530700077023240) (lf 8523800679) (lf 16912449576)) (node (lf 4228128799) (lf 14564368533) (lf 3449251) (lf 123159530176596)) (node (lf 1333122667527872548) (lf 9298167940976811278492) (lf 3490121) (lf 1333122667527872548)) (node (lf 12953559221) (lf 16712016103) (lf 3359103) (lf 12953559221))))) (node (node (node (node (lf 1089541) (lf 16980091037) (lf 136904835899593) (lf 3539327)) (node (lf 46730922074131) (lf 8560262142083443769540) (lf 17181909224) (lf 12080242740)) (node (lf 1302683) (lf 1540295950055694406) (lf 3178761) (lf 139652204838996)) (node (lf 7181000739) (lf 69825498701911) (lf 3260747) (lf 7181000739))) (node (node (lf 7231862348606289805445) (lf 11806208975238779502624) (lf 8389501005) (lf 85772107743256)) (node (lf 117108525703317) (lf 5436448837) (lf 140754468831452) (lf 123158187999296)) (node (lf 53330676293657) (lf 1117015867454554264) (lf 3424537) (lf 16644882534)) (node (lf 16040468655) (lf 1585320401457250336) (lf 3539287) (lf 16040468655))) (node (node (lf 1155085) (lf 55531042021381) (lf 17114718439) (lf 10469310492)) (node (lf 1261025489527668744) (lf 909391) (lf 141304359002361) (lf 13422420040)) (node (lf 123708011454617) (lf 68725718605853) (lf 3326251) (lf 123708011454617)) (node (lf 1482805) (lf 13134568226422340206628) (lf 3539301) (lf 1482805))) (node (node (lf 1187857) (lf 98531217785703672605851654) (lf 1071986469257216176) (lf 12885426216)) (node (lf 33537319477269) (lf 1794261) (lf 141303956119745) (lf 15301640271)) (node (lf 6778429477) (lf 139103322218709) (lf 3408193) (lf 6778429477)) (node (lf 1548349) (lf 16040927463) (lf 3252619) (lf 1548349)))) (node (node (node (lf 1409392645) (lf 139100905971869) (lf 7315742819) (lf 12080021511)) (node (lf 29139004497941) (lf 8560262142083443753096) (lf 8523849851) (lf 123157382692916)) (node (lf 35736342749213) (lf 123709622493385) (lf 3195149) (lf 2031702)) (node (lf 128654538793122) (lf 52232909938719) (lf 3244369) (lf 128654538793122))) (node (node (lf 22541666164741) (lf 140750441906336) (lf 16980484325) (lf 10201096216)) (node (lf 99516339626117) (lf 7315628109) (lf 139104060407996) (lf 138551351017536)) (node (lf 106113677910173) (lf 12765696389844770185242) (lf 3195163) (lf 17047683198)) (node (lf 1450033) (lf 8302034753247350751392) (lf 3375457) (lf 1450033))) (node (node (lf 9887797112474236461060) (lf 117111747322053) (lf 9372022478413690945710) (lf 109961632350236)) (node (lf 14563942553) (lf 1958095) (lf 141304358969569) (lf 123158724870216)) (node (lf 1351843) (lf 68725987057741) (lf 3522861) (lf 1351843)) (node (lf 11363464594523139899412) (lf 130307766132901) (lf 3457383) (lf 11363464594523139899412))) (node (node (lf 5435957257) (lf 1646665) (lf 1007735) (lf 1695784)) (node (lf 85837127663781805736230924) (lf 186923151433796) (lf 3195139) (lf 2031695)) (node (lf 98967120789636) (lf 139103322218653) (lf 3547567) (lf 98967120789636)) (node (lf 4362575901) (lf 57731273498697) (lf 3375485) (lf 4362575901)))) (node (node (node (lf 11074084997) (lf 1432179870104141854) (lf 15906726059) (lf 14227767303)) (node (lf 46732801155093) (lf 12175328519692063703106) (lf 8523833435) (lf 138550545711156)) (node (lf 53330676293663) (lf 119311307448473) (lf 3211535) (lf 126458870415456)) (node (lf 11068532865974057386020) (lf 140202699612319) (lf 3473749) (lf 11068532865974057386020))) (node (node (lf 40133852274697) (lf 581699) (lf 1135037413930598604) (lf 116558433779736)) (node (lf 954848893111279748) (lf 14832738501) (lf 14093884496544902529118) (lf 14227767363)) (node (lf 123708011454623) (lf 1827035) (lf 3522845) (lf 123708011454623)) (node (lf 3288670225) (lf 9445746396616225063072) (lf 3490145) (lf 3288670225))) (node (node (lf 9961593105864873607174) (lf 117111478853765) (lf 15906709713) (lf 10469687324)) (node (lf 1269787) (lf 12396576851988690042896) (lf 141304358772929) (lf 138551887888456)) (node (lf 29139809902627) (lf 68725718491165) (lf 3473717) (lf 29139809902627)) (node (lf 12617949332) (lf 129757741613220) (lf 3211631) (lf 12617949332))) (node (node (lf 11879456905) (lf 12101532530700077023300) (lf 1007667) (lf 15301640232)) (node (lf 8117414157133615939732) (lf 1531274456545656852) (lf 3293443) (lf 17046683727)) (node (lf 15436464290) (lf 139103053652125) (lf 3408201) (lf 15436464290)) (node (lf 8389107765) (lf 15638257893) (lf 3473789) (lf 8389107765)))) (node (node (node (lf 13221601413) (lf 35738356162593) (lf 68726792478821) (lf 15435874311)) (node (lf 46732801122309) (lf 1794255) (lf 1711436586065559612) (lf 12885549120)) (node (lf 53328528777233) (lf 136904298930329) (lf 3326223) (lf 126459138850916)) (node (lf 7449485359) (lf 53332690051153) (lf 3408215) (lf 7449485359))) (node (node (lf 79791760605864921497911300) (lf 55531042054213) (lf 13503516619794991923246) (lf 126454038577176)) (node (lf 1253401) (lf 1695823) (lf 17181958382) (lf 15435874371)) (node (lf 123705863938193) (lf 53332555817045) (lf 3424553) (lf 123705863938193)) (node (lf 12953460881) (lf 7181492323) (lf 3391845) (lf 12953460881))) (node (node (lf 1433759) (lf 954875284611965060) (lf 17248886961) (lf 16644276252)) (node (lf 14698127515) (lf 15101206729) (lf 17249050849) (lf 704591)) (node (lf 6778331173) (lf 123709890977949) (lf 3244351) (lf 6778331173)) (node (lf 1540250) (lf 108203214782563847118798918) (lf 3482023) (lf 1540250))) (node (node (lf 3422724115) (lf 12101532530700077006856) (lf 8523800663) (lf 17046683688)) (node (lf 6375612447) (lf 121510599237829) (lf 3482023) (lf 125358553464916)) (node (lf 1333122667058069512) (lf 9298154428528259072156) (lf 3539273) (lf 1333122667058069512)) (node (lf 12953559197) (lf 15638257865) (lf 3383707) (lf 12953559197))))) (node (node (node (node (lf 872488965) (lf 106115557138589) (lf 16712016073) (lf 10200743943)) (node (lf 29139004465171) (lf 7969930299079227113608) (lf 17181909208) (lf 13893009460)) (node (lf 14966579355) (lf 188024407965783) (lf 3211529) (lf 15033172054)) (node (lf 58827026554915) (lf 53332690001951) (lf 3342667) (lf 58827026554915))) (node (node (lf 73735) (lf 1441187618913386528) (lf 15906726117) (lf 10200875032)) (node (lf 99516071190661) (lf 6241787981) (lf 140754468831420) (lf 125357211287616)) (node (lf 53330676293649) (lf 1117015867454455960) (lf 3473689) (lf 138553901154406)) (node (lf 1433771) (lf 1585320401323032608) (lf 3359067) (lf 1433771))) (node (node (lf 1140957189) (lf 97926090784102505085681668) (lf 16040911023) (lf 98966515908636)) (node (lf 10805780629) (lf 1712335) (lf 17249067261) (lf 13893173320)) (node (lf 123708011454609) (lf 53332555767885) (lf 3391789) (lf 123708011454609)) (node (lf 1387141674136125476) (lf 13134550210374361710628) (lf 3359079) (lf 1387141674136125476))) (node (node (lf 1140957193) (lf 13826064583) (lf 1153052362329948336) (lf 548904)) (node (lf 51131384602653) (lf 1786068) (lf 17248821441) (lf 15302516836)) (node (lf 55528894275589) (lf 123709890928797) (lf 3440961) (lf 55528894275589)) (node (lf 4362575925) (lf 16040911047) (lf 3449251) (lf 4362575925)))) (node (node (node (lf 4630618117) (lf 1135012671898681500) (lf 7315742763) (lf 12885426183)) (node (lf 46731190542357) (lf 647245) (lf 8389615723) (lf 125356405981236)) (node (lf 53328528793629) (lf 136904298930389) (lf 3244301) (lf 16912449622)) (node (lf 3288637453) (lf 69825364418591) (lf 3375445) (lf 3288637453))) (node (node (lf 40133852209157) (lf 1153027620096835744) (lf 15906676941) (lf 109961363914776)) (node (lf 117108525670533) (lf 7315496973) (lf 2089087) (lf 139650862661696)) (node (lf 123705863954589) (lf 14967087323) (lf 3277083) (lf 139654889193596)) (node (lf 4362477615) (lf 9445746397716005191840) (lf 3408225) (lf 4362477615))) (node (node (lf 647185) (lf 125907840344261) (lf 17248936173) (lf 10469629980)) (node (lf 14563877001) (lf 1712209) (lf 141304358969537) (lf 125357748158536)) (node (lf 11476967587) (lf 68725987057693) (lf 3375413) (lf 11476967587)) (node (lf 1387141674136010772) (lf 129757943210180) (lf 3506535) (lf 1387141674136010772))) (node (node (lf 5436088337) (lf 44535120453701) (lf 974947) (lf 14227767336)) (node (lf 121508719730843) (lf 1531274456545656852) (lf 3227907) (lf 2031823)) (node (lf 125355399856260) (lf 139103053717709) (lf 3227973) (lf 125355399856260)) (node (lf 8389140541) (lf 57731273498665) (lf 3391869) (lf 8389140541)))) (node (node (node (lf 13221568645) (lf 1432213954964602910) (lf 16040943787) (lf 704519)) (node (lf 29139004465157) (lf 1695949) (lf 2072701) (lf 139650057355316)) (node (lf 35736342732825) (lf 136903762026649) (lf 3244303) (lf 16644833376)) (node (lf 11068532865973654683660) (lf 1008928926708908190) (lf 3490133) (lf 11068532865973654683660))) (node (node (lf 40134926016521) (lf 811075) (lf 1957999) (lf 10201251864)) (node (lf 954862087519248516) (lf 15906480325) (lf 14093884496544902529086) (lf 704579)) (node (lf 106113677893785) (lf 14967070875) (lf 3178785) (lf 106113677893785)) (node (lf 4362477585) (lf 6913040483) (lf 3514795) (lf 4362477585))) (node (node (lf 1302673) (lf 125907571875973) (lf 17248919761) (lf 123155772080156)) (node (lf 1270031589472165906) (lf 12396644407632502292496) (lf 17249050873) (lf 139651399532616)) (node (lf 55528088969251) (lf 105180088500219139439820828) (lf 3506485) (lf 55528088969251)) (node (lf 12148048020) (lf 1062977070777794724) (lf 3285391) (lf 12148048020))) (node (node (lf 11879587985) (lf 12101424440460528091144) (lf 811059) (lf 15435874344)) (node (lf 8117414157133615939724) (lf 14832836821) (lf 3326211) (lf 17047347326)) (node (lf 26940786647049) (lf 9298167940976811344076) (lf 3424585) (lf 26940786647049)) (node (lf 68723570810909) (lf 136904835916005) (lf 3506557) (lf 68723570810909)))) (node (node (node (lf 11074183301) (lf 11806208975238779502624) (lf 8389501035) (lf 2031623)) (node (lf 83418980732527781374738436) (lf 1925327) (lf 14020088513050138345532) (lf 13893107776)) (node (lf 53330676293661) (lf 136903761928345) (lf 3178773) (lf 16644866148)) (node (lf 4228243499) (lf 1585320401457348688) (lf 3424599) (lf 4228243499))) (node (node (lf 110511187370117) (lf 46734143692805) (lf 16040943847) (lf 16644243480)) (node (lf 153933775577108) (lf 663631) (lf 17181958366) (lf 2031683)) (node (lf 123708011454621) (lf 68725987057755) (lf 3457321) (lf 123708011454621)) (node (lf 105564995960976) (lf 6913024035) (lf 3424613) (lf 105564995960976))) (node (node (lf 1695903) (lf 1026932878649892996) (lf 15638077617) (lf 138548935098396)) (node (lf 119857371906203) (lf 14027399313) (lf 17249050817) (lf 1695830)) (node (lf 29139809902597) (lf 139103053766869) (lf 3277119) (lf 29139809902597)) (node (lf 12617859226) (lf 13208400242012188368994) (lf 3359091) (lf 12617859226))) (node (node (lf 3422773267) (lf 119310502125765) (lf 7986798679) (lf 105565196386356)) (node (lf 6375858207) (lf 121510599237781) (lf 3514795) (lf 126458065109076)) (node (lf 1333122667527872520) (lf 1826911) (lf 3162443) (lf 1333122667527872520)) (node (lf 16980123837) (lf 136904835915977) (lf 3408255) (lf 16980123837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc61a083810741 0x4be09e812f00c5 0x154a09ec5f10aa1 0x824253473389f6) (w 0x1cde1b284a48e6b 0xa5427785e50b05 0x2040ec47398002 0x1cf62f885908e77)) (q (w 0x17022b5c5010ad5 0x1d062aa873f8bba 0x13c42774743878a 0x17ac28a44ef8002) (w 0x13c6000805509da 0x171a3a2c5e70acd 0x1d1e2dd85c78bfa 0x121a3a4c2e10761))) (q (q (w 0x17c42f7474b862e 0x12743a7c5650e9b 0x1d3c11147518446 0x1d4609287508ea7) (w 0x17ca2cbc4ff0b2d 0x5940e347558e66 0x1d660ad81c68eaf 0x14723adc34f0741)) (q (w 0x76227cc05509f2 0x54c1e8451d8162 0x177e2ef84788ebb 0x12723afc14300c5) (w 0x165c2ab476186a6 0x1d962f885228ec7 0x14042ac45518aa2 0x1d9e2fe85628ab3)))) (q (q (q (w 0x167a3b4c4330545 0x1db6300876b8bce 0x5a43b7c16b0005 0x1dce1c283a08ee3) (w 0x140e281859b060d 0x18023bac01f0005 0x7722e5c5cb0bce 0x1dde05d8203020a)) (q (w 0x17f42fd4779817a 0x1df610181d48ef7 0x1dc40e9477f8156 0x1e0e3b881d68f03) (w 0x47c1d047858156 0x8240ea47878696 0x1e2e10181d28f13 0x17ee25b87670bf5))) (q (q (w 0x16ba3b3c565044d 0x17be2f7878d8be2 0xc5c244478f8742 0x16d62db85b48f23) (w 0x1d3c11347938ad2 0x1e5e1fb84848f2b 0x120a3ccc3730951 0xa841bd479b8802)) (q (w 0x14542f585808f3b 0x1dd23cfc055052a 0x1e8e0ea87a1829a 0x41c06f47a583a6) (w 0x7663b881d88f4f 0x120a3d4c77b0b59 0x10ac3b447ab87ee 0x17ee2fd82208ed3))))) (q (q (q (q (w 0x1a4a3d6c31f0e19 0x1ebe33f869509b6 0xed22dfc5e70b7d 0xc5438047b185ba) (w 0x4f42b247b3863e 0x1ede20284888f6b 0x15223c6c78d0b21 0x151a3dcc5530bce)) (q (w 0x17ac29645478be2 0x7dc1a9849e8a5b 0x1ef627d85b08f77 0xf4a2dec5f10b79) (w 0x17742a547bf84a6 0x14d23e0c5f50a97 0x13f42aa45358a02 0x1f162db85f68f87))) (q (q (w 0x1f1e2e085dd0b29 0x126a3e4c5dd0be9 0xe923e0c1990f82 0xea40a447cb8b5e) (w 0xea6211849a8293 0x111425e47cd891a 0xadc15a84a48f9f 0x1f4e19d84a48fa3)) (q (w 0x1ed40e747d58836 0x14c23ecc2270faf 0xc7c24545318be2 0x1f763b182f28fb7) (w 0xed23efc3b7078d 0x12a23f0c2dd0636 0x120a3f1c3730416 0x103c0c447e5880e)))) (q (q (q (w 0x12a20c4c1930332 0xe1425c440f840a 0x13fe27f85328fcf 0xf3a299c5810529) (w 0x36c0ee47e984a6 0x1fb623a849c8fd7 0x164a0a4c1010291 0x1fc62f987ef8bce)) (q (w 0x137437d42f585ea 0x1a4c0b0871e8fe7 0x1fde3a081c68feb 0x11cc23a87f9878e) (w 0x11c423a84b88ff7 0x1ffe04a82f28ffb 0x1b613c806d04e9 0x126a400c5e70be5))) (q (q (w 0x15fc14a4803891a 0x69403144eb89d6 0x10c4151407780ee 0x18a402c4290aff) (w 0x12a2403c1bd0376 0x109c1e7480983fe 0x203605c80629017 0x1182407c43f07d1)) (q (w 0x10b425248118852 0x205622084bc9027 0x12a240bc3f90f7d 0x17a428f48198412) (w 0x27e000809f09d2 0x147e28c85d70abd 0x74a2afc055042e 0x7d40e3481b83f6)))))) (q (q (q (q (q (w 0x166e2fe859a903b 0x126a40fc095039d 0x1212410c1250f2a 0x2096200882389c6) (w 0x78c172810501bd 0x11d423885fa904f 0xf14239849a8bf7 0x1d7e099875e9053)) (q (w 0x20ae24f84730789 0x13ec27e85f30b82 0x149227dc5530aaa 0x16dc294482d8e8a) (w 0xa542798584905f 0xc7424344f38b52 0x16a601c80c48b0b 0x8f417748318232))) (q (q (w 0x20d611e82f29067 0x26c41bc34b1065 0x20ee09280be9073 0xf0a41ec31f0911) (w 0x16f429d483f876e 0x1d963b285909083 0x210e29f85dd0a4d 0xbca2c1c5830529)) (q (w 0x15da422c3c70f8e 0x1d1429e48478e8a 0x212626c871a8e8b 0xf42418c08f1061) (w 0x6cc0c0484b87ea 0x14f62f3853c909b 0x1212427c7450301 0x13f429f485189b6)))) (q (q (q (w 0x214e18f848689fb 0x75242ac0b103a9 0x154406248578156 0x145628a805490b3) (w 0x1492280c5010a55 0x1f1429445258bce 0x14ae3e485c08a53 0x98c1f045c18932)) (q (w 0x1f263f882f08f8b 0x1f0c29f485b893e 0x1f0e2cd85388a7f 0x20fa42ec59105e1) (w 0x17c42ba483f847a 0x122a42fc59104f2 0xbc2430c4070632 0x14ac1e248638692))) (q (q (w 0x11d423b849f10cb 0x218c3f8849c90cf 0x21ae169827a90d3 0x21b61b3830d0605) (w 0x21be06285510391 0x21c6061882d044d 0xa52439c4070911 0x23443745878b0e)) (q (w 0x21de0f586ae90eb 0xbc243cc34f0939 0x1d8c178487b8136 0x14e243fc1c910fb) (w 0x34402148818b8e 0x1292009c0730026 0x1ef42cf40d18862 0x15ca3dec3a10b3f))))) (q (q (q (q (w 0x9d4441c3050b36 0x221e22283e8910b 0xbb2284c5e50a11 0x17942b745918b22) (w 0x17a427480008adf 0x222624684b889d3 0x632445c3810609 0x200424e488d882e)) (q (w 0x20060e485538aa6 0x19ca447c47110fd 0x100c1e7489182b6 0xdde15083769127) (w 0x7722c8c5f10b21 0x164c176489583fa 0x12842c9c5f30bce 0xb341638468912f))) (q (q (w 0x5940ad86749133 0x219c27d81c69137 0xad41598284913b 0xaec20982a28567) (w 0x154a44fc46908d6 0xf6c1824553891a 0xdf6070837c9143 0x228e1fe844508d1)) (q (w 0x1462199c33303b9 0x147c02a45198bae 0x175e246849c8a3f 0x229616582c70765) (w 0x20060fb809b1001 0x14de28985e90a6d 0xc12094c0550252 0x152137c39f04de)))) (q (q (q (w 0x8f417645378a6e 0xe3c1c5879e914f 0x22a606f81dc871f 0x22ae31381610c75) (w 0x127242ec5f110b9 0xcbc25f48ad8f92 0x22c62f9849c915f 0x22ce18d82dd0759)) (q (w 0x10f42c085eb0ba9 0x17f42ef4295852a 0x17561c884be8b03 0xf7a2efc37f0985) (w 0x8f413c48b5886e 0x13b62768000916f 0x13ba28fc51f0429 0x22e60e181c102be))) (q (q (w 0x152400c3531001 0x134c11845198a32 0x6a60d4888c9177 0xe5a226c2cd0899) (w 0xb2c1cc43978596 0xb8e16382e28733 0x218203bc2cd00ed 0xafc16b486189c2)) (q (w 0x996014826485af 0xf201dc0270075 0x8cc123403d804e 0x92e119824a848f) (w 0x92221ec2c50879 0xafc16a42498466 0x1e603c814885ab 0x227a0a4c2c50529))))))) (q (q (q (q (q (q (w 0x13dc00042959132 0x627a800089ef 0x15227ac51700a9 0x146c02a45138a26) (w 0xcb62d3832c80ab 0x11e2208c5d30821 0x178c23c45178bc2 0xcb62fe832c88f3)) (q (w 0x173228dc5dd0af1 0x177420845798bba 0x15ee2db857a8823 0x145a2d1c5b70b45) (w 0x179c2bb45178be2 0x15362b6854c8aef 0x144a2a0c56d0a81 0x17ac28645138bd2))) (q (q (w 0x13b62f584ec8a1b 0x15c2299c5eb0a65 0x16ac000456d8bca 0x1562d580548003) (w 0x1512288c5610a21 0x158427b45458ac2 0xb0411a826489ef 0x9a6164826884cb)) (q (w 0x9aa133c2c904cd 0x58432c426b8592 0x36c0ef45618c8a 0x70c27741df80c6) (w 0x37444a45718382 0xb8426883b48b4f 0x16de0ae81808b57 0x135c2e6c3fb0905)))) (q (q (q (w 0x177641680c48ba7 0xf4c1e882b704b9 0x1a922f0c3f7056f 0x12fa2f1c4db09b2) (w 0x54c39d45e586fe 0x17a61fd84848bcf 0xfcc45b45eb89ae 0x17f628d82788be3)) (q (w 0x1d6239dc0950391 0xa446c565027a 0x1240cc4895815a 0x48c0624049836a) (w 0xe243cf41238066 0x15dc30041b58706 0x13d42b68264913f 0x15b623e87e684cb))) (q (q (w 0x6d616982d10369 0xc123f3c23d078d 0x22de25a876d8eda 0x22c45ec09d0e71) (w 0x230611c83c6917f 0x1c22461c3f707a1 0xd2c17848c582ba 0x166c29048c7811e)) (q (w 0x232e41d83071193 0x233609281170cad 0xa8a467c15d0789 0x15040bf48d18d0e) (w 0x148c39e883291a7 0xf1c2de857491ab 0x236611e88d784f2 0x23c1a588d51061))))) (q (q (q (q (w 0xb5427585889063 0xedc1f783c491ab 0x84410984f491b7 0x237e0ad87d891bb) (w 0x984470c43707d1 0x3c155804c91c7 0x9c06042ab8ffe 0x239e2cb87fe91cb)) (q (w 0x23a640f85510b51 0x1c52475c69f0545 0x239c2e148ed918e 0x1ed40e348e7878e) (w 0x23c623e870c91df 0xe92127c24f1125 0x19b415148f385aa 0xb1416184b491eb))) (q (q (w 0x3ec07e84b891ef 0x23ee11982f291f3 0x5fa073c0e705e1 0xb0c1d248fd8072) (w 0x137438d48ff857e 0x9c0614901898e 0x241619e83a09207 0x312483c03902f9)) (q (w 0x2372484c0330242 0x70c0af890b89de 0x15c42c1490d8382 0x2446216868e921f) (w 0x23aa2bfc6e70afd 0x10b42bf49138862 0x245636d82a28aff 0xa8a48bc1250445)))) (q (q (q (w 0x48427a49198de6 0x24762cd83089237 0x1b9435d861b0f3d 0x239447d879e923f) (w 0x248611982ec91f7 0x248e15f82c3073d 0x89a1abc4f306ad 0x1e7a279c1b90242)) (q (w 0xbca492c6190d72 0x882493c73d048a 0x88a494c1b10422 0x24a43cf81110426) (w 0x160c1dd84ee9257 0x24ae279892a925b 0x2492497c1b31041 0x1e5424e49258dc2))) (q (q (w 0x1d461a487509263 0x11f4499c385060d 0x24de28d8594926b 0x8cc340885f0ffd) (w 0x164c24e485f846a 0x45c2d449398686 0xc641da493b811e 0x30249ec4e105ba)) (q (w 0x75249fc2f30eca 0x108c4674941840e 0x17cc3f788a69287 0x251e1a48945893a) (w 0x1dec18288e30969 0x71a471c47d0b36 0x252e24d89498eaa 0x253623e83850969)))))) (q (q (q (q (q (w 0x253e39f85f50935 0xf724a8c9430846 0x8e41e74953886e 0xfc4131827912ab) (w 0x256629285b092af 0x13d23cac7950941 0x20321c6c583071a 0xb74146480d82e6)) (q (w 0x166428080be92b7 0x138c243495d85e2 0x21160ae884492bf 0xbca473c16111cd) (w 0x21123b2c93b0eca 0x1c841db823d011e 0x1004393867b0daa 0x21161f583fb080e))) (q (q (w 0x239c23b87dd0395 0xe406048e782c2 0x258e48e852092c3 0x2d24b2c2630611) (w 0x101c1344967803e 0x9a6270848307f6 0x72a4b4c1510319 0x69c4b4496b82ce)) (q (w 0x89c00585dc92d3 0xf2a005c0910fb2 0x8f41f988330f8e 0x25be0d584bc92db) (w 0x7224b8c74f0935 0x45411149738ec6 0x213e427822692eb 0x12ea3a2c74502fd)))) (q (q (q (w 0x146c2d9495392a6 0x25de26284868b67 0xe40c088430185 0x131425e484387e6) (w 0x25ee2d185ce92f3 0x2fa4bec42d094d 0x232405f497f8232 0xc3c2434981860e)) (q (w 0x26162c0854e9307 0xe624aec11712b9 0x25447349878206 0x26263e382ec91cf) (w 0xbc4182873d0b39 0x173c2d183049317 0x15e41f0498d87ba 0xd7c254498f8b42))) (q (q (w 0x264e3da81c89323 0x263e1f683b7131d 0x22fe19e8347117d 0x113246dc16111b5) (w 0xac42358461034a 0x23a20d2c401079e 0x171c1ee48e9812a 0x265e0cf855e932b)) (q (w 0x1e7a4ccc0a303a9 0x9042b84495892a 0xf742e385729337 0x124c24a499d84ea) (w 0x12563c682ec8927 0x1e36289850b0099 0x245a3c9c7930749 0x7bc11049939326))))) (q (q (q (q (w 0x268620083d2933f 0x268e1c283870abd 0x7941e2852b0941 0x26960eb81d502a6) (w 0xe7a2cfc59f0609 0xbb24d3c4990bde 0xf8a4d4c5b504de 0x21742d745cb8b96)) (q (w 0x9f649b827c9357 0x30a49bc1190eb5 0x22224d6c223105a 0x1e3c24e49af8ef6) (w 0x26c604a88628f1f 0x722434c34910d1 0x12224d9c1cf1172 0x84c3cf49b58626))) (q (q (w 0x1f740e749b78422 0xf2c3fd894e9373 0x8f4473494f82c2 0x26ee2b8858091cf) (w 0x1cea4dec41d0b05 0x1f2404a87ed10fa 0x100424247c9812a 0x114e22984bc937f)) (q (w 0x13b42b880830391 0x1f924e0c51509ea 0x2442b849c38626 0x271e0e781c7138b) (w 0x45c42cc859039d 0xdfc4a949c9811a 0x272e2bc859492a7 0x27361c383810f3d)))) (q (q (q (w 0x16724e7c59f073d 0x8f444249d18e9a 0x2756270879a93a7 0x6e44ebc127044d) (w 0x276e1fb848893b3 0x58411e87fb128d 0x16442e449dd87e6 0xab419f858293bf)) (q (w 0x12724f0c49d0936 0x13342c249e38922 0x222c4e8849c93cb 0x132c24249d18922) (w 0x27a63bd894c93cf 0x1e7a4f5c74d0a75 0x24c27649ed8686 0x55c39c49ef810a))) (q (q (w 0x14043024157883a 0xcbc14a49f18186 0x1cc03a893d0766 0xa1414580170086) (w 0x1ce18c84e105ba 0x49403ac3490741 0x24f62b585a48517 0xc2a4f9c1e503a5)) (q (w 0x98c18549f58b36 0x27e639e886293ef 0x89a4fdc10b0461 0x107c24d49fd824a) (w 0xfd444349ff891e 0x280e26984bc9403 0x4b609d812d00c5 0x4ee1ba84310959)))))))) (q (q (q (q (q (q (q (w 0xf3a502c1610795 0x11dc1e34a0787ea 0x21c0e44a09838e 0x283626387ce9417) (w 0xe8403880ff09e9 0x126a507c19b074e 0x594211881d08ea 0xd141aa89bc9423)) (q (w 0x7043f684ef0936 0x71c043809708ea 0x278a043c1f7039e 0x21943e64345868a) (w 0x278e2228a02937b 0xe82496c3b91259 0x126a1a0c3410706 0x1ec2501c48f083a))) (q (q (w 0x5a40e947b1861a 0x201637788049427 0x22da3b4c6ef0ed1 0x11f41c2898d08e6) (w 0x8c001498d84c6 0x285e24a839e942b 0x21e2328c6510545 0x7a43564879891a)) (q (w 0xd3c3c74a1983ee 0x26c04686349437 0x239e1f988e6943b 0x127250fc35305e1) (w 0xbc0624a218692 0x41405d402f8122 0x16a609285a8820b 0x288e16682cb0975)))) (q (q (q (w 0x21a2512c4e30d49 0xe82434c1e50102 0xdfc18349ab9356 0x28a62628484944f) (w 0x1c62515c5030b59 0x138c3514a2d8bc6 0x73643e81cc945f 0x28c627184cb0d5d)) (q (w 0x28ce27184d70d59 0xe8251ac4d70e05 0x21a40e94a379456 0xd3c312486983ae) (w 0x28ee0f787cc9473 0x77251ec4d70e31 0xd4c4564a3f8406 0x752521c08f1483))) (q (q (w 0xd2c4d54a458402 0x10ec25b49ab823e 0x1aa2523c47b0422 0x106c1e74a4991c6) (w 0x293620b81e29497 0xc2213ac26304e9 0x75a4bdc3e112f6 0xf1c0408a4f82a6)) (q (w 0x8f43f785bf1066 0x78a528c3ed076e 0x17bc2504a53820a 0x17be1a7811f074e) (w 0x29561a9808f10b5 0x12d252bc74707b9 0xedc4bd4a59891a 0x296e131897b87da))))) (q (q (q (q (w 0x278252ec3850609 0xedc3e24a5f9406 0xb4c1d247c587da 0xb4c09383a694c3) (w 0x2996047883694c7 0x7fc533c10503b9 0x9f613e82ec94d3 0x2472535c2f9079d)) (q (w 0xfb41e24a6d84c6 0x7ac3e44a6f876e 0x140014a718692 0x29d637b82a294e7) (w 0x59e1208167078d 0x2fa120c2030951 0x14ac24f482d905a 0x29e6004809e94ef))) (q (q (w 0x29ee04d834b0399 0x16ea53ec54102f5 0xfb411e83c7123a 0xbca53fc263076e) (w 0x98c11e83e11396 0x14fc0e349cb876e 0x2a0619783988a7f 0x25f2541c35312b9)) (q (w 0x5440ba4a858412 0x2a2637782a2950f 0x2892503c42d140d 0x10bc1274a2589c2) (w 0x2a2e1fd8886849f 0x20fa546c4d312dd 0x124449c483f87da 0x1ce20380729273)))) (q (q (q (w 0x27220efc1fd03bd 0x7c42f749c983d2 0x22de23e88b68bdf 0xe321c7c2c3071d) (w 0xb0c4e6438d8586 0x268e16189a2939b 0x6d2547c47d14b9 0x11fc53f41b58586)) (q (w 0x114e22e84529523 0x24d222ec8ff141d 0x123424e85ed0b36 0x10bc0d24a0f8692) (w 0x253e0f5894e834b 0x21fa541c08f1505 0xf1a549c34b0136 0x16642e282f30bce))) (q (q (w 0x16de1f985b68bcf 0x4aa54ac14d0005 0x109c48c412b8a6e 0x5542774537885e) (w 0x13944c1491982be 0x2a6620389b4952f 0xa54dc0a31489 0x2a7e0538a9d82e2)) (q (w 0x73c0e389c514bd 0x27160f5813d0e9a 0x1274210833f0f3d 0x297e2468a031006) (w 0x1594550c1b313f9 0x1ad436c8615138a 0x2a82551c16103d6 0x11d40e387330ace)))))) (q (q (q (q (q (w 0x271a552c16103d6 0x13d452f85f90ab2 0x2a9e108821309e6 0x271a551caa51545) (w 0x26bc2b149c783d6 0x10a425349af922e 0x105620a81da954b 0xf42554c0dd03b9)) (q (w 0xc742454aab884e 0x12e40d084b4955b 0x2abe21285828973 0x2ac6211815d0f81) (w 0x249a559c57113c1 0x25417849278126 0x2ade04b8570956b 0x73c0e381b911ba))) (q (q (w 0x2ae60f482270446 0x7223cec29b0f39 0x2aee09e874d0fda 0x21aa1bbc29b06ed) (w 0x134438b486b806e 0x11b424d4abd8e5a 0x129c15d84a8957f 0x99a561c4c51583)) (q (w 0x45c3ec4ac5863e 0x1d040e74ac7811a 0x2b2e246856c9593 0xa3414383ff04d5) (w 0xeb61b383ac959b 0x13b2567c0950c7d 0xf12568c9210116 0x11f43454ad38b7e)))) (q (q (q (w 0x15462a880be95ab 0x127256bc1eb141d 0x17cc4144ad985d6 0x20a62aa87330e7e) (w 0x2b6e38e81610d21 0x7bc4cf874f0f99 0x7bc1a4879495bb 0x2b864da826695bf)) (q (w 0x236a571c31701a5 0xfa23fbc1610fee 0x652164c2cd0592 0x25a2572c1b302b6) (w 0x131c5114ae7853e 0x2bae0db879e95d3 0xb3424684c30ded 0x7ac40142cb8596))) (q (q (w 0x17062e0883e95db 0x37a577c4d70909 0x17c0ed81e3040a 0xa5c1e08435053a) (w 0x13c202fcae7053e 0x49c0e081c3001a 0x89c40e81cf0426 0x15ac2ac8a470442)) (q (w 0x1f042f685f90ef6 0xaf4343815b15da 0x7bc0d986b30c26 0x89c08f8650801b) (w 0x17e4319856b1536 0xa7c14b88031042 0x24f418242bd853a 0x1bdc15e800c886b))))) (q (q (q (q (w 0x226427084cb0dc6 0x1a7c0df81b303de 0x18402d82cb1046 0x14dc20082c90dd6) (w 0xa7c02f86e70afe 0x36336841b053a 0x288a02fc1451149 0x140406142bd89a6)) (q (w 0x1bba278c0390593 0x4dc116400d801a 0xa5c0f281f90ca2 0x75214bc29d053e) (w 0xa7610481d312ce 0x27a14fc0b11281 0x814255461382ce 0x56c0e7465186da))) (q (q (w 0x1ace12b80028d0f 0x6fa44cc8b9103d 0x1194030846109c6 0xb1c16686ef0802) (w 0x2542452c05b001a 0x24f616588b983de 0xb3426b81bf08cd 0x34030805b058e)) (q (w 0xedc49e44678dde 0x1b9c33686eb07de 0xe143c7493d914a 0xfec0df84649283) (w 0x16c16382cd127a 0x1bbc10c800d00c2 0x98c4c7830480b7 0x1b7c49ec38500c3)))) (q (q (q (w 0x16c23386f292cf 0xb2c4a8405b8432 0xedc33683eb052e 0x138c23083fb0dd6) (w 0xb1c006805b0d3e 0x229437386ef059a 0x22944b386e6852f 0x1bdc23d84070d8e)) (q (w 0x1bac14b86f315d2 0x1a7c271846107f6 0xb34163800d00b6 0x29a434f42978dde) (w 0x16ea14bc29700b6 0x11fc1db894313ea 0x1bca165c38504c6 0xaf437b82cb052e))) (q (q (w 0x19b41f588a50dce 0x101c36383fb0dd6 0xb3437784e308c2 0x16c34f82c7001a) (w 0x236436d42978dbe 0xedc1f58039152e 0x19b445286e702ba 0xa5c37186df04c6)) (q (w 0x101c36383fb0dd6 0x16c34f84e308c2 0x1bbc16682c7001a 0x18cc18e805e801b) (w 0x138c14b86e3001a 0x36377805b0d3e 0x79c2fd888d0441 0x17e106899880b7))))))) (q (q (q (q (q (q (w 0xa5e17687f10931 0x74c15ec0ad1529 0xb2e0a6816e858f 0xb2a166c3851355) (w 0x3940734467803e 0x39e55b81ce81cb 0x299a06fc0e101bd 0x4dc11445fb817a)) (q (w 0x7c3b882ca826f 0xd243e442cb83a6 0x19b60ff84a68c67 0x8f43ff469f89b6) (w 0xe8415383a48d8f 0x19741b9872a854f 0x23bc11346db8e02 0x6cc0f386df88e2))) (q (q (w 0x1c22371c15b024a 0x11f438346e782c2 0x602377c6e30dd7 0x25f229fc4710a7e) (w 0x1c242ac873b03ca 0x1b2c3ff88e70b32 0xc3c18c84d90df2 0x174c23e84710e0e)) (q (w 0x1c22379c6e30472 0x1be436588e7140e 0x174c383830f0632 0x1c2c371847d0de6) (w 0x1c3c23e847b11e2 0x218436546f388fa 0x1bde371847d0e0e 0x1fc623e847b0e15)))) (q (q (q (w 0x2bb4452c2391495 0x1ccc2cb85f305e6 0x11c404a873b0aae 0xb6c48a48d983d6) (w 0x118c2358329087e 0xfec0d685671256 0x106c20e842109c2 0x185435a853f0e66)) (q (w 0xfcc0e388290db2 0x7ac238816111ce 0x1fc437b80390de6 0x23661fb88d88653) (w 0x11f419487090df2 0x1c4a194c7f10de6 0xca437d88e711b2 0x1bdc37986e30fe2))) (q (q (w 0x1bbc18784888653 0x21d2194c3fb0652 0xca438546e3822e 0x11f4386847d08f6) (w 0x1bbe0a988c28653 0x5f2379c47d0d45 0x21d62aa86f789fa 0x11c42a9c553038d)) (q (w 0x28bc2f4870a91b3 0x1c34194847d08f6 0x11f4338432988fa 0xdbc54443298652) (w 0x8143cc48ef86be 0x259e3b186c69257 0x20ea00bc01704bd 0x259c39d4999812a))))) (q (q (q (q (w 0x3419982a292cf 0x21de43b872e9447 0x286432f81eb0c91 0x79c0fa86ac9497) (w 0x2b9e0fa872e956f 0x2ba639381eb0d51 0x4ba3a1c743038d 0x34031412f801a)) (q (w 0x1d7e006875e80c7 0xa8a403c00d100d 0x340ef42a3801a 0x2036006880c83bf) (w 0x30a006c00d0259 0x230c20d8abf0a52 0xdc61b88302825b 0x2afe387847f0e4d))) (q (q (w 0x1c72578c2e511e9 0x1c1a579c70908fe 0x2bde38a8af588fe 0x2be633b847f0ce1) (w 0x1b4217ec2fd079d 0x19da57dc3f307de 0x2bf657d866907da 0x1b2a57fc03910e1)) (q (w 0x196a580c6d108fe 0x30a581c65508fe 0x71c582c557105e 0x4b2584c471160f) (w 0x4b60928b0902a6 0x1aa2584c33b0605 0x1b8a585c6a308fe 0x129455f46e388e2)))) (q (q (q (w 0x2bcc0b083c50836 0xc6457b4b0d88de 0x1bfc23f86f8961f 0x56c0d9853e9623) (w 0x1ca423f87108a7f 0x26d426587049627 0x1cba58ac4070652 0x2c661948b1789ae)) (q (w 0x2c6258dc1e514cd 0x7d44564b198996 0x2c5404a8b190692 0x133438c4b1588da) (w 0x21243974b1d898a 0x138438d4849963a 0xca458a84cb163b 0xca40f58a30962b))) (q (q (w 0x2c8629180c2963f 0x1c8c0b08b23938a 0x188c2368125025a 0x11fc39486f50d86) (w 0x1c4458f8a310652 0x4b619486d70072 0x19f2573c49715cd 0x2c6458a8329025a)) (q (w 0xca458e412d8996 0x1c6a096c4cb025a 0x2c2258ac4e5099e 0xf9425e4b098472) (w 0x2c6609685e887cb 0x2c3258ec12d137d 0x165c39f82f10676 0x5840e585570aaa)))))) (q (q (q (q (q (w 0x2be4579809514e2 0xfac23883131622 0x2c740968487090a 0x11fc5744b0d9632) (w 0x7940f587990e1e 0x27245818b070432 0x2c04579803902c2 0x494096847115f2)) (q (w 0x2c1e5868b19163a 0x25443f87d50fed 0x1b2436786d10daa 0x14fa3eac4710cd2) (w 0x19ba29fc3eb0072 0x1f5429f867512ce 0x2a8c37e453f88e2 0x79c29f8a710cde))) (q (q (w 0x121458e8b0d160e 0xa8a29fcb19025a 0x2c3c58047d586c2 0x2a8e4c18af68fef) (w 0x2c74588896715e5 0x79c58c8aa30fee 0x4b424384710a7e 0x1fde05e8b1a8a7f)) (q (w 0x19f439188e70e09 0x288e2158a2292cf 0x14fc05e8a691615 0x20fc3e386c69547) (w 0x2a8e58c8aa28f8f 0x2c6455181f5157d 0x2c364b78174960f 0x1cfc4a1882515e5)))) (q (q (q (w 0x11bc23887590aaa 0x4b4583848507d6 0x2a8c55f853f1616 0x4b658c8af91632) (w 0x18a29fc9670dad 0x4b439649678892 0x28343924aa38652 0x2a8c096870d08fe)) (q (w 0x2c3e1338a00960f 0x244a58cc4c71025 0x106c4a549138852 0xfe440b87e902a6) (w 0x1c324a5c46d08e2 0x2c763928b1b88fe 0x162c479494b9296 0xcfc3cf853301fe))) (q (q (w 0x17cc24e8a03069a 0x1ccc0dc81b10446 0x71c36f85650b5e 0x252c38f87f5138a) (w 0x714236847104da 0x4b430f86bf0dda 0x2c3c36fc1eb024a 0x4b43558aa3163a)) (q (w 0x1c7c3fa8b2291e7 0x1b7c369803911e6 0x1aac38b872b024a 0x11b437686bf0c3e) (w 0x1b7e583812d038a 0x221a12ac2550605 0x1b7c33c488787fa 0x20bc4cc46df825a))))) (q (q (q (q (w 0x11c40f3873b0aae 0x4b435587170e02 0x17543b446df8dbe 0x2c1e264873711e7) (w 0x223c19d88f30949 0x2c1c38080950992 0x4b4355812d03ce 0x2012479c6df1546)) (q (w 0x2c7e39b8b0785ca 0x2012591c1e50951 0x111425d84610722 0x13241f583ef0e4a) (w 0x11141fe8460964b 0xf1420d8b1d164f 0x11bc16e8b25078b 0x155439f88e70da6))) (q (q (w 0x2c7c38080950396 0x1b7c55184c90e3e 0x4b433c88f30fea 0x2a220e5c471038a) (w 0x302479c36906b6 0x1ec258fc557105e 0x19741b3886d0026 0x94c4ad802b0dc6)) (q (w 0x2c72371c12d061a 0x1b8a4adc12d161e 0x1c0455e895b0806 0x1b7c1cd8aa30652) (w 0x1aac0e5872b03d6 0xe443a446e3825a 0x68c54481bf025e 0x2c9c451842f084e)))) (q (q (q (w 0x1b4a0d1cb1d05ba 0x197455e81a312c2 0x155c19d8353105e 0x1b8c04a873b111e) (w 0xe6c551832908e2 0x1cac0f586790dbe 0x68e09686ab0396 0x1ec418180130519)) (q (w 0x127c1e4833b0472 0xfbc3928b270836 0x19e4237846d07d6 0xb741e282dd061a) (w 0x5f2009c70108de 0x4c369803907e6 0xca438f8abd1546 0x1cfc27e86df0736))) (q (q (w 0x71c39985f30aaa 0x71433c81a30fea 0x72c39581eb08e2 0x1c92009c12d0d56) (w 0xf1433c83ef0f9e 0x4c47386d305ba 0x71c55e85550e7e 0x11c40d1871f0fea)) (q (w 0x2a8c19481c508de 0x7ac33c86df0736 0x4b435581cb0e56 0x68e41481c68027) (w 0x12a4560835f1511 0x72e0fa894a837f 0xca623f89e30e49 0xf161b784330949))))))))) (q (q (q (q (q (q (q (q (w 0xa8a36fc2590545 0xca2371c42b0baa 0x2a8c096870d025a 0x8140ee40138026) (w 0xca61b782a2825b 0x1d261b083751511 0x1ec635081eb0e05 0x223e321847d0c6d)) (q (w 0x11ec31e48a38026 0x1fc4589494b8c86 0x1c3c0f58a2e8fe3 0x23624adc87708fa) (w 0x113c1a4884b02a6 0xc5c56283e90df2 0x258623e83fb13b6 0xd244b086e711b1))) (q (q (w 0x1c3c33887070df2 0x1b9e23e83fb0f22 0x228a46cc5930bad 0x1b9e26b895b0dce) (w 0x12742fc85590eb1 0x1c6c39789618692 0x1e4437387050cfa 0x11c41fd895b1146)) (q (w 0x1b9e3f884d708da 0x1b9c24283fb0fe1 0x1bce37986ae8dcf 0x1c3a2e6c4e10b99) (w 0x1384373495b88fa 0x1b9c451831d090e 0x11bc1f987e68dcf 0x276e478872c9147)))) (q (q (q (w 0x10403146e78dce 0x2a8e05c8062945f 0x1b9a589c4cb137d 0x3741734b2593ce) (w 0x11bc23887f8964f 0xf9626283e48ff3 0x18f2592c3fb1649 0x1fe2594c63708fe)) (q (w 0x2bcc0b0823d03ce 0x2c441f58b010802 0x25dc3a58485063e 0x4c5948af9098a) (w 0x1ccc1a488b08ff3 0x5843a581c71622 0x7ac5898af30996 0x2bdc59487f9157e))) (q (q (w 0x11b42388af91616 0x1fe63738b250026 0x4c59285851651 0x1fe637387f9099a) (w 0x7ac236847112c1 0xea2458c6ab0e56 0x7ac0e387330be6 0x1c7c3fa84c70e56)) (q (w 0xea60e2846d08e2 0x1b9c39581cb161d 0xea426387f9163a 0x72e3fc86e70d56) (w 0x72c38084c71161 0x2af43fc86e70cf2 0x1f3c3fc86e7095e 0x72e3fc86e7163a))))) (q (q (q (q (w 0x288203dc07b08c5 0x109c54443a988da 0x256c3974463885e 0x1b9e375871a88e3) (w 0x2ca2375c4e30395 0x8c2009c0130bd2 0x6ac031814108a6 0x1fc424284bd0172)) (q (w 0x72c37585e90026 0x50409880628027 0x1bae432849a8283 0x72a3fcc01311e1) (w 0x4c3fc872d13c6 0xf5a009c013163a 0x26c4d541cb8d66 0x4c56a869687af))) (q (q (w 0x1b5c23e86ca8ff3 0x1c1423e86f890cb 0x1d44258878e9163 0x23c6092846d0692) (w 0x73a4adc3fb0911 0x1d8c0e7496183d2 0x23741c488888ec7 0x27427684ef0a2a)) (q (w 0x71c0e7807d0382 0x17e42ac85ed0ef6 0x12340f58349093a 0x26c24688ac89db) (w 0x237e0d988de9443 0x68a55fc0310ae1 0x7ac45c842308ee 0x2bce17b80f895ab)))) (q (q (q (w 0x9420d80450f81 0x2b52012c25b07aa 0x2bca57bc15b07e6 0x2bdc38f80250036) (w 0x33c0f581b302b6 0x12340b88003019a 0x283c3d987010da6 0x242a00dc70d03d6)) (q (w 0x9603e81c1013a 0x158c3ac81cf0442 0x1f60ad81b30a9e 0x16942cd856b13ae) (w 0x1bb4067c1b3060e 0x1c341c2861f0d7e 0x242e33c81e70e02 0x1a4c38b86ab0e5a))) (q (q (w 0x2bce58384ac93af 0x1cac4eb8af986e6 0x19e439687170036 0x6e06486930d56) (w 0x275e34983d70e01 0x2372580c48d1435 0xe943fe857105a6 0x1dec09e85b50eb2)) (q (w 0x158c2b28569012e 0x6cc0ad82270fb2 0x1afc376811f03d2 0xc5436983850c3e) (w 0x6c04bc65d13ae 0xe1434986ab0cf2 0x6e38b872d0e1a 0x17cc52c89ff0879)))))) (q (q (q (q (q (w 0x20742a787330ef6 0x13e427a85db0ae2 0x267c1138213024e 0x13e60ad81b31252) (w 0x1d343ac89ff1565 0x1427c8565027a 0x5c43958003091a 0x1afc37683d9040a)) (q (w 0xe1434981e50c3e 0xe1400d80970e1a 0x1aac39686790e1a 0x13b200dc6930e2e) (w 0x24a4531844f0dde 0x1e5c2b585b507d2 0x1c242fc85f707ee 0x1be41a489dd093a))) (q (q (w 0x185c36e86b70d96 0x8c0b64097891a 0xfa422788c3079e 0xfdc3cb817109f3) (w 0x1b2457b86fd0bb7 0xc7c2468097141e 0x4b2377c317158a 0x2ace38789d7964e)) (q (w 0x1c0a583c5030ac5 0x1b0431086f1019e 0x2acc4eb8b0f870a 0x1bbe0f383170dde) (w 0x19bc4eb8ad70cf5 0x1bbe18b86ef0ce2 0x180c39e85a31351 0x238452c49a98bfe)))) (q (q (q (w 0x1ab41a483fb1352 0x1a8434d83850bd6 0x2b1418f86ef0d46 0x17ac34a46ef862e) (w 0x2b2c10d8a3691c3 0x238450783491352 0x1a2c3418689070a 0xc5c18f86ef0cfe)) (q (w 0x1c4c27c87968ddf 0xfec339868d15ee 0x12e40a484b489f3 0x12340b884f88293) (w 0x1b3435289d70e32 0xc5c562831f0dde 0x27742ed872289f3 0x1c142f5872f10ee))) (q (q (w 0x1a5c38d867d0dae 0xc5c562831f09f2 0x19c4507866e89f3 0x1bbe1c283d68bb7) (w 0x2386338866f0c8a 0x26a636586ef0c99 0x1c3c38186ef0cbd 0x2c024ebc3170bd6)) (q (w 0x283c3298ab3823e 0x275c0f58097070a 0xc5c562831f11c2 0x58411e89b8812f) (w 0x1c642468a4091c3 0x2384389879709ae 0x1bec32b81e90136 0xc7c04b86730d9a))))) (q (q (q (q (w 0x12743974097862e 0x1fbc3cb85f309ae 0x238417884750e46 0x7a404d834b1526) (w 0x19f436b87050cc2 0xc5c18f80970e36 0x292c50786ac812f 0x1a8c35286a10bd6)) (q (w 0x13e418b80970d5e 0x26e61a58a36812f 0x191c1c289d7823e 0x19fc34b868b0d12) (w 0xc5c27c80970d1a 0x283c36a401b8036 0x13e629583ca812f 0x1c24295c48d128d))) (q (q (w 0x1dbc4614a378e1e 0x12140b883e9089e 0x29c001476f87f6 0x8f424a83a09497) (w 0x1b54390811f0696 0x12561c28a0f0cbe 0x79424a8a370d95 0x125618f8a4b03aa)) (q (w 0x28de1a781f10f1d 0xe14588c11f091a 0x1be43298703163b 0x17ac18b876f092a) (w 0x250a24acac502e2 0xbb423985950e7e 0x1c8c1f9823d128e 0x1cbc1a581f10ede)))) (q (q (q (w 0x19f436b87050cc2 0xc5c562831f092a 0x113c1f444958bd6 0x8e411e8713079e) (w 0x12742f987ef05da 0x1c64246835303e2 0x1c6c36686fb0cae 0xc5c562831f092a)) (q (w 0x12561fd84850bd6 0x7943b7c0c903a9 0x1a843568a0f164b 0x125435786a30d4a) (w 0x125618b8a9b0bd6 0x752190c2e90641 0x2ca60518b2783ca 0x251a595ca9b0035))) (q (q (w 0x1d6a596c48d03e2 0x80c3958a2b9456 0x2ac0ea870d070a 0x47c39683210e02) (w 0x1c5c3558b2b0cba 0x26e2597c01b092a 0x2cbc3d687b3070a 0x1cb4595865d023e)) (q (w 0x6c24a87170d56 0x974011884a8037 0x164224aca07085a 0xeec45f49b9847a) (w 0xf1c4dc88350772 0x198c0f5867a917f 0x79c0f786949657 0x1cf40b088be965f))))))) (q (q (q (q (q (q (w 0x125245fc23d0b7a 0x39c0e34b31856a 0xa4184861681cf 0x99616082649667) (w 0x5e24bac21312e9 0x70c45e4b358076 0x27fc0e78b378382 0x39a59cc15b0eb2)) (q (w 0x46c27a4b3b9232 0x6e446e410d821a 0x21ee1a5887a967b 0x1c3a08ec11d14c1) (w 0x176c33d4a61870a 0x80c52581d4967f 0x2d0e0d982209683 0x1df25a2c1b3044d))) (q (q (w 0x47c51b4b478192 0x2d260648782946f 0x3d25a1c1e71685 0x22fc32c4b4b86c2) (w 0x182432786530c9a 0xf42325c6470c96 0x2b925a6c42d0806 0x7a45a24ae583ce)) (q (w 0x2d3e3458655023e 0x19325a8c0290615 0x19325a9c65b04c6 0x2d561c2865b13ee) (w 0x4aa5abc37514e9 0x10b4256406b80d6 0x8d452e86b696b3 0x1b541318a8e96b7)))) (q (q (q (w 0x86c1d04a8f8e1e 0x6e4095421b9112 0x4a25aec2210446 0xe841cf88f900de) (w 0x69c543406f8972 0x1d6225cc1db0253 0x15943bd813d0ffa 0x23e610284b88ffb)) (q (w 0x6cc11087fd0ac5 0xe142ce83068ffb 0x2d7e00d88f8950f 0x2d8638683170df1) (w 0xe8419083850f59 0xd2c04d885d0b5e 0x2d3a190c65d023e 0xd2c04d885d0aca))) (q (q (w 0x26fc3254b4f8caa 0x98c52e84d70b3a 0xe141eb865b07e2 0xc7c4d48b4f05d2) (w 0xc5c32943218642 0x10d4113464b8cba 0xe140f4811f0366 0x1b4c386843584c6)) (q (w 0x1b224d4c7b30e4a 0xc5c5b086ff086a 0xc843d9864b1352 0xf1a190c01b16be) (w 0x16f41db823d1136 0x12142ce867507d6 0x98c26b8305137e 0x19c4334866f070a))))) (q (q (q (q (w 0x19e433b831f062e 0xf82190c01b0642 0x2a4c42e84770b92 0x19840f4834b0136) (w 0x1ca41f8826311f2 0x1c4436b87050cfa 0xc84396831f062e 0x2b4443143218036)) (q (w 0x13b428a815502be 0x16d4523897514c6 0x17dc3bd856b0fde 0x10d62f685f90be6) (w 0xd243d685d70da6 0x1cac0f5848d141e 0x1afc30f87250cf2 0x10d42eb44ed8dda))) (q (q (w 0x1c2c0f5848d0692 0x1b7435b86cb0e1e 0x283c58744358c2e 0xc7c21a82e9165e) (w 0x1c9c5748a0e91f3 0x13b647c84ec9353 0x13b447ccb2b167d 0x1f0c0bd44ed85d2)) (q (w 0x56c531c30b0f87 0xe1433c83f10366 0x2a4e392870d04c6 0x1d640c08abf13c1) (w 0x16742ac85410e9a 0x6cc182815b0b4a 0x2afe1c2848d03d6 0x2a4e3d98a930da5)))) (q (q (q (w 0x16d43cf82d1073d 0x27442fb8115024e 0x12341c285d70f1e 0x2afe21c8abe95a3) (w 0x1b2413183f1131a 0x1c0c36c86150d6a 0xc5c5b0866f0dfe 0x13b627687b31526)) (q (w 0x6cc0ad87c30611 0x98c1f8867d0f87 0x1ca418f87110dae 0xc84276872d0cfa) (w 0x263c34743218036 0x283c1a4821a89db 0x13b44df84d70d2a 0x166c3b585ad0c02))) (q (q (w 0x1a241c28263060a 0xc7c18b868b0d06 0xc8434986970d22 0x10a43ea421b8036) (w 0x19ca549cac10643 0xfc438382630f86 0x19cc38a831f0d9a 0xd4c51047c38e2e)) (q (w 0x86c3e1868c9443 0x2864037421b8036 0x28cc2468a0f0692 0x180435389bf09ae) (w 0x166c3b588bf0b5a 0x98c1f883050b3a 0x1a8c34d86a1070a 0x1a94354831f062e)))))) (q (q (q (q (q (w 0x1a6430786af0cca 0x86c33f86ab0d3a 0x2d1c10dc01b017a 0x7c4594865c8d33) (w 0x1f0e386872b141e 0x1d6a45fc21b0d32 0x192c587c11f0b3e 0x2ac13181d50402)) (q (w 0x1cac3d987010da6 0x2d1c38683850e4a 0x192e10d801b117e 0xf7a3c1c0a30f05) (w 0xe9c0da83bd0872 0x1e0c32a811f0eb6 0x171c3bd85b5148e 0x251c2f685f70e12))) (q (q (w 0xd241f881e50bae 0x1c2c365876f091a 0xc7c38786170d6e 0x1ef452e4783968e) (w 0x197c131811f0696 0x2c9450787270daa 0x2d1c3c183851536 0x2c3c3294783863e)) (q (w 0x98c10187031536 0x1dbc36486ff070a 0xc7c18b878316c2 0x192e10d801b0c96) (w 0xe144d580810ef9 0x86c02f86450ce2 0x2a6c32247838c96 0x1e0c33d85db03e2)))) (q (q (q (w 0x176e325821b05d2 0x80433d8ab30c89 0x7541c281e50406 0x176c33780ab0ce2) (w 0x1c5c2edc64b0436 0x8f44c483c68c97 0x24742f64783876e 0x1f343b887128f7b)) (q (w 0x98c184859d0e9a 0x1c54383831f0d9a 0x192c3b781e50036 0x176c34c87190436) (w 0x28c5208656917f 0x123445f81d70102 0x1dbc34c81e50e32 0x176c32583170df6))) (q (q (w 0x39403745db8436 0x12341a48a0f0742 0x263c35389bf1466 0x1dac39e85ad0c02) (w 0x98c182859d0b36 0x1a8c34d86a1070a 0x1aa4355831f062e 0x176c34e860f0d4a)) (q (w 0x1cb4072c01b017a 0x1e0c3b887228bb7 0x1ca41f881d702a6 0x1cbc1a480c90cfa) (w 0xc5c36b8705168e 0x39438d85db063e 0x9e200dc01b0436 0x10e44a640e584c6))))) (q (q (q (q (w 0xa9c108879f0926 0x88c4ba8341023a 0x16942cd856b0b5a 0x98c185811f070a) (w 0xe14131876d070a 0x166c4448a8e823b 0x283c395421b8ef6 0x2d121a0c05f1652)) (q (w 0xe0c482449383ce 0x192e20187be8bb7 0x7040e1802714f1 0x56c3ac8181039e) (w 0x81457c46998366 0x1c7c3fa87de8edb 0xcec181823904a6 0x1bb408e83a10da6))) (q (q (w 0x47c1c2861f0d7e 0xb943b488928f7f 0x1efc380476984a6 0x1da438f47bf8e1a) (w 0x1efc1f883ef0da6 0x100c3f447698e02 0x1e7c09384928f7f 0x24a42eb834d067e)) (q (w 0x228434c47df92ea 0x166c2ac85411143 0x10e43ef85ed0bf2 0x187c35f86ed14b2) (w 0x22fe34983850cf2 0x241612989f70da5 0x1fd41db83ef078d 0xc0c11c89050e3e)))) (q (q (q (w 0x1d342d185d70676 0xe142ff86030b7a 0x4f429e88a0920b 0x158c2b285670b36) (w 0x1a4c33c86bf117e 0x237a450c38514b2 0x1a4a45fc6930102 0x1c32485c90b0efa)) (q (w 0x25d6380872b15ae 0x25d434987c30e01 0x79c34347c39216 0x2626499868a9217) (w 0x1bb434981e7019d 0xe1433c861f0d7e 0x26ac32e40cf8e02 0xe14067805f1357))) (q (q (w 0x1f0c040870d0e02 0xe1405189aa80bf 0x1c044ba870d0d26 0x17e3e1808100be) (w 0x15a42de85b50ed1 0x79c08f84930aca 0x1df43b686930cba 0x6c33c805f05d2)) (q (w 0x2f448288a0819f 0x1a4c0f5867905d2 0x1fd23b4c70d01c2 0x156455c81530c96) (w 0x21e436985f90ad6 0x1da432e811f023a 0x1afc376869303d6 0x1da638686790c3e)))))))) (q (q (q (q (q (q (q (w 0x1db61a7848d1281 0x1f0e12984030509 0x22861db83ef1285 0x79432e811f0ed9) (w 0x1cac3b481d51536 0x17c00d870d019e 0x47c0f488be819f 0x29433c86930cba)) (q (w 0x1aac02f80cf0156 0x33e1a78aba80bf 0x4341118b3d044d 0x70c505410d9252) (w 0x7a408687699676 0x17e02f87168edb 0x1b7430b86b70ed9 0x24161008644917f))) (q (q (w 0x4f446e85710eb1 0x2d0c2498a87024e 0x1c3430f86bf0dda 0xe1400281e7160e) (w 0x17c3928a9d0e1a 0x2d0a093c6790d26 0x25060f3815b0fae 0x1db62b585590ed9)) (q (w 0x7844bac33905cd 0x2d0410181d3029e 0xd061a0870c83c3 0x1c041a089d70cb9) (w 0x209a1a0c70d070a 0x8c181879d031a 0x2a6c0b981710006 0x2ac0ea820303ae)))) (q (q (q (w 0x6c39281270682 0xa8a02fc6ab00be 0x93c213812785ca 0x17c38b43418fd2) (w 0x15ac45f865480bf 0x135c243479d8ab2 0x2a42413c01b00be 0x1c8436a88bf82c2)) (q (w 0x10d621a89a915ae 0x1c0c4d4c48d15ed 0x100421a86fd0d92 0x26ae49e868a886b) (w 0x10d4348868f0d06 0x101c02f88270802 0x6c02f848900be 0x17c4ad882711f2))) (q (q (w 0x135c3a544358036 0x1b2a47cc05f086a 0x275e38787091352 0x1b3c4c68263157d) (w 0x1c74372861b0d76 0x184c36a4a0b8e42 0x7040e186c10c42 0x1d640e78a1108ee)) (q (w 0x14ec09e85bd0e9a 0x58405e81b302f6 0xba40708a0b165e 0x12e2309c79107d6) (w 0x184e4eb8613041e 0x1a3c1db848d1171 0xfac30986910d2a 0x59c2b846138f22))))) (q (q (q (q (w 0xc142ce85bd0a2e 0x2b4419f834d0b06 0x263413184390876 0x19a42468385076e) (w 0x2cac33886770cea 0x199c30586630cf6 0x100454c86130cd6 0x1e441f588f907f6)) (q (w 0x28ca0b3c05f086a 0x17c00d8487092e 0x7cc324443582ce 0x184e17288ea8a2f) (w 0x1ba475ca33090d 0x166c3b585ad0c02 0xe145078a19060e 0x183c34e80bd0d46))) (q (q (w 0x1a841a4848d0cfe 0x1be0b384350d5a 0xedc3568ab712a1 0xfec20086a90d4e) (w 0x1234037879107d6 0x199433f84350d5a 0x782037c05f02ce 0x10d603781678efe)) (q (w 0x1be43848b2d0ca9 0x2d5247cc70f0d96 0x19643268b53131e 0x29442d849d78cb6) (w 0x1c8436a834b0f0e 0x275c58887030e4e 0x23e654d88f9070a 0x123443481531521)))) (q (q (q (w 0x1aa4353869b0d46 0x121c47c8a330d42 0x23e61db895090d3 0x1c3c338870b0e12) (w 0x1c744fb86ce93af 0x1c3c24689d69417 0x1c8403086d493af 0x1d6a50cc3850e4e)) (q (w 0x282c08f859b0b5a 0x23e432d475b8cb2 0x12343ad8a370c8a 0x275c1c28a9b1432) (w 0xfac05581d503ca 0x123447c475b8912 0x199451986a90d4e 0x2ac0ea81e50eb6))) (q (q (w 0x256c200840710d2 0x122424383eb086a 0x1be02f801b00de 0x10d623a84730e85) (w 0x4aa3a1c16115a9 0x8442b5822700d2 0x1f0456e85f90426 0x12340d98a3b0846)) (q (w 0x1d6e1db88b88257 0xfac38a84010e26 0x1c64246848912b6 0x1bc33986a5104e) (w 0x1cb402fc01b00be 0x1f060b281ce80df 0x1c8c413c4010911 0x1ca41318309131e)))))) (q (q (q (q (q (w 0x17c00d806f0e22 0x21a420386d690d3 0x17c00d806f0912 0x6e00d806f12b6) (w 0x129a02fc1e70ff9 0x54c1e3406f879a 0x1ff606e8b4a879b 0x1b4a434c1b3133d)) (q (w 0x23e639288b987e2 0x22360f3888d1685 0x24b2505c56b10d1 0x97a50cc2ad0656) (w 0x1d4c2eb425f803a 0x7b4110475383e2 0xd7c1944a478366 0x294626b897c8653))) (q (q (w 0x129c1b0842911a1 0x296626b813b0952 0x245252ec3ff1079 0x2b0425383610852) (w 0x135c3cd4a798952 0x129c1b08912950f 0x145e1b08516951f 0xa8a559c1e70eb1)) (q (w 0x8143fe4ab98852 0x2afe04582f28ffb 0x21fa4b5c09d12d5 0x1f744b54ad58116) (w 0x3aa122c09d048a 0x146429780d9031e 0xe9c22e807101ce 0x125c51e8aa480e3)))) (q (q (q (w 0x36456087d481b3 0x2ae206cc2050952 0x25cc55f40e78862 0x1dc440b40eb8116) (w 0x7460b581d088bb 0x7c459380a30cc1 0x14be28089988a33 0x254297859905e1)) (q (w 0x6c31f87170e02 0x1f563fa86788a5f 0x20ea3eec1c315a9 0x20bc41d48178a46) (w 0x1c5c04a81cf0aae 0x8145ac81e70faa 0x14bc19d834b0cba 0x6c31f87170e02))) (q (q (w 0x29c4395452f838a 0x14bc00d87170c7e 0xc84253452f8e02 0x4ee26b813b0952) (w 0x1894190c6ef0c6d 0x81400d852f0276 0x4ee00d83210c4a 0x88c2b385251075)) (q (w 0x25a2190c125012a 0x217419d84ad082a 0x12b609d81db012a 0x205a1bcc33306f1) (w 0x12b609d8095095a 0xd2c26b88130ac1 0x4f442e881f0676 0x7941028817012a))))) (q (q (q (q (w 0x14bc09d8095095a 0x125c51e80d88277 0x12a4560837881b3 0x14bc24b8a3d01b2) (w 0x1f5c10f40d98276 0x281a1bcc1b302b6 0x73a256c8131662 0x19cc0ad85518aa2)) (q (w 0x79404a8205119a 0x6c09d80d90c72 0x49446f866e81b3 0x19ba09dc1e9011a) (w 0x81453c456182b6 0x1bbc09d86528ddf 0x36431a8a350df6 0x4ee297801b092e))) (q (q (w 0x18e43208ad70c6d 0xe1446547d78036 0x1f5c53880950e1e 0xd0c48748178276) (w 0x232e09e8abb0392 0x14ca487c02d0189 0x1454156840b0686 0x13cc57685d70222)) (q (w 0x17cc25b82231252 0x153c399877b0ace 0x1d4a4b5c1eb091a 0x2544a0475386a6) (w 0xbca4ccc67312e7 0x1c4c2008a0792aa 0x84c04a89251406 0x106c2ab85970422)))) (q (q (q (w 0x175c1a18aed055a 0x24960f587330be6 0x159c49284f30ce5 0x24960f5881f0e66) (w 0x249251acabb0a45 0x205c38c89991122 0x14be09d852f0fae 0x13dc2b880831325)) (q (w 0x160c4e3815902c6 0x175c20582ad0b0e 0x4f43a684b715da 0x158c2b283830ef6) (w 0x1ad430a8917135e 0x27821c1c48d0db2 0x15943a684f793fe 0x12344e388dd09e6))) (q (q (w 0x2fc04889ba8faf 0x2bb43ef88dd081a 0x20bc2b385f313b2 0x1f5c2a785570e66) (w 0x49436c86b50c2a 0x2baa206c703091a 0x1034337481793fe 0x1bec3d887030706)) (q (w 0x4ec29785610c6a 0x29cc2b8413b8036 0x10362b686a28707 0x12a425385171225) (w 0x56c332451783ca 0x158643e881e8a5f 0x103a2b6c13b0d55 0x8142b68a33151e))))))) (q (q (q (q (q (q (w 0x15822b6c4970276 0xd2c3558a330a2e 0x192228bc497012a 0x1a8431585170ada) (w 0x14bc09d801b0d4a 0x123420645178276 0x2541a4885d0bfe 0x14be4a686a2881b)) (q (w 0x48c307869d0a3d 0x18ac04a885d0a46 0x147e0d0852e8247 0x1d61c480fb00e9) (w 0x21742ff851f0245 0x103403a862b012a 0xd2442e85af091a 0x18ac04a86a50d5a))) (q (q (w 0x1a8428b86650036 0xb2c3be40758276 0xdc0c041238406 0xb2e09186288277) (w 0x1a2a1c4c01b00ea 0x6c533440d870a 0x14942b38b448a2f 0x23c166868a8a3f)) (q (w 0x145c166c2050c8e 0xe261c480750d1a 0x2fa28bc1b30b6d 0x1c3c6452f811e) (w 0x15b607080b48ac3 0xe2410187a50711 0x183e0c181948713 0x1d4624681ef0ea1)))) (q (q (q (w 0x18da14bc23d052d 0x1034145478d941e 0x166c4c4440d8d2a 0x6c314840d0b5a) (w 0xb1e16381d4881b 0x7bc3c647b18402 0x1e361c4801b0c82 0x1e32448c093121d)) (q (w 0x12bc10c82e90ea2 0x2c9c040883a8ea3 0x16bc280874d0bae 0x65a487c3490b72) (w 0x6d42b0841f030a 0x24c4f7803d05a2 0x142441d80c3011e 0x24840d988dd0a2a))) (q (q (w 0x15343f789fd1206 0x17e42f9856b0a02 0x84424681ef093a 0x4941d388ff0426) (w 0x13ca049c28b0692 0x19c40f7849d0e9e 0x243c14583850126 0x123403a8389081a)) (q (w 0x86417487510692 0x864174878d095e 0x29841d04093895e 0xd2c41d8959024a) (w 0x19043d8865f011e 0xe2420680930036 0x12bc10c82e900ea 0x2040f288ac8127))))) (q (q (q (q (w 0xd2424681d703a6 0x30a0c2c09302a6 0x15ac28089fd02ee 0x4941a485d70bf2) (w 0x24c3318497165e 0xba403a81850c52 0x5de10c84af0036 0x159c076818f044d)) (q (w 0x20ec29185250a62 0x1904466865f0696 0x2040f282030402 0x3b60a981d703a6) (w 0x3b20c2c5b511fd 0x24c25782190036 0x294434740ed82ee 0x18a433182cd02ba))) (q (q (w 0x5dc34a801b0126 0x12bc10c82e900ea 0x1d4076869301da 0x24e10c84af05d2) (w 0x3b60d983531261 0x7941008657119a 0xe2438c848d0f4a 0x24c346801b0c72)) (q (w 0x12bc10c82e900ea 0x63e0b483d082ef 0x19ca0cbc1210a29 0x19020bbc09302ee) (w 0xfbc46741b58246 0xc6c14242cd876e 0x13842c2438985ba 0xa8615088a8881b)))) (q (q (q (w 0x18ea298c3ed1395 0x26fc317863714b6 0x17a23a7c4e110c2 0x1d3c0bb475189c2) (w 0x1e2c3ba877c8f1b 0x1e3431e864102e2 0x1e361a1849c8eeb 0x19e23b0c1f10ec1)) (q (w 0xd6c402483b87e2 0x80c454c4a9094e 0x2a7c0eb48cf89ba 0xd4c2c98760921f) (w 0x108c0ae84f88b27 0x13642c244f99476 0x243e3b8890e9227 0x108c2f985bf107d))) (q (q (w 0x1d3c31e49259476 0x5bc00a80d28e9f 0x560b981710ebe 0x12343b685f90ec1) (w 0x24c6100878082df 0x2fa3a9c1170ea5 0x3f45ae45298a52 0x232a4acc9290446)) (q (w 0x89c3ec856502be 0x1fc39d48cb83d6 0x17e4196855901ae 0xd0c296849d0bda) (w 0x232c09089b70a2a 0x2540b781eb091a 0x207a03fc2130422 0x1564279873b121a)))))) (q (q (q (q (q (w 0x2aec2fc856501af 0x2540f5848d093a 0x149448489c0865b 0x159c0af8155027a) (w 0x7ac11387d90aca 0x14561098211012a 0x11e42b8802d0181 0x73c2ab8559105e)) (q (w 0xb604a81eb091a 0x5542b889851381 0xef401680c182be 0x145409088dd136e) (w 0x84c10881eb091a 0xb6196834306a2 0x165c17988910491 0x73c4748557105e))) (q (q (w 0x15bc1de80c1012a 0x6e410e88dd136e 0xcb41a88343005a 0x7ac24682110426) (w 0x442b8402d9282 0x13cc01985dc8023 0x226439d40c18242 0x15ac4ac888888f3)) (q (w 0x14562f685f90ef6 0x147e08b851f1275 0x281a06bc56b01ad 0x16642fc88030836) (w 0x177629e817e8a5b 0x1d3a3ecc1111235 0x1d440bb84e10b0a 0x1384242474f82ee)))) (q (q (q (w 0x232e200889982ee 0x45c04785290ec1 0x19345a9897a91d3 0x196432a890d8cb6) (w 0x123447484b90402 0x15cc259899491d3 0x98c276827913ee 0x1a3c11e83ef076e)) (q (w 0x1a4434180390d16 0x243432c48e991d2 0x754040893e921b 0x246e01c823d0402) (w 0x123448d875b0da1 0x5dc270848507d6 0x6cc3a288689237 0x24323a2c6cf0072))) (q (q (w 0xaf44f9491b9236 0x246c32a89d7164e 0x138424283eb0e8a 0xc2215ec75302ee) (w 0x1a44345826309da 0x1d3c47482bd0d06 0x255c20d8802857b 0x234a3a2c57d0bf2)) (q (w 0x13844df47538366 0xaf646582bc91d3 0x5dc15e826b00e5 0x226215ec74f017a) (w 0x19d215ec2bd07f6 0x121433b8401124a 0x5dc33484e10ea2 0xc6413480729133))))) (q (q (q (q (w 0xaf4206889900e7 0x4ec03e426982ee 0x25942d2859b0a82 0x181c1f881b302b6) (w 0x1f631e86310c5a 0x250444689ff166d 0x7ac03e413b83d6 0x13842c286370bd2)) (q (w 0xb0c45b407d82ee 0x18ba15ec2c1058a 0x5dc270807d0b0a 0x186c016407d84d2) (w 0x1d1244cc0950e3a 0xe430b88e50a02 0x239c04a81eb005a 0x229440147458802))) (q (q (w 0x35c2cc85f90ffe 0x25040f5861d0802 0x239c04a88990e8a 0xaf615e86dc8e8b) (w 0xe435e83f110bd 0x123415e874490bf 0x1f623a2c1c510be 0x35c111892908f2)) (q (w 0x23ea23cc56b0ab2 0x844109841d1212 0x25ac414882f0b2e 0x58457e881f0aae) (w 0x1f241a18351012a 0x254016485f83d6 0x217c35886110d8a 0x1b1435886110da2)))) (q (q (q (w 0x2c7c40f402d8e8a 0x226c01c80950e8b 0x5dc270879703d6 0xd444f6485f805a) (w 0x84c19684f31406 0x25ac2b385f30422 0x7ac0b0881f0e66 0x1b3c23c852c865b)) (q (w 0x1b143588611065a 0x25401683fb10be 0x218413481eb00fa 0x1034313402d82ee) (w 0x28ea03ec02d02ee 0x8f43ff87ef0be6 0x1ef2196c6690cea 0xa6c0d2447984c6))) (q (w 0xf441e7802304ba 0xba423c88030836 0x10040f58669095e 0x5dc196867109c2) (w 0x4798cee 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(5,19647258416743739912560645),(6,106114550341789),(8,119988433544700833395154950),(9,974901),(10,69823878811471120883196052),(11,1026932878649893001),(13,1144037463540572278),(18,172877567025483330987928963999356713828358),(22,623997040118138678767822315561),(23,10330505473189352775685),(29,9740205143287027277828),(30,9740205152083120300036),(36,90673421238055629412868113),(42,14942214005766452543494),(45,38387453349228756594982953),(47,4685896368825488023593),(48,4353895527688719491145),(49,11678236816),(53,1947304454500553425822304320954374),(54,12101532526851584983057),(55,9445872504553489268901),(56,1186364371467711703749784198131622418233509423187204723018672468279302),(57,136904298799256),(58,76775054641742657115570229),(59,131403519107230),(60,1157540016085541020),(61,9445804952208547651729),(62,623997040118138678767822315544),(63,778601280548157315883334365713253220285665202062835785734),(67,63144577091456966753701091441725644806),(73,8264713367052251471937),(75,623982230776722281728435617852),(79,1703885825068828578298268649308164),(96,2398346968101550194705),(103,126035128817725671611801620),(104,140754468700365),(107,4828284213048905393473470935023895921004060678),(108,42208120870462020589724817653578080309),(111,119857371897885),(114,99135754595085519187116040),(115,16980484314),(117,3136252770294190981139),(118,309521885195082574409113010205),(130,1269912),(134,8032626523057476888865985815355398),(142,1416257950499659307329762481456078711219789830),(145,2072757),(147,15705219276),(148,1884331),(149,1416267478073605789964056640270166743207575558),(150,16979828890),(151,123706736386205),(155,869298093987963033),(157,4237311743859818016661750275615756147195453446),(158,3416373),(160,106114550341785),(164,63473212966842433501781209536843579458),(171,1393944954803470532306562123364968728857985028),(179,16980025497),(183,21104029944759379108411043335368843270),(187,1008876143438897217),(194,235851754364960),(196,742854090758614941731433758732),(199,1062977070777671843),(203,970568567251504534098876243974),(209,309517654655852327595355291684),(210,77380624522850677146034381),(212,16040419490),(218,99516003876888),(223,9445872512800162226364),(229,8707908163812029923490),(230,27808430067874119698120724),(232,1031427680908771461),(236,125906699329684),(239,869290397003915408),(240,139102449475737),(269,8377259148538916701956332290031678),(288,140754468700341),(290,454910295165779973),(291,11953868503918762827780),(292,11953940561512800755716),(293,11953940565911115702276),(295,15369609417),(298,8117540287063193190533),(303,1026932878649893005),(306,30830265051100522454581254),(307,1638599),(308,623997040118138678767822315572),(309,1884359),(311,7140254967139149959708272107266117),(314,99135754595085519656919108),(318,31435465893739874790965256),(325,106390084249006641368277017),(330,9445777922363506688176),(331,37783433354955438108090441),(334,9335007370533055725720),(335,117110941851805),(336,129205234024604),(337,15705260236),(339,1585320401457225760),(341,841880227880157965791824838669),(345,8560284664479895593158),(347,8560320691077555454084),(350,8523825231),(355,12617949341),(356,238046415101960),(357,139098421887000),(358,1603340847884836905),(362,1513254010118275088),(363,1513262256791060496),(369,1008921229187940496),(378,1715922041267847188),(382,8707908163813372534997),(400,29319587364915352776908825),(404,139103926198485),(406,4624884604036301850394542639218713),(409,14832853180),(416,127558718496969),(418,1711436583984922653),(427,2150173130585465956269840052797468),(440,7969952819276252684436),(443,1135036313747824852),(444,19647332235247981525467156),(446,9298154428528259072029),(449,14647444413952458907654),(452,8560302670631598063769),(454,8032096675049588280127517135863814),(455,2576128491667288936085706539925510),(459,123160269373598),(460,139652943790238),(468,14020088511400132649020),(470,68010268680586249578479773),(482,1153060608197435597),(486,13134824931601100324932),(491,3579091735398232530973),(498,1148557009912406247),(518,16711950489),(519,140754468700317),(520,128452869835063674763231274),(522,15906726076),(538,37178453918299658996064292),(542,1648378493627318318),(550,1144045712696983726),(553,17114669233),(558,1040457422299799733),(561,136355348521178),(563,15302172821),(568,139654889177207),(572,338959456814929921224465342234562008514585),(585,1441187618443567136),(586,9335092958719265833160),(598,9445872503453977837768),(604,1884348),(628,14351864145614343290884),(629,14352044320389790793794),(630,849295782362848250364974121012),(631,14647012050793696116740),(632,1950098773577564185),(633,11806208974137992618001),(634,14610172612439680614406),(635,980563363679120078405179555900),(636,38388006927212794832494633),(637,765084727195193116863389728804),(638,3481897),(639,3514653),(640,3547417),(641,227057070751831),(644,3252489),(646,3219725),(648,3350797),(649,14351918195407746891782),(650,34803424006423023955006252082000552709739734302726),(651,10920927395334955802632),(652,76773467956003656060903485),(653,3481929),(654,959370086870974621),(655,25692367184212595436658713),(658,3449113),(660,209459112779796),(661,38388006913699798068043836),(662,1069650320089287017641808461844),(663,1261054627055640601),(664,35667112162822141646544916),(665,14499618272979467206722),(666,3547421),(667,1135037413594972284),(670,3449129),(671,76775202215699644770852889),(672,3547433),(674,3350827),(675,3416365),(677,3481901),(678,3547437),(680,2213847999418753818644),(681,38388006873147058308923428),(684,3547445),(687,38084041293688384998473734),(688,1582216129874555527191914881294342),(693,3547457),(694,954846693886558237),(695,3252549),(696,14647012061241271173124),(699,3449161),(700,3481959),(701,3514697),(703,1139541013557887076),(704,1860053724232958002),(705,14610298737421724516418),(706,140754200305817),(707,15053020595190753755202),(712,229254349103172),(713,4612235504315735220253),(715,3514709),(717,3383639),(719,1589835545956769862),(721,3514711),(723,14698422429),(724,84628386370172851560062996),(725,9408852908468805566609),(729,2892105),(730,3514721),(731,10920927395333814951944),(734,3416421),(735,3449189),(736,309521886043803961129003819081),(739,3383655),(741,14130737445697665949766),(742,136904701649112),(745,139104932913368),(746,140754602959067),(747,1711437685778513980),(749,12987079838376621940768),(750,1896072620949184520),(751,17114710111),(752,75264155698213596261810308),(753,1157564209166024768),(754,17181958239),(755,1069637020134280229660073304132),(756,17181909223),(757,16980582631),(759,4612172460518827106333),(760,99135643833548586854195208),(765,1540121),(766,15680200877151237996552),(775,11068816619139666149412),(777,1053959424484835392),(793,4612122914324513988633),(805,125908377215140),(808,1153060608667295901),(822,140754468831425),(835,1387141674136051732),(844,419277059592018821530222995809947072299032),(847,139104932954305),(857,125907571876002),(867,12544240880419003080729),(877,1117014211944939548),(879,1053968221517553861),(881,77380661434354872274919628),(883,139653010088032),(885,309521886043808464729033637924),(887,1153060607056126036),(889,139650862604352),(891,1914087018988863496),(920,12986944727088997072925),(921,3449141),(922,1153060608667033781),(923,1153060608667295957),(924,2150158270771006118228631549427716),(925,11363577188362316300313),(926,3416405),(927,3481957),(928,2924853),(929,37783433336941037786406953),(930,25691887514810288246521864),(931,2941285),(932,1139547060871864477),(933,140754200207513),(934,3416445),(935,9187050570736923582488),(936,16711999713),(937,1950115817618481160),(938,3121461),(939,1387164214594281522),(940,1387141674136125481),(941,37783433336942139714052137),(942,129757943210021),(943,123706736386201),(944,14020088513048594620445),(945,1535760461839237140),(946,210471872083772564257502339092),(947,1873533183140954144),(948,983017480915942727563469889542),(949,3449175),(950,8782597818727640525625098340900870),(951,119309629563033),(952,15369412773),(953,12987079838376689066016),(954,5050768171547354420084240602898456),(955,16980025496),(956,16980025369),(957,3383679),(958,16980025492),(959,139102516584601),(960,15369470133),(961,31435871794173688314142756),(962,125908377051289),(963,12986944728738130567197),(964,139101174407316),(965,16980025508),(966,14020088513048997437500),(967,37783433305411993916112928),(968,136904768659609),(969,1445708813008764960),(970,37782916774043986845630496),(971,140754200355045),(972,1153060607123488925),(973,140754200338648),(974,130871975929439041580605481),(975,2150158270771006118235229424582662),(976,1351829),(977,12617949349),(978,1540277),(979,122610177507483),(980,3137889),(981,1153058409308528856),(982,119310501748822),(983,1157524068602740788),(984,1482909),(985,119310501748820),(986,2629941),(987,136904567357641),(988,2531629),(989,114852565098906732856778781),(991,129757741752521),(992,1387164214594281492),(993,8449581680390435315910),(994,13208400238163696214089),(995,32644797613784468392681497),(996,4612100396326377136153),(997,1873550777608962080),(998,1711437685778587708),(999,17181958375),(1000,140754468577477),(1001,140754468831325),(1002,136354744139813),(1003,230484564263708998058802554486211507618804247958855686),(1004,119686534126683053747281926),(1005,1153058409375408281),(1006,414377898989232147),(1007,34714232178724922940486641173030942197026805587974),(1008,9445746396615218036889),(1009,1153060607123529885),(1010,140754200232137),(1011,107598235323386772274618404),(1012,1062977070777934025),(1013,12617769117),(1014,1711436584052031539),(1015,3449173),(1016,17047535735),(1017,1157564206682996820),(1018,1117018063993380901),(1019,499737),(1020,17047126135),(1021,37178306330818128495681572),(1022,1139531112986681492),(1024,4612235504314728464413),(1025,1711437685778645052),(1026,139104865853658),(1027,12953460894),(1028,140754468700353),(1029,129208187396292),(1030,15503401104),(1031,129208187412678),(1032,9445872507302671352016),(1033,140754468774108),(1034,17181958379),(1035,4237311743859676034839742205316217551051800582),(1036,1153060607593291957),(1037,12953493668),(1038,1387177408264028196),(1039,11363577188362316185625),(1040,309521886043776919737882509337),(1041,16712007873),(1042,16711983297),(1043,16711983320),(1044,93394131737694472273100836),(1045,7708197100478522779962659396091940),(1046,176473763946516),(1047,3514649),(1048,30528955996465789566951449),(1049,12544240884268099248148),(1050,1531279404348022804),(1051,102762421346442267177754644),(1052,102762421346442267177951261),(1053,136346489118793),(1054,136904768561305),(1055,13134568225872584286281),(1056,2924841),(1057,30528070386099472774201369),(1058,76171514163677233965932569),(1059,2695489),(1060,1157562001888608352),(1061,129757876101284),(1062,10920940901734180749320),(1063,257511175429753319072771342344),(1064,139104932921537),(1065,140754200109209),(1066,117110606307485),(1067,117110606307481),(1068,18135842811238431282331656),(1069,37783433354950489835798548),(1070,229254349103124),(1072,16711950537),(1073,1531292599292960788),(1074,139651399475272),(1075,309517654655852345188011106340),(1076,1441220604597878825),(1077,99135754568056224639950865),(1078,8301994210404001357972),(1079,18135842874288826065518600),(1080,2398346971950310694920),(1081,16711876809),(1082,1391669462213885960),(1083,9372081002112122069045),(1084,14020097521897922068509),(1085,1531277205324603421),(1086,169880721203220),(1087,3394583748519790002196),(1088,2941225),(1089,1481749154899877958),(1090,292185284811039468245077246020),(1091,140203236335814),(1092,14093884498194169839678),(1093,12618104424505784590406),(1094,292768064196722729),(1095,139648178249752),(1096,10330559509787811454981),(1097,129757741654212),(1098,99516675235989),(1099,4612172457770383605820),(1101,15301255205),(1102,309517654655852345188011122724),(1103,3137865),(1104,1603350193733673001),(1105,107598788725701835930017828),(1106,127558717644869),(1107,1531279404817883209),(1108,1153060609472602300),(1109,1026904281481256984),(1110,4612235508165166727188),(1111,140754602926299),(1112,139652204781652),(1113,8302034753246343725209),(1114,13208945181965146710114),(1115,4686022494356213784646),(1116,1117002665797935145),(1117,140200685994144),(1118,144294679113628446740587288344055836196870),(1119,31133566489239492302905385),(1120,13134969046789176180772),(1121,1121526065091354788),(1122,125350097264677),(1123,1531277205324406809),(1124,2810137),(1126,1008892082800304153),(1127,139104865755317),(1128,1053962173263806516),(1129,1950115816477630472),(1130,262470492148165809933201719312),(1131,257522057164195006273020002312),(1132,4686035995258887110716),(1133,13134568225872584024105),(1134,119688341966159519812812806),(1135,2398346974699693801492),(1136,30528513220557678989090836),(1137,124830151204862004619362391),(1138,153933305774087),(1139,3726625148993387438105),(1140,16711983329),(1141,136903694188608),(1142,102767181178379783572267033),(1143,1139547060871864533),(1144,314474553301111532426422091801),(1145,1139547060871897309),(1146,128657491853352),(1147,1720444884832141391),(1148,1117019164847710249),(1150,10920940906132697063449),(1151,193520556695584),(1152,141304223744096),(1153,153933775577095),(1154,103915995856924),(1155,10920940906132227260441),(1157,1387144422915121172),(1158,69521647243944484401766428),(1159,127008962420889),(1160,1139541009933041716),(1161,139104932864153),(1162,1053962173800874068),(1163,11806353092076257116185),(1164,119988322805682997972582406),(1166,227057070694470),(1167,564532698138107373520033136656),(1168,186923151433795),(1169,193520556802127),(1171,1878056575655157765),(1172,11806488200064943906857),(1173,140754468642973),(1174,2048768509300306193827614299308036),(1175,309521886043776919737882451993),(1176,15369412765),(1177,1540300899468714071),(1178,188025011970135),(1179,12987070831177568067609),(1180,562999986905186364),(1182,38387748668292165217738825),(1185,13134644787616005505065),(1186,37783433323425292444311612),(1187,37783433323428041223381052),(1188,1715904446934171684),(1189,1144040759390822424),(1190,14093884496544365551703),(1191,309517654655852331994207133737),(1192,37783433336941040001056809),(1193,7261736540480787026938862326505542),(1194,129757943210053),(1195,6653214727822437208897297190297608),(1197,16711999704),(1198,3394583751266958254100),(1199,16711876801),(1200,11363487112520337170452),(1201,154489303261254),(1203,140203772854416),(1204,1917099),(1206,267425577257171164430682325012),(1207,17181958319),(1208,1445724208050831420),(1209,3136239260594820423705),(1210,1736859),(1211,140204713124056),(1212,140204713124078),(1214,140754468774076),(1215,1261061223924047892),(1216,4353854987591330504724),(1217,140754200305877),(1219,139652943790241),(1221,35666780080896418228256788),(1222,38387453524891685003911241),(1223,12654997915952409550918),(1224,1153060607526346940),(1227,38084041293686735731032070),(1229,982954919263072627079889969158),(1230,2393596711475411674342545016012868),(1231,1441220604597878832),(1232,136904567193764),(1233,29319956398876567586078726),(1234,448179029088805865161474457692),(1235,37783433354953239219109968),(1236,38388006913686602586169385),(1237,445696801891405191128902344756),(1238,2398355985746635202568),(1239,2576175540340474259265989263196185),(1240,12544348973407935045657),(1241,983017480915942727563469815814),(1242,136904768659657),(1243,21103644591356310488466182758950109190),(1244,1878056576125411401),(1246,314474552895314696800511164452),(1247,17181909221),(1248,3434420939639543337634424304236807586849013764),(1249,140754200207561),(1250,4649875535349871093515808937756015044008812550),(1251,8052879221495280078494403244793862),(1252,2398315440155648008200),(1254,2150175607069896720337866078683142),(1255,35666890770370808653676614),(1256,309520676712106431784424095804),(1257,2393581855287913794138100921344070),(1258,136904567431384),(1260,11806353092076122742801),(1261,17047683191),(1262,309515538777341534515623272489),(1263,197368511897668),(1264,8032775075259351722838073734086716),(1265,17114652865),(1266,140204444491929),(1267,17114800360),(1268,15237582629114357751895),(1269,3121449),(1272,210558624407560),(1274,1860051523598999622),(1275,12618104427804520800329),(1276,1878069770600488980),(1277,140750441807905),(1278,11806353092076122800153),(1279,208915598762044),(1280,140203236565190),(1281,1711436585059000380),(1282,107598382910851808959569961),(1284,881506399096678750456002289700),(1285,1950127362490744873),(1286,17114833127),(1287,4686035998007800537148),(1288,14020912673430744563765),(1289,125906699329699),(1290,13221798050),(1291,3579091739247865626692),(1292,18112780211080290785194046507628675076),(1293,37783433305411991768399901),(1294,954846687443263509),(1295,1531292598487195668),(1296,4686035991408918568989),(1297,9335119980317634035900),(1298,141303955062848),(1299,188031454593111),(1300,140204713124072),(1301,37783285731459403903926301),(1302,9482747973347549380672),(1303,905319193217540233),(1304,141303955308608),(1305,141303955292224),(1306,10367633169959751163924),(1307,4612235510914549817373),(1308,5756068766866727477272),(1309,1711437685778587713),(1311,16980025498),(1312,4612235504315198054420),(1313,4612235504315198054425),(1314,12147990676),(1315,1441187619047546909),(1316,8377209628519493665529926527934528),(1317,99516675203221),(1318,16040943770),(1319,12147916837),(1321,1392792),(1322,37783433354946639867125785),(1323,107900983327660189825122374),(1324,9335174000970422263860),(1325,531481387657257033),(1326,136904701452441),(1327,4237314471934450431324449309025285611068719110),(1329,292185284811039462745841147940),(1330,102762421346442267177754649),(1332,16980123800),(1333,1062977070777966805),(1334,1860051524202979401),(1335,13134568225872584187940),(1336,4612122914324849532953),(1338,1144042962843959422),(1339,13171538285659498971196),(1341,29319587342392406166503453),(1342,1950115816477630500),(1343,35667112162822141646544932),(1344,139652943814814),(1345,562996687027806233),(1346,1153060608197271733),(1347,139104932896984),(1348,136355147104460),(1349,140204444541126),(1350,17114341551),(1352,3800484190580992712740),(1353,9445872506751975653533),(1354,1351812),(1355,136904298897601),(1356,16711852233),(1357,12147990681),(1358,1892484),(1360,11806353092076122742809),(1361,11678195856),(1362,140754468823228),(1363,1961689336409911404652761993172905450450800168267283636230),(1364,14698381469),(1365,129208187396260),(1366,1153058409375604889),(1367,119688268318817355223908418),(1368,37783433323407697774977036),(1369,1387144422915194921),(1370,1531274456545533977),(1371,138551350501429),(1373,15385147558008749203476),(1374,141303888199776),(1376,140754468577468),(1377,1148557009912176828),(1378,136903761911961),(1379,19647258416743740181028889),(1380,1607818055877165076),(1381,14093884498192760496190),(1382,9187451440589568508040),(1383,1116976276176281621),(1384,778601281644417364688582722438754527373252168504091983878),(1385,15532644956004581916708),(1388,114852565098894087399374869),(1389,8486529193584326156325),(1390,4686036000205347209264),(1391,37782916796572980434305056),(1392,136904768659655),(1393,9187437903399185711240),(1394,11068532868723171999785),(1395,1143983582973763637),(1396,9298194946623871098933),(1398,14020097521898660306997),(1399,16980582632),(1400,128657156309032),(1401,1139547059932274876),(1402,123153289109600),(1403,37783433323414845741506601),(1405,1035937872505249833),(1406,126457259827301),(1407,22065294554938933353119769),(1408,38388006895683748613062685),(1409,126454307151900),(1410,169876694179848),(1412,972894627433259077),(1413,126456723071040),(1414,140754602999970),(1417,17114800357),(1418,1157562006384918624),(1419,1157564758922084476),(1420,140204712960220),(1421,16643973223),(1422,4686035998007800373277),(1423,169876224376840),(1424,228700566265864),(1425,140754468700221),(1427,12147916861),(1431,138550545227837),(1433,22952198151),(1434,6004246896784072951435311922151428),(1436,4237560836367878054555796049979186963991044102),(1443,139102785020057),(1444,125908645486745),(1446,139103590490276),(1448,1540295950055694343),(1451,76776124651994073097543806),(1452,139103590645948),(1453,1540300899468714051),(1456,119307279974484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d76200875d103d 0x8400e80dd01e5 0x10bc2f083d311ea 0x207c3ae812f02a6) (w 0xfa42ac8447087e 0x100413384790a5a 0x2540bb82e9065a 0x1f2419d8a210c8a)) (q (w 0xb403e886103d6 0x5da00ec17704d2 0x234c2be4021881a 0x1c3c13182790366) (w 0xfcc01c87510e4e 0x1004390402d847a 0x1b542708485005a 0x190433d8073005b))) (q (q (w 0x760bb801d0042 0x125c2c287750c51 0x860bb801d09b2 0x1ba03ec36d081d) (w 0x1892037c78b0406 0xd6c15140dd80fa 0x129c2548ac10852 0x287406e40f38406)) (q (w 0x3760f384d9039e 0x91431b8a1911c5 0x18f41fd80eb05da 0x28141e38477076e) (w 0x155c2aa85970e7e 0x8f43fd80dd0a9e 0xba431d88ab07e6 0x181c0bb801d03ce)))) (q (q (q (w 0x5b206ec6310c5a 0x97414d81a502e2 0x10b41e883cf0046 0x18ba011c4d90802) (w 0x840e2802301ba 0xba42578177003a 0x5dc00e84d90b0a 0x37626c80f28043)) (q (w 0x1f4323808f0ec9 0x136406e868f047a 0x1a0a097c177003a 0x7426c812f01e6) (w 0x26fa079c02102ee 0x1bc242412f89b2 0xba4079802309b2 0x1be0bb801d095e))) (q (q (w 0x1f432c889b1391 0xba447380390046 0x840e284d9095e 0x8e0bb801d00de) (w 0x1bc0f3809511bd 0x1f432681170042 0x5dc00e802109b2 0x860bb88610046)) (q (w 0x8e0bb80dd0039 0x1be0f3889b103d 0x165c03986c70cd1 0x8c331806f0aae) (w 0x5dc33a874f017a 0x5dc00e812f0042 0x860888196803b 0x2042dd83cd03ad))))) (q (q (q (q (w 0x8f41db853114da 0x1ae013806a8047 0x2cd2037c1170a5d 0x46c11340738a12) (w 0x22c0e181c881bb 0x3ce15c825e8117 0x14da097c4e51559 0x11fc3e24197885a)) (q (w 0xa60148264834b 0x14c212ec47f13ed 0x24ac377425f88fe 0x3ae0e180ea84cb) (w 0x29b2134c4dd1151 0x7a456342b988fe 0x16e0d9805a865b 0x237a030c47f00c1))) (q (q (w 0x8dc49643cd83ce 0x19e033856088f3 0x2c0211bc2371431 0x79c1bc450983ee) (w 0x14b619f89d086f3 0x1f7a297c1ef102d 0x11f4568453183d6 0x1c60cd80708a6f)) (q (w 0x19a2b0c4df1509 0x7d45084067804e 0x1b1e1f687828bc3 0x14ba11bc2c3046d) (w 0x7d459c452f835e 0x1d3e51782868ddf 0x1d761748975147d 0x1d9634983cd0cf1)))) (q (q (q (w 0x18fa3bac7f90039 0x1d444ed47838ea2 0x28dc383478b8fe2 0x19523dec70f08da) (w 0x1ef63fc87bd0f62 0xf7c36983eb0711 0x13bc18483bf04c6 0x164c04480990472)) (q (w 0x1afc30f863f1482 0x17b42e3859b03e2 0x740bb84b30ec2 0x1bb430f810d091a) (w 0x17e42b581f1003a 0x19e4183848d0ec2 0x166c386872504d6 0x1cac24687610bda))) (q (q (w 0xe2600e863f02ce 0x2ac411380e31481 0x243c33c871f0366 0x1d842fc856b0712) (w 0x59c395848d03e2 0x19720b3c01d0c7e 0x18fc0b383899536 0x1ef20b3c01d0d26)) (q (w 0x12bc165894b0f06 0x1ef2165c4b108fa 0xba4165878b03c2 0x1fe4258847d095e) (w 0x19e20b3c167095e 0xe243b085f91416 0x1a4c0b3848d003a 0x1caa0b3c01d0c7e)))))) (q (q (q (q (q (w 0x1a4c0bb8167119e 0x113c4aa4167803a 0x17cc3f783e905da 0x251c1a483a90e12) (w 0x21940f287070e1e 0x223c41e8ac50ede 0xfec3a88489090a 0x11f423684af0fe2)) (q (w 0x59c25787f902ce 0x7842f587f083c3 0x59c4ed8167095e 0x1ac0bc4167895e) (w 0x5ac0eb406b8426 0x13844c140a7814e 0xe142cf83a083c3 0xd3c23d863704c6))) (q (q (w 0x18bc0f08639023e 0x80442a42cb9532 0xb2c1d4c6250713 0x7140b386350c7e) (w 0xefe1f7875a8597 0x75c1df87710e3d 0x6c20687010156 0x12bc10c847b0596)) (q (w 0xb2e24681c502ce 0xe142468a370751 0x18f43a886390c6e 0x7140b386350c7e) (w 0x2d844ad43a98596 0x103400d847d0fe2 0x5439244b1895e 0x2ac0eb83110ee2)))) (q (q (q (w 0x544ed801a802b 0xb2c1d484b10e02 0x7140b384af0432 0x6a0dac1b5002b) (w 0x86425842cb881a 0x7140b381b50753 0x1c043bf872a8963 0x59c00a81b50962)) (q (w 0xea43138015838a 0x5433c81c502ce 0x59e0d98adc802b 0xb9426e88050e6d) (w 0xea608080ba836b 0x18ec18989a90c5d 0x12c6009801d0c6a 0x18f431281e90239))) (q (q (w 0x190426b85eb04ca 0x18c431686070962 0x18bc31b830f0c72 0x4c00e86350626) (w 0xfc41318a628963 0xf3c12d816c8b27 0x5c41f4844f1186 0x6cc0ad85930c7a)) (q (w 0x1004189862f04ce 0x18e431b8385137e 0x4c00e8635061e 0x27620b6c6290962) (w 0x10e44db886b108e 0x12c6131898d0a5a 0x164e2468af70c75 0x12c421c834d0a6d))))) (q (q (q (q (w 0x8441f88263131a 0x18bc20085928963 0x18a40b6848910e6 0x2374071821e8a6f) (w 0x1da40d980490332 0x153449581cf0c4a 0x236c2e2856b0ab2 0x18b430384a50836)) (q (w 0x38e31d88ab0c62 0x79c07185d30c79 0x7431a84d906ca 0x13641b288130026) (w 0x164e009801d0c6a 0x18d426b8b2301c5 0x18da071c013003a 0x135c4e1862f023a))) (q (q (w 0x38c1b9862503d2 0x18c431686070c7a 0x18e4009801d0c6a 0x190454385d30b26) (w 0x189c314816d0a6e 0x1fe400d40e3802a 0x12bc3fc411d863a 0x38c25782190596)) (q (w 0x172c25b40e3802a 0xf8423b81c682db 0x14e429d85c7027a 0x4c0d9815b02f6) (w 0x171c0d242cb83d6 0x8f41e385bb06e7 0xedc18d86d30e1a 0x12344a843e187de)))) (q (q (q (w 0x54071869303d6 0x19443fe88048a6f 0x20404d865d0272 0x21322c9c4dd039e) (w 0xb7413582870056 0x12bc10c863f0036 0x5407186930026 0xf1c11c823d0da6)) (q (w 0x164c2aa84fd0e7e 0xf6429b872b03ce 0x5841f083ef076e 0x86400d87010cf2) (w 0x543498013095e 0x164a143c0e30c7e 0x19721f0c3c70e82 0x1c7a29bc09b0ca2))) (q (q (w 0x4aa143c0e3050e 0x187c35f81eb02de 0x18fc00d839b0dda 0x1c0400984af0432) (w 0x38c349871f02c2 0x8dc183459f802a 0x1c3407582ed048a 0x8f41e580130c3e)) (q (w 0x165c2a7859b08ee 0x164c2aa873f0aae 0x5840f3823d07c2 0x1c041f9859f0e56) (w 0x4c25782190036 0x1c7c00a86930c7e 0x23cc1da40eb81c6 0x137421f84470ebe))))))) (q (q (q (q (q (q (w 0x12c03988dc846f 0x4e410f865d0092 0xd6c3f081990216 0x8dc230841b100a) (w 0xc6c16e83fd0366 0x152c2b380eb0da6 0x164c2aa873309fa 0x167c39584dd03ce)) (q (w 0x6c376861f02c2 0x4c25782190c7e 0x1c7c38080150d26 0x19e407182870e4a) (w 0x12cc1ee404981c6 0x98c2cd85c704ba 0x17b456c81ce8097 0x4c48e80738a9e))) (q (q (w 0x92075c263091a 0x15cc0e781c700da 0x98c009804b0a9e 0x13d40328aa2804b) (w 0x8fc03985810ae2 0x2372025c48d0026 0x2e403180650706 0x1bb430f86bf0b02)) (q (w 0x543498013091a 0x1bba036c0e30c7e 0xd44036854f0bda 0x844025893911b2) (w 0xd4409d404b8426 0x9446c851500db 0xe6c0f580eb1272 0x6c380861f02de)))) (q (q (q (w 0x4c25782190c7e 0x38c34986ed0d7e 0x1b4c41d870d002a 0x12a012c0e30cf2) (w 0x1bb430f867903d6 0x54349863f0d7e 0x111c02d80e30e02 0x99c0b883e9086e)) (q (w 0x5434986790da6 0x38c024872507ea 0x1ac2494025804a 0x13f444689290366) (w 0x71c39985670aaa 0x19e4025c1eb08ee 0x1bb401284771002 0x86431f801b0736))) (q (q (w 0x1a4c3808013095e 0x96071848d002a 0x54071815b0d25 0x9402dc0e30cf2) (w 0x89c0348188804b 0x15c42a188dd0372 0x15340e7809d0002 0x7040e1856b0ab2)) (q (w 0x7ac2eb85530bf2 0x1c0435f86ed0c3e 0x84400a80e30d26 0x73c21c88bc8003) (w 0x156425a81c10386 0x17b42fc877b0b02 0x11c0c440698026 0x16042a581c10ae2))))) (q (q (q (q (w 0x6e4377854f0aaa 0x160c2c389b70a8a 0x84424681eb0026 0xdfc034804793fe) (w 0xcec1a183511166 0x9424681eb0002 0x187c0b7865d0272 0x18fc00d86bf0dda)) (q (w 0x1a4c00984af0432 0x1a60718701002a 0x1c9402388e30bd9 0x12340f5870d00d2) (w 0xdfc1a883430806 0x124000833b1166 0x187c0b7865d0272 0x1c0401286bf0dda))) (q (q (w 0x12bc10c863f0036 0x5407186930026 0x12a000c0e30cf2 0x1afc33c800102de) (w 0x18fc00d839b0e02 0x1bb400984af0432 0x38c00a86930c3e 0x12741a1806c8003)) (q (w 0x7ac35f816f0a2a 0x6c1cd8701091a 0x4c25782190c7e 0x54349861f0dda) (w 0x38c33c800101c6 0x14dc178400180b6 0x165c26e8049085a 0x1cac0f385930aae)))) (q (q (q (w 0x86400d87010002 0x1a4c31f8013095e 0x10b43e980e3002a 0x439584dd0092) (w 0x4c25782190036 0x38c00a86930c7e 0x40ad86788003 0x600a80e30d26)) (q (w 0x1e7c01b811b109d 0x2bdc38f4025868a 0x1b4c395848d0d26 0xde07180150cf2) (w 0xc34c817111f1 0x1db40e7809f000a 0x7040e185590a82 0x1afc2eb85530bf2))) (q (q (w 0x7ac17486ed0c3e 0x5433c86930e56 0x92002c00101c6 0xf7421c80258366) (w 0x4c39288f904c6 0x1b4c108821303d6 0x17e42e8800506aa 0x187c37686bf0eda)) (q (w 0x38c349872b0cf2 0x5c450a4047802a 0x1261fa884b079e 0x23e402383bd0049) (w 0x7ac38680490e4a 0xdc36982110426 0x2bb420d800506aa 0x1bb435f876d0bf2)))))) (q (q (q (q (q (w 0x1a4c39586790c3e 0xeb2012c01501c6 0x110c1cc806305c2 0x62c0f1841901b6) (w 0xc1728a89084e 0x294181825904b6 0xcec012865d0272 0x41888037000a)) (q (w 0x4c25782190036 0x38c31f80150d26 0x123457b8692800b 0x38c33c86d30e56) (w 0x159c5234025802a 0x102c2c187690e66 0x12741a284b7055a 0x1db42fc860515da))) (q (q (w 0xde24681eb0026 0x10241ab838b00bd 0x964172870d1512 0x2bb424e8303055a) (w 0x197428a80a506ce 0x14012871f006e 0x1bb430f86bf0cf2 0x418882e90736)) (q (w 0x4c25782190036 0x5434981eb0c7e 0x16071872b091a 0x88a012c1b901b9) (w 0x26dc3cf888901fa 0x1ccc2b38929004a 0x7ac0098a03010e 0x2a454a83d4804b)))) (q (q (q (w 0x9438f82530606 0xd1420d82ad0676 0x17e43028aed093a 0x1bb430f86bf0eda) (w 0x86400d80010622 0x7ac31f8013095e 0x14395848d0d26 0x9600a80e30cf2)) (q (w 0x21b4129812b0e3d 0x19e4012865d014a 0x6c1cd86ed0c3e 0x4c25782190c7e) (w 0x1a4c39581eb0002 0x16002801501c6 0x86431f81b50035 0x1a4c0008013095e))) (q (q (w 0x6002801501c6 0x952002c4dd1025 0x56c00040258152 0x38c00a86930cf2) (w 0x1d441df86fe8003 0x1bf400e866f091a 0x1fc200ac01d0e06 0x12bc00a80478ea2)) (q (w 0x12e21189bc802b 0x16e0f78423125d 0x1bf433786fb091a 0x400a801d0e06) (w 0x8f41f984f880bf 0x1a402d86cc80d3 0x7bc478406988da 0x14aa034c0690e26))))) (q (q (q (q (w 0x19d4334867303de 0x179a034c00100d2 0x197c10081b311a6 0xe411e83f31062) (w 0x1c8433d86d50e32 0x1a6237800100d2 0x1bf4337805b0df5 0x4034870300d7)) (q (w 0x2140ab406988da 0x224445183c30bb6 0x140439f85b10b52 0x16642ca87ef05a2) (w 0xd2409288a704fa 0x1a3401c823d07e6 0x1a3c34a86830cc6 0x1a2430686810d0a))) (q (q (w 0x402f846f00d2 0x10844a74015802a 0x1b2202fc3f30476 0x4c00e86fd1352) (w 0x4c00e87030cde 0x14840614015802a 0x1b6195830480d3 0x12c4039c385135d)) (q (w 0xe14030408788f6 0x2a624683be813f 0x149a06ec30f0b99 0xe4071c0c30dee) (w 0x40ae811707e6 0x1a2c1c4865481d7 0x148c3a68a5e81fb 0x6e44d780c30426)))) (q (q (q (w 0x195c42783850362 0x11f41f98039119a 0x7841c486090c9e 0x5c432d411b8002) (w 0x75c05980b10006 0x2b4a08dc11b02a6 0x26dc2f9841d0772 0x84c1a6833f14be)) (q (w 0x26bc3c781b10372 0x1a340928385109e 0xfcc01c848d01ba 0x574342860d08fa) (w 0x407e811b0d22 0x3f411984f881fb 0xfcc054801501d6 0x1adc58e86b881d7))) (q (q (w 0x2c741c4864c81fb 0x5436580dd0d9a 0x2a407586d10d06 0x19cc58e86708153) (w 0x1914482885481d7 0x540f080eb0cc6 0x2cc54a40a98152 0x79459380b383a6)) (q (w 0x11f44fa806881d7 0xe942d9827a8237 0x2a60f780a88257 0x49409dc1b310e1) (w 0x401c81e10e26 0x5433a81ef0d9e 0x78400a40a98152 0xe40ae80e282af)))))))) (q (q (q (q (q (q (q (w 0x38e000812507e6 0x1b520b7c1b3109d 0x2cc0ea40e381c6 0x55c07187188167) (w 0x2a433d80a90e42 0x37457d87428153 0x38e054848d002a 0x55e48188c916a1)) (q (w 0xe142b28aa7135d 0x184436586cd138a 0x38c4d486c50d62 0x7ac000801302c2) (w 0x271a071c0a9091a 0x6043ec853b027a 0x120a0c4c1eb109e 0x6cc0c483eb09c2))) (q (q (w 0xe437286bb0c36 0x159c08641e1861e 0x782086c5250ae2 0x78600082111136) (w 0xb3c444889f04f5 0x42c1d783b506fe 0x8de06e871c843f 0x8ee0f580391359)) (q (w 0xfc413184e1043e 0xd9c11b80390026 0xc3c0f080370cb2 0x437286bb0c36) (w 0x102c57640378d9e 0x17cc0a4c94d0292 0x4c2a787330ef6 0x1e4a0f0c385091a)))) (q (q (q (w 0x5544e089d905a6 0xcfc0f087d702be 0x1e3c1098211069a 0x4940438385135e) (w 0x1b3c38480370e26 0x38c30d86bb0dca 0x7ac0008013002a 0x1ca01bc0a9091a)) (q (w 0x12d2039c1eb0026 0x280c210843d071e 0x1ccc3bd85f315da 0x1544e385d90a9e) (w 0x12340f5801311ba 0x19da02ac2110426 0xfb402540dd81ba 0x5940f580dd076e))) (q (q (w 0xdc05480150cd2 0x10e416989b681c7 0x14b42d782a7074a 0x4944e28385131a) (w 0x98c24681eb0026 0x556338867307da 0x19c40aa809f0c31 0xe1416987ca813f)) (q (w 0x154090848d138a 0x19cc092838502ae 0x199c0098671013e 0x156000848d057a) (w 0x1c1c4e28565122d 0x27e24681eb0c2e 0xaf404f80730ce5 0x1cc35c409f891a))))) (q (q (q (q (w 0x402a809f0d6e 0x180c092818480ab 0x27e24688f70dc2 0x38c334816500a9) (w 0x27f202ac0370152 0x15433a40e38a5e 0x15644e34037806e 0x28ec0db85f909ea)) (q (w 0x49401c8b0480ab 0x11dc460830282ab 0x16f40e781c70102 0x6cc2db853b027a) (w 0xfcc0b081c5165e 0x5844e4865f06ce 0x61618780010072 0x46e1c282630235))) (q (q (w 0x58410c8ab702dd 0x49439086d507e6 0x5401c81850e32 0xdc39086d50002) (w 0x5601b867b0152 0x43201bc7750d11 0x272443780c502be 0x26ca054c117011a)) (q (w 0x4364e389190106 0x15ac2ac84f311ba 0x23a400a415f83d6 0x1e941008656830b) (w 0x1b3434686730a3e 0x2cba0f0c01d11e2 0x7860f081e50f02 0x49410fc1ef0275)))) (q (q (q (w 0x1b2437d866f0072 0x24c432b41e183c2 0x78400042378d1a 0x1d20f0c185002a) (w 0x6140f0823f8026 0x27520f0c4af0432 0xae429c4245861e 0x784122801484ab)) (q (w 0x1b3443c864c848b 0x21c42b280390e9a 0x9660d988cd044e 0x13c42fc427d8ce6) (w 0x2c7443c86710d96 0x23340f8827d03e2 0x19140758258850f 0xa1e14380eb8c8e))) (q (q (w 0x1a4409280390235 0x8dc34186630d16 0x46e14380e10712 0xe144a687a9126d) (w 0x9643384287891a 0x3840f8827d050e 0xe44f8894c84b3 0xe2434186630d16)) (q (w 0x96411b812501d6 0xfdc1f48437091a 0x2a2075c2670236 0x186436686730072) (w 0x19c43ce85f88237 0x3f408d8b1d10f2 0x4c04f81eb01c2 0x102c1de83dc81fb)))))) (q (q (q (q (q (w 0x175c154806d06ae 0x17442fc827915da 0xfc4131857d0b4a 0x1c1c38a815f0072) (w 0x7ac30c86b90d9a 0x1f5a036c013013e 0x1adc30b815502b6 0x52208dc1eb0d96)) (q (w 0x57c04385f90c0a 0xe140f58013091a 0x16841f885fc810f 0x8d41198b5b0d7a) (w 0x4c0ab8039010e 0xe143c7833f069a 0x21e0f5848d024a 0x14c40a4c7b50fad))) (q (q (w 0x18144a6843902b6 0x1ac4368815f0bf2 0x46c1c28157010e 0x27c246806d024a) (w 0x1b600981eb01fa 0x15dc017824b04ed 0xe942dc85b10a02 0x1e7c2b7803505a6)) (q (w 0x1d344ff402f8b06 0xbc21c84b50bfe 0x98c3c7852d069a 0x19c433b8125070a) (w 0x182c33386690ce6 0x7ac24683c100da 0x8441098013013e 0x2bb420d8a6a805f)))) (q (q (q (w 0x186435c815f0bf2 0x2d6a01ac013013e 0x1814301815f0b46 0x46c1c28157129a) (w 0x27c2468035024a 0xfdc1f484370026 0x1d34071403584ce 0x17fc1a6833f0ad6)) (q (w 0xe144a6878f0c0a 0x199c3398671024a 0xfa421b80350c16 0x1234109802f07ee) (w 0x27c0f5826705d2 0x7ac086402f8026 0x2bb415482d6806b 0x15ec2f9827904f6))) (q (q (w 0x162401a85570e66 0x44401c87d90a26 0x10ec0b6406d8242 0x98c1f8823b00da) (w 0x1ae436687070e2a 0x4c04f848d0c32 0xd421c89e080db 0x1dec09e874d096e)) (q (w 0x1adc30b85630aca 0x1b403989170e16 0x4c04f81eb091a 0x19cc039867080db) (w 0x1ae401a87d8810f 0x245c49482230c32 0x12dc302856b0ab2 0x1b41fb83e9086e))))) (q (q (q (q (w 0x7ac04f802f010e 0x99c24680eb0026 0x9140f080150002 0x1b617286de805f) (w 0xfa4227843f079e 0x209a043c3f70f56 0xf3a017c015005e 0x11c400e409f885e)) (q (w 0x222c16485a481c7 0x1a2075c125136e 0xb4c21c80eb0436 0xfc4095898d05a2) (w 0x188436086f104c6 0x11c436a8039024a 0x1a63878385095e 0x3ae1e782e5032d))) (q (q (w 0x1c9c1fb808705f2 0x1c0c38c826700d2 0x542578471003a 0x19ec000802f030a) (w 0x87c0004015805e 0x28ec4f585b6805f 0x1a60008039043a 0x1a40008039005d)) (q (w 0x1cac38f81670e3e 0x5433c80150da6 0x1a60ae816e805f 0x89c043c9c70fb1) (w 0x17e402a856b0ab2 0x84c0f58a3b02ca 0x59402540fd8422 0x15ac0888222821b)))) (q (q (q (w 0x2b742fc81af00aa 0x1560f58a3b02ca 0x27fa08dcaff0cf1 0xfac4db87530bf2) (w 0x1dc415b834306a2 0x1afc04080ad115a 0x19740178039091a 0x187c000872b0a3e)) (q (w 0x5438086ed0da6 0x2b410081d8815b 0x19740d9811b0242 0x19e401781ef0a3e) (w 0x1b4c00087010e56 0xe3c03f40ad802a 0x6cc1e689ff0242 0x35c2fc80950422))) (q (q (w 0x1bb435f861f03d6 0x1f241a8870d0002 0x2b403fc69303d6 0x1c04000872b0cf2) (w 0x45c43840ad802a 0x5436980010072 0x1dc428e40d78366 0x35c32e412b8402)) (q (w 0xbc39581ef0256 0x49443840d7802a 0x62402488f88257 0x1afc017815b0366) (w 0x19e401c861f0dda 0x5439586930da6 0x2bb420d82110002 0x1bb435f815f0bf2))))))) (q (q (q (q (q (q (w 0x35c34980010c3e 0x543958679015a 0x10ec0248724815b 0x187c000811b0042) (w 0x106c15685330dda 0x200c2eb89ff0716 0x1dec3a68889096e 0x6cc43485630aca)) (q (w 0x123437686bf03de 0x12bc38689db0cf2 0x1cac05686d3005e 0x107c2c34015802a) (w 0xbe19f8021884a 0x49449584d90e0d 0x6cc19680690caa 0x1a2c46283f30072))) (q (q (w 0x12637c87090ce2 0x1d432984d900f9 0x1b6435a80390152 0x86433786890c2a) (w 0x191a054c01d095e 0x1364034807d022e 0x1a3c34683f30072 0xdcc06e40ad8cc6)) (q (w 0xf340e786750a9e 0x35e44d8117011a 0x1a408584550769 0x35c32c86450072) (w 0x1f439b848307d6 0x2a426c830f06ca 0x12bc3fc801d0092 0x41409640498246)))) (q (q (q (w 0xe446680688153 0x124389867307e6 0x2f409180a9015a 0xfcc01c80688093) (w 0x35e331868f015b 0x272442783f30cb1 0x154208dc0390366 0x226c08d8645011a)) (q (w 0x2a4024812501ae 0x1932024c0bd0246 0x6cc0ad80a9065a 0x2f402486690d06) (w 0xf32024c7f70246 0x1f43298117011a 0x19bc344807509b2 0x2a600e84af0432))) (q (q (w 0x135c54382f71025 0x48c25787f90152 0x12600080150092 0x12a4214835f11a1) (w 0x2162054cac1094e 0x1d434440d7811a 0x239c346411b895e 0x233a091c7130df6)) (q (w 0x1f2096c0150092 0x1fd44e4865d09ba 0x401c812d0d26 0x5402486d30cf2) (w 0x543bc800080fb 0x1a4c0f38068825b 0x1f438b8125025a 0x433c803907e6))))) (q (q (q (q (w 0x1f6024871f0da6 0x55604681170ec9 0x400a82050cba 0x4b6024812d0d26) (w 0x55e024801504d2 0x7b411381b30cf1 0xe141d085b90ad6 0xcec36d8001024a)) (q (w 0x1c5c049812d16b2 0x276c00a849702ae 0x1f4024870d095e 0xde2578036802b) (w 0x1b9a024c8610029 0x1f6257801d11e2 0x794000848d00d6 0x38c381406b8092))) (q (q (w 0x26d40358093895e 0x124a035c015080e 0x28ac32940e38f6a 0x46c1c281250402) (w 0x1f445886f90df6 0x79400084af0432 0xc4c3db407d8092 0x1f603e806b002a)) (q (w 0x3aa08dc96903c5 0x24c00a8253080a 0xda035c06b00fa 0x12bc10c87f900ea) (w 0xde03580490406 0x1ac20384d70905 0xde00a80370626 0xde01b85fb0001)))) (q (q (q (w 0xc22024c7eb0175 0x166c2b584f30052 0xefc3e685ed0bf2 0x9b4109821103de) (w 0x1c34000848d002a 0x59c257803713b6 0xdc39580370cf2 0x2a22014c0370e3e)) (q (w 0x100c0b4824f1556 0x1ac44a81d880d7 0x3b2035c2011552 0x7bc035865d022e) (w 0x123403f80758cf2 0x19e40008037002a 0x123403a407d806e 0x1d601b8001002a))) (q (q (w 0x1a4c33c89730001 0x1d601b807d00ea 0x1f60c787710395 0x1cac01480750e01) (w 0x80407c4075806e 0x45c32e80b106ce 0x2ac411380450216 0x433c81ef0366)) (q (w 0x17e42b58075091a 0xdc39581ef0f9a 0x12bc4ed84b6808b 0xdc022871e80ff) (w 0x1a4c07e8054808b 0x1bb438f872b008a 0xdc00086bf0c3e 0x200c20d8892808b)))))) (q (q (q (q (q (w 0x94c01b872b03de 0x15603a8015008a 0xb743e1845d04d5 0x11400a8075061a) (w 0x17e40af86788127 0x187c35f800100aa 0x3ae01b872b0dda 0x8840a9819d010d)) (q (w 0x15641e9807f0446 0x17e4201877b0ad6 0x187c35f80550bda 0x1cac0f7848d0dda) (w 0x5403a804504a6 0x11607580370002 0xdc02280930d25 0x128420d807c808b))) (q (q (w 0x100c035865d069e 0x6cc4fe85650e9a 0x1cac0f780450e2e 0xdc00a80290cf2) (w 0x56c0a440298002 0x1bb430f86bf0926 0x1a4c03981ef024a 0xdc39580450e2e)) (q (w 0xdc38686790002 0x20b411140298052 0x2aa44024045811e 0xa202ac2050ca2) (w 0x276c0bb406b919e 0x12bc101826900e7 0x1d601b87010052 0x1c0202ac4dd00a9)))) (q (q (q (w 0x19742ab882f00de 0x86425780d900aa 0x1c0403a86930026 0x15600080370052) (w 0x1f5402a81e7103d 0x1c0400080750d26 0xdc0354055806e 0x2a2406a8a4c80d7)) (q (w 0x13fc19d835b01d2 0x1a4c40f8557000a 0x2d34127815300d6 0xb74134846103ca) (w 0x100c014842d09ba 0x23c08b801500aa 0x1cc01b87010002 0x5601b8701095e))) (q (q (w 0x1974039836d0009 0x15401484af002a 0x6d4002c0370e02 0xa200ac0370052) (w 0x1dcc38640558406 0x15a42da8af30676 0x15433c81b3044e 0x45c014800503da)) (q (w 0x1601b87170002 0x1434981550001 0xa2002c037002a 0x2f40244015840a) (w 0x1432e80150002 0x26c4b04001806e 0x15c40ac881c800b 0x58c0e7401589de))))) (q (q (q (q (w 0x15600a809d006f 0x1bc2035c479078d 0x207a037c8f7091a 0x12443c640118022) (w 0x1d605e80ba80e7 0x1e9203fc4250941 0x24e0d98087920a 0x218406180390c99)) (q (w 0x1e5204ec6570cba 0x27205dc351084a 0x89c2b385250f62 0x5fa04ec0870126) (w 0x15bc124803904e6 0x24842c884230b06 0x2741a48adf074e 0x149439e80871122))) (q (q (w 0x15a42da85670a7a 0x15943a689ff00e6 0x21e04980bb044e 0x21a049ca27097d) (w 0x105c4b440879506 0x27608284bd03c6 0x1984466865d099a 0x405e85fb0402)) (q (w 0x1fa043c087022e 0x185c3cf407f86a2 0x7bc04340bb8d6e 0x12fc19b87a6810f) (w 0x25d40ee40d583ba 0x262a074c20101b3 0x23c1a98a4108da 0x1b74074864f03e2)))) (q (q (q (w 0x21c16182c105d2 0x121c2038322810f 0x1c42076c48501d7 0xe4c4b340fd8046) (w 0x41626884bf097a 0xb04096c3050db9 0x55653e85c48293 0x55e217840112ad)) (q (w 0x121439183eb01f9 0x13844df86d70e52 0x11e43080470ea2 0x260205dc6dd0175) (w 0x29c438b40fd81f6 0x21c345415f8d26 0x13b428d815682cf 0x55e131847f0b42))) (q (q (w 0x1d625f839300e9 0x3ec05f416d89a2 0x5de4ba81e281f7 0x239207ec0ff01f9) (w 0x207a07fcb331192 0x6160ad8ae50f72 0x100420381230d99 0x3ee07d855e8247)) (q (w 0x5b40b38a710e0d 0x444090899682cf 0x25400083cd030a 0x16b423f85028223) (w 0xdfc222828b0d22 0x1a4c26584bf097a 0x21c0b6868d02ce 0x152c15581928243))))))))) (q (q (q (q (q (q (q (q (w 0x14442ab85550b2e 0x56c0888021103e 0xd4c1a180950182 0x66c0cf81eb0f92) (w 0x4010c0c10abe 0x186435c86e103d6 0x19cc009809501fa 0x5b40908a7102ce)) (q (w 0x44600087108183 0x188c01041218182 0x125c43b86c30dea 0x86433e801301fa) (w 0x3040438697012a 0x1c3a010c1210002 0x1a2c01080bd0eee 0x306262809c810f))) (q (q (w 0x19ec07684070059 0xba405e84cb13ce 0xb6010872b0042 0xa8a090c33505cd) (w 0x22bc56084a70826 0x55a0b3c4bd0952 0x198c468825d0072 0x218422086910d06)) (q (w 0x13142ea8979141a 0x1d7426284bf06fe 0x12920abc087005a 0xb320c4c43106ea) (w 0x167420d89110b7a 0x11fc1b08307094a 0x11040c4869111a2 0xdfc4bc84c5141a)))) (q (q (q (w 0x1d7433184c5097e 0x26020c4c087005a 0x23c506869108fe 0x1a3409281890c8e) (w 0x131425f837f02ae 0x1a4c043802d0eba 0x59a043c02d0eba 0x25405f4157898a)) (q (w 0x157410b4189810e 0xbcc11380110336 0x4f439e85670e76 0x40c485230a4a) (w 0x25400980fd01fe 0x4635f80870e1a 0x7a405e80490cb9 0x46043801103ca))) (q (q (w 0xb438b84c900e9 0xf3a008c011024a 0x30203ac7d10866 0x46008802d017a) (w 0x3ea016c41514e9 0x67c2ab8033105e 0x56c0c2881f1392 0x400886f50c46)) (q (w 0x440884033812a 0x843bc872e810f 0x1cb207dc0110002 0x129a07fc0010022) (w 0x1cbc26b8111840a 0x3fc00080210022 0x2b041b0802c830b 0x8439782050952))))) (q (q (q (q (w 0x440008661030a 0xb42518048805b 0x8439780bd030a 0xb600880010cc2) (w 0x1cbc252833b12b9 0x23c00080210022 0x1c41134049805a 0x16bc1c085590a6a)) (q (w 0xf5c07e85990aca 0x1fe455a87dd10ba 0x1b0c37a86230d2e 0x45c04380010022) (w 0x212407d834b011e 0xb407f80010042 0x106c019867c8043 0x3ec34b80210092))) (q (q (w 0x1fdc0008011005a 0x17ec100865c8023 0xb617480e88043 0x2f426580eb13cd) (w 0x2c0c486403385d2 0x133432a8751137e 0xb426684870632 0x279a010c0210066)) (q (w 0x24742a7402d880e 0x1262d581048067 0x5fa038c3fb13cd 0x21e1f8803904aa) (w 0xa2c1bf84cb097d 0x49411185690b6a 0x3a60af80110d1a 0x29c4339812313cd)))) (q (q (q (w 0x5b40af82e901d2 0x6cc04340e98042 0x1c436a867b0e4e 0x21e395870f10c2) (w 0x1a5404383210e31 0x86008802101d2 0x59a043c4290afd 0x3ae01080e9840a)) (q (w 0x2f407580c10cb9 0x8601084c70042 0x8408b80110089 0x1162ce80928043) (w 0x14fa049c08f143d 0x13841748861137e 0x8400080470d2e 0x2045228660808f))) (q (q (w 0x159439e89f9118e 0x3b426b82230e5e 0x49400882e9017a 0x8400080470e36) (w 0x1a5c04a837881d7 0x1c6c092867d01d6 0x43968011008e 0x1aa008c7f70042)) (q (w 0x861a3833d05d6 0x260a023ca93094d 0x20c00a406b899a 0x3ae2c180158392) (w 0xd3419f8475091e 0x1e54410800b027a 0xd3407540ed8aca 0x27fc24d84a108ea)))))) (q (q (q (q (q (w 0xf207dc49101d7 0xc2c06183a504e2 0x17dc2cd85010b6a 0x126a01ec5ed0bf2) (w 0xe1c282803d01f6 0x20c0ac89c109d2 0x4c0e4881d0122 0x88c4d18306807b)) (q (w 0x17e42cd856b01f7 0x4c23a849b0bda 0x159c07d40fd824a 0xf42a787330b36) (w 0x7bc0db81af01fa 0x27f201ec1250026 0x4940f7803d01da 0x160c19f878e807b))) (q (q (w 0x7bc40e89c708ea 0x9c416a40ed824a 0x14cc2c5830b0186 0x16d41d283a1067e) (w 0x153c2ab859b105e 0x6bc0c889cd01da 0x107c0928013036e 0x15c400a40ed884a)) (q (w 0x160c24889e0802b 0x441c4866e81f7 0x166c2f2830481fb 0x29bc33885bb04c6) (w 0x4c4e180dd0cd2 0x108c008866f099a 0x3f43318b130cea 0x19cc01e867081bb)))) (q (q (q (w 0x3f4331889b01ba 0x182c58986750846 0x19e433d866b0cce 0xf142158af081bb) (w 0x131425280110cde 0x29bc038867681fb 0x3a207fc9c30cd2 0x37633c80dd098a)) (q (w 0x2c62082caa5037d 0x55a091c42d05fa 0x3b43b341598406 0x7b41a7803d1576) (w 0x27a01ec08d022e 0x44337409f8dbe 0x108c56480fe81db 0x3fe3cd86751136))) (q (q (w 0x269425080810a51 0x19e40358673069e 0x19140f6811701da 0x19ca0afc42301ba) (w 0x23401e80ff061e 0x19d41db815f0cc6 0x19ac03886770802 0xfac0f6860b0cce)) (q (w 0x3743228671090a 0x75a01ec67901da 0x2c3207fc14d05f6 0x121424380ff07ca) (w 0xe5c08381e281ff 0x23d44bc84bf082e 0x3f41e2836506be 0x191404680be81fb))))) (q (q (q (q (w 0x73c2ab882f0cc6 0x198c04680fd1136 0x7b401e867b01fe 0x3b406e8645022e) (w 0xf633c84cb0cf2 0x271a05fc4cb0f35 0x60206ec01502c6 0x50400d40ed82c2)) (q (w 0x171c1f140fd8286 0x15942de83c881ff 0x108c02d8aa108e6 0x21041e5415f82ba) (w 0x59e1f9894282c7 0xf3c213842f0c25 0x19fa0bfc40102db 0x1a8a0c0c01b0026))) (q (q (w 0x4432141858ee6 0x20f20c4c0010e0a 0xe442c418f880a 0x65e3b182f08323) (w 0x66e08f81ed044d 0x25f20cec423052d 0x10a409341af89be 0xf6425c41b58862)) (q (w 0x6fe54d8648836f 0xd3c0df41c983f2 0x1a920dfc1c90942 0x200c0df86af13ca) (w 0xbd42eb41bf8392 0x244c35681c906a6 0x1a9c11e89e50d5e 0x72605186490102)))) (q (q (q (w 0x1aa20dfc423037d 0x72e35185eb04be 0x1ab20ecc6f30035 0x1fbc2f981bf0396) (w 0x19240e486a5106e 0x6fe35380810146 0x7261a48a4f0d8d 0x1ab40e480710d51)) (q (w 0x1a6c35281d90efa 0x1a9c34d81bf081a 0x1abc23d801a837f 0x29743548861005a) (w 0x2d2424441bf837e 0x6fe0df8401037e 0x7642578a310e95 0x6fe20681bf0d42))) (q (q (w 0x7265128a0f1461 0x1a820e5c2010c91 0x7660ea81e50392 0x1f341db8a490bd9) (w 0x28c424683850096 0x1dc433286a707e6 0xc3c18986a50d36 0x7540f281d702a6)) (q (w 0x2682025c1d90902 0x1a8a0ecc7a10602 0x122451981d90096 0x724351404b8802) (w 0x6020e4ca330d42 0x59c3324181837e 0x15642df81c708ee 0x1f340b285f90be6))))))) (q (q (q (q (q (q (w 0x5fc407806c837f 0x10dc20c417f8802 0x22dc00184270316 0x5b412d82e50dbe) (w 0x5fc35482630802 0x99c1c281bf0d4e 0x28cc246869b0d46 0x289411f84d7156e)) (q (w 0x2a6427084cb1462 0x13842658a31047e 0x16d40c2416d8cfe 0x12c35387cd0bee) (w 0xe24324834f0232 0x28c45128a330392 0x138426581810c56 0xb1c324404b82da))) (q (q (w 0x5b402581e503f2 0x56c0c8404b9466 0x5fe025848482db 0xe40b08b1f039d) (w 0x616203817e8303 0x236a0c5c5b10ee5 0x4c1db83ef14ae 0x6fe1a486c68323)) (q (w 0x820e4c3f111f9 0x1cf44dc8835010a 0x861f989270b7a 0x21620081230f35) (w 0xfc40d2888102f9 0x296a0bec0390247 0x17a435486a31616 0x1a6c0bf84010d4e)))) (q (q (q (w 0x98c46b417f830a 0x12e025817e830b 0x68c21a84770dd5 0x68e12682a282ff) (w 0x7660d2874714dd 0x7dc2ff874d10f1 0x108c53b41dd9596 0x2e4403823083c3)) (q (w 0x84e271848b019a 0x160a0f0c1e11141 0x1ce4ff807f00e6 0x20aa03fc04b0d55) (w 0x35a10bc5bd0e9a 0xbc24d421b8232 0x133c25f402f893a 0x2ac0948176843b))) (q (q (w 0x55c393417783ae 0x159c11381e503e2 0x19dc36880390bba 0x1ca418b83130c7a) (w 0x121c24283eb0002 0x1dc40bb4157823e 0x1120bbc0110c7a 0x8f44a3859108da)) (q (w 0x132c01686d10e16 0x1c9c1a481770e3a 0x439481e50406 0x6cc0ab40458d52) (w 0x1ca41c4865b0996 0x1aa20abc6770002 0x55e0ab817783f6 0x87e39480010d51))))) (q (q (q (q (w 0x88e18f88ed0c79 0x55c37f81fb0089 0x18f40088176808b 0x121c0228715063a) (w 0x55e022871509c2 0x1bfc54b806b043d 0x1e94022871502ae 0x1b8c25240458e4a)) (q (w 0x55e3f7818a80d7 0x1a420bbc1bb0455 0x11a0c5c04503ce 0xe6c1cb4047840a) (w 0x8ce4df871c8377 0x132c02383770235 0xe6c00087290e4a 0x214a023c4b901de))) (q (q (w 0x8ca077c7290996 0x1c9c022869113ba 0x1ca42658047081e 0x4431e80ef0da2) (w 0x62c39280010dfe 0x11d427b40478cee 0x4f43a68ab3006a 0x187431e8aa10aca)) (q (w 0x24ac39386e90d7a 0x11c33b80450d22 0x1c9400087290996 0x132c023874b0316) (w 0xd639280010e52 0x1c940008b130e51 0x19dc47086d0808f 0x18f4023871d10a6)))) (q (q (q (w 0x114348809b0022 0x1c9400087290996 0x11e01a865b0316 0x18f208dc03901ad) (w 0x1a440b0811b0e96 0xd432d811f008a 0x1bfc33b89c30da2 0x439484cb008e)) (q (w 0x312119c18b0e4a 0xd3c01c808d146a 0x21418b87270c7a 0x19dc119871d017e) (w 0x11c37f89c30da2 0x132c01a865b023e 0x62c39280010e52 0x1aa201ac0450d22))) (q (q (w 0x19b2023c035104a 0x11c39240bf885a 0x3162718724808f 0xda023c0470e39) (w 0x5627b80150122 0x4da01bc20b094d 0x8ac354413783fa 0x404116418b806a)) (q (w 0xd43548101900e 0x88c37f418b8316 0x101c4e185970916 0x2340e787250aae) (w 0x11c33b81610736 0x1c92111c0450d22 0x88e111863d10a6 0x8ce43384fb0eb1)))))) (q (q (q (q (q (w 0x19dc0b0822315fa 0x108c1a780450d22 0x7940ff8727008e 0xd4354865b0316) (w 0x7f4006822c808f 0x5dc01a86a9008e 0xd4354804703fa 0x8b40bb800c808f)) (q (w 0x314023400d83fa 0x12a201ac0350d52 0x18ca023c1ff09b6 0x2a5c37f40c583ea) (w 0x444c186fe82ef 0x133410f418b8d52 0x87e01a871509ca 0x1c5410f818b0c79))) (q (q (w 0x209438e418b806a 0x62c022869111ce 0x1c540bb86d10c7a 0x1c54430818b006a) (w 0x5de3928677006a 0x1ca426485850e49 0x5dc01a87150002 0x87c06a87288317)) (q (w 0x11410787250002 0x1e6a107c2190316 0x1c5439284d1063a 0x8ca111c177006a) (w 0xcec02442338846 0xc740778afd0466 0x88c38e8adb0e4a 0x62c57487270cee)))) (q (q (q (w 0x4e410c80450d22 0xd438a8177041e 0x43944045895e 0xc743924045808a) (w 0x1260bb80350e2a 0x8c402288070d51 0x1240a283b30212 0x1c5402286a9043e)) (q (w 0x8c2024c177006a 0x4bc10f814508be 0xd438a80450d52 0x201a01ac04902ee) (w 0xd439240458212 0x560fa8014806b 0xd2024c42708c1 0xfec01a40ef8f2e))) (q (q (w 0x62e1fa803482ef 0x9aa107c3d90899 0x111401a421f87b2 0x8d61f480348447) (w 0xd20bac3d902e9 0xfe401a423787fa 0x8fe1ff80348477 0xd2122c3f70069)) (q (w 0x112c01a424b887e 0x9562238034849b 0xd20b8c1710069 0x5cc01a425987ce) (w 0x97e406803482e7 0xd2134ca010069 0x1f3c01a426b9516 0x9ce425803484e3))))) (q (q (q (q (w 0x4a213bc9e30069 0x221c01a412987b2 0xa1e2f5803484fb 0x1fc2145ca9d0069) (w 0x125401a429787b2 0xaa62568034854f 0xd2155c80f0069 0x17a401a407180e2)) (q (w 0xab623a885a806b 0xd4c04d81f7039a 0xae62468014839b 0x1a1a163c08d12fd) (w 0x289424342c983e6 0x406080822a85af 0x21e2061c9630185 0x132c4e142e183ee))) (q (q (w 0x13f407642eb8e36 0xb2401c83f30aaa 0x21436687130366 0x24ac32b808d05d6) (w 0x1c6c3a58639007a 0x7fc06a40858d4a 0x212438d892b010a 0x60433940858e32)) (q (w 0x2340f989bf0e26 0x1f8c32b874b0c72 0x270c36680010d4a 0x1c640428001145a) (w 0x35602386a4810b 0x1a7c0ff8ac11445 0xa1a06ac6a501aa 0x59442986cd0d8e)))) (q (q (q (w 0x29a402387130676 0x21437d80d50d4a 0xcec02340d58e32 0xce131803281db) (w 0x1600280e90cad 0x101438386cd0066 0x1c6c339815b1452 0x1bec0778013003a)) (q (w 0x1b3453681768067 0x28a44bb831f0e0e 0x4c00e871b0a9e 0x1c6c00280110c72) (w 0x1c4c0b28013003a 0x1bec06a87190066 0xc7c4bb4005810a 0x178c00e88488067))) (q (q (w 0x1c6404286fb000a 0x143428340058026 0x1c5a01dc03b009a 0x7cc3e04005800a) (w 0x35626f80d0810b 0x19b425484150651 0x14525868c81d3 0xbae11184ba8303)) (q (w 0x284c001818103a1 0x1c64002868d0412 0x1440c868c8303 0xa720e8c71909be) (w 0x31e10481d5018e 0xa761158131100d 0x31e10480c70459 0x8240e984670f11)))))))) (q (q (q (q (q (q (w 0x82417f81d485eb 0x744002868d0e32 0x214438c42f78646 0x1c5c17b84070e2e) (w 0x1c5c38c84db090e 0x1b340ae86c685ef 0x121c3a5831f0df6 0x1c4c33981d10676)) (q (w 0x1c6426d82f70302 0x1c5c38c82870e2e 0x1c5c0ac871a8303 0x1c64002868d0002) (w 0x30a002c1810d4a 0x5663528389119a 0x1c6a0c0c1fb0d49 0x7462658a250002))) (q (q (w 0xbe60bb82f7890a 0xb5a17dc4cb090d 0xb5e17d871b0002 0xe40ac81fb0165) (w 0xc4c366826315ea 0x19cc16b870705f2 0x5661a989448167 0x1bec0088a250069)) (q (w 0x53c0d442d78166 0x7ec0e981db097a 0x44352871b162a 0x12620a7c0b30df6) (w 0x22842df85f30846 0x3432b41a9800a 0x53c24681a906a6 0x1a9433982d7000a)))) (q (q (q (w 0x289405986fb0022 0x53e05986fb0022 0x53e0a787810e25 0x2cc37d80110301) (w 0x5a415b40b3829e 0x26fc0118712829f 0x2bd41f8874b0df6 0x74442986cd0e0e)) (q (w 0x2282011c0b30c72 0x8c33940b38b7e 0x29b4383402385f2 0x19cc45086cd0b76) (w 0x10040bb84070e26 0x1c5a002c0050026 0x1638b800505ee 0x1c5a0b4c1fb0455))) (q (q (w 0x16002868d0046 0x35a011c4cf0461 0x1cb206bc16103ee 0x19f20c0c0011386) (w 0x1e6433041a98002 0x7460f281e910ee 0xfc401c815b02dd 0x1b5c0e8867d024a)) (q (w 0x62400286430302 0x1fc00080130036 0x6060d9867c82df 0x542488aaf01d5) (w 0x4f43a680dd13fe 0x6044fe800b0aca 0x49436186230dea 0x4c00d8643000a))))) (q (q (q (q (w 0x1cb458b807f0002 0x79c0b7807f0002 0x79c03f400b80fe 0x1cb4143872e802b) (w 0x376005807f0002 0x6c03f82e50311 0x91404f40eb8026 0x2041b8416f94ea)) (q (w 0xac06b88590cc2 0xc4c0d182d9051a 0x1b5a06bc16114ea 0x49433e80d7015a) (w 0x3ac0b78723002a 0x6c0c4864301ba 0x2c0bb80050026 0x5603f80010e5a))) (q (q (w 0x540bb8ae10555 0x40c4872d0016 0x2e009801b00fe 0x5616082c507b9) (w 0x2a056c1f30ead 0x1a7206bc4db098a 0x103c023864f023e 0xafc1cf88ff0676)) (q (w 0x1bc41cd80d70586 0x4c09640eb8dda 0x16b42cd82c30582 0x11c34e40eb81d6) (w 0x11e1b286ed0002 0xd9426c83c500d5 0x1b940c8866a80d7 0x1bd4252841b00d6)))) (q (q (q (w 0x1426c8365008e 0x1bc416282c101d6 0x121c37640478dda 0xfc4441827a80d7) (w 0xb0c16082bf0072 0x1b1436e866b01d7 0x1bd4019863082df 0x214a00ec01d0022)) (q (w 0x3b455a403389b6 0x7434e80330c62 0x5242ce873d0dda 0xf8a00ec0130586) (w 0x15e400e86c507e2 0xb0400981490b42 0x5200ec2c3058a 0x19aa019c3b707da))) (q (q (w 0x1bc402386d9003a 0x1bd4000869c803b 0x11e37684cd09ca 0x1bb4009831902dd) (w 0x1ae318804700d6 0xd2404a898b0db9 0x3b616182c10026 0x1b620a4c4070dd9)) (q (w 0x1bb40a489b501da 0x74318806b000a 0x9ec07f857280d7 0x1ac36283f10072) (w 0xb0415f80130cd6 0x122a035c631058a 0x1bb418f81490996 0x138c3ed40ed80d6)))))) (q (q (w 0x4c1cd80ed0036 0x6e0a4806b0dda 0x6c00280471559 0x6e03586ed0292) (w 0x1b740028349139d 0xc5c18e86d901db 0x122416182c1057e 0x1bb4035801d0026)) (q (w 0xafc18e80ec81ff 0x3b624382c30582 0x1d2c2de87e70db1 0xcc0b084cb0b92) (w 0x1ac00986e5076e 0x1bb400d86c507e2 0xce37680ff0802 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(2,1835104),(5,139653010686005),(6,17181450397),(8,5704785945),(9,974901),(10,13208400238713586335823),(11,1026932878649893001),(13,110507831451701),(14,68176633782325),(16,69288058043844768866875206703778045958),(17,1148554807130587296),(18,8117540287063193231493),(20,16912474177),(22,17114800329),(23,1010273924621969205002758537276),(25,1148474535130341417),(26,17181909094),(27,1153060608667033757),(29,188188647669256628425568886788),(30,140192094945305),(34,14966857905),(35,17248821327),(36,9445804951658792001744),(37,16711680064),(42,8052879221495981059276653266616326),(45,37783433323428039880941593),(47,37782658452077358883446825),(48,463926293265309769),(49,11678236816),(51,23576857594766550171230217),(52,31435797845050211751428104),(54,128658230124741),(55,1720513604644421711),(56,17114800230),(57,119697676230340995455664188),(58,1153060608398893261),(59,131403519107230),(60,1157540016085541020),(61,9445804952208547651729),(62,1062977070777835701),(63,1572928),(66,1387164214124322836),(67,139104127500388),(69,1387155418501259283),(73,1531292598487195673),(75,623982230776722281728435617852),(78,17181958296),(79,8634121187518332969165),(83,125906229338245),(84,9445872493555621462068),(86,1387164214124494877),(89,1896084169512755241),(93,32039855021072293331976208),(95,140754468774081),(96,140204713123992),(97,4353823453048090075144),(98,563003285439946777),(99,9445872493006201200796),(103,126035128817725671611801620),(104,140754468700365),(106,139102986543297),(107,1157564209167073333),(108,1736892),(110,1144037463540334645),(111,119857371897885),(113,1391648022542491680),(114,99135754595085519187116040),(115,16980484314),(116,1153060607123529916),(117,35667112099767348011278361),(118,77380439623004444921864271),(119,140754200338534),(121,125357748953229),(125,8032775075258761386484872887418940),(126,9371729704300569567350),(128,17181450428),(130,1153060609472503996),(134,38388006927212796845719605),(136,140754468831389),(141,180757381578499278764184412185),(142,9372067505061565464729),(144,1827028),(145,31133566489232893085515784),(147,15705219276),(148,1400935),(149,3578961117264002359304),(150,1540295950055628870),(151,1121523865665151129),(155,106114684526745),(157,2398346968102019997704),(158,3416373),(160,106114550341785),(167,70126147101307335420960900),(170,1607842244797472804),(171,12581251468755078930464),(172,37783433323421443348201501),(175,309515538777264968923911364633),(177,10957852425724612870180),(179,13134644785966536532009),(180,140750441849008),(182,22065110055969149971275796),(184,1335398),(185,1433702),(186,11678269543),(187,16712015974),(190,31133566489232893085515801),(191,37782916828106973583417380),(194,2109625644956859411388281406128136),(196,139652205051969),(197,15638241382),(199,136904567234713),(203,3394583748519789887508),(205,1441205211434975261),(206,4612235513113439019081),(210,1612345298226176073),(212,17046183976),(215,139103590424764),(218,16980484309),(219,1540199),(221,122610177523809),(223,37782732347153240260419620),(228,10920936402533069692953),(229,864795044451188764),(230,4612172453919945162781),(236,3984960646214058582052),(238,38388006895679900456755229),(239,869290397003915408),(240,37783433332437439971033129),(263,1144045712696524903),(265,136904768495769),(267,1032479775680835256241600561188),(269,29318664973654176039116808),(270,140204444467393),(271,1630311),(273,17114718310),(281,309516445619311716127276867620),(282,130857454583910),(283,15638012006),(285,128108474212454),(287,136904835670118),(288,140754468700341),(290,136904835899494),(291,11953868503918762827780),(292,11953940561512800755716),(293,16040943718),(294,140203773485158),(295,15369609417),(298,16040452198),(300,16040648806),(302,1540287703718486089),(303,10268835942),(306,140754468184148),(307,1638599),(308,140203102093414),(309,140204444270694),(311,7140254967139149959708272107266117),(312,17181958246),(313,129757741351014),(314,99135754595085519656919108),(315,17114341478),(318,140201223045222),(323,16980582502),(325,1081446),(330,9445777922363506688176),(331,17046626407),(334,1153027620096712857),(335,117110941851805),(336,129205234024604),(337,15705260236),(339,9335083942173625352294),(340,9445872502353325260902),(341,129208187142246),(342,37782916774054981961932820),(345,8560284664479895593158),(348,63144577096415981166790625460828184582),(350,8523825231),(355,1261061225534693401),(356,1387137825039949844),(357,37782769249633742184947753),(358,1603340847884836905),(362,1513254010118275088),(368,14020097521897922011165),(369,1008921229187940496),(373,140754602934374),(378,139103523315893),(381,17114800344),(409,14832853180),(416,127558718496969),(446,9298154428528259072029),(452,14295670941),(454,8032096675049588280127517135863814),(468,1319064),(479,4612235514213554462761),(486,292763115588943892),(519,140754468700317),(520,128452869835063674763231274),(522,15906726076),(553,17114669233),(561,136355348521178),(629,14352044320389790793794),(631,14647012050793696116740),(638,3481897),(644,38388006895683748143300637),(648,3350797),(649,14351918195407746891782),(651,10920927395334955802632),(652,76773467956003656060903485),(658,3449113),(662,37783285731457754636795964),(665,14499618272979467206722),(670,3449129),(672,3547433),(675,3416365),(677,3481901),(678,3547437),(684,3547445),(687,38084041293688384998473734),(688,139103590424757),(693,3547457),(694,954846693886558237),(695,3252549),(696,14647012061241271173124),(700,3481959),(701,3514697),(705,14610298737421724516418),(712,229254349103172),(715,3514709),(717,3383639),(721,3514711),(723,14698422429),(730,3514721),(731,10920927395333814951944),(734,3416421),(735,3449189),(736,309521886043803961129003819081),(739,3383655),(741,14130737445697665949766),(747,1711437685778513980),(751,17114710111),(752,1711537191580901429),(759,4612172460518827106333),(760,99135643833548586854195208),(775,11068816619139666149412),(805,125908377215140),(822,140754468831425),(857,125907571876002),(920,12986944727088997072925),(921,3449141),(922,1153060608667033781),(924,2150158270771006118228631549427716),(926,3416405),(927,3481957),(930,25691887514810288246521864),(932,1139547060871864477),(933,140754200207513),(934,3416445),(935,534852968530387177594783252633),(938,3121461),(940,1387141674136125481),(945,1535760461839237140),(949,3449175),(952,15369412773),(957,3383679),(960,15369470133),(962,125908377051289),(963,12986944728738130567197),(964,139101174407316),(967,37783433305411993916112928),(968,136904768659609),(970,37782916774043986845630496),(975,2150158270771006118235229424582662),(977,12617949349),(982,119310501748822),(983,1157524068602740788),(984,1482909),(985,119310501748820),(989,114852565098906732856778781),(991,129757741752521),(993,8449581680390435315910),(995,32644797613784468392681497),(998,1711437685778587708),(1010,140754200232137),(1011,107598235323386772274618404),(1012,1062977070777934025),(1014,1711436584052031539),(1015,3449173),(1017,1157564206682996820),(1018,1117018063993380901),(1027,12953460894),(1028,140754468700353),(1029,129208187396292),(1032,9445872507302671352016),(1034,17181958379),(1037,12953493668),(1039,11363577188362316185625),(1041,16712007873),(1042,16711983297),(1043,16711983320),(1044,93394131737694472273100836),(1049,12544240884268099248148),(1050,1531279404348022804),(1052,102762421346442267177951261),(1053,136346489118793),(1054,136904768561305),(1055,13134568225872584286281),(1057,30528070386099472774201369),(1058,76171514163677233965932569),(1064,139104932921537),(1065,140754200109209),(1067,117110606307481),(1073,1531292599292960788),(1075,309517654655852345188011106340),(1082,1391669462213885960),(1083,9372081002112122069045),(1085,1531277205324603421),(1086,169880721203220),(1087,3394583748519790002196),(1088,2941225),(1090,292185284811039468245077246020),(1095,139648178249752),(1098,99516675235989),(1099,4612172457770383605820),(1101,15301255205),(1102,309517654655852345188011122724),(1104,1603350193733673001),(1106,127558717644869),(1107,1531279404817883209),(1114,13208945181965146710114),(1116,1117002665797935145),(1117,140200685994144),(1119,31133566489239492302905385),(1128,1053962173263806516),(1130,262470492148165809933201719312),(1131,257522057164195006273020002312),(1133,13134568225872584024105),(1136,30528513220557678989090836),(1139,3726625148993387438105),(1141,136903694188608),(1143,1139547060871864533),(1151,193520556695584),(1152,141304223744096),(1153,153933775577095),(1155,10920940906132227260441),(1157,1387144422915121172),(1161,139104932864153),(1162,1053962173800874068),(1167,564532698138107373520033136656),(1169,193520556802127),(1177,1540300899468714071),(1178,188025011970135),(1179,12987070831177568067609),(1182,38387748668292165217738825),(1188,1715904446934171684),(1190,14093884496544365551703),(1192,37783433336941040001056809),(1193,7261736540480787026938862326505542),(1199,16711876801),(1206,267425577257171164430682325012),(1207,17181958319),(1208,1445724208050831420),(1210,1736859),(1219,139652943790241),(1221,35666780080896418228256788),(1222,38387453524891685003911241),(1223,12654997915952409550918),(1224,1153060607526346940),(1229,982954919263072627079889969158),(1230,2393596711475411674342545016012868),(1231,1441220604597878832),(1235,37783433354953239219109968),(1237,445696801891405191128902344756),(1240,12544348973407935045657),(1242,136904768659657),(1247,17181909221),(1249,140754200207561),(1255,35666890770370808653676614),(1257,2393581855287913794138100921344070),(1260,11806353092076122742801),(1261,17047683191),(1263,197368511897668),(1264,8032775075259351722838073734086716),(1267,17114800360),(1268,15237582629114357751895),(1277,140750441807905),(1278,11806353092076122800153),(1279,208915598762044),(1284,881506399096678750456002289700),(1287,4686035998007800537148),(1290,13221798050),(1291,3579091739247865626692),(1293,37783433305411991768399901),(1300,140204713124072),(1304,141303955308608),(1308,5756068766866727477272),(1313,4612235504315198054425),(1317,99516675203221),(1321,1392792),(1322,37783433354946639867125785),(1324,9335174000970422263860),(1325,531481387657257033),(1330,102762421346442267177754649),(1332,16980123800),(1335,13134568225872584187940),(1341,29319587342392406166503453),(1343,35667112162822141646544932),(1344,139652943814814),(1348,136355147104460),(1350,17114341551),(1352,3800484190580992712740),(1354,1351812),(1356,16711852233),(1357,12147990681),(1360,11806353092076122742809),(1361,11678195856),(1362,140754468823228),(1369,1387144422915194921),(1370,1531274456545533977),(1374,141303888199776),(1376,140754468577468),(1377,1148557009912176828),(1382,9187451440589568508040),(1383,1116976276176281621),(1391,37782916796572980434305056),(1393,9187437903399185711240),(1394,11068532868723171999785),(1395,1143983582973763637),(1399,16980582632),(1412,972894627433259077),(1417,17114800357),(1419,1157564758922084476),(1421,16643973223),(1424,228700566265864),(1427,12147916861),(1443,139102785020057),(1444,125908645486745),(1451,76776124651994073097543806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c2e5849700dd 0x1b141f882c50582 0xcc37a801d0036 0x1dec037401b8cd6) (w 0x248c26785ad0dea 0x125c00883490d3a 0x1a7200ec047000a 0x494019c6f5099e)) (q (w 0x16b430088ff00de 0x11c002859b0ed6 0x121426c80dc80d7 0x1b7206eca2910a2) (w 0x4bc0fa8005141e 0x1c437a80010d3a 0x6c0bb87910db2 0x1b644e986dc81ff))) (q (q (w 0x35c36286e50e96 0x244c1f5823f048a 0x4c07f86f101ba 0x6c16182c1057e) (w 0x3fe00d817681bb 0x1212097c3190009 0x1ac18240ff81fe 0xb0c16086dd00d7)) (q (w 0x18c407f804701ae 0x2a023c01301ba 0x2042005c4c709ba 0x15c0ef40d78496) (w 0xc3400240dd80ba 0x52626c800481ff 0x1209fc13f0009 0x1354002416f861e)))) (q (q (q (w 0x64627280048303 0x120d1c4dd0009 0xd9400241d1863a 0x7a6188800483bf) (w 0x12122c4e10009 0xdb4002427b89ce 0x4e609c8004856f 0x12162c3670009)) (q (w 0xda400242d789a2 0xbe61b5800485ef 0x1217ec3630009 0xe4400242db85b6) (w 0xc061c9800485ff 0x1216ec2dd0009 0x51400243098636 0xc2e1ac8004828b))) (q (q (w 0x12186c35b0009 0x4d4002430f86ba 0x4ce0998004826b 0x120a3c1470009) (w 0xed400241438286 0xc661d580048623 0x1218dc3af0009 0xecc002431d8762)) (q (w 0xb8e1cd82e2800b 0xdea190c39b064d 0xe6c19243238736 0x2e26f800a864b) (w 0x3f2012c3150049 0x7bc55040fd80b2 0x4360fa810c864f 0x57a04fc299013d))))) (q (q (q (q (w 0x56c119415f83de 0x30e23f80c28467 0xa6618481450621 0x18c403825508d1) (w 0x80c0ef84a884ab 0x4d4403822a8653 0x3bc48f432b845a 0xcb614386ec81df)) (q (w 0xb0c16082bf13a5 0xd0e2cd825c867b 0x2bba1a2c1d1090d 0xc121a3c6ed07d6) (w 0x173c2d182c30582 0x11fc37283b7002a 0x561a3832d0dba 0x1a740008a290de9))) (q (q (w 0x1a1400a84010ac2 0x56376832d0036 0x121a00dc23b0fd1 0xcb6376823b82de) (w 0x1bd21a3c30b0545 0x8c2014c69d0052 0x132c0144351828a 0xa600a86ed0322)) (q (w 0x99c1344191865a 0x16b42cd812c84d3 0x4b616182c11246 0x1bd2196ca990dd9) (w 0x2ec376847d00e2 0xa3c0298051009e 0x2ea1aac2930522 0x144027835508fe)))) (q (q (q (w 0xa4c148828f00a6 0x221458489ce86ab 0xc5c055879107d6 0x1a1416182c1057e) (w 0x1b741aa86ed008e 0x6460c8832d0d8a 0x1bb433580eb02ed 0xcb436286dd06aa)) (q (w 0x1212196c1910c62 0x644318832d00d6 0xd5436e86ed002a 0x18c2035c2c30582) (w 0x5437880eb01da 0xd2075c06b0db2 0x1ac36c833d08fe 0x12120c8c0bb01db))) (q (q (w 0xaf401942c1880e 0x11b441e86310022 0x101c160806b0db2 0x7441e86308067) (w 0x1bc416084070066 0x7603586d9002a 0x5437883490259 0x1ac36c84850052)) (q (w 0x285c452891e8067 0xcc23688a7134e 0xd2449185af0e7a 0xb0c15f84850052) (w 0xa3c0298051009e 0x1ac36c82930522 0x7436280150de2 0x12740408b268067)))))) (q (q (q (q (q (w 0x16bc39e874d10c6 0x1ac36c83491246 0x11c34280150de2 0x3b4077404788da) (w 0x11c01486dd08fe 0xa3c0298051009e 0x7436282930522 0x642023c03307d6)) (q (w 0xa3c0298051009e 0x7436282930522 0x2ea019c03307d6 0x14c028804f01d6) (w 0x1b141498291051e 0xcc0778047003a 0xa3c0298051009e 0x7633582930522))) (q (q (w 0x1dec03784cb0de9 0xa41a489230b5a 0x543788047003a 0x56376806b0db2) (w 0xc4200ec29d0459 0x2b3c380402985b6 0x11e00a855e8067 0x144a027c0150b05)) (q (w 0x542994051802a 0x1ae00a84ea80a7 0x2782037c0150f3d 0x5403340bb802a) (w 0x3ae00a873880cf 0x2352010c0150041 0x5403940ed802a 0x3be00a82b880e7)))) (q (q (q (w 0x3ea017c015005d 0x1d8c1774015802a 0x12207dc23902a6 0x53c00140498496) (w 0x4b63c28401014e 0xd2c3978423112d 0x7b411e824509ae 0x5dc059867c829f)) (q (w 0x1c1425087910be6 0x2a6c330814f069e 0x135c39785190846 0x2ce36b8723048a) (w 0x3240eb412d825a 0x53e5a488268193 0x9520c8c08d0591 0x95613d8147026a))) (q (q (w 0x81e103813f0459 0x2452147c04104bd 0xbdc1514291861a 0x51c0114293861a) (w 0x874180880700c6 0x51e22988ba8047 0x5a440381310169 0x3411681d5003e)) (q (w 0x1a2427181fb03a6 0x1bf40b08122816b 0x1be401c80b5104a 0x138c16086c90c6a) (w 0x33424340b58cde 0x2d427180cd8462 0x5a605c88068263 0x138c01a80b50262))))) (q (q (q (q (w 0x7f409f822e816b 0x8760ff8aa48263 0x12a456084290521 0x12a2148c7f3094e) (w 0x99c11a429d8662 0x41e08381ba846b 0x210a15cc1251085 0xa441068653022e)) (q (w 0x1c0c33786350572 0x145c29d85bd1142 0xd416086c90072 0x6cc37e815d0c6a) (w 0x45e05a86a10cde 0xa460bd88810349 0x45e08b8b47090d 0x45c381842303b1))) (q (q (w 0xd437c866f02ba 0x1c1401686c90dfa 0x45e05a86a10002 0x1c0215cc2f70949) (w 0x82400e4117822e 0xafe29d817a857b 0x402161c2ff05d5 0x26fc380410183f6)) (q (w 0x22c02a4117822e 0x22e21184a080ab 0xbae207836116ad 0xda177c4290949) (w 0x10a408840378852 0x135c396411185d6 0x5940bf41118222 0x2040ea869685d7)))) (q (q (q (w 0x170c2cb82f1156a 0x101411f8723059a 0xcec4e1870510a2 0x19f425384a90836) (w 0x8fe39781ff0e5e 0xd2166c14101a5 0xb944c3432d89c6 0x5bc0ef83110632)) (q (w 0xbae21182ea8633 0x71c504899b0029 0x107409e85bd0e9a 0x1154252401582fe) (w 0x77c0a483190906 0xd420a4c16f0e5e 0x137c074417f84f6 0x3d400c80f681d3))) (q (q (w 0x19b419980868033 0x72a043c1ff0952 0xb7423040f783f6 0x77e12a831c8397) (w 0x3fc18cc2dd0621 0xd4617f84be867b 0x1563a6805500e5 0x1ce0a1813300c5)) (q (w 0x1b2a099c32f0375 0x283c39041438f5a 0xedc1f687e686ab 0x5140f480d286af) (w 0x2b34078807886b3 0xc5c0018a15004a 0x215c10c814d0196 0x1d2c05581d70166))))))) (q (q (q (q (q (q (w 0xfc54a4079829e 0x75c059807901a6 0x53c055874b062e 0x2ce203883c80f3) (w 0x54c0bb829714fd 0x121424387110192 0x1c1405986d7025a 0x1e60a7872300f2)) (q (w 0x432059c42314a9 0x2c08240c987da 0xf741ce89de8197 0xdfc25d8437133a) (w 0xbea078c98f04ba 0x114c242410d82de 0x98c061414d9176 0x9c20a7c0390187))) (q (q (w 0x2c132429785ae 0xd6e08481ba84cb 0x206a1aec1ff0039 0x5a40bf435f8ee2) (w 0xcae13d832a86c7 0x13e2478491009d 0x41a1b2c2230985 0x1041664107866e)) (q (w 0x51406942cd8156 0xc8418143678612 0x1ee03d82e28643 0x672171c08d0109) (w 0x1f920cec48d0692 0x47c3ca436989c6 0x132c3f2436b869e 0x1ebc0008b1686db)))) (q (q (q (w 0x1a5a1b8c695098a 0x138c265867f0002 0x7441bbc48706e7 0xdee11d868886f3) (w 0x1a5c56181e500d1 0x205446840698002 0x49403482e50703 0xdc401c83f30d2a)) (q (w 0xe041b780d480d3 0xdc4034867f05ca 0x82c52c40698d2a 0x170c2cb8a650c8e) (w 0x17c4130826b06ae 0x19fc0ae80210aea 0xe403486890022 0x8634a860d0cc6))) (q (q (w 0xedc131847f01e1 0x1a2c038823d07e6 0xc7c18b86830d12 0x1a3a034c37706f2) (w 0x1314034c069137e 0x18a2078c6630d2a 0x1a2130c6890022 0x4940a740698996)) (q (w 0x18a4008868902de 0x982034c68b00d2 0x198a0a7c31310a6 0x132c0a7868300d2) (w 0x16f4450406980e2 0x12f421b83dd0b92 0x198c345847f04c6 0xb434183ed076e))))) (q (q (q (q (w 0xcb426589bf0d1e 0x8a0a7c0690cfe 0x3c43148a8d0042 0x19fc0168683029e) (w 0x132c4df868f00d2 0x98c345402185f6 0x171c4a9825c8047 0x1a623f82630b36)) (q (w 0x19fc078c4071045 0x1a0c01086970002 0x4412867e829f 0x1262130c0210d2e) (w 0x26ac1bc426b8692 0x11ec130868f029e 0x69217dc0210d2e 0x98434785a10af2))) (q (q (w 0x1a5c1c2825d029e 0x976345814f0042 0xedc1f6802311ad 0xbec31486630072) (w 0x53c130868f047a 0x198c130868f02ba 0xcb41b9825d06f6 0x8434b80010cfe)) (q (w 0x53e03980048047 0x86436a831311d5 0x441286ac84bb 0x574091832c84c3) (w 0x97401c82610e42 0x19ec00086ad0e1e 0x1c157803a84bb 0x11a01dc193032a)))) (q (q (q (w 0x45401382210002 0x7ac4ec81b3044e 0x1ac248802e808f 0x1afc03886c2805f) (w 0x15c44a4802e80d7 0x143c285851100d6 0x1c157841f009a 0x64c0ca803b07e2)) (q (w 0x56c27e854b02f6 0x2b8c3164007804e 0xd2407586b50d7e 0x7043f6833f069a) (w 0x71c04080090386 0x17d42aa89ff1216 0x56c0cf8211000e 0x27f44ec82210336))) (q (q (w 0x6cc0f582270216 0x5e4023802b004e 0x26008863a800f 0x9e2468423093d) (w 0x123408c83851435 0xbe16e82988057 0xee39180010d4d 0x1192023c0f703a9)) (q (w 0xcbc002404d837a 0x137c043406b805e 0x53e16e814e810f 0x64e16f80410519) (w 0x3520cdc3430b59 0x205206ac2a305ee 0xa8a0e0c2930346 0x68c0e082ff01a2)))))) (q (q (q (q (q (w 0x70417781a3097e 0x1a42dd40d18346 0x68c33641c1907e 0x34432180010c56) (w 0x68c25482930852 0xb7411b82548387 0x18ac0ff81c28423 0x70e06886430002)) (q (w 0x18ac00080c10c85 0x7061db81c08443 0x5d212ac1ff036d 0x12f452981ab02a2) (w 0x29a4110863e82a3 0x6ae08b868882eb 0x88616e840308d5 0x9860fd87a31035))) (q (q (w 0x8ec24381d10311 0xa6609783688527 0x1902004c0090d4d 0x2437e42af9472) (w 0x1e600080788013 0x19020abc15705e1 0x224178417582ea 0x86c00686608113)) (q (w 0xbbe0b08ae70072 0x190c3a581bf0169 0xd436b816105de 0x2541a48196837f) (w 0x214c54c8643016a 0x2b9c3918161037e 0xea40a641978cfa 0x84c0a08146829b)))) (q (q (q (w 0x51e25e814d0892 0x53603f89bf032e 0x2a420a3c4cb028d 0x4bc1b6419782ba) (w 0x4411d8116825f 0x51c025862f037f 0x70a109c4cb068a 0xd140a3804b037e)) (q (w 0x6fc32042ef8996 0x132c1a281470096 0x70431b41bf85de 0xfac08b84230022) (w 0xd44f3823b0012 0xd1410981bf137e 0xd60a3804b0996 0x18dc31a88bf0c4d))) (q (q (w 0x2401a80210c5e 0x8ec4df814703a2 0x5f20dfc0710996 0xf437c86c902c2) (w 0x2403881bf0022 0x840a3804b03a2 0xd4265823b137e 0x15c41c68304806b)) (q (w 0xc42ac85a3038e 0x6e40d88421083a 0x76409185d10b9e 0x58400981a50522) (w 0xd4243403184c6 0x4436440358996 0x4bc01a41238c5e 0x19040088702806b))))) (q (q (q (q (w 0x33e04680ce825f 0x128401087b1055d 0x11d441485f31566 0x5741df84230b7e) (w 0x190431d81ef1142 0x18bc4df862707e2 0xb401a81470096 0x8626582710182)) (q (w 0x132c25f82e506b5 0x44010417d806a 0x22010c1470096 0x6ac3378161137e) (w 0x51c0be84cb0042 0x17c00a8b20834b 0xfc40d28b130012 0x1ad433781250072))) (q (q (w 0x8431a81ab0c2a 0x48c097807103de 0x12c26580c102fa 0x260168035028e) (w 0x1be425f837f00c1 0xb436484cb04e2 0x1d2c26589bf0dfa 0x482004c0090996)) (q (w 0x132c25f800905d2 0x8241aa87228013 0x12c0cb801d03ca 0x1c3a00ac00900f2) (w 0x1c240ce801d0412 0x1e402580150e22 0x82404b40158012 0x1b5c0a1801d03ca)))) (q (q (q (w 0xc7c08b804b002a 0x24243874b00f2 0x8645f8722802b 0x2d2016c0090e21) (w 0x1d2c38240358e96 0x2401a804b0002 0x21dc175872e806b 0xfbc00484e309ae)) (q (w 0xd401086d680bf 0x1c8c02f8853005a 0x28c400a40218012 0x24010802300f2) (w 0x2e440380cc802b 0x4025802189c6 0x6a40254015802a 0x5600a80090042))) (q (q (w 0x474244402d865a 0x5dc016804b00f2 0xd1200ac009002a 0x5fa00ac015048a) (w 0x108c0e6402d900e 0x63c096811c806b 0x12c00084850912 0x2400a84010042)) (q (w 0x8601c813a802b 0x7bc09280010cfa 0x1cbc0c48a990dae 0x26fc122840115de) (w 0x2400a80010c86 0x19f401c851680bf 0x1b5c32185670a7a 0x400a81891532)))))))) (q (q (q (q (q (q (q (w 0x2410c805f0076 0x49406187108077 0xe43978149050e 0x62454c86d70c86) (w 0x17e0048001002a 0x1c600482450525 0x190c038832700bd 0xec0048001002a)) (q (w 0xee00480010cfa 0xbd401181f30435 0x198436b803902ba 0x444391823f0cfa) (w 0x24321872f104a 0xec02584e3002a 0x4640f9811a80bf 0x2d4534825c80e3))) (q (q (w 0xec025801511ce 0x138c080407980be 0xec02580790046 0x208c17a884480f3) (w 0x5453486d4812f 0xb0401d804b00f2 0x1e601d804b09c6 0x30601d80f10095)) (q (w 0x18bc23d893d0c6d 0x1e432082870182 0x17e33d805f002a 0x12c03cc01514d1) (w 0x17e02f80c18076 0x1c82038c15b00e1 0xec025805f104a 0xec043804a8187)))) (q (q (q (w 0x12a02fc05f0186 0x1c82043c03b0532 0x26fc01d804b00f2 0x1e601d804b09c6) (w 0x8a061c0c10cf5 0x190432f88e7040e 0x8a066c4e3002a 0x3340e188e705ea)) (q (w 0x1e406183c1002a 0x12c02f816f016a 0x25c01140cd8076 0x540ba83c111ce) (w 0x17c0b780b500f2 0x30c066803b0096 0xec02584e3090e 0x1e406086d480f3))) (q (q (w 0x12a02fc05f010e 0x2ca03cc03b12be 0x1b3a043c05f03f2 0x5bc05a8087137e) (w 0xec02584e300f2 0x1b5c24680150c5e 0x34326800900be 0x1e601d804b09c6)) (q (w 0x21e0fc802b0d95 0x138c043800d0c99 0x54317803b0096 0x2436b805f00f2) (w 0xae0fc802a80f3 0xec02580f100f1 0x534080802280f3 0xec025805f09c6))))) (q (q (q (q (w 0xec411804a810f 0x5740c28710812f 0x5dc33e83b70072 0x2d411e809707d6) (w 0x209439180870476 0x138c00a80090c86 0x21e03c803b0096 0xcaa04bc1f902b1)) (q (w 0x2ce01d804b03ca 0x9e413182070ca9 0x81c32240c18072 0x170c2bd80970182) (w 0x138c0118423107e 0x21c246803b0096 0x8f40bb83eb00be 0x108c3e3409780f2))) (q (q (w 0x5dc03c805f012e 0x25444d8744812f 0x81c52186588183 0x19d401c80c10046) (w 0x12c2718401012e 0x2cc043848d0076 0x138c242807900be 0x196204bc03b0096)) (q (w 0x8ec05a40b3801a 0xec02584e3012e 0x2cc0cd8936812f 0x17c04b84e3070a) (w 0xec0258825010e 0x12c412870900f2 0xec025832d0076 0xec196804a8167)))) (q (q (q (w 0xd2421185c08183 0x21c04b848d00f2 0x30e060805f0166 0x16fc53781531035) (w 0x21c24684990be6 0xec02580c100f2 0x33602f80b30846 0x19541c280610ca9)) (q (w 0x1e405980c1010e 0x17c04b80cd069e 0x12c06180b5053e 0x32401140618076) (w 0x2cc06083b700c2 0x17e043807900be 0x30452d89bf0c75 0x1e401d804b09c6))) (q (q (w 0x54004888f0c6e 0x1d34077400980be 0x562d2859d0ab2 0x40201dc8070261) (w 0x7e410b404b84f6 0x1cb202fc15d0846 0x44c03740618012 0x1e610c80f680df)) (q (w 0x632043c27b005d 0x5c405c81db0542 0x22a04bc1fb02e6 0x164166408b83de) (w 0x2ce004865c80b3 0x84418c40b5827e 0x47c1e640c181fe 0x2cc0b481368187)))))) (q (q (q (q (q (w 0x33616280b28193 0x12052c0a50165 0x1fa077c3111502 0x4e405940f18002) (w 0x21604d808481ef 0x7d4088ca0f0e19 0x1aac395827b0227 0x2c03080010012)) (q (w 0xd60b280348237 0x19e208ec29700c1 0x16412f41218012 0x2c605880b280b3) (w 0x1d62091c0010d55 0x9ec01d40e381c6 0x8e01186928077 0x4b604a82ad10fd))) (q (q (w 0x38c113847512e1 0x15609e8054825f 0x35209bc0090c7d 0x2409181a3043a) (w 0x18206ac0d100c2 0x2ca068c0d101e2 0x68c404413b840a 0x35606a830d01a2)) (q (w 0x4f6047808d0d11 0xfb41db80690e19 0x2409180610586 0x26c470867880d3) (w 0x2406a872b03ee 0x4fc00680b2827f 0x1a600486d300d2 0x163c00488350da5)))) (q (q (q (w 0x3d40fe8122827f 0xc3c17f833700c2 0xb0c1f6827481eb 0xb3c2d3812300c2) (w 0xc3c38680f5063a 0xcc04d80b30272 0x1a42b9813f0102 0x24369823d05d2)) (q (w 0x9ec0918abc80d3 0xd4403040f58012 0x4e600480f50246 0x27209fc96f00c1) (w 0x24091806101ea 0x50e07a84bc813b 0x2409180610882 0x48c0a18060828f))) (q (q (w 0xad43a741438012 0x1cc0a780290602 0x3d418481430892 0xb6c04e812300c2) (w 0x4e400481471512 0xc4369409d843e 0x187c35f83ef013a 0x35439586ab03d6)) (q (w 0x9c400486790e1a 0x24091806101ea 0xaac04f81268063 0x1aca04ec34104ce) (w 0x4030412782e2 0x50e1b080b28273 0xaf202cc31500b1 0x424077414789be))))) (q (q (q (q (w 0xb7c02640ef800a 0x2cc13d800c809b 0x42601d80b2801b 0x2436983f30e3d) (w 0x2417284628293 0x92c036414d8292 0x22e40a68235079e 0x1b60a483eb0012)) (q (w 0x53603683eb1369 0xc8c54481fd0829 0x4120a7c4970576 0x53435584df03fe) (w 0xe2405941598272 0xc1a0b4c72b0056 0xe140b48023002a 0x187c35f89db0e1a))) (q (q (w 0x56439580610c7e 0x13412f4015829a 0x6e231801a809b 0x1340a780250005) (w 0x17b43bd894d086e 0x6c38f81710f9a 0x8c0fa848d07d6 0x54172870d00b2)) (q (w 0x18403681390d56 0x560a681590e56 0x3ba00dc2e30045 0x4e4355827b0422) (w 0x534036801501fe 0x13613d80c0804b 0x1b400a82dd0049 0xb9423187be802b)))) (q (q (q (w 0x53400a83ef0e3e 0x2c05f401580da 0xb22005c0230e56 0x9620d849f0eaa) (w 0x56c02e81cd0211 0x11a420d8427041e 0x17616e827b0442 0x36c14480190085)) (q (w 0x2cc19d823903fa 0x165c04982f105e6 0x56c0fa881f0aae 0x17440381bd026a) (w 0xf6c4f4401985ba 0xe144d8898b0b1e 0x64246847b0692 0x18fc019821f0e1a))) (q (q (w 0x4e403f806107d6 0x6601180150e02 0x1419780450529 0xb740a28309005e) (w 0x2c00c811304f6 0x4e403f806107d6 0xd7c01180150e02 0x2e004813900fe)) (q (w 0xf441e781711429 0xc72017c4630033 0x283c13d821105ba 0xf4c3b8802303ea) (w 0x64216872b024e 0x1c040178331066a 0x1aac00a80610e1a 0xfac00580090272))))))) (q (q (q (q (q (q (w 0x3f40de82288017 0x3d200cc01304be 0x42c0b6402f818a 0x254017822d03ea) (w 0xbc00c863e805f 0x6bc39587010da6 0x643c080228033 0x2c09c86ab1172)) (q (w 0x3ec1e74019802a 0x9404d835304e6 0x18424683530136 0xbe0fe80b2804b) (w 0x8c38081e5004a 0x4e4355801903f6 0xfac00a800b1172 0x137c03a82a68033))) (q (q (w 0x541f580190e56 0x2c09c86ab1172 0x1d24254400b8012 0x137c01b84df0416) (w 0x5443d87008033 0xb242ab85970012 0x31439580190166 0x5438080bd0066)) (q (w 0x9600481390d56 0x152c0d6860f01b9 0x2cc2aa81310076 0x7d42118035039e) (w 0x9406a872b04f6 0x4e4355803302c2 0x2438f80150e02 0x1caa012c0bd0016)))) (q (q (q (w 0xd2405980198032 0x137c06340378696 0x66011872b0032 0xee0708895008d) (w 0x46404781570e19 0xdc0b8803b0166 0x1aac0fd87010656 0x1c7c1f780250046)) (q (w 0x18409c80150016 0x46c00e40258012 0x1c040fe8a9b0046 0x18fc09c86ab002a) (w 0xb201bc009004a 0xee38680b9141e 0x283c39584df06b9 0x35401d872a8087))) (q (q (w 0x137c395403b8086 0xec0f281f7003a 0x1aac05980610e1a 0x18fc00a87010272) (w 0x5601b8009004a 0xdc00a80970045 0x1c7c1f780250c7e 0x4e400580090d56)) (q (w 0x97c50a81928017 0x5c452587b303ae 0x177c3c3401587d6 0x12bc55e85910b5e) (w 0x8e413883530446 0x78a012c2770d56 0x41c1ca8063034e 0x2c2578abd06ca))))) (q (q (q (q (w 0xee0058271006f 0x9c455e80b90375 0xec021c4c3095e 0xfac00a80250326) (w 0x1e52012c00b0446 0x1c7a01dc11f06a6 0x116401d8423079e 0x134c35583eb035a)) (q (w 0x684112403b8016 0xeec0c381b10822 0x15bc27780510492 0xb54247858d0b12) (w 0xa9404c838701da 0xbc404487870e62 0x15ac3f785b505da 0x17e42f985f50bee))) (q (q (w 0x119420d84a10bde 0x1afc1f580650076 0x47c1a982230c3e 0xee00584d30d56) (w 0x9c401d80370085 0x7e4136828104fe 0x1eb400a800b0446 0x2c13e80250612)) (q (w 0x9607c80b2802b 0x561f780150291 0xa8a01bc07b08c1 0x94c201880b013e) (w 0xb5c030403b85ca 0x11625e80608087 0x1c02023c2010165 0x12fc03040518012)))) (q (q (q (w 0x2c45c826880bb 0x514035400b8076 0x18e07a830905ba 0x52411e816302f5) (w 0x2ca032c71f0da6 0x794105816514f6 0x2435f406b88ee 0x1d617f806080db)) (q (w 0xa5a03dc0090e55 0x22616b80bd02a2 0xf2047c10d00c1 0x4940008061079a) (w 0x25600080610112 0x226000808900c1 0x1b405d89030ae1 0x11d420f874d0a4a))) (q (q (w 0x38c09785650ace 0xf40f381b3064e 0x224092800100c2 0x22603d80950122) (w 0x30a04ac0090da5 0x18401e80b3011a 0x22400882650002 0xf410c80d0807b)) (q (w 0x14ec003403d8112 0x2423140078aca 0x25e00481048113 0x32a024c18b0091) (w 0x7d417540998012 0x2ee0fa8232813f 0x77a05ec1f7019d 0x7c41b540bf84f6)))))) (q (q (q (q (q (w 0x1560fa80548183 0x18200cc0090031 0x134c03040c5898e 0x32e1118060818f) (w 0x182067c44100c1 0x132c03040d1849a 0x3760c0806081b7 0x182071c30100c1)) (q (w 0x130c03040ed8982 0x3be1ba80b280c3 0x2ca051c0a30165 0x83405940f98416) (w 0x2be05780b281f7 0x2ca050c0a10165 0xbe405940fd861e 0x2ce15b80b2820b))) (q (q (w 0x34a05bc0e1016d 0xfe145803f0142 0x28605280cd0605 0x72a068c0d10089) (w 0x3e425540d3846e 0x12aa070c33b0696 0x212077c0f901de 0x3bc41c85990ab2)) (q (w 0xa8c06a84df0862 0x2426f82a90e3e 0x3be04a802300a2 0xa8c26f82091581) (w 0x3e425340ef81de 0x42621484df0136 0x1cfc1e3806b0039 0x18fc08488330b2a)))) (q (q (q (w 0x239c11e80e10fea 0x8c38f87010cf2 0xfac39a80090552 0x35414d824b006e) (w 0xde26f80ef0852 0x26c035c0f90039 0xde01b809481c3 0x25b431f834b00d5)) (q (w 0x2438f870111ce 0x226c20d80d509be 0x1c04070803280d7 0x1ae035800909be) (w 0x1ac0ff83330955 0xaa424b801909be 0x48404a803709be 0x640ff80988033))) (q (q (w 0x8c1048096806f 0x1cd4054406b89be 0x137c00c803703fe 0x640ff899101ce) (w 0xc94142401989be 0x9442308259003a 0x2406b82a30862 0x7611b80d509be)) (q (w 0x7416c821d0545 0x3a400c800309be 0x137c14e401982e2 0x7c2b640198032) (w 0x6200ec1d30f12 0x123452a401983fe 0x1aaa01bc72b026e 0x26600481370022))))) (q (q (q (q (w 0x2418580690e01 0x38c2f9802680d3 0x3fc00d80050e66 0x4dc0968701019a) (w 0xfbc403821106c6 0x22741f5867908d2 0x2a240b281f50826 0x9ec15d841b0676)) (q (w 0x1cac025802305ba 0x9e004871f01aa 0x7dc054c12d026d 0xc2c07e80630e02) (w 0x8c20d833b004e 0x354004872b0096 0x18c0548700804f 0x9c044803b03ea))) (q (q (w 0x106c19d804b0046 0x9e06a80090e56 0x21f4031c2c90cf1 0x12c01140a98136) (w 0xc2c07e87010152 0x2a6004833b0112 0x35e19780f500b9 0x12c38f80690045)) (q (w 0x35c09180270152 0x19e2034c0f50012 0x7d40b2889d07e6 0x9c369804b0046) (w 0x1c7c20d833b0246 0x2439580690112 0x2a24209804501aa 0xaec00480f500d2)))) (q (q (q (w 0x1a60088050804f 0x752012c0f30049 0x2c607d80a98162 0x28206bc13b0951) (w 0x31c0224025804a 0x31c11840e18196 0x33c02240e3837a 0x51413d800481df)) (q (w 0x28e05181d4800b 0x28a079c0090e3d 0x29401240a380f2 0x8b2012c0cd03d2) (w 0x3fe05a80dd005e 0xa403a80ef0545 0xc407940298636 0x57421180648063))) (q (q (w 0x2435586790366 0xfbc0aa406581e6 0x2a2406780d31142 0xc4407e8105004e) (w 0x57407b830905ba 0x92013c0f50366 0x9c0328117008e 0x24355867901ea)) (q (w 0x3dc07980310046 0x2cc07d84a8804b 0x8c004872b1202 0x4da012c0250062) (w 0x10c0144027807a 0x26405480508053 0x9c0118047004a 0xb9a012c07f004a))))))))) (q (q (q (q (q (q (q (w 0x8a032c05d00ea 0x17c15f40318062 0x17e079815d06a6 0x17c00ac01501e5) (w 0x1fc01280090366 0x1caa012c03100a2 0x4dc012800901aa 0x9603f80510022)) (q (w 0x33c01482fd068d 0x7a4022813f00e6 0x8a014c0250086 0x2c6c1ef4027804e) (w 0x16ec2e38045086e 0x4741f783b71142 0xc607980430012 0x10c11d83290e55))) (q (q (w 0xa40188025004e 0x3fc012c12100fe 0x9406e823a804f 0xac414180168053) (w 0x294050831106b2 0x5e06680b503d2 0x24a018c03501e5 0x8a01ac5570b2e)) (q (w 0x1cac38081010062 0x9c01280dd0012 0x236c07040298052 0x10e1b1863e8063) (w 0x76a02fc029004a 0x1cfc018407383f6 0x19e4011801b0aaa 0x1cac02f80f30846)))) (q (q (q (w 0x4040128029004e 0x8ba013c02501ba 0x1da014c0b5005e 0x114116822b026a) (w 0x940ff802501ba 0x90c0334025804e 0x6540cf82ed02f2 0x15043f7899f0332)) (q (w 0x17cc08a856b0a9a 0x22c0608adf0bf2 0x6cc1a4842303de 0x94079807b02ba) (w 0x9e090807f00a2 0x152c39985f50bc1 0x78c0c18ae50a92 0xfbc0658061020e))) (q (q (w 0x94079809f0846 0x37a018c07f0046 0x6540c181e30672 0xd3c04585f90a9a) (w 0x3cc21181b3008e 0x2c9c0ea80b9004a 0x2ac0eb815300fe 0x1ec09b8031004e)) (q (w 0x3c12340278242 0x13c0cc81670ade 0x15941a685470b7a 0x57c239879500da) (w 0x57421181ef064e 0x44079805b0366 0x9c03f8025024a 0x21ea007c12100f6))))) (q (q (q (q (w 0x129a013c5570b2e 0x3140a180e70276 0x3c06280d7001e 0x11e04d80c28063) (w 0x6d425280ef11dd 0x144027c0c50012 0xc40128023008e 0x172018c07f001e)) (q (w 0x2e412080250266 0x3c06281370062 0x31410180968063 0xf4008802300a2) (w 0x484018800f00fe 0x5040718aa2801f 0x3c018c0c7027e 0x12a40a180e680a3))) (q (q (w 0x40c03b405b894e 0x11402e822d0456 0x137c02d405f805e 0x19e007806181f2) (w 0x153c2e388b50089 0x4c1db863f0322 0x19c00484df07de 0x8c028800f01e6)) (q (w 0x27c39540458242 0x138c02f405187de 0xd3c05d405180a2 0x11402880090e56) (w 0x3cc011812107de 0x1ca012c00f004a 0x9400780458252 0x94070800e804b)))) (q (q (q (w 0x9629182c6801f 0x403f806100f5 0x3a43804051801e 0x186088800e80bf) (w 0x8c028800d03ea 0x24007800100fe 0x4c499870c80cf 0x3c3e685ed0b36)) (q (w 0xa2009c0f303ea 0x17142a085b7035a 0x59443a87588053 0x59a036c1f50072) (w 0xe403684770052 0x2540a48017026e 0x2d413d80cd067a 0x403f87010026))) (q (q (w 0x1440798121001e 0x4e00480670046 0x3cc06a80270109 0x5e03d80230026) (w 0x403f81ff00bd 0x2400b807b001e 0x15640c88042802f 0x22840f085c5069e)) (q (w 0x3cc0f9800100fe 0x442013c00f091a 0x2b2014c00f03e6 0x3cc17085f90ab2) (w 0x1ecc1464043801e 0x52402082df0472 0x219c12f83c907d6 0x18fc014804308ee)))))) (q (q (q (q (q (w 0x17cc2ac85bf0322 0x3c170834f0bf2 0x3cc21181f302ca 0x4841b18029804e) (w 0x1fc0118013002e 0x241a020c00f0002 0x1c0402680950292 0x17cc24f87bb0676)) (q (w 0x6c2aa873309fa 0x9c0148041026e 0x594000807f0242 0x108c011801303e6) (w 0x3c00b848d01e6 0x28c03f40138012 0x5e009800f0002 0x403f81470025))) (q (q (w 0xe14137401b801e 0x1c0402c80950e1a 0x7841e5846f00c2 0x19e40ae801512a2) (w 0x17dc2cd85bf0b6a 0xd3c24e85ed0be6 0x1ec211848d03f2 0x3cc00480170036)) (q (w 0x3c000807f0026 0x137c00e805a802b 0x71403d820900d6 0x3c000807f0026) (w 0x24d43864017802a 0x2413585ed0b36 0x5c24680f30846 0x2a4380401b801e)))) (q (q (q (w 0x1fc00980790036 0x600780090002 0x3c004802b0e19 0x5409b80170002) (w 0x24091800e8003 0x600980010096 0x73a007c1130045 0x62c04e401390ea)) (q (w 0x1dc400040158002 0x6e2168000802f 0x200ec3d50001 0x10cc000402784b6) (w 0xae12b80008053 0x2020c4030001 0xf4c000404382d6 0x13612780008097))) (q (q (w 0x2028c7bf0001 0x1f400040598f86 0x17e3c2800080b7 0x2030c64b0001) (w 0x1240004067814e 0xee01d80008093 0x2035c0890001 0xf435540018016)) (q (w 0x2bc190400b8c7e 0xa415c4027804e 0xf6184803e8053 0xb612f80570059) (w 0xa2a01fc0dd0201 0x4ec06c405780ce 0x5406c4067802a 0x1b4031802e80db))))) (q (q (q (q (w 0x2c43185990ab2 0x8c00a80330e02 0x3f419a80be80db 0xb7402680491512) (w 0x1b4005823704f6 0x155c2cb80930046 0x1c0433c815b103e 0x8c0fa863f002a)) (q (w 0x283c07040498e56 0x1c0401181f50e1a 0x154003404d802a 0x134003c6ab0366) (w 0x5438086bf0c3e 0x136011867902b6 0x12a01ec1450079 0xf405b802b003e))) (q (q (w 0xa3c1b38237002a 0x7e024872b009a 0x7c015c1230239 0x1c0200fc72b009a) (w 0x3840fa80150222 0x187c00380230e56 0x1cac00a87010d7e 0x1e011867902b6)) (q (w 0x18fc01980390e89 0x56c36980150e02 0x7c01681f50cf2 0xac00380230e56) (w 0x6600c8007800e 0x1aac0238067000d 0x19e400a87010032 0x1d4544401f8046)))) (q (q (q (w 0x240401480d100ba 0x1c00f80190246 0x206c021828a800f 0x15c31f4019800e) (w 0x1c0400c86ab0022 0x1e0048007002a 0x92008c02f036e 0x4431f8023017a)) (q (w 0x1c02280158e56 0x114419a80ec8033 0x31c028805900d6 0x27ec1d1401f862a) (w 0x164167845708b6 0xe142fb85b500a2 0x8c0fb834f0bae 0x29ea00fc315003e))) (q (q (w 0x7dc1a787ed02b6 0x1c0443d87ef0be6 0x9840118679003e 0x87c00c80110e1a) (w 0x66004872b000e 0x1c0409e803500c5 0x44011803b0c7e 0xdc20d805a803f)) (q (w 0x1c04008804103f2 0x7c01f803b003e 0xcbc1be401f8032 0xb7402082b3000a) (w 0x641848011010e 0x7c003803b043e 0x95400c82990e56 0x6c3364005800e))))))) (q (q (q (q (q (w 0x9c001401189be 0x56c0fa80128007 0x221416880ea8027 0xc8400182390296) (w 0x1ba001c00704c6 0x273c3c782d105a6 0x10ec21c80030676 0x98c1c2898d0a5a)) (q (w 0x20404180910e1a 0x7d401c883b0026 0x18fc3698679091a 0x1430f86bf0e56) (w 0x19e2001c00708f6 0xc31f86d300e2 0x269a001c0050046 0x4e212834d05a2))) (q (q (w 0x774284810f0429 0x4c029855b0192 0x2634296843b0872 0x7d441d8263070a) (w 0x1cac369870d091a 0x86400180230d7e 0x1c04003847b000a 0x3c39540038022)) (q (w 0x52001c0110006 0xe00880030062 0x21d4031400d801a 0x19e401c88b902b6) (w 0x18fc04680050da6 0x160038023001a 0x24002800306c5 0x16078800384c2)))) (q (q (q (w 0x72006c00300fd 0x2c011400f802e 0x4da005c0030012 0x5c030401180d2) (w 0x15040e440138016 0x840904015800e 0x7bc09280130da6 0x3400580b10e56)) (q (w 0x6cc0f6812a802f 0x1b4c0908039001a 0x4dc00480170026 0x5c008800c802f) (w 0xb94035800e8023 0x542be80e50472 0x340d980010016 0x1b4c38681210072))) (q (q (w 0x1404780070026 0x23c31f40018022 0x600880050002 0x1a431f80db00c9) (w 0x3400280110002 0x19e441d82ca8003 0xec369870d04c6 0x1c01180090d56)) (q (w 0x16004872b0006 0xe00180f1009d 0x4001805f0009 0xe09480068003) (w 0xc0f1800112e9 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h120 h123 h125
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u93 Z1532 93),(R u120 Z2684 120),Z3883⟩,⟨Z440,Z1849,Z3095,Z4020⟩,⟨(R u75 (R u71 Z736 71) 75),Z2158,Z3339,(R Z4137 u60 60)⟩,⟨(R Z996 u28 28),Z2383,Z3663,(R Z996 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1628 u28 28) u64 64),Z2770,Z3935⟩,⟨Z477,(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64),Z4070⟩,⟨Z775,(R Z2270 u107 107),Z3432,Z4156⟩,⟨(R u7 Z1149 7),(R (R Z2458 u44 44) u64 64),Z3721,(R u7 Z1149 7)⟩⟩,⟨⟨Z185,Z1728,(R u120 Z2834 120),Z3958⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 (R u7 Z1971 7) 37),(R (R Z3262 u95 95) u123 123),Z4099⟩,⟨Z801,Z2333,Z3515,Z801⟩,⟨(R u57 Z1244 57),Z2541,Z3780,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z332 71),Z1765,(R u120 Z2906 120),Z3979⟩,⟨Z652,(R u120 Z2057 120),(R u120 Z3307 120),Z4118⟩,⟨Z879,Z2365,Z3613,Z879⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z2618 u19 19),Z3835,(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1539,Z2700,Z3897⟩,⟨Z447,Z1867,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4025⟩,⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z2194 u11 11) u41 41) u44 44),Z3353,(R Z4141 u107 107)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2392,Z3689,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1653 u92 92) u95 95),(R u120 Z2781 120),Z3942⟩,⟨Z481,(R u37 Z1911 37),(R (R Z3207 u122 122) u125 125),Z4074⟩,⟨Z779,Z2276,Z3437,Z4161⟩,⟨(R u71 Z1171 71),Z2481,Z3746,(R u71 Z1171 71)⟩⟩,⟨⟨(R u22 Z261 22),Z1735,(R u120 Z2841 120),Z3965⟩,⟨(R u75 Z576 75),(R u101 (R u71 Z1997 71) 101),Z3293,Z4105⟩,⟨Z808,Z2341,Z3530,Z808⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2566 u58 58),Z3786,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1814 u67 67) u97 97),(R u120 Z2910 120),(R Z3987 u84 84)⟩,⟨Z675,Z2117,Z3317,Z4122⟩,⟨Z899,Z2369,Z3618,Z899⟩,⟨Z1512,(R (R Z2641 u113 113) u123 123),Z3866,Z1512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,Z2722,Z3915⟩,⟨Z454,(R u37 Z1879 37),(R u57 Z3111 57),Z4029⟩,⟨Z764,Z2262,Z3380,(R Z4146 u107 107)⟩,⟨(R u22 Z1089 22),Z2411,Z3708,(R u22 Z1089 22)⟩⟩,⟨⟨Z157,(R (R Z1657 u92 92) u95 95),(R u120 Z2793 120),Z3949⟩,⟨Z485,(R u101 Z1932 101),Z3230,Z4079⟩,⟨Z790,(R u105 (R u101 Z2307 101) 105),Z3452,Z790⟩,⟨Z1187,Z2485,Z3760,Z1187⟩⟩,⟨⟨(R u7 Z315 7),Z1751,(R u120 Z2888 120),Z3970⟩,⟨Z583,Z2022,(R u120 Z3298 120),Z4109⟩,⟨(R u83 (R u65 Z849 65) 83),Z2346,Z3564,(R u83 (R u65 Z849 65) 83)⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R Z2589 u113 113) u122 122),Z3792,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u7 Z344 7),Z1825,(R u57 Z2922 57),(R (R Z3991 u84 84) u107 107)⟩,⟨Z694,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3322,Z4128⟩,⟨(R u91 (R u83 Z958 83) 91),Z2373,Z3645,(R u91 (R u83 Z958 83) 91)⟩,⟨Z1516,Z2657,Z3875,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1606,(R (R Z2748 u113 113) u125 125),Z3925⟩,⟨Z458,(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z4065⟩,⟨Z771,Z2266,Z3386,Z4151⟩,⟨(R u22 Z1102 22),(R Z2434 u107 107),Z3715,(R u22 Z1102 22)⟩⟩,⟨⟨Z161,Z1712,Z2817,Z3953⟩,⟨(R u91 (R u75 Z525 75) 91),(R u101 Z1938 101),(R Z3234 u64 64),Z4089⟩,⟨Z797,(R u105 (R u101 Z2320 101) 105),Z3508,Z797⟩,⟨Z1199,(R u57 Z2493 57),Z3764,Z1199⟩⟩,⟨⟨(R u71 Z321 71),Z1755,(R u120 Z2900 120),Z3974⟩,⟨(R (R Z625 u5 5) u29 29),(R u120 Z2049 120),Z3302,Z4114⟩,⟨(R u22 Z869 22),Z2356,Z3570,(R u22 Z869 22)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2594,Z3824,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1842 u44 44),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R Z3996 u60 60) u84 84)⟩,⟨Z704,(R u105 Z2145 105),Z3328,(R Z4132 u107 107)⟩,⟨(R (R Z991 u19 19) u28 28),Z2377,Z3656,(R (R Z991 u19 19) u28 28)⟩,⟨(R u22 Z1520 22),Z2676,Z3879,(R u22 Z1520 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u93 Z1533 93),(R u120 Z2685 120),Z3885⟩,⟨Z443,Z1857,(R (R Z3099 u122 122) u123 123),Z4022⟩,⟨(R u71 Z740 71),(R Z2169 u122 122),Z3341,Z4138⟩,⟨Z1023,Z2385,Z3665,Z1023⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1629 u28 28) u64 64),(R u22 Z2771 22),Z3937⟩,⟨Z478,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3199,(R Z4071 u107 107)⟩,⟨Z776,(R Z2271 u107 107),Z3433,Z4157⟩,⟨(R u83 (R u71 Z1161 71) 83),(R Z2459 u64 64),Z3722,(R u83 (R u71 Z1161 71) 83)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1729,(R u120 Z2836 120),Z3959⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4101⟩,⟨Z802,Z2335,Z3524,Z802⟩,⟨(R u57 Z1245 57),(R Z2562 u58 58),Z3782,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1773,(R u120 Z2907 120),(R Z3981 u84 84)⟩,⟨Z663,Z2059,(R u120 Z3308 120),Z4119⟩,⟨(R u22 Z881 22),Z2366,Z3614,(R u22 Z881 22)⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R Z2619 u19 19),Z3841,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1542,(R u37 Z2703 37),(R Z3899 u84 84)⟩,⟨Z450,Z1869,(R (R Z3103 u92 92) u123 123),(R Z4026 u107 107)⟩,⟨Z758,(R (R Z2195 u11 11) u44 44),Z3372,(R Z4142 u107 107)⟩,⟨(R u93 Z1067 93),Z2394,Z3690,(R u93 Z1067 93)⟩⟩,⟨⟨Z141,(R (R Z1654 u92 92) u95 95),Z2784,Z3945⟩,⟨Z482,(R u37 Z1912 37),(R Z3208 u125 125),(R Z4076 u60 60)⟩,⟨Z780,(R u37 Z2278 37),Z3439,(R Z4165 u60 60)⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2482,Z3756,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨(R u22 Z264 22),Z1737,Z2843,Z3966⟩,⟨(R u75 Z577 75),(R u101 (R u71 Z1999 71) 101),(R u120 Z3295 120),(R Z4106 u107 107)⟩,⟨Z811,Z2342,Z3531,Z811⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2567 u58 58),Z3787,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1817 u67 67) u97 97) u107 107),(R u120 Z2911 120),(R Z3988 u84 84)⟩,⟨Z676,Z2135,Z3318,Z4123⟩,⟨Z910,Z2370,Z3619,Z910⟩,⟨Z1513,Z2647,Z3868,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1563,(R u101 Z2729 101),Z3918⟩,⟨Z455,(R u37 Z1880 37),(R u57 Z3116 57),(R Z4031 u60 60)⟩,⟨Z765,Z2263,Z3382,Z4147⟩,⟨(R u22 Z1097 22),Z2418,Z3710,(R u22 Z1097 22)⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1666 1) 37),Z2796,Z3950⟩,⟨Z486,(R u101 Z1933 101),Z3231,Z4082⟩,⟨Z791,(R u101 Z2311 101),Z3456,Z791⟩,⟨(R u22 Z1193 22),Z2486,Z3761,(R u22 Z1193 22)⟩⟩,⟨⟨(R u7 Z316 7),Z1752,(R u120 Z2892 120),Z3971⟩,⟨(R Z598 u92 92),Z2029,(R u120 Z3299 120),(R Z4111 u60 60)⟩,⟨Z864,Z2348,Z3566,Z864⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2591 u113 113) u122 122),Z3806,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z1830,(R u57 Z2923 57),(R Z3992 u84 84)⟩,⟨Z700,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3324,Z4129⟩,⟨(R u91 (R u83 Z961 83) 91),Z2374,Z3652,(R u91 (R u83 Z961 83) 91)⟩,⟨(R u22 Z1517 22),Z2663,Z3876,(R u22 Z1517 22)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1609,Z2753,Z3927⟩,⟨Z459,(R u101 Z1892 101),(R (R Z3180 u58 58) u64 64),Z4067⟩,⟨Z772,Z2267,Z3388,Z4152⟩,⟨(R u7 Z1137 7),Z2435,Z3716,(R u7 Z1137 7)⟩⟩,⟨⟨Z163,Z1724,Z2824,Z3954⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u101 Z1939 101),(R (R Z3258 u123 123) u125 125),Z4091⟩,⟨Z798,Z2329,Z3509,Z798⟩,⟨(R u120 Z1217 120),(R u57 Z2497 57),Z3775,(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z322 71),Z1758,(R u120 Z2901 120),Z3975⟩,⟨(R u93 Z628 93),(R u120 Z2051 120),Z3303,Z4115⟩,⟨(R u22 Z875 22),Z2358,Z3608,(R u22 Z875 22)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),Z2600,Z3825,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1843 u44 44),(R u57 Z3010 57),(R Z3997 u84 84)⟩,⟨(R u7 Z713 7),(R u105 Z2147 105),Z3333,Z4133⟩,⟨(R (R Z992 u19 19) u28 28),Z2379,Z3658,(R (R Z992 u19 19) u28 28)⟩,⟨(R u93 Z1527 93),(R u120 Z2678 120),Z3880,(R u93 Z1527 93)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u93 Z1536 93),Z2687,Z3886⟩,⟨Z444,Z1865,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4023⟩,⟨(R u75 (R u71 Z742 71) 75),(R (R Z2191 u41 41) u44 44),Z3351,Z4139⟩,⟨(R u22 Z1030 22),Z2388,Z3666,(R u22 Z1030 22)⟩⟩,⟨⟨Z87,(R Z1630 u64 64),(R u22 Z2773 22),Z3939⟩,⟨Z479,(R u37 Z1906 37),(R (R Z3205 u122 122) u125 125),Z4072⟩,⟨Z777,(R Z2272 u107 107),Z3434,(R Z4159 u60 60)⟩,⟨(R u71 Z1165 71),(R (R Z2460 u44 44) u64 64),Z3724,(R u71 Z1165 71)⟩⟩,⟨⟨Z247,Z1732,(R u120 Z2837 120),(R Z3960 u84 84)⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1974 7) 37),Z3291,Z4103⟩,⟨Z803,Z2339,Z3525,Z803⟩,⟨Z1288,(R Z2563 u58 58),Z3783,Z1288⟩⟩,⟨⟨Z334,Z1788,(R u120 Z2908 120),(R Z3984 u84 84)⟩,⟨Z664,(R u121 (R u105 Z2096 105) 121),Z3309,Z4120⟩,⟨(R u22 Z882 22),Z2367,Z3615,(R u22 Z882 22)⟩,⟨Z1500,(R u83 Z2627 83),Z3854,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1545,(R u37 Z2706 37),Z3903⟩,⟨Z452,Z1870,(R u57 Z3106 57),Z4027⟩,⟨Z761,Z2260,Z3373,(R (R Z4144 u60 60) u107 107)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2395,Z3691,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨Z155,(R (R Z1655 u92 92) u95 95),(R u120 Z2790 120),Z3946⟩,⟨Z483,(R u37 Z1913 37),(R (R Z3209 u122 122) u125 125),Z4077⟩,⟨Z787,(R Z2299 u41 41),Z3443,(R Z4166 u60 60)⟩,⟨Z1182,Z2483,Z3758,Z1182⟩⟩,⟨⟨(R Z269 u5 5),Z1749,Z2858,Z3968⟩,⟨(R u75 Z579 75),(R u101 (R u71 Z2000 71) 101),Z3296,Z4107⟩,⟨(R u83 (R u65 Z840 65) 83),Z2343,Z3534,(R u83 (R u65 Z840 65) 83)⟩,⟨(R Z1313 u58 58),Z2580,Z3789,(R Z1313 u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z1818,(R u57 Z2919 57),(R Z3989 u84 84)⟩,⟨Z678,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3319,(R Z4126 u60 60)⟩,⟨(R (R Z911 u84 84) u86 86),Z2371,Z3620,(R (R Z911 u84 84) u86 86)⟩,⟨(R u22 Z1514 22),Z2650,Z3873,(R u22 Z1514 22)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1574 u27 27) u29 29),(R u101 Z2736 101),Z3921⟩,⟨Z456,(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4032⟩,⟨Z768,Z2264,Z3384,Z4148⟩,⟨(R u22 Z1098 22),Z2424,Z3712,(R u22 Z1098 22)⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1672 1) 37),(R Z2804 u86 86),Z3951⟩,⟨(R Z488 u73 73),(R u101 Z1936 101),(R Z3232 u64 64),Z4085⟩,⟨Z794,(R u105 (R u101 Z2313 101) 105),Z3458,Z794⟩,⟨(R u22 Z1194 22),Z2487,Z3762,(R u22 Z1194 22)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1753,(R u120 Z2897 120),(R Z3972 u107 107)⟩,⟨Z599,(R Z2034 u56 56),Z3300,Z4112⟩,⟨Z866,Z2349,Z3568,Z866⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2592 u113 113) u122 122),Z3820,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1839 u44 44),(R u57 Z2925 57),(R Z3993 u84 84)⟩,⟨Z701,(R (R Z2142 u41 41) u58 58),Z3325,Z4130⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2375,Z3653,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R u22 Z1518 22),(R u120 Z2674 120),Z3877,(R u22 Z1518 22)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1614,Z2758,Z3929⟩,⟨Z460,(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64),Z4068⟩,⟨Z773,Z2268,Z3390,Z4153⟩,⟨(R u7 Z1139 7),Z2437,Z3718,(R u7 Z1139 7)⟩⟩,⟨⟨Z164,Z1726,(R Z2829 u56 56),Z3955⟩,⟨Z546,Z1958,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4093⟩,⟨Z799,Z2330,Z3510,Z799⟩,⟨(R u120 Z1228 120),(R u57 Z2499 57),Z3776,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1760 u97 97),(R u120 Z2903 120),(R Z3977 u60 60)⟩,⟨(R u93 Z635 93),(R u120 Z2054 120),(R u120 Z3304 120),(R Z4116 u107 107)⟩,⟨(R u22 Z877 22),Z2359,Z3609,(R u22 Z877 22)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2615,Z3830,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R Z1844 u44 44),(R u57 Z3011 57),(R Z3998 u84 84)⟩,⟨(R u7 Z714 7),Z2154,Z3335,Z4134⟩,⟨(R (R Z994 u19 19) u28 28),Z2380,Z3660,(R (R Z994 u19 19) u28 28)⟩,⟨(R u93 Z1529 93),(R u120 Z2679 120),Z3881,(R u93 Z1529 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1538,(R u120 Z2690 120),Z3895⟩,⟨Z446,Z1866,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4024⟩,⟨(R u71 Z746 71),(R (R (R Z2193 u11 11) u41 41) u44 44),Z3352,(R Z4140 u107 107)⟩,⟨Z1036,Z2389,Z3670,Z1036⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1632 u28 28) u64 64),(R u120 Z2780 120),(R Z3940 u84 84)⟩,⟨Z480,(R u37 Z1907 37),(R (R Z3206 u122 122) u125 125),Z4073⟩,⟨Z778,(R Z2274 u107 107),Z3436,Z4160⟩,⟨(R u83 (R u71 Z1167 71) 83),(R (R Z2461 u44 44) u64 64),Z3733,(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨(R u22 Z259 22),Z1734,(R u120 Z2839 120),Z3962⟩,⟨(R u75 Z573 75),(R u101 (R u71 Z1988 71) 101),(R u120 Z3292 120),Z4104⟩,⟨Z804,Z2340,Z3528,Z804⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2565 u58 58),Z3784,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z1813 u67 67) u97 97) u107 107),(R u120 Z2909 120),(R Z3985 u84 84)⟩,⟨Z668,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u120 Z3310 120),Z4121⟩,⟨Z884,Z2368,Z3616,Z884⟩,⟨(R u22 Z1511 22),(R u83 Z2639 83),Z3861,(R u22 Z1511 22)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1552 u86 86),(R u37 Z2710 37),Z3909⟩,⟨Z453,(R u37 Z1873 37),(R u57 Z3110 57),Z4028⟩,⟨Z762,Z2261,Z3375,(R Z4145 u107 107)⟩,⟨(R u22 Z1088 22),Z2401,Z3707,(R u22 Z1088 22)⟩⟩,⟨⟨Z156,(R Z1656 u95 95),(R u120 Z2791 120),Z3948⟩,⟨Z484,(R u37 Z1915 37),Z3211,Z4078⟩,⟨Z788,(R u101 Z2304 101),Z3446,Z4167⟩,⟨(R u22 Z1184 22),Z2484,Z3759,(R u22 Z1184 22)⟩⟩,⟨⟨(R u7 Z306 7),Z1750,(R u120 Z2887 120),Z3969⟩,⟨(R u75 Z581 75),Z2011,Z3297,Z4108⟩,⟨(R u65 Z843 65),Z2345,Z3563,(R u65 Z843 65)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2588 u113 113) u122 122),Z3791,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z1819,(R u57 Z2920 57),(R Z3990 u84 84)⟩,⟨Z688,(R (R Z2139 u41 41) u44 44),Z3321,(R Z4127 u60 60)⟩,⟨(R (R Z913 u84 84) u86 86),Z2372,Z3635,(R (R Z913 u84 84) u86 86)⟩,⟨(R u22 Z1515 22),Z2651,Z3874,(R u22 Z1515 22)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1579 u27 27) u29 29),(R u101 Z2742 101),(R Z3923 u107 107)⟩,⟨Z457,(R u101 Z1889 101),Z3158,Z4033⟩,⟨Z770,Z2265,Z3385,(R Z4150 u60 60)⟩,⟨(R u22 Z1101 22),(R Z2430 u107 107),Z3713,(R u22 Z1101 22)⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1678 1) 37),Z2806,(R Z3952 u107 107)⟩,⟨(R Z491 u73 73),(R u101 Z1937 101),(R Z3233 u64 64),(R Z4087 u107 107)⟩,⟨Z796,(R u101 Z2317 101),Z3469,Z796⟩,⟨(R u22 Z1196 22),(R u57 Z2490 57),Z3763,(R u22 Z1196 22)⟩⟩,⟨⟨(R u71 Z320 71),Z1754,(R u120 Z2899 120),Z3973⟩,⟨(R (R Z620 u5 5) u29 29),(R Z2035 u56 56),(R u120 Z3301 120),Z4113⟩,⟨Z868,Z2351,Z3569,Z868⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2593 u122 122),Z3823,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1840 u44 44),(R u57 Z2927 57),(R Z3994 u84 84)⟩,⟨Z702,(R u105 Z2144 105),Z3327,Z4131⟩,⟨Z982,Z2376,Z3654,Z982⟩,⟨Z1519,Z2675,Z3878,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1627 u28 28),(R u22 Z2762 22),(R Z3933 u60 60)⟩,⟨Z462,(R u101 Z1896 101),(R Z3183 u58 58),Z4069⟩,⟨Z774,Z2269,Z3412,(R Z4155 u60 60)⟩,⟨(R u7 Z1143 7),(R (R Z2456 u44 44) u64 64),Z3719,(R u7 Z1143 7)⟩⟩,⟨⟨Z182,Z1727,(R u120 Z2833 120),(R Z3957 u60 60)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z4097 u60 60)⟩,⟨Z800,Z2332,Z3512,Z800⟩,⟨(R (R Z1229 u84 84) u86 86),(R u57 Z2503 57),Z3778,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1761 u97 97),(R u120 Z2904 120),Z3978⟩,⟨(R (R Z647 u69 69) u73 73),(R u120 Z2056 120),(R u120 Z3305 120),(R Z4117 u107 107)⟩,⟨Z878,Z2361,Z3610,Z878⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2616 u19 19),Z3833,(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z404 1),Z1846,(R u57 Z3013 57),Z4019⟩,⟨(R u7 Z725 7),Z2156,Z3337,Z4135⟩,⟨(R (R Z995 u19 19) u28 28),Z2382,Z3661,(R (R Z995 u19 19) u28 28)⟩,⟨(R u93 Z1530 93),Z2681,Z3882,(R u93 Z1530 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
