import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2460606 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107044881) (lf 286725) (lf 286725)) (lf 1507494) (lf 51133398278171) (lf 141304224751857)) (node (node (lf 1220629) (lf 139652607492186) (lf 1220629) (lf 1220629)) (lf 69823216705583) (lf 8523604059) (lf 3506473)) (node (lf 1008894837821505680) (lf 13826056326) (lf 16712016073) (lf 3490139)) (node (lf 11879686309) (lf 16040730831) (lf 132507192107185) (lf 3539327))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 136901614280873) (lf 53332555817037) (lf 3252619)) (node (node (lf 466953) (lf 136355548954736) (lf 466953) (lf 466953)) (lf 17114325167) (lf 1843297) (lf 3391803)) (node (lf 1368103) (lf 50032947060803) (lf 62129722712141) (lf 3457383)) (node (lf 7449600047) (lf 101553310987325458780586000) (lf 25233924152) (lf 14630469637))) (node (node (node (lf 1679505) (lf 116560715481146) (lf 1679505) (lf 1679505)) (lf 103916399583387) (lf 105181121531399715726983196) (lf 3326221)) (node (lf 1286173) (lf 1153025970829459632) (lf 123710025179297) (lf 3342661)) (node (lf 10920724719606218129416) (lf 5436448837) (lf 1135039063399170220) (lf 3457393)) (node (lf 11216124826914660876304) (lf 6107586627) (lf 1711436585126035516) (lf 1187975))) (node (node (node (lf 1695879) (lf 138551887888456) (lf 1695879) (lf 1695879)) (lf 12685107373) (lf 139103053717709) (lf 3178785)) (node (lf 14832378013) (lf 11953832472922519257092) (lf 1908901) (lf 3293521)) (node (lf 102816082665643) (lf 8707854109071898132676) (lf 69826438291503) (lf 3539321)) (node (lf 33538661834773) (lf 680007) (lf 140203773386943) (lf 12080021521)))) (node (node (node (node (lf 1204357) (lf 16912449553) (lf 1204357) (lf 1204357)) (lf 3825639465) (lf 12765570287955625001034) (lf 17249050865)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (lf 12819325087) (lf 123710025195727) (lf 3260715)) (node (lf 3422871587) (lf 12101424440460528091144) (lf 136905372803241) (lf 3342685)) (node (lf 15906349229) (lf 14966972615) (lf 132507057660081) (lf 1089553))) (node (node (node (lf 756683911430455428) (lf 102266661453876) (lf 756683911430455428) (lf 756683911430455428)) (lf 34638710399003) (lf 68725718605909) (lf 3350935)) (node (node (lf 50031738724379) (lf 139654620758136) (lf 50031738724379) (lf 50031738724379)) (lf 17248542909) (lf 1585320401457348688) (lf 3277117)) (node (lf 1324083581899038754) (lf 58829979639883) (lf 68727060930637) (lf 3441003)) (node (lf 16040468655) (lf 132506252353743) (lf 25233924152) (lf 835589))) (node (node (node (lf 1679517) (lf 12483117114) (lf 1679517) (lf 1679517)) (lf 103366643761306) (lf 139103322218715) (lf 3260687)) (node (lf 6241361947) (lf 1153024871049330848) (lf 141302345474265) (lf 3457353)) (node (lf 128104984289445) (lf 7315497029) (lf 62129856929839) (lf 3391859)) (node (lf 16174686383) (lf 1531274456545771588) (lf 140754468831420) (lf 13422878792))) (node (node (node (lf 927837191354318982) (lf 14227914836) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916399665309) (lf 9298167940976811344028) (lf 3457315)) (node (lf 10805829787) (lf 13758963909) (lf 15637979301) (lf 3424597)) (node (lf 4094009387) (lf 6376005711) (lf 131957436039342) (lf 3391869)) (node (lf 11363464596172608782356) (lf 136904298930389) (lf 1153061708313116862) (lf 13422362641)))) (node (node (node (node (lf 73733) (lf 98967321215016) (lf 73733) (lf 73733)) (lf 1515701) (lf 122610379350171) (lf 17249018081)) (node (node (lf 117110136348821) (lf 16107044966) (lf 117110136348821) (lf 117110136348821)) (lf 2089151) (lf 140202833862815) (lf 3309873)) (node (lf 29139809902627) (lf 119311039013061) (lf 61030211084363) (lf 3408225)) (node (lf 3288719399) (lf 62127843434573) (lf 8892402629997261095088) (lf 12080021509))) (node (node (node (lf 630801) (lf 123157382692916) (lf 630801) (lf 630801)) (lf 34638576115755) (lf 53332555767885) (lf 3514795)) (node (lf 120407194837147) (lf 17248542881) (lf 1585320401457250336) (lf 3350935)) (node (lf 1384489) (lf 12175328519691929477186) (lf 13429788193594314162220) (lf 3309933)) (node (lf 16040452263) (lf 132506252353737) (lf 140754200363192) (lf 16107044869))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 33539064504349) (lf 121510733455517) (lf 3408153)) (node (lf 6241361941) (lf 5033746499) (lf 9445746397716005191888) (lf 3244363)) (node (lf 1400875) (lf 14832738507) (lf 69826572574799) (lf 3539315)) (node (lf 8855234388183685070992) (lf 121510599237781) (lf 1153060608667254972) (lf 1106022))) (node (node (node (lf 401425) (lf 138552693194836) (lf 401425) (lf 401425)) (lf 12685058205) (lf 1826911) (lf 3162407)) (node (lf 14966579355) (lf 43435608825923) (lf 196819964190790) (lf 3359063)) (node (lf 7315267629) (lf 7449731147) (lf 62129856946225) (lf 3506557)) (node (lf 103916265447573) (lf 136354476007636) (lf 141304359002337) (lf 14630469649)))) (node (node (node (node (lf 1122437) (lf 119858042454056) (lf 1122437) (lf 1122437)) (lf 2039993) (lf 120960977551514) (lf 3187075)) (node (node (lf 172041) (lf 16107044970) (lf 172041) (lf 172041)) (lf 12819325087) (lf 1008928926708908190) (lf 3473717)) (node (lf 11611218085) (lf 8560262138234951729288) (lf 1630363545496281130) (lf 3514795)) (node (lf 4228243499) (lf 53331750395977) (lf 679987) (lf 13422362629))) (node (node (node (lf 368669) (lf 136351522422836) (lf 368669) (lf 368669)) (lf 11584834534455804051482) (lf 68725987057693) (lf 3195149)) (node (lf 120409073901723) (lf 12685025441) (lf 141302345490653) (lf 3178821)) (node (lf 89462576903014139050622984) (lf 5436448843) (lf 139104396091597) (lf 3342703)) (node (lf 62125695688745) (lf 6107603027) (lf 2072701) (lf 16912449541))) (node (node (node (lf 1433745) (lf 13422608456) (lf 1433745) (lf 1433745)) (lf 68723570810925) (lf 139103322218709) (lf 3522841)) (node (lf 12684861595) (lf 42336097181763) (lf 9445746397715736690848) (lf 3359055)) (node (lf 58827831894059) (lf 15906513101) (lf 61030076833839) (lf 3424633)) (node (lf 1482805) (lf 118761551593620) (lf 210015244632126) (lf 16912539772))) (node (node (node (lf 1450129) (lf 14630600794) (lf 1450129) (lf 1450129)) (lf 139100905971885) (lf 6510338127) (lf 3375401)) (node (lf 6509830173) (lf 56630151028807) (lf 1612349146650951718) (lf 3490135)) (node (lf 11879686315) (lf 100949364644900102929465414) (lf 1657386792661942320) (lf 3408255)) (node (lf 103366241058964) (lf 52233044189267) (lf 17249067257) (lf 835601))))) (node (node (node (node (node (lf 548869) (lf 16107315312) (lf 548869) (lf 548869)) (lf 12752191654) (lf 52232909905995) (lf 141304224751841)) (node (node (lf 3557007381) (lf 15033221216) (lf 3557007381) (lf 3557007381)) (lf 174826577149998) (lf 69825364451407) (lf 3162411)) (node (lf 2617548835) (lf 1646665) (lf 16712016041) (lf 3178845)) (node (lf 15906250925) (lf 13893198023) (lf 141303419363561) (lf 1105925))) (node (node (node (lf 1368199) (lf 136350717116456) (lf 1368199) (lf 1368199)) (lf 16711622825) (lf 68725987057755) (lf 3260675)) (node (node (lf 2214764553) (lf 138554572243056) (lf 2214764553) (lf 2214764553)) (lf 17114325151) (lf 53332690051153) (lf 3440955)) (node (lf 56627600613411) (lf 58829040083011) (lf 62129722712109) (lf 3506535)) (node (lf 11879702699) (lf 101553901283135817486237712) (lf 25233924152) (lf 14630821978))) (node (node (node (lf 1417349) (lf 119859250413626) (lf 1417349) (lf 1417349)) (lf 104466222637226) (lf 105181121517887267174711324) (lf 3162383)) (node (lf 2214830107) (lf 1153025970829459616) (lf 141302345490641) (lf 3375433)) (node (lf 97318121824421) (lf 6241787981) (lf 1957999) (lf 3482023)) (node (lf 132503030849709) (lf 1744981) (lf 141304224653533) (lf 11275395112))) (node (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 12685107357) (lf 139103053717661) (lf 3211553)) (node (lf 12684861589) (lf 11953868501719538221060) (lf 1941701) (lf 3342673)) (node (lf 11678351531) (lf 1695823) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 33538661720085) (lf 778311) (lf 140754603065566) (lf 12080783412)))) (node (node (node (node (lf 1204359) (lf 16912621692) (lf 1204359) (lf 1204359)) (lf 66524279119913) (lf 12765570287955625000986) (lf 17249050849)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 17114325179) (lf 140202833862875) (lf 3309867)) (node (lf 3422904355) (lf 1477220814650114056) (lf 132506789159081) (lf 3318163)) (node (lf 8707709976289488486564) (lf 16040714439) (lf 132506789224625) (lf 1187973))) (node (node (node (lf 900799099506311300) (lf 109963242962996) (lf 900799099506311300) (lf 900799099506311300)) (lf 33539064487979) (lf 51133398294557) (lf 3416479)) (node (node (lf 155035032059931) (lf 139654889193596) (lf 155035032059931) (lf 155035032059931)) (lf 12819308721) (lf 12986944728738600452128) (lf 3211583)) (node (lf 1324114368627269666) (lf 58829979607107) (lf 68727060930605) (lf 3457387)) (node (lf 11745452199) (lf 123709085556937) (lf 141303956185305) (lf 1089638))) (node (node (node (lf 1679533) (lf 131953878499386) (lf 1679533) (lf 1679533)) (lf 104466155389082) (lf 123709890977949) (lf 3293455)) (node (lf 4093911069) (lf 4765294659) (lf 123709890961569) (lf 3490121)) (node (lf 8560081976655523119240) (lf 7315628109) (lf 69826572574823) (lf 3424627)) (node (lf 11879686313) (lf 1531274456545771540) (lf 140754468700348) (lf 14228185172))) (node (node (node (lf 1187857) (lf 14227947604) (lf 1187857) (lf 1187857)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3178789)) (node (lf 12819112095) (lf 14295834821) (lf 15906414757) (lf 3473749)) (node (lf 7315234859) (lf 7449747535) (lf 139654017433774) (lf 3416479)) (node (lf 11363446580124630417428) (lf 136903762026697) (lf 140203706269886) (lf 13422960712)))) (node (node (node (node (lf 172037) (lf 102265856147496) (lf 172037) (lf 172037)) (lf 12416622761) (lf 122060556427466) (lf 17248952545)) (node (node (lf 810733704834072708) (lf 16643981414) (lf 810733704834072708) (lf 810733704834072708)) (lf 17114325167) (lf 140202699612367) (lf 3375413)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 61030211084331) (lf 3440993)) (node (lf 4228259887) (lf 53331750412361) (lf 9445818464107209818288) (lf 12080685108))) (node (node (node (lf 237573) (lf 12080431156) (lf 237573) (lf 237573)) (lf 34638576115739) (lf 68725987057749) (lf 3547567)) (node (lf 102814874558611) (lf 12685090993) (lf 1585320401323032608) (lf 3547567)) (node (lf 26940786663461) (lf 120410416455883) (lf 16980517101) (lf 3342701)) (node (lf 16040583343) (lf 8265082710607389065360) (lf 140754200232120) (lf 16107217008))) (node (node (node (lf 647215) (lf 116561655005256) (lf 647215) (lf 647215)) (lf 68723570860085) (lf 139103053766861) (lf 3424537)) (node (lf 6241624093) (lf 5570617411) (lf 8302034753247350751392) (lf 3260747)) (node (lf 32438613270563) (lf 15906480331) (lf 69826572574767) (lf 3252619)) (node (lf 3959857203) (lf 121510330671253) (lf 2089087) (lf 1106026))) (node (node (node (lf 663569) (lf 139652204838996) (lf 663569) (lf 663569)) (lf 16980091061) (lf 6510338139) (lf 3211559)) (node (lf 14966841503) (lf 4899528771) (lf 196819964190758) (lf 3408215)) (node (lf 4094009381) (lf 6375989319) (lf 1657386792662171728) (lf 3539325)) (node (lf 103366442524836) (lf 136354006204616) (lf 17249067261) (lf 14630920282)))) (node (node (node (node (lf 1220741) (lf 123156577386536) (lf 1220741) (lf 1220741)) (lf 16711622825) (lf 122060489179290) (lf 3195139)) (node (node (lf 466965) (lf 16643981418) (lf 466965) (lf 466965)) (lf 17114325179) (lf 1144037465621479582) (lf 3506485)) (node (lf 12148088997) (lf 8560262142083443769480) (lf 1630363545428901930) (lf 3359079)) (node (lf 7449468971) (lf 62127843418185) (lf 24830951474) (lf 13422862408))) (node (node (node (lf 9887797121271134814212) (lf 138550545711156) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11584834534455803985946) (lf 68725718556749) (lf 3244301)) (node (lf 120409073868947) (lf 17248526513) (lf 123710025212065) (lf 3195205)) (node (lf 10920724719606218145828) (lf 5167996997) (lf 139104396091565) (lf 3375473)) (node (lf 62125695672361) (lf 5704933443) (lf 208915598770268) (lf 16912523388))) (node (node (node (lf 1695889) (lf 13422641224) (lf 1695889) (lf 1695889)) (lf 68723570810909) (lf 123709890928797) (lf 3162395)) (node (lf 14832345243) (lf 46734143692867) (lf 9445746396616225063072) (lf 3457359)) (node (lf 58827831861283) (lf 14832738501) (lf 69826438324303) (lf 3449251)) (node (lf 33538930286643) (lf 120960574849172) (lf 210015244501054) (lf 17046757502))) (node (node (node (lf 1712273) (lf 131956025983066) (lf 1712273) (lf 1712273)) (lf 139100905971869) (lf 8523620447) (lf 3408169)) (node (lf 1297089471455658000) (lf 6912811079) (lf 16712081641) (lf 3359067)) (node (lf 11611234469) (lf 14027448523) (lf 1657386792527724592) (lf 3441023)) (node (lf 12752191654) (lf 52233044189259) (lf 141304358904033) (lf 1187942))))) (node (node (node (node (node (lf 548899) (lf 16643981329) (lf 548899) (lf 548899)) (lf 1556646) (lf 52232909905947) (lf 17249050873)) (node (node (lf 5704491029) (lf 15033253984) (lf 5704491029) (lf 5704491029)) (lf 1564859) (lf 8523604047) (lf 3195179)) (node (lf 2885984291) (lf 1477224663142154308) (lf 15638012073) (lf 3195229)) (node (lf 12684992677) (lf 14966972619) (lf 132507192074417) (lf 139269))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 1531963) (lf 53332555816989) (lf 3285391)) (node (node (lf 1261038684136964104) (lf 139654083887216) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 12819341489) (lf 53332690051105) (lf 3506491)) (node (lf 56628003282983) (lf 58829979623499) (lf 68726792478797) (lf 3359083)) (node (lf 11879702695) (lf 101553901350691461298487312) (lf 25233924152) (lf 15033171973))) (node (node (node (lf 1679493) (lf 123157785346106) (lf 1679493) (lf 1679493)) (lf 104466222637210) (lf 123709890978005) (lf 3211535)) (node (lf 1946378261) (lf 1153025970829394080) (lf 123710025113761) (lf 3408201)) (node (lf 92919941079177) (lf 7315529805) (lf 62129856929895) (lf 3506545)) (node (lf 11879702697) (lf 51132995625029) (lf 141304224522429) (lf 12080701492))) (node (node (node (lf 1695903) (lf 119860995244116) (lf 1695903) (lf 1695903)) (lf 16980091067) (lf 9298167940976811344076) (lf 3277089)) (node (lf 14832345237) (lf 11953868503918561476612) (lf 1613989) (lf 3375445)) (node (lf 1417261) (lf 5436465227) (lf 140203907735759) (lf 3219847)) (node (lf 93089501971846011145191444) (lf 188022797254726) (lf 140754603065534) (lf 12482723857)))) (node (node (node (node (lf 9798992004) (lf 17046683665) (lf 9798992004) (lf 9798992004)) (lf 8120639541) (lf 12765570287955624935450) (lf 141303956250849)) (node (node (lf 117108525670547) (lf 139653010145376) (lf 117108525670547) (lf 117108525670547)) (lf 1564847) (lf 123710025195679) (lf 3178801)) (node (lf 10699336765825203077155) (lf 1477224663142154248) (lf 136904835670185) (lf 3342687)) (node (lf 1433647) (lf 16040845519) (lf 9445818464107210014928) (lf 11274616837))) (node (node (node (lf 237585) (lf 116560312827956) (lf 237585) (lf 237585)) (lf 33539064487963) (lf 68725718605901) (lf 3449251)) (node (lf 155037179543579) (lf 12819243169) (lf 1585320401457348640) (lf 3277119)) (node (lf 11745435815) (lf 12175256455500821782594) (lf 13429788193594314407980) (lf 3178861)) (node (lf 16040452267) (lf 132505178579145) (lf 141303956054201) (lf 868357))) (node (node (node (lf 918828892453732484) (lf 136351925076026) (lf 918828892453732484) (lf 918828892453732484)) (lf 1548349) (lf 121510733455565) (lf 3326223)) (node (lf 6241394717) (lf 5033730115) (lf 141302345474257) (lf 3162443)) (node (lf 8560118009301034123400) (lf 100344827939109294114947140) (lf 62129856897103) (lf 3473779)) (node (lf 16174686381) (lf 1531270608053633044) (lf 1153060608667254972) (lf 14630838362))) (node (node (node (lf 139273) (lf 131955623329876) (lf 139273) (lf 139273)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3227941)) (node (lf 14966595743) (lf 14295867589) (lf 129757942939812) (lf 3490133)) (node (lf 3288703013) (lf 5302214727) (lf 1974385) (lf 3441021)) (node (lf 11363464594523139899412) (lf 136904298930377) (lf 141304359002361) (lf 14227767313)))) (node (node (node (node (lf 303109) (lf 109962437656616) (lf 303109) (lf 303109)) (lf 16711622837) (lf 122060556427418) (lf 9482770506747171700960)) (node (node (lf 954848892909928580) (lf 16912449638) (lf 954848892909928580) (lf 954848892909928580)) (lf 17114325151) (lf 140202699612319) (lf 3391797)) (node (lf 10773096719422698307588) (lf 7969930299079227113608) (lf 59930564976683) (lf 3473761)) (node (lf 7449485359) (lf 62127843434569) (lf 9445818464106941382832) (lf 12482723845))) (node (node (node (lf 368645) (lf 12080463924) (lf 368645) (lf 368645)) (lf 32439015923739) (lf 53332555767837) (lf 3383707)) (node (lf 120407060603027) (lf 12685090977) (lf 123710025212121) (lf 3424579)) (node (lf 22542605918217) (lf 13826097355) (lf 16175177933) (lf 3285391)) (node (lf 8781505959783715651750) (lf 8855446076609906966672) (lf 136904768684216) (lf 16643981317))) (node (node (node (lf 148439304618000) (lf 119860189937736) (lf 148439304618000) (lf 148439304618000)) (lf 68723570860077) (lf 139103053766813) (lf 3473689)) (node (lf 10805813403) (lf 11880072519325024026691) (lf 9445746397716005191840) (lf 3342667)) (node (lf 58827831877675) (lf 14027432133) (lf 69826438324327) (lf 3375481)) (node (lf 3557187619) (lf 120960776315076) (lf 69826438225983) (lf 16107233392))) (node (node (node (lf 1187977) (lf 123159932829786) (lf 1187977) (lf 1187977)) (lf 16980091053) (lf 53332690034767) (lf 3227943)) (node (lf 999903581619609754) (lf 56629748359235) (lf 196819494158374) (lf 3424599)) (node (lf 7315234853) (lf 7449731143) (lf 1657386792662171696) (lf 3359103)) (node (lf 103366442524820) (lf 136354476007624) (lf 141304358969585) (lf 15033171985)))) (node (node (node (node (lf 1351813) (lf 11275124776) (lf 1351813) (lf 1351813)) (lf 12416622761) (lf 1810525) (lf 3219847)) (node (node (lf 270345) (lf 16912449642) (lf 270345) (lf 270345)) (lf 140200551866543) (lf 1144037465621381278) (lf 3522869)) (node (lf 12148121765) (lf 8560262142083443753096) (lf 1941613) (lf 3408231)) (node (lf 4228243495) (lf 62128917192781) (lf 2039929) (lf 14227767301))) (node (node (node (lf 1286289) (lf 139650057355316) (lf 1286289) (lf 1286289)) (lf 11584825526706189451290) (lf 68725718556701) (lf 3260685)) (node (lf 837756402579759250) (lf 17248526497) (lf 123710025179345) (lf 3227973)) (node (lf 10920724715757726105608) (lf 6241755211) (lf 16980484301) (lf 3408241)) (node (lf 11215841098488869093392) (lf 745555) (lf 208915598770236) (lf 17046683653))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 11658617006051033448476) (lf 139103322218701) (lf 3195163)) (node (lf 10805813397) (lf 46734412128323) (lf 1941737) (lf 3178833)) (node (lf 10994520702001000833058) (lf 15906480325) (lf 69826438324271) (lf 3473785)) (node (lf 31339638579221) (lf 990910679573102740) (lf 1720444884026638398) (lf 11274616849))) (node (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (lf 9298010295745849426076) (lf 69825498701903) (lf 3424553)) (node (lf 15100813471) (lf 6912794691) (lf 16175145161) (lf 3391835)) (node (lf 12684992683) (lf 14027448519) (lf 141303419363565) (lf 3473791)) (node (lf 12752191654) (lf 52233044189211) (lf 17249067249) (lf 868369))))) (node (node (node (node (node (lf 141841429446660) (lf 16644186232) (lf 141841429446660) (lf 141841429446660)) (lf 1515577) (lf 50033349713947) (lf 141304224686305)) (node (node (lf 5704687637) (lf 131956428636256) (lf 5704687637) (lf 5704687637)) (lf 12819325103) (lf 12913288357932669026382) (lf 3244331)) (node (lf 2886000675) (lf 12101424440460528091144) (lf 136905372803273) (lf 3277149)) (node (lf 15906218149) (lf 16040714443) (lf 132507191877809) (lf 1187845))) (node (node (node (lf 4899282953) (lf 139649252048936) (lf 4899282953) (lf 4899282953)) (lf 34638710399019) (lf 51133398294605) (lf 3326211)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 12819341473) (lf 53332555735073) (lf 3522875)) (node (lf 56628003266595) (lf 50033081278531) (lf 68726792478765) (lf 3391851)) (node (lf 12819243183) (lf 123709085573321) (lf 25233924152) (lf 15033475168))) (node (node (node (lf 1417373) (lf 12483084346) (lf 1417373) (lf 1417373)) (lf 855787295844155546) (lf 123709890977997) (lf 3244303)) (node (lf 4093878299) (lf 1153025970560958624) (lf 123709890961617) (lf 3424585)) (node (lf 128104447402149) (lf 6241755205) (lf 69826572574827) (lf 3359091)) (node (lf 132503030849705) (lf 51132995624981) (lf 140754468831452) (lf 12483354682))) (node (node (node (lf 1695919) (lf 123159530176596) (lf 1695919) (lf 1695919)) (lf 103916399665325) (lf 8265136760400524181660) (lf 3391779)) (node (lf 14832607389) (lf 117111747322053) (lf 15906709669) (lf 3391829)) (node (lf 3020251173) (lf 5436465223) (lf 140203907735727) (lf 3375485)) (node (lf 11363464596172608782372) (lf 123709622493385) (lf 140754602934462) (lf 12483436602)))) (node (node (node (node (lf 1089541) (lf 17046839422) (lf 1089541) (lf 1089541)) (lf 8120639529) (lf 12765570287405265141786) (lf 17249018097)) (node (node (lf 117110136283283) (lf 868454) (lf 117110136283283) (lf 117110136283283)) (lf 1564831) (lf 140202833862863) (lf 3211569)) (node (lf 1351717) (lf 1477224663142137864) (lf 1117024664621220008) (lf 3375457)) (node (lf 3288719403) (lf 1712209) (lf 9445818464107210014896) (lf 11275378728))) (node (node (node (lf 368657) (lf 119858847760436) (lf 368657) (lf 368657)) (lf 33539064422427) (lf 68725718605853) (lf 3482023)) (node (lf 87421711769747) (lf 17248542897) (lf 12986944728738600452128) (lf 3309887)) (node (lf 95668787273862) (lf 12175328513094859710530) (lf 13429734148749316948012) (lf 3244397)) (node (lf 12819226791) (lf 132506252353741) (lf 140754200363224) (lf 1089642))) (node (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 33539064504365) (lf 139103053766869) (lf 3375385)) (node (lf 4093878293) (lf 5570601027) (lf 123709890896033) (lf 3195211)) (node (lf 8560118009301034107016) (lf 13758980293) (lf 62129856897071) (lf 3506547)) (node (lf 16174686377) (lf 1531274456545656852) (lf 139104060407996) (lf 15033491552))) (node (node (node (lf 270353) (lf 136353669906516) (lf 270353) (lf 270353)) (lf 12685058221) (lf 9298167940976408625308) (lf 3309861)) (node (lf 12819095707) (lf 1630279) (lf 61029808136231) (lf 3539285)) (node (lf 4094042157) (lf 6375989323) (lf 62129856946257) (lf 3473789)) (node (lf 11363464596172608667668) (lf 123159866671304) (lf 141304359002353) (lf 14228267092)))) (node (node (node (node (lf 565253) (lf 116559507521576) (lf 565253) (lf 565253)) (lf 1515689) (lf 999920078253801626) (lf 3162371)) (node (node (lf 270357) (lf 17046683750) (lf 270357) (lf 270357)) (lf 12819325103) (lf 1144037465621479630) (lf 3424565)) (node (lf 10773132750418740527108) (lf 8560226109437932765320) (lf 1630363545496281162) (lf 3490145)) (node (lf 3154468903) (lf 62128917192783) (lf 9445818463007429755056) (lf 12483338298))) (node (node (node (lf 630789) (lf 131953475846196) (lf 630789) (lf 630789)) (lf 11584834534455804051498) (lf 68725987057741) (lf 3178765)) (node (lf 120409073885339) (lf 17248526521) (lf 123710025212113) (lf 3490115)) (node (lf 31339370061863) (lf 1679437) (lf 16175177901) (lf 3309935)) (node (lf 1450033) (lf 696403) (lf 1153058409375531192) (lf 16644087928))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 68723570860061) (lf 123709890928845) (lf 3490073)) (node (lf 10537361557) (lf 1613893) (lf 9445746397716005126304) (lf 3457357)) (node (lf 58827026554915) (lf 14832771277) (lf 61030076833871) (lf 3408249)) (node (lf 3959840803) (lf 120960776315028) (lf 210015244632158) (lf 16644104312))) (node (node (node (lf 1319057) (lf 14630568026) (lf 1319057) (lf 1319057)) (lf 16980091037) (lf 69825498701915) (lf 3309863)) (node (lf 1318945) (lf 5302198343) (lf 1612349146650951718) (lf 3473751)) (node (lf 7315365933) (lf 7449862223) (lf 13577312605488510795824) (lf 3383707)) (node (lf 101167217803412) (lf 1794139) (lf 141304358969569) (lf 15033573472)))) (node (node (node (node (lf 1613957) (lf 11275157544) (lf 1613957) (lf 1613957)) (lf 16711622837) (lf 53332555817045) (lf 3227907)) (node (node (lf 466977) (lf 17046683754) (lf 466977) (lf 466977)) (lf 140200551866527) (lf 1144036915530023070) (lf 3359035)) (node (lf 810742502202318980) (lf 1663051) (lf 68727060930667) (lf 3424615)) (node (lf 7449468967) (lf 62128917192777) (lf 3080313) (lf 14228168788))) (node (node (node (lf 1417361) (lf 109963645616186) (lf 1417361) (lf 1417361)) (lf 11584834533905444192282) (lf 105180088500219139439820828) (lf 3293453)) (node (lf 981886983952629915) (lf 855787295642878112) (lf 141302345490649) (lf 3293509)) (node (lf 10920724719606218145800) (lf 7315497035) (lf 16980484269) (lf 3441009)) (node (lf 11216124826914795126800) (lf 680003) (lf 208915598639164) (lf 17046741118))) (node (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (lf 12685107381) (lf 139103322218653) (lf 3277083)) (node (lf 12684894365) (lf 46734412161093) (lf 1908933) (lf 3211601)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 69826438291535) (lf 3506553)) (node (lf 33538661834789) (lf 6376022087) (lf 141304358887647) (lf 11275477032))) (node (node (node (lf 10335977619) (lf 138553095848026) (lf 10335977619) (lf 10335977619)) (lf 1564735) (lf 6376087631) (lf 3457321)) (node (lf 15100813469) (lf 6912860231) (lf 16175145129) (lf 3440987)) (node (lf 15906218155) (lf 14966989007) (lf 132507192107217) (lf 3506559)) (node (lf 1556664) (lf 51133398278219) (lf 17249067233) (lf 1187946))))))
set_option maxRecDepth 524288 in
private def p2460606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154056864502731d9432e4001813e000407b81430f4a04e413f8291051a0a143de879508f625cc3da821912ea1ee42ed87750c6a19e434986c30dca25fc4c0c017002225b42d9879d07d625a64b4879892ff086414287950552005400889010f2207cc08d896e92eb0054009897f0f22074c0f589750d2525fe10c86050b621e1c139890b03e60b240a3818109f607424b9c47b12f904e609c87b5128308640ff4139802a004c00885a30eae1d74315862f0d2a19fc4a089470f2207bc12682c3058a085c0db813892831e944a080a712e61e544bcc1ff056e09124b9c9790f7125ae4a387909283029c4a089730f22250c0e9879512cb099412249418be618242d187bd0f621d5423d86350eea175c2a587a8828703dc0198785094203ec33086190cb602ac056894105221ef4240897f0f6a18440a187b9002a25944b589010f21050e30880150026050c3c881d312ca07aa4bfc2910f7a09fc4bec5a3125e176a0a1c60b0f060a341398211059207cc1008143025d250600a801312821ed410c861112c60b0c3c8824d12ca07ba4bdc3e506ea175a4bcc015128e1e44487890092ef15442eb49758c6a1dd42ed497384e608441614941802a004c4a3879103a625024b8c213127f24fc3c6413982721e324b7c13d0f1925b600b801312cd25ae00b8013002208542d983e907da1e743cc83b7079a1b9c31586c512d30c2c17d87a892cb005c009869b0c621bb44b2878d043616cc1f4879d12cf0edc1e649658d2a18ac33d8015002204f24b1c21503fd2586317867e92bf06c4102495d8a7e01324adc2230b61256621983ce92af11842e349558b7e254e3ab89518ed61da24a7c6110b5d253649686929297087c2d84947842207fa49fc01500221a76277813c8ceb19d433f40358f0a168c3aa86350eea176c2ec83770d39000604f80350001244631581fb8eae168a000c78d024200043da821b0401000649f878d024200cc000827f033a04a4339861d0cba02ac119822912221e4410981fa927f1e3409087a9128e16642d287550c6a1dd438d86f1120624fa4a4c445082924fe0198785127e08143c881d30f2a02ac14d865d0f7a18742ec86450d3b158402a46338c661a724a3c943127e1e424a2c2750099250e00a8013128316943ab876b0d2a07aa49fc213040124f631886ec927718142d9493983d61bb438c869a926f1dac3734935925a1b0a499c54b0b5224c62ec892f8eaa24b63bb8774924f13c4491c8ff0ea924763ac875b0e7d241621185be915f0be427846758e861d72198c3310ee911fe3a98674845f18140f2c2190b6100d61178121013e00cc3c28015002200d43da81e5028219e433d86350c561dd434a88af0f2a02ac23f865d040a0d8c30e827f053619143de8055033e1762457c90b0f22188600a801303a607aa0f2c121124e0644485879100661e1431080550c8a187432e80ab03a6248c0f286d3846e189631a869e88ff11fc102462186c61e1c3c1821904060a3c1468068806b027c00a8011006a0504277c67f0c5e247223fc7870f060a6414b8068806b064404f80330f0a000401a80550c86191432386190c3a1884330865d0cea16a4056812b0eaa18d43788775077a0484019878501f611cc1f284ef0bae1ef41488204806b11fc01a83318c6a1d542d240378422080201ac191006e00d4019878500061b64378871b121a02b432d865d0cbe186430e86250cc21a3433986d301f606fc482854d066222ba23fc1910066000409586710ce6186430e86610d1a19742d480ad0eaa1d641de847f0c6a18b437886fb0eea1cfc1f2836706ea0db42eb84090f7a107401a80330f0a03ec0df84230ae61ee428e892b8be6171a494c2190b65249e13f89258432080a491c1b701ee093412987b904321814164492189fa247e175831c923b1d742d246cb8c621b2a48dc3eb0b5d246614887bc92070bfc1f2837709e11a2637a875b0ef508d610f860f0b6108be0cb8903045e08d4090809f00661a2405683bd03ca245e31a89158e8e166a486c3bd08fe0bfc1f241e5802a004c349875503ca24343c849138422241a488c01500260794487c5a511d723ac34a490784e60b22344c1970242027c01a87850002197432f861d0c4a1914339868900aa057c4838791120a1c6c31a8755121b242c2d487b49217085410049098be609cc2e44907813e005400981e50d2618d438d8905800204ac17f855709e1240e01a8033000202ac0ae865f0e6a1a22480c1d304a6079a47fc7770e3523f6294852b007523ee137804c91df0d4447748f9859a0cec19682e111ef1b343b186b891eb1d9c479c7770e4923c62fa85e291df0d4c2e3424782c2091a476c5650bde178a475c76b0ead23a63a18720917322e400348e781020f2a472c0bb0829238e14d824491c3237437848df853617aa30dc61b000d237631a86e491b7021c0f448d989e6235e090820491ab114c02648d38eca198a468c645119f00ec466c61d0c71232e2a284f28c2f186430b80069193001c01d86170ec618da461c8c30c85231e2f685e4918b1bc431a87550b3d230e3b186dc918318d417d88bf8e3613c245ec29b048522ee12f82449173015430d87650c8922de3228054916b16ec459c62d0ed922c63a387770ea922be17f8479072e0de2456c01b00fa035c05e80570099) (ReplayFast.packedGroup 6 0x1fdc10c85ed0b620edc20e850109f61fec3f58803148f0bec520c39f07ca1bc431a870f095128fe379876b0e9112d625a8a410fde28fc403841d0b3e291603c80770eae18ac37387691442021c3f182110592093413985bf1015290e52087ef147e201c20e805b00ae12744ef85a50eae18ac3738a21010e26ec3f149df80f201dc10389de9483016c02b8041007a12e424e85f308dd26764ce8758947f016c02b8041007a24a425c849d0bda11ba51ec7fb05f6195e32b8a2094772884488c9110dcd28e621985ba946f122c26b4a35876e0f22519c39f146311cc2544a2f900628b62a385d69457150c2eb4a29849a173a30cc6190c860152513c93f0ff518de01d832d0d9a18da458c59b11621692512c3350835288e2f785c894430edc1e54a1f8bde171a50ec55509e126d64da85c09437151c4f94a19873e15ca50bc39f0af528562aa84f2942708441644a11841e16a2507c2070b4928361df86169417181c2e34a0987762322503c78700d602144644a058bda171a468c8d100a9280e09e830494030bec1cf85730e7622fe3bb88be93ff146c28c833f065927f646085a493f7020c0f44967810e259a30ec2fb09e9186e30e861a93f3048427949f7853608124fac2fb0fd527ce23d85d693e318dc01d49ef852217924f2c47108ee27924f6c51f116a1d62316c62d0dd227ae1db89e9810e0f2a4f3c20d0b45279620987f293c70bec1f249d793ae1b9a4f0c75f127a0f2a4efc291058d2306460875493bb147c4edc5bb13b31da44ebc62b13ab1d5c2cf473780aa158c325870b0e6d274e0aa815b08161024054832b064a2322366c7630d99255e30489d3128a14e44ab49d38b961724231898a93830ebc4e0494584ee25124e8c21703f9272e4e589cf88ba14f42e349cb92ba272a4e6c0ff08be13524e5c5c70b92117c4a249c3935a14f429f89c2939326b429d853913871c9402689b384ee172a4d6c5c70b9209d439248d58412009c052474788ee21f2392c45511a9100e2e087670c6a1c943a385170806166a4d5c2910bcd1a5613981f48cf719ec34a499b8b4a25bc4b64993839e0b024c0c77b12ff260c2cf46c98e861b224b8c473095925be49b875692b3152c49f494d8242080248cc6350de20f92470c5bb11a724b43b34783929a175a37ac6350eea269a33dc76b0cf51a2634483e48cff1d6c37a465791c20f92317c7770de1004646e85d6800300043da8011041a1e444a3862f123118c608d81f28c5f251c13f89c28067015414186490e6a1ab2008c0010f6a00cc3de85a505220054008875d0c5e19fc0ff8205042e04844b7403591a61c12019c0130022168c3ab875f0c5618c434a8657014a00cc3c886210f2a264414282170f060812019c5a30eaa18d43ba80330f0a251c13f89a701f6198430c8643006a1ea249fc2fb09e11e0e090893e8e370da44c94035806a09fc10281ff024225c20e2c1c5057d1a7e00b801312b1193612f81f28c530154314864c80030004103809f0d3e26ca376c25304711a7e103801500261a7c37687910c2218142fc860f13221e943dc87bd0f621e5423d81d304a6266c0f6879d0d2a0fac31587990e220e7c25846ed8d3e258c13f86110c0a17e430787a50f721ef43d8847b134e1dd431a870f096212b41cf84330f320fac3ce469f840e16d434f89ab0f211a7e10385b50f06258c48581af0cf3140c097413d8e361ddc3614001800204f433c8791043226443ca81d3002a004c0f586950d3618ac31886c50dda260233cc001027a08644d645ad877a11cc205413d827a18443d2413d827a16b430285f913221ee43de87950d3e1e444a3890b04fe04844d387750c6a19e4349897e827b18142fc82190f721ef44c8847b0f2a1a7c3c8813d0b691a7e00a81d304a6240434986350d3e08e40a3c27f03fd04f62fc87bd043200540088947121609fc15481210bb607cc3ba81470c6a1e3433c813c938f09fc4b149b98abe175a4b5c535009919f613985ca8c9f1d6c33e40018002193c3da89c704fe26e4106896a938f26e41068791128e0a443de89c393861ea24e2c5390b2d270e2cf87550c6a1dd42ec85550f59270629a8596937f14cc2e449bd850a09124c5c539131526ee14889469373004c00889b7814a26c632b86310ebe1692327c64f04fe25024d5c209136d22ce45986968c9f0004327820713561ef42fc829112c626c24dbc5030f19266e219899b12d926d645986e8935700043278207135626ce4d689b18f2208243c689af8a0616c24d6c90b12c60a342d885030f0604ba4d5c64f040e1844302860f0f4a1ee43d8847b0bb61dd431a870f096212b41cf84330f321e744d4c3eb134714042da496992da1e72327c0110026029432a862f0cfe1b2432786350eea26a44b48791134619443158695002a08644c88795045a07aa4c8c28503fd25a600b80111216085409085b1132225a24d4c6110bf21e943de89a788f6176a4d2c5d7125a1c3a4d1c0150026004405281ef13432634328499f835e01a24cec62d0e25266e37685bf0c621dc246ec8dd0ee9266621184ac932f0bbc27849958242242a4c9c36b0bad264600a80110a1a25ba4c7c21f0b6526363b58694931714ec02649898e32195a27cc55509f1261e17383d4930b16844c1c62d0eb1196e3b1865a92eb176c1bb85d88287)) (q (ReplayFast.packedGroup 6 0x190a555c87d07d6215251fc59b147e0f92554c01b003e0f6a33cc1d303cd042e31587fb021608cc22787ef101e19e422487f708f6200c2a5841d0ee9298e1e5891f812e12b2489c47b0eeb175c374c77b0eea1d6c3bb86e90e1e23c625688b5812e288238fc5ed0bc519e6483810b8cf2200c119810b088a1fdc25a841d123e0fac3f584fb10161c7c407860f14c51c7e405807b00f217d447885970a3a22d438f8912923f19e440184fb123e203c2fa85ae923f19e4401841d0466042c22287f709f61fec405807b00f2247c3078596923f14743ff85550dcf23844f946798ff612d448f854b0cf21b9a48fc80b083a247c38e876b0ed22a043ff491f8ff6247c49f87ea923f247c0854a7380f601d417782fb14e52a9e013830c8cf317e4407410b90161fec25a807b00ee00f4020841d0fde11bc30884d907da1fac17d810b100619e437384f0954b021c3b8893d14411b9e2a1854b0bc6203a33cc3b700b21f0438e876b0dce0f2c04387e31216085433c85b082171fec1db82fb00f601e427d85970b2a14742a187ff02161dac38e84f082171b9c3b487270e920f241e585c10a32166c16f82db021605a4503491f87d6247a551c75b0dd12a861e48a9f916a1ba254ec47b149d2a6e1f1830c94c711ec5314a998cfe0f92329c75b0ca52a2e545877c952f17e42d94a958c1e263a549c76d0d8f1d6c3634a89842e0b22543c54b14ad29ee47486f694eb01ec03a87c100b60c0418d4a55925e175a3acc07900ee09fc25c47178ff611b62aa87fe88d729342eb4233896a01ec2368077007a010438b846b09b208cc2ff880e846712d403d846d00ee00f4020871708d6136420e87590465247e280891e8eb3093440585bf0eda1d6c3ac859f0c22201a119c4b500f611b403b803d00821c5c23584d90fe610743088233100d24561de89e28e2f1c5c2e28a75100e1fcc20e8915101e08ce2cf8481077a1d5c3ac87550ed61d6c3bb86fd0ef608ca48ac5f30e2d08ce48a840b0bb6029c13f823314a91c5e38b846d0fe612d403d8077007a010420e84d908ce2a1c53d8802923f01ec03a891e950f01ec03c8a8694f71fec03d807709b21fdc2f1880f0a9601ec03a84770bae1dec3ba875b0eee1c7c3878a4f0fd60bac4cb831494eb11b4533c605125129163be8a3d8af228ae3a187408e2f1c5c02c805b0ad1288e2cf896f0791241e299807b00f2180427d85968e4311dc52b47178a6601ec03c805900b615ac2f7859709f613f427f88070fd61f7c39087e304161c5a390c53304e6288a38bc5a90eba1d0c39089128c6b152c17d85c38d12175a236c635100e010401e85c307d211b41f687eb0fde1fcc1de84c9083a241c407848114561c5c3f14a2b810e28f2513c3e505f61fea483c63514f51c5e03c8077043e241a31ac7f3096a00f402086350902203c38b8a8508d9277e27e85968c8f191c02a47178b86132420e83e708b21c5c40549138a86289a38bc7eb00f601e4489871714ea164a489c80311fb27743ff47178a861fec378c2fb0cbb249c2cf46358b861fcc1de84c900d61e1c20e8717101e244c2d287570eb21d543b5875b0eee1b9c3b486fd0e921dec378840b0bae176c1f281a106ea015432287650cba18e44ef87ef08b2202c31a85bb0b7e200c06388fc93bf288406280ab0466166a489c717101e170c26489df041a244c3f149df840e170c264841d14ce202a38bc5c30992277c2e184c9083a169438b8459148a1fba38bc7f3077a1d5c3b587490dfa1da420e880b0b7e102c12680a711c61f9c116859a8b871fcc01e804108ce11ac3fb841d1512201c1f587eb077a11cc31587170ff60bec1f286f90e321dfc51584fb0b8528ae515880e8e2f203c2398803073e12a438b87190efe2a4651687fe951f0bec546c3e50dee2a2e3a1872109e12a26544880f096a2a12544c41d0fee16741fa830315161d6c389877b15112a2e3ac859e9513269c23b85d703420ef403584a90e36015432286430eca1d8c36786dd15121d5c3aa876b0eee1bf4378840907ca0ce416883a3145a0cba544c07900ee269c4f3827f0fc609cc10882be950f14cc2c94a858be626aa541c7190e2d2a0628f85ba94ff02ec5124a73862a1faa47ac8f50a3127e64fc81fc94e329cc25644b594e212d453dc8070c5717e403c8077052212e610c82c6896b29c44dd87e314f629c420e84b51016167c3ab862b0ed229dc3f3828b00f201dc25c8a7d94f20b1253dca71083a12d42cf87570c561da402d80570932104440587e314ee1f9c4718a79849a16fa53bc2530b7d29d628e89da94e718bc387495592aa169225ac4b500b6015c2278459093129c625a805b00ae1274222849e94df152c2eb463580f601e42d087550eae18d431587750ed2175c2dd85430a3a164a531c07b00f2298a536c8ff0ecd29ae2b98a698eea1ddc39d4a6780f201dc16382c904fe09342ed8a6591a616fa531c5970b2a14742a185bb11a6175a530c9850ed9297e4a8871094bb15142784a5b8a86179252cc08f03f1295e4c085d68b8701ec03c85950b86164252ac2450fcd294e527899d933a167a528c08703d5293e1cf84a8949b1dec525c75b0e3d29260438a4393c21692489c07900ee244a25ac05b00ae290c25a849c9487010401e8a4308de122c2364a43896a290c23883f10fde) (ReplayFast.packedGroup 6 0x79427d85011146225431a8860962f1f5458b8881107a074c1de81e50a02225c43182fb147d2c5e3ea8b17105e0ef459e4b3f8a0220cc17d882a967b20d40f284fb0a0220dc419882b0a8e2a3a58bc7d503a62c5c43a83bd110a2ce44414b2f8a02216258bc7d5162e21e458e877b149621dc2aa8b3d09e21fcc2ce82ef05f621545558b2e967b140427882fb10a92c5e0e983bd162e207c59dc81d1673155459bc6db166b1de42eb4b2f85d600a418c4b17877a074c51f86db122e1ad438887790d261b5c2ed85d700022c5c0878b35165e223c2a58898966b28b42aa8891165f14cc4838aaf003e255a58ccb1910fe20ec4538825077a074c5974b19963220f44188839105e20d459a88370a8e1c8259ac7930fc6255a599c721166315544194b19963222a444083bd03a6209c597c20b11612c663ea8b18965b1dec595c98313cd2ca658f88889633074c58c882310320ef4593c6db13a92c660e98b270db60ef443e820b0b461d5449685d7163221e2593c7570ef22c7c2eb8b25913615544494b23837215e2590c28111a12c7e10585a0963b175c58cc55510ed2c5e58a82810bae0dd430c8b19084a10844f8824f162d2c6e0db80f7058d2c662058229162f082433c4b1580e601bc2584b13824a048c45c49cb883e272a37dc7f300161bea588c20b03a62c3e1db88b0961b1b6c3ab400785c2001c3604aa783a61b6a061c0c30155272e35a893d13d5259649b89ea8fb7219c23988648fb32a8c4f447d7836e2b1c09d47d58faa11ec24088748fab223423988808fa72224211887c8fa31ed44448805114212b425480f90f9f0e741cb88d08f9b024413881f48f97083c01381408f93223421188808f8f03b4080438987120c023e2c885084621e23e1c89f114a225c3e0c5450a2d1eee07880bc8f2f016c02b849c8f170e7c553449b803a006c0fb44978936019424b475b8eb616ec2de82531062108c41747778df6108c3a5476b916616f23b2ca4b05f62b1c27a475b8eb616ea3b1c17b023d1d6e422842310851d4e25787158e2a15ea3a8c60b139500363d9800c8e9f1e7c3a7474d8f761d323a5c7a70e951d263db87488e871efc3a147358f5e1cd238cc79b0e311c2e3c9870a8e0b1eac38247018f1e1c0237ec7970df91bee3d186fa8d630a144b240698f161ac2010c019004100a600c802880570064015400b801601a2006c7d500191d3e3e5800c8e9b1f64006474b8f9e00323a4c7d700191d0e3ed800c8e6b1f4c00647198f920032385c7c500191c163e8800c8e031f0c00646fd8f8e003237dc7cd00191ac63e0800c80bf017c006405d80ba0032012c0250019008e011800c80430084006406180c2003201dc6b10075001e358800680ab1c2c02a46e18e161b8231ec7350c79189e39a86268c471cd4311461f8ea6187a336c7530cd91be63b287048d9f1d9436746858eca1a12341c7630d0519c63b186708cd31d6c33442d58eb60b5236dc76b0e9119063b586408db31dac37e46a18ed61a82325c7770c951ace3bb86fa8d4f1acc35346598d661962324c7190c911b5e38c87008d6f1c6437c43798e860de21a6c743069904363a1810c8b371d442cd46b58e9e166a334c74b0b35199e3a6859a86f31b6c1bc464b8db20de21a6c6d706990b5635a82d48c931adc16a410d8cd20432320c6670219015632580548c7b192402a403b8c8200ea31dc63b0075189e31e803a800f189c00346238c46001a30fc61f000d2c2e2d188889613083452449c98c122722583c545127d25e614d8978960b140c4ad49cd8c1627320dfc071037d070603881c081f701bc07d41bd80e206f208bc015022d045600a811485c3005c17048f9802e23e2172c01705c90b8e00b82e2874301cc1d043a580e60e921d1c073074503a610e80e8956701ec5594301804a0c021d9c07b07650ed603d83b48127006c0494095803602520e8c07903a100a6010802880570084015410180ee0402097c023025d047e00e811e81ab01dc06a4b03869e0cd2580c5030b692bfe1f984d094d329a42ec4afd871a0dfc2ca4afb8b1e0e042cb472b8e861caa3b4c7690b452bc649685d68e4f04640a746978eb61a5a322c76b0e4d18e657a855b00aa19143b2863915e2149c292803a8ed31da43ab4af981e2091257bc30d061e0b2c1724af588722bce12d85be95e316f42dd825b04b210dc01d4aef8106096c0f44aed81a207a231fc03b0e1618fa575c48115d30ef41f24ae78a3e16f2535c42310c91d061cf8a6b13e51c563a087430e292b9607682c695c728b44698a8095c303fc16246bf8e161afa56fc423150123360de803b119a1a3a35ec7530d792b7636f86bb8eca1aea56dc2650b912b660b1824295af29a42ba4ad5884616ea569c24d0ed31dac3b485bc95a315542eb48c391860152326c4710bad03a608d864c81ab03a406a81009247248c2cf4acf842e2642566c3bd10c92b2e30983b10b292b262ba85bd12a21cf2563c121040525ae29b896a8c8706f402a86430d192b1622785cb15871054209818901b223bc0264ac188e620ba55fc76d0e2610e42df80cb09592af654585d89577118c230804c9573117422f804c956f0d9c1f24ab5873e151428f857295670d641d947498e92166a4cfc023133d2ac62b3829d0bc92abe27d84ec955b1f5c03446438ec6))) (q (q (ReplayFast.packedGroup 6 0x5ac36986929757074c3b687670d2e18945d482388deb1bd43b34ba788fa10cc53b876d13062e9c4f38822974f0fdc5d34ba996f202b25d3c43314ee1db434b8aa303a6094c34f82dd0416201445b8139015a02240f683cb02220eea16ec43314ee1db4551869f0ee22a0c3b3892d13061a5c12985a30cf22de45a3880502220b725d2c655173a206c1048ba0974723a43334ba183a6094c04381e9173f1a4c1db891692f712144bd4689890a1a244dc4b9d88662a965528a7696172c2c5cdc20b03a6094c3ab875512a2263453b81e9078e245a5c6c15f04791f662198a770eda1a5c0e9825311b50b7616e87d788fa2e3216ec61905ba22da32ac7d90caa1f5a1aec44f0b8e0d742e54b978f9e12a25c9c54b10652e4641a8547106d2dc62e585c90a7e1c925b4c47b10611f5e3eb883a947b186445b8b5b147a0eec5214a3d810a0b764f882dd0c351f5e3f1879313851eee1ba83e48eb305ac11e46558fb219543ac888a8f4f155444247598fee1e9c4e146558fb21d643dd882511561f5c453808704121ee440481d30caa07a4349869b0c4a24b449e8a3d0222044c5b8847d163622dc14082370336176258dcb5b13d20eee1dd861a947b021c0e982090fae229c32a81e90d362624349892d0d3225844d3827f043208240f28a3d10c2009c46a8b1b028128f62838895114622b623d8a6e894f2354253830e8cab021c12686550432079428084fb10c2228c44a839f0a9617643bd877d0ca628ac46a88ad0af1195613f821903ca0b04161850109f606dc07b88611146225446a839f0a9628f432a48ad81ee06dc16447d7810e08243dc880903a60fdc4f387570eaa26344968b79168e07ac088823f17260a042ea8b6917211eee3ac87d90f7622b209ac6db0d8a1c74186813509e91eee3eb87bb172e08344114b9784121eee3eb81d30f762e5c47785a30eae26345284b9980da01c40a04b9783a60fdc00a8111022623bc2d187570eaa1d7c4c6892d15062de43118b93047e17541408b910e362e5c2544b918b461d5c49b8b90847f168c3aa892d0bb611f42ec8757131a2de43508111002a074c11f4b9788622e5650486da8c471e2403589c2847f08fc1dd86da847f188c30f865f0c8e02b411f48ef8f6e23ba11fc19b047d2e4e2d18757131a2de43aa892d126e175c2ec847d05022e4630c8647116e27c45ad861f05bb0eec16e83c8971f09342e54b8d8e3612a25c5c23916d608da3ebc7bb04122e2c5c6847b0f762e3c2e485c7049a107433c86990d261a6c4b0892d1506176c13f8219095a03dc3eb82c6971b043c5c785c90b8e09d40858725003e2abc5c64b8f971e1c5c4e14b8f8a662e363d785470f652e2e23d8b898bae074c58c4b878aea15cc0dc87ce970b0eec3344b83876e19a25bcc1d304a202240f447bb8f1e1f7c4e147598fb21d643dd8b79115503b607682c49703002c0114b7988f62de25bfc1e9018a08e25bec027027d2dee28c833f0a352de645388250416168c3aa892d16e52dde09c868502be2dd6056823c96e725642eb4b6993722252562c399145f009c1874959913a155444a47bb8f7622b63df880f13851eee5b4844f15521eec456820b11dd22b622785cb0b8e0624554822512b228bc2388ac5082a104c020805b115a2c0c1ed4a2f889e171c55489c30a6628bc3ff4959889e2aa43bd898511df201c4e147bb889e172c2e38aa9044a1f7c1aecac304ee2514477835d08321eec1ed47598fb21d64455847b12b22dc62eb81e509f62dbe4518b6d8a9622524acc77b1496079427d8501114621844ac8894888700ec38484428eb31d6440780d910e51d663ac8b6896d7066c0a14ac38b962b0c2e34b698f3e1fbc4e1475983a61d6406cc44f0b96171c0c48aa9158a14f402680d901c610641ed8b67870a2c0a3acc44f0b9609343cb84150eb2029c4d38b6104711eee03e87ba96cb14045b1c4fb1056293c41b4b618d4e1e025afc1e50bae13ec5aec8830a96221a5adc4350862233a5acc20b168f074c5a34a098222044c5044b578d9219525aac41f0772074c104808713d21b9437786b30c66102c11481e892730824043893913d12d4e1dd861696a310c45a44b4f8ff223425a6c3c10db5295652a85a0969710845a4c39909512d1e127811303cd2cbe0a0813f020604aa58bc013002a07aa3eccb170fb12c661db8b188fb31f6459788a9104e21cc588883c9663204441c883516622d163bd898314212cc659885d6965f1f543ec8b2e923324643aa4b33950612a2597cb2f106220e44178b3310692cbe0e98b45077a2cbc5938888968b219443e8b3f876e2c9a597c1d3077a2cfc59c8b2f14c6226a5a1c3bd16312cfe0e98b3e968321ac516886c967f0ef44498b2f14c7107c58447d98faa1f644468873110220f420f83b703a61b6c48b87110dca298a4d2c54b134a293a3ecc7d50fb20792597c86510d221ac520c3bd16711f6627d85010fb220b4418882f167e20dc41583b7083e29023ecc50109f61f64432885510f621dc1db86348fb3140427d83bd0fb2221c441863510ad1f661de81d30a0213ec3ec8b41165e0f925a0c6f30d6e24dc3bf85d70a9621b459bc087083e0f2a597c3bd05f621742a58b36963319a43bd47d9877a13ec4348b2f1122107c52787d90e252c5e3ea8b19162e21fc45583bd167b) (ReplayFast.packedGroup 6 0x26604c886510de0b762118bee81330a0416e40978132209c1048ba50132209c40687bd111a0fdc0e9865504a6129c5bf80970d2618cc3128773047208dc53b8bdf0b79025e4398ac511522dfc40687bd03a6094c0f48baf0eda1d9c3b886c70c4a2a0c11c809717692ebe12981d303d202045bf880d0f7a29dc20e843707ae0f6c1f582d710c6009c5dc83bf05e62ebc0e98bdc958b243c5628bef94c229da562c25303a62dfc40687bd086e26143518bdc894f2e9404c8827111a074c32a825305a622a4253876d0ee21a5c3638a8303d2025c4598ac4812f10dc04b4ac583a61a5c413880d0f7a2f6a04bc08110e62b141f588630732025c2594bed861a0bec44b4ac587b20b5c1758ac510c5129e439882705a622a41fb825314ee2bd42de84370c921a6434d89610d9226242538527113d129e439880d0f7a233c25383eb10c6009c5f5819d032604fa5f5c8b717cf0e4c17b830c894f10741eb83d51776020416b8863004e129a324c41d101a1ef40e98679168e07a4088863f01021a2c1eb83db07d60b5c431802717720efc1798649176a08f45d7c6a30d8e19fc18384a307c919260cc815f0a2a192435a42d394c229dc57a841d086e243c129887303a620343de81e901020f6c16b82eb0b46218c3ab875d0d922ee4013830b05a61b6a04ccba507ee195404c881b17ce08240a1c7f50f4a074c1298be90eda1d9c34b8625125a07a411c85d912ea03145d7814297d3074c1298a770b7a0d2c369867b0192034411c81e90d2e1a8a5f3c2090502219c3fa87a503a62f94444821903ca16cc1f58857004e1c1c3b687670d2e1b1c4968b4715de2d7c27d84851106221c45b82fb119e0e6c186470783a6094c53b85bd0696050433d80cd01a22bbc4d080a48cf710fc31387068283044c5a381710cf605025f2ca6104a61fd43d281d314ee16f44c286a317a603445f1c90f03d12f4e1a581d304a61bd621f87030e12196c5e9803a81330fdc0e9865504a6026437a87dd0f1a11ec2ed8be18ef225443508a7715ea16f411c823717bf10dc0b58bb28deb08241fb86f516fe074c1298a77086e11ec2ed877b0ef21dfc34b86a115062c5c11c8b1517692dfe0e9825316fd2f1637a83f703a6094c53b841d086e2f1423d85db0ef61de434b86a1162e2f725bfcaf50eda1d9c34b862516fd027604e8a7691672bd44598aee96d711f40e98253179a1d9c312892d047208dc5b585d8979b11f40e9825314ee16f421b86d3119e18fc45b8731179a17643bd87790d2e1a845eecbb504712f362ae85530a5d1b4e0e986d297971fb43ce83f710de082c2d180a183a6094c3ab8951131a1a8453b8af5013b08e421b8bb481332e941fb86550502027440b8bcb104608640f285b307d6205423d8099014210e457a80f916931dc454184ac81431f7405088b708f61e340e9825317c21db43b787710d2e28ac541866f119e2f7c04d81ed02da285c5ee466f886e2d22050c47b05ee0e4c5e685d70ef61b1c050830c813311ec3ee81d304a6026431e8055116e197c3378be315de1a5c55f4be383a6094c5f0876d0ece1a5c3128679015a08f4082816702292f863c687dd04a629dc2de843717be233a04cc47b05ee0e4c5e685d70ef61a5c36381e901320c325efc52b17bb13ec4104bcd8abe20725e5c20d0cef1e343ee828104a6168c3ab875512a226344968a7715ea16f433c843702ea11ec467863f0bae22dc3988bdc813b2e9432a820901390c8e27d81e4813b2efc13f809d00da01c410c847b162a1c4c3278ac7027d02761fb809d0147094c0e9869703d22bbc33c8111168e2c5c327828117be1dbc3b387710e5618944968a830646175c0518bb513e208f43418bcd0c31028e2eb828103a6094c21b87d7095a12a402a88b701461f3c33b869117962dda191c28103a6094c23e85d50c8e22dc30f88cf16ee0c8c292851697bf094c0e9869715de2c5c53b843717b72f6c5dc4bdd8c7215442974bdb877e19a204ec3f70d461c4c3b6877b178e1a644b0800108f6175c12985bd14ee10dc57a828107ee18e45ea871b0aa212c45ec811302e202740a04bd98c7e2f5e398852e97ab0a0431e88b70cbe29dc21b82530b7a2bd40e988cf17a705ac5ba4bc78eda074c58b8bbc977f2efc3b68983178e2f462d18804978f2efc3b686970ee22a0c3b3892d0c4a260c363864f178d2f3e17584ec979b156c0af4bc783a62bbc12986790222074c0f48b4707ee2f3420e8437178d2f3614081d304a61f5c02a88b70cee1a445bb847b095a175c51680a3179715540df812b027d2efe53b8af5083a10dc5e28bbf0d2e1b1c4c18bc697930f5c4374bc7978a074c58b8b4704a607a404088cf0502168c43788b707b60b5c175885f0726009c5dc82f1060d2f160e98253100a1fb45e1c06d00e6168c3ab875d131a1b240f4808107b60b5c1758bc1861e1fa25dfc0010ef60a041fb8bbd0c661d842d189f30c72226a5dec77b0d4629dc21b8af50502074c1298679168e2ed408888cf0c7e08f445b868b08fa057c31c85d697770bac1ea4bb98cf22d1c5dbc11111912ed65a38bb38c4e197c0564bb1921e2d625d7c55d11092eb60e98253175625d43bd87790d2e25443508b79168e29dc11c843b1752196c4f84bab83a6094c31e86190cbe2eac53b85bd087610f44f886d3968e)) (q (ReplayFast.packedGroup 6 0x156c30488988733113c4f3875f15062c541058757131a27ec310875d0d92028c5e688cf17ee2d041fa839907aa0b5c5174bf7979a113c10589e70eae263431081d305d60f6c0408bf6972b082c4f38757131a18843af8a830eba1b2405185d70bb628b42a88497162a26344fd8bcd03a62fe40408b9497f326345fbc1eb02222fd630d8ba9877e1b6a5cac44f172a0f6a5c5c47b02722e2c04b8ba917ea182443d4bf593ce2f763ab8bc783a62ec61de86da9753082c4f38757131a27ec310875f1506028c2eb85db145a154458a82810f9e2f3425488cf084221e25c5c225089e10545c58aec972b0b5c58a82810f9e28bc175885a97172d545b2c3db16c70bac1fa4b5581ae01f4049475983a6093c0dd8b470d321a4c51586250eb215d25a0c60910b92bb622783d507ae1054209834f81ae01f405e834f00ca0cd2531c1d315d904e604b8139111622245318b238c12221c58dca2d1109298e40d820b10ce074c04b80870b66028c58f87570eba263451581e9049a18244438a63083a1fd43d285cf110a14742a385d90ae60da40a94a63963e1d5c49b8a20847f074c5c54153979a2c6c1a188ce8273025c09c823f02a62064411881712730ee453141538bb60a042eb820902a621c43ce87ed10de21944f3860901461d5c3af886d131a2a0c2a889fb179a233c3e784210951054e2ed8b5502a621f421a8431164508fe23b87f11032219411f887c8273025c1fb893908f6176c2eb8281168220943ee878d1046205c30488210aa222dc09c8b5b041a279c475824f03a6168c33c8ba90eae059c350823c96832d8c438860916812d8e21a84311646229c30488a1145a226a591c0870412074c4f387570ebe2634541862103d62c545ca4aed84a22bb258dc5d5179a15cc1a588ce8d0b22dc32ac68502bd08fe23e8655050208fa49cc3f703a6025c23d85db050224e441287dd0f1a208c40b820d13ce021c30487570ebe20844c68a8316f207a4254824f0f9d24e62ed82810412054c438879d0fda21bc4f380a30c121d5c3af886d131a2a0c4fd8b9682a708242ed82810bae074c0438a3d1646229c3da8609114215445e681391636093c0898b4712721a4c1dd862502a608f401c80ac96371ed41048087147a1f443898aa30d2e2c6c5a2c11103d52c8e1048087147a279c32a875f15061f5a4fdc1d304a227ea11fc0870412074c4f38757131a08fc0f54a3d80e601bc03684b3014a194c3894655810e08240e989e701461d5c49b898d0c4207ac0888a3c8b67082c2d188eb16f1028e1058bb0812f025c32a883d014620b44188811168a2d943bd87790efa1dfc363895114562a0c5b18437087216ca0b5c2550b7a05ac11b45b3905a1f843c882190b6216cc1f5882b004e2f9c5e388cf116e13ec41b839f0aa62c8a5e6c281116d2f1e12a85bd0a562f1a5b1c47b03ca08642d983eb16c52f1e27d883696cb025c41e8b6516892da638d837506192d965b48bdd0bad2d1604b881110722d1404b88390caa20f43f087911062204410785a30eae1d7c4c18951150611ec2ed8abf05022a6421b8b65116e233c12a85bd0a4e20d25b2cbc710792a662ed82810b7e16ec25487d704aa0d1446840a39062028c41c8a990efe2a0c5b48b649533028c41c883115321dc4541843317992a6641880a310722a645b485da8147028c107881097bb079427d8b90814720c4051883917ba2da42ed877f15062d962198b6497d71f8c005870a97bb10cc54c877115062f3623d8b6596ca079254cc219050209fc21987e10f2216fc2dd824d04aa095c16180f71532233c45b847d095a1c3c4968bc7937220ca54cc529064620da051c8310866168c3ab87550ebe25444968a830b7e16ec3eb825504ae269c3f08791050222dc46785251069025e32a809701462a625afc32108112a6641382090f9229dc3b88a830eda260c44685a311521f540f2850109f6218c52788a48147025c32a80a31532206c40c842308ee29dc3b88a83013e12b254cc209014529ae2198a6a8147025c0e9865504a6028c40d8819084611dc53b876d0ee21a5c541891f03d1028e04b865501462a62562c7570eaa1a84496823907fa176a54cc8750eb6086455588670b660fac3ea8857077a2d7c441877b05f62a62555c1d304a610a4562475b9112243c4448a6104a6074c44488750fea1e94112875b14ee0d2c21781fb169a2ee2051c0970caa028c5bf8bdf0f421fc455586930c6624b43b98bcd0bb52aae5ef87f10f422dfc0e98253044a2dac2ed877912a21a843ad8a7704720d2c5da40a397ba08941408bf50b3a028c34c86330d921dcc3ad8a7715ea0d2c21187a10fe208642d98aab004e05044678bea81470a040e98253162e19e45a381110146108c53b87670ee21acc4968a83116611dc58a8bf081471fc40518bc697eb0a040e98253130a108c53b876d0ece1dc434b89830d6624b45418b170cf22d1c08885a3100a2fce4598bf188ee1f5c25488b7119e186c19c83c10811261643e8a610fe21e84487898517792f760e9825317ba2f7c3d087f110ca10cc53b87670c4a24b411b85d912ea066c5d54bdf884611dc53b88d30bb51d1e2198a770eda1d9c4c1892d0b461d1c2ed4bdd81321f64432842308ee29dc3b3892d0bae079427d8ba590d2152c4364ac594ee129e3b6869711b5) (ReplayFast.packedGroup 6 0x16f428f88848723025c04c809d0c0a221c445881b0722219c4c282530fea1e940e988db0c661dcc53b85bd087610f429584851641261604e88670132025c302888b04a6206c3fa87a503a6125c46d475983a619de12988da8cab18fc345825303a6261224bc2530d2618cc49687730bae29dc2de8551087610f42958b208723025c04c809d0c0a0864443888b1036125c1c88a770eda1dbc34b8a2b0baa1fd43d281d304122bbc5a389a910ae1214590839b0a5215ca1c8c5d50fea1e9410489a910ae0e4424183fd085e10b45e68759119d0e4601382090baa0f0c3fa87a503a61c1c3b6876f0d2e28ac5778b470cf6054c1c8834b0ae5125e04c83c3012e02743028219110e222c129881b0fea1e9458d877b0ef21df434b895114ee16f4294852b1352215c193c28103a608242218aef12022f3433d863b02220e5430f82f1064d0de645b85470ca9027604e8379092e2f7c4d3878d0fba094c0e98be0892f027404c80970c1e0de423d882104a619dc53b8767125a125a459c54b103919de41082810f1a1f7421b843917161de43be8951145616f42958b210f9e18fc2a88691037a15e204ec3790132025c33b8b3317be094c0e9809d0bb62d941048a3d03a622cc5ef879d16d502761048a3d03a622cc129877b0ef21a5c4a886a1002602725b2c43314ee1db434b88db8412236a599c60f08f62cca51ec7ed0866021c51e4b338502094c0e9820911662ccc3b687670ee21a5c31286b3125a2a0c009890103d22d1c2eb8111010e1fb44368a2d0aa22f345908b77085a2fc2599c1d3041222cc140825314ee16f421b843308461e743f6886d0a3e14ac590863f0aa21a2c2eb877b0ef21a5c350898592022ed44c24b2985d60f623b2c3bf07c919de23d86768d4b06ec29585748027004c00a81ec8cef0de404c80970cee183c12981d3041222cc59486a50ef61de434b8951162e29dc21b84230fe22f6a352c5db0bae28b42a8828103a6082445987650d2e00045a387cf0d4a108c52fca7714be12a2352c7f10d492ca60e9820911661ec4400887b08462f7c53b82810eda1d9c3b886970d6624b45418901168e04445f84b238aa6057c34587fd0c7d1f3e03987ce930b08f4088815e8cef0de412981d3041222cc33b877b0ef21dfc34b895115062c5c53b8437162a1b6c1df8bb88cef0fdc04c80970c1e0de410c85db0bae19dc51685510a961d9434b80010ff21a96104890102222d1c12981d3050222cc5e687cf08862ddc21b8b330d491d9614081d3041222cc12987130eda2c5453b85bd0c3210dc295800113e119de10485db0bae26a413f885d004e1d9440087b10ced1d963b288908cef1a8c3b68bbd0d321b245b48bd486f30de404b80990c0a20921bcc099012e0de430288710c1e228c33b847b13092a761db83e4930b1dfc541877b0d2e2a8c3dc880903a6082404389fb03d60e641e286688cef11ec33b437986f2261443f8099012e183c45184770f7220241048a9d0ef61a5c4fd8b4716162c8c4304b0b843226a254ec60f114611dc0504443841227ec5a388ce86f3026404b8379130a269c3bd877d0efe1a5c3638a2b1506183c1fb820913f62d1c5b788a30f7220241e18219153a0fac2218860953b16d4585841d13522a744304b0b87aa0b5c280886115530e7c51749858132181404b444388f60e7c52784430ae50de6104809701320de43bf8a830efa28ac3bd86970c0a183c451847b07ee20245a381d3162e0a041e189fb0f9e2db45c3844309511d1e1f58bba86f311ec1bc46778c1e04e21bcc60f0c0a04e645180a1945a227204cc1390142208c10488891046094c0e98379013221bc3a3843314ee1d9c312892d047208dc2ec86770bb50de640287b51112208c0e9837910fa1f4c5ef8a7705021db43b387710d2e1acc4968a8312022d1c0888bf28eb7186c5e640a18272028440d820b0eb626145858866930b0f0c10583f717c9028610680a08cef066c5d340a1866204e40508677134d028609c87d9014202645ef8bcb10c91f662198bee85bb254c53b409981321f645df40a182720b7423b8379130a168c3d087f101410de61e18bbf16fe0f0c5df8bc485bb0f0c2ed8bbf05ba261209cc1390ef6260c1bc8b2910350de609c8b2d1046082409c8379012e2cb4453847b104621bc30488a10ef61a5c5bc81d3112620143da877f15061dec34b8aa3010e07ac1cc83c51672226a1e2ca09078a0e742544399879e0f342188a0886f311ec09c839915522d92193c8cf13e222dc30b8551064e0de25b2c87d03a62d0a591c3c30efe2a0c3bd86c7004e0e7c5a5863b0d7a2bda554cb2d02710e6609c877b13060e6441287d1963e229a258c39f149e033425844438696110a1ccc09702722cb41fb8823041218243bd869713f6113c554877f15061df451587790d42224c4508b47100a201c3da81d30a960e645c3851d0b9e09344a28239066e2ed21ccc8a1100a1ed41e182810fa2110c1a58bf7170d04e609c839911162d945914bfd873614842b94b6588e21f54227841516aa2d941eb4b239646025a1ccc47b0732229c2eb80970c122fee4508bf78a96224a5b9c02706150e661cc847b16e52e562aa889c873311ec1cc80970c122e2e4108497945a207a1ccc13908f6025c5c58b950732125a5a0c02716d10e662ed85d70732)))) (q (q (q (ReplayFast.packedGroup 6 0x74c250892907d22cb42a38653167228741db82fb10a5194e3be8a2b175e1dec34b865310b21ea44348bfd04121e8a596c85b16fe245444747a3810e27ec2218b6d11a90f8645181d3044a18445a4889916722242050c61107da24a204ec09d104a025c305882301421e3c3ef8825028712044e188188143208440f8b2d14590276050809d16b6050c1f088a68287025c0a18b930f452ebe03980710af12e9e1408b978aa617624aec53d12b92e4e23884810fe6082c0e985a10eae263458b8755125a1d743648a2b0c462e4c4e18a9b0f352e4e10585a10eaa24b424086230eae26340e98b170eba1b245158a9b10a91fce03b807b0fe6112426b4b7f90f21ebc4e14b6d8cc603ea0a1c14316d9054e0a98b9291df006c00f879f08b20f720a9c07700f612d426d4143841616843aa892d0bae15442ed8281145a074c3ab898d162e1d74364885b0ffa054a050c09d01422dfc0a188a70f471204477887c8287025c10585a10eae1d743aa8937131a24b40a187a3012d2e4e03b807b09b12c4622c85ca8f4711c42408b110f452e2e2a385d88c47188c3f847a3844a1e8a522c34116411e8e3d187ef0f3e270c43247a387ce29144e687a30fe61d425bfc8a30fa31ecc4018481138621ea050c09d16b62dfc3e88755125a02825c3c2770ea12dfe5bf8b6d83a608945fb85d70ef22e1c5b6886e970f201c3db889b06ba21f41de8b3911252dfe10485a10eaa24b45b7c5d7145a152c4474b6d876e1b6a5adc8a116b6228a5b5c5db0ef62da64c18b1e96b72d6c5b2c757163d2d6e0e982250db62d263d98803076e0ef4436835d10f5027604b809d0c16229c45183e18fa221843ab875d0eaa263451586c9125a0f8410587b910122a6a576c71b06e60c3254dc9fb004e2d1c2428aed0bb2154c45b844307362a6a576c5d516420e6c2b98349145d0f863e88755125a1d74364875710c2228c3dc88090bb6175c140855102a722dc4c681d3004e110c1cd830d07c21b6a04ec09702a60272522c3e715d9054e30588a711461f443ab875d0eaa24dc4c6892d0287054c4ba85d90aa6082c4fd87b9101212842408629116e1c242218143068e259c2204153931a2d64515893704161ee440489fb090a054c0a1c48110fe27ac438813987ce11145dd409d813a1dec4c1860b0fa102763058138812f025c522860f013a20f4418847b028511e62a981b908f11a9659986a513e210dc29485ba8d4b10e4258c2570b7d050e0a1809d106e291441e87e10f2220c440886a5073e2d242ed877b0ef21df43bf86c712a228ac5418b33096215cc2948b64896320dc2ed877912a22ccc3bf8a8310621a942a985510fc21e44258866f11a12d2604e883d102220c40a18a45106e1a941cf87e10f222d242eb877b0ef21df43bf86c712a228ac5418b330ae614a45ad4b65873e009c5178a4f061a0b2c21c843305ca1af431d4b5b89622c840138be6969302745c8883c96670954598c52b0b791a9641586a50bb61dec3bf8a83043226a44168b1b88662aa625688b5954622d2352c7e10f220a0410c8b930bae1de43be877f12a228ac54186a5155210cc4d4882c955316fc12b8b9691e32a0c4784a45813a291441e4195832a067c09f4a45906211ec5984a179066155441a4649850218a4590873904aa158c2d9c5270b79050e04e8097107618140a14479948a17620a1c09d10722044107809d107220c441e8097028620ea1e2c12309e50b4e5aa83da8287168c3aa892d08f6182441b8a2d1069027604b8099104e050c104882705a622a4129809d0c661dcc2de860f0733229428f889e813b209c12981d3073216cc41382d31152094c0e981e901020f14431888d0c1e22941cf847308f2009c04e8a770eda1b1c5f6409d83a62bbc12981e901020f14431880d0f7a107421b83db0886027445b86c50d9606e44a88745142e19245d745b38b66209a514cb4914ed16ce16988a90c1e229416988a904a6074c0f48081078a218c446839f101a1ef452f841d086e10e41ed809d0d862ee431783908a930bcc1f243c587d62ca2169c88d04161f6416941438132025c455860502850e6646d88728287026445580970c1202644558143078a223441388a9163e1d7451587570c8a263449b88730b66028c0e98549083a209c043820b101a1ef40f5839914860f3c1a48a088b8b0e741a485728a9322ac41385b30146082c0e98549010e28a40f44549904e074c28e80870733227c452880d0f7a07ac1cc85490796282419d87c28a93128c5ad857306ee152445b43c58132025c4468827115221cc58f87550eae24dc4c6875f150616cc105880d0f7a074c04381eb0732182445283c5122d050e04c88ab012e18240a1439185e61d920a1c099111a22a4413820b114a16843ae86c90eae263445581d3012e02740a1824d0b8a07a404083da8287026441388a51152082c2d0875d0d922f740a1416b877a245a0a1c88d104e02744558881089e0f6c2e78b550a7a105420c83850669027616b82eb1552218a04cc0970132183c04e809701321814445881b0fea1e9444383910286219c0b589750bb2154c12981d30412236c319877314ee10a45d5416b90ce094c3fa87a503a61de44a886a114ee08e40b58a3d885210ec21e8bb28287082451e83c302860fdc3ea4a3d84a6176c3bc8951130b) (ReplayFast.packedGroup 6 0x2ee20a1c6a30ef6050a202c20910da094c0e984a108f21db43b386970c4a07a411c80810f4621ec202866888f320043d8844389022fa21cac80105b2094c0e984a105022cb41f483ed10da217446d8087090a2d2434d86190eda26243308a7711aa10f407d42d984a6074c59683e907da110c19382d90bb61dec3bc86970cfe25443508a770b7a2ccc11c85290412074c1298013019218ec4808111176a187c21484010a92214a16cc20903a6094c193800105b21db43b38697125a175c2a588db10d10c9e03787ed0ec21fa216cc2530b7a147c2948b3314ee0b641ca8a7708520c9a1cac79d10a618ec59080270d7a15441ca85d7126a2bda221c25303a621b41cdcb9f11b50c9e1298a770b7a2ccc28f82d90a520a0419084970aa219545b085d685b30a040e98a6301921a6434989610c4a24b411e85d70aa215c43428111020e04ea095c09d012e04ac193864909020824221839b100a1ed423c876d0ece1a5c496864f12022e9c4ba886f02220b6445b4479888619cc1cdc4810412094c0e986a70eda1a5c480811108f212141cd46a7900a1ed43538781890a188a3b0c08711b6268446a46a7900a1ed4250886f07ce217c01387068c9308243248327088620143da825303a61d8424183fd06f31db43b386970c4a24b44808b47046e2e9c2ec811106f10ff6241825303a629dc59983fd085a10bc11c88cf0d4e22dc3c08ba68ec30c9c22188050f6a094c0e9887d0ec21db43b386970c9e07a443780810f451d8619384430ce720143da825303a612845f4864f0d26236a327c92d174e25d45d5464984120c9c22188050f6a1924319877314ee2ccc327887d09060b72327c41d100a1ed4238864f090a0c82327cbc916aa1052324c44304a612040e981e9010221f43d1847991b621ba221c25303a6082c2d087570eba1d544a8898d0d4228ac4968a770b7a2ccc00981e7174e298c294851f0222110c11b8b230bb1110e53181d304a6004c2ea8baf13e2195434183fd17190c9e12981d3094222843d8880104162c7c05187570eaa25444c686a1125a29dc2de8a63069618fc398852f026a050e11b85130bb104d63ab895114ee094c2de834b131a082c53186a11642120c5cd8bd28257027412981d3012e128409a84790256176c3bd87790c9e1a5c4c189510d4229dc2de8b33046e08e4294851f0412050a095c2090c920c9c480811102560f9c42f8027073615441ca82f70bae24d4186439b850220145e682d98c8e20143da825307ce217c221861f0a520e6c16c85bd152628ba324c25303a6082c2d080a3064e1d5c3aa801312a224b453b85bd0bae2e9c53185290a9615445a7447984a622843d8880104162c7c05187570eaa25444c6892d14ee16f42ed85d714c60d2c590863f0ab62f5a0a1c0c903a6094c00989010b42044440288cf13e21b7c341815f00a606e423c819716fa0e8209ac097013a04d410481428c4729dc5998321887a10ec59042dd885a10bc590414384a6074c1938b17168e050c09585db0ef61de44c189510d42168453b8239100a28f4437412b82560ef416e83210ef61de44c189510b4229dc214886e85bb20143f685a108520b72190c5d70aa224040888b4703a62c5c5e686230b4221bc5bc84291642186c53b83210ece1acc204462383a62c32095c281168e074c58b825302561dec3bc898312a21a842d08a770b7a2014437843d0876147c32a412b8502175c51686230a9604aa1eec3b7123104ae4808111168e201432485a102561d5c1ee86728c47175c2a88a2d050224040888b47179a0f743ab85a10eb221ba1eec1d304a625443508a7714c62dda193c6930c6624b43b08a2d0b42226a0a1c25303a612840f480810f46050c2ed877912a2188a0a1c1d304a607a40408b47162e0f0c0a1877b0ef21df44c189510b4229dc402887d083a10b41ee82eb064e217a324c06d00e220142d08675027d050e2eb8551145a0a044808111168e074c1298b1715de050c1de86490eda1d9c4c186b30b4220143238b210c3e10b45af464983a6094c0f480810c4729dc20e83d682870a0443e87f10b422f343ab86a116ed04d6450825303a604d44368b1f0eae263446d41358416050c09a897c8287082c48741358416094c40087b103a607a404087a310f604d442e82eb07ba10745f74135877a082c2d087570eaa2544317892d14ee0f942eb80d1085a0bec17b8648813b025c04e8135104a1f7c3c786030286188a3e8c93d0d69188e0e9881f0c460fa440b83b71675188e301892887c30edc40b4135813a025c1f081351146184431189288f4711141eb46238f72202425083e907da21c44308b49010e12143bd8ba7116e18f433286230d3624f44c489eb11aa033407d4623810e08245bc844301f60e6c16f88d516ae28ba09ac7d104122cb41f683e90c2211c424284810fe62dfc2a386230e3a23a44c6877d026a1762311c62313861eac49f879a8c47215449f8876826b188c0e9813508921e8c4e1413583a62c5c5a3885510ca21dc4fd83b7010e0bec59081eb073604d23e8c6110fa12d261db81d30cd12cf622f85ca8ca7292c49f43e1813a025c1f086530c2224a41f48871076e2cf2596c6111251194e30881d316de1dec34b86530216054c1f487ef171e236a3d1c5cb0f3e093446d46538ef6292c33f80a10c22)) (q (ReplayFast.packedGroup 6 0x1d5c4a885bd0a3a074c4c680130eaa24b4051820b09420de41ca83b107ce13f42c687ed0a8604d42eb4141813a025c0b3861302a6094c14081d309420824014814106f2021c46d88050d261a6c319862f13121dcc53b84a7083a10f442f88d501ee03ec26a866108e2186417b8a9c8283027404b81670412094c0e9852d10de05043b687670d2e07a404082e28ae3120c4dc42e38f4605ac43e41418c26054c014886f05c620143da84a10ae21a4c31782530b7a184c0a9802910de0b8c42f8027100a1ed410484a1112605042e8457194ee094c2de834b041227ec4808b4713e2044433d8617078215c2296c09d012e059c2508649072b0e54051879d0a59192604e80970c26054c014820914c2129e129809d012e16f428e84a68c47074c1cd45d194ee009c10485d10e0d0bc65a388050f6a0d2c33d8bb91642224c1de82f10d110e561048253050215b40e98b1f01461d5c3ae875512a22634364892d14ee16f400989fb06960e5401386230bae2bb40e98253163e1d5c4c6895114ee16f41a5841d0026028c5e18b208c47009c5a08b4f0aaa14bc39886bf0dc20e9457b43958fd2216459083951371174648682dc8b87152434944a78c260ec427e84a7063515c610482530a921d9c3aa8a770b7a16841a5880510be224c59082fb0d1115260e989168a5b082443787ed10a6009c2d187570eba1d5409a89510d9224b42eb8a770e0e2d0416e44a78b2e16340e48375871615aa0b3c09d012e0dd40b343fd87d224a21bac60d064507ae306892882cf02742b681d3012e059c0f5824d06ea229c10583fd06f221c21fecb1f0eaa24b43ae86c912c21d5c4c680a3041627ec1fe437586ea09dc40387b70ea10dd612681d304162c7c3ab898d03d2021c1ba449780e601b45e0437586ea181c23cc5330b8d101624185d686eb116422e844904661e7c4a241eb8ada074c1ba88090f72229c1058b1f01461d5c3ae8755126e26344b086c9125a27ec1fe8871010e07ac08889eb080a2254221c48513710ff63dc880905020f9c430802707fa0bec17b864700aa11fc34881bf165d0ff6186830b0e3629120b3c09d03a6025c0b383fd0f6e201c453860706ea09344a2845d075e14e426884db08e20ae42c985430f06236a1fec1d304160ff4126837888830ebc26d43fd86ea2c7c3ab87550ebe24dc496898913d610741fe440596422f341a383bb07990ff60438613112a2e542eb847109a213541d880f711aa21821bac607137d0d360e682c483370ee42054167813a059c3db8807114e255c4374167813a025c0b38471033621c43f7879f139a1d420cdc20b03360d342d0820b03a61d5c4c6837503d1066e1408251049e066a1bac0810f4608a6240887e83370934105856d094208a4404880b00520b8c43080270b421d743aa875f12c21b24496898915da18f402a86650d2203ec0df80a503c61f2a0b3c09d02ce1e24035880912ae1fb20b3c20b04fe027404b8167033621c43f7879f0a662e1c30385d11572073416284cf0b26150c52a419b813a025c1a6820b0f72074c2d087570eaa2634317892d03d2079c2eb808102221e8c0cd887e869b181c477815312ad0c860e6859285c70ec449042298c0e2c420cdc3bd07ca2fd41ba8bcc82cf074c0cd8b6902cd066e105894282cf2c7c3bd85d70dfe08a412782510eaa18bc0b383bd07ca103c2058375067a2c820b6c1bf0275059e1278251049a082c0e98167179a05b4040819b10e21fbc3cf89c910c9066e0cd87a310fe181c2e5416d97f21d5a0b3c7550c5e1d7436485d70ada156c1b5837106ea2d041f283bf10d61d5c4c6875d041612840b3816d03d602041eb819b88b2111443f416d8222187c30b872f0c761ae429682e30699059e3ab898d083a11043818617022207ac04083d6813b025c04e812b104205b40cd81670f1a1f7412981d306410de60438be286431de44a886a114ee2ccc51e823883371e343ee84a103360ff43bc8167916617620afc10502ce057a0cdc78d0fba094c0e9819b0bb5026e04d81ec83371dec3bc89510d4229dc2de8b33047214a4064867b080219a20b6c8210f1a1f7412981d303362cb41f483ed102e205404383790baa1214311876d15461a5c4f581ed064214ac0b68ac886f30edc0e982d90c460c9e334876c85b3154417b85c28337208c16c8821041a094c0e9819b094e1e343ee8780833729843c687dd04a6128453b85bd166614a40cd839485b3208c410820d14c21e343ee825314ee16f45998a550a521544590819b8b4223ac531412b813a025c09582d903360c9c104837887fb094c0e989510d4229dc2de8b3307fa08e429480c90cf50de622184050002094c0e9847906f2101400085490d26125a2a4ca770852193a24bc759080911e6029848317591016000840508871fe42a58a69175d101612981d3094210141bc8442880b120c4ba88d317d10c9e0cd82d909422cb41f483ed0412074c12983270002101424287590c661dcc311440583a6094c19388530902009c383876d0ede1d9c34b86c7145624b454d43958cf6120c590419b85b21ec44008395080a0fa40cd886c880b20043d884050337082412981d308f21db43b386970c4a24b448082370bb225d4088819b0c8e2e1430f447984a629dc2de843b087a1b4c31f87310a5e074c0a18697170a) (ReplayFast.packedGroup 6 0x1ffc3fd815300f601e402c805b132e200c30085f509f61834405880f0ad616443fb85550a3a1b9e21986e6932f054c4cb8b4496b71f9c5a3c0bb0831265e3ff8b5b1016054c5a387fb0a8a01ec03a843316822a043f5876d0636292c4cb4b5b8c0a054a5a3cb470c0a202a5abc73f1693292c5834b478a021fac3fd87ff16822d1630887f682a7042c2d781530fee13ec26e850109be1fec3ff88030b8e1fac1ea880b0fde2d0655a84330e7a25445404b3b925a27ca598c4710c5e278a597ca83149d2c8e2388b11876e2a3a53ac4810df529ce106867888db11b43fd4a6f83aa2d12511c27f128d23fe26987f688db01ec03a88ff0b3e1d54496862f08da1fac51187ef076e0f94177831b09fa29bc401446d85f611b445f4a2394ea13f4175880314e6152c45f48ff8b3e1d5447f892d08f61fdc02b805900b6120437d807708e201ec26984450fde0edc224880b083a121403587870b3e288c3ab82d7126e254453983cb0b7616fc067834902ee233c45b856109ee06742ec4aed88261bea574c30106352b4e1428ac301ae22ea561c21103e92aee0e7858e957314244ad401f8402007c0ff4a9b83e609a6133826900992a4e0c98b9694f716ec2df852904ae27c2534c8ff0c5e22fc1f2855f077e129a110c2210051298636b877e948f0d7c073804c948b0f0430f4a3d947a117c4c9898b04d6172251ec5cb0b8e09b44c54a3787620f9c26843938cde12a4256839301962342501c2950bcd273630481cf0b2d1d961d8861309b50e561ca8414873b0e7421888b281070b2c3b240098012020a179c00905e52576004895c9393002456149c380122dc24d6c009135926fe0048b8086bb00241ae405f8012017a02ec00900b901860048060804700240114025801200924d0c009157525ae004896a9327002455c498b8012262a4abc00912ad263e00489c28ea300243a84945801225124bec00913911c960048724809b0024026496f80f601dc51b494383aa001a049c09307b524d63ae859e92430bec5018a5c923312042eb48fb88b2282a477c27301c2172a476c0dd058923ae070810091b30da445b48d3840e080a459c47b09511fce2f885c68f7f002401181d313ee1bf23dbc29113a11ece4b783cc8f5f14242db43fd8c220ff23d5ca610b751e8e2f785e48f3f1204516479b8afe135a3c9c6090b911e3e17d876b877a11cc1f2471b834a0b1a385c42914451c062aa85d88ba31c6c1d245838902176a0d7c5ef0bcd01161f68318808717ac2c185e6803710cc4f4400f810e1d6a004c00f0f6e002400d85d1001e08643db401b801e1edc10c800f0f6e006c2818201003f06bc097401b801e25043db40098012003c3db801b0e161d3402187bf008a003400f876b0a061c04382854b02561bf410c828503fa048409781ab09e6090c569871c808b003c05187b680870a4400787b70d5e08642fc81fd0bca00760d8812e8037006c00e821503ed007e021801f008a00742a084ec8d5f086c327c5f9135d003e00787aa893717942b38019825e0812007c00900321c0424d801f003a193c38586af0b421ecc3ab875d11d21e3c1e284f10f5e003c27684fd05f61e6a007c64512a2002428e85330e9a16ec3b4851704b2096c168833d001d1e3e35787b30a861ebc2aa87bf0f1317f44f746af80121abc2a287348d5f1abc148800900321c0424d85a10eba23a446c46af80120064380849b0c9e1c2c2d08755125a1d74474856d0f121efc2a5812b1266175c3c182830d5e1be402a4783833a13ca327c01b003a08440fb449b840e082c24d41b792fe1cfa00cc0090e0a085c0db800d0b3e1d7451588e9003214143cd8b070e6906de10b864e80330024382801f00320074276814f0a3a06dc3d785450ae91e0610981f6801f1e2400788c886cf0d9c1d2477385b623223b5c0090a3e1cd23b0c4290b7d1d6e1dc842907951cc61cf85788e5f10cc53b47078c761c0e33681148df30dcc27846f582c60922089c113176d0bde24282f707c91b862ad86188da71c6c1d046bf84b22cc235ec0a704891ae630489928d5310ec2dd425d8c4e1aa412e46a784ca090a24dc49b0f251a8e0d481d086f308341bc469b86820d0c51a469981a6033c51046858be6172216cc48505b119ce096828d040519861e28125060d193e27f8019003a193a32ac48f11d9193e0e7814e8c9318444c745ab85f6009c04383b70d321a4c34d86c90c5e24f44c4830d13c60f2c46a838f08e2107407b84d70b56134a312c76b03d1174630285b08a5b0edc52344a7962613d21cdc50d0b690e561c28418867329ec27a432385f6009c27a813d827a0c32183c2fd05fe22e2179c27904f60132178c24502fa092a171c57305ab24742d04197832e041c0ae416b8fee002c3a54167842a07f20a0c8cf026b0dcc45b40a38c1e0c8a041c7cd11f5004e0b3809d012e0504309801304a6074c1cd8209100a1ed412981d3094221bc1f3885f004e020c3b687670d2e1b1c4968901168e07a44fd8111010205ac43e844507b60b5c05183070e362f34590861b06720efc16a40a385e60bdc3ad4083900a1ed4129828103a629dc2de834b01461a4c34d86250c5e262409a88d5010605ac1a586f4826b033407d86610cc6186437c848505ee2ba421f40a384a616f453b820913f60bc2009c253163e))) (q (q (ReplayFast.packedGroup 6 0x2760ec809c900f005450440998ba60262401c7a9169d1ffe03988d88ce7085c33947fb807a002c38247f7807a267a32cc6590ddd1fce13285ca8fdf043c16b84ec8fd70f1430f87e785fa13c23f1c2eb07b51f7e10887bb852207f23c9c08103e91e1e17d8b728e2f09cc3c9470d8b7e05dc1c94661926e28d2312c39f0a8a29d22efc433076e2c2211ac4fb046914ae0408a2089c7094c31244c996c60f5a243c47d137111b6126836886ef094c2de4369843a07ca16fc5f30cf908ce13285ce8217167c59d875480f70ef424089e280f310bc21688ce80ef10f42df407588760b7c1e4406b8c521c3424340698a5616f40b7857480b70ddc3dd40598c5e24b44bd405786d20ddc2b940419302176201fc6090cf900f6020805b066a1ffc3fd803d1016042c403807b00ea016402b803f0ef608cc20e806908261bec035807910060c0425a87eb062e0bac27187ef0b8e107c23687f680d308cc20e803f0ef61ffc3fd810b100e132426e8077100601a425a87df0a0a1faa264c05b060211c4119841d007e1dec08588070ff61ffc01e880b00f601d403c88031522203c25a87eb062e0c6c17584e30fe60fc225ac923160d11b608588070082016c19a87ff007a202c02c80570be2203c516846d08e212042648aec8467016c180803d101601ac03c88030216201c3fd87ff00f601d42cf87570eba24dc4748b070fd60c5c16b82eb146a1fba03cc07b00f2016402d85330b22165c2f7856a80d7042c40387fb0ffe00f4405807b00f213742cf875d11d201ac40184fd0fd60bec2788a1d0a86203c2f7859280ef010402d8335007a202c2e38a1f0c0e203c3fb89e50e2e175a035c7fb0216201c2cf875d11d21ffc2a284f100d21f7c28289f480d31fec08588070b3e1d7447487ff0a8a13cc278806b0f0e198201fc9830216167c403403d8216201c4ec8069007e12d4119804100b60cd420d807d14fe1f9c3ff803d0b7201dc237841d00f601e454085bf0b7629dc401824d0a3a1f8c0fc861309c2165a03bc03f046611140858807096a016c020833500d2106c03e80770b3e1d7447485df0f2f0fd41ec4077807e016c18087ff0216201c20e807b00ea0bac18b84fd0b3e27b4401403f807e01dc3f783d50216201c2cf875d11d2177a03bc797010201dc085880700b2015c02d8041066a104c37d89d70eb51e5e08588070f2e081c106820f0fc61f7c08d81f68f2f01dc01f83d70fde016402b805b00821e5c19a8aec807f01a4085880700f201d401f8207041a083c3f187df0236053c0fb8505011e0fca01fc05700b2016c03b8041066a104c37d83bd0216201c034803f02c6168c3cb87570eba1fbc36d88e90bbe0f6c03e808f17d6074c3f382850495177e3fd87ff05d61fac17d8b0709e2200c2a185de8f2f0ee421487ff0216201c3fd807b00f2168c52187570eba0204043893712a223a43f183c90ec216ec5408349049a05dc28e880303f2138408d85910fbe150c1e284f10596281a315c42d0b7501de03b862a8e17085c0ff462b8216201c40784710e2e295a2efc07b00f2137c27185908713102428885d680ef16e403b87fb0c56177c3f5807b00ea13f42718389062d18ae01f80410a81177e2fe807700f601e426e85950a86042c378880682a70fd41ea40778c56054c40185df0bfa042c403807b00f201dc2c985e10b3e1d5c4a88a7c8bbf177c31584710216201c02c805700b61e5c3f783d50b3e1d5431788fd02160c0c1fa45df8c56054c40185df09fa1faa36fc6df0745054e0a983d50fde1c2c3cbc05900ae016c21984290fee122c37d415388e2042c403805900ae016c0a987eb0b3e1d54317879711fb122c37d83bd144d1e5e08583f48e17042c47e880682a7042c403805900ae016c02087ff066a01a40a9859f09160f9c3ab86fb0fde25442148a808c57042c40382d708e2016402b805b09be1fec3ff8b0300d2177c401854502a6122c37d83bd151e1fac175870b0fdd054e3ff87fb00ae016c3fb849902a62d6a2efc07b00f216442ef859682a7042c403806b0f0e151428f859f0eae1d544a88645117e1a9428c82fd02b6185a085c07b00ea016c08581530ffe18ac3f5874707da14043f783010fee0edc18b82d709c6265c40189070f2e2814405843311fd241e3ff862b0fd6140403d807500b6054c180831709c6265c40182d702161d1c3f783b707da1fdc020833500b2015c20986fb083e23fc40586050b8d23fe28f8aa08c57241c407862b100623fc3fb839f0ff61ffc2a2810b12de202c2f685c70a3a29d65ab857292df2d5c55a49078c56200c47f87f70ff61ffc2a2804100b60cd408589e50bae2d243bd48ff8ff61ffc31588030a8a010402d833502a6042c02c805707d21fbc1db88ff05f62a3425f85f7082629d4407462b8ff6054c085807b00f201dc02c805700b6241c27d880b132e147431587f707d2183426b87ef0b2a11c41db856b13c625bc37986fb12a22a2e21485ba8c5713ec3ff87fb00f601e417d862b0b2a17d44078555151627ca315c05900b618ac2b5499780f601e402c805b0b22165c2fa856a91ff042c03d80771646135a0a9c1531006042c4cb87ef07ae01ec03b805900ae016c02087470ff61ffc19a80690fd6151403e84190df60ef4547847108e623fa0a9c60f02a52d162198a80932f) (ReplayFast.packedGroup 6 0x164a648c88f113e216c4428899185a323e456893e991b17d45584c8b903a155440f4c89985a175a619c5670bfa30ca011c02311a523d628f88f515cd321e2388a549337266c3ce4c858c262bfa641cc6f10d9320632285188d5b15544f986ac98ff12d439a4c7d8176025263dc8a711562254634c89d18d2218263cc43310d531de1838a1c97ef2244434888f188e23fa536ca6d15cd0e565fb8872869f30dc1a7839498eb01945eb46778b5619da639c219152d31c6623886898df228c2198886988f311c44a49dd8e9a00344ee873498db0bbc50e46ad90ae220c40d86ad106131ae44a893f10c1249e424883f124e211a634c59f124f0bec2aa89268d5b082c4fe463d8aaa287450a85d7033a0dcc31e86ad050624fc40a80131055319e426882317ea004c41c4c65901e080a631c51f0ae931866168a5498bf212450a884698bb212c04e883698b7212404e88348c3b22a42cf875d11d2187262cc84f108a10cc4204c578eba1b245174b97972e22a262acc091151314e1db887298a311ec4224c4f8af205c42b94c4d85f613da625c86913c6214a476c8851196220a071c0e311d91ece04387b298932c543fa4c478866220a622c87112ce20ea085c54b0215310e23f81289883212c53b8836987f0ddc4184c3d870e2c0a61dc253047930e623d8a54986f104c20c8c3581e22f5a619c1c90b2530c600580bc985b30b42a58547111d30be448893f10b930b64488555113130ae10f81f48deb0a5c37a47418a8e147c3a04c2994da2c1a613c84d14ee20e2612c605131d308e41388db10793086225804c97e730745f985ba983f0edc4384c1d94ee306e41b8a81106930660e987d0982f2f2c41b4c15913a218444a8b071145304e0d985e298232104439809d1059303e2f9898e9223244451a4be1839a2f82606c26903f1302e190804c949b29343804b81909a226c45388a1170220e2604c89f10c6229425a8896980f2db452c4009842200240f9478790b6207c3c3888e82871c0442381d304a6050c1bb4c058b7e10cc4358ae710d92d0644f88ab10e6218c4528897168222325ffc85117fe22aa5b8c3b716e1300e12981d306f1300642688a9013a20e25ffc89f114a2e0441e4bf9909e22ac04e883a97ef227c43188a5112e0bec1db854515192fd6454889b10be224c38082fb149a28725f9c8490a3e212a5f8c09710a11886310879497df15542ee4bed8ca61dea5f4c60f12512f961fa83d6897f212c2718836897b12f425f859297c318242c94bd780fa2f5a5efc861113a225425a88a297bb176c2ec8bad0a962eca5edc6130b252f5e06b80bc975713ec2818097107e21444238849108a2eac4254bd5906620c441e8837115a2f2a30ec8970c3a218a376c1d30dd924861cf892097a72c1c4244bcb906620d4583882a979317fc2684bc583a622c23d9c7b30b3d2f0e1db886c97832db45dfc21103e52ef61db884097730bec50e4bb78b3e224a2efc8951106224c43485df10652ed6455847b11152ece23d8882975b229423d8886975722b45834ba3914a224444c8b9b173f15545464b9b91220bec42e4b9788f622225cac43313b92e4e024804b04f92e3e19f8bb8967b182c3a8cb3d0ea12e36092855909e505b6091816c8883184c2204b8784f214ec2e44395872a2c0c20c4b8587b602045f14a7f815223220bec0f1049629fc0be81629257196c05542779256172c13b895c8f47159c3d14b8184a62b9a57bc02715ed2dfe3e382c496fb037408047f780161d0a01bc28f0fee00da1b3ca0504850c3e1858367061d06060c081d096ef071c2c84b73876e28fa370c55d0dc12dc62aa8a8e96db09c4137804c96d314341f5821b0b692d8e2aa846b14292d862e585c70a720bca5afc77b0ef2191433482dd8456146203cc7570eaa25444968ba700f20b742a8840485bb2ccc16e861914f501e63aa892d174e1d5c4a88b3312ea186445b807914f52d6e014831496af098c130804c969f09b4135804c96930c944684a3d8c0e28f259dc28503f9291e2408a8e807b00f45234221807a088254dc03d153528f601e8a3c801300f400442f3807a0bca4aec03d12b9272601e89c8938700f44e140d9807a03624d6c03d13590d7601e835c801700f400549a1807a26824b5c03d12d5264e01e8992931700f44c54957807a255a4c7c03d131d1d4601e8750928b00f44a2497d807a25f2392c03d0e4900a601e8028805700f4015404d807a013212ec17704b92c8e01e8451089a013257cc18703f12ab601e8493092a2ab2576c5e5154323641024269807a09a23cdc433161115f62be879a95230a7412181ad0bd529fe0798af894fb00f422b845b009929d601e800b0df922b6474877d11591ebe111860f0f5d29ae1cb857286270fc41894a578aca178a513c50b0b2d287e14a829317d528260e682c8940f00f42c7858d039a0ebc4c989450b9928160a8851893eb15544f949ed8db61de42ee49e5830a090a39bc92d0d66176c2eb840903420dc439b49bf876e20b24cfc3b7132f0c9c2dd40db8836104c06d80bc92f729ac433842910e9248e5d18a5c920f06cc2b448fd807a002c3a648d98362203e01e89be9017008c102401383b2004a095c131025502762e9809c8133076404c4469807a035c026446588ca012423440138262004a095c5d30255)) (q (ReplayFast.packedGroup 6 0x94c0e9823680730c2c18683410749004e009818b09fa13fc2b68039101a1ef444b88a910a222ac44f882710c61874092859f0eae1d744a886a112c223a449f8557047e01542df85bd0696149c289823b0192234202ac24d04aa08440f9810f101a015211fc27f02420844101403989fa00e444a8c69114d00e6009818b09fa137c01c87b5100a224c44d885f109a15545fa893f0e3a23a44a886450efa110c0df884d100a1ed42df85bd083a0d2c2938b21087a21bc113c3db011e1d220dfc25504ae089c5bd8b208073167c27e84ff0eba23a401c881d0287207c5dc8814807313f4493875f15061d54317892d0eba1b243ab86a112a213fc2b6803910b2223c10881bf0ab615740a185bf0b7a0d2c2938513047e08ec0648802847f156c3d487f90baa2f3459086e107221aec21e84390dba0b942e88a2e8287093412a825703e607d408e81430bb611c45d988030f0e0cdc23484148287095c12a87a90ff209fc2ea8b210cde220c3098142837f1ea43fc856d0bb2175c4f9827f05022ecc24286130c521b0437181430b7e16f41a585271006174421e8af68287093412a825703e60b0c401811d01fe0cdc0264039924e1d54496875d11d21b243ab895107ee050c3fe87ad10b60bec22186ad08f606fc2df85bd069608fc2b086290dc61c2439985d10a5e0c1401c843f05b6129a11fc211047d06fe42d87fd0eba25841268255042207cc087823f0ac2015602a8691037e1f2a11fc755125a1d7447485d909e609fc56341438aaa287450a85d706e624fc17e87990fd22c4a009c18b09fe13f41fb8013101a1ef4454885117e222ac413883d03a6094c250820b17c616843ab8951131a1b6c53b837716b20f1c531834b0cf5004e0098809112a229c44e88251076082c0a185a08027319c00987e1106a20cc4088a1102871d743aa88e9125a18f2009c9e707ee1d5c3ae8755130625444c686a111d224b44938a770286004c3ee863d103d004e129801304161c042ec897514c61ff411f4143903a223c009814295a727642de4a57976a322226ecc2d0bb1062e26e818a93fb1de418f89e58c8a145a4a4cb5713792396591841490172184429843310ad1f0e2498a568e870bec430446f8aca164a0c5c18b04661c941358285194e202a0c5c18b08de22a4455874313aa227c1cc88a512a2191454087c3083a0c7c5a348e191c21762469cb2307b522fe38c800d18fe1c12237c18b185a0a1440580bb06a2092c178824508e205440b1824d035611bc45088a711ea226a237c8d314a90d4605d88e505e2091420d8b230f0e039c1a8846e91770a1412144d392a22b9a15ec4d1057a134a3cdc00b0e9103d607e80f48f0f111c61044bd93ca047a134cb550495062e13484fd10c613fc41388a9113e225c3de880d031611c430e82fb0b3e1d5431788bf0722155c5894269831611c427e84ff09be09a43c3436b850e3262134c47104d21ab43fc87a9112a21642cf87570eaa1d7c4a8892d150612f4441836b02a512f6238859f0eaa24b42eb8543088a122424683d50ff6072425e426988e208941348489091a1ab44348bb70ff60edc3aa818d00b224b42ed87f900651e1e449885f11361554235c46b127d1c3622283d48d5b167c3ae875511d224b431785d7137215543fe87ad10b6207c1c882fb094d16ce12c85b284d3167c3ab87550ebe260c4a8892d1506175c2ed82690342156c2aa889510b221a44418abf14722d442938802872709642df436b8bb6175c0d0841d164616fc0b2839284d3176c2eb81a118921eb444e885b10d62214219870d1471062e27e818b0c3a04840f8c2850409062e0f8818b09fa13fc26f836b04d2054c38287350aaa1d242268b23023a2a6c10389fd0e310dae1b5889310be226c44485550c732fb44f9436b98f6167c3ab875512a224b41b587f90f52223c4198bb31106175c2efc55d0c710dae2cf87550c5e24b43ae88e90d5a1ff43d6885b103e221423d82fb08860e442534269817623940478269089a047460641f1831613f427f856d09be1284222894911ca104c1ed831f16aa1d240f8880d112e227c413886305f6083c01385a50eba1b24474830d061613c45c6836b0682230c1d241f189fa13fc04084a10ada167c3af898903e2207442c820f004e029407b825f050a325a0f8c755125a1d7447486c903e21ff442d881f0f0e110c17d8027061a0d042e886dd0c32158427841f18eaa24b43ae88e90eae19142aa8a150e02146c090827f02a2080c0f88242831713f427f818b0bbe097c142821115a622ec63e81f48bbf31ec2ef88731152223441e8c530f35177e2ef8b710b3e1d5431786ad110a11ec0d246ad8b3e1d5449686ac994f02ec1224b7190de217c44d8b9716e109a620d835104d21bd637a82448317329c27e84ff190a0ebc20a80b70316013231ec63d0e01329e223844b009a13fc0c5c28516ae090c0bd818a994b224c50e889a8e63218c44687311149062e102818b025d0d361a6804c994717fc4d54ca1899e0b1264fc83f108a21042968846935b18144d64c9d930232220c5c1ab0315091e1358246993710441788b228d471a8c2f24c7998f222120d1c24303460b0264cc1c90589325e30982c50b16135a64ac1cf042e0afa0d2cc9510b5062e0d2818a992b21ac4478c93876e278a1bfc37f071a) (ReplayFast.packedGroup 6 0x2ee42d58bed175516ae004850317721cc45fc873117720024280850317fe002461385010a0619dc10c8c11076e2af42d5883f05f6248c42441d185860b2414681d08b57094c04e8c2310c616ac4134abd83a6214441f854b157919de425886d104219dc42e4c2780120864280883d172220ac55ec2fb028e2af25ffcbf1012e2ffc4228c5908f6327a610cac90011302614681fe97ff31744524bfd9146152c4554a97843e2a5a386c02500c21c325facc2d0a8a227a15fc0d5057d2fb622283e907a92f4e435885312de219a09ec13d09e12ee6004850316b7085400f4b4196822d6c6488ba39216258c090827f149a232a5adcbc3175a2e8a564c5f9135519de0e986769253141c1f78928956b258c41d49f9942e20f24e4c85b0aaa218a498c86b0aaa21ca398c4fb0011079e22789c8826714f439840bd85f6248a004c043017a2284426889b16b60024282885f114e147c4498545127e0bec38e8a4b12a2191439f85170a322ad418f8889026611142094133914e21bc1db8ae70456248a004c043017a2d6c26f80131772138441188a1112627e4498844d164604cc08e80088267228444d88a70a3e15144268b8110721db40e982530d2e292c56484f3026604dc0f349f99136229c28f88930a8a328c4378893111210cc2dd8bd30eda292c148821113f12f8e0e9892297a7213441c8c2703a62d7e5c1876c96b72a14009499f83ae0c1a4afc29316bd241e219899e917f2f0c2a488368f2f0e1c19a4781908e212c5e9883e8ab7046c3c040bd817a303c009450f854217aa270c06500c615a220dc5ff140502f60098ca31772010c05e890712be15a205ec0430f2e143c5dc854309be01941c0838b070e2d6c26f89310836114405e859f0eae1d744a888e909c2228c3dc8809112a209444e855b14b91386226841d09c2301c5f947979772010c00987970ad206c43db47978a0a2ee402183870f2e167c3ab875d12a223a460a880b09c222fc20d807d0f022fca3cbcbb9070e019428284df08362f5c3cb4b5b87e22d6a5dccb510025202e641880b18e22c1c5364a0b8526282a5dbc1cb057d2dee43889eb10752d4614885ea8087010c5a84b758ace0a4c2f44b5f85461e6a021c013008613f424a84930b3e1d7447487890a86159c0058b750ff5010e009804300262d7c27e859f0eba23a415182a10f86178c00587fb0a862dd649f871896e32fac1298a7496bf17f40094b5180262d4402187f915592d46148801295ef0a8c15087c30f352b1e2fe89aa8ff3159c3c4430d8ff20c343f44a6d98f22272512cc311449282e15188fc93cb283436d498f83a62e124bfc0ff09ad25d614985e4926310545eb83da846f011c11b407f811e01fa493c295092a17a2461c97f0e511e6610688288f0f2a9c59a473188a6171a386c3b50629037606e80df03e91c260828b7481db03cc07646d396ae0a1c16246bb90b22b4442d46ad908a074c418469980e601bc259430d80e601b417d830c896310f425846918a8624fa337c55f05fe13c2321c12f040518f617985ce8c3b0d242dd407784b601da2e8c3e70e19157621e86990b7d156e5c683c5060d139e2228a3689a700dc4a342138ef22d7c269418b908e155442440138026139c109801312fa229444b889f0a8a263c305888d115220340c58bf102621414431839f0b3e1d7451588e90e62313c52e88cb05f20644321430b811e0f6a109c18b0426004c1fb8c2d0616224c450884d1136263c30588890ab604c4282885f073e15743bd87790efa292c3228a2b194a28545fe8579189e0bd417c8191037a1a3433886cd02520cb40ad851a8abb263c3058b971911156e185801309ce084c0c58c008617004c18584e7842209cc0f984e7023a1c942e74513863e27943ab430b8a26084c18545138426062c0098981131e182c62d8c5d012e129e50d884489471cac3be421392fa004a09ac5330892282a009c013026a22a410985051811084e09a818b002622a441388ab114a225c44f83990426151410884a30a8a1c74279873d0eae318c09b85a6842727645ff41bf887a10ec4f84135826a224c00988a1114e062c44d81bf0a0a217c253811b042607cc1268a6d160d129e42f889b112622846148b80837f004c09a88a70316213404e88391046228444d851f1126152c10881bf0ef2128e4a8864515022b9c28b841d049a0c7c61b81f4837f228444d88930a9620143da85d9174e110c09c871d078a0c1c652413992a219140df8ae6826b004c18581350026143c2cf8755125a1d744748c2d09ba0a0409c87b91012225441284a7113904e63aa892d19120a04616875d14560c0c2898baf0946147c09c888e89471d5c4a8875d14562ebc3aa892d0b7615cc02b83430946230c36941398eae254459982810eaa24b4294851f0f5a11ec22188850c322c8409c8a7b087a21aa289cc2d0eba23a440087b11042224444c84a7878a31da09ac18b002604d428284a6826b062c427801310262844423884b0a960fdc3ab875d0eaa254432288e9125a175c423854b0fca317c42481250a3e28745408517026a0dcc168833d0d9e0cb21b9c05706e61cfc5258a1c894f20fc2cf884b108e11a62a588c08617167c616893105a709fc385423f91ca2c8c169423b907e211c42584b5109108de04888d2807318a4371803880ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c2f34133938604cc5a741fd81f212b20f0c1e1144100de10f8611165a00dc0fe84c10e3631922dbc011091611c4419882d107a028c5c885d70ef619fc64980a11055059e0b3867d115216dc41c88890d7609cc10881f30236007a35dc86f076e224c453843304221ebc3bc89f5113519f60b385b7137620e22fac5fd0bea1f0c556895f18b917d62fe8af682cf16dc00884710bea21a44238833076e19f444a8167112e2364448888f191230b410945f5802211c42fa867d0d762364398884b109e31644288775193d1cc633e86bb11b2004423888ff11562ff439885d691ff241c33e88ff16821dd633e85010ee9241e33e890718452366307892903c91aee0088167892612542fc821f0522059c35d8c648beb00442388829106217d441b88d9107a152c2eb877b0efe2a0c612882d163620ea46cc011092612542fc8a1f0ce517d62fa80970a1223622fac493092a17d45f549078a022d023d7c93712a2241c36d46bb836217922dbca79011221bc42685b70916004c0e9889317061ca43b689cf091622a424684890f360edc23888a70d7630ec45046bb84a60edc55386f31926217c3bc871d100a1ed430981c907622b2c2cb85430a3a177444d85c10a3210ec21e81550cde2c822dbc9c5011302242db86bb184a225235dc61110d20edc42381d3122e1a4c129808711b607a440e8207135d16de53c8089091212342db86bb14e916de61285b68d77086460445b783a629e4044848b08e2076449e85b7076e1ad435b8c93014221822dbc1d90912122c238893d0d7616dc3d7850d12f916de30884710f5e088c2db83ed12fb074c1db8a3f05f62e6c61d88628f5f094c0e981d9013a314c4ca46bb83b224f40e984fb0f5e0edc36d8a3f0ef20bec35d88628f5f0fb41d887af00522ba249ec61101462c1460849138146212a46cc60f0446073c57e849d01e62b922cdc5951566163a044ca7908e2236444188690f52211c1db81d30b36225c55386690d6a1c443bc876d127a02244898c470e1a2252489c97d111e286c448459b90d2166c42348d994f22364505891310a2309442283b718b231c2489ca0b11b22ef42388c25076e244c5ce888718762232505c8d9177a21cc238886d0a96175c3bc8951184a219c420887104a6301246ccbbd17a623644258c251092213c62c851f153e27aa46ccbbd17a6166e24a8493184a17e42cd8a0b0ce7179446c89248b370edc0e982530b3618cc5ce816b11b619cc40d4bd3984a21b42fc887117a6319e28081e4977b25f46338bbd1082211462c8c6910a231c64f486e5125a08640a389a698d3124c24a85f514e9319e0ec8c671573183c55c809698cf124c24a85f504320a4463245f5852617d262fc00b0e9d17d62fa8c5d8ace17925fac00b0e31256e286895a86b30d641da43bf877e0bf451f4a7994f2273c008884d03a621bc1db88a7122e1d9c5fa81d917011fbe04389670fde07b25fac01110de21340e983b70cd21dec48b8767112620143da889b17ea22a412985bd00ee1c0422185270a4a2c825faca790c26004457bcaf70bcd29e600889c590de29e44264435875a2712044c089086a0f2a53cc889076e224c53c88a717ea303c4548b971877152c3c34bf591120edc53c88a712fa2282109c51f042529ee5998a7a97bb174c5ee4b3d894202620bec0f302f92a662b68bf48c0f181c5c3899316c1273e3058b3d139e2512386cb1515311a2658a88d08577084415d43d380421c32143c2ff0d11068e14381a282fb018c0be412b83b204aa1a7c3d3069d28c620f8a30940f184c50344e383a6138a20dc49108352f8629d8be09863074c61d4a6f87722cda477c20b14dd0ac615888ee96eb17f45ba4c2984221a5201ec1890079288e46789f1116e288c30b4a7983a610cc1938a769447153c09384f28b87153445b40118022181400481e48767165c57d83b286d3170c0f442bb82360da415d814e80230024008821f18511dd610f8c23076e26b4616877514f22214422851f0426288c5ee4a79876e10cc4f9877b0ef22a8c3348951120f29e44734775910e320c5d6877491ff223421988a5101a1ef444b83b7120e227c1cc8bf503ae2a0447f876d0ede2a8c3958a210a2e1464042833b059a05544644c23843e26b46118872985307944a3801f0552309e08d8368984721a4436854b10ce11ec2eb87790c8a25443f6879d10821a94435851f0a32056c5068212935b17e42d840118012028c0f285f90c220044427889510e220ec489cbfd1359004600481e50bf218440518011105a20c441e8b910866244a008c00903ca17e430880a31846211c420884518b22ef4428884b08f627a42a58010984700240f285f90c22028c6138c2303a630b461483b704a6074c5528c79064e2b9a614c887163227ca613c25310d2219c439886d08f6152c2eb877912a23012611c88d10e62e7441e4907911a0e644834c218a3a15ca5ffc5490ecd2ee63088bab87da16ba2dac2150b692e2630881e4935b22ac5da8b88812b01f406b809491cf166447381f4932b166c3198c228b570d7c1ab8596801316ac61280088fa31f441e447318ef6292c4ca84f28cfb26b4302821f04e619f4392818703e516ae61085ab177220cc39885ab112e211c0048abd8a0602722d5c009159216aa33bc097105116ae004850109be) (ReplayFast.packedGroup 6 0x21144278849172a212a06bc02301ad091e3228951168a147c36d8ae705ba2112071c89d1146038c4274237930a221a113c86b10d21fb43ce886d0b3e147c2a287570eba25443228a2b11d22a0460287c10aea15cc3f38437087205bc1b2863682f7008c54240d780c6019c06b40e38b3e1d744748a2b0a8a29745d7817a81af143c1508aa08047007400884950926035c005816b003a317c5568c0f11fa1c6c53a84d305222fac01187d881b710cc07140d7803a0044149801d01b6224c0b380d7025b17d444d88a710de22244508b4512a204b206dc7f901b5072e16082c716ae2db40c480df04f9036e00e829308e2072c60780db110e320c11340db81b6221453682278b3e038e3ab875f126e23c206dc59f0eae1d74474895101c62d1406d889481af17cc149826501ae172a0e5c01d07ee1e743f6886710d621b443485450cba0bfc17e8c0f10e2167c28f87570eba260c4a8864514562afc5408ae70a2e318c21b816f0c6d070e5ef859f0eae1d744a888e910162a020c6c3dd0b4905ee1db859f0eae24dc4b6899f0db504b638e80da81c7235c47640db91ae232a06bc7250822091a049c86d10a62c1c43440439106219c6498856803b036c00e8043091617ec273404380862b1c00e404380860bac06d40438086007406d84fd01260c2c0478b2301f2035a049c0db0086007427e8493092a002c2b3809308a22c8c4b581c30bfa163a049c01d01b613f42b3809307b6023461b896b066a13b402583ad16ee047a049c01d01b62d1c19a83ad06a630ca021c0db05d6024c24a8493003a036c339823700be00944ca8043062e0eb40e5804c81af0474276409381b60bac24a849308e2007406d867301c62ab40b58beb004a265427e8317071e0eb419a89e70ebe2a0c254841d0832024c06b83da81c700742b3867301c6114459181c3008617f4149858f007a2dfa071c01d01260f6c2fe81c90526038a07cc03d15f101fe09687b6803b036c00e844509160f9c209807f16060e9c5e4407f803a174406d401d80fe2d4414882050e160072077c4e101de17aa03fc67300fe03e40bd8b23089a0474603874882f7036c1758673044d03e6339807f02f62134556818d111222843da84711072099c20e8b23089e05944538a5f01f228a2133c6731136228406d82eb07b630dc18f835d114e2e04449851f0ede1cac3e0417b8ce601fc06d82eb04ce05ec11342678ce601fc556829d19361c6203fc267083a113c20884e300fe27720bdc411089a2c8c06d817b135e0f441e944e384ce2c8c0b2844f083a1254249847109c6166c005818d0b3e1d5c3af895115062fcc45187b90e0a222a2cdc4950926017c47e8beb001a1cd45b8851f041a1da2271c2670536326a133c9bb01b60bac1ed808116aa106460782670e32138c41a889d1092074c129820d1709138e14982050b3604842d2875d11d2138c41b884b0e46263a271c8cb112a20cc423851f09c51c8e451883704a6212a38cc0db05d60f6c5aa841904ce1254249829d12f22bb2133c4950926036c005826706691c1625484ad01f303e43e745ef868e0d04254459b840e0a4c0ff437b80520c5a133c04905ce024a0f3c6190d49036e06d82671945072e08e853709d9036e0e5867301b617d450141cb81b6099c33981e70bde217c44988a1113622241cf844f05f62c1c39186cb060a0b5c0a9418783961c9a06dc9a70e3211345b6844f0e96099c0048b2308a210743828b750bfa07341d9851d030e301c06d85430aca289414a82c1040e16943ab875d12a223a42dd8c6a81b717f42ca859b124e0dec06d49a784ce2b1c38c844f0e96107411d8bdf13b230723a5c2670e322c8c3a5844f05160d441308b511522248603085688e970a2c2fe85e68e33099c2098a0b187a2d42133c48b0926099c33984950086269c13386730086122c249874b164612542fe81cd12421c642cd474b8e9619cc24589c702a51d2e133848b092a124c33980430e96269e3cd89218ace17f40e4859a8e97099c24a84930bfa0a2c55885e50e331fec5fa85430de1099e339848b08e2099c20e8b23089a113c50187191386280c4e4870596da047452c87048e33124c133844f0916125438289a70015099e339848b1242099a382c735001a1d2c38c870512de1d32501c89b1142229c28f8a029243122c339815305ae2d9c5a38735001a1d2c38c89210e09282e339815286bb17cc1ae4a0390be226c44488a10c4a224a4e4c9d917e5099e13389c7869e2f924e2cc3f1089270e451888b14a621824d7c08f02f5269e14e8c9a84cf19cc245815282f73034133817b0491265600580208a1b0fac28685ae8ce717e433984931355246e280891a8ce726542fc82910ce525061488940932b17e424a8a028947128c28d497d8c1e07924afca650bad250e0bc816285e30bc4125493d93d621ca3e1cb5d111916de4e488588113146444c40118f8616743c58010806f2b844b5401181120044244848d006e16da498c1cb023200ac0a749298516179a483c93110d123fe3d687fd11a115061af85408a13088c30785090b61071e0e3812d02990d5618d831906aa0ed21cdc21b073523665268a1c8f8716740b3878b843226423bac9c7134d195e1db86568e632c6404189428e37203c4fb42f185e2058a35dc21b160119f617d878a853f)) (q (ReplayFast.packedGroup 6 0x20fa1acc2eb06b20ed4276804b023d1b1636285f084371aec10d8b690d5e0fa4422885108f6211c41f82fb10922056568877b1496253427c480f80ba156a405c4230ff711cc538878e8ff30fac63946c580120e9c421403985f61b14379890d00711a5637283ca8be3128434a401d8be200721d1c2e115ba0e8a3fbc2910fe7085c16047d9810a290a30ec5a50eae254421d861d12211e663cc884c8e4b151428c45af8dca1d9c1e585c110e10f461e883ca8273151c09c42678b5e20ca078c725115503be1e18266811f03c4077405d811e0172059c0b300b902be057805c817702ec02e407d80fa01723e7c59f114d1f263088b048f7f21ec4408877092a21523ddc82f013a210a39dc73b125a24623dbca9f12791e9e28081e483030b240c082c28f471274446404191562ff402041e78b3e2a1c3ab875508fa25444968ba703cd1c962a5888b191e218234ac851107e125442242bf974e06e456b41b7836e2eba05ac0b500b905e638281f4811714745694089876e0162006c089106e05e413986950b9e2574045800c82f3022441b827303e605e408e89a082f321b404488370d2a107404088a113ae05e20eec20f104105e62cc83ca811322840e9884b04ca0a1435886a7014e1e8c30585f3110e229404481dd02f20afa0eec41d0b321c944d0887b10da11dc0cd86ff1546260c1e581dd0b4902260e9884b0f4617cc45282850d4e099445085cf0a3a0544616808916561ca23d1c28504ca1fcc2e4879b86be0b0c16080e10306013238cc4a10e3106060d381808f27032c06984ac8eef220c3d3888c8ee70b2416080eb11d51d2e442874b10d51d4623b8ad08e9721e453788348cab21dc4418b37106518061948b488b5f27e4547433985f60ce44f145ab89961d2a263c3bd11010a8e40a89e31039019603280630ad5007632a84c7003a0a8a263c7a30cba06ba188c85103a620f20c2c60109f614cc0c285b1056617220c2c53309f618042cb85af0b8e172426385ab01ce0ecc0268311030a2aba3a4c01d0e911d3e0c189928e9b0834408474b932609d450447498cba26aa084c6db021213d239ac2e900551c9e13987238c16173238fcac108f6002441e452d88e614b238dca610815091e30182470ea209ec4ae47198e3211cc43d471980122eb2382c08b00b91976247865c8dfb07f451146fb8bce1aa62f284e10cfb0e3416e46738c0a2c1232ec49109c50e561ca89cf11190e56612888108e60f0c32c80a3072919663028c6687bb19a43bd83dc8c7318144ad46378c062eaa31ac54b12311896389867f0f1d0236046805c8beb0374080407587721d6c1e48075010a1dca2b0c56105021762149c61312fd002e14a8293001508ee11d884c80c31d6c21489b480bf18144a5405d80ba018402f84e28bd72d5c14482c48ba321bc214887c89ab135c26a83b107e5166e453895f115107962fc81e48ad30f9c5dd43898eaa24b43ab86d90711143e2eb81a10bb509b61dc8a4684d709ac4ae845f04da172a266c481173d088628089a905d6246c110831d099a1d1a151c2a309c5142e10f893a89cf229444f88970c4a218a271c00b0ff5137e29285ba83e317bc1e4417b804e00e2010c1d50c3e2c4c323856109e5002e005817b00421e6c2cf8757101e134c0f8417b80421e6c2cf875d11d21d54496817b09be1fdc56883df1439137e00486fb077a002c010879b0b3e1d5c4dd8beb0f7e1b6a1aac1cf0a162b2a0b5c8c500f500861aa8021165a05aa012c3bd00490d5640784df0fee002c010816b07d21d3c1db83ed17ea028c00687fb00221bec012c4810c69008625082dd1592002c051800d0fee1fec2a587f709c62fd425084e70146002c0128021076e1d3c1f5850106a9139e23d800b101e175c3bc890b03e32fac55381f10df9138e00580a3001a1fec27184950fed138e00580a3001a1fec1cf84a105ba002437d84730f1e1bdc33f8a2b0e2612a420e87770e9a17b438f85c70a86308226fc2190f7512764398433115512663f8800910190e9e1d3867c892b152c31c449389be2fb2245c7c9115511762408a9c8823314c00483d287bb12042ee43d3876e2b321e8c65901490e9e36183818c5e1e3a1b2c11d00990d7608781ee86a310a449e433585ea0be445c41fd884a07f2189c97b10fe222c20f887084d717242e3826b13250c2e4398c5307990bce438887f083e25c216ec49900121272009c0090025099e1db83cb12f6107c43f42478c0617242e3845d05e5089e4218377105d070e0c1818905890576345815c801300242458ca2837f1494293863a82f7002c39a4167874215ca096c1b90c31038e02b8ab70ae5035e29486a8803b159c4ba4009803a00440044023966606fc53d4009803a00240b3800902f60074145812d1125002600e817b01ae008c14889ab0bd617f42b4838b07020b7400481c30b3e007401189ab0bfa099c1fb8227076e0a442f585430eae1d743aa893712a223a40718247110a29b46028bf3144209341088792848f091c63788bf04221eba071c3f7003a008c4d585fd044e0a442f58543113a13cc0718121171a274441241c387ee089c1db8895111e2fdc44882d70626070a16ec023135617f4148817b00460d4406b89210bd50a861068832844f219c11388708377148c0dd8574853b02540fa42679082) (ReplayFast.packedGroup 6 0x41461840cf846e033c00480a086a30d4443940cf8e7608dc4a882530b72193c44080cf0ec20fa4439464f84a6193c4a880750b7e2b9c3e2464f80ea0d3c36c898d12a2094c0e980a30432193c44387b110f620842118891041217044fd83bd0e3210241df8b8e8e7708dc63980a0846f08dc1fe873a846f028c4a88253046e1cec2e982b104321d2c4488bad1736205444c474b84a6254439d8ae7111e0ac424a885a8e7700444c6895104a6074c39d88650e96184446d8b0510311d2e2dc831314ed1cee4a8825303b2089424b80a30ba616e42df8c110f920c4a24bc937001d0d3e1a7880501462544400825315ce1ff21a7c59d0e761fb44c6895104a6074c1128bc70fe20ddc2df851d083a004c1a783db05ae083424b434f810207b4087834f09d904f617d85550279125e17585a70eba1b2424b473b92ca10a43f88c03100a1cc61e1801087b30bac1f383d8859f0b3c36d469186920d1c2e0430f804e28bc187834506861702236c11b08d9198628e87aa8cb3002405080128c73083445445af8142209c10588a888eb083c4134397872e11d4254451384e62efa245c8ab073222ac45489db0b5e22a420e848b0f4616c41ed807d113e167c28984188b6b167c2bdc91d0af516be45488a50c721e8c17588630b3e1d7451585af0b6918e645589db1151033e24585bf1155032e06580cf014905062928140808b2d6c00880448bef21b4571886a808b196401485010142011432c8c670c220c4c2fb80a08c6f12e444345f78faa32243bd8779154625443a58c1b150227ac436404590fe228c44e879f0ef62a8c33f8b7b188a2bac18982d705de0112273c2e906390e763bf8a830ef619fc5518a3512da0e7439840a181460282263c08118550d6607e85ea85331cec2bc40d981b2004214bc24302030a6414b84e281430d643b68aa309ce20f40508c251102131c43185010c6e22345378100898f227c1ac876d114a292c26340a186b21db4525889f114a131c2fb80a110c517de2fb85c306b21dbc515889f114a22ac28f85b510c517de273883d113e0ac43d188ab114a147c3db44e78b860d643b68a4b09ce218c49f88968b6b229450c888c89cf139c1f582210561139e28083590ee22a0c3b68873002216d41f6888d045e1e8c3ea8aa8898f2c1c44b43958e3a24fa1acc39510e60ff41ca887302020ac444f88a51156147c273888c856326a410f822300520d62080c89710e6170c4528c250562209c440810111190ac631c8863098e1f545474101874e218c1f58a6681d7181410f827305820b2407582b102010e562fb8395115517de44f88a50a3e0f0c2dd8429002222022faca9d0cc21bca2e1c5f7185a170c2d7456f843e26b2256c47b116612b42b788b50eda28e2270c1ff09c20a3c2fa4649884616ec23b8b2f0ee118f61f486488bef30b445285c38a860a442fc85e48b6322942d7ca99112d153e5fe889489d723dc19744e184e606040f944058c321b84202435985d614041f5831d06320df41ac4091812209e64d0827909c102462a7895d012209ec1ed84eb03f1153e02e83db05da18f2270c9a1023a01740fc44c188e6247a1c9c42307250a7e32e829f09c502ce276896b0a6e098c05986f4897321ec5378836891f10bc31d407580ea31ca123c54f0b8501d614880748127024c43540758bee01d42f287930bce138405ec48f15d901d62e983e908220fb42fb80090436091c25c89630b6201d44198209160a207203ac0bd098220d45e587910fc220b403a882a898302f42dc81d304a6130442d88530a3e10a404389170b5d130617d8923160a130205ec82f017a21522d8c5b10d220bec49d88c7105e02f60e980bc927721ac5f1882c918f2aac41a8bcb0f221f8403ac0750e391a464198877155621a205ec877017a21e22d8c85510562aac42944c190f221ac41a881f04122aaa25cc2470ada086c2e983e908220fb425c8c150e3a1b6c0e98ab4897317dc46385e70cba13040d484b8848f086c2d8889111320fb442e88010f62002443d83e910da174c20885f70d221b6c03a81d31146091c41b469190ba1bcc38e89e308e21a442f44075885224dc4a886db03ae01d412a85270b8116c610c85b09257021c43245b189f617dc2d847938bee323432e85e68073009c38e8038887310e44aa419f89ea067c278422d88e6108c3ab875f12a22a0c2df81770db20ef43c986990db6102c4f8822d125524be30987489243184c0e789208283149c56881411439249e53e8a3692430ec4513491b885e2bca489c3a911b911be1d4846e92230fbc54b490b8bf62ac432e85e291fb033405248f18b4e24bc48c446f8bfa11ba476c58f15f615aa1e8c02707a123ae288840891bb0a3414784e291af184c5b682c3058203fc462c1cd009922fe32e85e88df326e42af86f88f33167c4a980768f03157c45746e984361e622f8c3e9129d0ed624289768437086c420801110860ed428085f10852107c427863710891b164f588dd0c6917c61da80a10432086c420884512260ed428080111086211c4d688510faa1ba431a4039971a00e2296c41f0a590ed6489821b108e0ed442285f108bb0fbc63943b5908e20fc17d821b1082004442183b508ba324c428847119450ed62b686f711d21e0210dc8470436204c1fe8219014621144d4884b0d8a))) (q (q (ReplayFast.packedGroup 6 0x147438a40d9822a20240de87f50c0603643f8804f005e0144016803110060614400817580ea05d440641bd822a20240de81bf984a1fc20dec1bd0fd2013c0178051005a00c44018115101206141d38800837b045440481850b86045440481bf101a12640de87f5030a20045d78745150607a43fc87ec83d301bc039841f096506fe0de81151012061409885d3056201120dec075101a0454404860301b21fc4027802f00a200b40188803030a20040bac54b00e201cc14c41158262028c08a87e102ea06f403a83ed044201120dec8010fea06f43f882b1002106f6038806f00e6108c2398753031f147c3fe417581462004027802f00a200b4018880300de1fa40ba87f5092a202c24c4175809e00bc028802d0062200c17d807100da01cc03a880d0a962ebc14c873f0fe21b1c0088bed05ae0c2208ac0a31002013c0178051005a00c4401807100e604543f481750e261cfc2bc854b101a126403a87f5084628ca0bac1150d8e0c320afc08711a904562dc815f07d60fb408a87ed00220c4c316871282bf08644d1412d8a0e25f208ac7f50b7201bc039811507d612cc0048312822301c4039851f022104ae10789b100da01bc10780a4822b1fd4406847b189104462bd85a6820b168433a8b9881c72a4c0de409b8aea038c096409980262d9202ac04d14fa261a009c98d037e004c02a85af13f6263412981d3037e004c02a85af03d2020406788a9104e076404b895101321a4404d85c108760d0c43983d910c6315c2d2409b8a4a227a04cc1bf0026263406788a900aa209c0e9809b02222d6400a834f13ca27c202ac105013204c40df8013013600541a786a112a2094c0e9888d120a0ddc2df81750696189c32f8054820b06fc00980cf115208340df80ad0026229404d810f131a094c0e981e9020a00ac39d41058102021c1ec887281530f9c3b24099931a27ec0df8013019e18e202ac709013625441bb817504a616fc1a5834f002a1c1a009c09b002a02b4067834f0d4226344a8825303a6004c450812b06ee16fc0c7820d15de05d41a580a880270154009818f12a2094c2df809902620ddc1a5809b02ea00541a786a1131a074c1068aef0153189c31d865f0cda1c2408a401392a2033c02a837704a616fc04d851d021e06fc3e9888900261cbc43780a91046073c10b814f179e00aa054c1d90262025a02ac09b019e0d3c12981d302be01544a8898d04122bbc32280a9020a170419e889b1126155428b41058a4a226a054c0151752044a02ac0cf02be015405485b903b208944118613042e04120afc98d12a2094c2df820d14c6074c1a7809b002a254412985bf06ee0d2c36d8175094226340f483c7031e19ea02ac4a102be01520c7c09b12a20ddc0ba82530b7e0d2c00a834f046e123a0afc09b12a20ddc0ba82530b7e0d2c00a834f131a074c106837915de19ec11b863a80ab033c02a84ff10450156067809b002621f41a7898d12a2094c0e9820915de13f40af885f11261a4421680270b820d1419f805505f2120c2af864b0d860c2202ac0cf0136004c4c681d304a6254443e834f04122bbc0af80150222224c5a686a10c2e1b7430d84fd10be009c34884a1015a2f34589877100aa063c09f86810d960c3a0afc015169a044a054c15f094207b4067836301360054056834f12a2094c1bb85bf069605d4009887d085e2c840548bd883db0d8c067801304720f0c04d895106ee05d412985bf069600541a7898d03a6083457785a103da19ea11cc09b12a20ddc0ba82530b7e0d2c00a834f131a074c106837915de168443281ed96422b120afc3a90c26026c08780cf12a2094c1bb85bf0a3a107457d858d039a0e34149815f09da01341748afe82bf0ea4309815f15f613b40e682ed14fa0a4c026415f8a6e25ac53e8292820b073c46e82c70f2603f449084e30056071a064c3a915f6165457e803d0af9026e4c681d304a6026a056c98d04a6074c056809b813619e2056c0ad0d4225441298ae70d7e16fc1bb834b069e10bc00a863f0d16057c2008aa6815b02b41e1895104a606fc2df837706961afc1a7898d03b204142648015019204c4105809714c6128433d40c9820a13244a882530b7e1afc57386a10191041611281d90b722544067856d170102b64a880cf020a21bc03b823904a616fc4c681d3015a07b41e386da820b08e44a881bf0ada1afc1298ae70b7e1a8426485d110e604ac064c0ad019230c40af81050e061a1a056c01512a20ddc12985bf06961afc573834f0d42189c31f865f0d1602b22e8c4c9002a25441298ae7069e1a8403b80230cb61a0c056c0ad02bd1326129898d14e508e64a88253019e16fc1bb834b0d7e0d3c4c683f70ec210bc2e8879d0c7629cc11bc95104a608dc2df415f84a6074c11c8c310332057a0dfc1d3019e06fc004874a837f263412981d312a213240df820d12022c5c004834f0d42226443c83770b7e1afc1a58a630c9d06fe10680090992094c4a88ae710f61ec44c68901069e254412983770b7e10bc0df82378d42074c11b44c9925e13223c9c2c11726072a3b8c7b511711d2e5d8887c8ddb13fc55d40a9819e1ed41a786a100aa1bb40ac80a911a11cee27f81cf042e053a264c009019e26344a882530b72074c2df841d06261f4c10681e9010213245c2464f8c7608de36d8401148a) (ReplayFast.packedGroup 6 0x1f542598045184e09342e1895e89670df42fc861110ea183c3df44af84360df4302861105620c4c432887f154a20ba158c37d0c1e17e430882b10f7e21d2255c763097911fe30b840486fb21dc23f885506fa01d443a887901460cec43d896f10fd11fe3d3837d8b3a21f45828b5b10fa2c14051821913221eec050433b80ea0614183c2910df50b76033806305b903862f985cb0b920a442f9879b12ba14fc07082c5042e1a8a13dc0e504f607d20decc430379034606888fc842b2514391415585f613320a4c15902aa0c1a09bc2cd067613ac09b40eb830a0854289860501d60524270431980761b02180c2eb06320c741be830086ef0ddc197446390aa11cc42b42d583220b52027c50508c6257402743d980ba0f5a1b9c2dd09c6304c2f3436d931617344d081cd0ee50aee11189a900560aec582436586ca2f0219ec0ef09e90cb608d8505179d0b9627e8bce82d30bb41b0413786760b92001c00301a7152c1b985d70ef61de4525864509e20db43e04003930228b446183d9037a11fc0c786d5037e152c3e0851900061db43b78a4b130628ac50a85a10aea041c09b8128800716f42dd80d302d20cf41fd811100060cb21ecc54b09561df45c58a9303320f6463144ab8a9628ac47485750322285224cc54b0eba1d54515892d091f2a4c2ba44618b862fea0e2c067042e23740e2442581a6078a207c5fd0bc51016293852502090f8e4448b9708e6002443e43d999021cf21e3c40f081a2914212812a86ef063c36a4355877a20ba1a7c4611342251429f85c8869706dc082409b96ae0b02016c02d01350cd60168bd8861f00b437e430d805a22e20a0c02d028100e60168038861300b42024247805a091a0f3c02d03cd0c1e0168600806700b40194113805a044a17cc02d06690086016802082f700b40bd406b805a01aa011c02d00450b7e01688c885ab00b44664139805a04e214fc02d14fd0a6601686e080f300b403c425d805a0972147c02d0e6d08e60168a68846f00b43524221805a0c1a0fcc02d179907b6016880683d300b459041e3805a19ea0dfc02d116d06f60168646836f00b430c418f805a18a20bac02d0c4d053e016863e807700b401d412b805a18ea088c02d119d041601689f081df00b458940d9805a177a039c02d13a501c617d865680df0e3424f406d947621c2028c21d0c62087427f811b039e053c5b685350e6a13b2027cbcf02322682018c71f106100be2848886805b00b43f8806d100a004401783e9020900be0368805005a1fc400880d90fba1fd40958c490e261b1c5b4830c805b01c4404804f005e01440168031100601b440280d90fba01bc03983f702221fd40958423095e1c4c38887fb154625443f48b690fda16fc53780ef049a131c3f04111809e00bc028802d0062200c036880501b21f7403a880d02220fb43f4802510021834582411180da2014082c0d90d761f72038c06d100a06fc082804f005e01440168031100601b440280d90fba044440680750bda1fd428687e90c4a01c2088c10500da20140c28801009e00bc028802d0062200c06c87dd004a2da43f4410580da201430280110fe21fb40c28801009e00bc028802d0062200c06c87dd02221fd429681048223013c0178051005a00c4401806d02ea2012082c95b0fd101fe2fd890b1562159414f40718fea11cc624406d820a01fc3f0807100da01bc08885a50ebe26240528081010e0f643f64133802607ea082c7f5020a1d7c5418b15025711cc23d8498820b01c42d1407f81b21f74038806d00de04cc2ad407180fe20040388809025617cc4068105126904d608d8512820b28ac082407180fe20040388073031e16d2095c13504e604aa09ac07f100201c403985c90a3a16d2082c105175d01fe03f812b841a1f8203fc0d90fba081c03f812b10121fd409a8433101e1fb209ac07f037a1fd2095c1cf185209cc30486b905920a3c5be407f840e08343f0807f025604d209fc53d0e4d04d60db8800825701fc06c87dd0c261d24406859f022f184c0e78755125a176413f88d7022b13fc4e0407f81b21f7403f88010a860d54088c59f0eba1b24186407f81b21f742a1807f020a203203fc5ff052201fc45f41058a8e1ff206cc0d9100a083c088804f005e01440168031100604142aa87fc820b013c0178051005a00c440180d9100a044409a8115101216843ae88e90fce2954038806d12c204fc09181050ada1e1409583e30c2e2874335872d0a5e045c0f18768826b0444027802f00a200b4018880301b22014400854b05aa2eba08ac0d9100a13bc08a87e104e601b406c88051732043c03781f9026702044db4115822a1d5c3af8a830c12044409881350fea2cf43f281330fe211dc6244135826a28f43f88bc70fc9045606c8bd082230364402820f022a20240888801101a255c3f6849903d21fd420f80d9100a01bc03985a50ebe2a0c2558471150907a608a88090222200400e880c822b03644028a1101b2201410781150fc21d744b0880d00e201b409f81210fbd04563ae8961101a0364402807100da082c04c813f024227dc3f24111822a044440441bd933a1a62088c0d9100a083c06c880502221ff208ac9cf101a0364402807100e61fd42f981150fc2082c2d0875d145615e42a189ee822b17cc038807305be09cc20e85c90d32)) (q (ReplayFast.packedGroup 6 0xac443e803516d620ba066c1cf10320ab415582af056221f401a882f09b2135c2d5887f163e1d5c00980a5850a210a01ac4db006a21ec30980cd098e0ac443e85a10eae1d544a8892d003e073c06880a501d221dc13f870110f1007e108801e81d3073c10e82c081a3087408b40a5849a2db42de83af0a3a2f6a01ac877019a26ec44082b110fa131c3d085a10a961d5c3aa8a5512a224b40528843090a008c432880f00690296066825f01d22b0c05280951379033643f860b04e6144c08e811b1326033439380ff0a6608440c040cd809a264c09f40cb8562169c43e40a584221f341b282b110fa131c01a88751032033442a8027014a043c34e80cb0b4a1d744b087cb03221e8419b80d112aa1074176815281a305bc269811106c606fa065c5a50ebe26240658438814b009c158887d098e16943af89890eaa24b43ab8951042207cc0fb824d010216fc05284a5137622040a385da819b0ac443e84c70b4a1d5c4a8805d158609345b685bf05ce10741ed403584221f3440c80cd158607cc0408365021e128426382b110fa1e8419b80d107ce00d442a802714221d743af896113121f2c06580a502de03ec0ba866481a3115c1ec40cd90322db41378a7d049a0cdc068808107b200d625083c3098e0ac443e83e710aa2844013875f131202944aa80cd087e00d407d40d1866e29f425083c30422131c158887d0f4207dc08783d907ce215450880270eae1d743af895112c226243e585bd12aa05c406881e289bf147c43c44db93762202263c425040e0ac443e820f1032046c0f98051049a21ec2cf875712a22b9c43c4023974e06dc01141178a86045a212c2b110fa0834417441b868610920bec17d0cf9016e1588ad310f9015e3aa862f0eba28ac02d8057156e0b8a05ec00910860a2c2ff8929083602f2259c4b3001221d425cc9cf10fd12ce44689cf115512be44b800910ed0d2e2d2875500b218741a5423f88e208fc3ea422d8eae25441168ad489270fbc285446f8e261db43bd8abf095216ec2df870d068a09720f7c20d010e29440f781d50c2e0964082446d8eae02b403c882e88c717ec0e48581117d117649083f287f70ec41f38c330cba249c26c81cd01fa11bc271431d89fa0bac1f383b107f20c7408c802887f30f9c53e8bba87db0c942138408874f08441d783a911ba235a1cdcbe1132500de30984ff039e00dc55d4371903a2b4440f42f382322f3a114c43709bd07ae4dc812d8a1e00cc2ed4045808a04b403a80a10786087c00882b103d61d9c49681470b0507ae1e1801105621d8412683c3008a04b400882b100ea028424081eb1546131c3ad40e581ca136a0f5c429077204b403a80a10dfe1db43bd83710b75011639882b1008a04b403a80a103d613ec114882b106e00944194229825a01d40f584fb04520bca0f5cb89025901161e1812d00ea0fb40f5839b008904b609683c3074e1e9c1f743a798e604b60968509074e0fae04b82f2825b04b41e184330016004415883d307f20fec3bc83eb12a21b642df840b049a1af21fdc12d00160e9c1e1801107a602842eb8b9107f60f0c008876d154612e42a5865487f71cbc17943f9814209fc5ee828507d71de44a883a7025a10cc5f943a7825a10cc1d3877b0ef22a8c4a885bf049a14ac61543a7825a1dd40504373949e1c4c55189a50ca90dc60bb840b018e102419f85d70a1e14441b888fe825b04b41b9888685e71e2c10d412d825a0bca189c3ef15290bce0518313110e0bcc050437386e622343d3831286e7220c1e18011056210a42b685d316ba0bcc022800b0d8a257c236883085e7215c1e1801105e60ac2189c3c308b90bce012888284532af40504219939e03c20f2c3a100761b8a078c21903ca2254078822907fa21c2114c1e5171213ec2a7821910c222543a182f3115608a464986f70cfe23a43bd85dd09ee09fc090892485e72254008823504320794078c0a301e2228a11ac4930be108660f288ab0a0208640518bb91352153c4458bb5002221c42eb82230ef61dfc45a8a8305e5088e20e8747062507960f282230a0e0a442fc80750df5088e11a897d044508d627d822380ea222c43086af104a228c00482b1074e225205ac8a711362284449854511e9002e05a82350016132405a84af08e200242fc89290d5e25ec3ed821b09662a043b6869704461d6401842238bf20024005894b0a02088a005c0b50016174c11ac0110fa9002e05084710c1e002c25e40b5816a08d405a83730faa087c02e8c2b03ee09bc27288d286e702d40048a9707d6088e15884af099212f41fd8a4b160e118a05ac4af08e200c405a87d5056217e4494821b04a6074c2f385e3052a150c1b98565099212f428f83fb08060fe433440b589c2088c28189a90056061c238823f11ca0bb405a804c89c3002404b821b04320a1459d812f035602ec12544c98e32221a1fdc51f0e521db43e083fb0b7512f62568882896712b440d44af910a12b623d847301420024158400b8bce178c2b2800a87030674019437d912e167c1c08754857f154c15f435997b60ea41d7835909c50ac61be85f90c0a183c30880a110fe21ec43a82b110ca0c4c25784bd01d220bc25983030faa27ac1ce85d7126e1c4425644bd86fa0ac430785f9008a12ca257c4af06fa181430882b1062621fc2fc80a10c1e) (ReplayFast.packedGroup 6 0x69c2808bb90142028c1178011044603c43ea80450bed069e0d38b0b07fa215a0d3cb0b095a12843c5821b034e3094302885b045e00d407583bd1056074c42c833b167202820d3c4a10146069c2fc8306834f028c42e81a710b21e2c10d80a1013a20ac5d1885a834f2164078878b0436142442e86af101e0284415854b00261de44f9419180261bca0c0c2fb077a28fa0bec29f02dd05c6004803482df0f1c210840c829314640a4851682bb11dc59a814f92a22b52094c63710d9045e10d884c820f028445440ed86560c9416f40cd82221b7a054c54d14d500160948107000a27fa01ac03510ed02963ab875512a224b406c85d6806b00d414280a4806b00d4054887f014a033407682b110fa00d443a888110f227d43bd8983141e07fa010c8e9004103b63048265051606bc2f2867d01da160456d40cd815221fc052803510ea0ac443e859f0eaa24b443c89f5110217cc14586a91251029606682b110fa0294417884303a60f4c59340cd908602a443f80a5027e033442a811710f104fe2f9834f0179045e158887d006a167c3aa892d0eba23a43ab86451102025c3c08555142a28743808561026207e40de810705ea1b3c4ff40cd908602a443f82b110fa029401a80cd017a22043ea8a8712ae21ea066c9a1009e09d429f8685012d02a6052882f02de0ac443e8035022e03343aa892d110221d42438225098e02a461c81a10065045e08b887b0bfa00d43c4817d1251045e08b8131056221f4052882f098e00d42d0875d11d228ac3ab895110ea1e8443c88cb0a8a03cc63186bf15ea0b5208bc2b110fa029441784c7006a16843ae8a2b0eae19144a8822510ea1e8440c81170246049443c854501e6147c0dd851915ea053c0ae4117856221f426385a10eba23a44658878814b21e426d803510ea02943aa892d13ea21da079c4370a4a1eaa065c52704aa1da205ec5f304ed02a6263803510ea0ac44b9887c814b0ac42cf887c80df141417940378b1e130c2c84035856221f40378881006e02942388543006a20bc2eb877b1306032a037c0a500de21ec01b82b110fa00d441784a10ba617fc2f0865d035221e409f85a50eae254405482c50976172c43f8013017902a61268ae7096502960528ca311010296037887b015221fc26f80a4815302a430585c7056221f401a882f041a107422c886512560f4c52140a9856221f401a882f0152032e10680ca81531474052887f015203fc4ae40a98a3a029443f860b00de21ec01b85430eba1d54515892d0152135c1c785728153182c037887b1326070c43c827f17150296037887b006e150c01a882f098e0ac443e87ab0b4e1d5c3ae875512a228ac49686bf0b7a096c08b406f806e01bc2bf80a910fe029420e80f3022b0a4c4b540f3806e11c407988810ace1972079c03700de02a443f84c70a860ac452a887c815315fc2c086130a72262c4a2845f01fe0b1426b81b301e60e3427140a5898e01bc28e82b10f5621f2037c06f083a029442a83b10c2600d441780a9022a29f2054c865056221f41e98b0880df0ac443e8035105e029442a89211032082c2d08877014a2154309817110fe248440c803703020fec0548a3701fa01ba0c0c035105e24ac158887d10ca1d744748757131a00d4417820b006e150c3d087e7147610ec21e811303dd05c6158887d006a20bc052885512422064105861302e21734126826512ae210c43281d3121e236a0b8c0a510aa0ec43098993022b07344ef40d1839e0452052c877006a20bc158887d13ce00dc2a188c0806f21e44e7887f006e033202dc3b109fa163201bc17110ee0294068887b00b600dc40c89cf10fe184c01a882f0eae1d743aa801311d224b44218175110217a445f8c33098a0daa0bacb8d0df200cc3804171856221f44e7887f014a034443d861300b625ac07f82c508c622042c4851d098e16843d58755083a24b426b84711639016e01a882f139e21fc068887b00b60ebc5ab816f9086004c3ab82b113ce21f202dc24d02de14744e7805b10fd05be12680d110f6273c43f84c70c260294158887d0b1a164c0e782b90392206445f88810b4225543ae8755083a23a4496862f09ae11c43d084fd10aa21dc1c889b905f60cf20a9c61307361734149898a827f00d421240d181a212e208bc2b110fa131c3d085d7027e123c08b413f868615ca08bc1110ffe0b8a068c8790a3e029401a80cd0eae25443228ae7044e0934121887702a21c92066c4c701950296158887d006a20bc10680cd014a244c43d40a58522220406880a4819b0a440688881019a21ec052c0cb10fe00d43d0846d01490336158887d01a221fc066803517b6147409f40d185222204066827f056221f408b80d110f62f6c1cd898b10f20a4c23885a50eaa24b45f7887681a30a44440827f0562034443e41178522220413f88dd056221f41d480d110f50336158887d006a20bc15781a7054a03340a9828b052a210c27183a910f6045c056887e82a72204158887d019a054c43d827f01a1054e0d38035105e0ac443e81cf0752162c2c4881909c6281c144887f0132210a09fc5a70eae25441428226822f172c3a785c8819b12e4066887b006a20bc158887d022e0a2c42180ad815a07ea08bc2b110fa033443d827f110203464998876819b069c13f81cf10320334238865d1102)))) (q (q (q (ReplayFast.packedGroup 6 0x10cc05181df006a092c15d831f02a211c4047800b09462b4206cc01b054a02840e98117008a041c0788599034e051c09680d913d2028c0ef89bd05760934238800b12bd077e5aa83db07ae076e17580ce81b3069c0c886e5154624b43b680d9043a175a09dc31f05a9006e15280a103a6045c0228107050a03c412e8599034e051c0c8841d065e028c00d86e50dd624dc551892d12c21c443b687d70b7e01dc06c824d03b6077c20285d9137a06dc06a819d0326325409d81a8865f107405081d3022e069c09682b7063b02ec4a4412d820e07540e980f10a4e16640c88477063a03b420486d90e221de43eb812c86570b6c23f431d81e2166448d825b0ece07dc35988ea854b147418e811703a602844848107042209cc0d387170b9e118420e827904f6028c1b288e7054a1b9423b8af0863b069c13286b10b9e1724053841d0be618240838461063a0c9605d86b0863b166423b871b0bad068e14282430346250c1604313854a013211ec5c90b8e0a944a2417d840e1dca0b7c6d90c8a05bc203840102f905be36c86a1047a14540ad816e861b0b5461a803485cb2d9c5818c75057505f628d840902b60f040be42d18bf622fa12ec1470a3e04da11bc557115d02f618e83f90a6e0b9203fc50509d900c60508031061a1692018c17100fe20d4018883b10621e440a740318ebe2a0c3ab893700fe00c441b883102e2255c416841f0982288203fc835125e20dc05083130b3d00c6418879102e200c41de83250eae1d543af8983017a254436c862f150620ec03f84090ed62afc56a8adf0b7e0e5c168833f04ba0cbc3668236864b167c0504313817a20ec3ab895102e22a0420e842900fe20b42b4856d0eba23a460b40bd8ebe2a0c3ab86d9126e02840b889cf017a04fc418841d105a2a141dc8471079217bc529883506261024205832b014e001c35881d710510c4e0b8813f105a0ee4586430d840e0a440ff414f8eae08b4292814e860f159420742f583a60da2179c59f0eae24dc34d41c18aea0d142bc40e381c6070206dc47b01b5000e28f800285e30fdc24f42e787ee119a16fc3f708c902fe1fb80be806b106401a42d5882600d215dc415006902ee05d8034856f113401a42b188a200d2157c455006902c60588034816f02dc01a40b9817200d2155c44f00690a962298034853f123401a429b891200d214ac44b00690a2e22480348513111c01a4277888a00d213ac3330069010602080f082ab0ef40aa406d80da03c2133c3bd099901561f3805484830d041d1423b87720fb2089c0010619005600a8112802f167c08b4007802e001a11ac99b032108be3a681a8844f24b417f8ad10e020f7c2a480328447105c01a400b80162c9210fc00b08b9087600583e2816b002c05a421b8016122a006c00b0019086600584d483ef002c2cd41ef801608ea0f1c00b1909070e0058b80835f002c60041ab801631520d4c00b1045069e00588888323002c3da418580160fc20a3c00b113504de00588a08253002c30a40f18016229a075c00b10bd033e00583f48147002c43740a1801620e2047c00b112501fe41d8423106101d600583f28013002c0048035077a0f8c45387d30811017e1d58316808b0a6c1028045117a06ac567812e808b0a6c1028045035609041784045959e011414d824b03fe081402f808f056e2bb202fc067025d0116567807f0536081409781b105ba237a017c18f0e7100463e7800b8016028401a400b80160ef401780110c7a220c0d380a311220e7c02f83c300ea011440e80f1004e108c51987130e221b1c36c814f145e2f9c204851f026d028600580a3112200bc008863d1106069c0048c25014203c43a0888e80bf002c01780110c7a12f2005c1a700be0114078802f002218f42ce800b019e041c32c80350bf20ef44f186f70fbe0a44474812114b613ca067c02f002218f4051821f019e1dec0a38bdc80bf00bc008863d00be03c4005856f0142028c067877b1911033e0d380a30b86194a03ac5030575011601780110c7a033a008c075034e0c0c0178011008a124c0784011805e00440d3807506060c4a008c075005e069c181859d00222444083401180ea00bc00880f1019f03ac02f401180ea069c4368867002200d4324851f10d501d601787c916b500be03a8be9005e004403a850900121e2c10d83e9012d01d60178075046a004203ac02f001201d461280f101421e2c10d88310016033c3bc8c8880eb00bc61280f1001202840d383030f16086c250807519122f54067877880eb00bc61280f10942002a017c59d005e2504083402f80ea19cc01785d309420faa03ac5d3005e12843c5821b01e22ae40178035034e01d424a81a70f16086c3c78191106d01d601a802f0846069c3c5821b106622440098711146500be01a81a7005e01d4050812906aa1204133402f806a069c3c5883111061ab444283bd05f6248c0d3878b0436221c0178185103603c401cc013007104a609481a907fa21a20d4c03500ea02843c5821b0432004c379807b034d04a601a81a70f16086c02283b901e208640c28129110e20c444182fb17c62212094c04501e204a4302833a825300d420f804504320ee40d380a108ee0dcc02280f1030a08641e1803507721e2c10d8129183220da0d3c1a70352214c02280f114ce08641f741a98f4e) (ReplayFast.packedGroup 6 0x72409f84cb015623742b582c302e224a44dd8207024e045a055c5430a3a24841d880f10a4a149c20e819106c60c1c1c5810706f603d416b80c1052a28d4202811109021b9432d892d0d6617740cd81f9015504fe18d838b15d104f601581870099039e490802b038e23b2058c3c3006e001428e8063075202fc28e8005006e018c183810701ce023c00580b101eb0ea43098afb0b1a073c0e6838b009a0a241ad848106f62c4407540b1876e13f4075893f04da1c741448b5716da045c55380a080c702c41db8062816300dc0028613028e028c4978107016203d41d38b6d04de0fe422b82ed01d6135c04780fd07b605545eb82ba81eb028c0588117000a24bc08380a101ea116403240f58142028c05881170a3a0014497810701ea085403240f591f62e4a058c00516ae115c00c40658016023c00280f1017a004c1ca80ea80c700dc002861300ca24a44dd811700c60282032c3c3006e001428e810700ca02841d38b6d001602c405fc61309ae078c15c89de8163041c3098289090206044e0858d039215aa032c107049a001428e8063022e2d5c068800b035200640438209083a0a241ad89eb09021bbc0c0863306ba13b2031c24d0a3a074c2a486e50d261fbc46d84ff035100e646e82c4806f00144e780050ada12840a380f1006e13fc27e808f035203ac0318171008a26ec08b80390141018e078803709fa023c27f80650352041c00580eb000a0a34013806300ce051c23886130a3a0bc449f8b11027a1c74051838f04ee06c400c8203022e084400980a080cb051c07580050cba041c03284e302aa0a6a032c155053d00de0028613028e147404780b111ba01942a18555006e041c0e482d080cb14740028613016203c4047806509c607242cb83b1074e12dc07580a10032045c009839481630ea41c6858c80cb051c047861309220a7c032810700b60cba057c6130b9a03c408b8147032202bc14888dd020e0ea414984d706ca0ab40508afb002613fc27e871d011e13cc50e81a901d60f1409282f8815f045c05780b0816f184c1d483870526302a058c6130b9a03c407a84e307520a4c1b2804d014207340098afb0e3a13f4047893f01d502be05880af09c602fc1d48292815f184c07e82c5039a02bc02640b18c2602dc07e80b1069902de30984e307520a4c02683210f2e0b5200cc0050c2614741428019036604fc4de8243016e07f402681cd02c20d64271838d070e0b520fec2850366090c309804b075e06b40b141b3808a0a145ab83af0c2607fc10282b3056a06c40d984d681a3184c06840198a3a0114083800b000a07f400c41b1839206c42c941fd96ae01140838613077a12040fe81c91382060604784fd030107f65ab83af008a184c0fe84d7056a26420fecb570c2606cc159899083670ebc2c9837f0ad506b60e481ad0b250066002851d050a00640e681c915b1060654780ea80330a1430982c1042e06a416280fd01fe00640c08bdb075e01340b081b50242163c1c784fd011e0c8c075418180ce2a8200cc285003105961448295118a05920b7c0950de905963098afb0b2e040465041578c260a7c07e821882970ea414d84d6827f02e412240cd8762277a062c0a307a203aa01dc4ff0c26073c07e89c10bd5006e4f580a08013184c27f81cf0dda00ac47681b102950016002810700120974078813f028e002409b85210a46001408381710036069c051841f0772023c0c8821d17061f441df86ff122e03340cd86e506060f2c17080c506310026002810702e2006c2b680090075049e55580a0821b056c091810c819b08740c080ea818f17f424d4009843a00140838171077a0014083813f01e2051c2928527003605c40d380f1084615b40478191122e1ad43b3870f0d6e1b5c2df878f0012102c0638329019a12a201dc1a70146107c1dc808f043a2e0c3e883bf0e2628fc51882fb05fe090200ac4ff11da163c0d981ad048500160a3801b000a028c0478b830ef60ce2002c147007603c412e8005022e023c078801500a20284009833a802b174c00f8096800b00ec078801b034e051c047800b02ca087400282a5049500164fa87790c8a25443bd8a4b0a4a149c0c880a115ea2ea459c84050ce21b345068015142a19bc0938004802b27d43bf8a830ef6292c3bc8191002a048c32084f902ae0bfc3444165811e069c5a187508077051c00d81a70a3a00ec13285cf055611dc520808e8077023c01d81170ba614740b2823d0b9e09cc154870b012d05960d38477028e155401d81170036064428e89570b9e04dc644824d0a46148459c816f0ef100ee08b8147011e069c15584771342059413c841d0b72174c0c88ad10efe2a0c04b804f01d626945a581fd0075076e0ed83da855f0abc18942df808a045a01dc03b0e6614c2152c2b70562013408e805d181901c623b846e803716640a382a501e2097400d821100e2107400f82df014605c4083808f0f5e0cee3bc8339843a2b4200fc80f003d0cbe0aa80ea80e303c4197808f00a206a4014824b00e20cce1b28b6d06571c1456140718146064410e818500e203ac27e8085875a139a038c599067201c417d8123010a0cac2fa424b8422092a197c211034e10cc051824b8f9a04b61b282ed01b301741ed401b854a03c40d381470142074c08b8045050a041c00d80d90846)) (q (ReplayFast.packedGroup 6 0x143c2b882cd06ed061e21881f082b30bf4110861f02b2156436889fe83072d845c382ae830311f42ec8b3f033a074c019417f8992175a0bec481034905a62a1805b0b6d02e605c829f0575054e34d81e4829308c44ff412f838204ba0a2c0330b050076240801c827f0a7c271412f83ca15e2017c02f0ac5048e1dc848303d210ac3ec40f9922a216a07bc1d50c3d03d62d387550c5e01ea074c191000a051c2a28148819f033c06240e589023182062c3d7061a0b941ea40c188ee2952039c0a3077200140c886670cd21cac37f8519029210ac03940b1834e1d4408340ad809a07d403a80e4815310c42e283ce811b10a40a540638772167c20f89e080bb12042148ae2809f076401c804f00ca017403180970b4a1d743aa875f145623a44968a83000202a4056821b191202345da8003099102b628e80ad17e2223441388a5112e16c411981bb14ba14843f382ab05fe11cc18740ad985a17646448bb30992232c37c83808153227c4428c2d1871018e02e8039009e019417583e7139e169c3aa892d00c6227c6168919013b09dc2b4406380ca169c3aa892d0eba23a4014808d00c613c41778315071e027403285a70eba23a42788a2b0eaa147c2bc8825115606e4113408d9122147c44a405d8072013c032802905d60f0c02e84a107ce273c2d3875d0eaa28ac496808d0152225c3d48891103a2254616876903760b8c48c841b0f5502a603285a70eaa24b43ae88e91456018c27882ef062a0e3c2b9809d914a208404e8174811b01942d38755125a227c44c888f1912137404e8485093200ca02ec0650b4a1d7451588e900ba227c44c888f110a207c61687e701520f142ba81b90225017603285a50eaa24b402e889700cf22445d98b6e80bb0194031805c80cb0764105822e80c715542d8405d8b4e1d744748a2b03b2025c02e888d104e229405483c50fce2e34089405d8eaa24b43ab864515a2137428c851703320dbc019404f807206a40478005028e00f44e780c10ad100f609b8545020e069c10e80d313ea2d8c3bd8123024a292c3f38112807300e402787e3011a25742e385cf05521c2a01cc05d007200f42b487e304362d54616806300ca051c002808f01e2069c033842313ea27f401a4065843630b42d28755125a322423889190575018e10380630b3e1d540ff892d04fe1372031c20701e2069c0338423006a0aec0ff838511b900f602e8039018202b4594808100fa02c401e827714fa01bc0bf81890a3a092403180c500ca22aa031c05d1146226441b8063097d019601e827700ba00e406080c5112a1204543403d80ba00e406082eb007a16940378064818b017401c80c1083a29f4330806e818310740a3813701e2041c0338ae3090209da058c207015a1414180841d00ba08040a28bcf0a3a2754057c951041a16ec41d40ad883a017401c82eb07ce086c033803d00de167c032c21b0eaa24b411f8c88807b107410d8067025214742a0803d030601940be85a480cf051c09b80f1043a2b8a032c21b0eae1d544a8892d0b76295a02ec2eb065a01741ed80f90a8100e60b883bd00ce0194018803902e201140558063116102ae44c80ad1091019e0328031007205c402283bd028e018c19381c280cb00c40b883bd00ca01143748bff03850196106803080c7074c08b884b13ce147c3ab87ab12a210742118569138900e60b880f1077a083445881d3006f011442740058032097400289cf01e1007628783088033001400c892f0037002c0834019803a001400d80a3003229f40e682770a3a0ef44978107090206040318038803b001400d80a3003202f40758277006e051c183810702aa023a00cc01b014600dc002851d00320074032828d11ba0a9c15683a917b6150c1c38169015d0196002801b0146147447d80ab000a007407e801b0146184c00c811700ce138c49781c9020e0b0403282110141019e05580050036028c01b86130032045c0338307020e0194050821101d2190a055c1470a3a001400e808f0036028c01b8613146e03ac15c80ab17b6018c1838387020e055416a40ab800a0ea4031401d806e001430980190a3a135c1d4892f020e002c031861309ae0ea446e83af058a0724057401b806e001430983c300360864058851d000a184c00d83c3006e006408b801d05220a3446e82ad11da0ea427e807509a1007600e89470141007630985cd01e20f0c00982530ca20074268821f0c4606a200ec0ff01ee184c1d883af01d601340af81cd0fe606a200dc0b1078600dc00286130a3a107400d828b13260ee40e68039015603dc2678153003a0b041038217042206a4050808709fa031200ec01d0a86041c13f8285022e030430380a081830ee40e983dc8157001400d8993039a0a2c1dc841d0162184c1628a13050a028408b80870a921a5201cc6130b2e2bec2678038803703c40588037000a147405580eb028e023c20e80f5018204bc2a18585127e1c7449b801b05220a14083811702aa004c144829506ca028200dc6130582084400d412f8c26103c190810702aa049e1448295009903d630983af0752133c46e82c5039a161c026840f052a055408340c1811e051c30985970b1a073c0e48543025e0304183810701ea055414a40c191ba0812055c08f01e202c401b80050c26051c28e83b109fa248402d85970052) (ReplayFast.packedGroup 6 0x23a4496811e83bf02ec04b85a50eba1d54474892d03be058c24380ae83bf029405d809703be21a40f2c8170b4e1d743aa88e9125a05d443540bb814a02ec0c4c1070146069c078801900161b9a05dc0a5017621cc09a888d037620f42d18757126e25442df81e10311077e06d85a483b705fc009884081772b3c05280bb0b4a040c0ed882d01b606020edc1d302662c3c0bf41039082036c08540bb906205140998844814b0294059c0a1011e069c083819101e202cc112821d028e006400589f50ef225442d980bb0d06040a05dcaf50452077a059c08f034e03c408b80130ef227d40a340a583b616943ab875d12a223a40528897026a22343de883d104e2fc457a889f01e62e3411680b310c608dc0db8405020a09643b440a58b4a1d5449681e503b6025c2d28755125a1d7447480bb023e07c42d287550eba23a40fb87a91766029444741f7925a07d40ba87ad10b60bec23d823883eb27d440f411f910622140ba881a8177076c04b85a503ea07aa059c4fd05d602cc05d8763023e098412441f589fa0bac14284ab016507ae3aa892d18a207ac42340af815e060a0f2c163035e07920edc1db107a20c40f8ca171871076e0ed813502c606bc2d28755125a0796568818283bf16cc08241db959e169c3ab875d0eaa004c474892d108e21144288487109202be38083811429003600680ae816b003405a41cb801a1d0a0e3c00d043501b6006806c838b00342a741c3801a1e8a020c00d0081070600681f6837b003460f41bb801a12720dcc00d039506be0068bb4834300344ac4011801a00420cfc00d1889065e0068bf8830f00343dc4183801a2272094c00d025103c600680f08303003441d417f801a21c20b9c00d1145058e0068894828b00344454135801a22aa097c00d10c1048e006827c82270034412410b801a213a081cad116c61de40cb8c8082031f9c07b86da81fb24b40a240e1806e168206ac2fb02f500de00687550a9200da063c529085a1eaa05fc755077a12041c4828e805f03fc01f401d925a0074317892d077a160c48c82f7034200ba029c053152604ba058c0db0b3d02a60e982de8123287450a8701033a0882046c429161101ce084859f076e0bec3ae88e90f660b6c0cf811280c71074046403f84c60242006c9cf001900f61d78075017e110407e82b906fe0bc200bc03d028d003600680170422018c3048183007e1c5c13d835f05cd018e13986090f9a0db200bc00d12ae005c0d3800d0152028c05086090a662b6c08b81d300c500f60058072802f0034304853315b602c400b80310ced005e0068957001a00f4304853315b602a405880170522031a01ec6090a662b6c05480b1103620c4356820b077a22c200bc065002e0c4443983b91161005e59e818b0e4100360068147000a005c07080b1035200f40474017802e00340838147000a11840d380b1026e286c3bc8645035e28140dc40b1939e02c429984ff139a18240e780d5086a25142e440a98c1202a2058c00d0162005c08340b1801a023c0068135014211840a380050202028c08184810162182c135811703a601ca058c4810ba604dc0d380b11402107c1ce4103801a04d405084610202028c1db89cf043a0c943c381168203003401c814701d60404006808e8203003409b8b07115a273c0d340e184e6038206ac6090a660ecc1ab8478819f061c2cf40c5841a20d2054c23d0a76262c15789b28123040416240638772272a006c00d002f273c54285f305221aa2006c9cf001a2294446801700c621cc04888270b3e1d5c3ae8937145623a461480810616227c2d8889714ba0b2c25a80a9078a001a048c135002d018e0488017801a273c00b8bf1064a005c00689cf17e206e40a8883d00ca169c3ab86450db21ac40538265111a227c2d885190a3a173c20e85ac802f00344e78017107a2294446889700c621cc2cf8757126e26343ae8a2b11d20c9418888510f7a08340438a5106f2227c2d88b79116202a40b988cb020a040c5a94063807206aa00bc00d139e223441e801710c600e449c8872802f00344e7837d111900364e78017110e018c108800d0122224438c8bc316722262031c017139e20dc01ac9e70eaa24b4616817e802f273c0628017026a30a42898211012a047403182af006a0aec1c282dd11ba190a031c0c5002e30a404a86b1010204d44e780cf0e42018c5d240cf8f4a22143e18867103621141dc820f1422290c52a875d0eaa109c515892d0376048c5c54017939e005c0cd80970b4a1d5449680cf064a129c62d4017939e03140988c2d01aa058c00b882d106620a42cf8a870eba1d5459f847d11d224b40eb84f3174e06f200bc01703a62cfc0858868802f210442380170eba1d54474892d030213ca0b1c83110ce1ab41068b0e819f273c06280ce81ab085c13282850d6206e406a81c5176e058a067cc2d0b3e1c843ae8755110a20c4433888311d224b45c583b90ae213cc2a48380818b02444e781c10556070c06280cf033630b464382ab05762d540ed40cf939e070406781c38556077c35840cf8382273c01c82ab019d07060e08477193907064e787c31062083447841b9850a1a9a0c0c54b0302175a0d9c20d1059069638f8a868337083c117418988221b6a0c3c41f08ee0ee43ab87550ebe24dc36c892d051e2a0c0c383c90812))) (q (q (ReplayFast.packedGroup 6 0xa1404d40278166002410380191066066c0e784ff004e00ac415814d05f6167c090875d11d213d2013c009003220cc41e819b10621c7c0c08791004e2b3c004819b018a1ba401b83bd00c20ac415b896b00de0132030c7e316aa00ee18682bb070a2374385403793ea1dfc54187790c8a1dec33f828716720f940eb809f13320562013c831030202c40d94019841a002200bc88310ae1ddc378401582e20ef401b4009801201140188171002a03c40548005022e0ef412989170ece1704211892f034d0056004803102e200541de80e0802b00244978009006201140b885a50eae26340098621108a053c424400f83b620b2004c009002a005c05181070142021c0074017802a002404b80bd01d6041c0478155028d003e078875b0dca23cc1dc8191028e00140058061122e145c12c825b03aa03b2004c017002a025c250856d001e225c41e80090076209c00c802190c60bec2d2875d0eaa258436488e90c5e243400e4009826a225c00c85a50eae1d743aa893712c21b24474862f121a0d4444b886305f612842b68009104e00760bd8027024a065427b4019877a04d405e808d10e5003e00b8015012e003c0c0883301ea01ec415400f802e005404b8021001e01d401d8018801f00540108075002e00742d28757001e125c434401d802a008403a8017012e002400cc2250ada16943ab875d0eaa2544474892d0c5e246c000801910b200744474019828605d424080f88013184c06881cf0012116c07f86d300310026068896b009a04640044019839e13fc30984e300320ea457e8292801f16943ab8937001e01ca010c097002e005404180bd02fe0ee40b181870306029408988b10b4a099c3ae82ff05fa0082052c61301a224840e78b5712d603fc5444083812e005c00a80bd00f60294434407b817a0c0c30980730b4a1d5c3aa8951125a2a2c28e8169123101ce1128acf03c900664b584ff11d9005e00c8117012e0054050801701d603c400986f3011e01ec083401781e2094c0e98107017a028c2148147000a002c2018016805f16843d589550eba1d5412b88e9125a15840a04019802a0064017883d106605ac415402f805e01cc03ac16301ea04ba039c13300d7211c0b5883e805f02dc09a4019812e02f400a8019107a27e44784019803204d44288aab10e500661de801903a604cc0c3816302fe06840c18481010e2dcc17a866913da0bfc128824f0dfe08ec0f44019831623c200ac02f00d6028c0478107014202ec04b81470032002c00a83b700e603ac17d893f151a1c7423886450a32054445d826116ae01d409383af057901ce051814700320c0c1d884fd0052001c38e807318da0c5a039c2e90639001e1db89370c8a1b6c4b389eb0a2e07541a382cd000d01b64a886450b76145c20e813a80d702ec017809700da20f443988970942227c00a8827082216943ab875d0eaa24dc36d88e90c5e07545c6890300e6218c0358c9280e704d443984a1060624f44b3843b000e01ac041406d8176025c03685a50eba1d54474892d1066089441a801502ea2042036c0bb005e025c250801500da1ea40b1888f103a21a41db861d0b4a1d5c3aa875f126e2544322892d0112262403b85b3022204141a58663053203ec2ec819900e6057c42c40738606259c47c851a80db025c05d8015005e01b411281e50b4e1d5c3ae875511d224b40a1817510b60edc17d808900e501b601780bb044a025c00a81e50606032c08981a1010e01b42d287570eba24dc4c688e9033e23bc3f38347000d032e04b80bb002a00a401784fd07620c0c11281e50c2607ec49b898d0c8a16943ae808711d2032c477861d1442259c20e82d7062e0bbc003818d0fce11c408a8168819716943aa892d03ca0dc464583e1103e12142ec83cd006623e40cc851a802b034427f801516ae0a544b58164817702ec41e8851020e04cc09a40bb805e02ec05080a3022e2e8407840bb805e025c05d80b9094215b42d287570eba1d5436488e9125a032c3c8882d106620a44df882b0ac2187417d8287037e063c08486e3074a0c1416d861a819703cc2d240bb805e025c05d8181037a2f1408540bb83f624dc4a880bb0f2220b44198829137e16942ae8755125a15841a580cb106902ee00986130b4a1d54496818b0176176406881cf1242085c13f81b881771d5c3ae8755002623a44968847007f204c0ba8848805f025c05e802f007e045c07880a1020e023c075801305f61c7450e8146807f025c05e803f026a02e60b181cb0b4a1d744748a1d030502de0998850807f025c05e84a10ada00fc2d3875d0eaa1b24496802f016e20f44198829105620442b0844301a902de05e85a70eae004c0798850805f184c05b82770172138c0e4802f050a184c4b580bb075e0bb40d6826907b502ee5ab804d02c20a5a05bc27707520a6c14982d512d609d405b403f8176025a00ac1cf01a2184c5ab801512d603fc0a5803e81e71d5c3ae801311d2211c41f818b127d02ee0e784ff01a209dc05e8217017603fc09e40bb8c26052c46e82c6803b16cc00e84050c560412052c4290772292204bc0a5031202ec052856d012e225c4398135111a1ef40dd883d104e168c3cc87570eba1eac4aa893712c223a40bb81e1113e03cc36d8b8d080a04445a981ed0d1e05b204bc0bb012e077c2d3875d0eaa) (ReplayFast.packedGroup 6 0xdc01f8007006e184c10883a7005200bc0038049008e03fc13880ac805f001c2d08755125a00dc01483a70422184c4b58365005e0d6c0f184710bae150c2c684e9007a07ca017c00706ca25ac2d08757126e25a43aa862f006e00a41d3856d02fa010c20e87ab005e02fa021c755125a1d5c36c83bd03c60d84238831f0bae102421489068053001c108802904e205e2014c00700a200a427e83a70c2625ac1b2805b019a0ba40e48375062d00fe00382110f9a0d9401cc2ed08ae036201bc5a50eae1d544c18937125a18bc2c189190baa007c003805100620ef40218c4b0d3e003200fc01f000d00ce01a8032802f001c2d08755125a005c30983a7004a00d44b5836500660a240f1847105360a7c2eb88dd09c6150c0e481b1035a06d201ac0070c26084402480ff052a235c0a588dc8067001c028802909fa0e9c309896b06ca033402d828905d2072402f8361070615aa012c00704221f3413b812c802f001c00e80510062168401280db002d00c627e818500520214013c333000d009643389071871007600382110f9a0d9400cc2ed056e036200ac0070422011c13880dd184e0742006c0090019004e2d08755125a0054420875712a224dc2ae861d02061d744748a2b0f2a211c00c884b1266004c08880528033001c3aa892d0eba23a44238051007d00564238755125a110c3ae88e90d9225840f580150c6a01ac05e884a802b1284423809d107e0bec00a884b0a9624cc1c084f6802b001c423856d00a2007440940138a9601a2007c47103c50036211807080130764003c009001a04dc05080f1011e001c0b8804504ba02a408b8253077a152433487670e52170421780e8800f00340508009026e041c00a80a300260edc047854b01e2001c07582fb05b209740a38b0711b21c74019864503321462003c00d0142002409b8107002a028c009800f001a051c00480f104ba0c0c05183b7026e023c2a584a10142064400382870e7a1de42ec8033152606642bb80b50a32096c12c87291546054a009c19101e2074c0098779076a2d7c0114015801a041c0048137011e152c05080f104ba051c02780eb127e0094235871d08e201b2007c00d020e002409b808f0a96069c05080f1043a12544f980eb001e013c051400f88660e72006c00f008a003c0068018801f00340078009030208342d08015032d003e0078045001a003c00cc00902e6060410685a10eaa24b409a83b5026a08943aa892d0eba23a40578162801f00340c0820d0b4200540068181041a00240b981630b42042c0988755125a1d7451580190942071409a8561076a00d40db812f0d1a1b7401c802702fe0bcc1d0400d801e0a84018800c806b11a42cf4031841a003a013cc4f01c615e2007c00f106600360068031107a000c41a400f801e009c01a8045112d00d601a848114aa003401a800f044a15442a9859f01fa1d5201ac027095e003c112800d001230b42d3875d0eaa28ac49683b50bb200cc0c98c63111d009e007800d004e00ac2d0875712a2246c35f80c7008a1ef40958111077a1d744748247020100ae2d08755125a18d2013c17100561ef40308827001a16843ab89510d7e1d74474803510e601dc06b80270256091c3f5402b80c200342d080190a96000c3ae88e90eae25440158037046a1d54496854b0eba23a403140538a961aac141819d189a014a01bc6bf102e1e3403b80d70fce00da031c4f308861f9c0774061959e003a01bc12b01ee2c3a01ac17100320024016c2770ad206aa015c2770ad211a442d40278d7e035c03b8110801f003400c8009001e1e440188833107a20a42d08b9100f21d5c3ae875514aa2544474892d090a008c41682770ad224fc415400f801a003c2d387570eba1d544a8898d002628ac3178621108e204c35f8009004e05c448d83bd018e02ac082851f0a8a00b2007c02b001216843ab8951002607bc5f980390852003a015c00d02e2009c0998846804f16843ab875d0eaa004c474892d10a20ed42a5802b126500360048891106e009c03285a7104200343ae8755044a23a44968045114a05d444c4027801220dc1068009106e16943ab8013159e212a00cc0190b3e060400a8019001205cc0b181c7035e2a1a00cc0190062009c01a881b013201144224035833605c400484230b4a1d5c3af89510db2004c541839315ea2b542df8001049a00d429481050cb616b40618970806b05c4211800d11c6029c2d64027803200c410680190062009c2d0875700262b3c4224027804e00640188171084616943ab895115022b3c00480aa804f00640b88009110e108c2d2875712a22b3c62040198012071c00c88311066069441b4019841a00240e38019026616943ae875511d224b45ee802716ba220c52a848500571e0c0194027801216943aa892d00ce152c61c4019801200d2006c84b01322082004c009125e0032004c009001a00c400c8209045d006600482070bfa0a440e787f7058e037c3e385e6801b00241038027001a028410481a9039e184c06884ff01ce184c4b581b901fe237406482c8801b009c0048207003220f4419819b039e184c06884ff018a27e4015800d0e0209fc16382c1037203fc09189211261003600482070336073c30980d103021dec3bc8a4b127e20ac05e8921036614744b581b9001a03fc03188dc8057)) (q (ReplayFast.packedGroup 5 0xe00389bb001a000c0118017004a007c0ee802108ea167c3ab8755126e25444968969166612c406b801109b90096001820f1025005e1078816801b001c00182070f9a0d940068039000d00362cf80070006008c23a8017040e1f341b28021001a0062011c01f0046058c16980408047001c0118c2716da093401282e9011600ba012c337003e167c3ab875d0eaa24dc4a888e912d206ac01b81ee8047203c0034021841e044a00fc021003e000c23a80250b3e1d5431783bd041e12041514021800e007c0108003040e0e9c01a8475004a167c3aa892d007e008c4b5836517b60a242a1864d03c5009601480208047001c01a8613039207340118127009a08640ab82b909c609d414e822280470a6c09f400d93060034107878c8043000c00f8475003e000c2cf8755125a005c10781f51039007e0288006802f083c40d40038006004e4dd800680230ed40f44003800604d4008801302c600ac0b940138006058c008856d003e004c09a802900e9004e0bf8135028a033c2aa80c08023000c09a810b02c600440e281730026169c499875d0eaa0a0447481bd00b206fc3f386cf0306169c3ab8645029222c2009c003026a004c04e80b88027000c00881c5026a16a43aa892d035e175a008c007000600740088163074e00a401a812f06ca06f400b4011800e058c02880110eaa18bc01881af037a278c0974003800621440118013112e22942d087570c8a25441cc889f0b6216ec2de85190f8208ac1ff88b08027001c0118003003e225c02888270ada214400984a100520082011c0230006009418181aa804b000c011802510e6071c45288510b421d5c4a884b10f7a2ccc208875d145624dc25083990b6215cc02b8152804b00b40e34023800e000c02888270ada214444b801d002600cc1d380350822218c1b280178b460a243aa8b3103c5004e003887304221ef40e185a712aa1eac3ab875d049a095c12a8937158607cc4738081021e0f3c1a482cf020a0cd408686168007000c00b80e48007001c00182710655000e0038013002e000c0128365066e008c2d087570eba1d5449b895111d225a401bc92d185a30bc04984dd166612c404481e880470a240128c2d004614741a98c87000e088c04a8ac3049a1da2011c2e9051200940178331000e30b464484710b4a1d5c3ae893712a223a44b480371586093424280231122208444c83c50121008e573802310d500de04a82ba805f001c08d807e8007005c2d28755130624b4001891916ba00040064003800e16943aa892d0eae24dc00b8129002600541b2801912d232245d984c90006079c44240198032001a00bc013002e) (q (ReplayFast.packedGroup 4 0x51c06982fb160e236409c871c8013001c0118003001600240838147001a0174051400d803e0084017804b00a9002e004809d003e002c00b801102de00b2005c003000a008c000800700120274083800b028e023c00680d30352028c1db84a10606152c08b8213057e1374013818f02720cdc371873d02cd003604e8acf001a00ac0128095051200ea005c0050046000c12e4009800a001c0118003011e041c2a581a7001209740ae4009800e00140018023000204a40d3808f020e152c00a802f0032028c219821d038200241268aa30a5600b2003c005000604da002c0130006001c083808f028e0cbc0118003000e041c002800b02ba00a40d34007800600740038107001e051c0028003002e00e401881a6801f000c00d4007800600740478147020e002c0028117006e069c00180a3076e023c01a8033000e00bc0758289001e2a3a01cc0030046028c2198a3911c21dbc13f872b06cd00de00180010046028c2198a3911c21dbc3b3872b125a1464243815b046207e41dd89968063005c309801f0345008e07880038006005c016807d13790046025801100450026004846e800f0e9c003402f86ca001a016cac3000d00ae2ad8006804b2f0400340239536001a010c7cd000d007e1088006802f097c0034011823a001a006c11b000d) (ReplayFast.packedGroup 1 0x98023000a001c001814704ba0024075808f020e152c58380010e3a045c3228017140a22ea000c0050006008c003800104ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460606 : (runProg 6 (evenMask 217) (s2460606,get4 s2460606 0) p2460606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h52 h58 h59 h61 h64 h91 h96 h113 h114 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2460606 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u91 (R (R Z1372 u75 75) u89 89) 91) u123 123),Z2283,Z3301⟩,⟨⟨Z421,Z4139,Z421,Z421⟩,Z1549,(R u43 Z2394 43),Z3514⟩,⟨(R Z787 u76 76),(R (R (R Z1798 u97 97) u107 107) u115 115),(R u114 Z2687 114),Z3739⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),Z2889,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1416,Z2331,Z3322⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z4162,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,(R u91 Z1578 91),Z2435,Z3591⟩,⟨Z898,Z1857,Z2756,Z3789⟩,⟨(R u7 Z1130 7),Z2033,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3921⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4079,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1462,Z2352,Z3380⟩,⟨Z633,(R u96 Z1635 96),Z2468,Z3641⟩,⟨(R Z977 u52 52),(R u6 Z1918 6),(R Z2803 u117 117),Z3829⟩,⟨(R Z1189 u32 32),(R u57 Z2081 57),(R (R Z3183 u58 58) u61 61),Z3942⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4111,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 Z1509 96),Z2372,Z3469⟩,⟨(R u70 Z674 70),(R Z1716 u50 50),(R u114 (R u113 Z2571 113) 114),Z3694⟩,⟨Z1032,Z1952,Z2824,Z3864⟩,⟨Z1275,(R u43 (R u11 Z2185 11) 43),Z3257,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u12 Z1389 12),(R Z2297 u61 61),(R u96 Z3305 96)⟩,⟨⟨Z440,Z4144,Z440,Z440⟩,(R u96 Z1563 96),Z2410,Z3522⟩,⟨(R u1 Z806 1),(R Z1822 u52 52),Z2691,Z3749⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),Z2901,Z3901⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4049,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1431,Z2335,Z3328⟩,⟨⟨Z590,Z4166,Z590,Z590⟩,(R u96 Z1617 96),(R (R Z2456 u44 44) u64 64),Z3602⟩,⟨(R (R Z919 u3 3) u27 27),Z1866,Z2767,Z3805⟩,⟨(R u71 Z1146 71),Z2045,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4085 u117 117),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1479 u89 89) u125 125),Z2358,Z3386⟩,⟨(R u6 Z642 6),(R u96 Z1639 96),Z2473,Z3656⟩,⟨Z990,(R u6 Z1924 6),Z2810,Z3835⟩,⟨(R u96 Z1198 96),(R (R Z2138 u44 44) u58 58),(R (R Z3206 u122 122) u125 125),Z3956⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4117 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1513,Z2378,Z3483⟩,⟨(R u71 Z714 71),(R u114 Z1731 114),(R u114 Z2583 114),Z3710⟩,⟨(R u6 Z1065 6),(R u7 Z1967 7),(R (R Z2855 u115 115) u117 117),Z3874⟩,⟨(R Z1292 u58 58),Z2261,(R Z3261 u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4032,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u96 (R u91 Z1402 91) 96),Z2306,(R u96 Z3309 96)⟩,⟨⟨Z466,(R Z4154 u115 115),Z466,Z466⟩,(R u96 (R u91 Z1567 91) 96),Z2418,Z3550⟩,⟨Z847,Z1836,Z2703,Z3759⟩,⟨(R u7 Z1116 7),Z2014,Z2908,Z3907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4055,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1439,Z2340,Z3337⟩,⟨Z610,(R u96 Z1623 96),(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨Z951,(R Z1877 u5 5),(R Z2779 u50 50),Z3816⟩,⟨(R u71 Z1155 71),Z2054,(R (R Z3100 u122 122) u123 123),Z3931⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4089,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1487,Z2362,Z3433⟩,⟨(R u6 Z651 6),(R u1 Z1653 1),Z2482,Z3665⟩,⟨Z1004,(R u70 Z1940 70),Z2814,Z3841⟩,⟨Z1212,Z2156,(R Z3210 u122 122),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4121,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1519 96),Z2382,Z3498⟩,⟨(R u71 Z727 71),Z1747,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3716⟩,⟨(R u6 Z1073 6),(R u7 Z1974 7),Z2863,Z3878⟩,⟨Z1307,(R (R Z2272 u76 76) u107 107),Z3293,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4039,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨⟨(R u12 (R u11 Z529 11) 12),(R Z4158 u117 117),(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u91 Z1572 91),(R Z2430 u107 107),Z3568⟩,⟨(R u114 Z884 114),Z1849,(R (R Z2722 u49 49) u61 61),Z3763⟩,⟨(R u7 Z1124 7),Z2022,(R u57 Z2928 57),Z3915⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4060,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1451 u61 61),Z2345,Z3373⟩,⟨Z622,(R u96 Z1627 96),Z2464,Z3632⟩,⟨Z972,(R u6 Z1909 6),Z2793,Z3825⟩,⟨Z1170,(R u57 Z2070 57),Z3158,Z3935⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4107 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1499,Z2367,Z3439⟩,⟨(R u70 Z667 70),Z1694,Z2486,Z3680⟩,⟨Z1019,(R u70 Z1947 70),Z2819,Z3860⟩,⟨Z1269,(R (R Z2167 u105 105) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3976⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4135 u117 117),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1525,(R u43 Z2387 43),Z3508⟩,⟨(R u12 Z752 12),Z1752,(R (R Z2620 u49 49) u59 59),Z3722⟩,⟨(R u70 Z1086 70),Z1979,(R (R Z2884 u52 52) u64 64),Z3882⟩,⟨(R (R Z1320 u89 89) u122 122),Z2277,(R u96 Z3297 96),(R Z4003 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),Z2287,Z3302⟩,⟨⟨(R u12 Z433 12),(R Z4141 u115 115),(R u12 Z433 12),(R u12 Z433 12)⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),Z2396,Z3517⟩,⟨(R u1 Z795 1),Z1799,(R u114 Z2688 114),Z3742⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),Z2890,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 Z1419 96),Z2332,Z3323⟩,⟨⟨(R u12 Z538 12),Z4163,(R u12 Z538 12),(R u12 Z538 12)⟩,(R u91 Z1579 91),Z2437,Z3593⟩,⟨Z902,Z1858,Z2757,Z3791⟩,⟨(R u71 Z1139 71),Z2034,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3922⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4081,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1476 u89 89) u125 125),Z2354,Z3382⟩,⟨(R u6 Z635 6),(R u96 Z1636 96),Z2469,Z3652⟩,⟨Z978,(R u6 Z1920 6),Z2806,Z3830⟩,⟨Z1193,Z2117,Z3198,Z3946⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4112,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1510 96),Z2374,Z3470⟩,⟨(R u70 Z676 70),(R Z1717 u50 50),(R u114 (R u113 Z2573 113) 114),Z3696⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z1958,Z2829,Z3866⟩,⟨Z1286,(R u43 (R u11 Z2188 11) 43),(R (R Z3258 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1390,(R Z2299 u61 61),(R u96 Z3306 96)⟩,⟨⟨Z453,Z4145,Z453,Z453⟩,(R u96 Z1564 96),Z2411,Z3524⟩,⟨(R u1 Z809 1),(R (R Z1823 u44 44) u52 52),Z2692,Z3756⟩,⟨Z1105,(R u71 Z2003 71),Z2904,Z3902⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4051,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1433,Z2336,Z3331⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z4167,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u96 Z1618 96),(R Z2457 u44 44),Z3608⟩,⟨(R (R Z924 u3 3) u27 27),Z1869,Z2768,Z3806⟩,⟨(R u71 Z1148 71),Z2048,Z3095,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4086,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1480 u89 89) u125 125),Z2359,Z3388⟩,⟨(R u6 Z647 6),(R u1 Z1644 1),Z2474,Z3658⟩,⟨Z1000,(R u6 Z1925 6),Z2811,Z3837⟩,⟨(R u96 Z1200 96),(R (R Z2140 u44 44) u58 58),(R (R Z3207 u122 122) u125 125),Z3958⟩⟩,⟨⟨⟨Z315,(R Z4118 u117 117),Z315,Z315⟩,Z1516,Z2379,Z3488⟩,⟨(R u71 Z720 71),(R u114 Z1733 114),(R u114 Z2586 114),Z3712⟩,⟨(R u6 Z1067 6),(R u7 Z1968 7),(R (R Z2858 u115 115) u117 117),Z3875⟩,⟨(R Z1293 u58 58),Z2263,(R (R Z3263 u123 123) u125 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4034,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u91 Z1403 91),(R (R Z2323 u105 105) u125 125),(R u96 Z3310 96)⟩,⟨⟨(R Z468 u76 76),(R Z4155 u115 115),(R Z468 u76 76),(R Z468 u76 76)⟩,(R u96 Z1569 96),Z2422,Z3563⟩,⟨Z856,Z1846,Z2704,Z3760⟩,⟨(R u7 Z1118 7),Z2016,Z2909,Z3908⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4057 u115 115),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1440,Z2341,Z3339⟩,⟨Z612,(R u96 Z1624 96),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨Z952,Z1880,(R u114 Z2790 114),Z3817⟩,⟨(R u71 Z1156 71),Z2059,(R (R Z3101 u122 122) u123 123),Z3932⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4102,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1488,Z2363,Z3434⟩,⟨(R u6 Z653 6),(R u1 Z1655 1),Z2483,Z3666⟩,⟨Z1009,(R u70 Z1941 70),Z2815,Z3854⟩,⟨(R u57 Z1223 57),Z2161,Z3211,(R Z3970 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4122,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1520 96),(R u43 Z2383 43),Z3500⟩,⟨(R u71 Z732 71),(R u43 Z1748 43),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3718⟩,⟨(R u6 Z1074 6),(R u7 Z1976 7),(R (R Z2880 u52 52) u64 64),Z3879⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2273 u76 76) u107 107),(R u96 Z3294 96),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4040,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u91 Z1410 91),(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨⟨(R u12 (R u11 Z530 11) 12),(R Z4159 u117 117),(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R u91 Z1573 91),(R Z2431 u107 107),Z3569⟩,⟨(R u114 Z886 114),Z1850,(R (R Z2726 u49 49) u61 61),Z3784⟩,⟨(R u7 Z1126 7),Z2023,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4061,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1452 u61 61),Z2346,Z3375⟩,⟨Z625,(R u96 Z1628 96),Z2465,Z3633⟩,⟨(R Z973 u52 52),(R u6 Z1912 6),Z2794,Z3826⟩,⟨Z1176,(R u57 Z2072 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3936⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4108 u117 117),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1500,Z2368,Z3441⟩,⟨(R u70 Z668 70),Z1695,Z2487,Z3684⟩,⟨Z1022,(R u70 Z1949 70),Z2820,Z3861⟩,⟨Z1270,(R (R Z2168 u105 105) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3978⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4136,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1526,(R u43 Z2388 43),Z3509⟩,⟨(R (R Z763 u15 15) u32 32),(R u43 Z1754 43),(R u114 Z2684 114),Z3733⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),(R (R Z2885 u52 52) u64 64),Z3883⟩,⟨(R u91 (R (R Z1369 u75 75) u89 89) 91),Z2278,Z3298,(R Z4004 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4009,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R u91 (R (R Z1374 u75 75) u89 89) 91) u123 123),Z2289,(R u96 Z3303 96)⟩,⟨⟨(R u12 Z434 12),(R Z4142 u117 117),(R u12 Z434 12),(R u12 Z434 12)⟩,(R u96 (R u91 Z1561 91) 96),(R u43 Z2399 43),Z3519⟩,⟨(R u1 Z798 1),(R (R Z1820 u44 44) u52 52),(R u114 Z2689 114),Z3743⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),Z2892,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4046,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1428,Z2333,Z3324⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z4164,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R u96 Z1615 96),Z2439,Z3595⟩,⟨Z905,Z1860,Z2761,Z3801⟩,⟨(R u71 Z1142 71),Z2035,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3923⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4082,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1477 u89 89) u125 125),Z2356,Z3384⟩,⟨(R u6 Z638 6),(R u96 Z1637 96),Z2470,Z3653⟩,⟨Z980,(R u6 Z1921 6),Z2807,Z3831⟩,⟨(R u96 Z1194 96),Z2122,Z3200,Z3948⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4114,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1511 96),Z2376,Z3472⟩,⟨(R u70 Z677 70),(R Z1718 u50 50),(R u114 (R u113 Z2577 113) 114),Z3707⟩,⟨Z1057,(R u7 Z1962 7),Z2840,Z3868⟩,⟨Z1290,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3259 u123 123) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4013,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u12 Z1391 12),(R Z2300 u61 61),Z3307⟩,⟨⟨Z454,Z4146,Z454,Z454⟩,(R u96 (R u91 Z1565 91) 96),Z2412,Z3545⟩,⟨(R Z814 u49 49),(R (R Z1824 u44 44) u52 52),Z2693,Z3757⟩,⟨Z1110,(R u71 Z2004 71),Z2906,Z3905⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4052,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1434,Z2337,Z3333⟩,⟨(R (R (R Z602 u5 5) u9 9) u15 15),(R u96 Z1621 96),(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨(R u91 Z929 91),(R Z1874 u5 5),(R Z2775 u50 50),Z3810⟩,⟨(R u71 Z1152 71),Z2049,Z3097,(R Z3929 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4087,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1481,Z2360,Z3390⟩,⟨(R u6 Z648 6),(R u1 Z1647 1),Z2475,Z3661⟩,⟨Z1002,Z1926,Z2812,Z3839⟩,⟨(R u96 Z1204 96),(R (R Z2141 u44 44) u58 58),(R Z3208 u125 125),Z3962⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4119,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1517,Z2380,Z3491⟩,⟨(R u71 Z721 71),(R u114 Z1736 114),(R (R u114 Z2593 114) u122 122),Z3713⟩,⟨(R u6 Z1069 6),(R u7 Z1971 7),Z2859,Z3876⟩,⟨(R Z1294 u58 58),Z2266,Z3291,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4036,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u91 Z1405 91),(R (R Z2325 u105 105) u125 125),Z3311⟩,⟨⟨(R Z469 u76 76),(R Z4156 u115 115),(R Z469 u76 76),(R Z469 u76 76)⟩,(R u96 Z1570 96),Z2424,Z3564⟩,⟨(R Z868 u50 50),Z1847,Z2710,Z3761⟩,⟨(R u7 Z1120 7),Z2017,Z2910,Z3911⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4058 u117 117),(R u6 Z259 6),(R u6 Z259 6)⟩,Z1445,Z2342,Z3341⟩,⟨Z613,(R u96 Z1625 96),Z2462,Z3625⟩,⟨Z954,(R (R (R Z1901 u69 69) u97 97) u117 117),(R u114 Z2791 114),Z3823⟩,⟨Z1158,Z2061,(R (R Z3102 u122 122) u123 123),Z3933⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z4104,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,Z1490,Z2365,Z3436⟩,⟨(R u70 Z661 70),(R Z1661 u49 49),Z2484,Z3670⟩,⟨Z1013,(R u70 Z1944 70),Z2817,Z3858⟩,⟨(R u57 Z1225 57),(R (R Z2164 u105 105) u122 122),Z3231,Z3972⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4132,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1522 96),Z2384,Z3501⟩,⟨(R Z735 u75 75),Z1749,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3719⟩,⟨(R u6 Z1076 6),(R u7 Z1977 7),(R (R Z2881 u52 52) u64 64),Z3880⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2274 u76 76) u107 107),Z3295,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4042 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u96 Z1412 96),Z2329,Z3320⟩,⟨⟨(R u12 (R u11 Z532 11) 12),(R Z4160 u117 117),(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1575,(R Z2433 u107 107),Z3570⟩,⟨(R u114 Z889 114),Z1851,Z2753,Z3786⟩,⟨(R u7 Z1127 7),Z2025,Z3052,Z3917⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4062,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1453 u61 61),Z2348,Z3376⟩,⟨(R Z627 u69 69),(R u96 Z1629 96),Z2466,Z3635⟩,⟨(R Z975 u52 52),(R u6 Z1914 6),(R u114 Z2796 114),Z3827⟩,⟨(R Z1184 u32 32),(R u57 (R u43 Z2076 43) 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3937⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4109,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1502 u32 32),Z2369,Z3443⟩,⟨(R u70 Z670 70),Z1698,(R u114 (R u113 Z2568 113) 114),Z3689⟩,⟨(R Z1025 u5 5),(R u70 Z1950 70),Z2821,Z3862⟩,⟨Z1272,(R Z2169 u122 122),(R (R Z3237 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4137,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1532,Z2390,Z3510⟩,⟨(R u96 Z775 96),(R u43 Z1760 43),(R u114 Z2685 114),Z3735⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),Z2887,Z3884⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2280,(R u96 Z3299 96),(R Z4005 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z4010,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1375,Z2294,Z3304⟩,⟨⟨(R u12 Z437 12),Z4143,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u96 Z1562 96),(R Z2406 u15 15),Z3521⟩,⟨(R u1 Z804 1),(R Z1821 u44 44),Z2690,Z3746⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),Z2895,Z3900⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4047,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1430,Z2334,Z3327⟩,⟨⟨Z580,Z4165,Z580,Z580⟩,(R u96 Z1616 96),Z2450,Z3596⟩,⟨Z911,Z1863,Z2762,Z3803⟩,⟨(R u71 Z1144 71),Z2042,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3924⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4084 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1478 u125 125),Z2357,Z3385⟩,⟨(R u6 Z641 6),(R u96 Z1638 96),Z2472,Z3654⟩,⟨Z981,(R u6 Z1923 6),Z2808,Z3833⟩,⟨Z1196,Z2124,(R (R Z3205 u122 122) u125 125),Z3952⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4115,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1512,Z2377,Z3479⟩,⟨(R u70 Z679 70),Z1730,(R u114 Z2580 114),Z3708⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),Z2841,Z3873⟩,⟨(R Z1291 u58 58),Z2260,(R (R Z3260 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u12 Z1395 12),(R Z2302 u61 61),(R u96 Z3308 96)⟩,⟨⟨Z457,(R (R Z4153 u115 115) u117 117),Z457,Z457⟩,(R u96 (R u91 Z1566 91) 96),Z2416,Z3546⟩,⟨Z845,(R (R Z1825 u44 44) u52 52),(R Z2698 u115 115),Z3758⟩,⟨(R u7 Z1113 7),Z2011,Z2907,Z3906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4054,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1436,Z2339,Z3335⟩,⟨Z607,(R u96 Z1622 96),(R Z2459 u64 64),Z3611⟩,⟨(R (R Z947 u81 81) u115 115),(R Z1875 u5 5),(R Z2776 u50 50),Z3813⟩,⟨(R u71 Z1153 71),Z2051,(R (R Z3099 u122 122) u123 123),(R Z3930 u117 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4088,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1486,Z2361,Z3432⟩,⟨(R u6 Z650 6),(R u1 Z1649 1),Z2476,Z3663⟩,⟨Z1003,(R u70 Z1938 70),Z2813,Z3840⟩,⟨(R u96 Z1207 96),(R (R Z2143 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),Z3964⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4120,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1518 96),Z2381,Z3495⟩,⟨(R u71 Z726 71),Z1746,Z2613,Z3715⟩,⟨(R u6 Z1071 6),(R u7 Z1973 7),Z2862,Z3877⟩,⟨(R Z1295 u58 58),(R (R Z2271 u76 76) u107 107),Z3292,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4037,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u96 (R u91 Z1406 91) 96),(R Z2326 u125 125),Z3317⟩,⟨⟨(R u12 (R u11 Z528 11) 12),(R Z4157 u115 115),(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R u91 Z1571 91),(R Z2429 u107 107),Z3566⟩,⟨(R Z870 u50 50),Z1848,(R (R Z2721 u49 49) u61 61),Z3762⟩,⟨(R u7 Z1122 7),Z2019,Z2911,Z3912⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4059,(R u6 Z260 6),(R u6 Z260 6)⟩,(R Z1450 u61 61),Z2343,Z3372⟩,⟨Z616,(R u96 Z1626 96),Z2463,Z3629⟩,⟨Z956,Z1905,(R u114 Z2792 114),Z3824⟩,⟨Z1163,(R u57 (R u43 Z2067 43) 57),(R Z3104 u122 122),Z3934⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4105,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1491,Z2366,Z3437⟩,⟨(R u70 Z664 70),Z1693,Z2485,Z3675⟩,⟨Z1017,(R u70 Z1946 70),Z2818,Z3859⟩,⟨(R u57 Z1234 57),(R (R Z2166 u105 105) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3974⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4134 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1523 96),Z2385,Z3505⟩,⟨Z739,(R u43 Z1751 43),(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨(R u6 Z1077 6),(R u7 Z1978 7),(R Z2883 u64 64),Z3881⟩,⟨(R (R Z1319 u89 89) u122 122),Z2276,Z3296,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4043 u117 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u96 Z1414 96),Z2330,Z3321⟩,⟨⟨(R u12 (R u11 Z533 11) 12),(R Z4161 u117 117),(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1576,(R Z2434 u107 107),Z3589⟩,⟨(R Z892 u81 81),Z1852,Z2755,Z3787⟩,⟨(R u7 Z1129 7),Z2028,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3918⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4078,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1454 u61 61),Z2351,Z3378⟩,⟨(R Z630 u69 69),(R u96 Z1634 96),Z2467,Z3639⟩,⟨(R Z976 u52 52),(R u6 Z1915 6),(R u114 Z2797 114),Z3828⟩,⟨(R Z1187 u32 32),(R u57 (R u43 Z2078 43) 57),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3938⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4110,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1508 96),Z2371,Z3446⟩,⟨(R u70 Z673 70),Z1704,(R u114 (R u113 Z2570 113) 114),Z3690⟩,⟨(R Z1027 u5 5),(R u70 Z1951 70),Z2823,Z3863⟩,⟨Z1274,(R u43 Z2181 43),Z3245,Z3982⟩⟩,⟨⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z4138,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,Z1534,(R u43 Z2393 43),Z3512⟩,⟨(R u96 Z781 96),(R u43 Z1763 43),(R u114 Z2686 114),Z3737⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z2888,Z3885⟩,⟨(R (R u91 (R (R Z1371 u75 75) u89 89) 91) u123 123),Z2281,(R u96 Z3300 96),(R Z4006 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460606 ok2460606)
