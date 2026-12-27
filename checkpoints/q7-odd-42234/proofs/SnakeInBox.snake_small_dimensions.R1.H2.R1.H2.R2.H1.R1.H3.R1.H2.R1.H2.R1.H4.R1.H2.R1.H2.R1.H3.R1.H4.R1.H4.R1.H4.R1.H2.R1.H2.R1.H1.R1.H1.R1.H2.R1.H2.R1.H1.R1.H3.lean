import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244315) (lf 548869) (lf 548869)) (lf 12550791339) (lf 7121298999747529801888) (lf 1062977070778040484)) (node (node (lf 46731190542357) (lf 3342715) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 119859250970779) (lf 17046839422) (lf 119859250970779) (lf 119859250970779)) (lf 3825541145) (lf 1745107) (lf 140203773452495)) (node (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 120410617757850) (lf 140754468831420))) (node (node (node (lf 92369178460297) (lf 3211569) (lf 92369178460297) (lf 92369178460297)) (lf 12684992683) (lf 46734412161093) (lf 135805324288167)) (node (node (lf 30238650343447) (lf 16107044869) (lf 30238650343447) (lf 30238650343447)) (lf 270246767524872212) (lf 6241787981) (lf 130307900350637)) (node (node (lf 846764701413228692) (lf 100066832859176) (lf 846764701413228692) (lf 846764701413228692)) (lf 1531963) (lf 14564352199) (lf 62129655382064)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 1826911) (lf 1153061708850118878))) (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 1630279) (lf 128108608430249)) (node (node (lf 3246879172297385738248) (lf 16107044871) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 34088551759894) (lf 7449747535) (lf 1957999)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 1108007568620961942) (lf 1859763)) (node (node (lf 15503646887) (lf 128658296356966) (lf 15503646887) (lf 15503646887)) (lf 140200686117023) (lf 6376103969) (lf 3195139))) (node (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (lf 35737416605737) (lf 396360752573235268) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 13422960712) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 8781650092566125297862) (lf 110621361578709332567638062)) (node (node (lf 725166411895472272) (lf 131953610063926) (lf 725166411895472272) (lf 725166411895472272)) (lf 95509714816837451367415836) (lf 119311307448473) (lf 876635)) (node (lf 128104447385737) (lf 292768064666533936) (lf 1876069) (lf 3326221)))) (node (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (lf 1053944579064430763) (lf 9445602264933327044768) (lf 1062977070777794724)) (node (node (lf 83418980732527781374738436) (lf 10200743941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282405043) (lf 1663051) (lf 68727060930605)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 51132995510293) (lf 8855513644349823500462)) (node (node (lf 10773348923201055662084) (lf 138551351017536) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 9298023808194401632412) (lf 8389369947) (lf 8523604031))) (node (node (node (lf 368657) (lf 3326257) (lf 368657) (lf 368657)) (lf 15906250925) (lf 97926090784102505085681668) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 10200743943) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 7315628109) (lf 132507057823949)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 16577667271) (lf 141303419314385)) (node (node (lf 56628540203047) (lf 139652204838996) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 8523604047) (lf 9445881518900173848766))) (node (node (node (lf 647185) (lf 3260743) (lf 647185) (lf 647185)) (lf 16040468655) (lf 12027628456416746422278) (lf 132506789159081)) (node (node (lf 84122774184073) (lf 10201735192) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841239) (lf 7449862223) (lf 62129856929839)) (node (node (lf 1318945) (lf 128654940913716) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 729173) (lf 2089207)) (node (node (lf 26940786663461) (lf 131957099724906) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 6241787937) (lf 3318163))) (node (node (node (lf 1319057) (lf 3342701) (lf 1319057) (lf 1319057)) (lf 91880723694654925561987088) (lf 119310502125765) (lf 1071986469458690218)) (node (node (lf 7969822190145161560200) (lf 14630920282) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543159) (lf 7583965263) (lf 132507192090831)) (node (node (lf 1368229) (lf 109963645616186) (lf 1368229) (lf 1368229)) (lf 139101174472891) (lf 6241869899) (lf 2072701)) (node (lf 8560118005452542083208) (lf 292766964886405152) (lf 6778552356) (lf 3260687)))) (node (node (node (node (lf 319495) (lf 3211559) (lf 319495) (lf 319495)) (lf 3288703013) (lf 5033746499) (lf 7382818854)) (node (node (lf 117110136316053) (lf 12482723845) (lf 117110136316053) (lf 117110136316053)) (lf 1499315) (lf 129206509478091) (lf 110016824881924623630434348)) (node (node (lf 6241624093) (lf 119856968712216) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 414379549934518292) (lf 62129856946257)) (node (node (lf 12148121765) (lf 125357748158536) (lf 12148121765) (lf 12148121765)) (lf 35738356244535) (lf 6241820749) (lf 141304358953183))) (node (node (node (lf 630813) (lf 3277119) (lf 630813) (lf 630813)) (lf 8707709976289488486564) (lf 125907840344261) (lf 9076843046387410583718)) (node (node (lf 100066162573463) (lf 12482723847) (lf 100066162573463) (lf 100066162573463)) (lf 846776247694688404) (lf 15906480331) (lf 139104127590605)) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 14161600663) (lf 8892402629997261095088)) (node (node (lf 11745435815) (lf 131956025983066) (lf 11745435815) (lf 11745435815)) (lf 106115691405495) (lf 17114587355) (lf 141304358904001))) (node (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 15503794375) (lf 1080992019110232232)) (node (node (lf 119307817394327) (lf 12080783412) (lf 119307817394327) (lf 119307817394327)) (lf 9076653869361651925158) (lf 14966989007) (lf 69826572574799)) (node (node (lf 4362346527) (lf 102266795671606) (lf 4362346527) (lf 4362346527)) (lf 35738221977629) (lf 5973385241) (lf 2023607)) (node (node (lf 252227970163589156) (lf 139654083887216) (lf 252227970163589156) (lf 252227970163589156)) (lf 7084410014100092207262) (lf 51682952740896) (lf 3211529))) (node (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 119310502125705) (lf 1941613)) (node (node (lf 10404368998033204142098) (lf 15436226662) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 7583965257) (lf 132507192058031)) (node (node (lf 1400999) (lf 126456320278586) (lf 1400999) (lf 1400999)) (lf 139100906021037) (lf 122610245066955) (lf 68726792364093)) (node (lf 1342104577880981547) (lf 141300197744825) (lf 128108474425509) (lf 3195157)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 55530236715075) (lf 135805726957799)) (node (node (lf 116560313385109) (lf 14630469637) (lf 116560313385109) (lf 116560313385109)) (lf 33538661720085) (lf 128656686547147) (lf 132507057873101)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 864792845495992472) (lf 118761551708308) (lf 62129789829200)) (node (node (lf 125905692598437) (lf 138551887888456) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211759) (lf 8389369885) (lf 141304358756543))) (node (node (node (lf 1417361) (lf 3178821) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 125358017413317) (lf 128108608659657)) (node (node (lf 18143619751945) (lf 14630469639) (lf 18143619751945) (lf 18143619751945)) (lf 34088619008038) (lf 1062963875027697860) (lf 8855504637150434525356)) (node (node (lf 14966595743) (lf 100067638165556) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 1108007568621060294) (lf 2023651)) (node (node (lf 127005338443943) (lf 128658162139236) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372719) (lf 17114587343) (lf 141304291786944))) (node (node (node (lf 1695919) (lf 3277149) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 44535120453701) (lf 495455339819909162)) (node (node (lf 119307280490633) (lf 12483436602) (lf 119307280490633) (lf 119307280490633)) (lf 9076653868811560468630) (lf 16040714443) (lf 61030076833839)) (node (node (lf 4362346521) (lf 119858981978166) (lf 4362346521) (lf 4362346521)) (lf 68723570810925) (lf 5973286937) (lf 1024059)) (node (lf 101716705222823) (lf 35738356260913) (lf 1876195) (lf 3195149))) (node (node (node (lf 46730922074131) (lf 3195259) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 128106595131529) (lf 62129722712109)) (node (node (lf 120409073901723) (lf 16107315312) (lf 120409073901723) (lf 120409073901723)) (lf 3825639449) (lf 132505178595529) (lf 131407411994831)) (node (node (lf 1859755) (lf 139650460008506) (lf 1859755) (lf 1859755)) (lf 139101174472885) (lf 122060489244874) (lf 140754468831420)) (node (lf 129204361732267) (lf 141300197728433) (lf 130307766132901) (lf 3227927))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3277083) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 15772016811) (lf 9445602264933595545776) (lf 8707908163813707907236)) (node (node (lf 46732801155093) (lf 57349) (lf 46732801155093) (lf 46732801155093)) (lf 8855234388183685070992) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 14698586323) (lf 140203773452463)) (node (node (lf 55528894308389) (lf 126456722931776) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 999919527894007962) (lf 2089087))) (node (node (node (lf 109961364504713) (lf 3244337) (lf 109961364504713) (lf 109961364504713)) (lf 15906218155) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 30238650327059) (lf 16912449541) (lf 30238650327059) (lf 30238650327059)) (lf 103915996995749) (lf 7315529805) (lf 139104127639757)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 14967054535) (lf 132507192107241)) (node (node (lf 30239724216359) (lf 128657088397396) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148527) (lf 6376087631) (lf 1153061708850118846))) (node (node (node (lf 112161730035856) (lf 3162439) (lf 112161730035856) (lf 112161730035856)) (lf 11879702699) (lf 56629748359235) (lf 132506789388489)) (node (node (lf 3246879176145877778440) (lf 16912449543) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015777091751) (lf 6375989323) (lf 62129856929895)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 1108007568218308758) (lf 1728691)) (node (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 6376005665) (lf 3219847))) (node (node (node (lf 401425) (lf 3178861) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 396356904081195016) (lf 131407411962059)) (node (node (lf 7969822190145161576596) (lf 14227767313) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655861) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 864779649745649808) (lf 138550679928886) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187765) (lf 119311240331416) (lf 876603)) (node (lf 6789194545579406164104) (lf 292768064666533920) (lf 59930162274341) (lf 3162383)))) (node (node (node (node (lf 565253) (lf 3227941) (lf 565253) (lf 565253)) (lf 1417261) (lf 9445602263833815416992) (lf 1892455)) (node (node (lf 83418980840616371454885892) (lf 11274616837) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550840499) (lf 12175256455500821782594) (lf 68726792429645)) (node (node (lf 6241394717) (lf 105563317338136) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 50583441154116) (lf 9372026984762365821102)) (node (node (lf 11611218085) (lf 139650862661696) (lf 11611218085) (lf 11611218085)) (lf 9298010295745849426076) (lf 6241869853) (lf 69826438225983))) (node (node (node (lf 630801) (lf 3277117) (lf 630801) (lf 630801)) (lf 12684992677) (lf 97926681079912863791333380) (lf 9076870068535266394310)) (node (node (lf 10671562903) (lf 11274616839) (lf 10671562903) (lf 10671562903)) (lf 846777897163571364) (lf 3984911095072614334532) (lf 132507057823917)) (node (node (lf 6375612447) (lf 119858042454056) (lf 6375612447) (lf 6375612447)) (lf 103916399648939) (lf 14564253847) (lf 141303419314353)) (node (node (lf 10846928735012546469894) (lf 125358956118106) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 69823216672799) (lf 8523603999) (lf 1148553160883421374))) (node (node (node (lf 647199) (lf 3342663) (lf 647199) (lf 647199)) (lf 11745452199) (lf 12027736546106338197510) (lf 1080992019110461640)) (node (node (lf 101715094462613) (lf 11274616849) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 4058707078566841499718) (lf 69826572574823)) (node (node (lf 2214846493) (lf 131953475846196) (lf 2214846493) (lf 2214846493)) (lf 33539064504349) (lf 5973385241) (lf 17114783927)) (node (node (lf 22542605918217) (lf 138554169589866) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866527) (lf 51683221241936) (lf 3326211))) (node (node (node (lf 1450129) (lf 3211631) (lf 1450129) (lf 1450129)) (lf 91882494582086001678942224) (lf 128106595147973) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 15301640209) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 5436448841) (lf 132507192090799)) (node (node (lf 1400997) (lf 116560715481146) (lf 1400997) (lf 1400997)) (lf 103916399665325) (lf 6241869851) (lf 8389501021)) (node (lf 8560118009301034123400) (lf 106115691421881) (lf 59380406452260) (lf 3293455)))) (node (node (node (node (lf 581639) (lf 3227943) (lf 581639) (lf 581639)) (lf 4094042157) (lf 40686628405315) (lf 60480052314150)) (node (node (lf 117110136348821) (lf 12885426181) (lf 117110136348821) (lf 117110136348821)) (lf 1532083) (lf 129207314784459) (lf 110016824868412175078228012)) (node (node (lf 3394471143134332141588) (lf 125354526933016) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101716973658265) (lf 119311307415701) (lf 62129856946225)) (node (node (lf 15369347237) (lf 126457259802696) (lf 15369347237) (lf 15369347237)) (lf 35738356244527) (lf 8389369941) (lf 141304358953151))) (node (node (node (lf 630829) (lf 3309887) (lf 630829) (lf 630829)) (lf 1433647) (lf 125908377215173) (lf 9076870068535266164902)) (node (node (lf 1253401) (lf 12885426183) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 14027432133) (lf 139104127590573)) (node (node (lf 3468267126628559306774) (lf 131952670539816) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015911211163) (lf 14966907031) (lf 9445818464107209818288)) (node (node (lf 12282306727) (lf 138553095848026) (lf 12282306727) (lf 12282306727)) (lf 106115691405487) (lf 14967070879) (lf 141304224686273))) (node (node (node (lf 1695889) (lf 3211601) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 15503843527) (lf 1080992018976014504)) (node (node (lf 119307280507017) (lf 12214255633) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651925142) (lf 16040730831) (lf 69826572574767)) (node (node (lf 35736342732825) (lf 105565330604086) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 729161) (lf 1040509)) (node (node (lf 252224121671548936) (lf 139654889193596) (lf 252224121671548936) (lf 252224121671548936)) (lf 9371810785588483047582) (lf 50583441113120) (lf 3227913))) (node (node (node (lf 14295127719955) (lf 3252619) (lf 14295127719955) (lf 14295127719955)) (lf 106114751783081) (lf 128106595147913) (lf 62129722712165)) (node (node (lf 102815008792731) (lf 15704342545) (lf 102815008792731) (lf 102815008792731)) (lf 4362543157) (lf 101553901283135817486237712) (lf 140203907735759)) (node (node (lf 1466535) (lf 128655343566906) (lf 1466535) (lf 1466535)) (lf 139100906021021) (lf 122610245066907) (lf 68726725247036)) (node (lf 1342130966160048171) (lf 106115691323553) (lf 130307497681093) (lf 3227925)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3244331) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315365933) (lf 46734412128323) (lf 131407277777095)) (node (node (lf 116560313417877) (lf 15301640197) (lf 116560313417877) (lf 116560313417877)) (lf 32989107363876) (lf 1679437) (lf 132507057873069)) (node (node (lf 10805813397) (lf 138548666662936) (lf 10805813397) (lf 10805813397)) (lf 833265998702641304) (lf 972894631594852500) (lf 62129789829168)) (node (node (lf 125906229469349) (lf 139651399532616) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 68725718556749) (lf 140204310388959))) (node (node (node (lf 1679505) (lf 3195205) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 125358554284229) (lf 128108608659625)) (node (node (lf 31338296188937) (lf 15301640199) (lf 31338296188937) (lf 31338296188937)) (lf 34088619008022) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 999917878626533526) (lf 2023635)) (node (node (lf 127005875314855) (lf 131956697071716) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 17114587295) (lf 141304157569216))) (node (node (node (lf 113261375897744) (lf 3342685) (lf 113261375897744) (lf 113261375897744)) (lf 35737416622121) (lf 40136939708425) (lf 131407546245323)) (node (node (lf 119309428007061) (lf 12885426193) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 14966972615) (lf 69826438291535)) (node (node (lf 87045020344130017658339344) (lf 125356540198966) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810909) (lf 14564368585) (lf 1040491)) (node (lf 128104984289447) (lf 35738356260897) (lf 15772475619) (lf 3244301))) (node (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 128107668971721) (lf 68726792478821)) (node (node (lf 102265185861787) (lf 16912449553) (lf 102265185861787) (lf 102265185861787)) (lf 35737953443865) (lf 132505178579145) (lf 131407411994799)) (node (node (lf 1017911383730471076) (lf 109964048269376) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 139101174472877) (lf 999919527894007962) (lf 17181941948)) (node (lf 12550774955) (lf 141300197728417) (lf 128108474179749) (lf 3277079))))) (node (node (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 9445602264933595545760) (lf 1044961022799544484)) (node (node (lf 46732801187861) (lf 139269) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497320592) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 1946378261) (lf 98966247473176) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 1794259) (lf 9372026984762366017742)) (node (node (lf 55528894341157) (lf 128655746220096) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 6241869909) (lf 8523735135))) (node (node (node (lf 109962438246537) (lf 3260721) (lf 109962438246537) (lf 109962438246537)) (lf 11879686309) (lf 55531042054213) (lf 131407143526599)) (node (node (lf 10256524826167014998022) (lf 17046683653) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103915996995733) (lf 6241755205) (lf 139104127639725)) (node (node (lf 2214846491) (lf 105564391079976) (lf 2214846491) (lf 2214846491)) (lf 279256166205571098) (lf 16577716441) (lf 141303419363561)) (node (node (lf 56628003282983) (lf 131955623329876) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 8523604059) (lf 1153061708849987774))) (node (node (node (lf 253969) (lf 3211591) (lf 253969) (lf 253969)) (lf 11879702695) (lf 56630151028807) (lf 132506789388457)) (node (node (lf 3246879176145877762056) (lf 17046683655) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015777091735) (lf 6375989319) (lf 69826572574827)) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 1777753) (lf 135255098540210)) (node (node (lf 1035927981531660455) (lf 138553901154406) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 105015911309471) (lf 6241853521) (lf 3227907))) (node (node (node (lf 663569) (lf 3195245) (lf 663569) (lf 663569)) (lf 62126769446957) (lf 396360752573235208) (lf 131407411765419)) (node (node (lf 7969822186296669536392) (lf 14228267092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 5436465229) (lf 132507192090855)) (node (node (lf 864779649745617040) (lf 139650191573046) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115557187757) (lf 1794139) (lf 745531)) (node (lf 8560118009301034123428) (lf 292768064666468384) (lf 7248584772) (lf 3211535)))) (node (node (node (node (lf 73735) (lf 3309861) (lf 73735) (lf 73735)) (lf 3288703019) (lf 4765294659) (lf 61029808136231)) (node (node (lf 99516339658901) (lf 12080021509) (lf 99516339658901) (lf 99516339658901)) (lf 1482931) (lf 12175328513094859710530) (lf 68726792429613)) (node (node (lf 4093878293) (lf 109961363914776) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 50583441154068) (lf 9372026984762097385646)) (node (node (lf 12148088997) (lf 116561655005256) (lf 12148088997) (lf 12148088997)) (lf 9298023808193998979228) (lf 51133398294605) (lf 69826371108926))) (node (node (node (lf 368645) (lf 3309885) (lf 368645) (lf 368645)) (lf 15906218149) (lf 97926681115943859833552900) (lf 9076870068535266394278)) (node (node (lf 12282175639) (lf 12080021511) (lf 12282175639) (lf 12282175639)) (lf 846777897163571348) (lf 14027432139) (lf 139104396091597)) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 14967005383) (lf 9445818464107210014928)) (node (node (lf 10847144907794660253702) (lf 126458467762266) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 96114251527134608856825886) (lf 12913288357382577569822) (lf 141304359002353))) (node (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 13893181639) (lf 1080992019110461608)) (node (node (lf 119307280507029) (lf 11275477032) (lf 119307280507029) (lf 119307280507029)) (lf 135802505322663) (lf 14027448523) (lf 62129856897103)) (node (node (lf 35736342749209) (lf 138550545711156) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 5973385289) (lf 2023655)) (node (node (lf 26940786663433) (lf 139653681234026) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 51683221241888) (lf 3350935))) (node (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (lf 97318524526761) (lf 119311039013063) (lf 1062978719843958954)) (node (node (lf 32437673615379) (lf 15302008932) (lf 32437673615379) (lf 32437673615379)) (lf 3825655833) (lf 62127843418185) (lf 140203907735783)) (node (node (lf 1466533) (lf 119859250413626) (lf 1466533) (lf 1466533)) (lf 103916399665309) (lf 6376087579) (lf 8389500989)) (node (lf 8560118009301034107016) (lf 106115691421873) (lf 130307766132963) (lf 3326223)))) (node (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 1613893) (lf 6912786470)) (node (node (lf 98966516727957) (lf 13422362629) (lf 98966516727957) (lf 98966516727957)) (lf 1482805) (lf 129207314800843) (lf 132507057873125)) (node (node (lf 10805813403) (lf 126454038577176) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 118761551708356) (lf 62129856716849)) (node (node (lf 15369412773) (lf 128656283091016) (lf 15369412773) (lf 15369412773)) (lf 35738356244511) (lf 6241820701) (lf 141304358887647))) (node (node (node (lf 9887797121271134814212) (lf 3326271) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 125908377247941) (lf 9076870067985174806694)) (node (node (lf 18143619768341) (lf 13422362631) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 16577716375) (lf 9445818464106941382832)) (node (node (lf 15503532199) (lf 139652607492186) (lf 15503532199) (lf 15503532199)) (lf 106115691405471) (lf 140202699612367) (lf 141304291885296))) (node (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 126457663258823) (lf 1925227)) (node (node (lf 119309428007063) (lf 12215001142) (lf 119309428007063) (lf 119309428007063)) (lf 9076626847213796245654) (lf 13893198023) (lf 69826438324327)) (node (node (lf 2214830105) (lf 109963377180726) (lf 2214830105) (lf 2214830105)) (lf 68723839311917) (lf 5973286937) (lf 1024107)) (node (lf 252227970163589128) (lf 9371806279240076607646) (lf 15504023779) (lf 3326217))) (node (node (node (lf 1220629) (lf 3162491) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 128107132035269) (lf 68727060930667)) (node (node (lf 120407194837147) (lf 15704662122) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 114912858317001) (lf 140203907735727)) (node (node (lf 1859751) (lf 131953878499386) (lf 1859751) (lf 1859751)) (lf 106115557138605) (lf 122610245001371) (lf 141304224653501)) (node (lf 11745468587) (lf 141300197744817) (lf 125909316706469) (lf 3162391)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686315) (lf 55530505150531) (lf 131407277777063)) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (lf 32989107363860) (lf 5167996997) (lf 139104127639781)) (node (node (lf 12684894365) (lf 139648178307096) (lf 12684894365) (lf 12684894365)) (lf 864792845495894168) (lf 117112082825364) (lf 508967238280806448)) (node (node (lf 125906229502117) (lf 119860995244116) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956087) (lf 68725718556701) (lf 140204310388927))) (node (node (node (lf 1417373) (lf 3227973) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 125358554316997) (lf 132506789404873)) (node (node (lf 3246771085906328846344) (lf 15435874311) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 30790016876566) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 1108007568621060246) (lf 2023603)) (node (node (lf 12282355879) (lf 138553766936676) (lf 12282355879) (lf 12282355879)) (lf 140200686117047) (lf 1144036915530023070) (lf 3162371))) (node (node (node (lf 1187857) (lf 3162463) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 44535120453641) (lf 131407546245291)) (node (node (lf 119309428007049) (lf 12886089792) (lf 119309428007049) (lf 119309428007049)) (lf 35737953558581) (lf 16040714439) (lf 69826438291503)) (node (node (lf 106113677910169) (lf 126456051843126) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 14564368537) (lf 1040475)) (node (lf 128105521160359) (lf 35738356162593) (lf 1892579) (lf 3260685))) (node (node (node (lf 46732801122323) (lf 3277179) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 8560262142083443769540) (lf 59930565189709)) (node (node (lf 119857371906203) (lf 16912621692) (lf 119857371906203) (lf 119857371906203)) (lf 4362543145) (lf 941365585509941392) (lf 140203773485263)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 122060489244826) (lf 140754468831420)) (node (lf 15772000427) (lf 141300197695665) (lf 130307497435301) (lf 3162395))))) (node (node (node (node (node (lf 172037) (lf 3178789) (lf 172037) (lf 172037)) (lf 15772115115) (lf 9445602264933595480224) (lf 1062975421309026468)) (node (node (lf 83417800140907063963435012) (lf 1187845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855301943827363070096) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 2214830101) (lf 100065759117336) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 1744981) (lf 9372026984762366017710)) (node (node (lf 10773132750418941878276) (lf 131954281152576) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 9298023808194401697948) (lf 6241869901) (lf 8523735103))) (node (node (node (lf 237585) (lf 3309873) (lf 237585) (lf 237585)) (lf 12685025453) (lf 55531042086981) (lf 135805726941383)) (node (node (lf 10256632915856606773254) (lf 1187847) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103916265447573) (lf 7315497029) (lf 139104396091621)) (node (node (lf 2214846487) (lf 109962437656616) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 14967054487) (lf 141303419347177)) (node (node (lf 56628540153895) (lf 138552693194836) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 6376087583) (lf 1153061708313116862))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (lf 12819243183) (lf 56630151012419) (lf 128108474212521)) (node (node (lf 88520954929301) (lf 10200743953) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 7449731143) (lf 62129856929871)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 5973385289) (lf 17114783975)) (node (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 6241853473) (lf 3252619))) (node (node (node (lf 1187977) (lf 3309933) (lf 1187977) (lf 1187977)) (lf 62126769446953) (lf 396360752573218824) (lf 1071986469458690250)) (node (node (lf 7969822190145161576584) (lf 14630469649) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 5436465225) (lf 140203907735787)) (node (node (lf 864779649611399312) (lf 105565599039546) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115557187741) (lf 6376104027) (lf 13946306041454304903226)) (node (lf 8560081976655523119240) (lf 292768064398032928) (lf 7248584740) (lf 3244303)))) (node (node (node (node (lf 188423) (lf 3162407) (lf 188423) (lf 188423)) (lf 3020251173) (lf 5033730115) (lf 7382818886)) (node (node (lf 117108525703317) (lf 12214255621) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 120410416455883) (lf 110016382146554406048989228)) (node (node (lf 6241361941) (lf 116558433779736) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 48384216432660) (lf 1974385)) (node (node (lf 15369314469) (lf 119860189937736) (lf 15369314469) (lf 15369314469)) (lf 1564735) (lf 51133398294557) (lf 141304358953199))) (node (node (node (lf 368669) (lf 3244351) (lf 368669) (lf 368669)) (lf 15906349229) (lf 117111747322053) (lf 8781695141208057757862)) (node (node (lf 12282224791) (lf 12214255623) (lf 12282224791) (lf 12282224791)) (lf 828761849185206420) (lf 13758980293) (lf 139104396091565)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 14967005335) (lf 9445818464107210014896)) (node (node (lf 88859811120685952419553286) (lf 128657491050586) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 96114251522628260181950494) (lf 14967070927) (lf 141304359002305))) (node (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 127007486189767) (lf 1049465172316979368)) (node (node (lf 88520954929289) (lf 12080021521) (lf 88520954929289) (lf 88520954929289)) (lf 7010591510958326464662) (lf 14027448519) (lf 62129856897071)) (node (node (lf 2214846489) (lf 139650057355316) (lf 2214846489) (lf 2214846489)) (lf 35738221977645) (lf 48933972287513) (lf 16577781943)) (node (node (lf 26940786647049) (lf 138554572243056) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833759) (lf 51683221176352) (lf 3178761))) (node (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 128107668906183) (lf 1071985919098699946)) (node (node (lf 10404224882845128286226) (lf 15435874321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542185) (lf 7583965261) (lf 132507192058063)) (node (node (lf 1859749) (lf 125356808634426) (lf 1859749) (lf 1859749)) (lf 139100906021045) (lf 423388948615217178) (lf 8389369917)) (node (lf 1400875) (lf 141300197744829) (lf 128108474425541) (lf 3178773)))) (node (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 46734143692867) (lf 60480052314150)) (node (node (lf 116558702772373) (lf 14227767301) (lf 116558702772373) (lf 116558702772373)) (lf 31339638464533) (lf 119860593524939) (lf 139104396091627)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 864792845495992488) (lf 972894631594852500) (lf 62129722499121)) (node (node (lf 99517413531813) (lf 131954818023496) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 8389369933) (lf 141304358887615))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 116561924391109) (lf 132506789404901)) (node (node (lf 18143619768329) (lf 14227767303) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 15906480325) (lf 9298240007368016167084)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 16577519767) (lf 9445818463007429755056)) (node (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117051) (lf 140202699612319) (lf 141304291885248))) (node (node (node (lf 1695903) (lf 3195229) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 1646665) (lf 7449976939)) (node (node (lf 88520954912905) (lf 12482723857) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651826838) (lf 14966972619) (lf 61030076833871)) (node (node (lf 4362346525) (lf 116560447045686) (lf 4362346525) (lf 4362346525)) (lf 68723839311901) (lf 729113) (lf 1024091)) (node (lf 252227970163572744) (lf 1581121) (lf 15772459235) (lf 3178765))) (node (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 128107668906181) (lf 62129722712141)) (node (node (lf 120409073885339) (lf 16107044881) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 132505178595533) (lf 140203773485287)) (node (node (lf 1466539) (lf 138550948364346) (lf 1466539) (lf 1466539)) (lf 106115557138589) (lf 120410684874907) (lf 17181941996)) (node (lf 102816082665643) (lf 141300197728441) (lf 130307766132933) (lf 3211543)))) (node (node (node (node (lf 110512261243017) (lf 3178801) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 55531042021443) (lf 135805324288199)) (node (node (lf 30238247673875) (lf 15704342533) (lf 30238247673875) (lf 30238247673875)) (lf 30789882642452) (lf 5436448837) (lf 130307900350669)) (node (node (lf 12684861589) (lf 98967321215016) (lf 12684861589) (lf 12684861589)) (lf 864792845361676440) (lf 118761551593620) (lf 62129789599792)) (node (node (lf 1026919682631073957) (lf 125358553464916) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956079) (lf 105181121517887267174711324) (lf 140204310257855))) (node (node (node (lf 1679517) (lf 3293509) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 1026937276964864197) (lf 132506789404841)) (node (node (lf 3246879176145877778452) (lf 15704342535) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 279253966913847318) (lf 6376005711) (lf 9298240007367613317292)) (node (node (lf 14966579355) (lf 109963242962996) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 1108004269683425430) (lf 1859795)) (node (node (lf 15503581351) (lf 139653278580836) (lf 15503581351) (lf 15503581351)) (lf 140200686117039) (lf 6376104017) (lf 3187075))) (node (node (node (lf 139273) (lf 3277151) (lf 139273) (lf 139273)) (lf 62126769446959) (lf 44535120437257) (lf 130307900334283)) (node (node (lf 6789122479188201341064) (lf 13422362641) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813353) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 106113677893785) (lf 128655075131446) (lf 106113677893785) (lf 106113677893785)) (lf 95509714830349899919622172) (lf 14564270233) (lf 1040443)) (node (lf 128105521160357) (lf 35738221944865) (lf 1925347) (lf 3293453))) (node (node (node (lf 29139004497941) (lf 3309947) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 7969930299079227113608) (lf 59930565189677)) (node (node (lf 119859250954395) (lf 17046683665) (lf 119859250954395) (lf 119859250954395)) (lf 4362543129) (lf 1080978823360118928) (lf 140203773485231)) (node (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 122060489179290) (lf 16980476092)) (node (lf 129205167038635) (lf 141300197630113) (lf 1062977070778040516) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c1e88b5f11a22d861b7877a96bf0a542ae831896bb1d2c3d183c716892d662a2860f0c22110422c845b088a14042ae88c916b2235418488dd02b2174406185a1013a1d442a14b5996b6030c5ac815911a20c3c46e4b5b914e221c02e809f014227ca5acc8a7110e017415d80c3018204a403b89f28c2701b403580670c921cd40f384810d820684220861296af1b045aac1a10c212d4e179834105352d460be86710bcd2d3e36086c30f461eb447c4b4d8eb623d252fc06d00d61eb452f4b4b8ce62c925a4c5850a152d1e320862a968b1d8c46c4b438fae00d2594c75b0ec62ca44804b418eb62402599c5a10b4a2cca59fc8f5167b1d5447e4b3b83ce233259cc06b00d20b6c1718b3788020ec446a4b35876e101a599c57911d128263df8a0896632cac46a4b2f81061432596c75511e92cae1de840896530edc46c4b2781060a72592c4250bc92a762828a9c909b21dc4264387895e10f21c2c387007a0e12591c7b30d5d29f61be8a7c96431bc40df862c963f0c241684aef88a62bba58ec039007601b435e873696331ddc35886b316312c6e2ea86048d5f1ddc35786ad1633010c1be877a962f0bd458ac01701892c4e29e846d0a852c4609b8141080d2c3e1de87a4961b0de41564b0b889e18aa548c55d15212c2631e862c960f066c14682ae960b0e441f14b0384fe100a580c25303d52bfe44782e314f52bf62a4850e95f706c40f44af983660b5257bc29105a92bd614882d295e715745744af181221462577c6ef0c552bb607380e50236026a575c1a105712ba60488ae78a021462572c5db0c552b8e1de82d29537099c0eb4a8b8fd221b44184a838342185a53bc77b067e0a8252dc5d70e89000604e800105b60be417682ff111a223c449875115422a2c4488a9b14ed000604e855714b6224c57188a515362a0c0048007000a0a7c062888d024e2a2c000888e95c72a0c00480070eba2264282829f15c62232541c749114a29cc3af87530eb6226c44888a3113e1a743f6c3690efd000652d88930166002c0048007000a0a7c28780c5111a225c2808ae3114a1fb444e800115061ec445047ed8fda29cc445889b061e066c57088910eb22acc4514ae38ebe1d6c448889f154b0a2c543c5df0e89296e003800515cd22560cd86450bae1a543004629861e2a92000c5010292221c44e8a831142220c44a80010046222c187827f0c7e10240f583bf0c51000652d8a8703460002541cae515c62a0a573c1590189217643b885c95cb002c0028ad895c7002c002844108a2118c44a4ae185160d8c15547ed834e2a1a3e6c04d0f9a1fb256fc3e70e2a174256ec4f10ba12b6e3a0866895b313c42334ad78b42174256ac36f0efd2b4e1b4877a95a31aa40214acf849e0cd2566c2ed01892b2e2d4878c959310cc2ff4ab18d5a2ac2563c74b077a2a2a562c6cb0c1d2a861d88aa0958706ec3164ac1851e0f1c19b4abf8b722af638087a09577175455cc4510c552ade128805a956b11043074ab386f22a62558c6af00852abe21785148ffb21dc3fe4aad85160cda555c5b900b51ffe43d87fe95530a3c1b48336954f0de43bd4aa584fe1022551c36f066d2a8614782d2953f0aa43034a9d8b5e12542c14a9b910e1d241db83bf0782224402d87590ec616e4451889f0f5e28443d04a998f5e1dea54bc6b300852a5637687a29527002c003850e9523140429f4a8f876e27da546c2890e892a2e144830305a52a2653d888c950f002400281d2950b16cc2a14a8394c22252314c8870c5216e43d4c5bb00b518a6443854308a618a402d83c10f512a06281857c94ff002400382a094fb0dec0214a7b8012001c14f4a7985120c1416a4a778ebe229253ac89b14e7002c00485e894e316c42a14a6f888a183a536c873102522163d787769107114453048478866121a000c885001600140008883009a1f9c3e388470896118a535c69d0ef129a6228863094cf1f9c532c873108d298e1818a5c94c314042ad853e94bf1bb439a4a5b8016001452d4a5d86f2102a52dc463097a119a1a6c34d0535296621285e894af1a1c344803494ab181430084b70d56010a529c6050c0212dc21b4a4b89ba292a528c70309ba016a527c2070cdd2936372866e9497095402d4a4981ee03e40fd82010086123c02d4a478962088c0214a4589621dda521c743065a15f2520c3cb0792016a51fc1fb066928f62ec874494771bcc51cc7ad0f4128de33985e4946b1b0c38c4a3380ea1432518c17d053528be3a483cb0b761eaa516c075053d28ae19b81450af928a61da8336944f069c15c4a258a8a14e2511c07d053928863a38a1f8bb61d1250ec07d0a19281600181851409286e1b989fa94330a4c19d4a178cd219bc11784b100852856128817a942706840be817a94231bfc37e805a8fcb1f94507c035141b1f0c3ec4a0b8d861842504c7bd0005281e0018a05806a1ef4501c8770fad28061e4820113ff0a4c19a49fd896212624fdc6a50d46010a4fcc4950b6a15e24fbc28b06c60cda4fac4510a7127ce0d489f1800601343e0887b0fc927be3f2804c93db121424184b309fd27ae18680e693d3110430a49e7836a18c24f2c0ad0a7d278e0dd863093c3063415749df8122146a4eec091055d276e179895293b3254c17e892093af27544a982f31271275617182e91279) (q (ReplayFast.packedGroup 6 0x11045d14be780ea2f9a5f7c38f0e361b043d14bed851a1d125f5c28d14792a460568a90976b155c5da4be9862e024418e4be7882a146a5f2c1830bcd2f8e3b088f497c3105423f4bdf830617a25eec5df0ccd2f6e0cd81ec97b31d7c46c4bd785221d125eac6710bc9299e533804c97a7176c5e8c2930e892f3e2a58bb4979b020c14f4bcb834e18425e4c54709e2172a5e3c18305352f160348067178702b418580e6965f15445974bbf80d2019c16d82f9177d2f062ed866694bb01ac03482db05d2297446e4bbf91922ef605680e694c701ac0348a6297771d4c47e4bb9851217543a24bb78eb223f25dac1590b992ece13381d49763110423f4baf868223625d6c04f006e03f25d5c03701352ea6036806b0dce1a5c3994ba784ce1c6a5d2c4250a152e8e360860e974319cc2f34b4191ea0b1c3aa8b4111f92e7e0b481ea973b10542874b418bce19c433988f917162d025cdc2a117330cfc3bf4b97838218d25cac1c10c612e4e2c2850c9723056456e4b8f969a24025c6c7ad0ef129c63a48a7097171eb43bb4b898daa183a5c3c5930a192e162128ad896ff13c438c4b7b89e21c825bcc06b00ce06ec0f14b69871e0e9c203836911b12d1636a8610967b1b043084b058c2223c23ebc391057207241f047c9884617923dfc2bd039603023c0c09705610b1e16388cd0306234447a878116f219c433d88fd168a1dfa3c0c8f5167a05f416388cd030606045828781006e025c3df47c78b2a14323dfc8f5058e23340be818303022c143c088e516e2232416d88d10bc21514453888700ba1f1c19f837916d20dbc46e831d00f2020446c8159056a00d41f183e90fae0e540e787bf01861fd405347c7807600e415882890ef61dfc18e87b30d711e0646488cd11a21514283855b11c21f1c18e85450ab6238400b850111ea2dfc3e485130eaa23f45bd8a370bca23e433887b30f012dee211841916f51f2647a87c905612e0e20a851c970319c43bf4b7f86f22cf23e3c01705b62344453888700ba0ad4181828911ba056406280c300ea01bc158833f07c60fa4096825b014e1fd43fc87bf0f8e1fbc3f3808b009a043c27385d296fb069c30a4b7b85b6229c443805d0a3a01d40628b7b02aa281a5bdc2db018a03040ac809f11ba0c0c46a4b0591ea2c1459e4b798abe15744708b75964a2392582c2c7119a060c468817d0a8a2c14464855f0aba2384472842516ea2dde03a850e96eb01a403380df05660274056837906de235446e88d905d62dce1c882ba960b0b1c466818311a205f42a2830116e60cfc1bc836f16d2237446c807502b20abc1448b0511a92dce47a87c905552da619f837916d223725b8c67d16df109c2f24b6d91c22dae212850e96d30c040ac83e9039e03125b3c8a7110e017403c8081140d2d161b78b4496c7056446e47c985162d123e1c33f05550b1e16388f10f9223d42f08b63146e1f0c47c4b638c7e2b5e2f2867311f11f2616388f102fa23d40358067082a178c3e488f915ae23540dd81e703c61904182830d11c22c945b188e482a7054c03f80be96cb0d4414e4b63806e14045adc0950a392b5e2f1841511e2071c45388870e9a2d6c5b182db16ca2384592841909e2239439087190aba2b5c36488c9035a027c00188110f8321ec3e04b6580da019c320845109012b5e10885450bc6229c443805d164a108c27888e50e32157436386c50d92232448082b901420e3c02687e30f7e1f5c01a815515ad2d8e0be806b00ce06d40f14b5b8bc623c40be806b00ce2d8c5ad81ed0c82238459288e50aba2d3c4644b638bc623c40e3817d0a8a229c443806b00ce01740d081e703c6190416d88e1164a108c27888e50e421c642ae8211047223240d6880f0f7e1f5c4038035030e01fc0aa80be95af1b0438a8ad70f551f963f2804c96bf0cfc1a9877f11f92d6e16d82bc969f0bb415e4a03806a280c40747c9858e23c431f88f50bc21f0e5a087bd80da01ac01d80390dda297c35e873088b3085c10883e8858f23d416388f90ce61b0c0e3817d0a8a229c443806b00ce01742f286110c1e1c6438d81a1081a127c22c84bd0422078c5a782db11a2061c1898305100e202440688c911aa1efc3e187c916b61ef43e8883f00060074214807901812d3e453888700d6019c02e86110c1e1c640d0840d093e116425e81e305b62d3c3e187c10fb220ec0018035085201ec14e81110a192d3e453884508910b1e47a82c70eb62d3a5acc15107360f9a5a7c9010f5a2cf2163c8f5058e19c433d877711f92cc6035806905e60b8c59888dc93bb01fc14e46138106143a163c17d0bc201ac03385e5082a184c470842511ca2d3c16d81e30342184416d88f500da01ac034803b00721b0436a873312021af416388d505d20b8c46e8a5d11a10b1e16d874b0f460ef416388dd05e60bfc46889dd11912d3e47a817d082a184c470842511ca15140358067169e078c0d086110c2a1b0436a8459120215743a488c90f461e841c785a1057223541de88dd02b217425a7c8f502fa105430988e1084a239420c85e100da01ac01d803916b21b0436a873312021af45a7855d0e9223243d1838f057223541828309078e234446e88d902b22d761a083e2969f1b5448086d70d822d7446a8b4f071e2d7c18a88c916b60aea5a7c6d512021d245a74b5f80a2) (ReplayFast.packedGroup 6 0x2fc4301c7490f461e9466685b9003e29041398b0087ff0ffc12c827f07f2269430189a90d961c6c338877f19bd180e13f89a507f209cc32388e50e921ebc67d89a70ce219d44d185d719f22a2c3ca85430a7a11a40c7860295171d2467043ff8c8e33ac4a08cbf12ae0b8c1ff8a8b11ca33f466f4ce98eb6268a66fccb713512a2e4878647197e255c675894105c60f5c19088e3116e23943c187b1134a33d467481a1057a0ae40508611075b1b34367804d15160eb21ffc55f003e0394073807507fe0a7c0be81ec9993239466f8cc9199a2fc64d48bf1134a09fc2018d0186d232da5f8c6cb0ea6269c1b4840304b22fc438d4cff998e0cda666c7490f461e9426f85bb148209cc201840906ce0582664ccdf199a33244d48cc5133e1b2c65081a119fe09641fc871b0ce21a043bf89a699ff267c47281e502fa179c34089a719fb0da467a4cc9933e23943d887af134a269c34085e702fa33ec0f281a11992184267dc74904b209cc38d86c119c328bc55587aa999b19244d28ccd13521b2c6704cf791ca33dc3ae805b0b66267267cc743183533de2d7875d133933d61498cee99c326a432489a5133e23943a989a706d20a4c677833504b21c6c3398ce099e31cec29d4ccd85261ebc4d38749199933be19b8cc708013366282853c93db32fc4ab809d19b233ac4a089ed135233bc17182bd034233c46724cf3867e28c2678c647003e063c0f44cef8c8e32fc4ab8ceb12820274678890f05c20af40d08cee99e333ac4a086470abe007c17182bd034207ac0f483ff02fa28b407449ed8c8e23943a489ed0f461e942dd85b9148209cc1298403081207ac1b380cf02c127b665f895719d62504323809d0f621ebc4d382e3057a06844f68cef99d202c409d8ced85260cda674c33f07f233a24f6c9a50e922394055855f003e27b40f587ab04b21b04508871b0cea268a675c19b15c127b62dc853313d9339665b836919ce101266cc99f19b2337c6724ce9853605f40f24ce7826e02c2672c9a9196e0da465f80b10276338c19c4cdf803e337c4d2827f0c922e7e5cf81ec99bf007c4cf8cd91352337c4d38369170233463658cd099c71d6c670c2071345337e4d486cb0d02334266cc74911ca336466ec7a30f4a16ec2d88a11133a336e3b089a299b332fc4ab845707ae1ec43d789a5134e1a042f3817d19ae1b0438d861104b208d40d08ca303c9335e3d789a7145e3352668c5e70e3618440be8cd099ab1d2447287550eae268c4ce8a1119a716c43d54cd184b2333e0d081e2999b1d543ab89a3133a177c665c5050e8933263a486c10f5616c43ab899c998f04d408a8160998b32e44d24cc38eaa268a65fc751197d330638d817d04b2078a65fc309051e32f60d982d0997710c42ff4cb98f6632de3a989a6996b0cf419a8119142d32ce1b1840095a319c439046b78ce219a2355c6ab15a11ad635a80410d6d32c63bf877b0e4e326a657c8e50eae1d643aa899d12d6268c65680f9142132b62be87431957081c19e4ca984d201343f1881e994725f43d789a70f622694360898d11c622dc65189290c82191c4d0899f0d02179c2f2860f0e321c6c20684bd042209a4653c449194b207c421c8771085328e36081a7134218e44cf86810e3607242f34ca18d96184264fc1bb05a132760e082d8993700fc01e86b885af15e41178119148a010a167c2d70e7a0b3a561c74f15852e562ee874f172932660ac80be992f0a3c19a833b078a03f264ac3c51495324e1fb83ef05a1324601f80410705323e15782ab023e025a646c3bb01520b4a645c391057132260c7860098d30f1c6344c878dea0f243d14c858a8e2e92640c5050af9290602d8a411901320e1e78c818b761e9263fc4990afd1f8e43b87e298fb047c5584c7b8dee304263cc7ab0f4231de1db87ba98eb05fc639c34f053531c60c681e298df1ebc16d8a5d16562352636c67118d7099c3904c69851e0b62633c6f70f4127d62ad89f498cb0e3c60a4c6385c60aea630c1770cd1317e2ef8bd698bb0ba415d4c5b813a150a62cc0ad11a9315e3ad8c1c98430e9c610839112021ebc46e4c55809e00dc07d4c538e2a0f9a628c42508c1313e3b188f4989b0a3c3a24c4b91fa31263a48bfa988f17745e84c458d8623d24fac74d13e9310e0c1829e984f1eb43768c2696d301ac0348b68988301b403586710cf61cc437288f4980306d43164bbf98022efc46a4bdb861e2f6a423c06d00ce211a61fc4f108c130f616d80e9119130ee3a485389873014c01d816b092e19b261bc5010a7130d62ea819b0c761812619c7490f4130c60ca86069833306447a4c2f8c7617fa52ec2db166229744684c2d8fce0132615c6370bfd298e17f82ed05f2237446a8a6311a130a603a809d01bd309e3a387a0984b1a9c5c64c238f5e2c3a610c06b00d20e3c1c8840911b9307e27885d293eb14044fa4c1d8bbe23d2596c5df1659306e103833498330b1c5d04c17882a142a60ac09d0575304e34085e49823081c3344c0f82fa179a606c2070cd9302e1c782ba98131d6446c4c0791ea1b9c3994c058dce2cb2601c38f067e1002600c06900ce0b6c17182ed11a223245ffc55d012203a25fec8fd17f71d4c4804b2b80d601a43d78b2a97f31b0c3074bf7871e0ae25fac5df149d2fce27885530b952fc633887789747))) (q (ReplayFast.packedGroup 6 0x3cc1db89a91972328a656c49509c1328e4d080f30762255c1db89a911ca0ecc1da805b09760e3c1eb81c711c622dc4d28ca3131a1b2c278871f0e3232843c68215035216ac6544ca3934203cc1db89a9134a1b2c1d888e507660ed402d838f0f1a328c3ae85a1133a14142af844d194f02c42a14ca38f1a1d742d0899d089a141429c4ae581e60edc5724bf199d226a2580c01f01d12bbe3a68aee95731d3455c4adb8cc21602567c74d0e892aae1498c1a94af1d1c3d14a498d3a1dfa520c13f066d284634c869b0085204e338871a83bb07fc19a40f383ba03cc3f1cad3134d1f664fd877c81e71d4c07943fd8fc60132079c0f3131a26a44098315061e250465f895705b607741fe88e5038e1f644d287490f4a321c2dc8a408fb3243c1eb88e3112e13c438c871f0ce2085468b8269104221ec3ec8d090fce295a409c1dd11ca204c4d2827f081233343a4815d0f4a321c555481381e626340ee881306d22842409c403080a096413f8149134a154c278871f0ba21b042d087a683bb0774651442d88ca119c206842c8483090411f82b883bb2b6c079898d159e0c544878cbf12ae0fdc0ee47e780fe0d6c14e41dd8f06156438787b509e2329c27882db11c622dc36086d30d961b4436289a113461d3467c85db1492053c02687e710e6204c0ee862d0c56068422082bd016e11920eec9a105b6071c45b81dd0c6a110423280b7035a0af256dcbf113512b3e079898d159e26a458089a706d213c456d8ca797021c6256dc36915b5316e5c0872095b71b2c4d086c51346176c36080f3131a154c2788cf91492052420082590e4219c41038ada949323942e885a10b4a26742bc8cad14920a4c65a4b01959e2b963a989a88fbf00d443087de959f1ebc508c9a7197e255c079898d0aa613c40e388e3112e23943a48acf0f561b0438c871f0cea1a04344868704b2268c4cf8a1119d625041718ae5067e0a6c14e8189101a21843ef80350b32041c2e94ae599f210040ae81370ac614f2567c5a10b622fcc545c58913391abe15b80be87ff06840ecc09d057903ce1ff82db197e255c18a80f3151626a468086af1342190422889e70e9a2b3c0ec8d18959f1d344728407159e331c3a083390c5618c412781a119c91af662d82bc8d5f03cc35e89a5151626a447286af196d1af635e81c7197e255c22b83ff061e25040798a8b135234041eb8a8b13522394653899f163232da35ec3ff062a03cc54589a911ca1b0458089a108a219043a686330c562b940ec87410bb617544d287350e5e12d4567836906ca1af2580c6c10daa1b2c4d189a504fe19243978697196d1f063e08002959f33fc203483f90c220fa545c8e50e9233721fec6c10e921e8a079c3ff07ee03cc39e8749066a338c4d440f387fe32fc4ab83fd07ee0b6c567899f0c8e03cc58089a1151626a44cf875d133a1414674829314b52a2e3d78a8b134d2c0632384510baa279c31881a103723322545c61103422c045454abb89d21c7a545c8e51516095c1028cc281e72aec3a68749134226a436580f313492aee3608cc513522b944d280f315762682079c6c111ca1b544d185d70d2a19a40ff8731040a13ec27c804300b603cc6764cc58d82335a567cacf07fe32fc4ab830f12820fdc22b81c70e9a1d244d089a91a3633144d483d7194f238c45b8cf7194d346e567874913521d344d086cb198928361348035141a2082567cacf194726943d887b319bd2b6e56d8334907b21cc41e4acf99460ffc16d8cbf12ae0c3c4a083f708ae0f5c0e388e3116e2fc44d48ae50eba26742828cf7159e329c4d084511992068468cc5dd0c61329e65081a9194d2b3e5728457038e238c45b8233194e268422881b90c6218cc3a08ace994f329c5624cf78eba267428288e50ce6268c4ff820519ee15e4524857c95cb1b0436586c51342268c2288ae49a2f08dc11a82b8994719244d2864113420ffc65f8957061e25041fb845707ae071c47188b7194626a43da8ca1158a1b2c0d48b81194d33561028334994f179c2f2871b0e320614206826909d2329a651c641134232fc4ab845707ae239466a8a8b0d8218440d48ca299ab1ebc4d3805519a934560c786049a270cfc19a4d11867e343e03a829c9a1b33cc0f6483b90f620ea685c4150bc934264d38d0786d21df2682c6731345340e08b809a99fb007c06f4cfb840e32d267ac17302e20cd2677c4410c55339e34085e693db1bdc3d546038d821eaa1ffccbf12ae23941ff89a108a219043a689e713da17546758631128206840dc82e31992180c4d48ce5857a027467b85429993239415e809d19dd27b61ff89a108a219044f3874d11ca27b430189a9199214fc2a1855f19ca09cc67b4ce5880610241b3813902c133264f688e507fe26843208603135232fc2288cc919c927b61ff89a108a219044f3874d11ca27b41398ce719df150c6778cf7135133be3ca8a8a93cf1d3439f89e699cf27b41fc83ff13421d343208451197e255c04e8cc9121e0bb4058813b066e1d043188ce183420af2664c55f003e32be2428483096610f24f6c3ff134219042288bf1135227b46578cb70e9a23941b48cef0e821d0c3188543037233da657c3ff134227b465f89a9196e0da4673840097e31ebc4d38cd716031e5465749ed8c82007c5cf43ff91ca27b4664864707fe) (q (ReplayFast.packedGroup 6 0x38462828d929c1f0bdc6dd4e0d8d1a21b2705c3471c1305641f14e0791a2016a545c593151538162ea8ac89c0702b4700c75105a537fe27385d09bfb1d440568af48003001c0028001018136563a88d949bf710cc28a43498692283a6bacd750642349a6bacd751bf31d7c4a74df792961b2c4a34df592921b144a54df382b224126f8c54907fa27bc6d3850d0a16109c20f8b4300f61f026f7c42508c537b631e8ab89bd706046e6c54907fa27bc6d3850d010201e45a18dcd0f8137a622885429bcf1d7c4e94de59b4e2cba6f1c5d70c0137861fe89ef185a1f145a18da71b99377e4df81830bd20a7c213841f00fa281a6eec3411999376e4c5839112c937663a780ad1baf157c228853e9bab017c03181d69ba708e411f81d09b9f15246e74dd187fa27bc5a18da7084e14426e7c3fd185a27bc5a18da71b9a28743e24dcd8836142a6b4c2bb048235a40524d938ea2364a6e5c4150c0d372636589829b8f26ec36289b89b8b261436289869b871c6c38c825d1ab137062ef81fd0cd136fe1a08dbd82a20f8a6ddc34b1b73021414e4d758ebe1d8c49b89d3139a1dec3bb8d75067e1a741778bc7137d36de2eb86a10c0d36d600b84669b67175431b86009b631a0c6d7c4ef0e3136b60c185ea9b5734c42c042d78ef61ddc16b857c9b53135c6714da78b2a16445074da585ee0d226d1c585165d362e2c88d8a9b4302b40714d9f8d2200d44344d9d881a112a4f2c75113c9366e27886c50e31366647788bd0fc92f9e0c18be69b2f05640614be78bd22f9c14f4d958a0215746c9c0ad0a7936460d289f09b1f157428a4d8d8b0e362e27585ca9b13099c1f04d87815a0b4a1a4c34902fe0a6a6c2c26710ed360e34e87769b03272427889949aff0e9c5134d7d84ce0bbc1f04d7b933635e61338b7a9aef097438f4d75920227346b6898a9ae713c42324d7180ca01842e848e991d2016a6b7c75f0eca26d26b6c7770ef635ae1be89fa9ad31fe46164d6782b635963e588049ac716446b0c4270a15357e6af82fd05e6247a6afc92505ee24f2490c92105d60bdc49c4921923e0b8c490487d868221f26aec75f0eba25b26adc4d109b612126acc4ef09d21f926abc09306ee0ab26aacd5512420c044834d5585da0bac4814d538602005c0eb4d518b1226d26a7c6ab0086353621a86069a97093c129817a9a9306fc31a4d47840e28443344d459422199a6a1c63d0c5535063ac875512e534fe0ac85ce9a7b1d5c69dc755135d34e61cb83a712a534de6978d35939a19ec4df4d338eb6257a698c13f01f534be2f289be96832d044764d1d9a3a272433d89ba9a5b24dc4e38b7d12c934ae2ef8bec9a531c9439386669a4f1d643a989789a4b154c2ab890c9a4710bc23f4d21851a1d140b782aa9a3f0a34156402580ce009268ec6750d0226e268dc5030a3214540498ce31a3303ec2c04d0982ee125c3374d018eae33fe3ac896c99f308743344cf78c5a18d4237865299d7199c43c86be993b19a4554c16b0c0d0d360c1834c91032d0c09383fc90ff10e428a487d85de2f1a43dc39105ca0f8243cc667044619ba43bc15905f60fa2439c39105ca289a436c1810bcd21863a78c9c906f0ec4554401b80be006a00cc05f0031007602f801c8037003400d4019801a006200ec00d003900d641b8034800720dc0014835906e20d2414c83710511f5641b87d4809b2184026485190c221423eec86d0fb91f2e43687ca909321b4424482590da20923e2c8730f89202e439880a8ff321cc3fc47f390e61fca3e9c8730fa521d643d887490cb21ec432485790f6215a427c87b109d206643d8818901321ec40447f190f61fc23f5c8770fd5205e43b8816901f21dc40747f590ee1fd23b3c87d0ecd21d643c87668fd721d43b347e991021d9a3f0c87f0ecd01363f5804c8fbb1fa402640358fc200d23edc7db00691f2e3ee803480071f2c00147c58f8a000a1d6c6cb075927ce00889f29963047c6584c3982de30e20a9c2f102a52c760358b1c952b1d1c54a4c9d8522327266ec74f19b9327e3a78c9e991b0c2c6464aa385162a8a5dcc74f17712c862ee8b2096630b6c59840a5801e0292526c5db149909ae031826a82b701840ad4089800e0222045c007011509a60318268830f00240c3418980120622053c00f014d06b600881ac835700440d541af802206ba224c0130891112e009844a8857002c2154429801610a200dc00500350066002801889e70194279401d800a0072043c007010d33961878cea97531eb45d44c238e96308a441c74d110513f603684fc89ff01b427f428380d60a0a140c06b05010a1e035828682cb01a40b2416780d2059a0b0c06902c10a16035828482c701a40b14cc780d2331a671c4af093133761478c9e99af175c34f8600999b056417883e29987007c07347e3892a15e2079c0f3076e1f8c39d89a911ca0ecc1da8cc300b5332624a866c99871d6c3ae89a3133a125465fc5af0af132e62298634949f176c37c8495149d328e34b877895cb1cbc26987368fc7328c57287e2994703cc1db89a9197226940798ca3076e26a447283b3076a016c65f898d09e2330c3ae87190eb6267433889a3198b12542ed86f90ccd330e07988e507660ed402d83b71352328c22986c10d8a06d44d185db0c6932fe320875b1346176c37c8ab89947) (ReplayFast.packedGroup 6 0x9840c081d09ebf02bc16c4f5d883217a27adc38f0f553d663b5850a9eaf282400c844308c53d563d687a4961f1d2c5874f538b26142a7a8c6e90ccd3d3e2bc84df0ccd3d3637e85b50f553d2e3d587250f493d261858f47815a2a827a2c3c70f553d0e0d082d89e831d2c1de87a29e7f08f479f4a03940606aa79fc23507c13cf618282d093bb175c4ee4f3b8c6e2c6a411ca6d10453ce60ac8bb51e6f174c25f84f29e6b1a045924f338e2e0fa2798c36f05613cbe3a487449e5b099c795c4f10e3d3ca61e483349e4f0d3c14d8f2584220f82039c07d00e5307e0178351053a0fa40878c1f04d53c8e1a88f2182ae0f8a78fc6e70f753c762ae85010a353c6e299847e9e330d2400c4f17898a183a78ac25507a53c4e0bf8a069b730d446dc4b5d85ba0e445ae4f118d021dca787c3ab01420aea786c42309421182785c5030a393c262e980c509e20072783c35f1e0b1f2c4154b038f662c0a781c40f09153c0639d87a09dff1f2c415835c9dfb16dc2bc4efb86d20cd277cc37905613bde2ae80b09deb09241414ef38b421eaa778c3951b7d2c9e17c8b2695971b445654eef87ce04241f04eed84be090438f4eeb893e12842854ee9822204342864ee78abe14f2772cda71dc702142864ee18e3e0f742e94edf84be090438d4edd836e0ee41674edb830a31ca76cc2050cd13b5e1ce82b89dab142414f4ed38dca37b2768c29f0bc61442767c1550ba53b3613381d09d97099c0d381d090f7099c43d4ec98d2e199a763ca1d030a021457ac42715e93b1626b85809d8704e40b143558d1a0d543b94ec1830a179a75fc6a10d3e010a75ec37f0702010a75dc37106e6010c25b87769d7301d428c4eb784460cea75ac33704420cf211dc23b03e13ace0cd86009d63099c38f4e959d2a1792757c2bb1d3a0e6c1fe4ead878e0cd2755c19b0d421a7c15582af023e010a754c013141e3a7a753c31115c13a963a485b90e021eaa751c55700f22e1a750c13b01613a7e262813113dd3a7615d823d05793a6e03b829c9d33191c00f84829d2f1b943164bc785ee2f1a74ac4150a293a4e21a8c2a9d23019402f846711bd3a3e2ac8db4841f083c0f94e8d810602fa745c08301813a2603e87c49d0f1a043904da186163682742c22f07053a0e23584389d03060c5d04b77882a2dda73fc00d002222ec73ec18303a539ee03280630e3d2a5e3588a969cf337540c188ea9c2f175470b4e77884239d62c6850a9ce721f44d54e718106310a6cec5551b3939be13187209cdb0bec0ac83e69cd70bd46fc4e698a0a399e2af8d929c6338c43344e618a2a389e25784389c1f21b45074e058afa387428e4ddf872e38226e5c6391c090bd63ac82f49aeb1a0c34283498fa61f6a17ac75f126e23fc46288a505ee0d244d48da51c1e0bd46ef4af5883e281a3ebc5cb0256174a17ac75f13a60d246ba87d70ebe274c1a482f5135235d457a87b89acb13bc25387189a1f05f46e54af5926e27442d085e11c1e36944e9890111fe231445287631ade273434e85d714920cfc53e849b09261f7c33686670afe219c0f786c101d61a4c19281311b850bd63af8d7505ea1f5e3d9898b16a605f435383210ec61dfc4e68c910bae181c3008643086d0bd649b89a905ea15247078da505ee24043dc89d10fae161473089b50eea29f42828763139a175c249866d0cce15e42c0824f027e16bc02d47d787ae247447f88a5179235942e685cb13360524277855f0f9620140ad81290576259418580ad1466038a17ac2f5067e39821a4c75f126e0bdc4e98d751c4e1ecc4c5834116a60d242d08af5123a36543eb896495eb262c1a0893705ee2d4c059855702b2333443b831f071e0e440e78965018602743a88af486931d7c49b89d31aea389c3d9898b069235bc48e82f7068215746878e4c9ccb055c08785cc86930bdc1a088ff114a155c5da815916a60a742e883e310ee01dc2508391072a073c1a480c30fee029a730ca491c7f1d8c4e64e278ebe24dc17b8d750f72274c71f8e270ebe247449b8e611add398e2198e5c9cc30bdc4808e610efe1ac43598043011e15747264e618a060cfc53e8e5f853a10d472cc0750a3938fe3af893705ee274c71f8e27937e060c14f80751ade140c7134e3f8ebe155c49b82f713a2274c6ba8e3f1cb20cfc3ba829b053a05f403a86070e7e147272cc75f13a21d9472c4e5d8a02396e2ad85149cb324dc2ab8e3f0166274c4da85030a3a29243bf8e1d0d62395e540858109ae126272ac06f0149394e280851c9c7f10542198e3f1335389e5c18e26945b05f45164e518aba1462727c5610a3d393628185189c97140c6fd4e4980ea0392723c4a90e313916278892685eb0bd45934e4380ca3562720c84508910d2617a834b069135f61a08d7c9c7f13c46da4e3d867e0a7271dc4d50931388e71185789c731a542ff4e378fe6022271ac6071c6705ac3364e3182d61802717c4ef0b952a463a88a909c5b18dc2ea86a70c0138ae3388dca9acb17342e5812702b613bc6b24e2989da19dc38c4e2785ee2f1c6d68e25867e2e02711c13f0b0138860ad87dd1009387e2e884a10b99387608b80949c37156c29e4d9d802e11946ce84669ae7004c0068d73116938664a987b312c1385e31c8ab89c2b110423249dd8d3a181a1a5c34b13b9384e03280610ba5)))) (q (q (ReplayFast.packedGroup 6 0x121c0348c1d1192039c0708ad7165a23f42ec8039006e00ec2ef809b0d720a9c393877a983b17644768ad711ca19c42f385e5083e109c2a48051009e00e4029803b0bbe23d435c86d50c92240446685b1030223a45b38b92966702840a780c2817b1764305803b15ae10f439f873900da019c02985390a7a110422a84870c1e05d459980bd0bbe1b042ec8039007623d435c86d50e4e30cc4804b338bb21ce439f853908822b5c03686150c1e00ec21e806700a6182c22a84871b2623540d385df119a23d432486c311f102f64648b2d11fa1dfc3bb800315ae23943a0873f0e7201440278053007602c464985df11ba12647f48bb480072b5c47285490b421764476860b15ae239439f873900a6000c4708a5908aa30f429c4003800602f436085a1165a23f439c8b3312021e843d688f90d86307261ec5d9200223b205ec5a10bb223b439f87390c1e110480085388007115c2ec88ed15ae23942d0873f0e7217a42f38427083e000c30a861108821314224853920362112001cb2d11fa176447685e70ce21dfc3bb8ad711ca17a420f842708ae37ac2d087410e7e1ce4453805d110e068461e860f088213142248539109629942af87d51192406461681a9034a2354001801d192601e446e81590179406659688fd0efe0cfc3bb8131025616ac48087af11ba0bfc1f14c3d847e30f4098812b20322ccc4805019965a23f4338877f067e1ddc5c587af11f2237438983e4987b13243608b2d11fa19c43bf833f0eee168456b88e50e72229c034806700ba27bc3ee885f20362ccc48085ad17161ebc3d5858511f223741c7850d0e2640641f080751879406e59688fd0ce21dfc19f87770abe232480c88f917161ecc48088dd0f163e1a80ccad711ca1764476805d110e1c443428da71d9e283a6f5c5d911da1684305873f0e7201b40358053013a04bc29e854308821154237860f0c2a157c36084c9047e23246f585e70ce21cc47fe4deb83422b5c47285d911da229c035806700ba221c0be81e71bd6233280bc7b3154d40560ba82d49ffb3ff447c50138e821ce41c7839105b22352808c21507c140162f390018bbe0b1a71ec1110539346e33887130efe0cfc1f04ad78bbe2b5a5c4ce3d0efd2b5e47a900500761764800843900da019c56b8485088211444788b8917f223e25c4c5d90076400421c900500da019c242845111e2110459688fd00da01ac5c4860f12021b043d6873495af23d439f85d9200a00ec8008439082a1ce4235853915ae19244669005200210542ec88ed165a23f402780530bca17a433881830efe2e2c46885bd06de346a56bc5d915ae23b2802c5d9200210544769005058e17a2802d005165a23f42ec88ed0bb623c480084150bca19c43bf833f0eee17a40be803b08721584464847700d6019c5d487af11f2237417f81591f4e0fa4308826703422cea807c3eb0f4540062ec873f20012ca63d78b290f45403620a8ffaa0171a0447c50098cf6179a803c5dd11e1401662b8900a007301439950018a2a177c5a04fff90a613ca7fec5df18313fee2a4850a9667014c01d8b330bbe1262599c73f1665301e036806b0ce219ec6034b3580ea0312204c06b00d22cd21c5c409076e0e2a7fcc75711d10ffe035806900ce3dfc14e817d00ea079c1ff80e09fef0d4c14e4ff580d2019c18380e69fe70ea4369878c9fe30c54073487f80a2013c029803b0eba23a4281887e973701d45cd4fef832a1802319c7390c653fb618080170181310e17b8c429fd71d3c3a24fe98b0a15e44744cb380d601a46594fe787623f9c08b89f69fcf0c0c1564fe584fe1cba7f1c36f1fc30a2c19a4f698e8e3da2347c7550b26142c50e80850d1e1dca7ecc2af0556047c7ec4fdf85160aac7eec36b06da010a7edc28d0bb20abc15586010c0a047c25b8fd9845e010a7ebc7cd10e128562ef865b045a285465a4fd58bb2181a7e9c77b0eee0dcc5584fd193f60e043bd4fcf8a3a17f41584fcd837218b27e5c68b0f913f261e087a49f8f1ebc3818fc5877e1e8a7e1c9f51106050c0584fc181220ab27dfc00b001217aa7dec2f306a63dcc50e875505363d646dc868f84322814253803510d21a3a7ddc09301f93b162818ec515013ee616e82b89f6f055c2ca85cc9f6b047c04a4fb38d8625227d8c91f128e24e449e88731275333e01c8037077a0f1c1c143eb867e0e3c035806705360fac1de817d030623544668ccf05713ebe17f81591f5b2e641f14fab84ca1f927d4c4150a02147403a80c51cba116c4704fa78ce21c4c7d2c77f067e0fa27d1c54505b6071c22b8f9d0abe23227d0c5db0dee2ae27cfc6f70c553e7602e88871f37020c0ac8f65018a37943e8801c9f330a747cbc33f0ef53e5650285e69d8f3b1c2864f93896e10e27c8c4390a393e3e2b080949f1b12bc24b4f8b844e0a127c4c2f305393e1e17f8e089f0b046407d4f838d8218d27c0c5490a193dfe171829a9efb176c3a786349ef7176c3a386349ef30a2c1ea4f778bb63dd63a686349ee70d4c3b94a05884e107c5024f718efe374e688851c9b233dbc7b88dd31b213dc64368a069b2336444f781d1042a283a6e9c1a51ba618427b7c181140d337618483b119b93db61de8309059d3dae2ed86fb1db13da637b87a29ecf04ec07e4f65869e06141504f6383063d861a9829a84c3) (q (ReplayFast.packedGroup 6 0x233446e88d1077a0a2464f4be1800602d4480844b11f21d1c03680670c6a1bdc47a8c1917c228da5dfc415090d2c2600180b51202068422588f90e8e2c2422886310c6a190436086f7119a23d40e48b378ce61c6a41fc003016a240422588f90e8e20fc036806711ea306451b841508a211fa584c003016a240422588f90e8e2e8447a883f8dee114431a444b8e8e1bb458442f5813a220a05acbbb00a60144027883f1c0e1e0c05a82f511b2233422588dd06d22e045f240b58ebe23645dd81c700a60144027883f1c0e2cdc46482f9089623742f0806b00d200e401d83691672235478780b5177e101c3d988f9196601d404188e517021dfc60186b91a221c6c6548f09830a084c14d4d118d82407c685851c9967014c028804f107e381c59b88c905f23c3c2ab844b114e0174443829f053a06145c08c0319521c6c39082411ab230b408481110fa63c22654c8a700ba345c6544c0389d21b4438c4bbf889623741f8877a816b014c028804f1c0e0da459c88d500d601a40338037007610041c782bb057206840f1817d02d60a7c5e68293067601d405a88e501fa40dc726855b1f212ce6035806906120ec42004b378896237403580690ea61d7c47e88d906d22ce4466831518062cda59cc05300a2013c41f8e070ebe236422588dd0ea623f41b48b39177e239402e888703062f9414d829f0bd2086c0428c65894e3c1a601c05300a2013c41f8e0705c6112c46e806b00d2019c601817d030623340f181a105720af41c7809d0802344406f4bbf8aba2efa601c06b00d2019c7bf829f067e01d42008c6501bd2efe0298051009e20fc703844b11ba01a4033850117862efc46a8c03062a2f9c4664c0380d601a403380e701d202748118c03057520fe41f8bba90ff0c0c659483f889623741bc877f107e112c46e837910fe00dc5a8878105162f62825c3790efd21fe22588dd06f21e0c03580690622100443f903d855605f47bccb810bcd21fe028804f05123de241fc44b11ba0de45c0901711f2412c41f828d207920fe225850710fe1b2c2f38ac50c221c6c38c8db1081a08d410881c904d213c4214883f104d412e22588dd06f22e042f2504980061d12823c21504360fa2822c4a90946174a821c21304d537fe2d48dfea0830444507503f941e1f4400d503d8006014402780530eba1d1481dc50311d140e60018c4ca06f014402780530a0a140447488e50b4a152c2c285cc8897112c0018051009e014c3af875d11b223a481ac28f20671414818c7510e893a360ac82ff1d1940be3428b42889723545dd844b119a0b941ce83d70f0640bc47c87b904ce3e5c1f0502f91aa112c4668bbb00a2013c029902f1c0e060c5f28e251efd40be3af875b11b223d4816c36f20571a5c3bf5027873a289a3dbc7b70e653d760358067173d112e46a844b11f23d7436082e9204e23c436a88f51776000c34b86690ebe081c46c5029809e00dc10380faa04f000c3a6863f0c5a068476b4f5d889623e446a839d00a21e0c02783d707a6000c02987530f1a1d6c3af875d11fa168447a88d911d21a5c282857d18aa081c7f18669066a381c372833f11e23dfc0be8b5502f5336634b8776889723542258cd90e1e0e741eb878305d21ee43a9878d11fa1ddc3bd8671067e1c642e183e299b31b2c43fc74d11e1112e38788d5073a0f5c3c187b905d2112c0ac83e3067e1d4c3bd88fc88970ba41ce85e11192112c472887f05761e3404e85a10a02157429e487f919215747ae887e889723240e38051009e014c22588e10abe3d7415d875d0f1a027447485a119b13d7600186c10d9623c43208ab888971524565805d110e13c4212846708c200643e787d110863d7422586cb0e3236c464286850b2a283a7aec4250a9201744438f5d164a142c10c8da6a04b042c1f1502380ea0a7404888d0a043014402780530a063fe2626c7511899407e029803b0a06125c5fa501d9cb20a72659c3b11965406e0348067006e406604d80e8a0270ba415f5007914e01744438fab84be3eaa802c309193d40060ca82b09537005c17d8a9a98ab0a4c62a4ffd851630227f4c7430f0137ae25f84c90e31377e3388b2498af0a341584c3d86de2f6260ec01d01892fbe15c88d493c718ec4f14b2d97de0f8256bc26707d102f604188c88007401c00185d911da2cb447e8c57120202f43388b8b1ff90ffe79985d0817b17644769005000702f42ec88ed0c162b5c4728b2d11fa1cfc39c806900ce0144027803700a63074470845514b22c9429f817d0ce202743bb877f067e000c05688d5187a381c04d82e3030603a446682bb07ee0ffc46e864b073a31765c58900987b2cb447e836f06f2236446e839118b9000e19f8ad711ca000c59688fd0e820144027805311922c9c468836f06f2323c46c88dd05b6377c5da89010b0a16c44744c1d95ae176447680bd007610f459688fd0e821ce4036806b00ce121c23f84410a66183c30a81a1183a1ddc3bf833f187a23246f582d511aa0bb40d388cd03c619240be88f90bce3dfc38988d1067e2cb447e836f06f2236446e8c2107c137ae464833f165a23f43a0873905b60fdc46e815907c60e3c80982d911b20dbc18c4c3d867e01a40338051009e014c07380e105b601d4153829d1c0d30762ec8ad7007610f4036806708fe110430780bd0a66) (ReplayFast.packedGroup 6 0xbd470387bd0ce219a433384970b62141480547bd8aae020c453805d110e2f942f381851bca37343e8814f18391876029845485eb02d448087490bc2000c036806700760bd4326843d051a121c290874485eb000c028804f00a600ec3a4828d0e8a1414298852d092e29e43d087ab17ea2cca0d7c0b310d623840d782f511a21ef4320863d119a0c0430e8c4111fa32a447c8b7517dd32a6435845111c12fbe05a89010e8e000c03680670c6a11fc5f78c18988321ac47087bd0c82233431e88f9035e23942a588a700ba221c2c986811ea6109c20f85e71d4614340408f6e97df32a40e0831d17c305cc5dfc169191d2dd62f0803b0879187630e861b17c11ef643588e1016a240403680670f7a1bb437b88f916ea23d217ac0b512020bd437b81af11ca21ac47082f90f7a190473888cc8f7b000c55c42f590d6238405a89010bc201b403388f505ea233432087bd11f22dd633985e518322efa41fc43d090d0bd643582f511c106be43588e1035e070441f42f5830602d4480806d00d63a042f388f90ce21bb431e8730835f21ac47081af05e92d0619f8ac096671ebc1e842f591aa0bb417a82bc963f2d0428a486b963e23e427881af016a24043a38b3310d6237463787af16ea1c6436087a3071e0ef45f74b7580a6014402780b512021ebc5538e0718de19c4339877d11ea0fac7b4486b816a24045998b1f11f213c42aa874702b20bfc2e885a110d619c433988f50dee1eac1c78fac90d72c7c47c84f102b2155417f85d10b4202d448081af0e8e1c6436087ab071e2fbc58f88f909e205642aa82ff0ba2168405a890116661d1c38c86c10f560e3c390825f18d623342e985e1000600e401d81bb0c6a11047d78f0d10d61ae2599cb1f11f213c42aa80b512021d1c47e868116ea2cfc2f08457163e310432988f911fa1a0427880b5120232cc46a87190e4208e45994cb38dee1d1c00181bb077a3db431a85330f552cce32a8b1f11f21a042788555035e182c05a82ed166632cc15e4b338aaa11942638b331fad310658f88f911fa1a042f0803900761afc2788555016a24043a3800300a61c64360862b0882118421288e50eaa40dc47a4b758e321b0446e87bb02b217442d087a0963f02d448080b30bc2000c03580670dda2c7c3d887ad11fa383c466863f0f7a2b0c62085e702fa07b418c828d20722dd447250398a0228827c8c4590bcd383e58f80b512021ec446e82ff0f5a23f437681af002e074c0c188d116ea23943ac875511b223d4145901f14412dd62c98c84963f02d448086ed08ae06bc3a385e1000601b4035803b0e6a1ccc31f8671119a0c0400b8b1f0c6a05cc21c81d316ea2c2628080b512022c2428a4b1f8882005c1808555035e02d448081d308c6060c20a842511a223942808515051a2c2651082c6835f02d448081af11aa0bb458488e10aaa06843a3800300da01ac58f86350c5a11047c8863f119a068c00b846508c6139c27584192072030c0ac8e0f11ba19c43d88732a073229c02e88870142027c4f84e0f914e0174443814f02aa383c4f74f918342000c05a89010e8e2c7c31a84410c5a06bc46a82ed161223842aa860b0bc2017444388f909e2194c0e3846108463e4447a867317421c643908211047e06b4408880f1012283c40f818702aa307c1344f91961223842aa88f909e2068400180b512021d1c58f86350882118421288e500a600ec7c88671206f199c3349029892e14042d8900ba05215f27c8c0b512022c24470855511f213c40d080030e8e2c7c31a8441035e23541768461084a239421184190bc218b432981c70c16229c02e88870e321c8411f8f9102aa14040d68811141e1f041098e9b1a5623427ebc8a700ba1b8a7c8c0b5161223842aa81af11aa23e427881a1000624043a38b1f0c6a11041768719047e1184211886b11ba1784316865300d6019c2e885a10f421eac1f88c0f03c532ce453805d014202dc2e88deb0dc73f5c371486b8e42240432a87470c160174443815904ca17442e985a11bd61eac371838f10d641041f14ca9816a2404028804f00a61ebc7b48aa70ef60fac7034b1f816a240458488e10d821bb437b88f911ea20be278834d8ce61c620d7c0b5120201440278053195206bc41788dd163e0a241478e07069a236258fc1af00a60144027882f11ba068405a89010e8e0ef416883031c0e060c654834d11b22c7c1fb8369152a23f480585e6963f02d448083bd0006013c01b8337206a03f21a6c183016a24041a6829b11fa0cfc54c482f961223840d78017016a2404654855503421d1c0ac80c3013a20bc16c838f078e0f8c1f388d9067e0d1c13388fd11f21eb43bd482f80a2013c0298289051e381c43e88d8835f0a4446681a1016a24043a381af11ba0ef458f41af80a6014402788cd1966381c05a890119522c2447082b50aaa06843a3860b114e017444381591f220b6404e80c302a640dc11e81af102220544078a6d103e20bc81c8131075e01341a08b530992131425f83e908b211841358d65141d40e602e88870ba2387c22f87db030a17a281bc0b512023e440ac804f006e37741f188d9067e0cdc07e850520713e461c783c71bba2362659c0b5120232a458488e10aaa06843a38a79060a0274168838f077a23740ac80bf07c601d419f82ac99530b6c18082ff05f2))) (q (ReplayFast.packedGroup 6 0x14342c885850fbe1f823f3c0b51202014c028804f1c0e2cc403a8f988e6b02d4480805300a2013c1f58e0716621cd403a805300a2013c7cc8e068e6b06bc464806900ce157c07443eb858e23e405a8901035e232455987770ef62374338833f06de23641f588cd06261cd452e88d5051227840358067055206cc0f14735835e232418988d900d6019c39a82a903c606840d98c8b11a91cd603481af11920c4c67e809d0e6a2dcc46a4735851227821f5c0b512020bf41338b2d10f62d9a1aec2c711f202d448084f10eee19c41ae88cd17ca23445598c6b11b90d7605a89010bc21dec19f8039058e00ec3bb86b90ce223e427881af11920144027803700a60d7447287351c0e2cc438c86c10bca10541f58383203e408c28e473586ba23940d788c900d2019c1898bfe86bb377c3bb42c786ba23c405a890114be18f4470806b00da1bb439986711752179459285e7082a239416385150e862c221aec0b512022ea40d788c900da019c1ae88e10eee19c42f285e7082a0b1c23f84870882192430a88cd17ca069c46888d5015a3fd21aec0b512022ea42f087770ce21794592841506ba2392346c0b512021a0460388f885eb014402780530b26162481d88e4835f02d448082f511f206bc53188fd0d1a1cd43d888dd0bce0bfc33d88f50a021f9c4688b3b11b2382c695839116cf1d2c46a4b3b835e02d44808a630d1a0bd447c87350f62000c3f388d10a020a2c79747e791ba0bfc7b088fc8e6b23f405a8901180e179a346ca6311fa0bd447c80b51202229c02e8051009e221c029868d11ba1ec460387350bca2cec7038183030a233432488e105f23f2c20c87e70eb22d0c46c8a0908120cfc74d4b3b94c623f405a89010d1a237417a88f90f622c76604836308111a3605a89010e920bd40d78a6311fa14040ac800300ba0144027888700a61a343a28ffd1c0e060c0c282f106a63dcc2cb859916751a3617a88f9016a240458e86e7035e000c029803b0ce2199c34688d1092e000c5b1c50317d91a3617a8a6311fa0bfc345868d02b20174443818306a61f9c59d4b3f87c60fa411b826a96770f8c1f48a0f046e20841354b1f8dce1ec41db87a2963b2cfc531c1af05ea23e405a89010bc22ea43d687770ce2179420a835d8a022c7a0e5c5e5082a39720d7c8e50a960bd447c80b512020d743d681af11e2298c5d488f516e201b40338b3b11c22c742f385e5058e105420f848708fe192422088cd0c2a2f9443681cb11a22d9c0628ab316c52c7605a8b1d12012cee47282f511f202d4480835d164a2c763388b8a86bb0d7447e4735816a24042f0806d00d61cd43738b1c86bb23942c9854b05ea23e405a890100ba221c1ae868d0d16301c3d888dd10d6283c4298ba51e7121ae040850c86bb152c2c982f500ba221c59285e70bca1dcc21382170eb214345978081141e1f2c429882b1e720d7217ac2f5107323f405a89010006014402780530eae23a43a485b1105314142be8c550e891ef62e886c10b4230ca1ffc1ab0c290bd605a890105ea0bfc63788dc85eb06bc47880b512020bd41ff8ab311ba056441486110c1e06843de86710efe0cfc1b783e907c62364133838f0722233446a874b05123cf23dec7bd0bc920a617a81af11e2155c2f0870f00d6019c0ac8fa70bce17940be84150f7a185428081a10a3a145403a80c50ab6072c3258b3a8f7b05642ab8fa887ff02d44808051009e014c70383ff0f7a19c43bb87af11ba05647d347bd80a601440278e0707fe1b0417a81af11e2155c3878be50bce1794466817d082a1ef430a83eb11ba05647d443eb816a24043d7877b067e0fac3d1873b20391ef620a81af0bc201ac03381a103ce397432543ff85ea141c0d788f10aae229c02e88870c22183c6d883ff17ca179c2f287190e36061420684f109d208d421488391082203c50483fd105200d40d580a302a609a21ffc1af11e2155c6d8860f0c2202d448088a700ba221c33886850efe1ddc19f87af1d3623740ac83ff1e7e333426281311d5230b40a987f9056e029a17ac051009e014c47282f50d8221ac70387bd0ce22db23dec1af11e2184459287190e3613a411a87bc96db2e64593486b835e23c42ab82f50d8236c4307861111ca02d4480805d110e0a5443586710d0a1ddc3bf87af067e23740ac83ff1e7e3ebc1f48ea90e2e16542e9486b835e23c4307861111ca179c59285e50e321c6c20f84e90422072430ec187100e210c22442f591ca02d448080b300da019c01b82f50c3a23444358b6d0bce17940be841508fe30643a48b7517de3fa46954bef867e1dd41bc87a311ba0e3c7044b758006014c01d86671a56141424b4b6d816a24042f0870f035e02cc001806d00ce19c433987770efe23d43d7836f0cd2199c46e88d9070e3ebc146816b09020e44647864d060a2352435c1af0aae1784387800300d6019c470864b16962c9452c84f1084a23d4338817d1b6a19a4466817103cd1876472855701062db42ab88e501060bd405a890100a2013c02984570c3a2f947ce88dd0f5e30cc2d88b9311d1187622b88e5035e155c05a89010bc21c3c001806d00ce19c433988f50cce0e1c240864d038e1d247ce88dd0f5e403c3be42f591ca06bc47880b512021c3c0018051009e014c01d84410c2a183c0d0823f0d9a1b0c47a861d08ae) (q (ReplayFast.packedGroup 6 0x84c0e841afa042000c3ac874501b70a4c46c40b5811223b4028804f00a61d543ab875911ea23a446c8503051e296a044c1af119202240348067016a037c06d8c58816b02d448082c710721ebc46e805300a2013c1ec8e0705e6036c46a874b000601d452e87450a022eaa52ec28f175e0a721ecc0b51202036c46a874b011206bc464800300a2013c029868d05121d141ec82af00ea0244472850d0b0a1414474452b82e219a21ecc3d901b623540d788c9011201a403382a9015a037a1ecc83901b6235414480892079036e04480b512020b1c41c87af11ba0f641c7839111b2036c468836f1fc60a2c0b582aa81b702d448082c710721ebc46e87ad11f2036c466826705d202240d788c9000601a403381831d02074414f88f50342069c03a88f101be03a43a386f70a5618d21ecc0db119a02d448082c710721ebc46e82e9011206bc464806900ce0144027805307b2381c0c182bb18520a7a1ecc0b512020b1c41c87af11ba0ba43d688f901b6233413383e1067e0f9c04481af11921a3468f877f00ea024433888e518d6172428640db816a240416388390f5e23741748a5d03420ae406d88d9011220e41ec88d106de0a2c52f82aa87b302d448082c710721ebc46e839b073229740d082e901121eb447c81af1192229c034806700ba221c15e809d01be01d47b2829d067e0d441ec8d5918b5297606d88d9011201ac0338051009e014c0f1817d14ba0e3c52f8e0702d63dfc1498d1294bf05f441f883894bb019c035808903c605f406d88d9016a240416388390f5e237417481af119201a415d809d01be01d414f88d1107f0dbc7bc40db816a240416388390f5e23741748089035e2324035806900ce308415c82bb034202740f180df02fa2d4c46882a91ef1022605a8901058e20e43d788dd0f5a23e40d788c900d601a40338051009e014c16d80db11b220fc46a839105720aec0d0809d14ba23341898e0716a60d045ae817d053a3cfc0ab81e700ea01bc0708089160a2c744704089858e02d448088390f5a06bc46485e111ca02242b087ef0c96203c30581ac94bb235416d88dd114e0174443887b04ce068c19f8343068a2d643bf8d5918d920fe0d788c900a2013c0298307061a381c43e88cc81b70b6c05a8901058e20e43d788dd0f5a23e40d788c900a2013c02980db11aa1d2c183830d051e0f1c70388cd0306099c0e881a1015a0b6206dc32105b602d448082c710721ebc46e87ad11f217840d788c9114e017401c803b01b62344189836f119a1dfc13386710d721c8438d8b7b0caa13042778b59107e3f5c1fe81a70f9e006c0ea483f816a240416388390f5e23743d688f904ce1da402e88870732068c1f08eef04c20d86782836081b70ad419082db016a240416388390f5e23743d688f90ed217840368067052a0c5c0e380db11ca36e45848b1d11c220fc32088f1165a297c2f28a5d082a1b0c598cab508fd2cb605a8901058e20e43d788dd1b721eb447c8769035e2324453806900ce017444386730d061a1452e87db168601d403e80e1013a3abc36687c5088e183a41fc06d00ce00ec41f4b1d8a920b1c05a890110721eb447c81af00ba221c21284f108ce2c946ba8018961302d448082c710721ebc46e82db1b72152415a8295062e071c3d688f90ed206bc02e88871832195452e8a5f0d061a1450787d100322c145c288e0960b02d448082c710721ebc7d188dc81b70b6c0d788c901b60cfc81187358aba2b9a06dc839016a240416387ad0bc200e401d877f0ce21ae406d873495d3390c39040db907202d448082c70f5a23e40d788c90ac2036c47084f11a221c6239ac039058e02d448088390f5a00ec2f0877f0d72000c39a87930f2e407c5e8473590721dfc39a87430a062eb419b47358ce23a521f5c5610a310d7603a82b2858f02d448082c711fa0d7458e83eb11b91a362a2854915d223921f5c0b512020fac46682fd035e2324028804f00a61a3418388d5160a23c43aa875711ea1cd44744b05834e185422081a7016a2404028804f00a61d5c15e88e914c702743f3c50514e11a363ac88d9051602d448083eb119a0bf4028804f00a61d543ab88f511d21a3446a873511e2069c30882b90d820e3c2d887a68e6b1d1c37b85b10f411a3605a89010e960f1c16887a31ed206843608b0487d71a340d788c906261cd417488d50eb2236460783ea8e6b1d6446c81af11920c4c346806b00d2019c2f3817d03c606841f588d5057a027407380df0a8a01d40488b8711c90fae033806b03c6068405a89010e962de41e388f107172cf43d1435d91fa1a340d788c9016a2404028804f00a6381c598835d11ba0d4c7b9859305ea179414e88e5082a01d42ae851686bb02d4480805300a2013c70388fd035e23241c5831506ba23321c5c06b00d200e401b838b08150d763468be4858f0d74470805300a2013c1f58e07058e23343bb867117c90b1e1f581af11921cd418a830d11aa1f9c16388e50ac22b9a163c0b51202014c028804f1c0e2cc416388f911ba1da4453805d007200dc44385491b72298c3be833f07063dfc14e8321030a01f452f8a050ce61a0c5a1850b0b0a1faa531cdb90bc200e401d86710d72195452f829d0682297252fc549114e0174443807d14be3e542854a5f8a12179252ecdb90a9202d402e88871eca) (ReplayFast.packedGroup 6 0x18e446688f911e2099c5fd877f067e0dbc43d88d896cf2d9c346c5570d1a23225b3cb77011223b405a88e10866000c5d68b670c0d2eb604488ed016a23842198003165223e40ca86050c8e18e446688f104ce2fea5bcc0db0ce202d4470808911da000c029803b0c8623e446888f50eb2236452d8505092e30325bbc8e5011223b405a88e100062de432386430c72233447c88f104ce2fec5b38bad16ee181a5fdc67105ea311438d4bad85120abc1588307067e21dc4644b7991ca0a2404488ed016a2384001806d00ce014402780530ea2332c47485850a1610542ff848116520bd4220845111f223d45fc88f094e3065464742a386a6073616e829a816b2de447e80b511ba2fec01d845705462eb40e68b29011223b4036806b00a2013c0298bfd0e62191431b88cd11e2115417e8bff11aa069c15e809d14e23fe25ffcb7911fa000c01d845705462eb46268c0897fb2fec5bc88fd180a07325fdcbfd16f307345948c5d039a2ca45bc8c3d0efd2de604488ed039a1e0c05a88dd0546115c0018051009e014c01d8e0716f2191431b88cd1cd623c446c8bad189a23541ce8bef834e3ee25d6c501086d2de604488ed039a2ca4001860102fa02d446e81cd05e62ca43b5cb99053507360e6876b016a2de45c2c7b90eed2de647e8bfb039b1dac5bc88f5039a23c447c8553016a237427882a3082a115c04488ed0006229c02e8051009e014c01d8437170a0a341488177052605b470388d50cd2236430082f30d820e441a086510e323dfc0e3821903123bb42308dbf101211144f74b8580062f620e6c2a308ae000c029803b0dee199c3348437092e140c0e64b798ed623e446888fd0efe02d40018039006e2eb45ec828d16f11dae47c84f10546105404488ed00060bd42fb88f50aa62e143a4876b0d821b0c2308cef11e12eb6151803b08ae10da5c2cb8512012de6149838291a319d406d40b5800602d44688bad16f22f8e1468bd98e922eee280874496f32de447e8553054610545d7cf5311c92de65bc8bad920202d44688bab97762ea604488ed06f22e1e5248b4c816b02d447e8b7912022e1447e89010efe0da45ec4b858ce22ca417a88f91b3623d25bcc08911da154c15184150006221459485f70ed623e436084f108c2110417a88f50d8623c43a3862a8ed719c45948b7f11f102d6036806b01b619c45fd80b511f21ec480140b581b619c415184570006014c01d867511ea02d436086690cce40a421b41cd82ee288205ac0db016a1dac5f940b581b619d447a86890d0e13c42a983d70546105438f81cd06b616647ac85d311ca041c14e82e311aa1d2c05a41cd89e2154c151841508c213142208467114e0174028804f110e014c3ef8b43141e209c5bc83fd1d3e09a42d3812f05ee36d40e688e9057e232428288d5015a29c25bcc441011223b4001825d046a233430888f10c761d1c7cf4b7580ee0a7a151cb7511e21d34001808911da0a8c2ff8b2911f213c433886050e321b040b4862c96eb000c04488ed054617fc59488f909e20bd447a867114692da600b82fb03ad2d9e044819511d90bd604488ed0ce21a7417a4b3d8e960a3c1e382d08717022452488ec854702244768003054623e432288cd16520e2c17b830105d6234446488d5167605a4303438b854623e4594808911da000c1c58c3111a12cee1448751015a0c1c16a438b854623e459485530716235404488ed0006014402780530c0e05b459d850511d230e45f14b3b8ea24122516c0370a02145428e88298aba02521c5c08911da23e45948003071623942808607145a14721c5c08911da23e431b88f10c8a23340d382b9071e20a446e8b3b17fa1d243d8838a96772ca444287b316d22402594c08911da19c435382f49053022447688f90c6e23c432288cd034e0ae41c78ed712021d2459e87a30e4e1d2428388f9114e01b4035805d110e1ccc3d587ad0b6223f45458fbc85eb036c47e42a38e1e2ca43388b67054624043dc877717750a8e5948b670ce20224476800300a2013c01c803700a61d2417a877f0c0e0cfc0be82a30e8614145d6819502d6381c1c18f7f067a333c46a42a382fa0cfc0018051009e00e401b80530e8a0a8c7038b3b07050bd6278855316522d9c46e870f11fa1eec343882917e617442c982f502b223946c788c890531d240018051009e014c2d08c330d821c7c5ba882911d12dd62c485a30b4e174c0ab900696cf2ca43388b2d11fa19d447a8457165a23f4387808911da000c303875312022d9c5b6c16b0cd12d9e001808911da181c37b818f0ca12cee7bf8c4d11a92cb6387808911da0144029888516762924596837906d21c3446c863b1cd52cee4428b8e965313c406d87190e4223f43608b3b165a23d436186c511e224043a38b28965b0224476800316592cee04488ed0d82000c46e8267119a18ec47886c311ea2cb634e8c9c963b157c2434b098a920174443826718d62dec0eb8eeb207d2c163d78369081106be3a48cca81b72c1406d81af11ca164c3b9833f0b26022447685490a1a01d48004b059812014c028804f1c0e036c0d788e50b261d4c3aa890111ea3dcc3b988dd067e0edc60d40db8eb2036a1a3c34710f5297e04488ed00d6019c0c7817303cd29760488313055d20e60cd830f05550f663a38744835f31240d742c7842e))))) (q (q (q (ReplayFast.packedGroup 6 0x10ae3548e928813151c6c543478e922afa17ac0131d3d02f63a68dd6816b17746a440898bbe3032036c6f71ef501ae1848edc80d30a3c756406789aa115202ec5f31f25014e24184cf090d0146585804f8006016a01dc003156d00e600d81d6806f15247a9400380720f5c1a380b511c20224476800300ba191c3218639119a357c47c88f104ce2fec01b88d5034e07440be8607082a10cc23b803a806f00e404488ed016a238402e864311f218e44788647119a099c0298051009e0d1c7038bfb006e23245af8876806f02d4470834700d2019c01b8b67015a157c05e405d8072014c028804f068e381c179806d00ba00e40298051009e0d1c703800300d6239421582f511ea2d4c3ad850111b22404147838b8e961d12035c05300a2013c1a38e0700da0a6c035805d0072014c028804f068e381c0018037067e0d0446c828f02d640cc64b40db8f721dea035c03900a6014402783471c0e01b402e888711fa0f5c04488ed000601ac03386010ce22ca45a988f9052223646dc829b179a0cfc1a7877b0f723ab40b881e716122332036c08911da02d4470800302fa181421988e5082a1524285805300a2013c04488ed016a2384001817d0c0a10cc472805d0522161481988e880bb02d4470805d01b623942af806c83b30f7439040db8072014c028804f068e381c46a82dd016a238404488ed000610cc302817d0a02396414f406d80720d1c464805300a2013c70388d505ba01742a2808911da000c0418bcd02fa2e74302405d811223b405a88e1108e01b40338487082a00ec01c8347090a0f5c0348037114e0c6402e80bd8136038202ec0030a6214dc52f8744807700e40298051009e0d1c70388e50a920f5c18b850f203602f201cc8dd00a6014402783471c0e02d4470808911da000c01c803b00ba233432380db11ca10cc4238561085618144648b2905ea05f417c88f50d761d6c28089010a3a1ebc03a8a7681b7022447680b511c20174466864711ba014c028804f068e381c035806701b623f420488f903b20b6c1718c6f03d6235448081a10376328447841d991ba022447680b511c20174466864701b623f42a4805300a2013c1a38e07000601ac03381d902fa07b43028315082a184c46441d980a6014402783471c0e0224476829b067e1dec52487af171d036e2a4808911da02d4470864700a6014402783471c0e01ac034806701b6164c338838b0a42235446888c9062a07b40f5817d03420a7c03a81d919f923460298051009e0d1c703808911da020c5e6851102fa105430448a7811223b405a88e10c8e3d72290c05300a2013c1a38e070eb2236404488ed016a2384323806b00ce0c246868b388717014c028804f068e381c28380b511c20b6c17c85211191017602e838b11fa221e06d8671085623942c98549011223b4001868d982e17fa215c0b511c20224476800315910e2e46e838b11b2071c215888505ea313a215c3471cd51026036806b16521ecc39b438b91ba2c14480836907162d3202ec347038e237404488ed00ba240473588d90ea623f41b48b8680bb10ac04488ed016a23840298051009e0d1c70382f70c7223c40e388dd00d601a4033840911aa0c6c0d382bd057202741c7805d11fa1ebc203833f053a01d42af80e080bb022447680b511c2190c47c805300a2013c1a38e0705ee18e447888dd0856102446a81a7057a0ae409688a700ba1d643464409811223b405a88e10c8623e41de830b1192221c47e88d10eb223d446c828f08120fdc60d4409811223b405a88e100a6014402783471c0e102419f8b2711ca10cc51648878e960ef404488ed016a238431c864300a2014c3d787770f460bd4384468d875a2f2a215c68d08562d9c472442b9192155c04488ed016a238432188f900a6014402783471c0e0bdc31c88f100ba221c041850f1656103421580331aca37943668e408857014c028804f068e381c04180b501120174443842b10822cbc2ca829f02fe00d2595c05300a2013c1a38e07011223b405a88e10c8623e431c88f10aae020c287841511ba2fe447a82f5165a23f443fc593165d1a365b388e5068e02d447085070a43157c80d4347868e1a34466852105fa2372290c68d0a422332346c34705b602d4470808911da01ac033819b0c8e07b2290c347016a2384175830111aa23242af8bc4868f0d1c46e868d011223b405a88e100d2019c29086470c8618e446688f911e22ddc5b388e5156623f443f88d5034e2cac464855f062207640734b2b9796036c3448593114e017444386cd0d9e1c442e585d30256373243fc87f060623645958bb696f30c0c1de82d096ef2eac4804521868e2374001828d0a421d143a489011752312a290c521082a2d9c472868d00a2013c02985051759148605a88e1000601b4033852096cf02d447080891cc623b2294c3a705710d1e04488ed016a23845b388d5068e23f45bb80b511c2000c036806716f2148624384810a5214845f64b79816a238404488ed0006105421988e5051a2ebc3a489010eb623d417a8eb316f223325d7c68d00060144027805319962eb65a488e896f32d9c46a87490e9a240481388f0868f1a3404488ed016a238400180db0ce20d1c2ff841508662eba1a3cb6711aa022447680b511c2191c32188cd11f20d1c46c828b18922de25bbc6470c86) (q (ReplayFast.packedGroup 6 0x26f2835c94b129228dc4a2506986e6010a833c74d0a7d419607b811f0675418e0218493196941860a0813b0679417e12883d2a0bb190c56443a387460e944f7505b83360c3c159505989b6115282bc14f0b9a04bc0615055834a1b643084f3185163cc2533c1a70c22131c15e82b9048211240968a66a0a7140c7628ce30b014146281877b0eee1a7454b8119023e3b142c08ce30a391ba637486eb009d3afe02183751d7d413e0c68a76a09b175431d9049831e294a820c197056540fe61d853d08a602ac0274f1982ae056478c503d8fa20062419c833075d40ee0488f1c956f2adc1f350398c6a18bc2ea8652a06f175431d862c9b130bf46c44f6188a23d82814c3870901409e4fa8f9f8b763e7a812c7ad1c813e7e2dc804e8cf719ec5f247a99f3e016e2dc805b0f321e543d490238522070c16c85330169016e02d8f9f0b721c0c3d44f9f9f3e1eac7f4cfe910c13e7e1e683cf1f3d40861e683cf009d407e07c804ea0370d441f450118ef60df454b500f815a0c2c1674b878ab62e1a805c827167d401e13981e2a007377448a4ffd8aa23a327fcc641172b11445ca4ff581520b3a7f4c0af1eb93d7e1e78f5e9fbf114c7eec3c3078a013a4f1c5d513c53f6e53287da9fb30ec419b4fd794fa1df27e9c11b02c13f463398ba69f67137c0a28255009d0ee61dd83b9009d3ebe2ee86349f5b01e42f946f18df61be402746ef8dde1bc40274fa980ea03027d3c80b0fb53e8e05783cf10c1327e1448305193d3e7e0e085dd009e1c0465c4f9d85120c146784f9980de029a7cac3451c853dee1bb81609edf1bf43d541b785120c140db4f6d808610d428a4f65844a0a0a7b0c6410c5d3d763808703009d3cf63dd87a09e7306746a786069e4b11342a04b938a922e4a398c6eb04ea1cc2786c17302da079a776c24505052a861858aa09dbb0f043d14e21990e38843d14ebf811a0ab275ec36f15aa0ab40468ab099e306ec3a782d48a8333c42a0437586ee0dd40214eb39d6615f275dc50315023ace2bc80f70926010a0eec37103b93ab6756890b05d2241a756c2ff05da254a755c91705fe2612751c7630ec225b274fc22104113a4e1338e6c9ce30cfc72cc18d055539063bd87770d5a344a710c6f3009d383e101804e86ff06441bf82b09c171cec704c7030f45377e0e081b30ca135366ef837f070235326efcddf1c0f2a5c3bf4de5867604f407e4ddf8e86024c1584dd786ce0d940214dbf8efe366e1b98371008536663bd877706e62a5a6a6c73f00862a5c6a64a1394260ae26c5c0a31d5d361e3d68d469aeb0aac5f482b09adb0ec41684d6b843640426acc2171e490dee2b08515085e1464319820b1bf625140478415127603fc07d8d3105ae015c2bc8ce30bbe27ec0fe877f0cd20cfc1bd893d0d82177c467888d0ebe253c373878f0dee252c3a28947052224e42f482e910e60e440c383e3101a055c6d887de8007000c6b54d4f80063f626a4c0031fbd351e0018fd29a8b000c7ed4d1f80063aea689c0031d792a5e0018a969a23000c75f47d980061f62686c0031d550b5e00182d69a13000c6a74cfb800635b2677c0031a8d333e0018cfa996b000c6a246ab80061aaa64ac003192932ce0018cb49423000c5084c7d800631f2558c00315612c660018b1894fb000c53e4b2380062c8a528c00314a1291e0018a4694ab000c52a402180060082011c0030045292e0018a4a8087000c0214a178006285a4fdc00313f5286e0018a1a99530a6c14f85e9021a129c3ed4c97830a179c10d829a977b0c345de4c758d2e19aa637c74313c131b619e8c5d823203f262cc30d1b0d31564e8839d130d31460018fdc989f02341888d1e98971d5c495405b80061e8c3d08347028a0f3402d4c49800627ec3344c458a72150c2af80b09883000c1b983710652010c249857e91ab000c3a782d50c6223543164c3f89b230f62828578987302c429e8501012d30a61e48335049e1eaa520c145148130861ce878c9837306c4e98c1d8eae26d260dc7530eba26ca60cc9cf0ea6274260bc28b181b081c19d47f18fe21fda604c9750eca26c2603c0031fa21dda602c0030eb61d7c3a983b112ee35b44b94bff89aa125a534c64114d12ff60c78d4a97f71c0c3d54bc5827603ea5dbc75b129d2ebe0a28b66975b18dc3164bab8eba253a5d4c54d18a12e3e31c862c970f113429c48c98c9223225bbc2ed12712d9e09e857c96bf1d844a44b4d803e078a59cc76512852cb63ed880b0572069c0c34b2b86ae40943b944ed89da108c2304b298eaa2522585c6f30f412c263af893a874f1d6c4a442c1874e0b02582c753129d2afe10e8280956f05447214a77836a07a252fc22b06692856001849301ee28540214a2d92de060c4914a0582820f42480c9750d0225ba47ec9930a8f10942a38c3e91f3252c7d9894691eb15e4478c4cd095a13fa476c3870af106de0db82d091cb058c0b2811b003e039246ec3cd11b923862dc86fd0f41237637f87a291b3095438448d58282292a468c17d19cd233600f81ec9193007c0f548a784a6013a3d4c0030f511a3e14c868e910f1a045f248478a023fa2383c67f1d8118ce0018117008518be319862e8e0b1c1402c87068d1f001c34745f380123dba29bc009140914c60308e208a431d0468444cf913a3662177c2ef18e9) (ReplayFast.packedGroup 6 0x434e14482aea1a328b449d50cf85c60a72866c96505c6253a865c97312de28dc4ba50c986260ab24edc475096613f24eac9d513b543161448b0ca15742ac85cc75f0eb625ca855ce3f12f13ebe3a68fae98ef26542a689a2887f11d4259843e8ae705f42f4433388d610ea0edc1db0ae6431c02790c5066615cc82983290efe076c86390b88667076c2b990c7009e093412a850318ee17642fd866919c6414c2bc833302321dfc027824d0bb2095433485b12155431e0a2813d1501430613389809a3b347486089bc98ef31dc862c5df215931de02a85730a06414c07d90a3007e427c21c457383b615cc63b85d90bf63d4c861804f01f205142bf8ce30926081c21b86690c72190c38650c38526094485dc20102f53d4e1e483cb009d31de2b981db082a10f41c3843b0082022463b8145009e00ec1e490bb1ea543064e58673139d3d4e0a2804f0792080401d85a101120a4c1c790bd15aa43040bd817d033e192485f85e91ea61e32860c73f0efe0ca42c050bf937e273451b89d0a17b022485350bb84020a4c2ee864102f6067c56a90a698ef022463b857f01f242e602783c9214d42de3ad89b8a14f41dc84045738ae61cfc2f7843d070e00fc84acdab0af115ce0ed90a708d611dc2b985fb0c72191c321909519c642b40278145215a013c0a08540a167357c14e90032166020c85ac957144e24a2859c903144e241a858c96b164e2422856c255049a19a284ac333215a05147d9804f0076199c126817b0e860a442c081190efe4252857c937129e0bdc49b89c7144e2592856c57f01ea013c01d824d02f61d0c2bc4573887a0e1c2b9803f01f614142c050ab9a4e4202854c5491351429e21d84370bb217ec01f84af06670ccc2b9c145027a15fa199c04f007603ec12685810e8605ea0edc1db066615cc23b80570a063b148518518a14b064402150a3822e03ea2b9c1db0ae60ccc851850300ae01641ea90318bb20a4481850a380ae076c1998439007e03ec76250a1831a05ea2b9c3330a06076c02b85b50af23b1424784d501f6045c2b9909f88ee146284ec5e512dd15ce28184390bb215cc28c509b8e8e18d40b987449d3f1d140bd874b038915ce3f38bd90aba0a44058433383b6016402b83330bb217ec2b9848f09aa125426c84d7086e11dc23c86390c8e190c74f83d5212f14143a885389a8335044bb876313953a7e1c790970efe344c44283d105223a7c0bd81a105960b0c57690992006282c4c28949126235f44b9500392e2260c8018946a13325d44c3894b1bba246284bcf3d212b3504849c9cf139624d44b189c521231b0c5e54f3d8e960ef479e457b8a0a30ea2b9c1db00ae01642b983d50b5e15ea847ca7d0efd42261ba908786060aaa2bdc0570af54216693907b8ebe25da2bdc5050ea215ec07d803f086e1ede23b846b0a7115ce19985fb0bb2076c02c8057071e16d4166857901f61d0c01f803d023204543bf843708ee11e423584750c72191c32184e10dfa08240bd81c505960b0c1de80e71a82273c49a89891d26246a199c1db00ae0e1c21e803f01f616bc2bf42cd8b6a15fa0edc0590526076c2b98ec50a060ccc3db85d90bf6191431b817b0e8a0b340e24d35830624c23dbc5731d8a0ca43bf907b09ae022420a81db1a6a1eda83ec75320f9420e1888fc0a0f7076c2b98ec5065234d42818579092a10543bf87b78f6e34de69b89d29ea726e436a89b69a6b140c2da908b091e135421c8477187515ce2d78572997f274c7a989a88ae741ec2b947b7a0ee41f22b9c1db0526016420a843d070e10ec01f80410966022423b84790c7a192465f873f211634d426f85732106067c0b58ad506760d8c3db508389be0a4c02c90870efe4214841508785260e3c19f832702f6071416583b105863b0c3db80e715aa41bc838c75b130a25246668916a0df421c4a74d3583b60e1c8458415087a00fc21d863d0c9232fc39f808920e215fc837833306521b0469a817d211134d6149908502f6068469a8611211b1d4c4e24d359a6a274a845c5b50de641ba844d0770bd226f25efcbdf1261421e49b8bdf137d420e83b90828f6f0a043db4d35926e26fc69a8be5129d421602c805705560ac404b8ea7060e0f4a841c9bd126a2f7c4a650778ea6417e3aa89cc83b7076c149805720ee17642fd90831d8a140c219843506660ca407b874502f6010c3108ddf20be08c413c8650a10716bc83d9076a103274c83ec75b139541ee2fd85d9052601642828c4d0e8a15e42be874d091e0ccc21b817b0c8e071283bc1db20ee3b14194907d092a1dfc20a907aa0ff24cc4dd8be5129541f683b8ec506521dfc0ed8415011241ee83687531a6d41e6310817aa0ef0e1c2828cbea0eb1dfc3bb83690f7141ce15582b10626025a0edc5b503b641c663b848f1b7d31de2bf83290efd076e14990710bb217ec63b8ec50a0610cc21a8333065203dc1ec865102f6010c0ed823098ef41c42fd85d90b6a0f1c149805918ee2af48398647038a05ec199857f0afa13647805073886e12bc61e50718b6a41c4194857f1d8a0e1a838c5b518ee2af4326864b20e216d41498ec50a0610bc19980f70af2010c26c818b0f4208c439c81db02f541c620a8387011241b468e87550bca26e255ec747157941be2bc8503087a10ec259846b09c141b64e789cb146e))) (q (ReplayFast.packedGroup 6 0x334c26e8454987b02a4027423183fa08c2476c7590f37248c4b88bcb12a111e62928744859f11e485582cf11da18dc23c879b0eee17bc3dc908f095e199c33681770c32332a167c8ed08f21e6c3bb877f230617bc1678645187a10d48a5c77723021dfa167c7770efe460c19f85fb0bde076c3288b230e4a34a433484af21c2088468985031a1205c408c811f0afa393473589791276259c2ae8527063e2424167914b1999460e2188643230329f43dc517f81f615fa8bec075056145ee4e889cd138e24dc8488964a2f30a4416c51778ebe25ca6edcddb12f12a162828a84a2eb25dc2c9896aa2e704ec2a151718ebe25aa8b7c75f0ea625da8b6c08f0a313d3e24a8f4e9aff0bac6bf516b929e0bcc4c54dc99b92261a8b0c289060a0aaa8adc96b0eb2269a8a7c5bf0e3d30f687084370cce19b48af803f22c2015c386479ba1ee11e63cd877f0a0a11e461e8f85216142ce4ba8763139142c62be85810b6a338a23cc5050f361ddc4fc84790b6e453a23cc50513f223b43cd877f067e1ddc5c590fb0bde076c2be89ed0af204642578bc50086344c11080fb189204d43c78745052211e48ad4ec5888627ca23cc47708f210cc3238d031f62038485890b31b563b145938907120621ec48551698e3e085438c479b8a0a1e6a3dbc0f500851e6e3cd85b70afa076c4768c3d027627b402b87b70866456e22a87e6987b16dc02b8ce318793bf62db805703b63d2c39d8efd0afa12bc67186e722893d3618b80de822b045407d479b83b61e6c39d8d411e9a456a3cdcd4113f245ac8b4879b228d45a64fc91690f1e451a8b5cd4113f245ac8a789f903b6459c3d5516b93f2076c8b387a2a2d327e40ed87a722cf1bfc02747b78b621d242bc87b721c1447e858893aa18317a42f286851f4f3e9c0c34ec5930e0e444b04daba23e255a698c50f021e142a68cd0c1125923b628288ec957f02d402748ed91da2afc68c80571c46338c249877f14fa1ddc3dc88ed1a32388c1c38e2708ee393403a805719c6124c3bf833f08f2344c2db857d026a04ec70e837b01ce0b6c14e4d199b5623b455f8d310c9611dc68c842f1c9a1ddc875908f21461ee4762914f8f2a451a88fc39112f934c66d58abf1a62194c23b846b229d346621e8387007e34626d5cabf082a447c6d590bea2cb256c4af8a3712c1447e476911f0b6a338c2c08f850efd458e38180b491db1414476516181f6383c26f857ea2bf199c127866ca2bb0b8c17c8906a2931d7c4b751438ebe25d2656c75f12e123b655f9149157e35048a18d310c9611ac23a8cad11da16dc8adc04f22b31bfc8a348ed957e23b48a4c4152292437a8abc18b02f5455602a870ca2a345443b951538dfe07e4334513f82f6068430889c50c223fc63ac897091db35042be8579228634c455f864b08ee23b4217847903b6105428c90eb227e18cc36086650cc6062c7f8873d02f606848a48611138945268a491518eb224028a4c75921393fc609d81351a561e9470e8ff10f7534c63208e27087244bc2c0803f1a6127b63a389eca287350455f86530c9a11dc2359149085e076c20a915322aa454428c8d2b012618648a151558bb633147b485b70f2a01b4334824b009d454e6a08abf0ca6193423b9149085e105428c913f0c321bdc6959151a1be39ac480896f21a217aa8a7c5db0e9a44642d986f10cd205c431a51498bb633141c3866d1c46383a89cc7ab222a15e2894c1970555445626c8ce29b571d7c8654abfa2522afc8a49139222a192401f84af1b5644ba8a4c73f0a0633641c38d28a27344a489c8477157e3364591877f0e4a45242178e4d1a26047c6e08382a29b259c8a5c39d12a145261c38bdc957f141455f90f6a28f177c7078668a28b03d48a1cdc1008545063a88a86a27b15e489a8580a273389c32786e517812afe89486e703b627e489c8475157e1ec43d387330b6e09dc0274abfa272192423a847722521b9c89e87390cce19a424983870a3244fc3c8873304862afa89fc57d1b8218ca89ed1290dce44f43a08c60a27b2a1c894513ba1460ac289cc5b1225d44a689490aaa26f0b440de804ea26b04fc851511f8af2447c1c351338aa625a2898c96f072e2602897ce270af144b64bb8397131144ae0c1894ca2532e2c6a0512784ee1cca892c5b5224716dc027512186ea420c6638406a1e725dc49a896313120bac1c890f2a23f15e4875805719c544763d68d408dab1b5436586c513811b564e186d51391446e1268247046144663a68538a22f256c1718944a22b19143248438a2271d345e851119d421502887c5df17a1443602786e9092a19aa885c5af009d442614983d8995b16d437e8cac8af716c42bd50ef851643ba6f3c7591bcd441e1e0804ea20b0bac51351038e962a32880c96b0ebe26a287fc75b1351434e18290d2a1fb0dd482d50898512422287dc7af163143e618390d2a1ef349c86f4cc983fa013c2ef8cc8a1eb1bf402750f392c627145138934a1e329241b88373064e010c257866ca1df314415850ed93f2013a875c5030af215f471390a3213d43a614e894ea1cf25bc3ac89bca1cb09545ee50e392f21d644e9505fa0be274a6facdf5129d43862578436a1bf379c4bb488986ea0ac2000c001111143764e6867513a1436e7358978a1b30d0459350d78eb6261286ac05907a1) (q (ReplayFast.packedGroup 6 0x3f663a989c51332273c761c6cb16fd1cce1b28223066913de18b8695214d0e361478fd8859b067c3038195033e181c322831702d6064c14984f7059a1ec41c680f7067a1e4c66542cd82d63b0c1e483b706523d4c14082cd0de613343994ec382d20a4c19e80f701f20e3480f804f0b6a3b0a80fc6f504ee095a27bc293033e13dc19a833b0e521e4c07b8745008615dc25c4b0b8b6a2c2a761c6f30f4d13de149833b066a03dc1e483b71ea6010c14086f309ee1cca18bc19f1d860c5c2eb8607203e29241b980432067124c044501f84562922576c5d70e4a2db218bcec320ea176418b45358a1a26a218bcec3033e181c0be8ad502d60c5c4a7819302d21ddc3bf87290e4a1cac19f83731efe010c4b284b9091e3f7480f43178c8a067c761860715aa05ac5918643004a0a4c0c981690eee1dfc39487250e560cfc1b980430972123c80f838f065232042b88a3d2066149429a83170a2a2bb4838501f85260cf412b901ea2131d6c4e04ec39d86429c2eb82930112081c8848493092a19a40c980430e1a03dc8568270a2130224103817b092a19a4129870ca17b140c28e8f8f0a293b0e0cf8645214e3b0c2eb8c310bae3d3476c804f01f209c41c783c5215d3afe1888ebe9d87429c2eb819f18623b0c8534ed98dd63b62858d0ad19a93b0e8468645033e175c7a68ec30c0e24840be816b0ea619a449a894d12c61bac0d38f7f009e0ae419f80f9071e0ce2845c5430156158a7a8c0670a853d3624a8f509dfb0c0448d4ec38bb240d2310c5490c412fbe4e289351312258c5f7894c871b08ac1c64eb593363cac4e84d399a72376a74fc0251e99388e278898c9c1324a40d38956995706c48ab4bdf8aa626525a2c4f113312a366eb83388497093c1258f7494bf1d445464a438eb225e251fc2931d6927fe145874493b70cd4121840293b33e1489d46218aa626322fdc7471c1117be3ad8c21130915d64a0818312510b3e4a489a3130a3a3448b41fb93b20ba4175892483b7134426f8732833f067c16781db03f611d6044857504e30a4c65541fb833e0b3c2828eb303fe15f407c8579092a076c4ff8a430456177c6678d4b009d067e0fd8505059e076c1388da90b02388c23a819f0efe347c19787250e56442c23cc1b104ad067e0cf8479147e1054837875b13722f7c4a44475833e429a138c19f059e0a4c28281db234244820fdc2cf033e46720efc1b305a2077c0bd419f88f2141416781db216203e42f7819f0c92389c845804f0dea08040d8827504ad067e2f782cf0a0a11e40cf8a3f03b6193c23a81fb171642c407b8293224a1bd410083350bf60e3413882570e6605d485e45fb8dea1ec489341fb859e0a4c28281db2272448439c81fb14be276a2f7c479033e192c23b846b0af511e60cf8505059e28fc2f785fb052618843228643004a276c77e8b230efe0cfc1b883731a12448476190e101361604711832f02f606842d7829322460c5c23c80e91d3e41c45dc8b45129244244d14efd833e17bc2fd86210c8a276c8534e9f929e26a4593891c93b70b3c28282930e8a3bf474f85b50f22276c8c64e9f852615e48908ce303f6016474f4621859e18848ce51218af215f425780f7008541e64af839d1309188616785050bde0a4c797419f859e076c0cf8cc51ed60a4c103843b809e03e419e419f8a0a0b3c51f8621233e18f431f843b0872414c020819f05261774890877f0e8a0cbc83c51218a0a18848cf863d224244ba8d2c9b9129224c44af81831efd467e28282cf03b6467c8ce51a389b6137c31a51a183f60cd41b890a6a33f1d1c2d89138a33b41d48535109964e245a310c505059e17bc3109053086a03dc0219109214e466e1b8877ea33307ec0bd46218c720b3c28285ef0bf643842c0910905261d1431090a70efe0cbc0bd518f8ea6273a895c9b7146e27026d9d12b1269315662a89609773260c1ce895c95af27244c28ad7126128fe1678ad51b66140c51f84770a262ee4713918f225d465e14583632105463e04491218b62429a5dcc5fb086a43ba51fcdb30a06146404981db059e2b5451f8bb92332389c14585dd01120f648534bb981260a2c2f785fb086a18dc31d8bb907b23524628804317d21ed419a8aad043a448251fc2cf1b66140c0ed8ad515e214640498a3f231e12bc21780230c9e388c8cb919d0112422c853518f8516463a51fd197051617bc2fd84351a12314451f51978516465c8cd5199851646628cec28b031a013c10081b104ea0cd415381e2a337192c8ccc42f231d465e1458435231f314451f80429b670b3c14581db231e36cc23b843b0bde11e628284790af146562c989a2a3271d4c4de518d809e42ec6a582450e65448e02781bd217542f63c887449b6736cc1678ad50666076c8c780890af6429a6d9c5fb059e076c8c78ad5217a36cc044828b0bde18e421b85fb007e1e0489190a6a17742ec02751238e8e0f643dd8a570f4a382c38091228f030a2c1b18ea70f01418e3739062a17b0b3c56a81db231e463485e51918cce457c386518d859e076c8c085fb051610c4628918ca31f0a2c257838718a217ec8c6c335155a43bc0fd86328387070c168518b8a0644f48298ce32313015c8515187930a257c4e08873126121f64db892f130621f44a3518593060e444ae51838ec6268a8c0c7490af6) (ReplayFast.packedGroup 6 0x8544a68db305ee2f942f48c97053e0a6c253810d1e0d08564ef8efd042941a63a88f48a057155c4634dbd8caa1d4c45188fb126a26248dc8dbd129a36cc8e04dbd926a262417e88fb1186228c14a912d13be246c5da81590aae387c1f181111b792ad655a908c9fcf1a6424984fb085e12e255ac3170c9e01e43a98785126a2f2c55a87ce9e73018403183e691170f9c628828b071e37c23e7c5a11e72258a03ccb9b0caa0c5c327870f00f223bc44e892f136e268484687690d2e067c8db85491ac641a44a3818305ee3f9a03cc079062e2e6c32787cf0d2e067c8db888b0ebe25bc734cd9b205532a6735896e91171a5c0cf91b7195224a42a48d6320d2247c4458b231249222e2a488cb1156222c34b87690caa1c3c7db82f3192e1f7c43386910bca179c29b807d171132a634b819f236e1da432a870f1952238c44b9069128215d473491c197ca0bf414d82ef0bd20d442538d9ea0d31a5c8dd4ca98d2e19542a48d63235a32a483451bd897a183a834c7690e1e46ec8de8a731abe24f464b81831d122f92654d1b9235e15246b18a730ebe1da417e8ca91f6e36f41c7839d20d146de34b91b6a37b1ecc7eb5069a37624ec49c828f03bb37c40ee9068a377344c3bf47cf862e464c3e78079235a32dc8dd8b9b210a1d4c4c485491ac646f417582f712c625341d891bf86c62aaa8dec6550e1e46f410a8699206546f6451894d1b663f9e5f28c971d11085610a8fe7071e289c4b151bb80f20c5c5cd864f234246b465b91b9235e29cc17e83d70ea632a44a685491f6e358c6de912d0d3246de24984fb097146b66b8918d8a92238a6dec75f0f1a467c36d8dbc842b0dd4145821513ed44363a988fa9f4b31441458df1866e085619a80f7236501e618b8b9b0c9e16848d68079042a14148d48cac842b168410a85052352218e3af8922842b218c17e82eb06022c8c10a486390c637c4734cb2312f937c628285a11be2141434b85a10ebe289c4b58957051e3acc0ff837103ba0cec1e1813d221937c61c78397073a25ac4ab828f03ba3aca6c8c1590aae41142e9849f0bc9218e34b886300c2018c5918fa511b5218e8dc91af08ae37c40c085e9083e16a42d58c2d14ca11248db4079a11a01e43e7c753126901e68d685a1062e2e6c327807905d60c043a989631cd2246a10ac5a112a639a44854079a37246bc539865508ae1c3c8c6875311f6269c4c485a90b5615246f883fd005e00cc4368181042a1f3c2f481d703a2107c00d81a1034e218c6c88963129a01e43a882890606143416a85c1013a02fa6f8d1b9235e29cc2d48df0a31b46e48d78a7308ae1d4c47d89a70b5246348cf8df0a373069436e8610a25b0e3c8968c51155546de3c2860ea36b12a42f24fe786ea0a241d88fe7066a46ce0ff8042a3630cfc55551af8026004430a51ad8b420c5c5cd89b7125a464c28291a912de39ac591898110e6256c8d5c7511a5546a634b8eb303fe0dc42ef829315563d3476c833b027a013a8d3c49309712e6e5cd875b214e3904393875f15aa25ca8d0c41517aa067a6deca0f06c236f44f7519f9ad621b28c6c2fd0b5616a41cf8df1185a21b40c0821504361f4c0eb8877003537c62d58df08d17109c34585e49a0f055c2e944c389863c0a245c55701891046208848a97370c5c38790a70ed21d6c47988bf113e26e44a4893117ca060c17b8671033e17a45cd84a7134632a44c287b31d12369468389729d130bdc34888670fbe021414f486385ee0ff44318c970d2132a60c182f70bd2107c5f282ef19523a2414f4b9b97363c2a8bdc08506a20a8289ccf0b0ac2387284bc92d1796256a79cc55b212d2e160208f3895db25a42a6896a89430bf417f8902862f2e1425084f715da175c34e83170c0e06540c790da95db42ac5c284a115da2c8c4e889c7139a1b0c18b8671152e03dc41b917b0c8e1c64278899a95db2e1425084f713162bb42eb869d062e181c4bc817d032a2d4c4a74aed970a44e4323899b138e273457689d10d8642ac18b867116fd44e65c2898b15da274449b8267138e2734361871b0ce244e25c2c4f70942463434e85d70c0e2bb45c2816b0cda124c8474b858d3a2e128c6d0ab09420c5c576869d0ce2463432386d50eb646764e48b7f132946362508317152e03dc576869d0ce21b548c688370eb6435c4e48ba71261463636a875b22af24c44af913b9796270289cc31721552bb625086a7062e13dc85586a70bae181c5768776a1c7063c30349df8ac2277a686c19b0bae343430349df8a06277a237c54308de14f2857c93f05c625527ecc94105c6255a250c4a11fb2438a52fc50514bd407e28180930a393f662509084981b0bdc18089048bdb248c175895089ef17dc0cf44a1862e17b4853869f1a2213dc81a84a089ef03dc1458c510676198460644a1862e429c68886a10d3e13dc2fb8fd90c8e03dc0818671224e407c89c88ff114a23144e98937131642bc4a7896513a2099c1a981cd18d60e6c1cc871b02fe130425087e4a27341c42d09122a03f407c3a9896317de0e744c44fd981ee3f64893cdd7181a198450c4c0d8b021d0c60651259d6615fc3a1866106753f6633889d71fb2274c4c5894f06a63dcc282901d0b2626a2891c5051d653f663388fd8a0e330643a989c512c626243658c20a03f274c4c58f73129d)))) (q (q (ReplayFast.packedGroup 6 0x26fc1948649133626a413d84c1164a1c3c3b485a10812296410c88a511fe262c8548fb70fbe219c348865509e642aa194c4c1164601e418b864f137e468472e807909820ca419590da865301e44c583170982193c49b82fd135226fc8d084570ed2229447f870f09e6253c837818317ca0ca4253828f155a19545208e89071e467a556c93705fa39a46674a41a36e0772279cd47098309ec03c89d30982349c4e985af0b66013c1d990770dd62ad2260c079062e26fc13d84c10c92266c4e9898b09e64684520894f22d60d4c281901c948319244c589bf0b42266c2a984f30a0640ec48e82ff02b2174428a8f0b0a4a01d4062845f1a5634da279c5531352109465f44c180f2274c69383170c9e01e449b89d3098213cc4df8853a3423972279c27b062e01e44d485930eaa2734279894f05ee2f1a279c28b06c629045ab828b06c6290455683b32215130618b864f08ae01e449b89d304f616844df89c7114a23fc387898b05fa468470684f3098224744ef8f63129d13062ab8bb502b2165c2cc84c10ba113ce2d088a511fe26a4854868b0b263edc2e584c1941e214c27984c1237931de3d9877d0816057c5584329937e24dc0c189c70bd2107c46288ff065109ee63b8b2304f545ee1b490aa95e315845784c7d8a1626a25e3c9bf0a92253c5d2899b0c9224dc5f281830eda0a6a209c3b115550ca64b28a671a5909ee03c8317137e31dc8bd8329067e104c4a7916b178e0a7449b807523423c2c324899b0ed2229447f870f135242ac32a8c7d0b2209ea209cc7706520cae19590aa865345ec63b8079062e271c1948412a17b05f40e6432998ee45ec1b98d9b0d5a067c1b783170a062a0485e857905ae0cbc19480f90c9e123c392872b08f2013a209cd9b0d5a40cc1b7916b0826262a63ec9a912f2262c4a7834118f945ee63b8ed58ef61c9c3bf4413929e26fc4e68707118a229447f89a916e215246678595168639a4324899b084a143c282807d0af2282424484129cd3253c4df893720de060c76a4ccf8a9227344df8b71129e1c1c46288a511fe333a6a3cad50e4e351a667ca1d174a266c324893720de060c20f917b140d31de03c89d318ee349c4e98755139a39a475d869b199e2a028ccc293233139a64e9833f135239a433890538b261dca734c9d30eaa27347f38cd981f2320263ec94f22d6321414d899b0306192449b4c7780f2274c6938c7700f2417a63bc20705262aac19d813d16af03dc5088fe695db093419b41f783ee0cd2394ccd90eee2ac463e811920a63c2a118c17d054101e618b823116ae01e457690b72156192439485031646351c393819f15aa1dfc19f875b130a2524179901c8e531c3c2d087290ed21d6c53988f3134631dc8e14aed84620c5c85b823121562d5c18b80790c9208c45768503150215e416b80f71c4e1c9c28a8f0b15aa20a2576c6490e1e1ca43ad8aec988310947484aed94e61da447989a314b22c9410c8aed0b2a16446cf4aed8e521d6c64289a28e531d6c4ca4475883e34c2195c697033e46ec6038729234d08c61188b5700f20c5c620832b22921a5c8198e6886571a5c0cf832b0a062c8c3bf87771e160cfc394811f234e46ec021837116121d7c80e82f312cd0cae32a87690c921c3c195875f1122235c5768969238a25aa195c69706561e341c7847486571b0419591a989262fd2195c697065607740a28fe684f732145928a590b2a09ea195c7410cd20cac3bf4c4184622d5c03c8317235219248e386550ed21c3c3108a731ae21d7c620896912d6470e2128b2514b210248e14c418d2e1ddc3bf872518822ad2118c31716ae01e411885a1235314148d4914884631a5c0cf86490461471e34b819f0a062a042bc877f0eee3c2c24987250c6645141b890a2a38734c413d42318b421a5c2828231150215e428a8f0b092615748dd8e1c846316848e185050caa1da43878a7304621d7c4b4896b11ae47162128a59190a2c9469884a904f708646cf42318d2e3acc1b8827b0461470e28285450a2a18825abcb57214d32f61488cbc96af0c5c8c98b5721093d1e3a88f4696af2d5c55a82710e46333e07c8fe696af2d5c667838f0f1a1b042ef820717ea0a4c6778669092a00f43388ebb0bce16cc0be803b217547062a28514a3730a3c1d8912d9bae37c2893c5030a29104e2218412a247131c2608ba8999f195418b80790c921c3c3a988a311f626f44cc89a7199e15342128a590432321469884a91b3d2d5e5ab90a6a13f0dac0cb828b05553f9e2ef8f4d1df90d760be835c9dfb013c375914696af2d5c8424231831608c26dec01908cd36ce3ac896896af168418b80790c922d5c338869b1d761d4c4de8ccf93322c944d34b57a11a168403c912303fe177c0c582931b822d5c0bd4ca99a261dea5cdc081017d2ad62ef8293199d08563a882d080f30c5c5cd821500f21a5c8c94079842a0c5c3278b9b00f23f9c55a91bb1cd232a255ac3172326085618b864f173601e47f38503042a1a5c0cf877f2376145478585611f69085618b864f173601e47f3870f156a08543388a111b6636f44978be5128d36f618b864f1b6639ac338909f1dfa46846de509f92762f944914efd81ee449a6d9c503203e024c84f4215a11a2e6c03c819f156a0c5c3278fe70e1e36f41eb90850ebe1d4c45188fb126a) (q (ReplayFast.packedGroup 6 0x1d7c83a896e8e531ee43af896f074e41d223bc4890b010e9e50d877a871b179c29b85e4806300c488481df006201e465b83170c961ca423b8947122a270c3388c03071a214c4d0438d8d4a27ec17c89c3113a22f4477875f12e2286c07b877b224a1ee42d0838d12ba3fcc7878b27179a085c6e64031862e01e4326864b08ae1ca423b8cb70ce2071c66083a706d630542838cd10eb600c448b85e5158a0be40aa807f0aae10340628429003a1f544204c1599a230542ca8ce8999f387428c4cc1862e01e4326864b08ae077c3948cb70ce2071c4fd81031982333c668c6cb14e6179c2f28e7b0e323594562818509d200d4206884b0891333e03c83170c9619340e381df0e5211dc65b867113f6040c66091a10bca397433889190bce061417c88c1114223dc4fd81030ed226948a184270a6e0c8450d87df1d361dec41687b907ae0d7a660c94b1bee233c44685e70e3636c41088fa6996f077c03c8c05183341d48554c15874e30545978ce8982b1d6c48b4c05833e077c18b80790c96301401f8493234e13d48c8873f20ea4252602c0792296077a5e3c5051f0a15f2598c549121d2a762ab890488f724ec17c890888ef0c5c03c864d0c96077c59884772212157c18a801f0a0a11ec35189fb02be03a4073808f022e2a7460c447b8a0a0c5400f877f06d229f41be84930b0244f45e280e488ef0c5c03c864d16620c54325801f182a11dc3388cd088ef077c598847722f61dfa23bcc15062e01e4326864b03be2cc418a801f178e11ec23b8ca103423014338877f234e29f2602c6cb1982179a5e3c31700f2192c0ef8b31178e0da453e837d0006124c0cf84b909ea464439f9094978f305418b80790c9a192c00f8c050ce22f1a60cc4ff0b0215f41c38f1a982b0c5c03c864d0c96077c598872906d60c5460a836914fa000c249819f097211ec27a91910e7e1ddc89e83fb160130562af8c15062a007c3bf86a313f6057c07481172342183c220847f153a13fa60ac55f12960c5400f877f13f6057c073809d177a1e1c631896096632cc48848079062e19343258b3106d6007c60c86710abe2f1a602c77f03bd2cc60ef8c05182a30643388a1b166232b21f5c50307d52cc618b80790c96193400f8bc708f62cc260cc0790f721ddc0ef4b31803e157c5984c15980a077c03c87b90eee286c8a14c0583be01e406d4bc78d961c642718b318d9646845984bb193f61dfa5abc98305e6251a394c1df062e01e43268729155b0de4187877f16a221e2520c37910f30a34155472983be01e428bc7b9180e2d84855436b8eb627220efc1df062e01e44df89d113a6271c326851706d6339c3ac817d12f21ca4853485d90f23aea394c5df040e0a4c0bd81a1036618444b290cd0d820ae41c78cb28b3b1a042c9854919ce143414c877286d727444df89d3061e339c0be836a8a2f077c03c89d1062e26fc4e986810c96262c2ce894f22d60d4c8d08f730b260a744d480750a06156c28b459d83be01e44e88317137e274c325864d038e167448e91a102b21a0417f8f91114a23fc22b85650e521f3e72e89a88e530bfc2ab86810b2614ec3458bb516861f6c6f5885d0fa616b400e90568b3b077c18b89bf13a601e44e8864d0626339c8d0817d207626a42c985491e220cfc51982b28a771674435436b95c2349a0efc317232601e43da81df062e192c32687290a7630641b5875b0ea6271448d894d13961b2c65082f90f1a0684842838f0bbe2aac1038293067e28c40bd436ba11a1b2c3a9891b129a0be42ab8ac508820dac65b80830a1e2f3459785e30b7e1c62394c31700f219343258c190ea62714365801f0abe4684562844120fa421423f84e311e21c6433880888a7714ec60c908d0d961e3483e9085071e46fa29dc53b231e423418782950a0a115c0e386cb0ea6228c46188fb123616a42d591a11b622b1465081a10f9e258c3948e5b134d1f3e1448751180a0b42394c1a91b9a30b40178a652182107c224453b803e42342af85a10a0a463c8d08ac511ea2ec2260c1b1200d0856103817a83bf01e418b864b0c9a13048c9908d0ea6273c4c486cb042a25341798ac520f6110483e836b20e21e341c7828f0ea2177c10381de86d716843e787890ab630542a042158ea6273c365898923422b14650907b13be11040d0828b20fa0dac2d082150f190dae14585031d76010484f836b03fe3e94182833b027a02c42ad853a89830c5c8c9831700f219343258729211a32dc3a9907b139e2b143658db11312253417988fb1186228c83e8db9192e2d0c22b84c120e2177c81a44c18d9636c42a485a90b560ff4260825f229d1ca684687290b421d4c4e789890d96328483d878d03420a2c10a47298ea6273c650907b05160684282907d1d66065c0ff84f38bbe05ea260c50d0a16107c22488451096210c3e6825f0e361f04342807b168508561c7839d12c60c1410a432b845642c2194c11b023a0ab213dc75f121101e62608b2300f2130419585031daa0cfc3948727033e09ec4a7916b203909ee260832b1daa1ca4393819f1e161cac194864904f60aa404882a70b5e16cc01181e30362013a195c07913160ca4324899b038e09ec2d08317137e271c46288a511fe26a4854842514b22c947db840904322d0c3ed87d30656253c287807d01063d5a195c31700f2) (ReplayFast.packedGroup 6 0xb2401881af08de0b5c3c7857b21f61e747c250078ec626127f8c2cf1d1b1d8c2fc4a4192922d4c4c245f992d624ec4b38e8d121115ee0d780730cbe11bc27b82c904aa18742bc84d90e12229c1248647006215e4033857d148215ec5e2856301aa034c08c81e30bf21dfa7d2c4d909312a7e54f877e9f0b17c43b191869ec7270c4c3896110e624ca7abc975124636244b342c9835e197c164846e9e97056448b4cd38336434a164c03121f61d24669857d0af229041648bc51e363d2a164c74919a60b2451e446f8a0a11ba7a6c8d90f4911be039865f08de09540d78f4d0af93d464d2898712963a3448c4f4b807e1262602c98505d2257a237c0730cbe192c0d7846f00612f1e284829c88df15f43a4846f180a2f145e38f4a9e9b3e1407d8f4b99361dfa78dc05721a93c463a583cd0f5530163a48c0519a52cde4a288f9166e252a32fc505035e01cc32f864d0d3a175c27b860702d619b42498f01949215f411581190085197e0d7865f09ee1a742eb90e29b6f3c0416b465f8a0a00c432f80730c9606bc16b857d0af21e3c32d877f1e363e1260ad139224d2f5e27484c50b95197e0d780310cbe2c2e3d78cfa8cbf141432f48ed894a46d232fc031035e2f5c476857d13f215e424991bb13f6197c33080f5009e06c47884a058e9234aa476c031035e23b4039864b0caa1da43c185651616275c3a4846f19a6301404e8a05071e016415d895b12ae22bc469893912a636e41a0829d00fa451c338838c97af00c43a587ab079e0f348764b0f930e0d044a54b0b92de224446b896b1276259c3b3854905e6358c64b8db90f9523b6281857d0fd215e407a849313f645123cec5d917ad095602b80550e1106be6a082551616191c0d7803111da271449a8c150e961e3c3ce8b0f21e523b612a8b0b0c8e06bc01886c111da305612a8b0b035e00c437f86fd09ee175c282846f0e8a013c09d858302da196c30348ed8e9623b2585c03104aa13dc0398651161606bc37f86fd006214143a4804f180a115484591809617140c5858a811e1615e42498632961706646db479b889a15ea2f8c79b12e225d4361897287131d042f882aa835f350412a803100e606bc018850518660e243dd41af8bae12543378177035d0e263a48b0b19a50cc63a58f3d0f550956018874900620cc43d287a104aa14146028c3f009d088650b822107110cc66a080730662192c0188c150dfe1e3c78d804e9e8b020c7684f1b8a0a15f409d846e9e230a348504c1580e60cc4018874918293b560868efe982b30540184e898e121eaa60acc150f5533ae13c8400982b1eec5c3c3bf220d2c2e1df8c1486630cc46a047238e922e1a198c031092a1bf403980570662177c67546ab9fe22712198c03f22fd0b3637a83bf0f4d01ce19880311cb616c4198807300621aac74485d9059a1c8c7a987a68d5700c419880730de63a245858f010e720b3435580f70af93a2639385d9059939a62eb8f4c9cb71a9c5c54115826a04526d2c2fd1b4a3bc46dd8dce9c1b2a04785813d214532762eb8c9c90bb125442e4df78d2e2e2a65bc74919a52c3e58787a712c61b045e54331806232dc01885b1066121b633f886c866300c439280730662351c2828a2f0e92334c1e4804f1b9b1134622464f930a0d4c8d243318c9e00c403987250e56351c2828a2f0e92334c2be85790662019c52087450a7202c406a80d302de05d40f14dc1a32a272a6a3c74b1e89334651d874b19a101ce0188073196d334602b80590de60f443d34cb78a0a32da660c3cd0f4532de2d8874900f22c2c7a586f5182b013c602c5b1028204f4520858280e701cc88e803094831d242378f5091bb0f2455a48538e9623723f4d0eb0c3b140c2be90a30a390c5e1e5827083bf1cf4156407380621b9c039872700f316c4619407380e600c4373803f1fce16dc8a28c8080e700c403980310dce3702039c5df20c500c603c803113a20c5c4df89c70c9a071c325861d07ae01cc4e681df1352140c5208cb719361fa451b841516b51fa628185610a2a105485f41df93a2273436189bf0ce6231445288ff0a922e8456d90bf0e36107c1088269103e208450488091b4e28740c340738c3a0f5c0188317137e271c03c89d1118a229447f81df0ed2192c22b864d038e159432a8a41129e301433889fb020601cc42989a887ff023c1f540738bce06142f2838d084e107c50780351022208442287e915b609a438d87210d9a390c0768073014611241ff4adb8d9e184411a871a955b0a7c546c5e30a1d1f5e36787110fae27ba520c61d00620c5c4df81df00f22ab4326461d80620c5c4df89c700f227440ef864b08ae19340e3898b0f7229044e686730d8618744a7916b146e1c6420a84e317f211043e788a511fe115c0e385491f36247400f855f08fd18764e889cd0d8626fc33982950e5226a45d090bf0e361c645fc841f04ca13a430e4a41931626fc46288ff180e253c8b591a10eee19c44fd83a70bce17940818979068243a403a8a1b1e1626a250dc07d0a6d1ca6281877b0eee0dbc68984b7096244f47854031862e00c439490b69083084c1088f7e8fab0c3c0c68a408e5300c418b807903be26dc4dd86cb0e521f544fd86a50d4621043c6875f071e25bc0ee80f70e862b6c54648418b42141475991488fab0c5c03c81df0062))) (q (q (ReplayFast.packedGroup 6 0x44bc21a8f011bc5439e33885e521cd481618382d2a22b1a748a34fa59a3a3e92860c5d903261802414c829037e140c2d8857900ce15f43a4857b0a86157409d804f1d4213641488d47147a389c30e507f952e010c3bf822b0c0120a60df85030b6215e4033857d00b2015441483bf1e9a1d242bd85430aba32dc3d28ea1114e093c6a08c93851e324c0344fa58eaa46727a6c7af05ad20a60df85030b6215e4033857d10521bd43a4857b0a86157465b83cd1d4120a602c85b1037e20a43dd87491e9a30ca414c0590a0616c42bc8ce300aa15f478591270c3a045c1e482011fc620a23cec74b0f393a163a582d89c1b0a4c02782011ea60cd268fc7770ef61ca464d8e84988f347c3bd41bf837e311c2d88fa513da176c3a3850313f215f4706813d09ee482a7d2c1bf0b62311c28190c0988f1bdc2ed85b124262174517804e837f06fc62387470b62175428187450af244547d24c47837e311c83f5173836a40da83fccb70a0616c42bc857d246e383409e804f09ee481277bc5431dee14e20dfc1bf1a821d1c2d881bf0bba332c146907e837f45cc2d8850324561c043a381bea45716c49098503145e48ac02751738b621d1c28185790afa389c62392330c3645cc3f452338b6248ca860d12f1c1a27b283fc5030af2389c2be8c2705ae1ebc860861c9c8b391483f4fa582da3e942588606a46f140c2bc805900aa338c30e52358f420efc3dd52338e8e38343d550c1a182015c02084988bf71ec42fd523197e62662327c64f165148be14985dd07b148b65bd893e988f1d1c623522ba40a15e2623c503188d193e3aa864ea40b1d1c2ee9204837f15f407c81bea4532654913cd79126148964c88d791259488e1338b7b17ca24fa910cbf31329487e2bc84990afa00fc5e241b9837218ba838c1591225415e38090709c8b467438c871b20ae34647408e44a43b05644844ccf8a06333c54051d9809e229c8ec521b8a0644f428c52198b6a2af22fdc3bf0bf53f3637d8fcca42f1bec337521585722582811d023130906fe2ee8293009e3d4c38181bea4270f245fd4b219642013a908c989073a258a315c4db09be18aa904d2091345483e0ff869b0cd148364cb86c51329371e6e389bea417481c01d8a4b0c5948264e49209137110ee318862b04a61c2a0dfc62d037e05c421d52098a8e2652903c631114e18aa902c4d909aa18aa846c62d09ba18c263fc57f18fe12bc8464ed98d2a175c76c5203a33e2592900c3b70f4947fe44f88bf11e61f928fec89b117623ac3f242e185c22f328fdc9cf23f32dfc4cc4aed95da0cea8fbc5d917a147d6057804ea3b7141429c853d00ce476a8f9c485090612cc27f51f1900e06228f7c5e70bd219c420a9034a3db19cc8c98ba7124d47ae44e88ef130624544a38f9b8a963e6a811c9c9132a408c48b4fd193863f4449751e985ba0b9448f51e792be256c4ae89612326255284fc987213e26028f2d0631295478e16e82baa3c3271c4df89d11336464c4e651dfa3ae47763ad9078a3b73a842c151d9849207aa57cc0ad15f10e9e1d3877695af26147a58ad6a3af1b543c651d5a2f646d28e9c4fb0e6d1aee01f803d0d7547462eb828b032a08528e7c607033e18028e6c34f1c85472e1cc825f07cd47262788fab0e3d36be3438daea38f16548e2c1550b9946fe8df85d0a38705442e851bf8f1a0f7438f4d079a0e283a80dc157203546de12f871aa36b013c8d3c3cb01f209c28d2c4950dfa2fd28d0c2c90535467e3a989629c73175c71c51958dea1e8a8c9c6c3105d463e2eb86952159461e50e838c896b12d427f427984f2066446651818862010a3e3c0850f8d3b966b18ec11dca283a760c6851d811ea63a687a8a1e31a7487850238aaa2e4278cc0611e313fb61e690228ab315647f64c4f86ee313a50dc70f14352e5e3a78b9691c31d2447050858dee01e42ed8f69068e1d243d085bb009e093433790ad096200ec5ff86349f370bc47cd4c1f82ae307a763c0052109370e73d8dc28017002c763437b95e20dea4edc3b313b53c660028f18a0471c0c811509b8bba426a81fc74d207d3af61458ebc942b198450a4cd18f5a334285dc293217545fe2808af0a2f71bfc46e4a1b8c16286a0e1c74f03852e5e2ee8b96971f17545c74f5f8e923d7a5fec5d917f931663a88c589a73140c2c04bfb8e8e2fea534c74d14d133be2ef8cee89870c8469c42cd8f620b3224ec49d0985275614a89d4a18b0c0c86249e38e9e278a781c49d1e053f1e3a38fc68857175421548cd862a23328aac71f0b860f9a89cc211043211642e18720a24b018403183e8a23b17643024de38d3a378a884c1510b9943ae3678f3f0c2143a636689ee8dbb0e7c36e878c8db31b64871c1a90c2139a634a8e68a0f7175c34e85ff20f6180286ac34103993fbe2eb869d1fdd4306850877f02320e0a850c4b10d71427e4c2882f12f513f639b8ae509f942563538776a11b12c42ff4d45832a3512845c6c10e3d421663582651e3141f63678530a0f7438471950719e361eaa837c117012d3d8e7b18974a0c725143398948a0af247c5d3893ca06b469c8dd4f85939e1b2c4e94a7180ae455250dc6d50d86273246cc28d14e1197e212899a8af7141429c80670af10b5e28182d688df1d2461987a5187e2362164c085143506be28280730cbe) (ReplayFast.packedGroup 6 0x1d2428280790c1e184422087e7188a02747a68995057613140988ec481a31d24282875517f2424c2208ce50fce14e405880d3062a03440f1840102fa0cfc6d94a039a3a183c2208c451f4a47ea44ec95701e62f2c49441738b62207c909917b02e5207e1e485b1242645ec190823300aa016403c91531e0236dc40f889d14060ad43a58d47051e1b044538b3d05b20b6c04e85490a0a02b42bc91f700020b3c7a8831f0912184473d81c70356204459b89811dca24f259bc819166e3ff47728912966f418c59b82651c09280e44e85b11b6e3c04282874923ee0f2465b86c100b216c48bd85050e92484c02a860f08821f9c29c8c450162479c84f864b01a603545e591d91262425c8f68932913b207c2d89153242636dc78083c922f6015402c8983128e2d5c3a48cb70d82229c44e828f05b202740568ffd1229227628289c1046625746dc91f7138622f4477889d136e2e8451b8707069a36c429b8b4309d2362c721481f80f216c48a992131b6e3c041e4917b0466015402c889711c626844d1894112fa26942828749196e0bcc36188a7049e183c30884410fce14e404e8545103e0ad40568b3d00d2243c18f833f1b3605640a981c70936280c1f4481f8d86183c22085390a8a0bcc45b88e3112e08cc02a8957188a2f2c15d898d073611141fe9145103e307a437c86f0dc1295652a81990085401e80389669e030f243d783690f4a1cf4780511580aa016437f9114a2a70a2c1b78f00a28b38a48e44db78dea1eb46db502991e240a2106c34307c20834192513f8d0a179a01cc267007144be2638718a1eb0e441748ef11e4e373c366860ea1cf01e48ad50c785d20ae27edc9c90eaa273a7eac7af15a53d364e48dc1244133063a58cc09dd725a48688a589d073a044c04e31862635126a7d1931f6e2fe41a68db10ce6107c274871b089209947ed4a0384ca280a667c76312cd2d5677585ca947f1d8c4b849d9a30625aa0dcc641037112664cb83d1964a26ea07dce23134901e6281849913f201e42d880fb0dce0f440274079893245ec02a85030b6215f485183eb00f120a602a80590e8e27b42ed920a8f3f2d540f347918186231a2dbc5dd00a116d631e807287ff0f2451f437b879a06f412b41fd8e960f340de917883f3233c73c88ca82e720a44e040fb80f238c40fc8e8301f610bc24c85b502e61b041bd91a707fe177c14681fd032244fa1bdce3101f607e42db849906f6013a0b9ce3101f607e42db849900f210bc2da837b02e6013a2dbc49900f210bc2da837b0866140c02a917b0dfe451c14686bf045a27642be45b580f2140c7a691bb1a262bc44fd8093051a0364203c2b1055a063418e41f98b6e16d4027849900f238c421780fb199e16dc2da84330a061bfc8a38d2b051a036435f8229045e08b47ea87910f3e353c57881f9056205842038be8999f140c60387911a551ede0d087b70bca445a3dbc5e5057a256a352c9bb122624b468c8877130103ee24c85b101f60dee28187e281f701e471885b11d06126428180fb06f6469c2ad8c3b02e6110487a43ff8f6e2a021bdc5b100f21264281837b0e92156c29e80d901610dee03c8e31085e0ffc021843301f6105424c91d521cd03ee03c85b10932140c2be8f4d01f603e407a89fb01b21dfc19f837b1c3a0fae2ad851886f7140c2be83eb06f601d44ea829c81f7140c2d8857d1c6201e4217849901f60ffc2ad8cce81f7010c35280fa9d0701e421784330932140c3a389ed0bb61bdc4fc90c724163a0c55f50e78bbe013c8739152a1eb1b04876c60f0d55414691a87aa99571b0489f41f983f2177c1468caa9fab00fc01e86bf228d34563238d1496ef45745bb89048c3b414430e4fb184aa04f43d54cc3862a330a794c1951fa9126603c8e31085e16c428185790e4612620fbc3c903ed3c061008f289c63397403c4e058d862b6c0f886589b6725347bf8962982b1b0c5aa4901829e390a414c7551389187639487770ef606fc11786b88af7129424f85ca86cb32443bf42278c9a008424041bf8a0610bc2588c150b0101e641480790dce06fc03983650b62140c11383d18af215f424980f514224512113c079044e16c4281912f0c390d962eb86951c61089e41485b10dce3aec8d2920f0e723d4c3d540799052140c502807882e732dc61983c10f7503663a58c5e80f301e42d88829037e0d940d780d90e9215ec2ae81730d821bf402786ab044e36cc41486c1037e16c40d7875907a11e9e2818e0487a325d427887190ce20f4448042278246253445188fb118626644e78977123613c417c834b0e3219c411389bd07a3175c300816d17b1089e27891691e5618446d8860f046a2d0c22283fc82e705cc03c88290a0632dc1e090ec82e70d9406c85b1105206fc3dd81730dfa089c3a487a502821154542422780f220a487a817386ca03643dd80790b62140c19887a716ce0f4206cc1bf0b6206bc414850305ae15f47a685791e02124c07a804313f6177c3bf914521820cfc113822b0f1e389c3a28c5f1e1614540b989d7012a036480e81e71f610d962d888291d76466c1db83651555466e41485b11d761a9403c87bb1052466c37e91b4a33720a42d88ebb0d4a31e43d387390796217402746a58d4a466a03cc1bf0b6220a48bd81af0dfe015403c8cb7077e1eec780c5030c3a)) (q (ReplayFast.packedGroup 6 0x14e404e80d5019a318c167836f150b0a2c15648fd8b62141426a8578905f03d42d8850510fa32da06ec9a31342269436180dc859703d475284530e021f9c41782cb1f5d20be2d8874901ea48643d790570a0a48ba312c4150a2104562ab8b3081eb03d428286250b6203443a4804f234e045441783c1196e1b048768441150920be31285050b6203443a4804f01ea2d9c55b462581a214140278baf0b6203d45958115035e1d2431285d71bc605b46654625996e1b042d880f51616045406885050e92013c03c882f015e1f9c220862511fa115c59b8291168a0b4c16c831f0342071c30b91eb136d23f606880f5022a32dc3608df7009e20bc05787e7088201e4312860f138623f44db482f8b6214143a480d1009e20bc542ca85027615f2417c11501ea16c465b86c11616034459585050e92013c220882f166e2ba45a2c5051a552cde0558ee695d32ba4307918520052ba63078970905f045422a46258c1e268208ac5b101a203d4282804f175e27b207acae90b620344027811501ea350218ccfdb1a3a467438c8755168904562828b6681eb16c40688749196e3d543848fe901a232dc2d887491eaa1c243d287af0d822ba4282804f00f2487c2be87e70a7a045407a844108a218942b18b2d01363a7c18c882f0ec64822596c28d199520be4b9897512de20bc4b44b2b8a0a3acc1b88b299ea62aaa574c5b101a233640274abda342142a55bc7ab1e3e1e92531c6cf21c5297e0b582b0948305f486a4a3f834e0752511c5c30e3d280e575806c93b305a4466489d92c20b8c4a5487d89b215e2414c305031a06cc8b08f8b03c91cc67778ab68d570cfc67a468b83360c4c155454783520e6415c449984ca19e438d44718f4a2af4883446d9c861c7a054c28901510d963648d7686ab06ec81b40a98152481218cc5d50c7631fc07a8a9706ca41fa167c93f20d610944a242499ab2179a106cba1233907ce2128a590a1e05f403a8f3081d710843f240dd9346388c1a6899e81a301e40688249049a03ac0f986ff01ba16c465b918f041909362a4896a849303ac0f986ff196e463c2d880d101ba03ac0f98249041b1d6437f8cb7186608340d7824704a20e3c3a48505059a3c4402c8963137a262487982e9057602743f3853d08aa11c423681e716a21cc2124c5b10dfe3c441668cb7071e439c619820d00f21aac38788911162235c4bb917512ce25444b782e90d160d547de82490ce22cac59685e6849301547f3420d8bb620a439390ac83e716c407586ff01ba1d2482841738baa2eb2075c0d11a82037606880590b6236dc0b986ff16163c4407581af222a14143a48cb7071e094412380dd1386261c4b089bb220a0ba449982bb013a1f9c29e845508e211b42af81e703e6426206ec2490b6201640688db702e62c2c37f8f1101d6445465b838f04a2091c10685b10dfe32dc126824704a20e3c3a48505035e44547888b0b00aa01642ef9147189219c408187451a5605b44eb80dd13ae2a2411982cf1166236c4a98981127a0aec88285e51d820e342138a0d01462ba2167ca891e720b3c457893912b60d04511838c859f3ce43a485050466016443982b90576004404e87e70a7a110422a90f508e2079c48f40dd82da257443e900305763c340f2809d01ba14f2124c5b100b203446db817316161bfc78880eb035e445465b838f04a2091c10687490a0a25bc02a80590bbe451c33885e7164a1d14695817d21a225a478681e5003e0c62106c7490a0a01e40d789a112fa255c4cf82e9220a24a415d809d0fce14f422a855f08da11c40f581e7063207ce0be91ee81d716c46db81730dfe3c44585865501a208cc03c874717f6176c1c78251049a18d462486690882040c338869d0a0a1144695857d01d607cc24c89a483e7275c544862104920b3c0f9897b0a8e26020f9cf39041a35cc40f83411de20c946e78e4303e637ac40e85cb0b221f7a40fc93f0a8e2512167c8e312fa255c4cf898d1c4625045bd84ed08ca3b1c5ae424992d625bc2a3896882e701642d880d10a0a09242bc8ce311e2207c0b9846f0f5e06bc44e8973059e44742ec8a5f02fa2902167c9c11e221b041e687490a0a01e430784410fce14e404e80ad059e158c0db8226913b01642d880d10a0a09241e68f110af2338c47886c1103e05cc23787af035e1d2403c8a3f0c1e11043f38539013a02b42b18481004206dc746424981a242cc06885b102e611bc3d781af0e92141402c824912e627044c28c0512be0e44882893105720aec0d0809d0fce14f422a855f08e2245c7a58ddd07ce252412c818d03cd092606881730b6211bc3d7889d0ec625c44b3824912a122763a4838f0f561d8c36081af0e92141402a805912e225445fc8bcb0882248c3f385390162034c06a91d884930ba4124481f8e9214142a2921f0a7909265fc82bb0882298a0b9c7490a0a034402a80590b6201e45fd87031f8e0f34128921f0afa1f9c29e90a3088211442b18249216627640b992088493175481b8bed022a3a7a0b9c76312d22d2c4b740d18792034437a8cb681a3207c1e4805500b216c43a48cb70f4a229c12787bb192645ec40f8fdb103e16c41e4807922f605cc3a487a50f7632dc124805900aa229c3608505242622742a48e7b1406176406889cb13fe257c59480791b8216c41718a1d113e) (ReplayFast.packedGroup 6 0x10ec236c54919d110ee16585a1044e01cc85c875b1fe6268c44f88bf1292265420486d523ae0eac3e390750ce21c6438d88411c850b2e2d0822700e627344cd82cb08121c144e38bcb0c2224dc0d085050b6616bc027827300e642ac1d9907504ae19c454b81ef01ee11dc32c44098baa18e4039843a8597266c3608a1b1c2e271a113cb1907ae01cc1138379059642e4145877f152e1acc35880f71d7e27dc1f888d885970de422b8621235a27344d48bf309e210242ca85d10efe19c454b87190e42286c36386c9138e11b448e82cb011a0bac82d893688db096446288a50166053c01183fd1686098c49b863b17b50b2e46283d7024e14c2113c4570c42089c85c875b1fe6268c45f89491b02488420482e30ba2165409382cb20ea1b44338853123fe1c841098b26844f115c31091ad114a23144e689a9219a253c5f984f1081216542e882271d6a1c648b48d170ce2283483a81c721b5089e09382410d8e14c41fe8b27179a085c5a141278252049c15d41bf80e642040dc8227037d0b2e2788719217208ce3389074844f01cc28190b920ea2a5c35880f71cad06fe0dc80cd07ae16840df823300e6271c4e689650db2089a119c0730a8a154c725899a844f01cc4b289cd138e286c5e588ff114a089c4cd855b1c95089e5f984f11e5638a42e89169021628320dfc073037217543a68ccb052642aa0dcc0732102033403981b9059601cc10681bf00e600c41eb85a104661b543ad89a3113e22fc479895f044e27042a48369179624c42d985af14c618448eb804f03420e3c1d5827308da2524187828b154610040f58b0d01ae331a236cdb11d821f1c506846c846701cc4e38965139a47844d48a1b179619cc22b860f17420d342748adb217e1c6c20f821104d2329422441bf80e60b2c23790b708de1b5403987050eb6257c4e08bcb126216cc2d7804f04e606fc1bc877f0ce2072c8ce41bf80e618440d090ab076641d412b8671044646740df86b88373033403985b1059606e485b81b900e61d34119875b044e0a2c2ee8cca846706e403985af0b660f5c2d0875b1346257c113804f12920da42f5877f12920b8c119854911e622fc44f8671096a300c32f89171a16193a32fcbcd01063c3c0c291c71ba1193e228855f08fa190430ecbe5126117ae11988f3113e26546c09221084a10242ca8b810bd61c846d68211141906e603985af0b6616844e689bf135242a40278ba102fa42fc18c84510372253c1bc877f137e27345d0817d19361e0485541b996e208cc33988ff114a0f5c3838e81126e190413981b9119a1b0448e871b238e28322d8c5b10bdf2724039875b13a116c62378d330b42033423785ef00e642e43ad8ff320ea26e43388c030b6218742ab89168c3b01cc83a867111e622fc283860b07ae15942d889171e1e27bc616804d10ae29944138fc3132a360491085d10e4236740aa82690066167a2d8c55d0b6117be17682e321721d6c48b9197129116c6685912688df168403989cd137e16cc2d7804f046611ba266caf3123911be339807311fe23144528a370bce105472e9127133615142ae84f1084624742e8834d0e4205540a786c704221f92066c0cd00e6420403982cf8f72366485540cd819a01cc1659081059e16848ef85a100e6271c4d488a511fe27344c589bf217e42a450d8d4e859f01cc3dc82cf0e521dec6238d9b224e3c2c5228d390aba3872066c073214e0334196443b8b5e1d34228843a819b033403987b91b31033603982cb00e60334840420da16e26fa066c20d019a0cb603990aa844f42e44e640cd80e61ee42d087770ce21dec1b787b90ef60cfc113832d134622fc479895f180a26e44a480cd1efd0cb6196875b137d0cb64eb85e70eb646b44d488c5019a253a18cc9a90cbe26fa106c073041a42aa167c0730f72347a165c36b13a1089e85f91650bde42fc8b28dc71b8a1b141ce8c051a361792106c50300e61ee410689cf130e25841748729188e1dec6e9894a841b01cc84080730f72140c30e8729188e41d43bd8f0b0ce20cfc6cd8075148a1604196832f0bba08340be817b036a39146fa8227124a060c6e34227a45248943629223126d0836165822704190b2e4ad8f7f1289089e6fa89d5054106be34d8cf90e5d03d60ce860081bb1d1c63340d58dfe3c42069c74b078e1e92068c9250602242a066c2c9053901e637a8cc080e716c407a85050fc601cc03c8d4080e703d428285b1059e034407a91a500f203d402b87490a0a16c40d78073076e32dc36086f3188a0c62039c5b10a0a1d240d7807901ea015c62280730d821bcc18c40738b6214143a481af0a721f9c07a805701ba02c406680d501a601e465b8c79071e01cc149874502de05d40f482af0c9e2fba0d7c8fd01e9037628280f508a61c0484d407980f20374282879c81bb01e487d80f50b62037461f8f1b196d037603c80d18e9214148fb407981ea14144fc807901ea1d242d88a3b0a0a034416580dd184611bc0d7857909aa13341c387e70a72027405685450ac6089c4148ff088df16c406e80f50a0a0b3e43e8d4681bb0b2c07a87490b6228ec02b80d101ba30fc2378b33196d037616580f500ae1d2428285b101ba37343a480790ac6476a06ec0f501ba157c3cd40dd8b6203d43a48a3b059601e428291e701ba20bc1c788fd0fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248a6edc753126d343e1c9839506863e52641c5db1fd524062e689010b9523861c08d0e90a723844298c83009d374e5d691f30a82015c0584c2b8baa30aa6e6c70f01f61c626e2c38f1d251ace0468307055903d635980f49b8310142058247050536de0a1804e992b06ec31f8c950bba0a443a782d90c5a02bc3774c9598ce06ec3a7863f0bba18c43168c95215523561828c9f0bba23526d9c30d1fe917d62fa851c8c9f3e3426c86688117030c062806f01150a862a880830d0a143c04182f90bc6193c150811115e936b63668d9da37a1c625fdc05717f5362e3e0841d141d35de145833a9aa31cfc6a7c66909b219b265cc6f91971352639f85051a8719a433784b1092d321e26a866e8f431e843d18c87028a013a6a0ce1d066d34e6796898a96d3099c635867116d134ce2c289b48fcf3b0434287e69a3f265c64289ba9a1f326c3bc4d059296241449e8329127d33e64c589d1065313c45ba41618652058250cc20714312cc60bd833503422cc2676c4331a2933ae09b812099bf18042ff819d086a010a0a0c1410f5533663159206991f1d0c6474ccb8b4a266a660cfbf113532ee03990df00e6349a65bc76512d532ae39e82aa994b0ed419a4ca38df6013a649c3b5009d1afe01f803d06ee023482d86be8d6b06348b0465d8a8614f4228856287db0c3c14683ed06f2396225bc9ab135e2e844d843ed851a23f425b8c3509620c3c6498363036a06342ee82af14ba05ec65286b50cba328c39d85030c5a190401181e307f20fb47b48c1a994b18fc13f81e49947288489e8c1a99270a341878e5891fb0c3c6ab837511f931fe1f0838f156931e62ed86e5182131c63a6863f036a2ef2637c16b03cd319e3a781bb0c7e2ef25bec93916fa247a526c5db0f621d1c06e84d7234605c45264c65889e350a5dec5db1d2d2bde10e828295e30c1c7014a4b992210e2472c75f0eca262c039897e8f030c4c3c04139803e364c0568bbd027223924f1c74d06aa2bc40dd89e31496050457b4c45801e004461fc2bd115d307e3238ac8982f1c4c1f44c0392fe39cc4954bfd820205960b2812097f701641e94bef8f1a1d7436589b0972324544e18b9113252f6e28a8519096e18ca5d7c28b06de37947f14bad9ab647ca5b4cb691a1e36d25bac1590aaa174a5b3c9910ce626525aecd05133d2d5e14f829b021a086c7834b518536179c2f4829f021a086c6324b458d3a175c71a4b338c761754318428584520a12598c38f1f711236246856e83ff00f40ff8c48965b1ecc6514b2b96b2472c8e683e895fb26a42c989d28cf319e47374afb817a37b405586ee95e306ec31d874d0baa42341aa829110c22ff48fa4ae98e7a1cec0498fce8a6b01d40488534959f26d4726918b224d2ade473807311fd2a2e4b2807312b127e63ae896493ef3d2c4c249f19aa2274a261c33b066a04f478a41639bb6130c8a6413592b20e744bf411d823a04d40b149e19b3633b24eccc55130e252c8f1896093ab1d6c3ae89ae91fb44a402148cd8d0640ba43ec1bb14d1110e221844513e121062c591c4905f1c6430784e909e220a620684488fcf179c38d821103923e9a266c55709991f8e603877f06f21ee23ceca8b136616144d3402588e600923cdc27923011c1628789a88983175456189e30776292a21fc043152e32ea104c55f04120c5400f8cc302ba10fc26082091e4913062608209003e0c54072809100ea1c1426d84d108fe10542dc8afd19bd1c161048cc302ba007c18a843e8983082400f831501ca02443cd87e6866712d43bf42098abe45fc3cd87e704120ccc055879d0e0a00c42af879b01fa02b418a801f09821f8c139825118e11f8e1ea8363182d13061df804f11c20a341f78e58866708242af879b0e0a1e74323917f015600c43248315003e0a34199818d082a306c1db9073067e13023cdc315011a13860af8b00841302ac2af8315003e082419944c18f3641b2199c28d031a1304027844d08fe13d41ba82aa84130c5410480c7066510fe027818d09810cce14689e0841345fc3828647070e0ccc21f879d015a02ac018855f062a007c580808d0fc60104146818d0982013c60d87490b7231147b784e11d4e1cfc1048caa904731bc578403180e600c23f3c18d051a0de483947058156157c3f3870510461134027482384e6063446647e78abe0c5400f8091031a351457d804f089a32ba3cec315003e1e723f1c37519d6010a3cec641209d1e6e54591508f03191c6a2472984fe19244ec88c88e0b0c5400f8b01090a120c0af84b306ea4104021469b831a06cc0f4465f84b60e4c736464f85f22dd22f7c5d50c7217fa2f5c28b055a3524049822d008516c611a8211035a208c134452182ee1d042908669096219ba23bc7950f2e051a21dcc3b0b7216ec02786ff0a41102637e86f708a90b2e28981171c3a27ec81a42278baa2b3a0dfc1bf00e6429a0dfc1bf0bdd072e338908e837f033411382cb137201cc85c90750ce2072c281857900e641d43388e27233a449c0df86d485971d6c113c0cd00e626fc85f84151cba01cc4e69127133613c41a68a1b138e06fe3a6855d0bba2cb43d341b99cba266a066c5ef00e642040df80cd037201cc1138d3312c9089e2d0822708761024165446f8a92268a204d0b90eb633944ca893108121b5489d443b8596) (q (ReplayFast.packedGroup 6 0x10ea391c29122811afe09f8fb08d67153473b46a18aa62b7234fc29115f1152e2a591c68c27140c8b6458d85121aca21bc5010e4510261448af0879f1bdc5e043ad85f63b321c2c44d0abe150204cc7430ea20eb416a817105a6408404c8385078e10221c2cd111aa102663a18751075a0b4c1e78073078e0b540fe8f9f20420ef40b485010e7e00fc1c282ab086e11342a0855f01322ff221bca53086e377c30387271cb10e163a18751075a0b540fe8f9f05a640841e383bd071e05a40b881b30382068419f811f055e0e143b48a3b0c261a7c47c858c8d3f01cc7378f570d3e24bc6c489828d3f282c8038d7d1261184e05d8d50875b1d0c03980af075a0f1c59e817118da33d21d6c501015a23641d68909127625ac597850112d601cc2c2896c875b02bc056852f0e861d441d687ab226e1bf4204458d8c22251a204c0731c090eb62808073077a0eb43b28910875b01cc1d68b3900e643646d1897e875b01cc3b2899c84c7154430941c58e92150429f85bb0b72392a05dc69d046e269c2a4869d0176271411b85251366269c34a89cf0ce207142c68fa50a161c643608f85075a16842bd41c58d3a1a544e789c5046e269c05d85250ce2306c3a484090e361b040e2838f0f761e8a0e2c69d0d2a273c4e2867101761c6c36686cf1a22262434f88fb1186228c08183e707c21a844b181c5129a0d3c44091e2838b1b0434e80bb0a4a26cc7ca8ab504c60712350c6950d3a1d243dd88528d3f0bf417f82e905e624d448d8963129a023466944098d2a1a7468881030a4a26244e789b311f6230c451869f0d9a3eac2d3869d1312149420489b28d3f1a7445188fb1a22040c4c48695139e19c429289b3118636747d586038b4e10262c29108875b1eec6194263867e1a744c4852513661a8434f85d71f2a0f1c4b18293031e2864103863316620ac44a642378d3a02ec34a89cf0a4a19c411b85450aba156c7b287bb133213c45bf87bd183508de28085250d3e1a742eb85150866306c5ec843b08121afa05dc2370a02141c34a869d139e271429289b311f6230c4518d11020619c42eb85e1105e1b047c286cf0d9a0eb45ec858717fe15142ae855b12362664278872104b2180c2d085b90ba22e1c0a4814f13de20ec507842d04c6084410980bb126a0a6c780894c8c071a5434e8f850e921b043018f3d07821afc6534bff8bae2f6428085250d3e1afc21d482f8a0220bc28a843323f120be2ad91f8875b140434a869d139e175c3608f850e922f641d685a10c063cf41e08ef70d7f149434f85d717fe05dc33743ad8a020eb428a843324610eb62ad9230846f1a5434e83d7139e271429289b311f6230c68881030d3e19c44d3879d0a92306c3a486bf071e08dc30185a10b9a04a41d642378a92142c1eb88fb1186228c38c871b09d208dc41785cd025214c47218fbd04c624d2417c71b046e1c6427485a7185a299441746bf8d3a1a544e789a70a9214943ce89b31186228c68881030d3e19c435f814902be173448d85a10b4e3ef449a8cc30e36098c6e146bf8d3a14944d985490d2a273c46188a31a22040c34f86710d7e2cbc7de894d126a368438d826304ba370c2d389009b431d2434a869d0a4a26cc2eb86c1198616ec2dc8e4b0eca27fc4bb4cc38d821d243018f3d220a258a35fc5490a1a01d41eb89cf1186040c338891b0d7e26645f984f116fe13242d3907d0ba51afe2af8da112c61afc4a68c63013a441466189348d7f1afc88289349e030c3c7804fbd8aa22cbc286894d00ea43f27d2c58d093e142a1d6c765075927ae00f89ea9f2b1d944bb4ec3936a26c44d68ec3131d3e2e90889d29d8b3b1449c4f69840a095a7b2c98902b2246a7a8cb7f174e25ea0e2c5d7032a474455a90c303893d363658bca848f102c12384049e9706847ba4f258e9e317a028cfcd00a13c7e3a88cbc99032c244a745258d3a32ec01dc525007601cc34e8d110ce23c9407b8f4a8cc309c47d98bf48a4b320468880f70a4900ee78f869d1902344434f85d70075149628185810cc20a4c8328a5b0a4a146201dc94d01ee00ec7a5c33f143100ee07b82711432081c7d981451bae19bc4c484d71fba00ec85d90bd12c5320668880f719013c963a98afd0ee53c7e68880f70d3e314450c4051809e1be402843a9875209043c64c0980e6302278dc7390e82405278ac08d2189091e1238f649e2301cc7374f0f81224312786c33f17613c1e04890f897cf0b7c5f34f0186ee1002773c14524153b1e0ab85d09d8b24f41ce894e9af7262c6bd89369d6b00fc64d91ba8707047c11582a907053a7e4c2875b1315395e5db8948939734f472b89ca9d2f0dcc07e4e8d93aa27343b089b481d709740758db49ce714147258fb304e23174555427b84f62472737c9b11cdb1d844e44e598b721bcc6194e578ec226ca725ce0f1a91391637e9166957f14b42dd8795157d2d2e4a58b4b128934ce69989a89c43176482441438286388271ac6970cd1388e4bf839712d9381675189730eca26ba701c43d08f9091612982450e5d37d6133922c975f0a2c1b78f310676045c5d74b4b927e2d2c4a04ded83822cea481c75b12610a0e16d89211abe247c17c82831205376e0398dda850737b46fe421d851e1004141821d06690a0e147828304860cd26f6c3bd0762218c49b4de58eb2) (ReplayFast.packedGroup 6 0x13c2d086c110b90d5e23d8597133628c45b48357137e277c6858433197d342e4df888b9116274a4efc99b137e274c20a888b8eae26d483b8c130bae14942ff435793a211ec2cb899b14622da44e9898b0eb21d5c4bc89b50bca342c2f38f730ee641dc0be894f067e0d5c145888b135245f4286488b8516105447f88a5118a277c155891d05620b6c0ac8bb500ea174c2d08deb017e127c75d812f00823eac4454d0b9a162bf228fc55b0a3d342e20a81b896d3274c2a285570a9224744d48b69137e342c4c5903b129e45ac7fb80750a3d2da64c584331e3a40ec03a894f22d63fda518c597133611ec4e989d10ce21a0486e89bf0bae2da42a48a3113512da64e98681137e175c338899b16d226a457e8c1b0d1a304e31c803096d3274c34089bf15bb19c4518cdcb159200c460d459788f6274c4c589d1182626fc2cb867121ba175c518894f15ba175c4e986890cea1a1c2a984f1131623fc45288c502fa066c49b82fd04ce34e45b481d1047e24745798afd17e6174c598812b09921b8a518c9d305e60d4c5188adda39e306a2cbcc13137e11ec4e9898b0eae26d42cb894f22d60d4c3aa829b139a05f42eb8a2b8a4a473a2cbcc13137e11ec4e884571af6274c3ab89b515f238c460989bf0aa611ec4e884571af6066c4e98757136a2be45bd8259131623fc45288c5004624740f381ed02b228ac0d0830515ba16642cb89651bd63eac09781312025304e23d89d108ae274c4c585e10d021d645bd8d7b1af225e41328c13082a0c6420c842319ce3534132868111fe229446282f306a63dcc7fb859900ea2d0c28f8a091d36157448e4d4d82fa115c47f88a5129e0a2c52e891d145616647d3482d8ce217ba23dc47b105a1ee4603832c869b13a4363834c88f720b44bc898b0f72253c8b5834108f626a414e8d4d00ea1dec6c18c91137e35bc785914b082a2f526a6c82d065911ee4bc898b06820a7403e847b137e360c71f447b931625e46dd8b5311fe231429b847a905b20b44e68c3d8f720e9a416c7b9105a36644df482d931627444168b61129d20b6339865511fe23141798a370bce10547468f97053a01d478582c9135100e60c182f7227e1f7c3ed882d0fa600e41af41c38e9e070c61e82d29a3f1d7c4b64d078456047c0214d058bae378c34e816b0bfe193e327866c99f302447e0851b085e31425c1c41513b92b7656e89d096fb056417d80c2960b19a433684d9092d1c366a5870c866b3f7419a4aed96fe27422aac2fb002e05642aa84f1018a36d403a8b8295d326144ca8329122d2a7e1948912953b161468f4a4f936e26e436189ba82c30eec0b04a1b9436271a51cc9930d862652515ccf913351e8637286688ddb1bb4576857d0b02135c02746ed81f228aa2fac7190e42084411c8a0c89cb09c455a8a4f01f2328a1c0ca0709ca2a5c04983810a3a17f462b44e58bea13942ec8a9e8beb281c28e84e5886a46ea1a3c28b140e2b5454b86b101262ba487785f50e8908de2d1858709ca172a10dc939123e086c4a382371d8a441211bc34712860b1c4a6891f0436251c0108905127224f437686c11472250454e887312762a6c3d688f90f4208dc2ad864d1ba611045be4a9b8e9230cc3d183c91f3d28e6360893d123e16145da87490b4228e43d58dc512951bb65e58938846f08dc6c185d70f5a19a40b589dd1bc610cc32843478436251c48f80731d8a441449c42c78eae250c0398b048437341c10d87571299086e3b48d07120a24e449e91e9123e233c44688ad068e252c13386ed153a0564749839b07320e4443b87a104360b1c086858b108216844fa850d12810b1e1b08e43208a31aa10dc451058e086c10b81a1174e01b436089491c2e2e844a247a1920a24f40ac894b119e223449f8df51a0a41142c58a9a8ddb2eac68343479a0e2eac3a686ed0f5a0d1c84287a10659341e4a180731cae1414039894f0bb6444c5844cf38d9e43a266fc7491f3e10dc59b804e9987185411f860e994f0c1c7e04c6d86122c863a8869e95df1d342ee8aef16412ffe2d9910a97fb0c345fe49e78e9a279c83385390156177466c4bfd815a0a446784bc19782429a13ec27d00852f0603989ca96731ec437683b714ad2cc636687111a0e1f5a57cc63b00612bc649d90cf12a12a6e17d801704ce05640628a9b10ee411c14c877106c1294e2d591c2939f13c47d591c90e421b4c1fe88cc865b0cb470247e392ee273c87b447b97aa1dda165ccf31491067e6ae916f0a061d7c44888d70f0642ac3a98a5315e2067c785912700ea44f424988f105962a042d0914b0ce214944fd8b3112de040c08f901f0bce1dec49d847b053a1ee40c283d706be15ec782419fa156105459887e30efe1ddc0cf8af9127611ec19f87b9053629f41fc817d085e10d401181ed21a12bc66ae916f0a061e0c8558af11ca12cc6338852521392be63bf877707ee1ee2578c503011e44f44fd84932295294e2a28557243639344848493011e27ec8a546298eba25e209bc27f0f620ef45638a530c5204dc7bd4a53877a0c242014a07832a35324e7c0731a01130631d84c12009269e03e829e9333362c2f2491b84ce2d64777873107fa233463548d98ebe2542451cd1119bd22062ad8dfa905f14640478a9721823db2075c54f01d51f9e8d78a068f7b00cc3f3443b80e6))) (q (ReplayFast.packedGroup 6 0xd5c1bc80ed06b729244df419381720d5c0c983790efe19c4005419393a226a44a7835b06ee23fc45288c50016064c150891c86ef26a42f083190a1d0d6e4a789a913a223fc45280830a12247400585e90d0a060c6d387d10032064c56c899a83270ddc00580b90ed20d5c0c989d081db0ddc4d4800b13a202e43b4835701da253c8668ed1010624741d1819388ae064c1ad43a39352178418c850a86ef02e4005867106ae412c4d4800b13a223fc45288c5129e0ddc48e82a105f23d121bbc35706161d447a3869f21b50d6e4d4894f0d060f5c47f88a5219a157c1bb8b5703060d6c49b4377929e39ac1adc315003e392455643238ea229820c9c99b01da02e400586710ed20d5c0c9877f04bb29f40dfc42f1cb9064e04e894f13a219cc341868507ae23fc45288c51352064c2b281bf0bd2060c28582a10b2a369c48e87df1022143c14b87e1015a259415e8c631d3a06b41d183a5141a33cc55d41bf87ae274434289a9013a253c34188ff114a23142f181bf04ba0a84056891c84bb26a447f88a5118a2874108c7c715e906fe4a788ff114a25948668f7f18c60c8c5ab41939352253c47f88a5136a34cc6d1850b123a178c05690cd1ade2d420adcd6f12f1052e1468b0c81db02e4005867120960d5a005c9d10bc202e41ab85e70bca05f420a80ed0296138c278899b0326002c4a7837902b608442ad81be84230d5c05c837902b6247443589a8839f1d3432e41bf851a0aac187802108fe121c228864c801723fc462800b133610543e7419393a213c44cd8103082a05f42f0858b0b2a26d44d48f0b224e064c7c7414b820627442f284150bce05f42f0814b0216162c2ca85d1136a26a42d09127032615743d341938ed20de40dc8bb1037d052e38c8721047200bc2f3817d07ae23fc46285d30b9605540a58deb123a0134413826917ca253c1bc815b862214d415940ed93a2179c0be85e506ae0f5c47f88a5118a03b4019849b094a107424f8db10af6174c3908deb025608e42988c2d009a209c1348be5060207244a787c52112259404f82bc81db27442f284150bce02e43b4835707ae23fc45288c502b6060c0c289370bea2d0c3ed8a0f09c613c427488430fa6266c00e81931352107c16485370a1a16142df85c9089203b44e3864108a2120400f891d05f20312076c80f15b62fe430a83fd0fd606ac07683a3014604ca0c9c4f11336105428f8075032624742b085010a29064e17c84f11336229446280c1018a02740a78e4315b6220c4e3415b93a2179c0be85e501720d5c4a7837902b606e40c98419081a0a344cd908305560c3c7e18d2c832705f41bc81b912ca141c47f88a5118a064c16d830f062224dc48e81810be61f6c04f883d057a10a40e48b7a832705f41bc81b912ca141c1eb88ff114a231415980750122064c48e87db107a10a427885f50be6027c2ac41b98512421a0c9c37902fa08440c0871b126e1dfc1f6830f14360acc0498bb082b702e44a7835706f227442f3817d02b6060449b830f10f1056e2f289a9083e2c942f08319129e179c47f88a50fb61f4c1bc89a902b605f41eb88ff114a143462b8193126e17d400e820922c2172448e8acd12c9064e1bc89a902b614343bf817d11fe23142f98193123a3a9c62789fb0659064e699817d01660c0483785050b0212c48448965013e1efa0adc17d11fe231403a82b3061e0c4449b8fad123902e61ab83d713a223fc45289d301721a040ad89a915fa152482985e70eb2358c10b850d0b3a3b520adc9d106ae02e44e9868107ae23fc4528193133613c40dc894f02b6339c5f28fcb0be906e64e989d101721a041ab819313362dec4e889d30d02339c2f28fcb082a106481d891d148605f42a988ff118a0d8c1458ae105620b6c187830300ea24dc4b281cf0ab2031404f81550be5064e4e989d101721d5c4da850313a61a042ad8e9482b70d6c2cc87728173274c4df81b921ba02e40ad85d715b9056e0dc89d321ba02e44d4854915fa26fc2eb867118fa10542ff8c13183503ae1d9915f092644b205cc1b913a61db44e883570372274c86e80eb082a266c2a989bf0bae19c460d91cf01723d644d440b982fa274c0dc90dd13a2266c60d89bf06ae03ac27b855309e2105423386890d0e19c447f88a5086a064c0ad87d1141e166405c4193802e063c49b415b86ae247400c81c702b6253c86d8f7f237225920adc5d706220a3445183771f8103ae4cd84f10aa626fc2eb89d30d121a1c33888ff114a03ac3b889f115fa164c2cc85030fb617fc3038f0b107a00c457c817d085a3c9449b8965002e3dfc48e8091129d03ae4cd84f10aa626fc05ccbf30ba616842eb89d31a4e306c14980b913523aec0c991ce817304ac1eb88ff114a23142868075020e1f2c402815b010602e44a7846506c6416c15884c5126e05f40758d528373274c60e89bf0372165c23d89d313a223fc462888b1336417c2a984f10eaa2fcc2eb87210bfe00c457c860b126e2bb46f585d304ba04ac37145978a4a417a0dccafd137e11ec0dc89bf13e2274457686c113be165c4df447b93a211ec4f88afd0866266c576885d13bf17542eb8a1a90bb1b042cbd0a70a4a2db48e7447b882a11ec7fd89a888f7274c4e8835720ee175c3ab89b50a4a1dcc19f8d27086a10cc1498df1133642c41da8bf315da) (q (ReplayFast.packedGroup 6 0xe3c16882d9060e0274463855701850b7e3a5828916f1050e25688f711fe018c02f82f70eb20b7c0ea88d711a606841e3828f0e960b6415788db0f62050c90044ad91fe011402380290092009c01581af099e018c03285e311f61c744678887095a1d6429288eb0342069c46b88f30bae234c1e3828f0e961c7c39082d90d8219c433486671a8e081426b8db68e3b178c47d8ab70b1218ac70945e391fe018c03285e311b61ebc55988cf0e3e0b7c3608f4111a5178e3b48045008e00a40248027005606bc267806300be0bf438e81d50bc6233c17e8dd502fa0a2417e805f00c2449419f848b85620aac03a83070916231a38ec2fd008a011c0148049004e00ac0d784cf00c601840328dd503061c7c63582df224a0f9c36183410d260ebc41a88688cf716142e945e3834e234a2a7c0830a9e2c5a16fc045008e00a40248027005606bc267806300be0b7c51f42af86a644920d7c76d119e0abc01480490056011c0138045035e47fc2f188f70e3a47f433d88fb02da1dca38ec5e311ee0abc31b816d0eda233c15787710e391e863ac88d68e3b23ec3ac829311ad178e3b688cf0e3a0abc3a0806300ca39e42f18dd50c7205f446f85530e4238ac748476d855e06bc145832c8e3b0abc2ccc2f705d6233c14488d2855f00a4024802b008e009c02281af23fe0abc0be859923fa1c745d088f68e3b1c7447d82af02fa375417e8b2311b51c76014802b008a011c02480270b3247f4157817d035e40248ff468f91ce169447f4599855e05f46ea82f7032a233a157c029009200ac0238027008a06bc8ff82af0d1d149603180650ed90abe15788cf05ee00a4024802b008e009c02281af23fe071c031805f00ca1dc43b988f71cf2175431c88df03aa068429284651d22110420a86070ce21c7436086c50b3240e2292c2af119e0bdc3b88e790c72237c29282268ee31dc447b877385ee00a4024802b008e009c0228e2d23fa060c6ea477185ee39e42ea85e2855f00a40158045008e012401381af055e077447d476d8cea1c82157c72d055e01d43158029009200ac0238027008a06bc8ff805f00c20314463859705560c4418388db11a63ce41ce8761156d1cb616d82fd05560de446d42af8e5a231c18082ae8e5b1cb446d82fd05621cbe19f91248e5b00a4024802b008e009c02281af23fe0c44586868f8eaa23ea07ac08d01ea10fa157c1af055e23ec1588597867e0de489288da855f00a4024802b008e009c02281dd8eaa47fa0d7c1af11f6077415785db00c6017c347862d034207042cb81d48d1f018c03286c10dca1c7c47b465d80c6019474346238c56188a327c5931c2518ae2a485530aae238c46f917f118d188e70985890b26239c5b188e28bc7018c0328dd502fa2b4430045998e8e23fa256c06300be0bdc0ea41dd8e8e17ca0d7c2af035e23ac2ed869d0bfe378c682816b0aca19b455b84af0ebe235c14990f103b906be25688db035e0c0417582f7118e234c4678f1506f22ec20d7c1af11ee17840e3806300ca1c8473d81f90ce2178a256c1af11ee018c03282fd0503449419f8c5a835f0abc0e381af0f5a1ecc47f88db05fa0abc031805f00c207541f381a1073a2ef43a788d2835f176c37286970cd2199c397872d035e090c256828114fa2cb22cbc2eb11a50abe2cb82af05b61d342ed82fd06020bac17b88db118e234c4678379189e0a241558c8d02d607042cc861b1891165e157874d0b2e0bf418082eb05ee236c46388d3119e0a2464686230aa6152446f917f11c5188e47d8d711c2616842c4859311ce238c8cb87e88be71d4c47f42af805200ac02280470092009c2cb91fd0e9a071c031805f03f207546ea81a102fa17cc157862b11ee0a34158833f0c4518ae2ed805f00ca1b9431e86351c2a237a311c06300ca449446d83791d0e23ea157c28d05620abc19f8a1f224a236c1888501022917ce2cb81c703f20a3403a8dd500be165c0e381f9005200ac02280470092009c8fe874d00c217cc06288c70122238c546806300ca2c9446f863d0e4223da2f9d18d0bb62eea2f1c77f00c20cfc1bc8c1711b5165e3a685970c6e23dc2ed806300be178c46782f703aa06847c18e7a8bc718e446f86370bc6154c2f9461f91ae17d63ac88fa8bc70c042f188c68be723dc2ed806300be01946ea846702fa105456886068bc7165c17e82eb11b6234c1448c8d038216662ed86f10c69165e31c88df0c3e186c31184410bb6165c2928745197214840b68a2a8b2f017c03284648a4b153428088e2898b176c76943679e6e1732075c611138d02e626289a90ed2379c60d90771a4e0f5c46288ff01722bf42a4870f0a4a0d9c2cc89bf0a1a03ac147828b12ca165c4a740eb9836022424985df1bae010c07583ed199116667348ed90112013c1498493076a44b21b3c76920ee349c60d836701ee28622cbc5490d1e179c3b68f7e8a4b152445288c511fe19c42928a11137e040c2f3850b20a6109c10b82111dfd13163b48c1b20ee349c28185350172284407b8367098915661878ae08a6b177c14980eb0112124c24a8dd707da013a28fc5d70a4a304c56444f78a0615e4146849311f9131614986ec894b18ac77341ef83de193a24fc5db0f4108462a48a1d0422142a23dc6d717950fb607c8a28874713a42d185ca86ef1d0c80040ed8172) (ReplayFast.packedGroup 6 0x231c280801f19be09d437a8c6f04ad13de6b884f70b423d5447d446980c201942a4867a8503022c469806b073a3ce20fcc1f911f623dc46d806b00c6019414041f991ee236c04588d300c601943b487bb06460e3c1ce88ff21161e8a0d7c13900c6018403281f911ae06bc47b871f0d821b2c47f8ab7076e1e8c3d587af0b4223ec2c485ce835f165c0a188cb035e231c035805f00c2149404e84690185149609c806100ca11a42e885d30b4216242c988e711c6141470d41af84fe06ba0fcc5f503f2149453e837d0b3107e63d987af11ee07e447f45998286232c2cc88f70c9209fc55891d28b3339ec3658765156d14963af8a9911fd0b460cd8878827304e416883bb956e1d9446b42d185a204e609c85250775165e59188fa87770e3c19188db076e23fc1da87390092011c022802b004e00a43a684cf03f223dc3ad88f30dd2483c39d83ba8a4b1d3409c838f0a4a0c8c46d4525808a011c0148049004e00ac2678139076e23fc0fc88f708d3050c465827f0aa6155c46f88c7035f0c54464413980d6018c0248047008a00ac0308027005206bc09c84cf05ae07e447b83e711b62c8c88643bb9ae21d742d08eb311cd04e60d7873d0e7201ac03180610e8e23fc1f3875d0eb6236c47388f3225a124c09c915f198a013c1f6875306d223ea191c06b1e7106be04588d305ae0e7446d8049008e0114015802700520c8c47d8b2311ee1d340d743238ea60b5e3a488fe855f29146cd4139807e012402380450056009c0148d110d461a648fe88fb0cba23da053c30d0d3d022e05381431196022c2a285570aa6152446388df11c60c3428081388117029c46d808b119e01ac0a188cb00c6017c0308d710b4244941f382af0ea20cfc1a0838f11f6235c147833718b2387446380c3018a027404188e30a02147428c877f0e8a150c234805c82c302743c840a785220b5c035805f00c2029c04e80c3015a231a053c2d7014e23ec0a188cb0612058447f874b15c505862cb816111ed0b5e0a188cb0aa6152446f88e3205602b462c83231b2a136c1dc41618f6605842f188c682c3022c467806b00be01840328557018a174404185a111c6308c16b868e814f050c465830900d6017c03085e3118e155c3ac88d701860ec404e8e008117050c4658049008e0114015802700520c1414481610116029c46d820911be0eec8fe83f311c63f048cb83790c3d0eee02f81610286232c182808b014e236c10488df00ca119c20a828919ca343419640a7811601ac031806107ce0e3c204408b82c2050c465806b00be018446383bb118e058414a82b500d6017c0228061004e149446f83f3018a030c045806f0fe2029a292c8c702c201ac02f806108ae0314061806f008a011c0148049004e00ac0a188cb013a3e742678295056a1d440538a790fee1fec0d0880910921854224840d030e17a21f9c05f00ca109423343bb91d62cd46694161a056050c4658305164101ae03588db05d2234c17f86c5118d01ae0a188cb077623dc1f988fb02c21ebc47f806b0b2e234c17187d5119d01ae0a188cb0a8a155c31585530a92231c46788df11c61404171801f11a62f0c0568d9313ca057403584db009d0fce16d814311960fcc46782f905c6231c59088d287e70fcc3a0873d0c450fce0a188cb077623dc315865d11d6066c16d82ab06ea197447581431196018c03284f70e42239c33a8af919ae23ca0b0c5250e3a05840a188cb05f20b8c46388d30b3235c42a2855311be02b462c83f313d51c763bd8379119e0b8c14888d282c30eec47b82db0092011c022802b004e00a40b088d305c60bb446788c706f2102c0af87d923fe21e40a188cb0092011c022802b004e00a40be819b174247f20b0c2db0d8a231c17c88cf06f20a2420181610815165e2cb8e7a8d8b050c46582db16410eee1dd88cf05f2231c17185e311a516660248047008a00ac01380650052168461188ff0b4a166447388e30ea202b42828e111632150c2af91fd08822ea446f45e3828631b446545998b4236521ddc62b07761e0c55b859909ee23ea2ccc7b1154d13de2c48e128777050c46582db0b32231c17688d3077623ec315806100ca384c2c4859311ce238c3aa88f30ba2168427b43bb84fe43141bc87b31606102c1dd8fd28b3323fc16881431196082446f862b0092011c022802b004e00a4672919723fa310447145978d82050c465805f00ca1b1436588f311de06ec3a785db0c6a2b0c220864108ca237a260c2910981122e0c68a5c835f07e42674143835e0c0446382fd11b60bac46982f7119e166416d81430f062cec7a3816911ae1cb46f341d5851e35b20d7c143035e075488641af8286011402380290092009c01581af099e23dc0fcc6cb1cf507560fc88cf0b2e011402380290092009c01581af099e018c02f81d5034e234c1448dd502fa018424544ad85120de484341f9838e0a540fc86a7095a1ecc46d8b99224912b60a1875f1b32235a168c75f11ad050e2f182d111b60bf447f84ad11ee050c47d81c703f21a9c3978b8c8bc723fc25688f70286409447d4525954e233a168c14311f612b459188f6828723fc0a188cf05a20bac17e830111a6236c46380ad158d0b460a188cf11fe011402380290092009c01581af099e018c02f806103aa06840d388d305121d2c16f88db07ce)))) (q (q (ReplayFast.packedGroup 6 0x25640398012808b0044175837912c608241b187590bd9004e3a9896480230824008828b1246004c49b80730eca24aa009c2090516218a008c20906220044009892d008a24d41558c4f02fa2c8c5d88933174224c2022c2091bb6312a009c01106220654155401184120de449a83631bc9003e166804e801b00340ee88c2801b004c4598161235e22f4006800f002223043d9842b1fad00468d788bd001a05840078dcb07e5003e006869d117e004c459800f0f5e1d6c462400f801a004c80888b2801b004c4598161001a003c455830105ee0bac45488ad1e1e22ba007d1af117a11a400788a9002222b41718bfd115d004600987d51165003e8d788bd05da0be445780651159003645d800f115a3114008800d008a39f44554045802622cc8d788bd1646230413a8ff91169003e006800f03f222a42ab8fa9002622cc008800f008907e600988b302c200440078091008b431461f4013802622bc1748c44802705842808013118a07e48d788bd0e9e05842ae8d951fda0112009c1610a0246bc45e80130aa6155c45a8dd91151004e11088ab05fa004c14088a880270584280822111560bf48d788bd0022003400982451bb2175445a82c102fa2ecc23188c1082a18dc30242c1802200340e9424582c200440068e7f03a622b40be8f06844346bc45e82211f3a22b412288a9061a33c41478348848b0bcc1404221815a07e611088a882c3058445481f91166088617f828083f307e411088ba83f322dc0b088a903f222ac8d788bd0022003c16088b51ff22d3c457422183f222ac8d788bd098209120b0c1f91156058446291af117a0044007832317fa22cc11088ae864722dc8d788bd03f222ac1dd88b5058222ec18a89e304890b062a6800d002637ba122c8af188a07e44558161118a004400782c105c622c467288ac83f346bc45e81f905d60c0417b88af115237b445641f982c2231445b91af117a004400681d302fa09144578323115a39fc1de88a908a622cc5d988c11c5a07e2229d1af117a1d347a488b102c21d7c46243bd801a003c2a88e8a86470584462832306931d7c4584323848a22bc006801103a605f40b088c5001e0c8c20481151152030403a8f3103f10c8e8d788bd002200341d883c3078a22cc0278bb308a623043778b9682c30c8c4558161115e0bac122416180220c8c455800d096622b40b088b7235e22f41de88b50a92074c0be8289069201cc45c850d00ea13f431e88c10eae2ecc27b88c289fb46bc5ca88bc89ef3be445943bd864622ac25988ad02c222dc1a491af117a0044006854d03a605f413a88c10a16321420a8f3b117505860b082fd077a22ca259c323115646bc45e82f70f523112191c8b700e622e42c28323115a46bc45e8b2f11522ff445782e3188911a68d788bd0c7e190446083f384ea22d2191d1af117a0c8c7fc88af077622a417686411f4222fc14088b30faa1d5446143bb8c8211442af89e6864722dc1a488b50a9a0c8c285434980e6161445c4323a35e22f420a8425186a22ea16bc7a3186642b47cf407980f23e7a122c01104890a06006800f0aae365a13ac4570aa635ca122c00f0579058618082eb02c107760ee8753118908861ce901283bb01cc0ee41f98ea6230a0eec7571171029e3a880a6835f285c103822082c322a420488ae82870a34245408b8c7217543a684510c6205a458d406b877e1cec3d8919480cb0a240dd88d480c725dc3ab896c80bf34043b289b280931d5c30789ac808f0f2c55540459f3e40fa015c59b1ac10016013800506920072014c027000a00343f24027805200ac02280470092009c03291ff0eb6018c47b8065065a022c46d8323071e017c03586ab2249022e47f8029005601140238049004e017c0d087b116720edc26786110d820b5c3d1406580d6017c0d0808b11a6019446b852907750196035805f0342022c4698bf7005200ac02280470092009c02f81a10286133c30886c11569018e014802b008a011c024802702c247f403180650e4219c433988f31cf61b0402f81710bbe19a20b0c05f02c223dc0d781dd11e6175c73d86c10a5507760b088f7008a011c0148049004e00ac0a184cf182a017a0a1c05f028606d446541af8ce2058447b806300ca1c820b0c16111b60a0455b81af08d2238a0d7c16111b60a0447f808b11a614043a48323072247dc46b416182c21ec43d988ff11f606bc471850103ba220446f41dd8286232c322805f0342022c469806b0092011c022802b004e00a42a98d710b421694473852911ae2a0407c8aef0572133c3c5861082c3012402380450056009c014909511f6058434a81dc835f152432741618286232c13f909511f60584322805f15ca3f94122873709fa229c0fc8275035e1ce464442758e7e05a430041f99f3e17ca0d7cb131622375c3d041618286232c32286a90e6e12cc09cc18f0c11018628e84351a26315a02fc1af11be154c02f80651c2a06bc46f85531ae216840b088eb00ca01842e981390286232c5998e91082a07e4471858511ce00c471041f980d6017c0308c370a02157428e8b35118d05860d788df027201ac02f806100ca0fcc23288e3088230dc280855d02c2150a0d7c143119606bc47785dd14d106be0d788db02720a0455b88ff0286232c0fc864900d6018c03083e7071e11a447184f70aae) (q (ReplayFast.packedGroup 6 0x9c3f3435b804e28321a4c0271b3d0c8e00680271f550b26013800d05910bd600680270fad0bae013800d07190b460138efe859b00340138da48583009c7cd42b3801a009c5334281804e0d8213ec00d004e14da13bc027001a3aba13ac02705e909be0138ea88497009c6d34247801a009c6e74245804e00346e84225801a14c210fc00d1c85082600680271ad107e600687c083bf00343e2419d801a28220c9c00d004e27ba0b7c00d004e30b20b0c027001a0ff20a5c00d004e1f320a3c00d004e1f72026c00d004e01320a2c0270f9503b601387de806b009c01a40e3804e1f6a06bc027141d033e0138b42818f009c4f94097995a271a035c66f09ae350a005c00b137d0116022845100e616e47cf8fc70e0601ac1258d43139501ae0228f9f1f8e01cc2ed89ca808b0044022806b13ea11444f6806d210a0fc45f0406b808a01cc55989ca80a319042ed8050808b1d34022828d002227d408a8451019e073c39f850500d618e470b81950c0a481c318841508621be40b88889139601d45d7850f220101ae00889f5019e073c282873f008a114403581691eea3a343a68cb9194501ae00889f5019e073c0358505191e035c83782a7012e031c75a89ca818f286406340d7851a07e415840cf808a004405840458e9a0114066c5dd17d9015e18782d0808b015402b801113ea1d0c282804500d61c2c0fc80c7040e3292063cc1b1aba04540c9811501d901ae28284c5202e272a022c73f0a0a1d342288ab90c6a385c0b481711a92272c1bc8ef91962211a008c0cd029600441b1805e80230c4443c816f02d60a340228f2f019a0a34008803f0296033a022c011007e052c066917f04120c4439f873b0e860aac156819502d601ac022815d050203f4226833b009e43dc1df87ab0dfe3812022c16902d6010401f80c7008a0f040558ca501fe051a022c0d7001e19340718b87008a1002071c55f089a0e140648cae801f1ec472c800e81af11447ae8f74818f05ac01f80ce80d705ac3a180c700d6033e0678ca521ed033e07e833b21ed01ae2dc8f9f0b7601ac12387951c96272a063c52d0e861cec2af815d01ae03f4657833b21ee16e47cf806b077e193455f8e0a80230c4400887430556064475f40118296157c188801102c2031c0a280e302ba16f46ad80cf01ae077c29f40e3818e157c188819d01c6091429f419d828a031c0a5801102c245fc2af8311015616f42688274828b031c066814b002205848bf855f06220a34140854101560ab41558ebf011a03240be821f045a06741128f670906100419d8415070e0f548728d370bd24522063c14b00220584066855f062211340a2826f02be010c063853d032232aa063c0c7056509be18890f704de02ac02783b3080a100413b87b484df038c29e8245811a42946554145862216f4299815d028a038c2028401011a09f43da41618abe45fc18881610b723e7c1df82c102be010c13784030f6213fc15980d7048a121a159c19105650b067cf83bf0b72157c8bf8311080a10043d8826f09fe010c04680e30a6609d623e82459a8a10f20b0c7490abe45fc104831118762cdc29e844d009e351416683bf087a13fc24380cf080209bc022cef50f5500462af804500220824188816102be057402182eb048a30ec160844d001d09163a4815f008608241888f9f04de0efc20187b10f2a0914228846b0c9a0a3413a424584de0c442af82450a7e087c04e8ce104ad0bae0a580cd18350b06146828108a211ac326827587122e12122c2b31956031c29f4161819a157c1888161089a11cc07380e901560234027804304de0644200840b22360efc39387b482c3052c066855f008a00441048311048a0a342a0809d05563afc1128160848b0c4460d87491f3e0efc2028401048a1e541378eed1f5e2fac3264245880a1cac200414b819a157c28282c106ea09d40a580310b6a091488c4161981610020a5c55f019a01cc0a582c106ea09d48bf8311051a351421e847d21ee14141f6816117fe013c27c88f484eb01cc14690f707da09d2160c14b019a01cc104831100820b043da8dc106c643da160c0410a0a157c18885b509f632ec1b1828b07da058413a8bff224211f2100c5dd15f5052e066814b040232ea140c55f051a150406382ac8403057413a820117fe013c27c828084030d8c100427586c611340278201876608047f0414b82ba141403980cd06221ed4122828d11ea0a0422682750296013a140c5050abe44642a08031019e121213ac0cd197509165ff8073019a1ed41888cbb06c60a2c4ed414b86c6276a066c2750622052c591850506f20c4404680cd051a0aac703877f048a15e411690a0819b2c8c3b48245019909d61228ab31d19090e1218af680c7143403a87e306c62a1202fc05f00c509161bc8c4f1761064e0c9835a8443301c4ea41f986f2306a0adcd5d02b507763b2897882c30ecc7f0824308010116022801312c501961469082808b0de4188804512b20194586908300ea2e4c4ab4065808a0a2c4a8876512b101160398965008a0a2c46c404586f20584591896080230044175828d008a01944ac81dd16460bac039920283bb01cc4b28961233e05861888b0d055602340be8e0712b62e845d8895e80cb0a34841801105d6255c2c28549051a0c443ab850d12c601d458640138eae) (ReplayFast.packedGroup 6 0x1d2c3ac89b307260e541c78b5302fa0bcc1a0829d03b62264196807107d21164133892b020e26ac06a85a101e2049206ac9ed01aa26b2092ce650ed903c62ab80f081ab24ac4ac874b11321eac06a8f6f0d82013c30881a10c7e06ac6d98dad101e0fdc23e41078e1e0e3c6f189dd0c8e10544c786a10aa613c42d084610ba61eac13a810f0d821a52038c06f07ba0bcc1a0829d020e1d644d9832107ae388c4da839112b21d2c196876307260e541c78b5302fa076c44c8071131e04944958c0305de378c4ee821f0c7210cc38f89ad133a1b34166412580de0e444ac815901e3029c488407191322dec27882190e3e1b043d585a117e612a4067814501da058442c8867098e167c5d4869280df2d4c0be875913660bcc1a0829d03b60c8479383e307c235f4495825f0ec60cb403789ab0bae378c34e89dd0c76191c4d6898f00e207bc1924071820e049403880f110061ffc0a384fd14dd01be0a4810706822264037820f064a049403880f11002200c3fe81df028a11f420e85e480df01d41798899103a206c40b80ed08fa1794213841d084626740ef898f00de01dc5b9891112b215841864767877624420edc9b10642076a35ec75913651aee38f871b0432128c06b46959362226410f80d71c8e174a313c3bb1359076e4b6834105e61c3c3ac8b53053a26cc3af8ef1136a076c4ac839119162dcc79383e11bba072479f806f014a09ac41287fa83b71eb43a581db0f461b9c19641db8f5a076c720894283b70f5c810838f0f5a25b4179834107c209640ed86970ec626ba29dc74b1eaa3344810451f931e0044488402b8056250c2a482990ede1432015c97f042e3cd44c782b511320a5400889110aa214ec015875905a112364d58073137d112e246876684a72ddc22589650c7217543a68e1708a2141431881a104a62ffc35e444b929e24744da83d91b4626a210ac29304290f663d386390baa14046fd856108662c6c56483d908561a540ca816b02d205b422586270a3a3874683833a87b318e42ea850108662c6c0b683d90c7217542808dfb1592147c54b84330a3a1a7435885611636024c0b6816b1a0e387419d8627a172436a28fc63908662c6c0ca86390baa14046fd8561004210cc58d8ac902d205ac0b6851f0d762d6a28fc6390baa14042198ac90a3e189c317844f1a85189e37c8745096a189c24047a78bb233b20c7c18f0c7629da3d0c04d10651e463b0895e8ee731845ec47718eca25423b6c21f0ba11bce760821e883310642f2466b8512320a252c5db13fd0f2631b84a483b7076c668432787960f2402786f30d2e1db451d84d7064e19aa3b6c6970e7219a4193c3270ef1034625080d08e830e6c09383e28e6f1c4c27e873187c204a41f4472f85d20a747938c63199a038c0378e368e5b029c48a472b814209da205c5c907d2044420547278dfe3e7a11bc76512e100ce01982371b621a0c27785870e42172c2e982390b4e0564134804d104d09266b582488e3b252404189168e1701bc15d410596962522077c071020a03ba376c4271ce91b160c9809d02a6035a347c3c71569197e14690008b87170c1f4421180fa021410842fb802e197c34782fa8c273d445bf89268a6b261c1748960806300c429a869d13f61a8c04984391ca514d682580308a5b2c2c5919075051633ec4fd8d5701260fc4798816b1fc500c659180310a6a0da42968b0b20ea19c43ae8ec28a5b2ec407b82930a5914d60188b23033d0fde488896d05f20d2a018c6ed0046184c5858b23006209741fb86710d3a002a1fbcb0b164641d2018cb0b19f62c8c01886c5001619c43bf853507f20fdc5cf90da8ddb2c8c0f2461396460794692425d9616056a0f2c55d03ca14042ae85ed161641d42ae825d1616184c314896c83cb33ec28085ed16161dfc28c9075067e0fbc1fb807503ca37f47358af083cb0c5428085df19f61dfc28a83f914fa10d4257866d1c6605c40bb81e50e8a1d34325425d8dda1b8c12e8bb08ddb2c2c73546e3811e1382309c61324362ec42498a7c8d8b175c34e85ff0c5710d431546ab932a264451b89968d53176482e469f8e7e1462270c31509c11a6672a868f8ff205ba186c30d160119ee2eb89fe80c726cc4ce879d0a921d64031467589fa3ac20d7c5df035d197636881928c9f1b0477942a38546250a31fc16f14da06aa315ca7d14910bee0ac82fb16fa3e6406246239ad60e3230fc0ed10ce1a4a304c6731301181611a835a886f16e421b45f5831a434a2f9c289194d17b68b689fa8bc7024418988228b6b02441898b068b371fcc07145998706181a2cbc6a116f6164e0a883228b13250c7f1896c86ab1d3c1aa454d831a156229fc94905c6257a29bc6cf236d13ce0d0820709e514c68ae829a8a5b140c376452b832a3a9a108c19d019d009e0b080ce801b003401382108a53009c6b34039804e00e2292c027001a2cc227ec00d004e33ca27dc00d004e273a27cc027001a266227bc027001a246a259c0270f7912160068d0e8543003401382a088fb009c4664473801a009c8c3446b801a2402234c027001a3c4a221c00d004e110a231c02716a1114e013800d0dc5102e0068b2a87fb00340138af487e7009c5ab43ed804e3e9a1eac00d004e37821dec027001a2af21c6c00d0e610e260138ee486eb003401391c886c3))) (q (ReplayFast.packedGroup 6 0x29642f28183030a142c23382a1049640f2022cea3135e003c12e89b2806f16b40a3885e801f33fc01b89b10ed2003c60d40378ed200ac4a183d7008a26743ce85490f8e00dc2778daf0b96174c36686cf025621fc11240378056250c022899d026e1da43ce8755135e03544958037067e1d4c4da83b7155500de44c81370a92018c3e380d7143a182c01b905305360194234840d009104de1ac868920a50356015894300c601144ce8755135e16743b48c1b076e15240e387c71132038c405818923620a6a032c6cd05e901160358d3c805700ac0ea8749183500ae0ea81ef1362017c02289ad03aa26cc0328959026e26bc1eb836303b619ec4d5875319ce00ac4da817d01aa2672015c68119ce00ac82941db86c60a2c0ea89b300ca0a8c09b89af00d626743ce850d00ea0ac41bb81da83df075460d81d5026e26bc58f805e808b04dc4d7804513621b940f787470bf61ec45268edd11d101160ea8c1b0e8e0754181879d133a04dc4d785db1366018c0328959008a263c5e485a113da0f045fb83bf034232e402741ef83aa306a032c06503ab07bc256816903a907be09b89af03de0b7c0ad874d0bb60de4555820703722ebc0b48cb8860704dc03589ae83df256416f89b5026e26bc0f789b1135a1b2c1818bcb12550c0e16f89b5060626ac6728d5c86070c3c16f89b51aba156457042df826e26bc3d78c06801f1d243d8800f1f3e1bd47e2400f8f621d247e4800e8547154c2ab851e826f19544e5875b026d07be1bc8b2c83ab1d4418181d505be07ba101c2071aa103760348d47040a3e7a035c50104060374585897f00d6177c151894300de25b45e88793074d0a8e60387931a550376101806b01ba26b4107c9b300c60e3c2ef805f078e0edc4ac897f220a0ae449581a1042a05f40c682a28407306c28085df00d6056c10383a704060ec41e287b90dd238d2101c0dd135a056c1d38207136a01ac1c7835513622fbc3dc8ac50b420ed4018852d03ca11042ad80b10a8101ae1078c1b00d61cf410189ab01ba26b410789b3061a2ad436086e70c2226c446884f2861b083c02f406b840626ac06e89ad041e26cc03585df061a1eac36086e70c2226c40d08ce702fa0854680430d9836083e2808723041e140418689b501ba0d543af833112d90d562ef8b230d2e25fc09a866d0cd21dfc26c8f8d067e14542ae8f8712210cc655a8aab04e229c474b430d841e081c0ad420f8bbe083c5f18942841f2c2c4bf85df00de25b41498bd884070c34107896d0662250c02f869d04050cc6037897f16161af2107c30d0bbe0a4c55a8207155609c4722833f02324184688820f086a0e4c303894302fa05a47bf8e8512b10c3606e85df136a35bc4b68ab5155609c408c80fd1a22083c53884351c721c946cc87531365080e0ca91bb086a2772035c06b155609c409f8c5c80d701ac06e896d061a0cc43ca8759040626ca198c4df14e216f2186c6e703dd080e5858c07080625fa035cab502b6177c03582031f3d037606e85010dee177c510909b02ee321c29040dd936a177c280874d17a2347a032c0651365016e3a3805b01b90b0e3d68a9481bb03740dd892b0586018c17e89b3184625fa161c0dd037624ac0d0869312da1d1c1868c23184e25fc4d8806f04ce250c14486950f5607441c782c302fa1f0c6c440dd8d2625b406e89b1184e1af206ec69312da03744bf8c230d790376349896d0e8e01bc4a1828901ba0b6c17f82d5015a244206ec69312da01bc4a1870f0e8e1a543d5902106aa176c06e806d066218b422784d5079e19bc34e877502d6458432943558d2625b403789430e8e1a543d5838f06aa2cec488435580de250c38781591d260f8c495833f06aa4584380c17d096d1a5603789430e8e226436087010e0640840278c9f015224ac4888eb11d2612146c24693a426351c3808fa3009d16d63a882890bb607041038cb9066915660be883e829b053405080be898f0cfc52444a98eb629244d7448b822e3cc2201c06f12850fde0578542872b0dbc196439398a210d461843259e861842186c9b30eb225b46a386f713950c061838aa305db41bc79842d18bce26aa166cfd50659083e8d98b0483df347c4da41b98766324a09bcab313690196181806515c23402032c76902d20b7c60d406383720b6c3b4806512560c0417e897f00c625fc488876903dd01960dc8065135604dc4ac82e912fe33946804137837201944d58137133a15243b4879d1466334a032c7690372019417482ff0eb22564488896d18360f1c2044065826e26742a487690f3a06e414a897f041e414c2f3850b042e0192107c1b905b61da434089b104fe340460d8363076e1ec420141098212174a09bc1b90ed204dc4ac82e905da25fc48881efa32e017a09bc1b9051204dc4d8820f122207bc67f420f837216d40ed8a5c826f06e4144813712fe0bfc2458910826f06e43b4820f026e306a107c1b9232e33fa0f7c1b905b60bfc4bf8ce515c2076e46889aa83730b6c3b4894305e60bdc171897f125625646808c1b07621d2c65e412581420582083c39b032503564bf81b912b20a2c2ac8a8f056224ac7dd8bcb0d8228ba032c33f12fe250c0328769113226743ce84270eb2143408682d080cb15242ab899d00ca2442038caab135d01be19083d700de388c4da839112b2) (q (ReplayFast.packedGroup 6 0x165444c896d065a2dcc1c88bb11ab202341fe809f12210a9e1b78d130d460cb2152c2a3133a01d42a4800f12fe06cc4ac850f009226cc20a82d105aa26ac212898f05d22b543bf896d067e0a9c152838319160e440c081a107c60f840ac8259169a244216ac2d515aa1dfc196838313b90b5654b869d0d62045c1968ca905162a8c3c98a3c85a301d4151899d0a92003c4bf81b312b2143c20a82e90586165402489b311321cfc3a1818105a20c4c15389110efe1dec0ac86710f5a02fc4d8809f05aa26ac34e8d15186a26bc4c789ad06a713c451a42d58bce11641fe42d18e86060403a82a3133a1524007897f03662564287841505d201244d982d1067e0dbc1c1896d065a323c64583911a1a06841f089ab04b210940f1801f131d0b4602489b30efe0aac338817d03360b420c0c2a3133a003c4bf81b312b20ba403a8549009226cc495818106861dec15582d50f5a05f404689b112223a4c1d681590d5d0d0e007897f009226cc19f836f12da0cb443d8c070f5a26c216ac04913661dfc1558bb1152e2ac4380418192560a8c4ce800f12fe06cc4ac82e900ea0b0c2ca804913662264153831d0efe1dec04686710f5a2ec454b89b1096e26ac1338c6b1dbe06045ac821e836701d4151899d0a9201244d9800f12fe1d2c1a1891120de0bfc0ac80bf013a06cc495835305122efc16a41b38e9606ca1a9c2a70ef62b043d6896d05ea26c21a1c307011a0d0c88180ad1e350d0e02489b30e7e102459d83c7204205c419686fd189106ce0d98a7885870a8c7c0899c8547140402489b3001e25fc579891105fe0564151851d0a32018420a855b13560d0c713802315aa1dfc0ad832d067e17942b99025079e0fa44d889ad0c96096438982670f3e24aa151c0491366024c151815b1d1a0dbc5d842a38a021d246958049136640944d8800f12fe2bcc48882ff0aae0a8c03a8899135e0cb4145836f15aa2f641a383430bba26ac16189ad069a25645058bf9029a027c20680c686872f544d540618a3a018421a85fd237501263b48c1b0e9234043b48c1b1a7a003c02486e71c8a1eec1e587270f4901266808769183628bc024420f81ae3ffa024c20f0092013a107cd010ed2306c46e8d3c809301244d68769183634f42dc820f1edd01263b48c1b1a7a340400787470dee0d0c4ce879d00920d4c54d8e4b0f76152428584150bb631944c78c85135618dc71c43538ed2306c69e86f7145e3402024c769183634f43a38d01009212944a143439a7a176c3b48c1b0e8e01244a18d010a0227fa031c55b15cd012669e8769009201ac3ce404986aa003c4bf835300c60d0c14d8f7304321da460d8d3d0eb21d4c44c86c10dee1b9c72289ad1362048c340868721d601243088bd702c2051c40380cf1062062479181a7075d0d5669e8d01001e25fc7b9867106610d0e007897f06a6018c2a28549133a140475c829c8663177c60843278bba3132181c0ad0e9a150c7ef8860857f0afc3f7870b010e043479042bf8fea058472a823f057d026618380992205068e14689b5184a26c418189110d1624ac007897f04ce0bf444c832712b20e445ac8c8b10f63bbc0d18343043e3ac468d8720864f1634703430d8812408405685b9070903d62ea82270c7203d41bb4303984a26c4007897f1132155c17f815905ea24ac0cd82b122c2292403a8959135e0e446458b73018a05348e583e70342027c00a825903ce18ec32389ad131e110c5fc42f5801e25fc0ac855711323a4c6c2838f072212144ac85d11d621d2c3274037897e00da11cc28b0e960c1c1e3858d15823d9c16941d78a92358c007897f1132016c4d68b3b081206841c790210c220f8c1f08d6b097605440ab8239004d006e5d2836700360f7c0eb42df84ce3a4c6c2833f090a316a161c05b0e9640941b78069158205ac7988fbb008e1afa151c00f12fe01d404889110aae32620edc5d518f504ae2ea80718e8e309c1e482c280571b9c3d68697171a0c9c3d18d9b06e61ce45228cb4801f00ac4d98d3d005626cc00789ad00e21d644b68c1b076e27b2038c02b183600ac4d98759001e26b47cf8703077e16e43a6802b136625b452b8abf17a634ea015c02b001e26b403882a3136a347c1b484a8805700ac59189b0805726ac00789ad00e20a8c4da802b128604ac4958d1f1d0226bc0ed85bd09be135c5fa41db801e26b40158943135604ac4958e81135e01c415189b51a3e0da41da8aaa8257003c4d68071054626d401589430eb626bc0ed895905c6056c1b4812a85473f1c7cf425d86d2104a0f7c18308c504de10f85290ba101c600789ad03de26d403889590ebe25b409b8e8c80e3003c4d6802b03de26d412e8e6b12da0ec41b480708487101420087b30485097600789ad19ba35720f7c7af1f8e1d1c23841db8e9a176c0dd8cb907720a44802413786d2003c4d6802b12860b8c095c12b155501163a685db008904ae3a685db071e06e4022caeb1971003e01589431132003c4d9804506d204dc4ce854902560e3c1db83b1037226d44ac84bb05c61d6c15c89af0352076c2d587c7048e325c52489aa83b70e3c1b48b2d17dd01c63ad80708257003c4d980450256003c4d9804506d22aaa09bc06b026d07562d08789186e15043a8809d18c6256209bc00f13660114095cfd51d190356212855309e2) (ReplayFast.packedGroup 6 0x21340f88f030cb10196007897f000a250c01589ab00a219cc0708a371d8201bc0788065010e1b0440b884d03e2127432c40f1805626ac007897f000a250c02886731bd616840708e81146e3b04037896d0326013440c884f102a07c424e86590d821b0c6a389ad035a25643a38f5b1f71038636491b6810f00ac4d5800f12fe00144a182f31d82226409880651e461b046d880ce80a300ac4d58783009200144a1800f12fe0bcc03788990fd621d402889ad010e11f41a88f2302ae0a7487583e90e6e043c38b860f04ea173a043c051135a2264007897f000a250c1798049005626ac3c1806f0fd621d44d78ec115b636b40c9812302a23914032806d00d71524035899c80db387c2e680cf021e2d92032c0051286003c4bf806f12da168409781311a8e478c4ac40519132003c4bf800512860bcc024802b13561e0c03787eb01be24ac3f0885110ea26bc760805b0e8e25640288065010e263c2448553079e01b4338849d0bc9037e0c18be518860a6c086847c810f016c4ac87470f06003c4bf8005128601bc02488750fd626bc01589ab05e63b0444c805100ca263c2a9806d0b4227b41c78f23019e11f44768423095501b62e58ec711da033a032c6411f4101460028943001e25fc179889909d213c4277898f019e014479181230732064a015c783001e25fc002894300de25b402489b300da1954015869d0fd621d44d8806503b626b2032c04913661a742eb80871256037c070806509e2263c60f86470d1a2672070c04913661a740028943001e25fc037896d05e622643bf833f1b360a6c14e849b02fa043c6f180cf0c8e08641328b7b131d0196007897f00ca172c2e9825f02a2064c27e8f1681bf15242a9899d1cc6263a032c0051286003c4bf82f30e421c7c27e806516b203c44ac4087809226cc0028943001e25fc037896d05e622641778267010e1dfa046c26721d60fa43988157043e19d2043c33f1b360fa424d8157019d01b602489b3135e01b44d68087011a037c49580e11cb626c2070c00512864154007897f05de1e0c037896d05e6226484886c31416099c4ac8eb103420e34147874b078e13a43d082d90e623d9c5a040df809226cc0028943001e25fc037896d1b0e26c40e389af00da26b40438049136600144a1800f12fe2264361849901be2674070867709de28d2070c5490f8e178417980e3101606243b540df810e01244d9800f12fe00144a1806f12da0bcc28080998efe0cfc72f8d9a811b01244d980051286003c4bf806f12da0dcc3bf4087809226cc0028943001e25fc03788990ce22a5c353810313622fe43618dad146a282c24c84ef019e205c426823b08221962036c0491366023454b8103001e25fc00289430ce226bc09589b100b62564036892b0c7617541798899010e345c13281b50e8e18c43168a510d82048c10f8718811b26bc02489b3025626c402d895900da24ac31d85d51911021e4d78049136604ac4d8805b12b201b4495863b0baa021c3388c88810f26bc02489b3025626c402d895900da24ac3a3871b0d8245ca036c0051286003c4bf82f311320bbc1338b5900da195c3648c6b2036087a036c00f12fe099c002894305e622647588ba71e5a102c338898f07b217bc806899c800b00140468087125602644ac83430cbe02644ac80871256003c4bf815b1362099c17e8049136600140368f3102fa07440d389ad011a26ac0b584b70bce176c37b86b680db0234043892b013225641a1800f12fe056c4d8826705fa1e0c0028049136625b419681a319162dcc1c882f510e6068404e83e7122226b40a487470bb61bdc0368cf70c5a009601280e08133021c495815b1362023400280491366037c4d5818112da0cb417a85d7013224420c0c36f0cbd056e0468049204a26ca06fc0df1222003c4bf808712560234002804913660bd46c2896d067e3cc40b5806881bf021c495808d0512003c4bf82a3133a0bf4002830721f20ab40be833f03ae179a043c087000a17d2043c08d054626742a4804913660a54007897f11322564174818101be142c28785910b2a1c2c0ad833f054e0f8c1f08b8b02b226c404382650b35056e4ac818101be01244d9815b0efe0cb4338869d0bca26aa0c0c08d000a01244d98295001e25fc1c7839107320e6c2c4896d06de3cc40be819b0302361c25b418192da1e0c0248655008e081443a88e90976064a06fc2a3133a003c4bf895905d202340028549009226cc44c82bb013a060419f836f1a261d041f183e1065a3a8c24d814902b2055c60389110f5a0c4c67e80df1362263c00a82650646109427884650c3e44ba0c0c28d054626740468783009226cc4ac815b12da068c4d5832d180e1eb44d8800f12fe0ba415d800511320ac4864817d122244fc0ac809f07c60d141fe415b85462674007897f05d200142a4804913660a5444c832105163cc4864819b122226ac0ac8d6307c60f9c1098ee90501023602489b3001e0232002c0491366003c002808d936a056c7468221205a1ee2002c075054626742a480491366003c4bf82c30b2216540d9895905d2143c20a82d105aa26ac21282a50ce20a9c2f3817d011a0a2c0c082ab038e0c4c4888159018a1164002408d854a19c40078049136601d416182a3133a15244bf81b312b2143c20a82d105aa26ac15385e705d2))))) (q (q (q (ReplayFast.packedGroup 6 0x19c436088f90bae19a416b816b13ba1eea1f6c415086625042a48b488273191c0298487096a04e21f0c3c912910f4e05c8b5e8797004c1e08fd512750f263b0802a87831d9401542518e36128c38f402f96760944204402d805e00b21dfceab15ad08761d8821c80c3281c03043258e9a0c921dec74910a503fe2b280fe81fb159407e41018aca04021dbc565092d00162c08004876b15f400240f781ee001207cc0f900090ebe2b88004875b16cc0024393892a00121c6c5af00090e1624780048707124c00243778a0a00121b6c50300090b9617284f6805b00b425943679a4a2e421b1c3bd0539002600486ba86b3158467c43559f7e13e210ec30b04390b9e3a1843a847304542fc42118c8a2952039c07304710536173814c800f001c10842d78e920b5a1a6c6470f350d1e0158ace868700241f6433b8ac21b8a19ac28f06690cbe2808cde86570c1434d43258bb632e213cc64704f10c5e2c28c8485eb176468a42dd8bb6485a069cc2301a50a9e153801285ab301c00942d18ebe259a152c21905e60a92161c76900250a964eb82f91216029c6af42a38af2001211dc57f0009088647289668433275c6af893d05fe029c48242158b0600120f8c7611309034e3d680d30a75076e053811483af1d24226902122f1075628c851d0ab63e4a0dac5450c421134701417b9f3e1e6466a40b99bee004a02fc74b1f461afa009cbc10bbe004c60d805f017239141e58aab03ae004c02f8293000a1d5c60d80b90dee271472283cb02f606d44b182e905c626241b1894c82f70cfc009805f052607540ed832f0026306c05c80050eae1bdc4e286c11796184449a81a102f605f40c6829b1299076e009805f183602e418b8e4483af004c02f8293183602e4722820720c1075600980050eae306c05c86f7138a017c72283cb12c606d40098c1b000a1d5c4b180b9015e39120dac6c10e960c920d9c6e1035f052c43840b9802600143ab805f18361a3c4b18ab5076e26241748bf5040e177c6a184d5071e0cc405c8a03017502e60098c1b00be0edc002875713120ba41c78671137a179c15c817d00770684037401380e643dc00980f90526081c2ef803b0cde32cc1988a15092a06e47ee83d28077004c03990f7052603e407b80b9007602242bb81ae8173004c03990f701f21ba42ef829301ee159405c8505035e19c432d85791f66137c2728c0f0e1906be2ef90331e9e010c027832b1a9502e64de87530919004e03990f7143206cc03990f7036a1d4c05c81af00e643dc0d981b50ea602e419f829304e207541c78012817301cc05c41b580e6075c0d990f7036a06be1b681ae83af06cc03990f72352375a0dac1b300e643dc0da81d597ea09c424a8fdc836b0cfc03990f705263e2c009c07321ee177c1038012836701cc87b82930366124c24a86630cca196c19e833b215a0e3c0dc833f18a2013c1e2801393ae01cc009894d036a258a009c9d70ea6004c4a781b594260a6a0d9c57f00e6198487b415b8a0224740ad89651b2a2a440568751189a136c14781751fba0b620adc9d302b62744591898b123a0ba4579894f036601d4047829d15622e620d9c7351239068e1b7834682b724742ae89d30e1e068c0d990cd02b626fc1ab836903ca27340da8e4d0ec200120dac08f1c0d06ce8cb8356834702b43a88aa106ad056e4a785e10e1e24744e9855d0a021cd428a8075011e105414e8f0d217d04d60e485b082632d9c4cb402b80e600aa097d071130104ae23b8e44821f055c2c9410d8c262d9c278871f1a3219cc81140f1924a3a0c4c240e18b0a25f2037c5df042901ae280910e80b731442f5404986460b741f491cb069e009a002c02b1d1a01ac002400f82fa2772002c02b1d1a003c4bf8005128601bc4b6805b1356081c02489b300563a3434e85d7000a250c007897f05e619b433484d91f1a27742ff817d05360cfc53587250f71016e007897f000a250c02489b300563a34037896d187a003c4bf8005128601244d9808700563a34037896d0d2e016c24d8dbe810f0bcc76d405b8e1e016c007897f000a250c1798049005626d4032875b11320d2401a8be510aa216c49580f11222021c07040f182b20b042cf836681c3003c4bf800512860bcc01589b500ca2264067870f131e0384078820f14a60582078c02b136a16a43c686db0c4d038607080a712b103860028943001e25fc17985470c4d021e053813480cb0d44791829d0f12399202dc02b136a1d6c7468049136600144a1800f12fe01bc4b682f3113201444ce8501074e1ee434b805b082a3dc202dc00f00563a3402489b3113225fc0028943136a1d6c028899d00de25b41d387b90e1e0bcc2f485e5030a016c47684eb16ea172c2308911088215740ea405b86921a44791815710ce0e841cf8dff009901463e38d63164a109452c8c850432098c0c1824b06921f442788dbc8057003c4bf8005128601bc4b6802b136201246c389b2805700ac4d580051286003c4bf82f300de22647608051146e19cc20a80e100ca03c408680cf021e0d3404381610d8605444d685d100b61c545ac8958821f10542a48553133a39744c7410d800a250c740892b001e25fc51b8db109de23b421186c31a7e263c3b389ac81e300144a1800f12fe0bcc1a88db9053a267403a8e650a02151428d4087902e) (q (ReplayFast.packedGroup 6 0x1104199847e80a7113c21d8b7712420eec44e89d701d205740af895d219a1b2c0299203052e09cc4ab429796ee24841dd895d089e22744eb80e902ba057c21d90cd0d96014c88b89390a9217a414b850e80b3113c21d8b77124243342af801f089a016423f88f109a21d741bb82a280b3113c21d8b7712420eec44e89d701d205740af895d219a1b2c0299203082a0164139c1e522c901664eb8b7701d2057c21d90cd12420eec4ae844f113a05743658053087a113402c8b770abe248400f84f51a4611fc1c3875d06ee0b4c151405396ee157c490801f13ae0b6c323834d1d32014c220804f04e62a0c0f540e98876480c19d8b771242007c16d855f01d2026c227843b219a2ddc4eb81e508b10cee5bb892108ca0eec21d8b7713ae248419d844f113a433400f82db12ba27e456284410abe0ddc0748d03000a0e1c478847e88cb10ec866875b0ea614fc524896287270e4c33344598eb614fa227c9d712422ddc16d87288877004c4eb8b0b079214fa209c0f70009104683a90da85ef0a5417b8282880b286c4e8413b82760b62201ca9120b236521f6c6450bb232221e6c5011b1d0f2e83783ca844f0ddc11343cb82d635da1dfc36f1fc62a8c8378a5e819b0ddc3a680cc85e3020c1788a8d17990dee0e7809d1ff90b4e1d6838d009d02be05781ce856f16544354287854644d4002424f9b52338c8c483b483fb158455741bd8bba444a013c15702a2009a0dbc761138104ae3d482b70ce202ec09583cd03fa01540db824f1fc60cb20dbc67103fa0154017874b079a06dc010864d051200ac3d587a30f5e03fc0de82d90a4e14bc2998bad0e8a0fb428a8439008205e4143837a80ab015402c915883fb015402c867122b23472095c2b70f5202ec0098f9f0ce21d2c0158c23015203fc09586c10e1212ec26e84d309b20f2c0fe8c3723761dfc25c833f082a144c2fa84a1077e1a943398fd10bd20b4c499861103920fa2180c041237507f60fe80ff022a29d41f6845707fa0b4c18090470806272448c867d0b0a174c5c98081041d100e33989c100f6183a1fec76113710fb60fe8131062e2a742c28a9e879719c420487970eed04ae7cf8671015204aa180ceab05fe19cc48c42d393ee19cc0b3c159123104ae6a3832c81ff261c304898481531d2c05480d98a02317a054c3bd1f3e308c3a582890056036437e8e450f2e3d7c05480af05a605a418085df02e219b41db803f02ce03fc09540d99f3e1d2c3d5902101b21cfc333849123750ade03c8012843711342a141fd96ba269205dc0bb03fa24fc15b83cb054a19043a384510f5224e410d855f0bba0f842a091631f3d0f8604e80ab057a3d747a542b780562d7c05d81fd1f4224fa10cc55309e23b1c10c41fd805607f45af42198b2e1b1c5bf41fd8aa60f2c152893d0176182c446802b0f06195405c894b09e207f43dd8769043216842d385a313da0e3c15b86711ad60f844a08585062e1acc2e981570c3d0f8605d85db05eb1bdc3b942b796f62dfc12f845284330f2c05c81fd0f7624f44a580bb0dee176c0158bf30d4216140ac8941120a14045ec855d0bda31820fed0850175077e2bd85cd0b160d0a0b6ceef03f9034e27885530d4205b47638151043102ee1f080bb128a00ac3b2893b01a60c5c1e9894081a70fb40ef86c101a5077e4a382f50c1d034e015876512760f8405c894b017625140698947111a1b3436783fd0b42169c2b38d4702de0f4c17a89391282185415b8b930a92142c20f870b03bd0ff6015876512760f8405c894b128e1b3c36683cb127a00ac1e98941172615242c28603179e1a621f6c02b0eca24ec1f080b9129602ec4a283cb127a004c3b48655128e1e0c17a860f19861b0436683d312822e4c2c283ed0a92142c20f84270c06168427e81470ffe213c077844a87db00ac06987490eca24ec3d58d47071e0aec49c43d38e9201aa17ac02b0eca24ec49f82f507c202e44a580bb128a251c1e5893d111a1d2403d806b128101ee5c985490b0a142c20f860308920b5c425884300f6052c23e8ada85eb0f8405c894b0026251c0158dad0ce20bd44a085490b0a0e8a17ac1bf1b7d0b5e22481f9108908660b081fd88fa2dea069c3cb043101e63d6807901a502ee01583d30175075e36b8a6e8273080c59440bb879624f44a58947111a00ac09c893f021e1b0447c80bb0bae199c3b990e11939043e27885531d621c6438f825f03ae11140b685a702de1f4c0fe810f02b235946de41fd8ba641142c5832283af13c438f825f22d23ac42a9846508c2359478c86a10ba6169c2d1858b005105b627885d11b1a043a09cc139079624f44a5816d05ae008448f8015054a251c5d981a1034e24e405681d70a8207f47cf42d780560fb417a416d80560fb417a816c827300ac1e5893d12960fb41528947111a04e42a2816d0c8e157c2ad8905128205642c28b930c060e8c2e9808109c613bc240832308820f9c1f48bf9071e121419f8949155624ea0b6c3cb127a252c48f826700560fb4446855f05ae086c482831f1d2621dc1c78485067e24ec67a8b3c827300ac1f681391296251c01582d709c611fc2208bf9129205b405dc757017505b61e5893d1296247c13382a50026175c48f89dd02fa05ac0e886690342069c722816d1ebe24e216bc91f079624f44a58c6b1d62) (ReplayFast.packedGroup 6 0x10481280610ef61dfc75a867101a20a242f9874b0a021ea45ec805d1ca6145403a805f03ce408c09785e702fa458415580170f32149c16c81a101fa261c4c186c3021903f66928367141624644cb893302b22c5200bc0610a0240940218d250f5204bc2f285e7204601d43a582b500560a5407e85430882115425d84dd032e1eac1c781df12f6242c4928017029e03120efcd251ab20d9c0a8861507ce07240ef41e780ea19c42f98d250f5214043a582b5005616842d385a30d6a079c0cb84410a8603f469041e7932a261491389c8832f065c4c38bf91305065e0cb861317f228e46bc892e832f24644cb897505f624ca07ecd250e96027416287ab0d82184c4c38c991231017e0158ac100be03f2068c0d1065904be4c889bb025e1a820bac353130503460208061204a1dfc1458af30a022f643a480230bba192c50080d1031a0a140ba81e6808301043bd877f0f72065c356843880831dec02087b8832f140428e8093044902a6048819680ab015405441f78efe2ec47c980931ca5008614481bf086e2f642ad86b920421a7c1118229004205d43ca82571f3d075628081d483470a345d88093080d02c67508ceb0161050e21b81f71ea63e7c8138e88807b1dec2808749007a034618e8d20807b409401e406180c217640d18093152e46ec3bf84350b31010635391bb00c217643bf803f00820aa4684404395e603440a18043037e008c10590250a020a241c585d90f52192c19542318dd231d2105c20b008600fc117c36f045b2b543bd822595621ee2105caf304f60bfc11041f593160bf449b4197885e393a021c14305120b6c68985f3055a0aac0498043032e03420a1cead028607ea0dcc76106d906c63668a6e83231d844e6418b96461e0c3388c1882830d3421a908e825708c430341078b4e064a078c399020d032e1798f230e5d032601586ab1e2244ac69284f108c2119c000810f088a1b0c52786cf01a627dc57485e90bca169c822858b227200a201ec5010ab606fc14680951a26065c158803d0041025635c813e807b06fc3d7855b0e9214040dc8be9007a0254117820a812b000c05d80750b7610dc2ad85011c1a03c44b7892317ce254201ecd131a41008601e81bf0f5a156c3a4850113ea14f401080cb0316178c6899161187209540a0402193ea1eb4326855b0e92140429e8539088206fc21b84ff0f5e025414a828d0122344c0c88d21004235d4162848702561eac20a86c10bca183c4db409593ea19342ad87490a0214f401e8075005602ec152809501e202ac064832f01fa121c1ff84152195032e01e87490a0206e429e8095003e0cbc065818b036209b40f140f1853a0d040788b0e83733e7c13681f50371082e28081bf110a14643bf91bb00ea0cfc05d82a5053906e67cf87990f2a11e209fc0430a32047c3bf4117807e27ec09f40b78eba0a9c05b8369033d02de3ae82a70efe045c105819f016e042c8eb83d919360ecc3bf81b905263bea0dcc223037e010a09ac005148e0ce2085c77f06da2ec435180f70826135c0dc89e0816f045c0cf820b0eba1dfc153836d0a0e116405b8bb10d4603dc4f040b78eb61e3433883d723ae48344e4889f17be36043058acb0d422fcc39081490216096420082db016e0c9c4af40b78da6049c15d82b905c6089405b81351076119c2f3857b0859045e3ae877f06da168415183b5045a045c1c28359152d0e161b683b505460a9c64d8e27148e145428e855d070a38747f1819e822f0db45d88a49022e389c28e422d8efe0db41da82a3045a2ec41acc0f7033d08b62588e3b0ce20db40cf80f70ab6398c72e8043186e150428c8415045a1ce439e8751013a3a84065919906b21eda105c75d06da0a8c3bf84b1076a1e0c3b485070f1a1d6c0cf80f7152e2ec40218dc70daa082c4fa89c9113e48343508bf3021623b4232c59f028a216222cc75d054e067c1d9c38d03710a9e1b687830f721dec3bb833f054e067c1528c47074e407472b43858f06067c02dd07503720ecc56983f106da0b4c15183b5070a03dc02d8a97012a0752227c5e7133d110e1c1866c887b03dc677413d827a08ea21dc5dd18010a5e2af801f203104fe16e8383000a0a8c09f8296872716542c8835f028a20aa1c3c5911aca14421a6c5d5185d0cee10286ff0cd10cce308860f0352110a171c6d30cb90b762ed86f90725014e0298666858f110440f40538706010a001c05305c60b1c4a689d700a60b8c05d894f0ebe24ec1b480030efd0b1e02982e3058d0a5e0278e0f05b9000e009829700a60b8c4eb89fb00060ccc19d82c312750cee05d8df8866702ec5d542c381ee286214bc05305c602ec5db853e80b3007c3238b1c80a7004c029805912c2275c1eb8e1921290166029870f00b243343ad853f0ea6258c34e875f20ea254213fc0f70769014e029801282530e3c09440538ed2014c857827f1272154c02c90cd222e2ddc44789d70eb614fc0f280511fb104a6278855307ae1e245f986a10292042c094840104b21c8438f86850d061b4c09b405980b2275c1618a9912c509fe5bb82db00b2275c490827f18ee004a139c383054505764a887650ebe2a2a074c37d087d014e0298059887643344eb875f0ea625441b4896280a7113c44e8b7708764334490801f0776157c4ae86cb2406016402984150c1e))) (q (ReplayFast.packedGroup 6 0xcc05c80691811027e034832c80d70a3c83082d880d3000401985010e9247da030c0bb00bb175c34e877f067e366c21a851d00ea04aa019c03313160b4401980d9131500ce00080330d4e1aa4030805d002e01a4030800100661a9c3bf806b075a0e3477e832c80d7324419f836d076a0a8c08c8067178a150c2a087390ea2157410881631cd63e1c4844061800200cc35386a9019201ac019870f00d2005c15280010ed2140406c88a51336271c0ad855302b2018407c89cd0bae31344b2854700ee0284026886f066501de03b809f017d03e63b080c881b31d74064c06b000200cc3538017054a0db404c406b80d6005c640406b802e253c3ae801706da01ac72b4069800200cc716817d019203640348b530c51036600086a7085636fa064c0010066005c4a7875d00d318dc3538e2d085617541b6877f20fe08ac0348119027e127c37283b50a4605c4317403380021ee46c1812e800300cc000802b019203f2046c1f9033a02348f840c9800200cc064832d0e96036201ec553021e1b3c01e40c980660884019801701f20a9400080bb019229d404380b900561d944a8897112ea151c0898969226600f2089c437005606fc1db855b0e9214042ef874502ee0b9c5d1866e807b13c401e81b1008103f63b2896e81f3032400085011442176c37b802b02ee426c624866f007e13541db40d38eca25d2064c033065902561dd8930806714040194041804e174c2e8858b008101b603f85d10083035c0834033800200cc1e981bf1b36156c3a48d87012a0a4c0a14033800200ac020803300da1d845ef40418002361c0de8a75005626044c889b71376043c0368a4e806700046c381bd006601b4020407f8b163b3a019c1bd002e00046c380bb005600cc036840301fa29d47368ec1007a13c40db810f03621b3c36180d3004e257c2d381a30ba501b63a4910e806700043a4910f037a00046c38033002e0a940648415078e31340bc851c806700046c38017054a06f453a80bb005603e432a8033132e255448689931d8205640f38a6300da169c2d180490b160d4403f856d022500ce53a874900561e0c092803312ba241c08781b106521b3c2b380d2806713c476080330362298c01e80d3004e159c2e9403386ce24542d385a302b2155419491cb0066162c26740a187360284631412592c2059c48c89c30a8e01840f38c97024a169c36281fe81f3000401580fd002e000405d82a51b0e00ac0de8a75010e03243a484231cda03e42d085a70b4606dc08786c10d861eac1c78f230d9e47fa0d1c58b009103f63b0899481f3408c339821880db03140ac806d0ba2183c38a840a818b17342e583a309de009a036c15910821744036821f097a1caa048c03b0c29023e23e86830a4a3c8c0ab83511e663b8201ec6830f910006000808f007a25e4048876506d9024600b916b129e25e44c58341053a01d41f5403d81fa1d74000855b002e0a94047803d0a3201d40cf875f0d2e2e2449d408f8a02023c00081bf1b3639743bf84150ce234ba047c75d0002005c035808f0ab6024472e408f8ac207f428c8d9b011e0312035c3a70f721a5c3bf80f91b3500062808017000201ac4a7898b22d625e44df8341053a021c3b2899b0aa622944a785070ed206e408f891d0b42056403f81a280d700040358723065906e639a83cd02eb389c143406b802e0004001832d033e320434b877f14963dc2000c0170ed205d40dc894f22d6056c1ab81f7139a1a5c000875100d507fe2d085a70a8611043078cc3036500064e685571336262c0ac806106ae1c3c4df88a512ca021c63c89c70a8e079c000812580da049413b40018166169c0c9886501ae1a4403f858b083200020fbc76102e9079e2c38d9083bf37cc49e4179851e38740bc833c83731d740bac0170a0e1da408f85a1075a0b4c0dc8175139a253c452898b22d6056c4df8557176a056438381a31cca38f20bac017023e0eb4169817503730e9c10287b904621a5c1c18dbe82eb005c152811f0b42141c3b48e9f1cae1d6c44f89b917be021c03281a313ee1cd40478075018a0cfc0ba41a38b9a387c232411f823e0ed4151855d1c3a389c72940f987060014054c43d01f21ba2049c515085e024c70e80a8832f12bc6cd41759d3e3e2472b414f83722732097cd990659047e1b68e61054504361c1808881fb1d741b640d18a2a20bc21a85f71b7d02a66cd8293012a3adc3bf40939c3a3ed450c40918a32387406d406986da047c08c80db0a39005e579801680c71d944b3406189ce168c2e8405f8ea20362021c2d11315005e00b836f00860a2419687510a022a1a021c04300c214045024043802e0dbc0b1833f0086017c168875f243a0f8a030c395002d017e4c58f87123900f61b6805f0a31005e57980168043011c72281fe802f005c3bf8bb1149219c434b809300c6008414482b1055a05f4182816b00d233042f38913130226ec49682df12dd00860d18017802e018c812806100420a3404880a90efe0dfc35c402180c6018481280170ef61dfc010803c80c70344031801681b700146d483b481a3024c062c0db15621dfa02fc36d050e093c28a405d8eba0772020c97b130a261c07f81748003349400085a50b4e168c665898b123a25944e3815916ea02fc062809f08ba031c30a4017802e29240fb40178086) (q (ReplayFast.packedGroup 6 0x1da428b82a514ea01b409f80d90a9200b44db89450f8e02bc3c691bf0dba0e8406484e90326087c191800918e502be2a487c70b5216ac3c48f27015e097c29b82510c3d02be0c980af04960702064c59109de3b82057d1fd064645a41a785c2805b1da40008357012a19540348517054a1ee4036813f01b2152453a8db1019236c42a48a750b5216ac0dd85ab0b5236c42a4875f14ea251c3088ac5005a059c0bb8193029602bc42584f1105234c206cc2a50eba29d44cf89a1128245c40a18db11d821844562837712ae06842208751051e054c36e878d071e0e8406c82d909d202b408a91be82a71d442d085a90b56150c512809d015a243c0ac815301860c8c014839f07cd04fe53a89a51376270c4a585490c2201947db86dd0f1a358c1ce8c97017b03b41a4881517ca06aa032c5490c1e16a46b1805100ca325c06b8349108a028641485e480db0d5c04a80690f7201b4365875f074e25c2036c357012a1ee43af83a712e901a604a87b91b0601a2035c69d0cd2199c0b590e113b901a603480950f720d5c3af83a712cd01a6034809506ae0004036813f0ebe05b44b780a1054a25143af896f0bb61d741bb80bd051e077c16982050df601aa0efc30306f6244a05ec89b0a92256c1ce8c21017a16440e0cd650a1505b609f806d0a9201a404a87b906ae00046038db1038229cc0b680c98f1a46fc7db83a1073e13a4064416d9b620a942a4875d06ee1e242d585a902da16ac2d485a116120c0c48281df039e0f9c04e8b9b064507062a4815b038230843c691bf1f6e24e41d0839f0de507066d882a50f1202f62d585a90b4215243ae8377017a05b63e3816c817b1d3449c82bb013a073c2a180bd058d06ee032878902db0c8c8aa413f80da152403480950f720d5c36082d5054a05b444d89450f0a1d7c4b781bb027e09941a78c7e83771b4c36881610f0e05446298a5282db1b4c368854902da1a14341871114a60b8c53980ae82db3efc3c287870da61b442a48d630bce35640138ade82b72bfc44640af804e092c2e9406d80d202542ed87b906ae00044cf806d22e2050c4ab875d06ee056c3388f6b05ba0b4c0278303015d056e5d3815b1b99050e44b839d05d2308456585ab05aa25046d88f2300920c8c511406d8002267c034809506ae050c036895682b721f4494406d8da61b4436088970ed2056c310898d01f601b452986850d061c4c27d80271d8e174c3c5811107c9056e2288b9680db1b4c36886c1112e13c42a98d7916f6294c494826505c606ec05388571efa243c2208159065213b4350806d0b3e1e2c0888f86828700041ab86d30da21b0444b860b073a0ba40ad8621131a03ec529816102da1c4c0a1415b8e9a02542ed8357000211440ce875f168e06844b580a102b5050e17486d30da213c42a98d7914a6013440a81ad1dad01a600089a50a9226ec45080950caa0d5c3b480690ebe25d4050894b0382050c028899682871d3422881430df61be43ae82d3009e0ddc1fb41c192961d342a488a118aa27643ae878d013a01441bb85a11bd2265a034c001134a0254360806902862a740dcc3771e49050e0e0819c80d300044d285490e9a1b044dd88a1012a176c305865506ae1da462a85350286068411f8635033a11044cb8ba922460f4427580691ad616ac7db8348828714d462a9214827f3edc06785911c5d0256167809481ff15244be40959d3e0cb41ab80950daa1d6c4e08611034203fc1528c0516763aaa07fc357012a1b5453a836b037215243ad89b913821844016860f1b6203fc4a48db901aa0e24422813f07420e7c3c4821f237d04fe8eb8acb0b560c8c41483e70b82142a07fc7b906de23841164095865a1ee46cc876900021ee40fb81e7027e0d5c67482a523ca1df419f90b701fe29fc2a4836b0ce6050c48b829b00a2060c04a813083ef00043b48671193608bc09fc357027e33a40fb8115077618820fbc20d06ae395c86b81c71f7e1d6c02882c1132a0eec48b41e786de1de20dec087069106e60008bf083631c1c06741af8b1e3b8a0d2c00119d1068e4bc8fef1bc629044a7419d88a23dda0bcc3e720860f8a029c9fb0602014a0bbc19302c2035c23e8b6e82cf0e7c12f90eb1dde0944140415b925215d476641438aa20bc209fc75b137218744a440f980020e3c83c8033851600ca050c74d0bb60a2c1b780f90142081c261412f814e2592092c009053504661c191ba82270ba464540f986de16d206fc24108a503660b080df0c7d03260b0832308fa1c6a050c9ff156a2fec1038d48813f1d7c4b4409986e60b0a029c9fb00a501ae1e18cb280d306bc36f406181ee381a019c409077d005e2f38a5902610006000803300d2005c219809f0d3a360c2eb89dd183e2aa449286690d821e3c722879702d201844a9806b044101861ec8bcb1305005e034801700020a940198501013226140308220813301a466780690192260c00b803301760a944bd85010002361c4c384f1146a19c404c4069802e00cc05d8783054a000403480a108660f6472d809f0d3a175c4ee8c1f155205f433486c11c8a048c53d8b5312e225d44918267174e3ac40e884e9034a069c3d08622814301a400b803301760a94000809f014203241e085d714f61a74015897112d2043c3608772819300cc04f80010d3a175c17a40a1813e) (ReplayFast.packedGroup 6 0x6432a80090e1e00043b4802700da02540b1917104420a940ad875f12a225bc49d89710576289c1248d630f8e151c0268349001a1e342f282eb0a121b6c0518244812b000401382a502b6006432a80090e1e1da4190809512fa260449e8c971ac61f1c1a4800d0bca0e4c5e3409580da000401382a502b6006432a80090e1e1da404a87870f122ee41cf839d1d8a255c4ad87c7192e00d4057c0bd0c21025600c80090d2e02a40368027054a056c32a870f0ed202bc05f809512b624e4064cd6304921f1c1a485e508e62e645e340958032002434b870f144e0aec2a38095009b16a42d58147009a1fec413817902b2170472a850c817f056c4db895d128e358c15c87c71e4e035c1a4881117ca0ddc05f83a9035902fe2d083b4815f00640048697015201b40008027054a01960ad870f133e255c4d08a270492151c03280958f1a0206360833080cb019424d80779b362862036c001004e002400c876900d245c40ad86550ebe25bc49d8051098a25a2034c01900121a5c63c40278032002481682d100120064816816300021c3c01b9171052a1da43af895112de22444b882e9220a431c0d48d63049201943c68fb70db6009c07c40658b5216ac06440378012006434b86e50bb6046476440358b222d52019c75d2151006600c80330eba2732019c7610033000400c846d215100660198035003100ce19680330012273483c895f003200dc4e08065220a24c201bc293044d00ce00c8033006b0ddc818403380660064004875b131600dc01a894f0f8e271c4b282e90a8e22940328937220a0bbc5e5839b0dae091a032c6a707d900d600480190d4e00d201bc98b12ca002400c86a71c5a05f401a894f1732073201acad5065900ce00090fe805f1d340b9401b85a602ac2a1401980ca27343b0800100ca26a42a489bf139a262c45280090e1e00cc7db802f054a253c00c89c716e21c1c07680d7104e006c49b8035123a04bc49b85490e1e1b641358b5903261b5c0eb860f1336110422386490abe007c0038b9d090500d62a4808316d60b0200cc065005e253c15280011352262c2a480331f6e00244d48549137e358c452808701ae1f4407688270e1e006c49b8c9512ca00d448e80190776266c18c8c8514b22dac23382990b922cfa01ac54902b201dc5e6827d04c500be019800100ca26a42a489bf139a262c45280090e1e01a41968d6303e603344e3803502b2247401b802f126e2594436905517961b5c0134069931600240fa82ff05d224744b28c95138e00be1bb8095005e0b4a01ac321135226fc5b882950a923edc45287690ba202bc06c80f9041e11ec4b24033800201944d48549137e27344c588a500121c3c01a89c716e20cb401982a51cae1f1c383806901da035c00d88270fa224dc03682c1123a029c4b286d904d62d640b086d71e2d00ce4c58009000200cc0fa82ff006e2472019c9a9137e15240f989c716e21684452870f0066247401b893710da41541bb809512ca34b488282b308ea09ba01bc3131d7900ce190829506ee26a44df8b710b421524452876902b200dc3a8803301b20f141e185950102013c28880bf0632027410d4037937e271c0ac80af16e2152445289650db200dc07c80d7038e441413a8d2c806f05642ca80810ba6053401b40f9850203b480540d9852a1da41908033071e0362057c67f1f2100d603289bf139a00044d4898b114a0024387832d015e32540fa893710da006c07c894e803715246b187c71886060c01a80e3010617a414d88550fa6006a07cc74f135215244df803303e60f141e1899b0dde18f42db40af800201944d48549137e358c4c588a500121c3c4b282e906ee033472b87c7010e00d407188550fa602bc6218183010617a414d801b8a12006a057c8a500da266c1608201123901b62a48425190a098c2df8dbc80cb1d7486b90b7000201940368ce90a923edc004870f015e1da43ad889f1ac603e44a48051010e0d245f289030582029c48b40f9800201940368ce900121c3c057832d0eb627042a48d6306ee227c7db875f0ed20a5407c803307860b4c04a8eab13ee0366124828107c502be674875b0a923edc44f89b9180a41e44af89c11ac61e3412483a90db6441407680ae80db3a7c85b8065034a01b43af83770eb60c9c4b9406d8a92002438787691f6e1d6c44f8c0520f2257c3c680cd0d8225246b180871dae01441a481a1132a2f947b0893080cb1d7474f90b700020024387806d01b20a945f887690f0a1d6c44f894900ca270206cd0b70b5216ac03680010b420ddc67487690f0a03643c487510a920a543ad889f1382183c2208543012a1d7c04e8eab122e27dc6b180bf04920f8c040828081b3002438791dd216e15243ad889f180a257c4e082491796151c6b180c9809a02be013882702f102563a88b3b015a06844f4854280db42dc1bb85a1001200043b480cd054a06942a4875f00da056c3ad894920f2257c15d8051013a265410081ce80db0c9c03680a71bb23baa036c1cf013a08e2034cb71036100263dc80951b0601a404a87b906ae00043b48009112625f44c389811b92260c2a48c07054a24f46508ec1005a1d7c3c68463047a1f1c1c481831022208413481ab0e3e0eac10f402d9d8232842a485a90b561f1c0bb800d046a453a004c069012a19543dc83570002)))) (q (q (ReplayFast.packedGroup 6 0x15140178021049a0e445b9809d009a010e2a48042809b0c4c00f80e702920a3473883e2804300bc0048019000200cc3a4811501720dbc14580471c8a2a6c0bd8c29009e177c50c8bf50922008431988f1219219340da402f801200cc000801900ca03fc31086f7005e067412681a10225010e4d09105125100de0458431051a344c07a403380320024015800100531d8423740198012006401980290d3a0152019c009003200ac000802901721a742eb8033006e00d42c2850b082a27740be819b1ec61d940fd896712a225c47658922806f0004004801900521a7401980b90bae00ac44b897d12ae26944d082e9006a3fbc4b58dab022642d40cd864713ba03ec4c6841508c2183408740358e920dbc09c89fe8067175c3a386f7079e19a40b88b8f21c23ca2014c02700320cb4004802b030201d45c940278002268c1e48008803300a401382890012006401580350066143403a83bd00aa1dd44fd82b10b1a05a47af810102c900d6004802b0b0a00ce0008009005600a40138cb680530024015803301fa00cc0048019052a00ac0008043006e018c004802b0ee2002401580b90a16107c301850d15261bb464286550f061da43a4802901a60e8c11b8a6300f6064c0a3860f006a1d943ff884f0d820e3c07787ab0b42112a014c2e9001200ac30186ed190a02e437b804d0746176c37b802b0eca25a47d0819d0c8206840b88923057231245d982610732040c014404d92ea265c08981a10339010e0198009005600042c28037996e00aa019c009003202e414a802b00020dbc14580471c8a00cc44d89811376267c4ad858505d22e4c285860307461d2454d817b005e1eac4db838f0e1600d420682d706520afc199403585d21c2c3078615057e031c0ac82b708360c8c1f340338066002400c803506de143403a8f3102fa1d242f3867102722a9201ac0330012161401540338002255c0008009003202e44d2802b00660e8c4be82e9112e0dbc14580471c8a0a543a48a9b02f61eac1c7802f1342298c12480c505ca169c0b08807006a1a0c23e80410e2e3bba01ac187089d00be1b7828b008e1d247228a9b02f630a40278a21005e27ec09c403395aa19c41b780191762301c00080090056161c2c580b912fa0ba44d288970516011c72282950e9205ec61487ab009e0e3c25d802f1342113c531824905ca0d0a017c36f064a05a42458a18804f0a24004800106de0f1c03983be8033002401583fd001200ac000832d0ec2268c5c980750ab23cc2004c027000200cc01b8035004e002400c869700021da401789a90b0a142c20a80430bae17fc4ee86430c8a05ac86d8b4500d6353c39282af0669010e4d4894f0b0a142c5c981af1316229432a870f137e1bb416481bd0bcd00de01a802f131600dc0fa82ff007f029c48e4037804e000401789a90b0a42a400480190d2e142c20a8f29004e00bc0ee8001005e42a401389a9131626fc6b18b9300ea229401a828906de0ab4183891d02b20adc06c4035807e006401b85d7004e0024000802f131626a44b290a9129e1614285841513ba38e40be8643039a01ac19f8034807f002400c8037112a07ec01386970caa1c3c000802f131626a44b290a9126e16142858603082a27746158e3902fa271c32181a71336074c0e8845b08be096c30b80950b9500de0138009003200043b4803f0eca00da01fc0030caa1c3c3ae88a5131626a44df90a9129e2e4c2c2808500fa0d8c285827d069e109c0364037804e18a4004902d003100be3ae80278032009c017829106ee1d4452d40358e4a29aa017c0090032009c01b803f005e00d43af898a806b002400c8027006e00fc0178e6b0c8a1d7c0d18964805f0a940b1801900121c3c000897912a20934448896712d624ec7938db91dae0aec0d0802f12e244142a38923009a19143c6907b0db6115c01a8247041e294a017c6e5005d00fe2eb8697180e3fbc08c8d28806f002400c8697021a006400480a900ed009e00c8009006e010c0048019006e195438780010ed2014c45289a9137e42a44bc8027054a253c0438db90179009e02980190012009c01b897900d200fc0648697017d025626481b2807f1a5c01f80950d82068407540958d2e46ec051803f070604f43744053801200640138037056a195438780010ed202541cb9131073e0934448896b00a624ec0dc89710f8e1e1c6b18087015d014e1cb803700a625c41c786970f0e18440d080a3017e032637582d2817f46ec1c18bdc81470a2434b91bb007e0e0c13986e904761cec09d40958012006401b86970caa1c3c04a80a3054a1d7c2a4876912de24ec44880c88147006401383772355014e34b86e50bb619ac33383af007f46ec01f82730e7e014a04ac009003200dc000917080d31a5c37285db18ce199c08c8e6a806f1a5c054810d00ed009e0008027215203fc01b875f049900de000802700ca42a41ce803680cb15244ab4037804e15240048019205a0a9434b80a90002009c31084c500ca42a2013c0190caa002438780010ed2009c452898b135226fc4b282e9006e271c034816312f2092443980a3012a02f61a08d6306c62f1c1a485e4812b358c04a40a382ae0d141f14095868601b61a485e680d30ba445286550ed20c84816894f0f8e325c3f08d6301d900de00c800918e200dc03490da804f) (q (ReplayFast.packedGroup 6 0x2c944ca4001800e002472d801d001200ac00080190eca093200cc019003a151400380090056000408a86210e9200a434e85d706763e7c8fb83310112080c09c8e4511e23d4c1db837106e602ac13884af087e026c2a0811d00b2009200ec01d000e396c004401d8002006400480bb054a00ac00e897d01c2142c20a80070ec2261434e89dd02fa0a6c0108062804f07e401a402180561d844c2833f0041007600c800901760a94003802b004e16142858415003a0b2c4ee4033898e0a6a00ec00900661d2c00c80bb054a00ac01385850a162e4c03e8a891cda0e8c00e87610e3a0cb4056828f078e0b6462c81a1126218545d9840d08b60b5a00ec009005600740db40338032002405d82a50056009c2c2850b082a180c3e38a89003a001c3c180330caa1a744ee817d16a60a6c19f834f007200ec01e802112a100f62c283a3069e180c2a38246807716141d1850b172601f46d1895d01be00d46b280d68073002400c80bb054a001c01580270b0a142c20a801d151200cc4ee817d05360d3c19f8b530d3a175c5c9807d0c061f1c4b089c312ea151c19d83d50976011c02740338b0a142c5c9807d0c06368c3e38e6d074606dc3b0895f0a8e1d940c987ff01de011410f91ff0ba6359425381d90411009e00c8001001202ec152802b0066009c01c829b02fa32dc00389dd0d3a00241e38aab032e022201cc009003202ec000833f068225ac1e38aaa8067001c00080090056006405d801d054a2a244d0876113461a744d2876512d600cc14d817d1bc60204308810f1c12191c4c64033800e0004004802b0ec2131c4d140218e9204e48fb401d800e00242ea807100121ea400080090056007401080e10a16105401981f0806f169c09385cc806b1fdc0c980a51d390086004802b003202ec152801d000e1e0c2c2850b082a00cc3c881af0ec20082019c0070baa002434e86f716da2772010c5850a16180c549860b13920e8c06f84151aca0c8c1ba871b105a265200ec0010012008400385d50012000437b8e1700d5001e00480190176000415280070e96007408a80ff03b601e40568549133e15d449489a516a63b3412681a118d1007600c82a5001202ec01580010ed2007454981af006603844c08d63143a142c239827d008500ce004802b00320a94019801d000e02ec01a803701720ff201bc02b1b46244c2c2850b143a2e4c4db8a930e9626ec3b2896f051e0f1c0568c5905b224b468c81a105de18540e8840d0532023201ac01d00320a940198007001202ec01587690dda06bc54985851b460c5c50e850b04fa107c5a98761010e0d8c2f3834900720d84396892e803b001c0048079000200cc4d0897d00320a9400382b5001202ec0158783134a00740ab858b1e460d442e683a321d6169c3b287a0803b0004004801901760a94003803312fa26944cf802b112e2684760803d19b632dc01a80d7003a048c722868e806b126c6d88d9b0d82037200ec3c7051e25f43a587d109fa18440d08b3d05b20274056890f063e056406181c7003900ce00487a9000d008666d802a800f006400480010ed200d400380650a9203fc05c82a50176151408a8621006626842a389a5133e225c2ab802b196e010401b802102ae0d447bf829d02fa00ec2d184e90b9d00ee0b787f91caa00ec15e40378056048c2d3815107362d6472285cf23c61c5404e860f08820712010c547134a3b0444b845700421a0c2f38dad0bca05f40b7841d14ca11240484021843e035c01084fd0b9e00dc38f40419d82115c2a2802b11da15ac2b485670b8e17142c580d701c60104091839b16b204cc72290c704b202740d081c5089a3d4c7b4804e808320f402484fd0996184422381a1085217a40be806e80671bdc2ed845107c20712003c0b9054a02ec015815b000e00cc0d780411302256c4dd89b70b0a2e4c30183a30a8e287428581470326200c3b280ef048e01161a7829b227207e4207856e808300cc0d786ed008203845c9850b08e60b24021c8e507e501060438585001900ce4be8957133e26844d28033007a01042a381570b163c8c1a885d307d20e8c1cd87150e2e05bc30785e514ca20a2020c547006601041d180c50b4e00840b0821f011e174c390835507ba0f7c385829c808300cc01e854711da159c06788430086012c5ac80410e2a1c5c050860e8087035c10f84fd0e3e174401bc3dd07be032a003c2a502b602ec0158043035e1d942c28a1d0a16001c4c0827d08c5001e01585850a161d9405d81af02b602e4301800712b626ec4b783a30f06195430580df1aca00dc191804901e20f6c09240078b0a142c5c986ed083e021c00340438bb61bdc3a382a50056255c3b2896b145e00dc1c789ed1d4a39cc5e840378dee28bc2ed8747008a392c5e840358012000401a8029805200aa01ac0350032002405d802b004e2a4c0d787610b0a26144af89b91382287428580330dda107c1b04035801200ac000802900320a9400480bb00561da40138765065a1d842c28d87113e26e44e48c850a1a265438e80850106142c1dd8363084e00e44984033830a0d3c0e6402f86de28640c682ec8043168c08340198012000400c8021022a0c343104021803200240008033022a188407f806500421e0401b869d0bae00d4126839100850086000801901fe01941748621022a) (ReplayFast.packedGroup 6 0x1d7401a9143000e1d7401a80030066003401e8e6b1276006c007ca4900020cfc53e829b0862003a00dc5d700d641ec32886fb0c3618643788377003500f62eb8001062a010413c86470079010601a869d0eee175c310907b013e00562788041002a07845c18466803b0db42ae80d0801b003400e80070eba00848a1400d803a001c000800d00470654256400d803a001c006875d217200860008043106d00360198115003a001c34e85d70eba003401180211cd6440449d8909010601145248001067e29f4218812a808b248c49d80831122175c32a85e10ed201ac4b486c10a9e13c45bf838702aa45a430f40238bae000418480230c8e378c0cc803c80471a743bb85d700460106524800114fa0fe4221838302e238cc0f1402d80020c2467d8a4907de3c7a014c0010c56277200ec02d06d600a4016896112322694003803912960074499875d006a03344ba8d7f138500e62638b26805300b41b58029228500b60038033005a01043ae832d00020de45b0803905160fc419b804381ee2a5c83a4041800200b401dc3791492001a016c033022a00b4735803b008616843ae800706ee011402085f080871d6c02189a2808b1d7401d8007044e0a4c196403b805a00cc73580070eba292401a833f223d00ce01d8007008a1b5401940458a0200ec00390b90e9a47da01dc007000200ec280800700021d74524811714f900b6003802d003b0a3400e403d81d22922017c5d70d3a000460f8141006100b6016802f022a00f42d0875d000e0cb41bb804180020da403083b4807b00f4000402f805a00bc36a80070067398c3ad800103164672017c02d000200bc08a80330b4a00f685c875f008603ca019c02f0006001c31d802d044e00cc1498b088067001c019817d06ee1d342ea829b053e0cfc03a877f152e1ac405881cf075a336485c8e3b082500ce1bb85d50c022c6c54b80db01ee42e2017c74d000e00b428091f7217100b6003802d005e00f40be80030066001a01ec0070082175c34e89dd1bc6191c2b190e12322199c26f84dd0eba15041bb803c8083000401dce63006100b631d8de302fa00b4017c75f0eba00d449d402d898e14c2012ce6b05ee07ba008ce6b03dd001e008836b0022001c3af800d12e900460038001002212b4144802502d6005c8a44025800e000400884ad02fa0de47bc401780020ec477d4011802e0cb4008800720d2000200bc0172292003400340178ebe001c008800d00020f5c3b488911276029c17b90d108c5004600380110ebe25bc00690b68023004400b80211cd600ea00bc011000e000400b86d5065a00041848369076220dc663840104b22e0438d401799ba0cb2008c01100020f5c3b48a75005e1d7c88f8909127625ac5978ec10725004600890b70eba00d40cf4011833e001c0008837198e003400b80110041005e0038001106e00346638011064200ea008c00107620da41848cdd08021b5412c881320e9003612e8000800f001c00b9148800f0004003800d062200441bc8017033e18843af896b12d229641ae8b6a801b005c1968017000629cc00083d70ed20034735802c801b005c001800714e6009432a800107ae1da418a875f127609344b5805108c625a40c2800d072633ec5e385e50ce21dfc1be83fb052d00960cf8017802e00bc1b54017804a42dc01280070002005c02080111d4e465c0be8ba1132a29644d140418642000c01dca7300020f5c3b4875b1cae34d42314017804a001c000803b00223a9c8cb817d002e03ca01dc025000e000c190800114e61d7401d80f307ae1da472b8463030a00341c98bc70466179201dc001062a0da4059836d016e1dfc3ad838f0252326c09a89950ac22f6c1498732804b1d7404c89fb20e9001e012832d004a450c012815d000e009401d875f12461d740208f4d012d01061bb85db008100ee6aa800107ae1da4735896f112200b649d8a2d08c50096012802f000e1d6c016875d019900b636a9156804b001c017800106d2395c85b877f0eb619c430e4019964e0e4c5974007803200ec85c803b06d6009408a803b0642000407980450b42001c3ae815b0eb6395c3c28047137200b44e0404786ee000c08a864108a2073c04e8ea1042a40a400a875b122e1c74060404586d6010e0ad800300020f5c3b4875b12be245c4a483a9164e2f342a58217072611aa01dc02f004a000c0ad800107ae1da43af896f127625ac484911f08c62cbc10b8392805f1d7401a4007804a00040178007061e42e401cc00106f20a2c57083cb1619001e017832d000200943ae802f02b6158c0798043020a00e400385a10075010e1bb810502b6001c01d85a1076a3a840e7403b82620dac3ad8bf313720a8448b40078eb6001c4dc402f805e000401d8379004a1dfc338875f12de25ac592896880831d345f6402f80760094017403d9d42085201dc0250eba00d40ad875f12de25d449d896b01aa25a201cc37705460ed40339110806b00041b482c3176100960cf80010a9a0094280855b01262b9a014c00106d21d741b6810b04fe2ec2012c19f004a00a43ae800106d21404085811e80570db428a81750a3100a600080250a5a067a012c019217200041b49075016e0e3c0ea82931a8100866068282803b00041bc883880331f54000400980020f5c3b4807d134e0a7410b835e800f))) (q (q (ReplayFast.packedGroup 5 0x344e384050db228d479591691c5219c41ad9075069625e2006c005000200340a0400f800e00240c8400d8e9a001431d80070f4e266c4e8867116fe1b0421d4009800a001c34e8411001202cc00285d70d3a001c4a78965000600040178315135242a4006800f0d3a1ddc003802f2152175c4e8899b002a41ea006c9d1114a2e4c2c2850b00fa0e8c01b84150bfe191c4cd8417004d00260028003000e253c48e8039135200bc86d850100b9001600389bf129e229400083d70ed200140128936800b00140538007129e247400489a905f2155c4e889bf114a00aa004c007123a155c4e889bf00122734339800a8013017c002c00713a226fc4a78965000600444e690bf0ce6001400490a9001500264df89cd082a053c8e084151d0219cc452800107ae145480e8561133613c4211800d02220422002c007129e26fc00889cd13a219cc2f38003217e229448e8557000a26a43e38b710e0e051413e876310560022002c007129e00444e68003217e10540a787611ee2147470e83b5000a135c4fe4011800e26fc4a78003114a00041eb87690036004449b401b800e26fc00d8031215226a40198655129e259400188a500021da401a8051133625e46dd89d1137e22941bb855f0776271c0058c9714c61a0c5568075003e0c5405983d701ca138404e8bc518c60ed41d285a1026d00ce003894f0006229400083d70ed200c44d490a9035e2e4c2c2807d0a1609f43b2846280630794000401b800e24742ab89d1137e253c00188a5003626a4015c00b01060a84768401b800e247400d8557005600040df81cb001500ae1b68035000200c4015811f0e9a0b4c29186fb0169006e003891d000e155c00581dd0ce21fb4000400d89e22dfc39082411e120d6a003c007001a006c01980010a5642e2019c0010076006e3ae801b06d600d48a1401b807a1d7400680070002006c01080330eb6010c8bb8cad0d3a0102019c5a10065010e365878d071e18440d0900e80830c2c16e83b90522070a019c3771ccd006e01e80330eba003400380410042006c1964041807a1d74003802d00420cb201ec03d06d600f485c800106d200cc0208e6b007a000c3ae800d000e0f5c3b49075152e1d6c0af80f7113e252449889a308de048403a829d053e05fc1c9850c808300f485c875d001a00040038041003e191c18a803d00060da46cc9075152e057c07b812100ea1d6c4a4829f02fa07b40f483f519e9010601e90b9000200cc07983690642000c310815b038e00f43ae800d000e0f5c3b490750ce22a5c3ad810302be03dc4a489951b0204845bf872100ea0a74369821306b60e4c2108510807b) (ReplayFast.packedGroup 4 0x41eb8da300fe26a401789cd080a282c8b4871f1c521812001c005000e253c4e888a5000225940018009139a00340078011126e39ac86d83692122271c00e89a92152005431c801900ea1dfc0008369152e057c07b8120803300041eb8769053e0a740be817f0726189458d4015800e0014004800d001e004486d89d1139a24dc4b28003129e00744d4800106d222944cd877f09e219e41b2800106d219c454b8b7f0e42040c0af80f70d8e048403a829f0392091c15c812d057900460068007001227344b28005129e2744452800107ae071c18a8011135242a400a89c7080a1b6450581a10032266c323801f03d207ac0be82591efe389438d401989e23cac71491690f8e0d6a00ac001001a0c540028015003e063a00ac011209a0012008c00d001e00240028007003a15741a3400d800e00244e68965000a253c4e888a500020f5c3b4891d001e003449b8e6b21b60c6c84889c704a6266c2788e8f0cf21054008801913510046000836906da016c3bf851d152e387408d824306710036003894f123a155c0048965000a17844e888a5038e00344d48b2701060b840be8217002210141c38189101a1f1c0764011923a253c4d480830c762c6c20a8704801b071c003894f123a00244e6800312ca00144e888a500020f5c3d3899b09e2)) (q (ReplayFast.packedGroup 3 0x244e3909114922732004c009019a000a004c00700120014001800106f226a45c980750cbd002e002800100060de402b4009800a0e040014005800e00040018379001242a4002877e801300041bc877f099a0016338800a8007001c00280030012436c01080090006001c86d828f002e05ac4a7800106d2001400689a9215216146d1850b123a10542ec821d0c0e057c54b400d8012000c00390db051e005c0b5800500520642004c003000a001c004802112f200b471f4009800e253c00280030012266c3d389a90b0a2cbc01f4009800e00044a78005000613042a98009123a41a40ee400993a213c44e381c7114a) (ReplayFast.packedGroup 1 0x9800316460002001c00300022c2c16640038002000c0028023000e27440058937000a0004001837912ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h52 h58 h59 h60 h61 h64 h81 h107 h110 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u81 Z1041 81),Z1634,(R Z2589 u122 122)⟩,⟨⟨Z434,Z3872,Z434,Z434⟩,Z1210,Z1848,Z2764⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4014,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,(R u60 Z1395 60),(R u121 (R u107 Z2093 107) 121),Z2849⟩,⟨⟨Z858,Z4095,Z858,Z858⟩,Z1526,(R (R Z2327 u110 110) u125 125),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3546,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u70 Z1091 70),Z1704,Z2629⟩,⟨⟨Z480,Z3931,Z480,Z480⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1920 6),Z2786⟩,⟨⟨(R Z682 u110 110),Z4033,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1428,(R u107 Z2198 107),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,Z1544,Z2382,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),Z1746,Z2683⟩,⟨⟨(R Z551 u140 140),Z3971,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u7 Z1968 7),Z2806⟩,⟨⟨(R u71 Z729 71),Z4052,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,(R u107 Z2221 107),(R u121 Z2943 121)⟩,⟨⟨(R u81 Z939 81),Z4153,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1570,(R u48 Z2439 48),Z3319⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1174,(R (R Z1820 u52 52) u164 164),Z2736⟩,⟨⟨Z575,Z3992,Z575,Z575⟩,Z1378,Z2005,Z2830⟩,⟨⟨(R Z787 u112 112),Z4073,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1506,Z2264,(R u61 (R u57 Z3122 57) 61)⟩,⟨Z993,(R (R Z1609 u64 64) u160 160),Z2541,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3489,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1054 u69 69),Z1638,(R Z2593 u122 122)⟩,⟨⟨Z443,Z3903,Z443,Z443⟩,(R u121 Z1246 121),Z1852,Z2768⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,Z2135,Z2855⟩,⟨⟨(R Z868 u17 17),Z4100,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1531,(R u48 Z2332 48),(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3551,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1099 70),Z1715,Z2639⟩,⟨⟨Z506,Z3943,Z506,Z506⟩,Z1312,(R u6 Z1925 6),Z2791⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,(R u107 Z2204 107),Z2902⟩,⟨⟨Z916,Z4122,Z916,Z916⟩,Z1552,(R u48 Z2390 48),Z3262⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3647,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1146 71),(R Z1768 u43 43),Z2692⟩,⟨⟨Z555,Z3980,Z555,Z555⟩,Z1360,(R u7 Z1978 7),Z2810⟩,⟨⟨Z739,Z4058,Z739,Z739⟩,Z1486,(R u60 (R u48 Z2235 48) 60),(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z952,Z4158,Z952,Z952⟩,Z1575,(R u48 Z2450 48),Z3326⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3817,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1184,Z1827,(R Z2748 u125 125)⟩,⟨⟨Z579,Z3998,Z579,Z579⟩,(R u60 Z1382 60),(R u48 Z2019 48),Z2835⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4078,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1511,(R u61 Z2284 61),Z3158⟩,⟨Z1001,(R (R Z1613 u64 64) u160 160),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3500,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),(R u1 Z1653 1),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z463,Z3911,Z463,Z463⟩,(R u121 (R u81 Z1257 81) 121),Z1881,Z2777⟩,⟨⟨(R u6 Z653 6),Z4023,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,(R (R Z2143 u58 58) u170 170),Z2862⟩,⟨⟨(R u81 Z876 81),Z4106,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1535,(R u48 Z2340 48),Z3243⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3610,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1105,Z1731,Z2644⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3951,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1320 u122 122),(R u70 Z1941 70),Z2796⟩,⟨⟨(R u7 Z706 7),Z4043,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R u107 Z2211 107),Z2908⟩,⟨⟨(R u81 Z925 81),Z4136,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1561,(R u107 Z2420 107),Z3299⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3668,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u107 Z1780 107),(R Z2698 u124 124)⟩,⟨⟨Z560,Z3984,Z560,Z560⟩,Z1370,(R u71 Z1993 71),Z2814⟩,⟨⟨(R u48 Z749 48),Z4063,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1493,(R u60 Z2239 60),(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4164,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1581,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3352⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3825,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,Z1834,Z2753⟩,⟨⟨(R Z602 u5 5),Z4004,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1387,(R u48 Z2028 48),Z2839⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4084,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1516,Z2313,Z3178⟩,⟨(R (R Z1025 u5 5) u17 17),Z1620,Z2571,Z3413⟩⟩⟩,⟨⟨⟨⟨Z162,Z3519,Z162,Z162⟩,(R u6 Z1076 6),Z1696,Z2625⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3921,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1286,(R (R Z1901 u69 69) u97 97),Z2782⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1424 u124 124),(R (R Z2166 u110 110) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z884,Z4111,Z884,Z884⟩,Z1539,(R u48 Z2345 48),Z3247⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3632,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),(R (R Z1742 u66 66) u97 97),Z2676⟩,⟨⟨Z538,Z3961,Z538,Z538⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R Z1952 u110 110),Z2802⟩,⟨⟨(R u71 Z721 71),Z4048,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R u107 Z2217 107),(R u121 Z2936 121)⟩,⟨⟨Z931,Z4148,Z931,Z931⟩,Z1565,(R u107 Z2425 107),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3746,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z1800,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z568,Z3988,Z568,Z568⟩,Z1374,(R u71 Z2000 71),Z2819⟩,⟨⟨(R u48 Z758 48),Z4068,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1499,(R u60 Z2243 60),(R u61 (R u57 Z3112 57) 61)⟩,⟨Z982,Z1589,(R u121 (R u81 Z2523 81) 121),Z3373⟩⟩,⟨⟨⟨Z425,Z3867,Z425,Z425⟩,Z1200,Z1841,Z2757⟩,⟨⟨Z622,Z4008,Z622,Z622⟩,(R u60 Z1391 60),Z2043,Z2844⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4089,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1520,(R (R Z2323 u110 110) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨Z1034,Z1628,Z2580,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3446,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u81 Z1043 81),Z1635,Z2590⟩,⟨⟨Z437,Z3895,Z437,Z437⟩,Z1212,Z1849,Z2765⟩,⟨⟨Z633,Z4015,Z633,Z633⟩,Z1402,(R u121 Z2096 121),Z2850⟩,⟨⟨Z860,Z4096,Z860,Z860⟩,Z1528,(R Z2328 u125 125),Z3211⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3547,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u70 Z1093 70),Z1705,Z2630⟩,⟨⟨Z486,Z3935,Z486,Z486⟩,Z1300,(R u6 Z1921 6),Z2787⟩,⟨⟨Z686,Z4034,Z686,Z686⟩,(R u61 Z1432 61),(R u107 Z2201 107),Z2886⟩,⟨⟨Z903,Z4118,Z903,Z903⟩,Z1545,(R u48 Z2384 48),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3642,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u71 Z1139 71),Z1749,Z2685⟩,⟨⟨(R Z552 u140 140),Z3975,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1353,(R u7 Z1973 7),Z2807⟩,⟨⟨(R u71 Z730 71),Z4054,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,(R u107 Z2222 107),(R u121 Z2944 121)⟩,⟨⟨Z942,Z4154,Z942,Z942⟩,Z1571,(R u48 Z2444 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3810,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R (R Z1823 u52 52) u164 164),Z2738⟩,⟨⟨Z576,Z3993,Z576,Z576⟩,(R u60 Z1379 60),Z2011,Z2832⟩,⟨⟨(R Z789 u112 112),Z4075,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1508,(R (R Z2275 u112 112) u124 124),(R u61 (R u57 Z3123 57) 61)⟩,⟨Z998,(R (R Z1610 u64 64) u160 160),Z2560,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3491,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,Z1639,Z2594⟩,⟨⟨Z446,Z3905,Z446,Z446⟩,(R u121 Z1249 121),(R Z1874 u5 5),Z2770⟩,⟨⟨(R u6 Z648 6),Z4019,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2856⟩,⟨⟨(R u81 Z872 81),Z4101,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1532,(R u48 Z2333 48),Z3231⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3602,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),Z1716,Z2641⟩,⟨⟨(R u107 Z507 107),Z3945,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1317 u122 122),(R Z1926 u166 166),Z2792⟩,⟨⟨(R u7 Z695 7),Z4039,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1459,(R u107 Z2205 107),Z2903⟩,⟨⟨(R Z919 u17 17),Z4133,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1553,(R u48 Z2392 48),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3651,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R Z1772 u43 43),(R Z2694 u124 124)⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,Z1365,(R Z1979 u167 167),Z2811⟩,⟨⟨(R u48 Z743 48),Z4059,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1487,(R u48 Z2236 48),(R u121 Z3038 121)⟩,⟨⟨Z954,Z4160,Z954,Z954⟩,Z1576,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3327⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3820,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1186,Z1828,(R Z2750 u125 125)⟩,⟨⟨Z580,Z4001,Z580,Z580⟩,(R u60 Z1384 60),(R u48 Z2022 48),Z2836⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4079,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1512,(R u61 Z2286 61),(R u61 Z3166 61)⟩,⟨Z1002,Z1614,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3501,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨Z466,Z3913,Z466,Z466⟩,(R u121 (R u81 Z1260 81) 121),Z1886,Z2778⟩,⟨⟨(R Z656 u142 142),Z4025,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1415,Z2158,Z2863⟩,⟨⟨(R u81 Z878 81),Z4107,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1536,(R u48 Z2341 48),Z3244⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3611,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,Z1733,Z2645⟩,⟨⟨Z527,Z3953,Z527,Z527⟩,(R Z1321 u122 122),(R u70 Z1944 70),Z2797⟩,⟨⟨(R Z709 u143 143),Z4044,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1468,(R u107 Z2214 107),Z2909⟩,⟨⟨(R u81 Z926 81),Z4138,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1562,(R u107 Z2421 107),Z3305⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3690,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u107 Z1789 107),(R Z2699 u124 124)⟩,⟨⟨Z562,Z3985,Z562,Z562⟩,Z1371,(R u71 Z1994 71),Z2815⟩,⟨⟨Z751,Z4064,Z751,Z751⟩,Z1494,(R u60 (R u48 Z2240 48) 60),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4167,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1585,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3353⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3854,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1194,Z1835,Z2754⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,(R u60 Z1388 60),Z2034,Z2840⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4085,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1517,Z2315,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z1027 u5 5) u17 17),Z1621,Z2573,Z3415⟩⟩⟩,⟨⟨⟨⟨Z163,Z3521,Z163,Z163⟩,(R u6 Z1077 6),Z1698,Z2626⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3925,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z1905,Z2783⟩,⟨⟨(R u70 Z670 70),Z4030,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1425 u124 124),(R Z2167 u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z886,Z4112,Z886,Z886⟩,Z1540,Z2346,Z3254⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3633,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R (R Z1743 u66 66) u97 97),Z2677⟩,⟨⟨Z544,Z3965,Z544,Z544⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z1958,Z2803⟩,⟨⟨(R u71 Z723 71),Z4049,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R u107 Z2218 107),(R u121 Z2937 121)⟩,⟨⟨Z933,Z4149,Z933,Z933⟩,Z1566,(R u107 Z2427 107),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3749,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1168,Z1803,Z2729⟩,⟨⟨Z569,Z3989,Z569,Z569⟩,Z1375,(R u71 Z2002 71),Z2823⟩,⟨⟨Z760,Z4070,Z760,Z760⟩,Z1500,(R u107 Z2251 107),(R u61 (R u57 Z3116 57) 61)⟩,⟨Z984,Z1590,(R u121 Z2525 121),Z3375⟩⟩,⟨⟨⟨Z428,Z3868,Z428,Z428⟩,Z1202,Z1842,Z2758⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4011,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1392,Z2049,Z2845⟩,⟨⟨(R u81 Z840 81),Z4090,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1522,(R Z2324 u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u81 Z1035 81),Z1629,Z2583,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,Z1636,(R Z2591 u122 122)⟩,⟨⟨Z440,Z3899,Z440,Z440⟩,Z1213,Z1850,Z2766⟩,⟨⟨(R u6 Z638 6),Z4016,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,(R u121 (R u107 Z2102 107) 121),Z2853⟩,⟨⟨Z863,Z4097,Z863,Z863⟩,Z1529,(R u48 Z2330 48),(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3548,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u70 Z1095 70),Z1707,Z2632⟩,⟨⟨(R Z496 u43 43),Z3937,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1301,(R u6 Z1923 6),Z2788⟩,⟨⟨(R u7 Z688 7),Z4035,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1449 u25 25) u157 157),(R u107 Z2202 107),Z2890⟩,⟨⟨Z905,Z4119,Z905,Z905⟩,Z1546,(R u48 Z2385 48),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3644,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1142 71),Z1752,Z2686⟩,⟨⟨(R Z553 u140 140),Z3977,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1354,(R u7 Z1976 7),Z2808⟩,⟨⟨(R u71 Z732 71),Z4056,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,Z2223,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z949 u67 67),Z4156,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1572,(R u48 Z2446 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3811,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1178,(R (R Z1824 u52 52) u164 164),Z2742⟩,⟨⟨Z577,Z3994,Z577,Z577⟩,Z1380,(R u48 Z2013 48),Z2833⟩,⟨⟨(R Z790 u112 112),Z4076,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1509,Z2276,(R u61 (R u57 Z3124 57) 61)⟩,⟨Z999,(R (R Z1611 u64 64) u160 160),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3495,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),(R u1 Z1644 1),Z2613⟩,⟨⟨Z459,Z3907,Z459,Z459⟩,(R u121 (R u81 Z1251 81) 121),(R Z1875 u5 5),Z2771⟩,⟨⟨(R u6 Z650 6),Z4020,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2857⟩,⟨⟨(R u81 Z873 81),Z4102,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1533,Z2334,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3603,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1102 70),Z1718,Z2642⟩,⟨⟨(R u107 Z510 107),Z3947,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1318 u122 122),(R u70 Z1935 70),Z2793⟩,⟨⟨(R u7 Z703 7),Z4041,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R u107 Z2207 107),Z2906⟩,⟨⟨(R Z921 u17 17),Z4134,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1558,(R Z2408 u43 43),Z3292⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u107 Z1777 107),(R Z2695 u124 124)⟩,⟨⟨Z557,Z3982,Z557,Z557⟩,Z1366,(R u71 Z1988 71),Z2812⟩,⟨⟨Z745,Z4061,Z745,Z745⟩,Z1488,(R u60 Z2237 60),(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z957,Z4161,Z957,Z957⟩,Z1578,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3328⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3823,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1190,Z1830,(R Z2751 u125 125)⟩,⟨⟨Z592,Z4002,Z592,Z592⟩,(R u60 Z1385 60),Z2023,Z2837⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4081,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1513,(R u61 Z2292 61),(R u61 Z3167 61)⟩,⟨Z1003,Z1615,Z2568,Z3390⟩⟩⟩,⟨⟨⟨⟨Z141,Z3505,Z141,Z141⟩,(R u6 Z1073 6),Z1693,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3915,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1269,Z1892,Z2780⟩,⟨⟨(R u70 Z661 70),Z4026,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R (R Z2164 u110 110) u122 122),Z2869⟩,⟨⟨(R u81 Z880 81),Z4108,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1537,(R u48 Z2342 48),Z3245⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3612,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),Z1736,Z2646⟩,⟨⟨Z528,Z3955,Z528,Z528⟩,Z1322,(R u70 Z1947 70),Z2800⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R u107 Z2215 107),Z2910⟩,⟨⟨(R u81 Z928 81),Z4139,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1563,Z2422,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3696,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R (R Z1795 u67 67) u97 97),Z2700⟩,⟨⟨Z563,Z3986,Z563,Z563⟩,Z1372,(R u71 Z1997 71),Z2817⟩,⟨⟨(R u48 Z752 48),Z4065,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1496,(R u48 Z2241 48),(R u61 (R u57 Z3110 57) 61)⟩,⟨(R (R Z976 u52 52) u148 148),Z1586,(R u121 Z2516 121),Z3359⟩⟩,⟨⟨⟨Z421,Z3865,Z421,Z421⟩,Z1196,Z1837,Z2755⟩,⟨⟨Z610,Z4006,Z610,Z610⟩,Z1389,Z2038,Z2841⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4086,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1518,Z2317,Z3199⟩,⟨(R u81 Z1031 81),Z1622,Z2577,Z3422⟩⟩⟩,⟨⟨⟨⟨Z164,Z3524,Z164,Z164⟩,(R u70 Z1086 70),Z1699,Z2627⟩,⟨⟨Z474,Z3927,Z474,Z474⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u6 Z1912 6),Z2784⟩,⟨⟨(R u70 Z673 70),Z4031,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1426 u124 124),(R (R Z2168 u110 110) u122 122),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z889,Z4114,Z889,Z889⟩,Z1541,Z2348,Z3255⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3635,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R (R Z1744 u66 66) u97 97),Z2679⟩,⟨⟨(R Z549 u140 140),Z3967,(R Z549 u140 140),(R Z549 u140 140)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u7 Z1965 7),Z2804⟩,⟨⟨(R u71 Z726 71),Z4050,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R u107 Z2219 107),(R u121 Z2938 121)⟩,⟨⟨(R u81 Z935 81),Z4151,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1567,(R Z2432 u112 112),Z3317⟩⟩,⟨⟨⟨Z315,Z3750,Z315,Z315⟩,Z1170,Z1806,Z2730⟩,⟨⟨Z573,Z3990,Z573,Z573⟩,Z1376,(R u71 Z2003 71),Z2824⟩,⟨⟨Z771,Z4071,Z771,Z771⟩,Z1502,(R u107 Z2253 107),(R u61 (R u57 Z3117 57) 61)⟩,⟨Z986,Z1595,(R u121 (R u81 Z2529 81) 121),Z3376⟩⟩,⟨⟨⟨Z431,Z3870,Z431,Z431⟩,Z1204,Z1846,Z2759⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4012,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u60 Z1393 60),(R Z2059 u112 112),Z2846⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1523,(R (R Z2325 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩,⟨(R u81 Z1037 81),Z1631,Z2586,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3488,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u81 Z1048 81),Z1637,(R Z2592 u122 122)⟩,⟨⟨Z442,Z3900,Z442,Z442⟩,Z1215,Z1851,Z2767⟩,⟨⟨(R u6 Z644 6),Z4017,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,Z2117,Z2854⟩,⟨⟨(R Z866 u17 17),Z4098,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1530,(R u48 Z2331 48),(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3550,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1097 70),Z1710,Z2637⟩,⟨⟨(R Z500 u43 43),Z3940,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1307,(R u6 Z1924 6),Z2790⟩,⟨⟨(R u7 Z691 7),Z4036,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,(R u107 Z2203 107),Z2896⟩,⟨⟨Z907,Z4121,Z907,Z907⟩,Z1547,(R u48 Z2386 48),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1144 71),Z1758,Z2689⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,Z1359,(R u7 Z1977 7),Z2809⟩,⟨⟨Z735,Z4057,Z735,Z735⟩,Z1485,(R u48 Z2234 48),(R u121 Z3036 121)⟩,⟨⟨Z951,Z4157,Z951,Z951⟩,Z1573,(R u48 Z2448 48),Z3322⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3816,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1181,(R (R Z1825 u52 52) u164 164),(R Z2747 u125 125)⟩,⟨⟨Z578,Z3997,Z578,Z578⟩,Z1381,(R u48 Z2016 48),Z2834⟩,⟨⟨(R Z791 u112 112),Z4077,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1510,(R u61 Z2279 61),(R u61 Z3129 61)⟩,⟨Z1000,(R (R Z1612 u64 64) u160 160),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3498,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),(R u1 Z1647 1),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z460,Z3909,Z460,Z460⟩,(R u121 Z1255 121),Z1880,Z2776⟩,⟨⟨(R u6 Z651 6),Z4021,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2859⟩,⟨⟨(R u81 Z875 81),Z4104,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1534,Z2336,Z3242⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3609,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),Z1730,Z2643⟩,⟨⟨(R u107 Z519 107),Z3949,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1319 u122 122),(R u70 Z1938 70),Z2794⟩,⟨⟨(R u7 Z704 7),Z4042,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R u107 Z2209 107),Z2907⟩,⟨⟨Z923,Z4135,Z923,Z923⟩,Z1560,(R u107 Z2419 107),Z3294⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),Z1778,(R Z2697 u124 124)⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,Z1369,(R u71 Z1991 71),Z2813⟩,⟨⟨(R u48 Z746 48),Z4062,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1492,Z2238,(R u121 Z3040 121)⟩,⟨⟨Z963,Z4163,Z963,Z963⟩,Z1579,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3351⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3824,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1191,Z1833,(R Z2752 u125 125)⟩,⟨⟨(R Z601 u5 5),Z4003,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1386,(R u48 Z2025 48),Z2838⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4083,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1514,(R (R Z2298 u41 41) u173 173),(R u61 Z3168 61)⟩,⟨Z1004,Z1617,Z2570,Z3412⟩⟩⟩,⟨⟨⟨⟨Z161,Z3517,Z161,Z161⟩,(R u6 Z1074 6),Z1695,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3917,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1283,(R (R Z1900 u69 69) u97 97),Z2781⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u124 124),(R Z2165 u110 110),Z2875⟩,⟨⟨Z882,Z4109,Z882,Z882⟩,Z1538,(R u48 Z2343 48),Z3246⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R (R Z1741 u66 66) u97 97),Z2674⟩,⟨⟨Z532,Z3957,Z532,Z532⟩,Z1339,(R u70 Z1950 70),Z2801⟩,⟨⟨(R u71 Z717 71),Z4047,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R u107 Z2216 107),Z2911⟩,⟨⟨Z929,Z4147,Z929,Z929⟩,Z1564,Z2424,(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3743,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z1799,(R u61 Z2702 61)⟩,⟨⟨Z564,Z3987,Z564,Z564⟩,Z1373,(R u71 Z1999 71),Z2818⟩,⟨⟨(R u48 Z755 48),Z4066,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1497,(R u60 (R u48 Z2242 48) 60),(R u61 (R u57 Z3111 57) 61)⟩,⟨(R (R Z977 u52 52) u148 148),Z1587,(R u121 Z2519 121),Z3372⟩⟩,⟨⟨⟨Z424,Z3866,Z424,Z424⟩,Z1198,Z1839,Z2756⟩,⟨⟨Z616,Z4007,Z616,Z616⟩,(R u60 Z1390 60),Z2040,Z2843⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4088,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1519,Z2320,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z1032,Z1626,Z2579,Z3424⟩⟩⟩,⟨⟨⟨⟨Z187,Z3545,Z187,Z187⟩,(R u70 Z1089 70),Z1701,Z2628⟩,⟨⟨Z477,Z3929,Z477,Z477⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u6 Z1918 6),Z2785⟩,⟨⟨(R u70 Z676 70),Z4032,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1427 u124 124),(R (R Z2169 u110 110) u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z897 u66 66),Z4116,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1543,Z2354,Z3256⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3639,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R Z1745 u66 66),Z2680⟩,⟨⟨(R Z550 u140 140),Z3969,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1967 7),Z2805⟩,⟨⟨(R u71 Z727 71),Z4051,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R u107 Z2220 107),(R u121 Z2942 121)⟩,⟨⟨(R u81 Z937 81),Z4152,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1569,(R u48 Z2437 48),Z3318⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3754,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1172,Z1812,Z2732⟩,⟨⟨Z574,Z3991,Z574,Z574⟩,Z1377,(R u71 Z2004 71),Z2829⟩,⟨⟨Z777,Z4072,Z777,Z777⟩,Z1505,(R u107 Z2258 107),(R u61 (R u57 Z3118 57) 61)⟩,⟨Z992,Z1601,(R u121 (R u81 Z2532 81) 121),Z3378⟩⟩,⟨⟨⟨Z433,Z3871,Z433,Z433⟩,Z1207,Z1847,Z2760⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4013,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u60 Z1394 60),(R Z2061 u112 112),Z2847⟩,⟨⟨Z856,Z4093,Z856,Z856⟩,Z1525,(R (R Z2326 u110 110) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z1039,Z1633,(R Z2588 u122 122),Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
