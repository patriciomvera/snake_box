import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2449783 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140754200477880) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 13422862408) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4765294659) (lf 1558297154224275482)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 14362484822) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 140202699612375)) (node (node (lf 12416376981) (lf 3424567) (lf 12416376981) (lf 12416376981)) (node (lf 11363464596172608782372) (lf 123158724870216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 129757741859012)) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 990910679573102740) (lf 130307900350637))) (node (node (node (lf 1597603) (lf 140754468831452) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 16912523388) (lf 2751782949) (lf 2751782949)) (lf 8338874188302428700867) (lf 123709890977997)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 11274731560) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 1585320401457315872)) (node (node (lf 972878684649324680) (lf 3522881) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638307680279) (lf 125358687682646) (lf 34638307680279) (lf 34638307680279)) (lf 14027448525) (lf 827465)) (node (node (lf 6509830175) (lf 3285391) (lf 6509830175) (lf 6509830175)) (lf 8389107741) (lf 118211661586583) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 141304358887615) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 13422878792) (lf 58827831894059) (lf 58827831894059)) (lf 117111747322053) (lf 8265136760400524181660)) (node (node (lf 12013723795) (lf 3277089) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (lf 1053962173398221003) (lf 9445746397716005191888)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639465) (lf 128658162139236) (lf 3825639465) (lf 3825639465)) (lf 5839151123) (lf 13355938164705535475786)) (node (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 53332287332425) (lf 17248919761))) (node (node (node (lf 1679493) (lf 17249050873) (lf 1679493) (lf 1679493)) (node (lf 1053944579064430763) (lf 16912539772) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5839118407) (lf 69825364451415)) (node (node (lf 12147990677) (lf 3440941) (lf 12147990677) (lf 12147990677)) (node (lf 3691405347) (lf 16643981366) (lf 3691405347) (lf 3691405347)) (lf 14832738501) (lf 15772459235)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 1531272257522516036) (lf 1941613)) (node (node (lf 88255274378863047984037892) (lf 57349) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 123709622493385) (lf 1859795)))) (node (node (node (node (lf 286739) (lf 140754200232120) (lf 286739) (lf 286739)) (node (lf 3691323431) (lf 14362386518) (lf 3691323431) (lf 3691323431)) (lf 6644359235) (lf 122610379350227)) (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 15033573472) (lf 15906250925) (lf 15906250925)) (lf 119311039013061) (lf 140202699579599)) (node (node (lf 14563860617) (lf 3211577) (lf 14563860617) (lf 14563860617)) (node (lf 11363464596172608667668) (lf 138551887888456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893198023) (lf 129757741613220)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 52232641470487) (lf 15906676941))) (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 1187847) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 3422724115) (lf 3293461) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 117659019165736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328519692063703115) (lf 123710025212121)) (node (node (lf 50029859676187) (lf 3178821) (lf 50029859676187) (lf 50029859676187)) (node (lf 11437260579666835947558) (lf 139652339056726) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 123709085556937) (lf 598057)) (node (node (lf 15100813469) (lf 3424627) (lf 15100813469) (lf 15100813469)) (lf 103916399665325) (lf 8191327264458147414166) (lf 16040943823))) (node (node (node (lf 237585) (lf 140203773386943) (lf 237585) (lf 237585)) (node (lf 10994736881380318609451) (lf 14362402902) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7822338331541218279556) (lf 9298167940976408625308)) (node (node (lf 7748434236364146507923) (lf 3178789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703017) (lf 128654940913716) (lf 3288703017) (lf 3288703017)) (lf 5167996997) (lf 9445746397715736690848)) (node (node (lf 120409073868947) (lf 3293521) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750364200) (lf 136355146301546) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 14698586323) (lf 131407546245323)) (node (node (lf 12013854883) (lf 3416479) (lf 12013854883) (lf 12013854883)) (lf 4228309039) (lf 12691792317210438565960) (lf 140753462198448))) (node (node (node (lf 918828892453732484) (lf 1157564759124410592) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 11275477032) (lf 3020251173) (lf 3020251173)) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 92484965266054652776169490) (lf 116560715481146) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1695823) (lf 15772442787)) (node (node (lf 12684894365) (lf 3391835) (lf 12684894365) (lf 12684894365)) (lf 105016045559987) (lf 1531272257522401300) (lf 68726792478797)) (node (node (lf 125905424130211) (lf 1187845) (lf 125905424130211) (lf 125905424130211)) (lf 139650796044446) (lf 14564368585) (lf 17114800375)))) (node (node (node (node (lf 1204357) (lf 25502392380) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 15033475168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624713411) (lf 121510733373595)) (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936859236700815496) (lf 9371954918371161194654)) (node (node (lf 12416360585) (lf 3440955) (lf 12416360585) (lf 12416360585)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (lf 16040714439) (lf 909383)) (node (node (lf 10671579287) (lf 3441003) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 12617969311018801217558) (lf 139104127590605))) (node (node (node (lf 1351813) (lf 210015244632126) (lf 1351813) (lf 1351813)) (node (lf 792726454291169416) (lf 11275395112) (lf 792726454291169416) (lf 792726454291169416)) (lf 97926090784102505085681668) (lf 123709890928845)) (node (node (lf 5570224147) (lf 3277079) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 129206375243971) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 136354072559706) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8265082710607389065360) (lf 8120770601)) (node (node (lf 2885984291) (lf 3252619) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 9076798001593970114710) (lf 140203773485263))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 15033491552) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172896167501956) (lf 69825498701915)) (node (node (lf 10182836931262867980292) (lf 3227943) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686313) (lf 12482723894) (lf 11879686313) (lf 11879686313)) (lf 7315497029) (lf 7181475939)) (node (node (lf 1286173) (lf 3424597) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 139654620758136) (lf 16711622825) (lf 16711622825)) (lf 14430134467) (lf 131407411962027)) (node (node (lf 8338730055520019054755) (lf 3539325) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 136903762043093) (lf 140753327751344))) (node (node (node (lf 385031) (lf 3219847) (lf 385031) (lf 385031)) (node (lf 4094042157) (lf 1187894) (lf 4094042157) (lf 4094042157)) (lf 963883583311200390) (lf 140202833862875)) (node (node (lf 47832447049751) (lf 3227955) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (lf 7449747535) (lf 59930162520133)) (node (node (lf 14832607389) (lf 3277151) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 121510599237829) (lf 13429720636300764741676)) (node (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 4094107681) (lf 16711950553) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 1335431) (lf 1335431)) (node (lf 95668787273862) (lf 15704563818) (lf 95668787273862) (lf 95668787273862)) (lf 14161600707) (lf 999920078253801626)) (node (node (lf 663569) (lf 3293455) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 16912621692) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 1843297)) (node (node (lf 14564139169) (lf 3375425) (lf 14564139169) (lf 14564139169)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 53331750412365) (lf 6644359207)) (node (node (lf 14966579351) (lf 3195245) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 119311441748167) (lf 8523735147))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1105974) (lf 1400875) (lf 1400875)) (lf 125907571876035) (lf 139103322218653)) (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 12080037940) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 141302345474265)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136309) (lf 128657893703776) (lf 66524279136309) (lf 66524279136309)) (lf 5704933443) (lf 59930565173323)) (node (node (lf 6644097059) (lf 3449251) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 66526426882133) (lf 16040960209))) (node (node (node (lf 1417361) (lf 141304359002337) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 15704580202) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 53332690001951)) (node (node (lf 14295408787) (lf 3195179) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 14630469686) (lf 3959857203) (lf 3959857203)) (lf 15906480331) (lf 811075)) (node (node (lf 2214830101) (lf 3408215) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 8043744303020015894674) (lf 1071986469458690218)) (node (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 15101272279) (lf 203416228479026))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 13422960712) (lf 7315365933) (lf 7315365933)) (lf 4899528773) (lf 123710025162911)) (node (node (lf 14429642899) (lf 3506485) (lf 14429642899) (lf 14429642899)) (node (lf 31339638579237) (lf 139650460008506) (lf 31339638579237) (lf 31339638579237)) (lf 6375989319) (lf 130307497681093)) (node (node (lf 4228128799) (lf 3408225) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 990910679573217476) (lf 15906726093)) (node (node (lf 6641602578041397330052) (lf 1089590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969645944864) (lf 52232909905995) (lf 141303956299961))))) (node (node (node (node (node (lf 155655) (lf 1153058410315055288) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 1558297154224209946)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 122610245099679)) (node (node (lf 12416458903) (lf 3473719) (lf 12416458903) (lf 12416458903)) (node (lf 11363464596172608782356) (lf 125357748158536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 129757741858980)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 1761367) (lf 139104127639757))) (node (node (node (lf 873787397950718084) (lf 140754468831420) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288670247) (lf 17046683653) (lf 3288670247) (lf 3288670247)) (lf 1613893) (lf 139103322218715)) (node (node (lf 1204243) (lf 3195157) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 1585320401457250336)) (node (node (lf 972878685320429704) (lf 3547567) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 30239992635415) (lf 128657222615126) (lf 30239992635415) (lf 30239992635415)) (lf 123709085573321) (lf 827433)) (node (node (lf 6509830173) (lf 3482023) (lf 6509830173) (lf 6509830173)) (lf 68723570810925) (lf 122609976533143) (lf 8523735119))) (node (node (node (lf 1630343) (lf 141304358756543) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 14227767303) (lf 58827831861283) (lf 58827831861283)) (lf 125907840344261) (lf 9298167940976811344028)) (node (node (lf 14161207443) (lf 3424547) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 119858847760436) (lf 26941189365801) (lf 26941189365801)) (lf 1053962173398212802) (lf 8302034753247350751392)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 136354743648356) (lf 8120639541) (lf 8120639541)) (lf 6107586627) (lf 13355938164705535475754)) (node (node (lf 11476967587) (lf 3219847) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 66526963769429) (lf 17248919729))) (node (node (node (lf 1417373) (lf 141304224751841) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 17046683655) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98530627489893313900199942) (lf 69825364451407)) (node (node (lf 14295474325) (lf 3522861) (lf 14295474325) (lf 14295474325)) (node (lf 3691405331) (lf 16912449590) (lf 3691405331) (lf 3691405331)) (lf 15906480325) (lf 15369789635)) (node (node (lf 12684861595) (lf 3178841) (lf 12684861595) (lf 12684861595)) (lf 11584834534455803985946) (lf 1531272257522515988) (lf 68726792478821)) (node (node (lf 88255274414894044227608580) (lf 1105925) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 140200551866527) (lf 136904298930389) (lf 1859763)))) (node (node (node (node (lf 548883) (lf 2072701) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 14630469637) (lf 30239724199971) (lf 30239724199971)) (lf 6644392003) (lf 122610379350219)) (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 15301640209) (lf 12684992677) (lf 12684992677)) (lf 114912455598217) (lf 140202699579551)) (node (node (lf 14564139159) (lf 3326265) (lf 14564139159) (lf 14564139159)) (node (lf 103916265447603) (lf 139651399532616) (lf 103916265447603) (lf 103916265447603)) (lf 14966972619) (lf 909411)) (node (node (lf 10805829783) (lf 3211625) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 52232641372183) (lf 15906676909))) (node (node (node (lf 565253) (lf 2089087) (lf 565253) (lf 565253)) (node (lf 97318121808009) (lf 1105937) (lf 97318121808009) (lf 97318121808009)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 5570207763) (lf 3326229) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 119858042454056) (lf 11879702699) (lf 11879702699)) (lf 120410416455883) (lf 123710025212113)) (node (node (lf 50031738724379) (lf 3195205) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 123159932829786) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027432137) (lf 8121000009)) (node (node (lf 1008894837821505680) (lf 3473779) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103916399665309) (lf 9076798002144061571222) (lf 16040943791))) (node (node (node (lf 368657) (lf 1153061708850118878) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 1826911)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 136351522422836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315497035) (lf 9445746396616225063072)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 138554169589866) (lf 12416622761) (lf 12416622761)) (lf 14295916739) (lf 131407546245291)) (node (node (lf 15235080355) (lf 3441021) (lf 15235080355) (lf 15235080355)) (lf 4228309023) (lf 12691900403601495457864) (lf 130857723101360))) (node (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 12080021521) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (lf 5436465227) (lf 1053967672365564066)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 121510330785989) (lf 68726792478765)) (node (node (lf 99517413499043) (lf 1089553) (lf 99517413499043) (lf 99517413499043)) (lf 139650795946142) (lf 16711885013) (lf 16712130775)))) (node (node (node (node (lf 1335429) (lf 208915598770236) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 15301640197) (lf 96218610196643) (lf 96218610196643)) (lf 14161584323) (lf 122610245001371)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 16643981329) (lf 1433647) (lf 1433647)) (lf 972888033719779464) (lf 9371954918371161129118)) (node (node (lf 14563844233) (lf 3522875) (lf 14563844233) (lf 14563844233)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (lf 16040845519) (lf 909351)) (node (node (lf 12819095707) (lf 3457387) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 12617996333166656798742) (lf 139104127590573))) (node (node (node (lf 1613957) (lf 210015244501054) (lf 1613957) (lf 1613957)) (node (lf 828755251310133384) (lf 12080021511) (lf 828755251310133384) (lf 828755251310133384)) (lf 97926681079912863791333380) (lf 139103322218709)) (node (node (lf 3422773267) (lf 3162395) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 129207314784459) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3342663) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (lf 1728595) (lf 1621361843262521384)) (node (node (lf 6644080675) (lf 3375481) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 1777753) (lf 140203773485231))) (node (node (node (lf 630829) (lf 1148553160883421374) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 15301640199) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 53332690034719)) (node (node (lf 10182981046450943836164) (lf 3309863) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 797232803100295312) (lf 13422362678) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027432139) (lf 6778806339)) (node (node (lf 2214830107) (lf 3490133) (lf 2214830107) (lf 2214830107)) (node (lf 136351858458792) (lf 139654889193596) (lf 136351858458792) (lf 136351858458792)) (lf 14430134419) (lf 131407411765419)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 14564384981) (lf 811091))) (node (node (node (lf 647175) (lf 3227907) (lf 647175) (lf 647175)) (node (lf 7315267629) (lf 12482723857) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 123710025195679)) (node (node (lf 10256632915856606773254) (lf 3375413) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 128655343566906) (lf 12550824083) (lf 12550824083)) (lf 5302214727) (lf 7315693637)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 121510599237781) (lf 13429788191944442740780)) (node (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 4094042145) (lf 16711885001) (lf 8120901689)))) (node (node (node (node (lf 1597575) (lf 141304224653501) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 16643981317) (lf 95668720124038) (lf 95668720124038)) (lf 15235342531) (lf 990912328639266970)) (node (node (lf 1187977) (lf 3326223) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 17046683665) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 53332690018337)) (node (node (lf 828750302433935496) (lf 3408193) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 828761849185206420) (lf 139652204838996) (lf 828761849185206420) (lf 828761849185206420)) (lf 53331750412361) (lf 7449665575)) (node (node (lf 14966841503) (lf 3244397) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 122610110881991) (lf 7449960527))) (node (node (node (lf 581639) (lf 141304358953183) (lf 581639) (lf 581639)) (node (lf 58827026571307) (lf 12482723847) (lf 58827026571307) (lf 58827026571307)) (lf 117111747289283) (lf 139103053717709)) (node (node (lf 12013707411) (lf 3178785) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 129207314768067) (lf 123709890961569)) (node (node (lf 120407194837147) (lf 3342667) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825655849) (lf 136354475212896) (lf 3825655849) (lf 3825655849)) (lf 5704933395) (lf 59930565173291)) (node (node (lf 3422904355) (lf 3473785) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913244) (lf 53332287348809) (lf 16040960177))) (node (node (node (lf 1679505) (lf 17249067257) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 16643981319) (lf 129205167022243) (lf 129205167022243)) (lf 5302198343) (lf 69825498701903)) (node (node (lf 99516339626131) (lf 3244331) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 15033172022) (lf 3557187619) (lf 3557187619)) (lf 14027432133) (lf 811043)) (node (node (lf 4093911069) (lf 3424599) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 1744981) (lf 1071986469458493610)) (node (node (lf 55528894308389) (lf 3473791) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 136903762043081) (lf 2023651))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 14227767313) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933703852103) (lf 140202833862863)) (node (node (lf 14429708439) (lf 3522869) (lf 14429708439) (lf 14429708439)) (node (lf 31339638579221) (lf 116561655005256) (lf 31339638579221) (lf 31339638579221)) (lf 7449731143) (lf 130307497681061)) (node (node (lf 6375612447) (lf 3440993) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 990910679573217428) (lf 15906726061)) (node (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969377509408) (lf 52232909905947) (lf 136905775325369))))) (node (node (node (node (node (lf 286727) (lf 136905708208312) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 14228168788) (lf 30239321546787) (lf 30239321546787)) (lf 6644342851) (lf 1558295504352788506)) (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 140202699612367)) (node (node (lf 14563942551) (lf 3506487) (lf 14563942551) (lf 14563942551)) (node (lf 11363446580124630417428) (lf 128656283091016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 125909249589412)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 52232775720983) (lf 139104127639725))) (node (node (node (lf 1089541) (lf 140754468700348) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 17046741118) (lf 3288670245) (lf 3288670245)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 109962437656616) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 12986944728738332016672)) (node (node (lf 972878685320413320) (lf 3391811) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (lf 14027448521) (lf 991305)) (node (node (lf 10625756950164884652048) (lf 3359091) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570810909) (lf 135804116066455) (lf 8523735087))) (node (node (node (lf 13490266249) (lf 140204310388959) (lf 13490266249) (lf 13490266249)) (node (lf 10994520702001000833058) (lf 14228185172) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377215173) (lf 9298167940976811278492)) (node (node (lf 12013756563) (lf 3457315) (lf 12013756563) (lf 12013756563)) (node (lf 3288719405) (lf 123157382692916) (lf 3288719405) (lf 3288719405)) (lf 1679437) (lf 9445746397716005191840)) (node (node (lf 120407194820755) (lf 3244369) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119913) (lf 138553766936676) (lf 66524279119913) (lf 66524279119913)) (lf 6107586579) (lf 13355929156955920744490)) (node (node (lf 12013838499) (lf 3375485) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 66526426865737) (lf 17248690353))) (node (node (node (lf 1679517) (lf 17249050849) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 69825364451359)) (node (node (lf 14295670933) (lf 3440943) (lf 14295670933) (lf 14295670933)) (node (lf 3959840803) (lf 17046683702) (lf 3959840803) (lf 3959840803)) (lf 15906611405) (lf 15369789603)) (node (node (lf 14832345243) (lf 3227993) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 12544182333624451366932) (lf 59930565189709)) (node (node (lf 95119098552483) (lf 1089543) (lf 95119098552483) (lf 95119098552483)) (lf 105015844126878) (lf 15101272277) (lf 1728691)))) (node (node (node (node (lf 548899) (lf 25502392428) (lf 548899) (lf 548899)) (node (lf 3691307043) (lf 14630821978) (lf 3691307043) (lf 3691307043)) (lf 97322144410151951708749891) (lf 122610379350171)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 15302008932) (lf 15906218149) (lf 15906218149)) (lf 972891882211819716) (lf 9371954918371161194702)) (node (node (lf 12416458901) (lf 3359035) (lf 12416458901) (lf 12416458901)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (lf 16040714443) (lf 811079)) (node (node (lf 12819112095) (lf 3359083) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 12617996333166656897094) (lf 16980484301))) (node (node (node (lf 1122437) (lf 69826438225983) (lf 1122437) (lf 1122437)) (node (lf 101716168319113) (lf 1187975) (lf 101716168319113) (lf 101716168319113)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 123156577386536) (lf 11879702695) (lf 11879702695)) (lf 129206509478091) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3342661) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 125358956118106) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15101206733) (lf 8120999977)) (node (node (lf 1335331) (lf 3506547) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 9076770979996205891734) (lf 17114718415))) (node (node (node (lf 630801) (lf 1153061708850118846) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 14630838362) (lf 129204361732267) (lf 129204361732267)) (lf 8412670170696942895236) (lf 53332690034775)) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (lf 5436448837) (lf 1859683)) (node (node (lf 981871590655615122) (lf 3375445) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614280873) (lf 139653681234026) (lf 136901614280873) (lf 136901614280873)) (lf 14295916691) (lf 130307900334251)) (node (node (lf 12013887651) (lf 3473789) (lf 12013887651) (lf 12013887651)) (lf 8523341879) (lf 123709622509781) (lf 1153052362329948336))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 12080783412) (lf 7315234859) (lf 7315234859)) (lf 927851487757353094) (lf 123710025195735)) (node (node (lf 30238650327059) (lf 3260721) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 5436465223) (lf 1876069)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 121510330785941) (lf 68726792429645)) (node (node (lf 125905692565667) (lf 1187973) (lf 125905692565667) (lf 125905692565667)) (lf 4228358177) (lf 136904298930377) (lf 17114783959)))) (node (node (node (node (lf 1597573) (lf 208915598770236) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 15301910628) (lf 783718705347707014) (lf 783718705347707014)) (lf 15235326147) (lf 999920078253867210)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 16644186232) (lf 3288719403) (lf 3288719403)) (lf 972891882211819656) (lf 9371954918370892693662)) (node (node (lf 14564139157) (lf 3277117) (lf 14564139157) (lf 14564139157)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 8781650092566125297862) (lf 7449894983)) (node (node (lf 14966579355) (lf 3539307) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 12617996332616565440534) (lf 9298226494919463764140))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 12080701492) (lf 828759099802173576) (lf 828759099802173576)) (lf 112713432342723) (lf 123709890928797)) (node (node (lf 82814444134824463330082835) (lf 3195163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 120410416439491) (lf 141302345490593)) (node (node (lf 10404369013426501156891) (lf 3162443) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825655861) (lf 139652607492186) (lf 3825655861) (lf 3825655861)) (lf 5839167571) (lf 1925227)) (node (node (lf 2886000675) (lf 3408249) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 53332287348821) (lf 1144045712696787118))) (node (node (node (lf 9887797121271134814212) (lf 141304359002361) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 15301927012) (lf 102816082649251) (lf 102816082649251)) (lf 47833655337027) (lf 53332690001999)) (node (node (lf 10537312403) (lf 3424553) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 14227767350) (lf 1466419) (lf 1466419)) (lf 13758980293) (lf 6778806307)) (node (node (lf 1946378261) (lf 3539285) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 14698569923) (lf 129207851638955)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 123709622509769) (lf 811059))) (node (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 12483436602) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 123710025162959)) (node (node (lf 10256777031044682629126) (lf 3391797) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 837768498751226002) (lf 136351925076026) (lf 837768498751226002) (lf 837768498751226002)) (lf 6375989323) (lf 7315693605)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 119311307415701) (lf 15906726117)) (node (node (lf 125906229469349) (lf 12080685108) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010416) (lf 9150593986187843240136) (lf 206716306915384)))) (node (node (node (node (lf 1335443) (lf 141304224522429) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 14161633475) (lf 999919527894007962)) (node (node (lf 1319057) (lf 3490067) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 17046839422) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 53332689952801)) (node (node (lf 972865490509791368) (lf 3440961) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 846776247694688404) (lf 119861129461846) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750395977) (lf 1612349146315407398)) (node (node (lf 8191210140627843104918) (lf 3309933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 135804250415303) (lf 7449960495))) (node (node (node (lf 1122439) (lf 141304358953151) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 12483354682) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 139103053717661)) (node (node (lf 14161191059) (lf 3211553) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 123709890896033)) (node (node (lf 102814874558611) (lf 3457359) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639543) (lf 138553498501216) (lf 8120639543) (lf 8120639543)) (lf 6107619411) (lf 59930564976683)) (node (node (lf 6644129827) (lf 3506553) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 66526963769431) (lf 17248936145))) (node (node (node (lf 1286277) (lf 141304358969569) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 16644104312) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839069255) (lf 69825498701855)) (node (node (lf 117108525670547) (lf 3260715) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 15301640246) (lf 3557187603) (lf 3557187603)) (lf 14832771277) (lf 7181459523)) (node (node (lf 4093878293) (lf 3473751) (lf 4093878293) (lf 4093878293)) (lf 94902964506261946789871642) (lf 48933972369477) (lf 1062978719843958954)) (node (node (lf 55528894341157) (lf 3506559) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 14564384969) (lf 2023635))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 14228267092) (lf 11879686315) (lf 11879686315)) (lf 5436416069) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3359031) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834789) (lf 117661166649416) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 125909316706469)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 972894631594852500) (lf 139104127639781)) (node (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441184869865881632) (lf 50033349713947) (lf 141303956054201))))) (node (node (node (node (node (lf 548871) (lf 1153058410315055288) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 14362001413) (lf 3154452519) (lf 3154452519)) (lf 5033746499) (lf 12765570287405265141786)) (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 15033171985) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 140202699612319)) (node (node (lf 12416376969) (lf 3522871) (lf 12416376969) (lf 12416376969)) (node (lf 11363464594523139899412) (lf 136352864600136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040730831) (lf 1062975421309026468)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 48934106488855) (lf 16980484325))) (node (node (node (lf 172037) (lf 139104060407996) (lf 172037) (lf 172037)) (node (lf 89462576903014139050622984) (lf 139271) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734412128323) (lf 121510733455565)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 1585320401054597152)) (node (node (lf 1269787) (lf 3424579) (lf 1269787) (lf 1269787)) (node (lf 93694038668630720082395158) (lf 138552827412566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101206735) (lf 991273)) (node (node (lf 15100813471) (lf 3391859) (lf 15100813471) (lf 15100813471)) (lf 95509714816837451367415836) (lf 9076798002144061571270) (lf 17114718443))) (node (node (node (lf 7379454313395251101828) (lf 140204310388927) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736874783114616866) (lf 14362001415) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377247941) (lf 9298154428528259072156)) (node (node (lf 14161240211) (lf 3522851) (lf 14161240211) (lf 14161240211)) (node (lf 3288719401) (lf 125356405981236) (lf 3288719401) (lf 3288719401)) (lf 5436448843) (lf 9445746397716005126304)) (node (node (lf 120409073901723) (lf 3260753) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 139653278580836) (lf 8120639529) (lf 8120639529)) (lf 14430150867) (lf 13355938164155175485482)) (node (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 66526963769417) (lf 140753462198480))) (node (node (node (lf 1679533) (lf 17249018081) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 11274616849) (lf 3288703019) (lf 3288703019)) (lf 118210990497987) (lf 69825364418639)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 109963645616186) (lf 3959840787) (lf 3959840787)) (lf 8707854109071898132676) (lf 15772442819)) (node (node (lf 10805813397) (lf 3359067) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 1531270608053633044) (lf 59930565189677)) (node (node (lf 99517145063587) (lf 1106053) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044462) (lf 136903762026697) (lf 135255098540210)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598770236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3691372583) (lf 15033171973) (lf 3691372583) (lf 3691372583)) (lf 13356277955) (lf 121510733439131)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 8265145767599913156766)) (node (node (lf 14563942549) (lf 3391803) (lf 14563942549) (lf 14563942549)) (node (lf 103916265447589) (lf 119860995244116) (lf 103916265447589) (lf 103916265447589)) (lf 14966972615) (lf 811047)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 12617996333166656897046) (lf 16980484269))) (node (node (node (lf 1220741) (lf 210015244632158) (lf 1220741) (lf 1220741)) (node (lf 828759099802173604) (lf 11274616839) (lf 828759099802173604) (lf 828759099802173604)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 3422740499) (lf 3227927) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3211591) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 128657491050586) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15101206729) (lf 6778593321)) (node (node (lf 2617548835) (lf 3539315) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 9076798002144061472918) (lf 17114718383))) (node (node (node (lf 368669) (lf 1153061708849987774) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 15033171975) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172895966150788) (lf 53332690034767)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702697) (lf 139650057355316) (lf 11879702697) (lf 11879702697)) (lf 7315529805) (lf 827491)) (node (node (lf 981886983818403986) (lf 3391829) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 138555109113976) (lf 16711622837) (lf 16711622837)) (lf 14698602707) (lf 130307900137643)) (node (node (lf 15235113123) (lf 3506557) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 119311441764553) (lf 140753461969072))) (node (node (node (lf 647185) (lf 3195139) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 442385) (lf 3288703013) (lf 3288703013)) (lf 963883583378350214) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3309873) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (lf 6376005711) (lf 6778806309)) (node (node (lf 14832345237) (lf 3162463) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 117112149942421) (lf 68726792429613)) (node (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 4228325409) (lf 15101272265) (lf 139654621749462)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 92370185240710) (lf 15704342533) (lf 92370185240710) (lf 92370185240710)) (lf 13624729795) (lf 999920078253867162)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 16912449553) (lf 3288719399) (lf 3288719399)) (lf 972891882211803272) (lf 9371950412022486253726)) (node (node (lf 12416458889) (lf 3350935) (lf 12416458889) (lf 12416458889)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 1712209) (lf 7449894951)) (node (node (lf 12819095703) (lf 3178861) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 122610110882003) (lf 1957999))) (node (node (node (lf 188423) (lf 1720444884026638398) (lf 188423) (lf 188423)) (node (lf 828759099802157192) (lf 442375) (lf 828759099802157192) (lf 828759099802157192)) (lf 117111478853827) (lf 139103322218701)) (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 129206509461699) (lf 123709890961617)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772813353) (lf 125359358771296) (lf 31339772813353) (lf 31339772813353)) (lf 6107603027) (lf 61030211084363)) (node (node (lf 3422871587) (lf 3424633) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 48934106603593) (lf 17248936173))) (node (node (node (lf 1286289) (lf 17249067261) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 15704342535) (lf 129204361715875) (lf 129204361715875)) (lf 4899528771) (lf 69825498701911)) (node (node (lf 12147925139) (lf 3162411) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 14362001462) (lf 3691421747) (lf 3691421747)) (lf 14832738507) (lf 876643)) (node (node (lf 4093878299) (lf 3359063) (lf 4093878299) (lf 4093878299)) (lf 34638710399027) (lf 14698569875) (lf 1071986469458690250)) (node (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 136904298930391) (lf 679987))) (node (node (node (lf 647199) (lf 3326211) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 13422362641) (lf 7315234853) (lf 7315234853)) (lf 48933166964805) (lf 140202833862871)) (node (node (lf 10671546515) (lf 3424565) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (lf 7449731147) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3375457) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 121510330671253) (lf 16980484331)) (node (node (lf 125906229502117) (lf 442373) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010400) (lf 1794139) (lf 141303956299993)))) (node (node (node (node (lf 1597587) (lf 139104127525053) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 15235375299) (lf 123709890978005)) (node (node (lf 1450129) (lf 3522835) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (lf 58829174300739) (lf 1585320401457315920)) (node (node (lf 972878685320429716) (lf 3506497) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 846777897163456660) (lf 123159664394326) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396576851988690042896) (lf 991333)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 122609976631447) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 141304358887647) (lf 1237127) (lf 1237127)) (node (lf 58827026554915) (lf 13422362631) (lf 58827026554915) (lf 58827026554915)) (lf 125908377182403) (lf 9298167940976811344076)) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053955576194228418) (lf 141302345474209)) (node (node (lf 120407060603027) (lf 3490127) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136297) (lf 139653010145376) (lf 66524279136297) (lf 66524279136297)) (lf 5839151171) (lf 61030076801067)) (node (node (lf 87650737709102135901454371) (lf 3539321) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022027194524) (lf 66526426882121) (lf 17248936113))) (node (node (node (lf 1417349) (lf 17249067233) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 16912449543) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839052867) (lf 52232909938767)) (node (node (lf 117110136283283) (lf 3309867) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 15704342582) (lf 3959873587) (lf 3959873587)) (lf 15906513101) (lf 7181459491)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051498) (lf 48933972369429) (lf 1071985919098699946)) (node (node (lf 88253503491431971867082756) (lf 3539327) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 16711885015) (lf 2023603))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 122610245099727)) (node (node (lf 963857191810515078) (lf 3408183) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661834773) (lf 119860189937736) (lf 33538661834773) (lf 33538661834773)) (lf 100949364644900102929465414) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 990909030104334484) (lf 130307900350669)) (node (node (lf 8412526040113556504708) (lf 13422362629) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 1558297154224275530) (lf 140754200477912))))))
set_option maxRecDepth 524288 in
private def p2449783 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac02286ad13fe171c5074ce9879a20c2673c727174933965d2834b185d322e1a7880297db0d3c4004ba594362e945f68c8a99c7305c2b44c8b866632c43f587e91012281c51185b30bd617cc2f88c8b140627fc507894d0a6a117432b8cdd9106255c2c64bed974a2fb419a89f6991b203461ecc0f13892fb65d28333143627cc61e87eb0fd21fdc5f689f71446280c50385350056009c646858519aa274c441894d0acd30f64f98ba50666286c40285b30bbe32345034ba5943633745d289f30052009c66f8a07187a27dc16b830511f221fc4a98c8b101130f6014802706a227dc4f782d7060a23e443f895319161ffc3f48c3c991716cc2f58c8a99c31e9c5e74cdf8fd6177c3ff4cdd94362e944f98c9910c2287a66dc88313a6322261eca23079a082461e4cd98cae335264cc39d1931330e3f58cc2993300a40138c9899af0e744084cd5879a20ca669c65719123346600858c999b26e44ad4cc997561632663c9d512ad2e96663834f199a332440088090fd227dc51183cd174933266668cc7191b323442d8a22991b0d3c6648ba5100a2fb45018c51129a220c4e98c8c974b17ac2f88a03141e31445d28c88999b33342d98ccf869e2022666ccc70b660d3c4028bed140616d44338a0e97db1f7c4f4802501ca2fb418c8ccb85160c6a664c3cd13ed331e5038cc58fd60d3c661c5df100933063ed8c54996b0ed41d98cb4997f1b843f34cbd82920322612c029004e0b5c6124cbb83ea32e637087750e0513c627784f0996f1c1c2bb831c996b1e340344cb38e4a27fa4b7c9c112dd25d601580270ad1226e4ba887980f621e444d4cb186662002657c39306c132b629e864d0c0132ae3f1875898f7153c63d4ca98fd62012653c2d706093296207846c99470eb44134ca182920e0a64fc78900d132763ba87ca99371e8c41748d59372235264cc309192f2ddc4084c958f0e324e222870099231e243e84c798f1a31e25bbcb7711ed323e5bb8950991b20cc4338657141d322e6288a029913195c4194c87905e3216607897699070ae40474c8190fa25ea5d2cba513a531fe47a891a98fb159c50144f189e220ba47ac9c911e931ee33685aa987f1fac61f49819392260263cc78f00d131de3f58be498eb11143824c738f321c7247ec8fd13aa2462638c71f142531be43e89b698db1c4c41848b3938222ca635c38507ed31a64db89b91239319e3f587fe98cb066c1f54c63906613f4418489380f604cc44988b5938622d2630c5e71009316e62d88f298bf195c3fa8c11106531762c684fb105d316e44189d3106531661d6837c98a300ac0138c5098af149c3e64c5583ea1c0a629c44700d1314629a8564989f0e344084c4d8cfe12e430e4c4b8f2601a2619c7ed186525564408954989326d4623c9c9138d31162e88804988717444014bf98056009c5fc4c418a8e16b261fc5db0ffd30f6014802705ae0c141948c3b971e23ca61cc651106530de32585aa986b175429786c89867151c2e686770b5530c63718706985f1c9c4f74c2d8d0616c2614c549185130ae25d861c9853187c30b48fb910223ea610cc21129d309e3c387d0984b0c14611c8f5184321ec60fc9b50fe9307660887f4983721fc4a94c1992a625fc47c4c179392253a60ac34d1009304e0fa822e982326cc607c9d513a5303634085b09817178c3ff48d193622342486c8831219302616c8c078052009c1824c05888a125a601c77d104530064ad89b913b124c64d8893097ff1b5c3ec4bfd8a7a197c5fdc4610b192fe629b856497ef151c2e785ac977f2efc47a4bf58a6e280a5f9c8670ffd2fc645c88dd934223725f7c2d907260c025f6c7df0fba15ec2be831902e22fae270806897d305c432284d709ca1d725f3c7e910ba17c44014bcb89ae2f2a5f2c5470ba216aa5f1c29504892f8649a89c112512f7e382870309c61e2c0344bdd8e0a1c0c271844897a314445e84bdb84b61d7a5ecc6d10ec61d025ebc6d10ec62e143a08bd5938a2f4e4ea898c97a30af40474bcf8fd2216c4254bcd8da21d1a5e5c4d910412f263f2836f0c2d2f1e125837e978b1584229842308412f0e3d68bc190ae212a5dfc9c913692ef607880ef16fd26264d189889777032c2b14bb98ac22ede2118700976b1fb41f1868b10a52ece07b80c897630df40cd8616975f052430b4bad84120ca25d5cba512ad2ea61be87df10992e9e3ed8756974b220c4a64b91801e07745c84ba38c5a01a25d0c3b117152e7e17882f300452e763ac875f051e13640344b9b8bba16b2443c89310e301544388886973321ac0074b978dce12ec3ae4b958dce1ba40114b93801e2e4602a886b138222125c7c9d511f92e3644889c112812e2e3c2878300d12e2625c86850c292e1e1eb8830970b0e744074b8388ca12d42104b818e3e2cda5bfc20d041e2df6007807b10de270c4494b7b912601ea5bcc80d16ef21f44e54b75882a10443ab4b738aa2154c0114b718fca152c2a680e50046079c18d4b6f81ca15f25b6cb570fe92dae19e87f496d307d43824b6796b62d7419e81f516cb0d1c5504b6396c22c7c2e38afc96c316f42df8b0096bf2b4c2df8ad696bb0ccc18b8b5b867a0d0c55c4b59964216f459b4b5796ae2d6458685bd16212d662e185b9163d2d5e58b8b250b6a2cea5aac02f017205840a5807d00d1) (ReplayFast.packedGroup 6 0x35ee04e809b0666048a6bcc7d10f0e34826bbca69046e07d46904d7594fa2a044aa8a950b72182404e809b0246047419980cb1ae9320664089b692ab026c304809d12aa048a6b9c385102125563048a8114fa028404e809b010228b402b89ed066635cc356834f14da04741a880cb01d229c4534801f05ae1ffc3f48471153a082424a83cd14f20ca42db890712aa3582664ccc91ac135ce040807d00b6015c34a86491ae31fa442a87fe90ff255c44189770d4118260758a7d150214d432580a10136182454a85b90b1e255c441894d0ac2108c24b8d1a8c1329f4325860914da03ac53e8a810a6a028404e809b00fa28b453880ff05ae02dc092833306a229a469f890510fe257c2c785950b6e114c6b94609813a026c3048d71152a0d3c0924d7181d62a0429a80a1013a026c2dc858f12ae220c4a68561084604941a58a690e6235be24b8a788c1301f451680b701fd02f6040807d145a016c02b86090c8e1a5c3208d6f10b21aa405e80c301fd322e66389b2817b1f746bb80a1013a026c51689ed023a02f46b8802319160d2c20c8413152a29a4247873114f135de04e809b024535d66108d609ae7125453c4d7180ae27b405e80e89adf008400e860900b6015c32086770ab135b621685609ad71e5c3e54d698a6a15826b3c64d0d3d35962ab814a9ac70d344004d618a6a158a6afc6231049357625f861c9ab70f1c61c4d5990ae208a606c7ed1819355e42b88209aab21843e8492193be0fdc440c8811241354e2278471092135462f38d4a9a9f195c4174d4d85be0caa6a5c72114f1352610f83f49a8f14fc5cc4d4587860caa6a1c2ed05de008a6a0c763101d34fe104832c90df270c4374d3d8346221e443807a9a770b5c1954d398e8e1d0c26584a49a6f1e646744d3583420f2c1fd4d33869a08da698c38707ed34be1a18d2d85b20e1c1804885910a0152695c71f152934a61ce83431a4f2044692cc490fe92de65bc89b69a471c9454a4d218e3e2a3268fc4530846124268ec5ef1a371c9453c4b9990da2e6268cc45d0b19345e3b1880c9a2b124453c4c4d8a9e3132689c23d048618042ff812b025e128c24e8b92906b0f1c41a4935938224d21ddc41109aa113a1dcc3bb00c60ee2688c5490c2d343e41288230c7a31e2686c811138a220c4e98b86992314b46484d0b89be136c3804d09979612f2683c4e500d218e43ca4d0589c21122681cd031602175c57e4d038bb617b458f4d0189c2113a67fc05900b602843ca87d099fb1ca45004cf98e421c8c5524ce78b5612142d84ba38c5e2e8a4c6c815138a220c4c689a50e8217e43ec4cb38f5a14943e74c418bde1b225b9c7e10af9254e2e98c408d5f339c5d28cb316e627cc5d286af140e254c2f48a0319e616cc67c4cfb88721c124a9cb7313e61abc5038ba512a6280c2dc8cf319f3253c43d89b519e30d0c3fa495396e627cc3578a0719e22e941a18a0f12a627da679c5b918a133c65d280450a5e33c24a9c5bd18491abe4f489e301d617740228953024604840b3802516e633cc07485530b5a11a42d5818f011e1abc0d586b3059e1f3c15d823492a72e945b989f30052009c19989f705ae0c1447c887f12a633cc5018cfb141e17740758cf899f7170c6124cf98056009c63d8a0b0a6e159a67bc7d105621f1a679c5dd01d62fdc2a38467008a2e944f489e3004a1c7c6788a1308fe15f406c80e3004607a43728bde96e733cc2f48b7299eb0a340344cf381d601141a5812101ca2dce5018b73140e2e944fb85b918a2253c43d8cef936a2daa5b9c0eb008a0d2c2ee812101ca048c0b389e913c600946778495092616b426d87e10aa22dcc22781e717bd33be07580450696177409080d70246059c5d289e913c600942338cef0046063c38f81e70b56284c3f08bde99df27a44f1802508d2119c047802303ce30be10982328d5f2e94357833d13ed1abe5d286af13e630bc61289f6985f1abc4f98ba5185e281c2de858519de283a678c71f092e11145094cef8052009c4fb82d7060a23cc44189d319aa217c5114c998ec21c02617c5b3174a30bc50185c3141e03ac63d8a0b0a6e1abc4f9802b0052009c4fb82d7060a23e443f89530acd30be07585b30a8e16ac35789f30c9600a401389f705ae0c14479888313a6335451188571932287a357c6af0b662e9461787f5136a21ec4a78c51140617a46594ced87ae3222672ca170ec6284a617c5b3140e174c6178a0299c70a6c1fd4c2f974a00ac0138b718fea338c4da46b5982e26d2357c9f719ca2e9407589e913c6009435a87f5136626d44db888310f621f44e9894f138e25ec3578c5114060394090811f185e011c5b8857d0af613840b5806903e20c7c1c283b31022287a617cce501d62e9435a87f5136a21ec4a789b31106274c4db887d12f61abc6288a0301ca04840228c2e8d5f03ac0158027140e1abc501856517f214cc50585ab0d02192c66a8a228d5f03ac0728547023e15ec2d5819f0d5e192c3508a0e8d6b33945d280eb13d2009435a8a070b7a16fc2dc8a0f13fe280c072811f0d7e06a42bd85810fca110418d831919d70a2c03446b599ca1ad4673cce713dd1ad65d280eb13d2278c0128ceb1406170c2e28a0f13fe011409186b5034e16ac2d78b7308d2079c0478237055a08ca675cba501d603942a381210af6)) (q (ReplayFast.packedGroup 6 0x374c54a85f112f9376600e80210ab1375e1c382d90605374e4be86b900ae016c6e98cb70c8d37561958bbd0651225644a807a9ba725f42f08d1a9ba311742c84dcf81d6046a4bec05700b619042f485eb12f937364dc895b1a31372e3c38d589af3215c65bc0a1013e35e24becd2314f121f64bf897c90f7016c02b887b10be191243dc85f153236b4538883d017a28b402d805713da19242a48cb70fce0b545cf82eb06ea29b430e839d066a104440889c7139621ec43e89b511ee0c0c065857d0b6617ac6e4c7f5152932de02b805b0c922a246d68a71108202f4050809b179e2a5419e8cb70fea16cc2e38a79092e11146904cb795321f8c02b805b0c9215245448a2d13da26d443d89c71b922a4440688110ec60e145468cb70dca1b8c1c08149004537264da887b138e1f8c2a48a99017a28b44f68b95029218743aa8d730701371e00f81491ab936b642d8dac9b8b0c046dec1d30e0936b66de80bd00b6015c54a885710be2a6454486450c9215246d687a710a61f6c3ef837d0c221d5c3ba8d209b5b32dc1bd82d505d629c4536833d19ae0e744e58dad10fa032c47b8302996f2a4403f805904be073c0e681c30fce1fb45388a81067a16f43fa89b510f6271c4068cd70ec21d8c5368cb715192f565ea87429b8710fc3804dc18fca12ec5cb83790c3936f640e805900ae0efc42f885b14e2015c02d881d0c9219145448a99070a2a540728dbc9b7f1fb42d54dbd867a15246d64dbb8ec21f2a6d6c811138e21ec4da87f50b66171c38f857d1b5a29e26dac09d01360d3c2f58da89b3714cc3f34c438ec21c0a441c393102102f66cd8a991886220c540808100fa02f4356884310b62a243478a950b7a1834538833d0fea26d443d89c71b6a313c53a8d731b5d36d66da8a989b7326d46dbc87b138e335a6daccd714d902f605e8a709b671ca453440bd817a220c5408c431b36028404f8db5152a1f3c3d38a99067a028404f809b0fa233fc3b0880d138e21ec4da87f50b6616fc6d94db58fd236962f587fe9b37220c05e808100fa18a4319868e9887220c05e808100fa1a5430f869692af1fac62148839106255c6cd8a99153a192c050809f1b4936ce6028a788d531fac3544db19022076c4e888fb0601220e4ab8d9b0c96020403e86ad0d26183454c8a71153a01fc03e83eb19aa274c44189c510220e141ce838d14da29d46d7c2eb06f936b62228a8c9b57027404d8333067229b42e98da981ca04926d3cc3d102136963e887cf0ec21e5c6d1c80d1b4330f44174d6f8142026c3958d6e9b3f1a844088d9d988e25e26cdc0bd010201f431486330d25366616b83009aef037c18e495780ae016c33b86810c8a028404f88570fa2015c02d86770d0219143c38a8d1a56015c02d86770d02191442b80bd0fda1aa62e887fe8c13362c3f340bd80b6015c05e86090cee1a0432046098c1202f453e864b153a1aa45448d7712ad36563a883829aef1ddc050809f0136360c3cb87d110c22a542e1882f13a6220c4d98d769b2707d411b4d838142027c3e788190f95255e050809f1b262a5443089570fd6360a6c9cd210142027c040807f1b031e1c6bfc7b50f95253e3f585db10091aa605e86a90d5a253c633cc67152935ee1e68cd51aeb0ca468fc9d9184f26e44804c2193b2261e4dc8986978b277460d856092af309c54649559842158a4a7c0bd0cda2a1453e86a9153a14dc538833d0c96253c44189d319a9253e4d9894d0142027404d87f50b8a29e424a84970b46108c08e80cb0acd182605e805b00ae19243368646817b29f4325808100fa2a0405e8a9d0d2a1aa43048955152a16e46bd87f51366220c4e9886d99aa29c205ec05b00ae02f432486710c8d02f605e8a7d150214d4325808100fa28b44f68d7f15121a3c6ba85b50c1618346c087db0fbe1fa454a85f514e2347c5b589b3136a2f14441887b12ae253c2c78d6101d6032c43680c9035a008a436c2f70b6a14d451489e9136626d44db888310f621f44ab894f12f6163c2c685611ac20294200886b801e21ac43688a101a205643504d8180fa02046bf868f0c1629f45408a890b6a35d405e864b145a27b46c087e31b262a542fa8d951a3e0bbc0118bc50fea365e19e8a709a3f347c5384bc58a6a26cc4da888310f6255c4a78bc50b19347e54a8a6d067216d43258d1e9b2b35fc6ba8a7d152a17d45408a890b6a192c1768a6d14e20ce468fcd1f0fe9364e42a8d9310aa20026c9c7e314fa2a0454485b50be62fb41a88a791b1e36245468d918f0e1c0a6c7c05913da07140fc4d81817a01f40408d7f0d1e18346ba864b1b01363608a810b0191362e00e801f0dd5361e4ac89c9134d36063f38d81152a215453e8a81151216d429a8a2d13da361c37186e5004617cc53c845d0b1a255c441894d1ac2032c064810b1001361e53e8a810b6a2a346c48d8714f1362629a845d085a16345d585609b0f028404d8d53083610542484d538142026c0408a2d00b627b46a94d8590aa360e391880106a229a26c0ca7d15022a242da809f01361fc42fa8d1f1aef33c43fa8a6d06660d1c6bb4d1f8b6a14d4050809b136626d4441887b12ae253c2c68d1f0ac135fe53e8a810a6a192c050809b0d5218244aa8a950b7235ec3fa89b3136a220c43d8957129e16342b08453084635f6247845d14f1) (ReplayFast.packedGroup 6 0x27244c74ea78fd22132752c4430e113a8e3bf875709aa1c024e3c9c713693a860ca837c9d3f14f45864e9d8ef21dec0344e9b84a60dea448c89100f53a66141825e9d2f1fb433b884e9d2b0e9440842a5854e0a941944e9387be3a4632e88329cd739ac384488d80aa25cc4464e8f8cc214f42c64e8d90223a2e623895890df21bc0074cab99560dea744c299052e0ca2743c25906f53a164a1892b938624aa741c5f31011201e2f988069d0302e40b080e89cff011408d4e7d84be0dea73dc0450be6048a73cc5f3100939de0228496938f27244e3880e9ceb1944739c799105d39c628f8b8d971a01ea737c25b06f516a63ee85a89cdb0e14735c1d3060139a621c87009ccf192c2d34e6588ce169a731c68110a539862a787e69cbf011411a4e5d896e108272dc72515f5396629e8b0e9caf110c3804c9f87060dec0b18b9c8c131e2c64f40c7818e182272ac07b1122239a729c2df07ae0d82728c5490c5220946888be58c2a0a3c0b18bcb00d10fa60cb819b17c90f9e1f4808907cd393e4e5897b1022056c3504e4d87be392e33488329c9318f431d80689c8f18dc31c8068845b08b424b4e4580ca019c1db4e438b6a35a2720c38d15e52f765ee8e3f80661c1271ec4df0a6138ee19d8e3985be38de1e183289c6b269c3ec447788ee11d434f4e3383d21c0a718ccf91c5f2c0c3948aae990701046414e2d8f5e0f844264e2b859e1ebc3e74e29805e00cc2be4d6d8b8214dc6b64e2786a22002712c8210fa205c4711c287076d388642d8cde9c3f0b6416b8ad09c3b151c2e8857a9c3729740474e19832e16c270bc7e90fda2c9270ac72115f5384e00f80211bfd383630b8619083a12fa701c1630c3522464e088909bf7104425f4deb805e05b463c4d878fb2361c2c64cb5942a32d45634db5805e00cc2bf4dad80f603cc44b89a1116136ae16c8300993b21543f4884a92b7256c6aa8a8d193a36163f48d84993b256c4308e0292b732742f5895b153a350e3f4885b0ffd256e4be86b9193a187c5448d430b06381c53c845d0b762a64050809f013a026c03f80811056195c6d587cb0f2e1ed46a786e113b21c044dc857712b6164c075811c9b571d843ba8a910f3232346a74d838f2a35fa6a1c5831a862a326becd17152135ae3b0880c9a871c847038a7899d3028404d84531af9327605e80a1013a015c02d864910ce17c43644c6793da28b46a14b9f8bce30124c1cc8f0ac125464dc895090f726e44c146b995021ae454a85df10f5274e3908a8c90f71ae454a887b10c22a0435c8c6690f721ec35c8a951502015c02d85d10bae192243dca7115322a0435c8a950fd625f42a780bd0b5603ac64e8a6d10f6274c53a8b95878626da4e9c97d0d722a5453880bd15021fac2a785ab01d6169c4f68a2d173e105c30e83751b5a2a74483c3cd136d21ee4be86b9152a02f454087eb0a9e16ac4e985a70142027c03f807d00b2015c4f68a2d0102016c07c87e7120e2e5420d814b08da30143ca8d7f15021ae454a87eb10f61ffa483c9070fcd32764e986b91b6a2a52636c7550c39274e05e86b9152a028404e805700b637ec32449b785ae335c19a8e12920f2e5420d8d5c8d732a046c186b892032a2430f8a7c8d73383454e8a99017a028404e805700b629c435c8901120e1fd46fb85b30d921922483c0a1013e26d44db89c91372271c4ec880d0ec21f343cb8ce892031ae453880bd0142027402b805b1b5619242ec86c88d7329c419e8e0d153a0f3448080eb14e2383454e8a990142027c35c8907138a27544e988311a6e1c7c3cb8a91193a2a32483c80d19ae1d84536871f0e4e2a346608a688d73383454e8a9912fa153c05e807f00b2015c4f68a2d0102016c2d885ab0b661ae43fa8649136a26dc2e789c9137211b44e389d90836203441887610f2e1e646f58a90920329c47068a9d15320cf44808a71067a028404f880d19ae1d845368c6d065e241c49189df1ad620c2636c09f0136080c1048a69069608d2480c9cb138a26e44ea890113a631b41974e139396309c1954d839502360c5384e119246241a6c1ce0d12fa188c544862914fa170c54e8d830f2e0f3419e87f51c1f26dc4dc89d9106137ae3f387570eb212ec0e68dea9c1b35e470680bd0142027442f86c90baa346a706c05700b637dc3244e0b803e02fc6ae4df78e3e1c945468a790b9e37da6d6c0bd1b5a213a704c0c50295377e4f68a2d1a861f9a4bec97d1bbd381e050809b145a020424a8497086e11c2700cc11105d37fe17a87e692fb25f47008dff153a38163f487fe9bff20ac7008dff1c07028404f87d100fe02043bb87b51b0538064308dff817a02844be809d00ae016c32286c910ce377e54a8ddf1a4137f66fb8a949bf7219c3644df98f2e20c26fac2eb197d377e05e80a112fa027402b805b1bbe19143648df50c8d37de6028d1a9beb301453c87251be7219c54a4ddf9bbe360a6f8c53d1a313016050809b180937be229858c9bdb10443804deb973e097235ac6b50ac137a63f685a69bcf0bbc3f34de3897a1d726efc97d017a028404e805700b61e1c6ef86e11aaa2a546f28de30c81379643286c89aab1e1c050809f1aa9378e3928701088a29e26f0ca69069629b26efc7870142027c03f80810f6a215c3e84ddd8a8e169a6edc3c71061374e3f6884a92fb))) (q (q (ReplayFast.packedGroup 6 0x3c3e29e82d91e5a3c3a79ec8a511113cee04c80950d493ce61998802928f22e44a3851e9e6f2cdc590864d16593cd6542801b002e00644b34f33868a0b6429a87f5136a26cc4de8c17124e331c798c87d0b1a3c4c34f4f2f8866003c4964f138812158c2b080cd08ea13347894f2d8a7a3c1a795c6cf118d3ca65cc88a101a13c9e2f987fe9e0f0b643678f069e4b0b644934f239e122762790caab18b62b0a78fc7e9109d3c7677881309e3721cc45b4f1982ee02b40a981309e2f2a7c78ac723158d3c4e21989290db62e62788c8af11293c3e55b8ef51e1b275c7614f0b924e275a784c6cf11c13c1e3ec88fb14313c1616c8c1711ea249c1828dab0da61b5406780cd071e2e644428f03885e1582780cab31dff1c8c5a14efd894e21cc49c4efb9dea26d277ccac30c9a2b0277bcb11161e19345864ef58d9e249a779c95112d5316e1e38c5b14313bc645a8b7a9ddf14f42c74eed8fea26cc775cc0f1d853ba6774833f068a2ae2774ca9f06722a8250cc38714313b9e7738ee91656198458f4ee98ca2195c58e4ee7967e2ca43268b349dcb0b7c1944ee3849a1d6a770c6890d16006a76fc5050a1e125276ec3c3071a0fd276dc25b193d3b6624487ca9daf26944b989ad13422dac6248d409dab2b7c3b18adc9da72ab42e38aa49da3111c3834ecf84b63a743ac4ecd9d3a1d5a765c08d0a163b263af89c904b93b1e021803f0b593b1628784709b133624761c3c7106538fe5a68763168d38d60ca814a9b1333545684bdb806238fa532c3d71065298604486948d231ba417687e68d1b1a44045868c94bb152c37387e694b311042474a55833203fa023c09b008d2946008801305e9293652486450af129262be816f0af12916177854d0fcd28b605e86271459290613e8758947b039408f4a39935216f40114a2b803a0bbc5154a35958a2b042de8aca9387070c4e14a3183b62fba516c60b0c5627240344a2b81be288618d8319051607ea50cc2d90682279e0ed830093c70f0c19d83f493ab12ec21049c98eae0a0c3af49c384fe07e24e0c2df07860cec104832911fa0fd24dccb750dc2111c25e8756936316dc6c440239412008a4d7ca05135d26b64fc89ac935728844d549a9942226a24d2ca1d1349268e51289a2934328644d04999940226624bfc9f512fd25ce50a897292db27c44b6496993fa25a24b3ca0d12cd023e4f6808e92cb27b44b2495f93d6257a01ec02d007900d64f28034922f009448b4047805a011a047c9e7011d006e00d808e803300640474017802e023a011ca49004526be5228022935b28e401149ab94c2008a4d4ca510045269652e80229347299401149a194b2008a4ccca41004525fe51a802292e72954011496d9462008a4b4ca3d0045259e526802292cb28b4011495f9456008a042c0850045020e04180228087010c01140418082008a01ec03d004500d601a8022922f278c0114087810e008a01fc03f0045015648b8054801f245c007490b922e242a455c917115501ee4b9807a929325cc4a448a992e622a2445c9a1111521de4d0887690eb268443a49479342251a476c9a111d90ba64d882e890e726c4439493f93622592466c9b1119922be4d888ae914b26c4452493d9386266249bc9c3126d23664e188d89197270c46548a39386228a46bc9c111ad23864dc88e0913f26e444f489993722262493c9c91c6910364e4840c924b27244b4490f9392243a463c9d5118d248e4ea896684f7248c13d48979246225a05ac9230169244e4918912918725fc461488f92fe223a478c97f12d923964bf895e89ff268c27f41bf934606fa3ecc9af0fb1238e4d687d891c326a43ec48c7934a1f62462c9ab0fb113fe49e84fe918724fc27f440d924a103244fc92708190ba647882e885532394154427b91c609ea44ec8e104f506fe46281be9133230c0df4897918e06fa05ac89f0169223e44e80b480f7226403d488b912e01ea02ac88f00a92226444805490ef222c02a400f90ee003a43ac875001d21ce439800e977b1ba45ed4b7f806e2ef25b6c03916fd031e5b68b3a818b03140634e0b8aae382a6e3c5571b8d3a8e3708ea2996b1e1c65a4cff813e33fa639c6d718e53a0e1a88e82900f0d444034e7b86a239ea62cc2eb18b1309619c8c2499e316f467840f5806e03d2165c0970595069604a81a481a7009c06941df8052077a0f1c02903c5078601481e081e700dc079421180720842231c03b08c510ce0158432886300ac218451f8132147a068c02701a10fa63f583e89c7b028471e4ca580863292682c0331a0934060198d0088e3010c238446f808611ba236c04308d91136019844c808f00f40234531814214c2074c02f01d10b4e04f82d297c7099c5f14bd180862f4210cc04104310856020821481ff00fc07f444980661122100c031040106ae04e81aa842f010410b421b8082086a227c033089d112e019844a88a300cc22841ff806207fa0fdc03103f507f601881fc83f300c40fc4e81805e3a026fdc4d51bf50eee01983ba9d8305c43248ebf80ce0efa75ec4b90c292ffe2f88808934f27244d38bfe9d7712e43ab4eb98a2614143e74eb78f92141c3e84eb5808a1252759c54f0b4d264e4d18992938f271c3fa4eb198de1fd2757c04502493ab660e8d4e9d570c0447bc9b911ed3aa63308b0e931f) (ReplayFast.packedGroup 6 0x2cd429b8cdf16a20d142e187f5136a305c47a89270ac21b344f78b471a5e108c6de49ef83b63c1213dceff01e627bc62d827a9a270b647b84c5b8e4e27ba13dc27b19be2d3a13dc27b1d86194466f8b30858730ec50c427b93ae24944ec82d906aa337c58b8a1b14b62a4c59885370ca2238430085ff0d9a04ac097812d0932316c5a1827b16923da43be882310421d740b88281056e190412e84e103861c1a13dc40b13ae24944ef8d130dbe1274250873910de2e644428b7b071e0764161827a9f3b13ac2534f7f8a7214ec5cc4f658666177c40149ef954e2aac4f78ab31ab6170c4ec8c6f1efd27be5558aa70a6e1fac3288a2f13de0b642c183c7070e20cc4ec89d7184e2384487892506c20d7c2ff812f025a06f4205886f0bbe22b440180f506660cac5504f4b8a8a21ca77fcf6501e63bfc55786a91e953bfe7b280f30e4e1aa477f47318e622c0a7c0c9e315c93d967b28f8f1f023d947ce865115563e7e3938b309f3b3d947cb4f9b8dba3e662a189269f033d947c08f9796a23e563938ab69f27174c2bc4f9183a634ba7c7caad1f1b1c9c59d4f819eca03cc7c08f8b956a1c9c5a74f819f023e2654f8f878e4e2b2a7c0cec313b2277c47b8c6f11023e0455983c7070e0d047c2c3f5044a36aa7c1c729160d3e062a38f7f0b6638a47698445180a15e472487930e120a2c4114ed38e4e3b4a7bfcee90fe93df628e869e9ef708941fa4f7983a61c227bbc7050e020a340fc4f758f0e1f1a7b9cd0b0a613dc61c78f6f83b20c027b2c6a901e522ae3be88ab1c922082787c5450a8604b45be48ab8f261b84411828b05021c1c3ac875d087e143468440f39dce3c3c37680f311562c6459e8acd14be287c5938b5305b23cce7618f318b6a14d44ec89dd12a2333479888e091571bb47738f6516ae22ac5a88b3f1446298c55b8b2916363ccc5674f6d868a1fd266eccdd13653dae56487971ed31b843be87571042208c5e58f629ecb3b9c4558b3f16522c6c56785b50a6a0b647b28b4d0dae361c49388c708a611744bc894d16161a7c2b08517084617cc2464a85922225ac689835e91573b9c4558b0d163a2b0429b82d91eca3d6459148ab8dda3b9c7b28a8515922afc5628ac30a6a16d476189d913ae27744a88ccd124a21f42b185610b1a163c2ff86010d3e0294200849d025611d421980d1115624b2542cf651dce2a1416c8b0f165e3d9e29a8f58950b0b647b28ee70a7a3d645588a8515bd3d96370877d1042208c38084e11ec705c43204f619ec22c442db8b009ec316d42dd8afa96c3300441740f39e1e3b9c5b080f3159a2ad45a98cf595c62a1653283d7066e082454240f39dce03cc5128b3f153a2adc5948b35159e3d842d985bb19ea2c2a7b0c2d90a7a2a74512838706823d845a686d71b0e231c22e88f316160c0c2f3844501961ffc3ee857c9ec31b843be87031042208c1458e48941b146c44340f381e62a7c5628a0d15812a1668f8ee4941b0f1c64489d9184e2ae410482df06760ca2079cee705b203cc5568b2b163e14f41e38387068220cc4ec88f711c236ac36681d31b2103ce16c8ee701e63d842d985bb1ec628345428aff19eb11143ff87db0fba1c143808a490f2233d27b1c2d90ab614f41e38387191227644eb89df11ee2384487888106be0d840de812b025e202419983f506060a5413380d3114e237436b824681e70b6477380f31ec32aa476189d913be23dc6138881078e0d041c383f51b56087c1948ad681e70b642ad80f315560f1c1a0838719123d7e4ec89d713be23dc48788811ebb0c0c1b083f702a6029c0ba8f5b8266034c7aac8a5116d10261eb832a81e70b642ad853d1eaa27bc51783c7070e32244ec89d711ee3334470890f0b1a163c1af8361081206f4096812b025e2e6443a88a11162034c079833506053d6636b8799124e275c4174f558a7a0b642ad83c706820e1c64489d913ae23dc66688e1121e36ac181858d0b1e0d8401481d5014a00ec204812b1e912d867878ee716c22ccc59e8acd169e2c9c55a8b530a7a0b641a285bd0fea26d44d98927181e3d525b0cb61159e2b145658a3515823ba41e38c5e96c33b9c16c8b6116a22cfc55b8b29166a0d142de853d0fea26d44d988f5124e331c366858d1a5e074c36b8b4d0efa11743838f0d888a2c2a5b0cb61164a3bb63938aa8992b1e645914b619dce3bb43e98b61155a2acc2de8ec313b23334386858c96c33b9c77686cd1d8627646378b611e1a3d645984b6196760d143fa8c9516c13c364ec8c6f1e1a3d661a285bd0fe93c364ef88811e1a243c47a82d90ab6286c52d83c706820e1c181836106be36ac1fa812b025e06c40ec82c701a6228446b8b990dba091a7abc54b087e10827aac345105e1f4c2de87f51366331c38a858c9ddb0b647768aad15662aac2de853d1b0e249c4eb8711105d3bb616c8f0d124e14f45958b310b7a0d147764f538a0614c2787cee71e1e2abc5638b4705b23b0c4ec89df11ee309c44083c706820e1c6d583f5043e0ca456e4f518dae2d027a7c79916813d361ed83d9110d3d2e38f8ab299b70f1c66d89b29e1f3b9c7878b291552316c5604f219142034a787cf0f1e422cd27a4c0d310ea229a787c53d1e1e1b3c5678f4795723d1676182df1e153d0e3918ab69e830b7c55c4f3f825e2e4a796c7771041)) (q (ReplayFast.packedGroup 6 0x3ee27ebc8f311ea303c6448b270a9e1fac2ef8ae3186f23fc4eb832b106603ac61b4fd5952e297c2e187f5136a23d41e38fcf9f9e34ba03cc9ef00f203ca47cc723168d0e3e3be82c98dc21c0a03cc079156e0d047e88ab70e4e2d4454d8a6314460b642fb838719be2ca42da853515ca0b241c88d131b560c0c0e981d5019a0e3c47c8a19168d23e636687030efa1b5c5a6438f870e0b6447088c7122224744a683611f560e3a164c5b5070e0b6447988f911ea2e3c4868c1b12360cac19483611f560fdc1fa80ef040a054c164838f871e04ca7e9c53516513f461e18ae4871f22dc45c8873084e21da03cc079071e3f447748ab29fa30d041c74fc58b861fd44da8c171f893f3e2e187f51366303c419865b0cba20c44da88f50722243c60b81d500520b647df8fcf0a72158420289269f9f21d443988b9112a04cc15083669f932244442842f0ad13f164488895110a109c4398fbf8a7603344aa44278a72109c2b0438f80f20e3c7df86570c963f1439183551f913f3663789109f933f1c02b80590d723f227e2c079071e0f1c6968fc510613f2e16c8a5b15263f2c4798b8f121a0cac78880ad06c13f2e16c83910606033452d8a931e223f2c47f4f1186560a9478880f49f97243c1b08fa506bd3efe6968ec29f5b13c434f4f858b861fd2696c9d911ee277c44083c7070e3e121c7c2d90bee299c5178ab30b860f1c1c3838f0fea20c441989b50cba196c47a890f07220c0c1b0835f019a3e9203cc079068201e47df83551f9634b432586571f8a1c8c7e34d2d80f23eb469689d91d853eb67d681db06aa3b0c32586571f963f1c7e24fcb80ae01644ad8fc9876e20927e3c7871f822c842a78be50c5e31e27e2c79706aa208c410862f076e3f0e14387c89f7b1e5c3e44bf182662fc41234fad9f7a0f6c7d64fc18f0e28527dec5f71f793efe7df8ddb13b234b647b8d2c9f7f376c03c8fbf0cb619741e389d911ee0e440ed85f71f82277c440838707ee02545aa878714a53f06411838513be22047bd4fbf905e277c4408fbf07b63eaa7dfc5f700f220bc7dec9d913ae243c4ef88811f713eee2ed84969f7323dc1c882d9180e309c1e3838707ea36ac181836106be0b1c164821f03aa03340998ee5116e22e446e82471f6732c451b8872996314e436e88e080f33ecc32b8aa90fd632c453489f11f66192c32b8aa90a9e2f945d1862f0c5a0d5403c87971f6d31fe63f83029f6f1fac2a785df0b56169c07d80f9029618742848417097e3b1c5c58fb58dd209443ac407994d227c47d9864b0cae2aa42a78be51746099432e8a2f14ce17dc1e3807910613ece1e388331f620e3e4ef888113ae243c4ec88f7070e0f1c5178a670bee36ac7d5838f00f13ec619a8aa09f5f14d42c74fad93be22047d5c38703420fda1c7c38f05b209a41e3835e80f3276447b839113be22044eb890f05b20f1c1c38b5507ea0d8418180791f53029c09988b911da0b2a7d3c53511c10e4616c83911de3033c1814b5593be22044eb890f13b223dc16c83c7070e0d841af830307ea029c09982951de127be07989ef16aa3e2a020c01b002e01027d1c30302aa0d827d0c74309961d1a7c3c6e10f021c1a7b4c9b5137e23d448788811ca12d561aa8b55144a2a7455b8b1b16a21524314882510422f94147872d168e1df47b483b696ab2d5458b8f5f8e4e2a9a728c2d9078e0e1c7d04b559ebe0d047af8629104a208414785491b6a0d547c38ec30c963944688861500b6020454a8b550e5a15fc546877d1bf53e1e2fb8e029ebf18a441283850a920b645598f5f13b23ba47a94f5f8c5215246da8a6917ca3d763258ec29ea723dc63783030fea032c2d9857a93df03cc4f78b1916a63d4c32b86a9164d3d4e67a8ab49c07277c44089d7121e276447b82d9078e0e1c7ae49ef86aa27bc54e827b163527be7018a7d140a2a9c53d8a431ebe192c32e865b0cae2c342a78be50c5a2e8c4f78f8716261e4c1e38fa31ea53e9615088929f470e1c16c89d913ae277c47b890f11023e86181836107ea0fdc0538153058e034c45288949f0f29f45028f5f0c96195c586854f17ca2e8c317862d1f0e276463c8f538fd6208c14383c710621e5c2ef8c3f0f9a3d4c2d34be5904a20845f286169f0f23dc50c4f5f85b217dc1e3838706823d7c4194f71814e3d6a7b5cb8b1045380e1aa8e0304f718a44128821051e15246da8e5104f61df43c880691ed3058c0b6861b0afe3bfe2858dfa9c0718a44128821051e0d5402b83b69b7b316c1b0427b8c522094410828f0a9236d4728827b02da01a45e5861b017238d213dc28f0a9218a46da857b0afe179c271844b00d2104470140f381e63bfc13d8acf153e2b347c38ac5158619443f58dbd0b663ce47b44dbd957e2b1456185371b7a2b1c7b58f411ee13dae5628ac30ca239cc7b5882e9ee327644a888e10ac21b3421187870e013da655c82df041235ea6dec651146627cc6de8ec305ce0b9429b89d913ae27744a8892510fa15842ff869f085210bc21684eb17323bf64a0851e9b7b194451989f31d8614dc4ec89d713ba2544470892510fa158436986d50da218042ff869f085e04bc2758efc84f709ec6de8f8e9ecb1c9c5564f058f4220c26deccdf01e5316e48989de93df1fac7b2427b85b23bfc079827b1446298c54d8ab71636) (ReplayFast.packedGroup 6 0x26404a8a930b8632027e5c6570cb619742fb902515c20f5c19b8b87070e3f2a812c2d90b863db44d98b8f078e3f3c811c03700720cc451b4fcf868a170c7b689b511ea3f3a810c77d0e0d407e11c875899031a9c6408f6c92af1774236427b872a203c136835e80f309ec03c8957159d102616f840886c70d7c1b182e7026540763928abc92af255c80d8ac31ab62b124abc9571c4a2a7a80dc9d72033311c62750178e4e2a7a7c6c4d30a61255e5628a9f0e4e2b2c1e38c4f138a311c6078c8915821cfe3f5854f0bbe2ae416f8c36893729b400b801b003225fa13dc07904f63e3455b8957156e0e4c44189c5121a0b647e88b3506c204ac097873f1636248c4e588f71b56344c18181d50e4e2d4480c8a9b14c6288c0698cdf1142229c5948b9910ee14f424d85fea02b16f4594473f8e7e2cfa775ceeb13893e3613d80791f1a2ab455583c7144d3e3613d8079202a0f1c80b8f8ca0331aa4773501791062714607883319be3b9a6e6cdcd13b1405613d8079078e289c3938b31144e220c4e28c0f1912337c58e50138a8e15f27f2c16b0249289e3288fe4912730f4419400f894e24ec02a8a27001d09ee4498ab704f6255e19b8ae484f709ec4498b1b0a922adc59f8079201e255a518c17d015a04ca4abc95716a20b641c98a30a01f23ec4e8888294630c0c5188b4701962c6c80785e72015403e807857ca02303ac69f500f888a402a806c1870caa2dea805c72916153c362f5857a92af2c6c16c83930e5a2d1c44189cb11ee31bc18187f5019616cc2e38f0d0af9224e2fb807912ae2ab41e38341150e293c16c83931106272c4e288f7121a303c1818361106220cc6318155014e1e940c08892a00f22d40994f5b91ee24424abc27b0bee01e41e38f5b154e401c4ab8fe4a01300644b649578666195c5548ee912ae2aca803cfe51f4628bc53382d90726197432d88831396271447b890d181e0c0c1b0835f1062029c7d24f5b86823d6a802c0a701a5400e00c89a49eb73d6c7d1c2d907263e8a612cc2513ed3d6e2fb82d90726220c4e589c511ee2434607830306c220cc053865d1eb5400645280d29f473a544e589c511ee24347d14fff9fca0b6432b8883161a311c2a787eb0bbe30da7fecf3d01a53fee3938b169ff317ac4044ff7814a15042c74ff58f322d227f9c51b0d493fc636b88e09fdf12cc2984fed8e4e2a4a7f5c4450e113fa622285789fcf07545c94fdb8a8202b42c74cb5887e15e213dc07904f62cfc55b873f8682220c4e58c6f11ee254416c83931f0a36ac5188b5103a62d1c66f8b290a6a390c7ed88e084f701e41e3827b1f1e1cfc65a8fe59fca20ca65ac66919be2c7a39fc73f0f4a3f94418473f955a17dc5278a87068232d20dec2d91396271447b88e1121a0d841af81bd0e7e091c02781d9026603341834cb5996a318c7f2c9d71fc7311c4414f399166221265ac393111622e444182d91396271447b890d1f5a0d8213dc5f705b20e4c44189cb138a23dc4868c0f06c20d7c418883319120a8432e865b04f632d42d98fe314ce28bc554888b0fd622e479c8fac9fc7272c2fb839306820a8447b82d91b56344c1818fad03aa157c45c88e111ba3f1e39f8246996b220c4e28c0f1066196c32e883107260b64486835f05420d844e7887d139623dc4a88c470bee25d478a8cb514ce28bc4458b7b117204cc06783070ac606c47ee4cb5868232d27d9c0cf060d32d64a88f151066197441882a1191223dc2fb82d91b560e446898fad03aa22dc45c8cb511ba153c3f585df048e30dc7d9427b8cb6197444189cb18de09ec5598fb99dd23e1213dc883139623dc2fb839304f6170c52d8a9316f622d47d6833715c13eb616c839106060334099427b9106272c47b895105b20e4c4ba827b068a296c5498b7b116a3c5409980cf060e158c0ea8fdc9e2b14ec066856284f7220c4e5895112ea273c43e89c5181e31bc47b82d907263e146d583911a260c0c52d8a9303aa033413d4c5d8cce317227dc4fb0b1933463338cd1193532d65238a7f04f530c63928aa484f73f64079c65b1f5901e61aa80f300f22b3c54f8a6d159a30c455f862904f620944108acb0e5a32d2618cacd153e3ee456583c718623c527dbc6d1159130c61aa8c311c4b0cec55c4c3194da27d47e18e45070a2b14618883313ba277c43e888107ea0b043c38e251d6e145c2988c3f0d3e16d45604c3194da27d47e18e450c96195c5608fc30a9e2f945d1828b103e18bc3f585df1f6e3c9c2d38511194a30c42364fc3904a208c3c98ba29f732b345628a9f0b860f1c3968a6d13ea2b1477487f51366303c418883319121e5c3258fc7104620847e18ba29ea71b54369886e9b23195c7d7407981e60d5416c8079167e2cf45088a89155a364458885490c5209ec4128be516760e1432583451d863d4c4ec4d91967e2ab45438a4f05b20f1c1c383411f1e3ee450c8dab166e074c66f8b1f0a6a3f8c41889d911c21b346c84fe39b223f863708fdf8f322ce27dcc341070e0f1c16c88f311ea2434607891b06c20d7c418883307ee060415084fd13df054c44888bb034901e607989ef00f23ee45a94fdd8a7214ec4374fdb8d9a108c3824fd991222254439842711093f560e3825c9f732ad41a08ab50bee3f545a783c719be2c9c64489d913ae277c48788811f56)))) (q (q (q (ReplayFast.packedGroup 6 0xe7485381d321460c02853c7030eea2d3436b90a591c24282851c8f72143272c40a509f86a23d0a84ec52f0929426e2078470a12f14bc36550938a7a238247ccae505ae0bdc3ef87db0666425c5a98351156e0824849839d060223cc5c7832907820f0c57c88f90e0a3ddc0f689c306f60e0c84cc163077d425e3ed8351156e425c3c388f8a12f2adc38088f8a12b05941c0509383a6076c3828b46a1231f7c1be838305020efa847c37d05020e0a14ec29d036a0912846cdaf07020ad474c508b865641f41e588908863132421850899512006400b89a8a10f1b5416d88e09723075c5c8508587461dbc40750838daa0b6c493507f807621c483f5081860630642b1507f89f2061c5bd507d86560a8c1964c538af615f40b88c52a0f701142494ec98fc63b2283cc4411ee141de00c801b007d41d63318c9aa0e700bc0198580a0e316b42878ca4a0df1b3c50a506d90ca41ae3c38820a0d3198459050678a6e1802832d06106bd418e2dc8faea0c306c413482469887074c621505f8db2238282ec9c5124617fa82dc91313a14166097812b01a5415e60d88e2a0ab1f743ff50538a6a2a9a827c5490c3e15ea44dc89b0cd5312e3c88c4aa097413c8255051805e00cc50286330b01413e04e80a1017a1b2a826c5470af5223e29b82d9019a04bc447504b813a02843645049807600dc2c8504780aa252a7c4c5170d953e064458b7b12e219ac29b88711c4b10ac2b0473f8bc2187c2a48fe880f33e045678a9f158a01e47c483c7208a194432b8ac31582313c6238e250e7d41161e3901b1065410e1cb8810a08325ec7278f7d110940fe2118e4280f33e0403c8acd10c23e2281ec2e706c140ce2e182df06563c4429d80a512a9408e2088fb189aa112a7c4cf891f0306f47d88ab70682403c7c04fff8dca07b43814f8197de0e4c55b888313a222041128f8096e7179c2228b730e093ec60de807916a621847d84fb98a6a34627c0cf81156d380e16c8e029f6714dc2b04fb1837a3e5a7d6c455206d3e8e0d186a09ef711147b8c5470b9e15e2701c6d7118d2d5605280f49153174c2bd41bd80f222a40de8aad10c22cf41a083c70726220c4e589d111ee22047bd8bee944f23dc18141bd85b22d541c981bd14ce28bc7018aa71106272c4e288f7121a303c1e38a2706c20d7c4198c63106206041508b7b116a3ec47d64e03837a2d5445483c7144e380c4198c890c962aa463b80eb136e2a82701c55b1f62380a4f1cc4711fd06f65aa839311520b647b883c7144e3e8c44189cb138a2744613890d181e22041b0883318c620c40c09023037a025c4f18a6e9f47289c58783411ffe2b520dec2d9138a24341af82a106c2272c47b8fb900f6222c5bd88df117206f429d8fdd026607547d94b7796ee0c0a7b8cb5507260b642ad90330ca219741e383411f46220c4e589c511ee24341818f7106c140ee2a385491dcd40ce2ad83c7144e40cc4195039888a15f281bc53f0b193f5e6238c369f73009c0148306995317446544d9d9106367434f4d138bd6201267ac1210246059c0d54b5596aa01e4454886115692d5645482d900f2344c4308a5f152e2c641e38387068233d4328865d0cb6195c5998b271fae153c3f585df07222b8c5aa8b87186e243c7d24e518a6a1632689c2d90ab639447dc8a5f143e2ccc32883c7070e0d0441989d913ae277c47b890f110236ac1818d1306be0d841fa81d5025604bc16380d31142235c5cc8f9b048d3946454855b0bee0f1c7dc9033152e297c2a4855b05b220cc6448c630c96197459387eb0ba231dc0758ae3066e0cac61b8fd7171e243c48c8e509f7322a443080789ed33da430a48a980f222a440588689f1f1114696c7750e0132067c28c49110522a67c78c8111523ee455983411a5940d64e1875c9a5b32044548fb91a5a2aca7dcc9d918de1c9c7dc8aa6915332044548ab3068234b2818cb490da22d0a454cc812062156c3938aab13be22044eb890f13b223dc16c8ee9078e0e1c697836106be0fd4181826f025604bc14a82cb01a622a44775031990240c42ad85f7156640ce1a08e02a06317dc2ad8ee91c0532066408f8ea05f1ba43f3502d82561802640cc811d853f2e49286069ed3065430d4c819f960b641aa8c8115662d3c1e38f689edb05842bf4f698ca22cc432b8b250c962b8419b85d31eda3da44794c819f9632048168727156940b62d986510c960b641aa872715563ba47b688f315422e3c1eb8b8720531c4c1944f6d8a9218a46da85790af6344430a80cb02c202e40a5841109aa0c0c045807d070a12fc5c58826990332047e54f69971e2eb2640c65119022aac1a28f6d20522b62640cc81156a0d147b689b315c62e3c1eb902699031524640864b0c52344430a81271ed1320604c80951902299a7b4cdb50cae3da45348ee915521fd42e989b5154215ec2bc890f1ca6038c26a838500d23f3e3c788269ed30b641a28f6d13662e3c7b4803700720cb451b4f69868a3db432d865d0ab63da27e5cfcb1f1d3e9616c830306c20d7c06681811f493f2e7e58ec30ca2292c5418aab161e2cc41e38fcea0571df4413502987ae26cc5c7902784123b92812c4170a1211b27fdc38706c13f2e76182d90cba196c32b8fcb14ce28bc5598aa71542170c77487f507ae2e1c7df89b3171e3c427e5cffb1f96) (ReplayFast.packedGroup 6 0x27c235fc7f518d20fda359c66708b216322accbdb140a00540098011134a16e44fc858305ae0cd417b802f005a00c489f83530d661f742ac86bf144a0f343fa89b3137e2e3c440832b065203ac101811d033e451c1fd46bf85ee27e408c805f00ba005400980110ce21afc1e083c3109e214c4b48859077e0df41bd814722911afe5ed8a050b7227e419a82f700be0174017802d002a004c00886bf10b21fd44d583bf136626fc1ce8b8f11020fdc8a19111833e047235fcbdb140a16e44fc82d7066a00bc0168015002600443fa89b3137e2e3c440832b01d604740cf83f7070a0e746af89aa8d670bdc2c1913f06a600540098011134a2f6c50285b90a6a27e42c182d7066a27ac4f2802f005a009400887f5136a26cc4df88f5171e331c44086bf0d66047407580ff228641f4196859102e60e141818301019a06bc85546b393f200540098011033e34c435989689a630cd41e18d308d67069c0cf8bdb140a14d44fc83350232017c02e8013002245141c283f707820f345128859222205341c186b310a2452615b808f0f62097a359c033005a192c359858d08a6123c22e8a00a223216431186711042185436088510a0e44428a2c1a7033e27e416b8335005a00c48a2832907f6080c8a3c2c1046145164fc811900ba00441e083cd06fa28940a688591abd1afe4fc833517b628142dc87f5137e22044d98b8f05ee017c02e802f005a0054009801113560efc1ce9143023a443c35f514393f2160c16b833502320054009801101d603fc0c8832b032e0f0c8a0c37d12d11afe4fc83350232017c02e8015002600440cf81a707ee0f041e183cd12d228941be837b029a19c4429884f056e1afc12f8ebd011d439600a801300221cac4cc8033005a43925edc015002600442ad85e520a226ac839861f12ce14f45ed8e28a27f00bc016801102420494837c18b01fd2f6e4fc82d70fc2335c4e588e117b641ba89ec42910e544ee4198c63113544e61df837ca26f31245b551358a0e023a7f9c6551fe544ce02e8033005e01842be90730a921912898c7db0ffd44be5bb880ea25b1c9c4b6512b8f3e22421efc3df065606144195129814e04c2893c7f519161642892c033005a14bc2ea8496a24700cc0178629224315242bf511f8ca220cc30083c1024e0df248ac877122944262dc87f4a0670f5c4f589e50b861fd44d98c0f171e3224884883118c640ca828c011002a004c4d785e520a144763c38708a237151c71451198806129288bcd7306f944563ee884aa22703c42c75111802a01843a484bea21f1f6c874510d9f0a2692885c8c7136543de00a8013002214dc29a90f69f570f147d5510987b63a42883c5370ac544162dc8d60a2070fec0ad83f4a203216442550ff899a35a287ed0fb07ee05646b050fb82ba35821eec7df0fca0f7287cc5dd0b5543de011868112cd43d61c989c6a1e708244b643dd8bb216aa152c3dd054a20c2878c2590eb143be0cf80eb005e00b4876c5b30239046600a8013002204644d287e321d143ae1e68328a1d32f6c38f8a148de3311c4068c17124e1bc42b050e7841227e2872c52f092d438e0cd819506fd438633d8bc2a1bf00bc01681a7032e046a85ed0bf217a06aa86ec0eb033e046a86dc7af0f5a023a0efcf7f1192077a86bc05d005e00b4092812101f606aa369c6d30daa2e6267ec351100504663f18bdb142a04643ef80150026004467e85db21ae201286cc723142933f608c87df002a004c00885df19fa201208cc1190fbe17c43ff88670231435e1a8872312d943562f687fea1a717c43ff430b824a04840c581aa823304640088013002a0c2c4d587df10c22002868c7770ead04660088013002a0c2c4d588610fbe0462185c30b00ba018440587e50c9238a42f38a0121a21c8450a50cf8e0a2852864cc190ac136d62178429172504663ff810b02324322185c0110026005418589ab14121f946da8a050a6a0b5486789cb11c241bc868c7e317b5433e00a80130022313c4b482eb219b335c4bf4f23918e2712185c30b144a282400a801300224334791897ea19b28443f28db5140a16d432b802f005a0bac1a790cd1b113c8e1858a25141228443f28db5140a27e416a86570a6a27940128cd91e463cc2866c9d913ba333443e8faf01d6046c865c19f0d410da6285861a8617215441287df00ba00441858369109e295485f90c9805e00b400a80130022431e08e811b0be633f61a88a5199fa25b2185c7df00ba29441858be6a18b064c1f250c388da16c285ec18d109d2f9e42a8803005e00b40088be7217a177c52a90c1823642fe0c781aaa17b327442782bd07ca065c0c6811aa177195c6c450b98ede0e7c40b50b78b9a413285ac7810efe01a2859c34f2163039418c50af80ca018c3ca50ad8832140c23850ab88be11845be509987660ed40344beb904620841d983b517d523e63fc87db153a289447c909906a22adc7a18b470e522c2c221878719d7208c410870302e233aa84fc3af0762427a854c32b214738443ec509f9c9201a42718820a1331f6c84f8b4721461d8438181d316a62b9416b82f70fbe0ccc1a88ab7138608241ce830111e62e3c19483c107862be41c1837b05164262853c1410c35428e8518b0b06a21ca455b50a38fd62ca447c909f168e111458d853516a62b9416b87db0666)) (q (ReplayFast.packedGroup 6 0x213c42990a910ae0efa854c11900be004c854837a98d7005400980110b2e177c4d28033223628142d989f9066a3efc16b87f5136a23d477889bf110226cc5c78c1702e6160c19590cf0651023e019911b140a165c63583e3011e2892867d0cf07324492635c03305ee27e408c805f00ba0df41c283bf18d60f3451287ed0d164392635c9f9066a0b5c00a80130022165c2ef89a50b661fd44df888113662e3c809832b033e433a2cbc103006603ec04489f900ba00bc01680150026004408e819f217e06340c4859718d6289442990d91a62435c4b450d9806603ec016802f023a063402e8103217e165c6358a25109e214c88d8a051422004400a8013031202244fc8335123a246c6378c4721ae27f444189ab10aa443286bc11900be004c1c190a98f4e097a809c9f9066a046400a801300220fdc6988385228131ae081803301f6446c5028a1100220054009805d005a00bc08e90bf0b2e16ac2a789670a66067c0b989f905ae0cd44f28025079a194466a89d913ae277c47b8c2711c224944408ef106560ca40dc85ff20ce34c420580ad1e3604c22cbc03301f6040c016802f023a06240c6819f2236281450889f9066a046400a801300221fb43f58a25134a0f342e190330fea25a44df837d110231aa2acc5d3202500ce00a8013002200cc88d89ae811f27e41e6810314220cd4047403393f200cc51283cd0206284419a808f0022004c00a89f9006628941e68103142201740d582d7066a00bc016811d01d60cac6138e1113b226fc41988310ca2259c2a7910d0206435c5128119002a004c00887eb06a225b43cc89a1197e4362047c58305ae27ac4f28015002600442d985df134a1fd47df89b3181e2e3c749883118c63c42019c10300ba06ac2ac85970022005400987ed13f20b5c19a81190fce1b3401985b30bbe174c4d28a050fea43dc88540338232040c02e81ab0ab2165c3f687e7006600bc2be808f14093ace1be8d4990aa0efa047c55921ee023a2cfc3c32151023e0088015002627e416b89ed1396335c04789aa8b2f00bc01685970b3e04724f6c6cd11c1023e08185590d12023c3f6805d0356215c86d8e2d109a27f41e0838714a115662ac911b0fda040c02e89ed00c243bc1c290e91a9228742ef8855193a213c4128bd11d6619026a4c39b0732446c5028103142227e416b83350b86352489a511b8ba6446a89ac583020628444fc82d7066a170c3fa89b5136626fc60b8b8f11020cac19483fb03423efc892c9eb13ca009407a88ad10e2109c106886ea1df15643f6810300ba06ac52883c121cb215c4274a51820627e416b8335005e00b400a80130022294419580eb023a16cc2ef89a50fea26fc44090ce94a3284400a8013002238444df8e21134a1fd42d985c314a1433e4fc833507ee0fd416b802f005a0054009801101d643bc08e85df134a35263fa89b3171e088c19445598fda040c02e81ab13f20bdc02f8015002600444d583bf21d215642d985df134a36e45b54559820628444fc82d7066a00bc01680150026004486b811d01d615644d2832b1c2226fc7c28a51a23626ba2acc39d13f20054009801106a225b466b832785ae0cd44e589d111ee309c44083011a920c9a081c05f00ba0bdc08183bf14a2289400880150026156401187ed0cee439486790e993f2046402f8015002600441e083c312d20dec8a48852a1cb1764017802d034e03ec08e50cf93f20cd40088013002a040c4d585590046433c07589b6a19f0e742ec802f005a04740cf83f720a336dc48d4a518022004c00a810313560e742ac80230bb227e416b833513d62794017802d079a454c19580eb023a067c1fb891d123223dc60783031062318c1ef80a51e21040e0818a250022005400985590046294432589f9079a176416b8335005e00b466a89d913be309c440832b065203ac08e819f04460fea528c865002200540098559004629443ed87eb219d29464fc8103144a0f348288011002a004c2ac80230bb20b5c19a8a5101d60cac70889bf0ffe26945ed912513312f6e2e287f494a3004400a80130ab2008c2ec802f005a047409085ab0b5e069c3f08bdb011e11a400a80130022294400a801300220d44867d0e913492f6e00880150026156401185d9006600c45ed89a521ca433a5edc08d002a2f6a86fc2590ebd2f6e61f846c90bb0af41f54103802200540098559004617643f6867710b2212c42782bd10ba2f6c08180fb226a1b225edc5d913da00bc016811d0b5e069c5e8485da1be436a2acc5590be22f6c42e8a24a1cf09641f083829c0b17c442ec85d1c0928561ce8031123a246c47b88e1188e0c043668b8503b61d843818a1497b7005400980110ab217c44fc82d7066a0f345ed89ab22a6439c1945153873a23fc8a8cc471021439e00a80130022160c89f835121ce25b28a7c39d079a0b5c19a89d913be3f0647b8c2711020c04194821f2295224e330889319ad2f6e4fc83cd002a004c00885590b0617c489f835112da2f6c502853505ae0cd40188209065223fc49386cd0d9e28547e08702a29b1e9441c514b873a0fd2634c11d01fe29540cb884e8ab300540098011134a15642f78c68a28f0f241078328a28b0b5c19a83cb01e20caa7f3c9eb13ca00940ec8fe69de30e6c7784c698e4a2802111c2c1040600b401882230462) (ReplayFast.packedGroup 6 0x4c0478969006629540c890d710a5017e3f4811900be01743fe8ea7109e01840ca9138864b0c9448288e505ee040c00880150026023c4b480b5026a1fa40198a09005e00b407f811d023616cc2f585f30ffa2814500884f0a6a192c68c432585ee040c00880150026023c4b480b5026a00bc0168325218d018608c805f00ba004c03080890d0e0654320838310421d2c12f4325816a1fa4008803314120bdc02f805d01fe29540cb91431a92213a09ac7e90232017c02e81ab031a062475990bc816b004400a8013011e25a44fc80331412040c508833505ee046402f805d005e00b44d285bd0fea26cc4de89bf171e21f444086a50b2e0f0405a89af026a04740cf81ab03121a8450a837c826b1a940088015002602d44d79073020628444d289f9006628242de83350fea26cc5c789bf1102165c1e082f700be017452a9143077e207442787dd1c5102d600880150026023c0818a11134a27e40198a090b7a0cd43fa89b3171e26fc44086a50b2e31ac05a80331412004400a8013020628444d289f90b7a0cd43fa89b3171e26fc44086a50b2e31ac4de887d005e00b407580ef064a047409a90ca8b2f27e408182d7066a0174017802d065603ac2cb811c98d727e416b8335005e00b41e48e8920fa0fec07591108d7f0e647b746a58066040c4fc8a09142200540098011134a16f419a87f513662e3c16b914713f20cd416b80331412040c5088015002600444d285bd0fea26d447a86a5140a3bc44d98b8f228a26fc44086bf06560ca40778c69041a14d42de87f51366331c4f589e5004a3f1432a90ab0b1931a61cc830117cf09bc1fa46bf8066040c35289f9066a0b5c5048a11002a004c00889a50b7a1fd4502853513662e3c8a28cc7011e27ac4f28025016a03bc19281350b1a42ac5088015002600444d285bd0fea26d429a86db124d04d61e085bd0fea26ec4c489b5182e27ac4f2864b0b1640346b489e5004a04d436d840510dd04d638e8797221e214a05ac9f9066a0b5c0198a09020628442de87f5136a23d4778853513662e3c8a289bf198e305c4f589e5004a0cb47d785910c9a403432a88b5026a02d46b4840116d902d606680b48d4b27e40198a090206284400a8013002226942de83350fea26cc5c79145198e0b5c2f48a0104460f2435f86a50a8203bc6e846a58b7a1fd44df8881137a21f44da88f513d627943528a51a01a2dec28d869e8d4b156c4f589e5114629447f98e550d4929460d183ed13fb034c18146a59146156c4f580150026009400889fd01a60c0c1ce8399135621c4891851d12ce193435249fd809e0e6c16583fc8d7f27e400880150026088c1e480331412040c50889a50b7a0cd43fa89b3171e45144de887d198e0bdc4f589e5005e00b410e83530d7e40345bd84591fe643742c946bf85ee08741a98011002a004c047896904460f042ad89f9006628240818a11134a16f419a87f5137a21f408c805f00ba00bc01688a313fa03ac35f811b035606241be8fa3142b0efc326912312cd27f60088015002627e40198a09020628444d285bd066a1fd44d98b8f05ae34fa35fc9f9006628240818a110b7a0cd43fa89b511ea004400a8013011e25a416b811900ba00bc01680eb01de046c06981ab03120c0c1c2837c844727e40198a090206284400a80130022269419a84550445165e0cf81ab031a062480944558b7a0e6c0d186be844700cc50489f905ae0cd40818a110b7a1fd44d98b8f065603bc1949145137a21f466389eb13ca005400980250022088c1ce83991356448c4b3853d0c9a3df42c688711112116422a8b7b041621ca111c033141227e416b8335020628442de87f513662e3c19489bf1102088a047c9f9066a0054009801107860e1c04789af0b2e16cc2f589a50fea26cc4df8b8f11023b94111c22307e9165e00880150026023c4d780331412040c50889b7134a16f42cb49b78066040c02e802f005a00443f4913310aa42f4634408f93f20f0c0198a090206284416b8335005e00b400a8013002214d42da808f227e165c50e835112da27f44d589b7142a03ac8888d3093fb00cc0478103142228242da85971ae228722cbc2f700be01741aa83b7070e27e41e1803314120cd4017802d0fea1afc4d9819f171e450c08e408f820628440198a090b6a01741aa838713f20b5c19a8015002600440478cf1143a1fa42f98a010b2e23fc60b8c4711ea3bc46d58303019a220c4d58be706a225b46b4842b084a3f9a2cbc0331412040c508808f19e228742f98a010fd227e41e1835505ae0cd402e801500260044772832b01de165c4d58be706a243ca2cbc5b50a6a0e1c4f589e5004a220c4e589c513a2254447b88e1121a220487e8d691b5606e41af842b084a09a45c9408f93f20f0c19a8015002600444da89b3188e23d45c78ee5011e165c44189aa8b2f1fa44fc8335070e36ac02e8355002a004c0088be706a208844b6408f93f20cd41c389b511ea36ac0198a09078626cc5c78ee5035e451416b8ef1137e22046638103142216d429a89eb13ca00540098025002226941fa826f1d123f1432a8bfa8067040c50889f9066a00540098011223628142cb85b30bbe26943fa89bf110200cc4fe83c3070e40cc6988a25033e2942019c9f90066022417b805f00ba023c0c98195031231ac1e68a250fda))) (q (q (ReplayFast.packedGroup 6 0x2042cd916f0dc61b946a589649aff364c5344d4b8fc21f6c2ee80f92185166e37d8a951a36360c6a580a1013e01fc0409047151a166c6bf516f951a411e37d8d2aa06f17fc39b882e9b071bec54a86e11a41352e37d8a951a96360c53c8d210b37028404d86e30df2124424b859b1d89360e37d8d229aa7411c28f4d519286147a6a5c0a1013e1f2c41f87d08df71bec53c85f31a951bee6a586fb0bbe2a0237dcd51151a1b846a986fb1a96028404f809b1b061f3c3fe82371b65360e6a88a8d08ba1b846a986fb0ec2355454c86cd00fe01f404087970f6e40dc24d8b851396261c38e87290406360a81bc7db17d9354e050809f00fe02043e587d110b61ed26a8cd4b1aa21bb46a580a10136016c8b6872114f2176c6a9841b0921360e81b8a689a971f844ad8d4b14fa15e489880a1013e01fc040885b1b062a3437086f91afd360e02d87e112b6352c53e8579082a1bb4898885b10c215ec050809f00fe016404080d912ca1ba46c14e67816a0fda6a5c0a10136016c2ad8e67151a45b424b8d4aa2db10542274e678dc22a4437191310fc21f6c050809f013601fc040886110b6219c54c8a9d0f6a1f2c54487990ec21be424b880d08da27146078d4f105e399c540516b8292186a8b4c21b0461459e20a844a9b0b35546c28a8ca2cb105480951638a7a3c2c15140c38b7a160c8b08333013a026c03f807d010214d44aa80cb023a03ac07f858f052e030c05f864b0c2e3cd28b0c09d013601f48afc125024602dc07f515d8b06456e050809b01021c948ab8a78a2b303942bd5157892a426c24b4ce9884633a28aac38d15a145261d682eb06f53ec65ba8fb0a287096c3ae513586360c5c0b69134a2830bac18b913f87520eac034513985da1b9418d83170e061c140b684e3226b0a3c03451338fbe0df41c18171050201a2892d067224723c44ee51118a8e444288dc6e50e0d44462e88578a21f155c2aa89aca21b13940b880689e97150c7a550f785d642c27a9c9250bfe419c41984f702fe029c0aa82a7111622545bd88b910e63d4c09882e5124d43ce87486391c8e31e4877c3af104543a64128821076231e286ecb8b076a209286dc57f0dfe0c7286cc52f0bc21b0286bcf7d0d3e1a8428d815b110d433e5388019002e006c4d650c78dc61b944d650bd9022272c4e88c6f11021fd434d83f6a16b20c4631810305362dea856c05d05c221ca854c055133e1dc21b4c54906d2344284fc2d7066a0ca284cc497215a124a813d02715d540de04f809b04612fae2009036802300445f5507d8022427a83bc011213141ce0089076989700446255033802242d27b5c0111ed533ae0088cea98a700446294be580222f927e1c0111f8501060088040915700444554ecf80223b3a76dc0111db5021600880849d9b00447664a2d802228b2041c011010500fe008803e810f00440434ec780223b1a021c011008539260088e488c1300443044e478022391a64fc011193d3a760088e9c9a1f00446874d078022341a63cc01118f12e8e0088ba297bf00445ef4069802201a25cec01117392e2e0088b8a974300445d0502182e205941bf501389c6112a807c661105d40362208ff38bd215e27f3c5e902393f162dd8d189edf135425e4eb39d62247272ac163029538a63198d7190ca20826a4c27f04b934fe396897299c71c7c4b94c6b86320c741a681fa9723195c34f4a2590b2208250ec42f08522e4250ac59109f2163a508c2d7135928260eb82db060928168078bee9403215c42649f98f721b1a4fac45d13e314f4326858c93d7114c35949e58cce326a352c53d0d4926de3cc8830920b145c38dc2c10f951ace28b84908d4b19842c745978f2e1d62277c5ed10110c961e888868547198441942978a7a19342c742238a6a164209ac6150a261d5a08cc7b10d0a214a081c17902f620ca05acc47123501861518060811f06dc0d7830080c30a5c1fa405f8dc2408202ec2e30a76249a018c6a709de147a017c761138d00b61d6831c802300444fa8119005e00c40168a1d00670d3c18d402d823200bc018801113ea0c6c393834b13e1009679e80d0802327e402f8a25079a0044012808f13be22042cb4025806628240818a1100be28944fc8013984e276466c4011806628240818a1100be289432b89f9079a0b5c19a89eb13ca00bc01680250b66004c0308cf1143a17ac2f98a05140214d400888ff120a309c60b88f511ca21f448e89d921fa3ebc3598f7d18d220dc07580f110e2046c5bd819f19c500464fc82d70206004c02f8a2500220f3419a805d005e00b419580eb0236067c0d58189011e277c4409012811f040c4fc80331412017c5128cd9142101864fc805f144a040c5088033141226cc00acc0f19b10046008818d005a00bc0cb80148023040c019805d005e00b400881ab01fe005608e811b0027004c0308a00802716cc0198a090206284402f8a250cae27e41e682d7066a005400980110be617a44d28a050fea14d44d98c0f171e331c41b83290e361632030c9f900be28941e68033020611cc39489f106a2088c2fa405f8066040c17b802f005a00540098011011e25a405a813500c2017c1f180ff218d018605a85eb136d017e19282f70206004400a8013011e25a405a8135005e00b4030811d00be046a030c325011202d43f48011002a) (ReplayFast.packedGroup 6 0xcc29a85b50ac6032c187834f06310c3e67f8a8d03de168c5448025013a026c03f807d01020c3c3f3915d1e6a373c14b46bf8b462a243f487eb153a29c466c8a808067009424787e7006614cc53e85a31512032c18885630b8239e453c448f869e0c5a19bc091066633fc546809f01360cdc54a83471afd0cde6998a6901770cec538409180fe01f4040849b230202444a880ba8123024405dc9cb1019024668d8a7d0b462a2447b80911502390c21180ba864f1c546a740bb810201fc03e849b19fe2a340128a71073a0b5c6e24091984e23dc0488a95010201fc03e849b1a36027404d8a710bbe0b5c6fe835114d20e7418180cb20220472048cd1b14fa168c544805b8b8633a202ccd1b14fa168c544807f00fa020402c8a950b86016c24d8a71067233a202dcd1b14fa168c54485c319fe2a3404f809b14e220344e58c6f0fea0ccc19f8d7e80b3346c02d801d003e02ec06082ef19fe2a34012809d0136016408d811d06a217cc0fc8bdc80b7016c2d18a8905d620344e28c0f0fbe2fb41a78d9710b6177c54e90bb1501016e040807f00fa126c5c289cb12a223dc68d805701d246146c7808100fe01f424d8a6905aa29f42d18a8900b6202c3248cff151a009404e809b14e20cdc8be839d170a1afc7788301060607540668091023a177c540903f0e0902464e7887d14e233fc54685a3151228a4050809b012201f44f480eb021603fc19383cd07920f2c1e18a9d14ea0bc44b283ff10de2e645bd88850a32462c34f85c114f210e4233848ea3171f942d18a8900fe01f4040864b0c9e37a479a84170c2945f602b80e9013a026c03e917ca30b020403f807d1a66126c1ce8b85139623dc1a882d5013e026c11b81d30602460619a8a70a2fb37f48be811a9a37460468d91851529462667f8a8d013e026c0f481c9046134ce67f8a8d013e026c6994c9b8cb6326a703c0e51bef0d2c18d4d1b9bee346c2f48e069a6707d469951878726203a8c2c5eb06a2365a8c0d18114d1460e1e6909ea30333fc54687270e522a545cf8a78a2ff0d44402517d8bbe03fa8bdc5bd052d24560e181fa874f24541d351798bd215ea826c25b0eb1030e2d18a890b66170c2de80c314fa2a04072904c9b0b039418e4c0d8a9e30326a6c01d01d134ae1e18d4c9a3b0d2c2f480e51d5d0a661fb83fd05320b2a67fccff1a5634746c28a9c99ff347454e8d2b10b6347454e86ed0142027c3e787a719fd45de2a9855112c945d616b832ca2e724942ff51719b4e20c28b7c6570a6a16348b0ce8b101937ce139827907f909c613882ca9b2316d46c84de193b233347d74d1d9a3a1c8c5344d1d94e2028404f809b00fe37cc3cb871f152a1f3c3e588610ec22a6468e8de0a2bb155c2aa8964a2b732348234d1d879a34744e58b84a08f194466a4df39a5629c41e6883114e20f3404f809b00fe276468e8de194da0d3411b823503ce086a68ecc27013e026c84f820306a208d22d1cd1d1be6168c53e8de11bee2a026f0c5a314fa17948ae4d97a2c220126c0c39d13a70b5c181497d8a7a198468c495b9066060e0c1858e90db0e8440845a38b4617bc53c895b1a45168e6c08a9d12b62a54050809d22ba1ae4361864b10da274c54c8d81153a256c54a809d0142457435c86c300fa01fc040897d1e6a14dc2d189d7188e335c3938de08b47192c8ae8a811b2e028404e809b024a048c06585a312aa29c42e28cd514f2276424789510846159a4adcd81153a274c54c855b014202744ad85f10d86192c823834f22b645863f59160a2b702742f889d31532156c6c08a9d12b60284361864b208e412e1a78804a08f01fc03e8081093637f41a88a7114d2453c66a4dfd813a026c02b8125024602dc0744d83867a0cba6c0c85f1a3b412c2f88d1d152935f637884329af315543f344fb89fa13ea62eccc7181e31725d7c557175d35be0f7831c9a9727644eb8951188e158464cc80d08463262690cc8f220d34563f687e699d32de43fa4cb7871a203a4e9c86513a5322e25d861493a7274c65b8a9493a7412c2f68a791aaa274a4bec0a1013a1b0c336915a804b00948b7441b883611b2480c41b08e11bee13983f4817b216441240258dc2009454c86fb152a028404f807f010235e46c040258df62a54050809b0102009435c85830186240453e916f0dc611c405e89cb12a235a421187251a2902f68b786e50dc6259401280bd12fa016c04086e11b8e313c53a49018df62a5468d80250d72160c0409047151a1b8c23880a101361114248459b82920e02061c97d0d7216f42dc8900804b009437d8a95018629f469086fb1bf9030e06180250b361bec54a87e10fb6322c37186e512ca02dc2d5915a991700942ad86fb152a016c546916d1add030e2cd809d014200943618a890fc215ec53e86fb152a170c3ed809b024a047419980eb01861fd44da8c4719162a042d3841b12ca1b943748d7d1519322e37d8a950fea26d460b8535224e33a46b440c38b36027405080250d862a2437d8a9501f22a040618c8b221100962cd87e100fe01f4040805b0b6645bc37086e30dca12fc4b286151e6a352c540802514fa03646c1857e804b14f437186e512ca028c3708a910df62a5404889e91b2e1fd44aa89b5182e311c4d38d691022203426890fb05fe1dac0124d838df62a542228d1a9a97)) (q (ReplayFast.packedGroup 6 0x343a683c0251a0d31e60128c78974700945d14bdf804a2f7a5e8c02517a101a60128068973b00945ce4b8b804a2e2a5d0c0251741479629a910b2211478e29c853b16d947863bb875aa3bf0094315862700d147763f2854b0a9a0c6c0f3803ea3b703940b4816b21621f942bd4dd18b7e37428e4c0e52391476637186e51349475e146831ca007009400d90029c37009434286871c3547563f084e309ca15fa8e9c02503ea315438284e3226947461048adaa39f1b9410b51cd8fb61f748cc51cb90ce30fa89fc025227d4726858831b238f0a2c8e2c171077902d605a8cb6a3871a7c7d18d52a38300945c58758a37f17742d349f98f6e27e2804c025003640228dec02520ee1e1c72b51bb8a1a153c30e8c0d0c2a46e60b28c669d43066c75051b7804a18c431a8068a36b23e444451b3879a20da8d8c75d0eae0adc12e51af8e4e2a8a8d6c0250032005c00d8968a33f1d5c8cf875aa3571f6c4238756a3531f6c42651a78786469619e8dd4a347228c45651a1804a1e9c766875b109a467e37482b504b9437601290dd104146760b78318a33700943c38e5719d5466601284451fd21c043828a4909ca0a3403451978a12105c25e5195804212dc12f5193804a12cc03486250276185a8c8c2f305e225fa633c19118cd463e36287c10d8546363958abca31705041c0518984a61d628c2c4690b4d2a6654c8122a3031c7c563517d91f20ca41958927014a06e45cc51298c0a17fc0c09128a2ef19ec8b4c7ad109503f607e8082a2cb065c064515d834e1b228a1c657136216d429a89d913ae27744a88ccd188e21f46b48d610b1a20344088b91085e0574230876f1aa542b613382caa15714047c6507393ae2e1a81fc0f701053f5603c8aba9eaf203461e8cd49e8302cc0984f138a6a14dc560868115853bae6ed8c3d196d3b2e1eb8dfd924e275c41c4da19b42345a6efcdc9159d373e06885669b931e645644d939dd632da6b3cf411575355626b84be9a9316d46b34d45866a3512699c5351a4b3c8c4064d1b95e2076c5514cff832e0f92674c61d0c2a05940a54c8380c61922633c0bf029529b6012884f14da212a602c025002e41ca5cfc483090e139a54ec3bb0c3a18540b284e10c912a660d58167008a048254ac16d077d2a4629a85b51b0e1f64230845f1c223752546c6890f62212a403cab5100e2c22544c5ed09192a063908b0894fb009400c801b002e26aa53cc723156929d6249849509b6113a538c2af046929b60cb8bd094d3108c2494a298e462aa250ec2bb0083009402049658fa63c4a0dec2f70379190e012816100d118fe31f80650c8523e63ea90ac8df300a450e45a3807642aa0dec82b037910c62898eca81d31ba48a140bb880610c2050c7e911f1027e3718f56813b0acc7ea409b8df24592040c1c31a9101fe06c80c880fb009464140418032010202bcb1916a636445934033804207e2012c08100fe01f405d849b14da29e42d18a8914e20cd40198a95004a16cc3fa89b5182e346c53e85dd19d22a02012c03319fe2a345368a79180a028404d8497145229c4040807f00fa02ec24d8335152a168c5448a7d0b861fd44da88f50872125416b809f013a015c84d8025023a032c0748305003a074c8b44025804a03e42d085a512ca46243f34a2981760d4c6fe403380662a6467f8d55151900ce040807f00fa02ec24d8cff151a0094019839d0ec21c0c0e98a71192e348a35fc9cb10211ae61a1859d8b8616666928cd6866f108c38440c38caa163205dc0bb152a030c19b8a69067e29c219bc0c3066633fc546809f0136364a05dcd3314d202ec061430f87ae3b92061c0c3061e27646378dc9018629c46998a69061e2764613895119fe2a340128a2919fe2a345368a79173e29f410483371b9e216c54e85610fae43aa187d03f150229b453c80250142026c1878497092216742cc84671bbd0c3e53886bf152a40fc54080c314da29e467f8a8d004a108c222843914fa319c3fa89b51366305c5c78a750fda2a7469b8a91061e315435c8a6894eb030c01287e70a66158235cd15d153240fc35c8a8114e21fb44138a9d075a0f341048ee514e9457681f8a8114e21afc54a80c319fe2a345368a79004a00cc3fa8761136a26cc60b8b8f18aa1c043818a690846111421c81ef14fa319c8bb87e70ac21fb43eb8a9d041243aa81fc6bf152a168c54480c31a3629f43fa89b5182e33a681f8ce88d7f29b453c834f0d7e39e2061ca6d14f233fc54685a31512030c54a8b9f14fa16d4540834f129d28a62118a289b672edc7214d99873a348e19a8d9894db348c53689d69a471c9454a83371b9e216c54e809f01421f2c3cb8831079a29c2536c725152a348c54c8c4719ae29b46998db2a0230f34104909e9a4733fc5468d551a453ac617887e69a7b068469e4c85990a2e426e7c0a1013e1f426e2c7ed0a8e1f9a6cbc30106120b740694d8f8ed2221a6bfc9c306f533a667f8a8d004a28a619b8700861f33fc54687610efa0c3a4f4c5931802322219bccff151a1d843c3830f80662a62048c5c31d6101662ee84968067346c53e85a315120cdc40689cb18de00cc7c28a94806733fc54680911a36016440689cb12a2271460786bf006607bc012830f150245dc3f3430f8122346c2d18a8914fa016440689cb12a233344e28c0f0d7e) (ReplayFast.packedGroup 6 0x4c5658b8af516922c9456585351ad21b5c16c9056a62705bc0b8831ca6230af4425530f8a26006a986d05b06bd4c2e0648082a613313c5785307967a16f459352ffa5fe1872982c08b032637ec30e5303a0ee37fa980c2df23c94bfe0b2819302954bf689f831c9d7b155c75e8016a5f70af4771919e984330844db52f9975e4b5e96b8614a5ef005c285916b8aae45aa97ac725161535de1778d76a4ab0b6492a52f38bbe169a978c5bf0b722bea975d2eb16354bbe26a841108914bb657a8acb05b20d82975cb0b0b6e2ca2974cae725cf1ca45514ffb85b23fea972c6d71e1626da971cb1b15f22d345948acf16a20b64970c34325bf1b5c8f252dd80f22be2604cc0913f54b6e04683e4a5b31e6441c52d79bf6104404352d58f322d2a969c34b06314b462e08b1ea59f0d0c19a8ae0a59b0cf456a52cb8d0a1854964c5550aae021a955c0b925554b1e48987d8a58b2d1c3908b0aa5872c142e28b14a5830e745634f439e862d1a95fc1eb05214af61ce89c6a5771c9458452b98336064c68852b784aa074295ac3e107c60062959cb1325631c8c55352af857a0ad43ac52ad8336064c30c52ab82c2052a954c06304c14a9e03c8af6a54b2d8c5838b250b762cea657c2d9195d4a8e10c81d0a5431b5c58a51d1a3a22ab294fc54f1bd14a76575853515d14a6e42f86c0a5330d3418b529794f22d1294acb53164e195c59e528da51a2c827a8c6cf1ea14a4e59f8b1b0b6a2ca2948cb29167e390c58d528f964a195c59d4b5996b22d0a80acb3f202a2d42946c657166d4a2e1a58316a5130ec403452858912136c224517da3de3fa2876c0650036005c01e816b02ca05bc8769285136a311c8be8c4f226625a2942cc050fea0ccc08d517d82d605bc876917d07c943b600d8017007a3014876517d8036005c867816f02e24a143fa89b5188e305c0b2806302a2019401a895f122e1f7c89983810782097c944924b0fda008c945862b0c4a26bc8448e430fea26d460b91050a6a26cc5c78c471022203466b839f09a2222444288a522fa002c068528b897a35ac8d5528980c61f7c0b881650702097c0329133078226cc60789b5188e006c3ed880d106220cc3b087970c961d5c25e882b00ca1f740a0861707d644ca943cb6d06514a163ef833306720c644bf528389ca1d5a940c06909663b3293fc2eb0eb21de474e918ba27e462a93ec19703220e0a93dc2b907d5322e0c880bf01fd0f562aa8c8a87a70f4c1ea8b7aa4f31f842d685ab0a1e106a925c019249549de1d9878f104500b6175802ca4eb15241b48dfb0c3548be917831ca4e715fc2bc80cb0b66308c18152718c5215247e188210efa312c0b1816d06d2186c6fd857ea4df1ea43d58c049f631f6c7668e9d1f6149b66b485610a6e2c72620c52f188149ae29e864d0b7a1632934c2e7118d499e3f1831aa4cb07a45ee5263a3de49862e99158a4bf174c92c80e50af61384724907724bb07c418f525b924626ca92cc0e50ab13cfe0958f3ea4af215c90c52558726461c929d05b06c14946442924f916604c2500c7af140146162e79184a49b011c08e524b802e006c4d152498a26066c15e8018a48f1f3c3e3828905a5491630487caa48712ec8d852418036005c00c8022a47f1ec4429523d80d2111c2bc523b988e203291cc5e5236e15ea91bc1ef063548d66248c4ea467011c2fa8120a32719cc8c952318f560b3c3e54c87990e1a8a917c2ef05da268a916c5351b0d44ae3ad8757039e097240fc7a1225516be40f85aea457038418c5229875a328c2d7c31901c231e22d4c5a90b5d444670e911102da138c034522781c601a2911d2230c2d48962a48d11244718540a084b300d1484e1e68717242548864e58cd6a43f309c47086d91ba948763f585d11bb93a6e1d78e9a817b18cc05e521b90b23a5a90ccd0f240e485290bc5e71a85485641188210c7641da909c831242336dc4eb520d85020982905c7e10a961534222802303d21c1282ac3c70a8e152482a8b27071a482c906854723de2c943ee8bf2a41f407c1af520d90563b9c6d38832a417151c8f785eb164948264128821240f1e3483b50558a8e47bc59288610bd6151c8f790551649409e56b9027155148160f78706a40707bc3815201855e1f228ffc257003147ee3ee8a009da3067c68e456d8ada0ecc1da8ed08adb1f9418e91fb0ada312c41351fd8702064c0a651fb8fca039c18e51f9876247de1d78068a3eb209441083b1189547ce24e88869da31f840348c4b1da147c61d78e48a1e7215c8744d4190ca43ca5eac6d11a821d8c5ea51ef8a8e15342a580230fc21c94393871f15fa2aa45908c7583d231d237dc2790df52f9e13a8be6840b0cec170820521d547b64878e52a3d705340348193075e093c1bd51e98f521eac00b51e781b245e2886c71f0e4e2aba012c025221944ce0129132a26b009489a5141804a4502879c02521e543a601290e8a273009489c4011804a004283ec02520f941de0129076989700946255033804a40ca7b5c0251ed533ae0128cea98a700946294be5804a2f927e1c0251f8522ae01288aa9d9f00947674edb804a3b6a766c0251d9900660128018802f009400b401b804a006a770c0251dc139260128e488c1300943044e47804a391a64fc025193d3a760128e9c9bd700946f54d0f804a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x524e0a0861ca3170bac8c58068a9230ea4168825303e20a42a47cfa30d3e21c4276948992865222a46c54f02920bcca158c4d07061a0c12c80169db71ba41788edaa9170bcca154325879e0c92a44cb7b0a3e06843515225a3be489295fc251257d50c637384bb2861521e3968aa2a90b0bac89f9476a9071de4259852b0882189c2735481812a025c1fd547f802e4022944d4771d364a22a3ed077104d51ee8218f4ca8f34de453d85c3150d51de1be837b028251c2a3ac51f0d4d275637389d4a8e7196c32e8b7b10da21c2a38c25300d151be4da8c4710d951b65d19222922b09fc48a432590da0c9287dd0fb102151ae27a91189053219441454698a5e1754360546785ae249aa32c29d0e8d518e30f90d8a8c3311c68b545f95ce1714574545d8f322bcaa2dd45b03ee2e8c815545b85161df437081ef20ee12cc8d854599bb62ba2a2bc08b0ce63832a2ac99313b5514e3c386231ae1514630e816520652dbe2f48b6ea89f038418f4b6f8a922dbaa26c1650c39512e55e833915a5379e8878de71359512648889d906be20c42cbc2390b2d511e1c982d906bd4f869f08b50a88b477c688500387c60f8400b9002a88712fc8b5544182820efa745ce8b19ad50fe16b943d957a1ca454f500387c20f8c8015417a82e4b2a801d0030e4e40228b4c68522d150ee1d78ba2a8730bc41c182bf028e00622cdc2f30b3550de65181f7174550d689f837ca8673234418541585d60524a0a8baea863119c210542f816e15f2a16c5550c2e18540a084af00d150ae0a48baf211e0df430e91df263a05c426b864897072e0c0435429802e400aa13c7e5070543c63d590f0a84b4abc743531d8c424c72861c01b180a430aa11c4b90f521d5aa10c3a31021507e072857ea83b0bac2a4801d02922ebc06f94150c4e07dc97e541ba11e477aa0cc28b23bd505e25a8086a7cf12d400d4c8380ce320a9eed3e70b864f72a0ac61d09ae44fca09cdaf07020ad412f541185160efa896d12d1349503e37186e5007d50362aa801b028e1872a05c7af10a150261ce8acaa80f1fac2d85405878e3f429bfc04726fd500e5a893a715e95006553820915a94ffe66b8ac8a7c74bf4175827f27c54ff63d38b74a7f72c142e38b38a7f3010c01f85a8a7ef0a043ae53f595ce2a9471d8ad2a7e72cf48228aee978f0ebc5e353f185e2093c1c153ef9ec22bdc5848b27167a2b8c58c845d0cae0b7c91653ed8bd645629f5c67f0d06006a9f4c2eb0fcd4f5634293d100354d36417879927a9395672a934ca7cf2bec2e38b10a5d7303c663939f16162ca47e992eb1a314f961e18af0a73f4e7c41751f7904e10ec8fb53dba7b62c129f1d13f06f54f861e68ae0a7bf335456e53dd8b8a2c029edcb1516464b0c7dc4b65867a2d929ecc2d100d14f5e28285130f994f5666a8adea7a715547b4813526de006a9e8c7e910b638b29e7c3790eb94f363ae83790fcd39be1788e6ea79705b4064437186e21d729ddc2f127754f263cc8ab0a78f185430b84d5028201a29e2c3cd15bd4f0e0a38382a783093c0e8500ba0162ada99cd33915694efe69b8ad2a77b4df456b53bb84b60e0a9dcc44725f94ede0a386730c314ade95b8018a53719c494d53b58f4e4a029d9caf127631c8c5514a61811a29829d7cd1f06614eb62a4935124ea37ec968c08b2555278e4f18c4e9ec33d8457e92d116194eae60b8d68a7532a9c71d8ad49b9b2cec5838b51254a2c949478dcd1911161e29a85870ac14e9e6278c3d1bb538ee1048e3aa74b20441c68cd715754e8e1c6839d15754e862f29158a73f20cc3cc933aa73b16ac287846ca73702fc01f4fd19fa22be2616c54f18594e663ee8f68a51f4a3c5a84fd39fa62c6a990cddb26422bba9cbc3cd21794e56071857aa727038c91c4135897204d29c8caef0cae2baa9c7c343159d4e368d68ec324954e2e30b861b0d0a37ea9c4c36506be05fc099538791062baa9c2c017027e4e0e9b48068a7031c945694c07980e27ca9bfc3530235409e5758ad70786409a9becd1915a54dee5868b111f8a2bea9bccf3b150d4dde6138910a6eb0f0c56a537385be2b8205bc0b7007d4dc641d80c4a6df1d5c15b875ca6db2b7456383390605338e00b801919c54dae0d58fe6a6d31ecc1268758a6cf051404153658e3e2d129b1c85326be18529b0c1f1062d4d7e2868dfaa6bb0a0418e535b879a2b429accc5b06bd4d5e1c98364a6ab1ba48ff8758a6a70bb40f592a2a69f04ec0a2934f00d14d4630a93450c354d3e7da8082a69b4aac18e534b964e34645844d679c3e359a9a4cb2316724cec644534787ae2b529a2c19525554d0e19e92cf157141be57385c715dd28ae0928a2b20de04829a0c3c715e14cfe811844b09c2185299ec3c715ed4cee1e38af2a673076c56653378c52340299ac01702954cce30f8d00a6634c244088d171c814cbe15a82af05214c3e20a84110aaa1d749578b7506ee18740cd930ea65b2b7419c8ac6a657094c3ae530583364c12994c2f305e23b1a985c7e30dd24c2a5e8c681253e2f446e9529f8d024a7a97ec2eb25f94c9e1bb861ca64b065c602532380424bfc218819b00354c866a78aeaa61b0e349868882a63f2bd44418acaa5ff155400f84bb25fd4c763128068a6372c6429a8b26a6331f7c17682ef1d8d4c5e58a89b71635) (ReplayFast.packedGroup 6 0x566cada93ef13f629cc5758af92b462bda9f7d5af2b32320c40287dd153a569403c93ef008a125c24985250f8a11c411b802103fd4fbe7b093eeab4b1f7c3ee87db19064714a7f831702de192427284d709ba46e430e92ab011602240c4808102461d743da87cb04560b4aacecac12b4a2b32acdc5f32b3a566a68dc3332b6e2bdc9d2839d139623dc1a88d671a360c02adbc35100f156d6ad38ae8ab6726c45845599ab32337cad655b1ab062bc2ad6d5ad2b5f0d441a78078ab3b16cc2f993eeab33202440085b30fd65664ace95ad93f629cc5758ae915f22bdc5788ad12b422bbaaced5ad167a2cdcace8b10ab5b3a0c9f7559f96a62d1c5728fd32b3d56ae4fb8a6f15ae450c85d53efab4e55bc16f93ef168e3f4cad4cb0b0d9e10b482b53efaaee2d1436793eeaaef55dc3909578ab4f2c6458d8b0d2b4b195c822559d963e2b6ca7886cf0a6a5672accc5f32b31568e5788ad12b43450c66c559f989e1b3cacec2df1e455666acc959b95f255d6aba8af0ab33558c67c9579168d55be5728ad315ae55bc56e559589ca5652acbce9d0c92565626e87d0ab2720242f98e30ab2355cc58040c5818a563e00f85572aa61872ac6cfc32ab641da82bd0570ac1562e59b8723155935ee19d8d7aab13218493b8ba32411481e9038824ab0f075c5f851ed824e47b2ac2c01712e5560e3908ae6a5e71fac2a78615204a4bcaa03d025280d56060418087010a3572abfc5490c3e178c2bc557d850a0a1c18e4d6580ca019c259862123263592a8ac0172a2928ae072834f0bd628aaabdc72f155155e69469044aaef52a48224cd388ba334aabacaeb15d22b9cab78aeeaae71ca45565053a0a62aa2ab6c54f2ada16aaab8d3490f324c82ab7c65713614d1e9a38ae8aadb169c81291b8aad714248dc4c95992a2ca2ab4cb050f322c2aab3cf4f168d559658a87991635558e58495618e522ad2aafcafb0e522a9aaaec5490c522f92aadc7910c5a2082aaccbc3285146ee8dd8850a37318548dc861ca9df033ca77555792220d82929c2df071a32dc1e192529f4f3e9c59255558f2607b4383550d95621b5c5538aa92a1a2a7aaa9c50d097d554656f8e3b1561553e01086e31bfd553619e8adea5b7022c96d554b8116007c25a814b0c39552681586170516551e0b18068aa8b3ce45184bf187ea0fdc14a817517e1550e3678ac6aa830f0c8675451883616c29c2c72515cd46ee30f95249d771ec475d5193a63a464c30a4e0b8a2246ea05fc0bf1c16187426b8616a4870f5464184bb07aa51449215355a6aa4e140424f878c56477c8198f8704fe1d62a9fc4b91391469e16f91a6877b2e7414083bcaa7b06340cb8122a50712cc941553b95ee2c645938ae30a6a0b7c46355398fda4612a9bc06509ca3592a9ac3e30106522e2ab948aaa671e2c30481412889468637094229fdf1e9c3ba91a11fde1f1aa98c6170d8e4cd60c4815f266954be0fb91df283d54b62558068aa57135c30e552995d250047728ad4aa4f1e9c3ba9522aa4b344489081932555548e37092af0eb20204383544d89725474a268b88a9b312e4a6c55018eee5402a90c2b523c2182c796551f90ae1e9c3bb95011095547674e9422aa3738ec5704e638fda398aa8cc38d188e243c65b835f0ec2407a8dac45f2369545e58c85b9164d545600c801b12e5543ea878b02a8371834a0d5513803e12faa88cbaf19065052a87cb131f722c82a86c5352989542e5758ae7253a3462a84c08b011a1eb41f288509abb4cd400d8d5caa0f2abc71d8adca1db0064876550587c23b6c0425009936a311c65b89b5188e2e1455d4d3f802e34fc80455038a92185c955857ea357005c00d94f89fdf3fbc3428530a343019403391a09fdf1e9c42588510fb646aca118feeaa0354045d18d56a7a71b9c25d93d298db1f840a48c6d0b35540603187a70fb647041408d58a9ff1f7c18c53b58d02374a8d0d3b5234201a24eac55513a953f65938c4f15d553ee71d8aa6a9f326aca7bcc4f12d153d61f192b50036005c4d75499a9322c22a79c0f9007d46863ed84b3234153c66278aeea2f3038c8bc54ef819a1be2a76c177034953ae9a89120924324844db54e9971618bca73cba11049539615981c70435538e0a48086a2f315248bc54e1896647e2a6fc0e3209d51261e3838705b25122a6ec5ef069603840d48eaea9b707c403454d993924892a6bc3391a75535612d81d0a633059c0b483189ccb1f7c7329318a9a737ac41054d18156034aa67c53b01a153362f49158a4d33dfc9348b98a92f1de4a4b5475910a21c44488943034251d29e0c2f12781532e74e949ea9930bc41c054c7856a0df2a62c2d9118d359630a8d650c31530e0658d60a983092c1bd54bf91fe0ca2a5ec6291a1e3cb44108c791bd6058c93a9120a97714d456a508980364222a5cce9d0f563b8aa5bc8d7053952d614e8d38a96745ac4d754b1875e094c99587e3070152be0938ffaa95b0e1c1a183f4a9572bbc16c8ac4a9532bf432b8b00a94f026404a86a6a9433b0c55d547ba94251eaa52c76d101952463bd9490a9470ea40f882eb062d52863b78395101d527e3749423293e0062921c0210dce490aa4fc7ab26a952760f282510521526e37384bb139152666278ae6a92f12cc0745495896650ae0b78068a2cb0bcca159165002d)) (q (ReplayFast.packedGroup 6 0x216c9f795d1013a153c3f585ab01d60d4496e8fd500f2241c56855d595c638ec55a55d395b638ec55655d199860272ae7ca1d0469573626c87009a8f15046a3513983de44e2ae5c7190661570eae19034900f17c4aa7409d813a201cae4c8672aa1571e0fa834d2b8b44e4ad7c23704660b3c10d55718e522a827dec3c7071a24744e589d907ea32dc41882c10ec23ef2aa8c5f1199d53e60e98d22900f0274a7c8806a06b1b843ba87010e064bbc81a54f99baa53e2aa7c351101153e670187db0fba434c7408c8b10ce17c44048351008e04740d481a70c12052c380801f25de341430a50d38fba1f6c30b861d263a4bbc799c78b0e01380e43390d29bab219c2f6852f0ffe1b2436087db03524c74186cbdf0c120a143e8409d900e027457b8b19167a2c9c2da85351c060c345a99295267a3b0c66989d91612309c666858d08be11845718a9714be287c16f8e3b1baa2ad419981f51d06011473c82370f863302186c807013a380c5e787af0f5a0c3453e4e03813a2c645938b3d14be287c57b88070dda2b3416c8e0316a64a547994e03813a201c3f48af7159a0e1c6708bcf1a86216c5a587af0f5a3c7c40086d714fa54ec199819311e636ac71781d30fc215542f98bdc813b380caa8809d1ec2201ca7c954f15de2bac57c86572ae23004a85554f900e027470195511ec2407caa754f98dc21dd4380870325de07dc0f791b0a03f53e480f8c4f15ae272cad78c270eea38ec62a8aa8a9f31f8c37086e30dca56bc40894f9069e0e1406b8318a03f313c4e595af12a21dd45db8d689c070274aa8901f1c06201a80fcf6115de2bac57c93a50cae272c666950a9c073d84ada93a5138a303c70186cd0dc255c47e994c5159d380e9d289c5181e380c5608b2905b20f1c9d39571261a1e5c3ba901e9c074e944e28c0f1396254429a8d6908461c043ba9571169a380c56755b5ab6a2c42ae1c6e10eea1c0438192ef03e607a48d85551ab7e5542ae0c1f51bed56fe3f4885b17d955466b39551253a2aec67095bd95e6335caddc6d71e45554604e8807071a359c3f48ce1179e216c3d787ad1e3e20041f28351032638bc3f085330aae15547b9808317ba07b416987d10ec220544e58c2711c21b5caa855b983de2f72adbd2ef27534dbc040875c9a07216c713409d900e11cc8ce809d2752340c5778af926ef2bac32b85b5253a29cc4fd8d8913b2275c4ee8951199a311c43e8e430b1a20445c884cd08c20e7c8e14d03900e467404e93a90be60d3c40287db0fba1f7c8e98d03024e56dc59f8adb155a0e3472993771c7556de1c68c4f13962714ad78951121a1dd438084231c864a447298ad69a07340c30b55af938a55ec60782df2ae22b929d4cae916222c3458d83c71912276461385f3069e20143ed87df23a64ea204ed19d013a56b65778aeb15f2569e9d28657138a490e6078d88813b467440380790be60d440228e83100a1f6c3ee95a70eea490c8d0870308e207cc24a87bd0f8a1d6404e8e5eab4f359c9d2957b9396271460795711fa63fc45a6554fab4e2c42999c34f1cf1260e4c193a4838b1f9c0e28702a5530d4473c519d8be6350a186c85b1e3e1fa44008bcf0f5a1ebc6708d6304320c343f087e50aae155404181ef17be4aa40e8430d83264c1430b861d09ae12fc37187e7061a1c12717c6170c3a135c25f958f2a9d2ffe43385ed2666202253cc4530a2e1232403c80710ce29e43f585d70ffd29e64038bff14f217c41a893331c5d29e64038bff233a29e41a893332af62bf253cc6cf14f214d41a783511ace249c47f9333280f1c849fa533390ce14bc62086c1022e125c24a840f26654fce3e887cf0ef61ed28cec5f1100d2ffe403886717fd340e30e8c8309ae47148ce864894f32c4c1a892b0900f29e442d8f1f0fd245a45e787af1a86346c6708f511a062bdc58c8b45164e2b8c29a82df0fb238443908e3b100d340e53c885b0fd220041a78d02a1870b7c8518e3a9a0729e442d8f1f0fd245a45e787af1a86346c3cb8ce11ea2340c9984d1b8fd2153c2ed90c30326065ca03861c9a07272c6b383e51a0623840c984990a661872681c9cb139a23844c98d030a6a2c845ec8b229a072c4c5ec8b1494f3340c68d8b4514f24fbe1a892a694f30d3453c4d1ba7de340c1a78d1b06a24b7268dd3a51396309c2a787eb0666177c2d580eb1a362aec2048ab8a7df56b468152c791c24882681d3f31a064b1a513ca272441340e3f58583166e20143908d02a58f4fbc9f98aef167e2cf459b86cf071a2c4458f8535258e56bc40252c78fba185c56d812705be4b1c72955afa7e62cdc2f995a58e422c02ad1c5351e4b3b0c79289d6a7e7330c9f94a8195022d12abac28b00d14fce9f98af716322d145a98b27252a1b3c29a8ec313b2238416f8ae2a7e74fbcaba93f3100955e64a2851eaaeb56d43ee8617024e55d4acf8af8aaeb55d44fd8a732b462baaabad5792b560e34627905b1ca54fce2f992c52aee55d29f7c5f727de2cf45278a87166e2c445778b3f27e653c4367838d078e4e9c27e89cb138a1e9448695a505be2b6aad2c36111c2060429a889aa7df4fbc3f595a5100a56bc57895b71a362aeaadbc34d276156be9f787eb2b4a2014adb93ef0fd6412cad2c5df27dd566e390956897770b543eb8bbb063156662d1858ca7df) (ReplayFast.packedGroup 6 0x1d5ca91852f25dd577604e8af5169e0b645928b170a6a320646386f9938a313a1e2c3c51ff5031e04e86f90dae2d243678af505ee3204aee880b018d579606785628df302745928b170a6a2bd4970809d05ee1be45a755dd969e56dc5a146f98bee027457a8f1b16ae2c5ca8f86f8a91f00eca474f538a6e3d4a8e1c02723854dae022936a829f00740a754b18f0a52c2985c6e7261556663bb8d56a4bf0d2c92f52718a6e1812888c02522212a363f68a8c915749c4455555590ca49dc7239208a50f0cac07880ef250d523e79d948e9ea7009c7a94fa589fa3e9234ec0950d39470e79d91c2a1af3cec86b552f8036338a9a9c5492a5d45960a49164a61b1f6c9a950b5812e42d24b2c03b12c9334e2dd8cd2a3d70b64986414fa3d6053a668c46119a1552631195dc83bf00a40ef541385d6504a914c2eb24514236175908c9f0f1b847c3544d8d0a5132a82c8572a112e0e9648b82a7c7019c9f153ad8aee4eb2991c6e726454c2e3f0930aa56f0bc495b520b8a8e482a92fc54724bd351616b8d4488ab0d0c22a50bb86aa42ea732c7e51cc9537e2f294dea2f318ac8bc54b980c652e27dcc5b71f7152ae3d99504a8631554a18535785b24d5a97bd2f7175d4bfe97f83d4a2230a3c88851e78a9a479a93cc7db24f146162a39184a4c7160c93149f58b7627d203fc54d00fd2a262978a889d9f1ba4767540586aa5012a35c6e52aa94d26264946aa46f0bb491b5195811a465288cc4c92231464617591909edf10447b74025851e0092970c2d91e46220a821c095012e0ff234ec1a10d3a56626d9c65919b706843504c81813a3204821877719b62bd45748aef15d62aec67889b5182e1c7c57886e11b6545361e7914c99b7027464090432a3e1ddc5ab85f71e3601e466d92e1163e2b14a558b3f06861fd48f28c6f0d9a5122970d2e10e3e2b1c37082c90e0207a40f98439088625fc5d185572a914b862fb83431f0a26d44d989bf18de23d44878c0f110234bc0e992e105924d0c1a18391070e0b641e38ec31bb647946319481148e3e929a1c71f168d4b8636694490d9e1c0c5a34cdb96222c3455f8b1b19b633c278dcb571436296c58b8b3b164a2b2c5a8928f0a6a0b641c383c71d8627644eb89dd199a2384487887d1b221b6436d92ed1f4628c47ed8f1aa087320404e904315ea2ba45778aeb15e62aec67889b51366305c607911d15f2215c38f8af10f0e3f0c4108ba31c860a2c19b511d8cae39ca821cc8125c202748218ac90dae447298ac2cb07f144766b395e4a087447404e8b5706861fd44da89b311ea303c6979043078e4b8e4db9348a087074c04e87f5136a0b649718b2316521b5c42b89272a1214cc38f8b210f0e575c38487db0dc61b9442590e52086008a971c2d923ca4b8c3668f5110ae575a88ec09d16ae1be604e8acb259e2d2436b8acb05b22c9429a94c511e60e1c1818dab1de2033498a81d31526296c21186f9223a2d0a970cc81013a2c5c5888b0d157e4a8467882d9136a26cc4938c0f25c22c6c1e39316a5c32c3467889b511ea34bc0e9853310ae542438f8b130f0e466c38487db0dc61b9442590e5135e410e3d79305002d320604e95ed2086031e04e8b5725c2320459d8b3d158a0d0c6dc80c6a3431dd48d04c8199022b2c56693a5139631bc9a18f84990357bc1a187f5190226d447a8d2f03a61c7c65c8b44abdf0b645928b4f0a6a220c4c189cb08463e9c36686cf1a5a2d0a970cb1716322c4458692e1157d410e04e90432bdb2bd457b8aef15d62aec970ccd721eb31246785043813a410c87a8b3b163e2ce456294ab25c157ae79193a4a1eb43d45668ac915821b5c29a95e9a74a579e4e595bb9ace238287ac2d921ea0d0c6408b2725be2d2a87ac2d9164a2d3c5a485352b76220a821cb57162e2c645018a7b16222c3455f8b15068633c487a838d05b226d43b4876b188e23d44d39043060615047fe55e595962b049a191e4ab6f1b843be87012b6e1c0aaf1c3871a455786370877d28b61c0a62dc3c71bb6316c7fd55df9ea2249a99bc5b52b1503162848494813b027443080c51abe1b84aeb4d5f8eee21844118f2d17460a045cb86232bba30fc1438eb708e21f243d5828b266e3a0c2f982190ffe202424987db0fba1f7c08381110eba074430880c90079031604e958910c203143118d5f1042391463c816902c61b1c2938e0ca50b21847e187872bae20843718ba305160a1c38492850fa1031604e958910c20314aef95dd0be61ffc3ed95d7187e5766741958b1ea217cc40483331ace57644fd8a7315d228ec5758af915a2195c1e68a90abbf21844108be5104a31e43c687dd0aaa058c40086191c1a0d44aa9808d0a02491aaeec62d0c5e2e8c63c88232bb70a1c71755d99d0601e2717c7d11d6e14c264ec303298a23ca062c09d2b12547c3f488550ffe200464e8f1f057a0f940c980c50fc214ccaeb83510be638bc9d955d7aab61e1c6754e2f9c5e4c0e56e8aa10e5e2b4a717cf511ace1f6467c8e111c762aba3fec8b3026503168b4951f17ca1874717862d0c5e031425f8c790042107c9818d58813b02743f587fd2ba3175c5f953ef8e522c2268dcd1b0ffd1ff63fe834f2ba11ff6ae8809d0fd64fbcaeb87fd2ad9575e66f809c9a371fac6e98f1f22d21ebc68d53ef813a1fac2ed87ff2ba2))) (q (q (ReplayFast.packedGroup 6 0x34b2792c75901021c0a6cec72915f535ee27691c29307031c6ce8983018e35ea789c5b50db61b6436787d3071a20444e589cf12a2333443e8e4318a235847dc90491f5e1a7c05290ff1e5d35ee04e864b1e4a3c4cac495b52af61b3c7de86d70faa1f4c3668fef18aa407c6bd8b3ea03f50142da901f143e2a5c52f8b5315c62ad47618cd10676487c4ec4fef8ec21dd45a58d9316993ef65a29045168d3c4e78991312a853c9636b809d0d0a1a1cadf86cd2a862b24975849a9307031c4c18d9d95762b445758ae915de4a7404e958915ee367457c83cd19a64dda6cec7e90d0a1a1c42d95fb2359260e0638d9d130535ee56d8aad23a20b7c6bd4f1b982e311c4938d73177521ae2da8535189e272c4e78951199a238443e8c511c8635848248beb05ce0b944354d9d813a192c6ce8f1b2b122b3c56094a10a6a56ec4ec4f1b9e26192c792834f2bee17cc40287db1e362d4c5718ab51d86347c71d4f1ba80a3ef478d93870a6a238446389cb13b2253465b883325221d845db8b469f7b4e1c29a86ed2b3e3b0c4ec88e105be56ac56d4f25a80a3c945938b3d16a62c2429a8cd29e4b4e1c7f78f1b85be41145724f13959e56745624d9d813a192c3f486850d0e3674ac489f314d628cc5608ac5093657e41e08d6715722a4419d92b1153d367604e95bf1e2657a45664983818e2afc4c195892b69260e3f4885b1ac64674aaf40c7881a031c4c1867115ea2c5c59285350c9636743678b4328a62d448228b4e9b3b3c945a84983881a367436b8b490d9e2d0c3668af5162e2c94063864b05ee17dc78d8e1b13061df49b48ba32b31260e59d8af513062d3a70acb8f198e451484f858d041a168a6cec40d162e2cec5928af5018e0b6452d8a931436192c57092cf07862a4241ad52114011036063864b1b3a19cc3378671081a20d48d686cf0dae2bc45798ae905ee12a62548fbc906b20d4311886322623cb47a848358c9619c470a82f70d9e1b5c41a8fbd9f7a57fcae1933b1646579c58255ffa6822c8458195e79066568e6008fb89f7b2d1cae18b4c906b192c338866f0ce617b436b86cf0d9a0bdc4338809106a3ef49c687610eea364c5a5538d8bda219c404852f19ee1f443818019050a08a40fc4fbd86661b3c3ea8b451f7a2b746139213a42643aa41ad24b168e2d34254c77519ed10360638d9d0ce219bc339864b106a2bac94e91ad15f22ba417b85f7081a188c4318821104a0a3c1db816909522b9c898922d8e422bc2254c8632b5910361498a7313f628ec9c68ae708ba16dc7dc922d19a2256466682db05ba305c4ec8e25106639cc1e8887916f624ec43784a9084a10329c6caf705ee33dc3b095e7170920d60638d9d0ce2192c9c688630c46209417b8821051e0edc0b48151070a0b6489887772b4656b441a95fd95fa1c8459048358a6a238c49388e513ae3ee4585956910693fbe29a88e3124e23944eb8fb91fdd56b62f69096ab470b645868a0314862c6c5899565078e20e44ec8ad511ee238429f85411e914e360638d9d0ce619bc338864b1c2a4e34abdcb29208a2c9a9c6c53505b2568c47188c7124e23944e289d71f7232dc9c687611fde33de433852f19ed3fbe7618b0a9c2b2c6c8228b189b3b031c70a8fef0d9e0bdc6ce8af1226256b457b4d9d9fde1b5c36787d51b3a44c46af8f509b3b0bdc03c95f71b3a570cabd957791062d2a6cecb452aee2d1a4c1c7d305ee16d49d289831b3a272c0158951199a25942c64fef8d0e1a1442d87e90dae1b3c7f795fb8f5e57e41578f271c7b1f3c71e87c89fdf216c3f48017003600644d08fef12e54bae3f492eb2bf1414e00b801b20a557e642d87af109957de2f980451dbe1a540cc818f1cf557d600b801b00322662aeccadd2b071c8c5505053803226ba7a4c3351a460c0c0eb8f489c2b031c82982f71c2a2bdc430913115e257d4aec9582abeb2bdc3f492b1276557668988d5f2bb156f637092eb8eea4aba70ac0c71c2a414c32582f72b7a298403c95a310c244c49588e830fba50146af92eb2a9224644108825070e31e40b1861b0a161ed471e87cf05820fd419a95f395a61c8456e55a3964e568c5a955bd818e414c3f4885b2b7a44c46a188010be60d44ab155bd818e414c3f4919d15024ac47185285850e1f3270ad053163244c4ade8e14a263218494291312bad385643082f7162601e47418e14ab7b56f49428d42ab7b2c4c8ce8e14a5632184713505385ee414c575929d15d256b432587e910b6387cade92b11fde2bc2958c9b115ce3a0c9d850538c96414c95895f5270f411459452b18c96411458d5053abe61a1434392b110b61fa47f792e10a6a4e1c59089cb0e4223dc57e8a191d06414a958c85b0fd21e9c42683e5055e4ac47f7cf271fdd4ac658987c90f9e38f474192b0abe757cc16c957b05ee4e92af9c7e910b6200419995f32bea4e1c4e58c2706a2409aafac53525c157ce4008f2706a2557a38cc53f08be361a2c8d1750e321642af7c28b0e11165e4c988c4818f031c2cb809d2bde514c5a155f193ae376aaf7c0c70b2e027431188650e422c1caf6c52f2bbb17bc3604597813a577436b8b490d9e2d0c3668b4f15ea031c3ba952316a20f1c9d3859723d53ad62f7852f1d690c1e4428889173223340668303060e0d040f055238eea217c3d388510f8e) (ReplayFast.packedGroup 6 0x44fc034930f07d63a84041855701b6459290fc443096610f4270916b135e26a44d689a3133214d41e68cd2a2830d3c7e14fe1869a474a7e1c2eb227e450418c81f701c201a26a5cd4b19b1123e175958d075a3f0c35f8fe1103250dc2474fe1875a328c62587910f2605048c58c59211a09541f5819b0116383235fc6e10efa50dc381469d8fe2260c35f869d1f7b1fa49e8885b22d256d4920469d8d7e2b0434e8b292bd22c9c66b839d139623dc7de8c950dc21dd438181d31a462b5a7decb2719ae32f64e28c0f10622eae1e68ad693db18441bf46bf8d3a1fc44c18bab0f2e44c435f89ed167e1fa49e8885b179e45a4343908893db1e5c3cc8fe116721dd48d0870321e21d5c3ac908904fe051c7a392810aae0bcc7de8ea103324f2a35fc7f113061a745d591310f2e56744f68cbd2b86487c35f864b179d578636b8f239e46204235fc2d7073a16d429a86bf199a163438a88e0a43f2f3c342868727a2433a65ec7e90f2e4f4442d8bcf22d21a1c53e49edab3a1a745d58535197a487c567839d15ca0b5c66b89cb12a223dc7218d23084627b290fc5b50a6a195c3d187a51e7637243708d4b19aa2ae279dc6570b6a14d466b89cb138a273c4a88ccd181e21f478a90491b2233546d98f3b1b5932f63f889830d3a2eac898879716a64b5475186e11a5a1dd48d090f10e062dd43ab875914fa11244e18f470aae0bccafb8fbc975732f44e5869d17562b148988cd7167946ce847825e97571fc44c191b32b861fc44c1869d23663f0c5d58cbd1396335caf351b3997a27648d9921e975732f44ec87f113062eacae1921f9a9e2b3a5d5c69d197a272c4bd959d243e340c5d54c19873a1c0c60c8700975744c45d54c198846074c7218c191a452eae29a95f91f8a2eacaf055f999ae4a52af0c5b51c8611f434f521f997a272c34e87f11306487c8d9ccbd13b2272caf095e919ae46caaf4d1310d3957866a78ae4a3672d4c94a91b2a43f1fa47e192a919ae2c226c6c87d172127b60e989ed0e0932f666689512b3a14d434e87f11306363490f8ac5159e16d48988d91159a03ac6a78d611a96032c3f087e30dc61b9465e897ea43f3634ace869d243e1a74af0959ca43f309c29a95e9073a254429a8e43084634b440889c5181e353c5a686d7243d5786af09131167957864a885350b6a3144af055e9967e484c56d4d8dab3a1a743f889830fd2340c6c693d110b645a4ada9088abcf2ad4394919d161136364a895c30a6a390c21187e91a86216c8b488012bce1b343f087e30dc61b944708d8d1421570e3f495c29a071fa468155e1a262333461395e09b1b05246c655e78e0a1c047bb89c30c124ad417881410705484e16b833524264ceaaf0ca9716a64a542c6846108be561457155c3a7a2216c8b4849b2b6b1a1cad5c3e3109d568616b88e0ab3b1a743f8959d1305556e6238b849f8721547e1955b23f1567e2d9917eab3b2afc8988b19244256648988b19073a23dcace95650dc21dd438181d31a462b52acecb1122622c64acc8b1b2422353aaccc7e927a2216c8b4938720a61a1c78f558585ae0f3419a9286a8772084a1d8822aaf70f8ca905543a9ea5484a8a9493a9260bcc0a490e6aa43051c9dd94eea9eb0f8495a83e300365612a77c0890d0e54d4a55c4bb2819524e3d9825929561b9c9eac4bb0ebd4e1e1f094f48d3b1fc44c1869d253b21848e8d0e90c5a18bc8fc8c7910453bd625c87a91af22ef40434dcd91ee3d2234ecdcd0d3a29ac4f98ac1157e2b145638acd159e450c66c8ab88d3b373434e8b450d9e47445a9469d9b9a4a7434e8a7f148e2c7c5908cd70d9e272c4e28c27181e2b5c16b83cd066a4cec749832b1062318c0588f108d3b3bd46e6929d0a6a1a7459b928d0b6a335c4e589cf12a2333443e8e432a1e163434f84230be629e234ec5350d9e1a7499d8adaa6ef20cc41783c10f2e3b6a99dc2d7258d1a7632b85b50a6a335c4e589c5139e25446669087181e21f44ba8f15229a1a7c34e86a09deb373477a4d798dce35e294ecb470d9e4a72975d4ef06014a767e98cd71396487e47082d715c937363f889830fd24f4442d91691b9a192c34393d5002e414c00c924112e626c48ce95f49b9b216c9e88f1f07c6126c6e68a7ca40f12e4a49951ca3a32c9c59e8b1915c6287c52f8a97252a0f3419a82d7152143fe53e801720a6006c00c90892482433c4b9891712be56827dec089028e185c30e84d71d82320c324838102de45947a384bf0042097a7a3c4bb04b6020a77acb0d16222c6456a8b1b242233626e6c85b27a23c7c67092b507c63d4400b9053003649045088973134214d43b18d24895312a4ae48aba999f219c2f68cce8953572404e86710cde19cc3258abf0936373436786d72a8612a45644dcd813a19c45678ac10c962afc29a8f469933305c6238c991c85260e4c180c715ea3ef45658b2516a24a3c58b853516ae33441e38dcd1d86275c4ec8c27199a163422f83c7162e14d45498a1b15c2546c16f928715660ccc022901f1dea2d0a80fc1f52b893ef64c180c715962c947de86cf0dae2d0c5a495e10d9e2d0c3668b3b15ea2c5c5a78c4f139625446138e432a36108c5b48ab29f7b260c0638acb1f7a2d3c7f7c85724ee2e8c9038d569f7b260c58b8af5189e272c9b98fa69f073e0c5594d2d8dc2)) (q (ReplayFast.packedGroup 6 0xbc4817534983fe56ba4a5c94b0a3d4cde4068cd727fe1d8c56353298406074c11853158bb61fac6968cbf08724ca2987c7eb0a9e1b84696877525de43c49e6861d0c364fac68252f78c121c0294cc3cd065549fe2af8302a3d334ec55f51b584be0dfa6aac61d1aaa185a89ec33506762a7a69dc3351a7543fe3178ba3189607cc3814201851608027dec54f0b4e409430a4ea7851e0efa749cdcf04913786a74943a9b9f0d446614d918fd6389a4f6c9ed265535d621e8700997b35d44184c6dab4a2cda510cde11ce51a7630a82e98c3a050432442498fe2260c1748fbd0491123ea9094ef248109261748b2904922c8c64a848f164e1a745908cbd1a2d1a761748b0d091e2c9c594824916461b5c5238a7f140e1fc44c1869d05d60bdc56b83cd136e27644eb8951184e261c623805d101a204443687690ed60e144448885114a22645548209040a31cc4398f7f0802373a44cc1f52531123eac4869c84930ba4594869d0fe2260cac48b27091e2c844d18a2915ae0f3459086cf161a1cd458f8a4714fe281c1758355043a0d34a4882490e4220347ab8afd1396271432e865b10f6309c60788310f4a2254457889911c20b8c1708873008a10a4ad781d30ded22661e687d70a76478c07a83308a432544470856105c60b8489e42498d9e1db43b7852113b2275c4a88c4700ba2044436838511122214635831711ae032c0e982490ace238421488f8849322bc61383cd0fae14e4439820d06622264124807501e914861e6883118c63a4c66a87a528e62dec03d89d110e223bc44081a307424c52247c2e90fe2260c34e86e1234234b43ba89a32bd2490424795fb0045123e21e930f29090ba62478a212566288424787f113060ba43f493d110b645a4ada95150e4651fa174ca21091e1a74ac485210fe2260c1aa85f72b160d3c1744a21891e1a74ac4852117f628845888b131636559458a8b190cae36825fdc7e910b6358a510c69d2b1214841a6848f0fe2260c1aa85f705d22cdc59f8b3915b62cf41e687990ec650ca174c5351ea216d451082e918da34cc78d880d12b225e44eb89cb139a41244a8899318a23c0c7218d61085202a46c88a9b169a2b946d982e110e624e45fd8bd90f361e7444a4bfb894a4d245fd4c6d8b6a14d450f8b53252a297c5a58ae319b24b546688f5913b2275c4a88ccd131e3c0c2c6874108be129447c893885d316d451085351ea20ba463685b50a6a287c5a99295152e297c5a58cd91eb21d9c3b289d913ae2774666887d0b1a3e8c8da4d91a2de1c446a742e994420ba459c876316790ba651085351ea20bdc1748c6d9c7e1d8c3b6876f0cae285c5478f1b1362450c4ac8979229a523c2c642e98a6a287c5a99295152e2d2c96a8cd1105e3d643b3876513b2275c4ee8ccd131e21f46c8858d1f4602bc22f8889110a0ba449a81bb1a71288629a8f51166e2d1c5a295672b3a353a4eac2e310e5148624787f113061a7417589a30a421fa4a49959910b633843d38d7922d23a9c325868729ea005c4d8919d1331268e17586e904b657a493f87a90032051c1c09497227d148634e9589091e1fc44c182eb13461f6cadf89d514c21fc44c1869d05d6123cac489a30fb61484adf8a2123d227540a483eb002e4bdc847837d0a0a00945d9c2d30f9528860a487e12bf127560a487e118da563430e452193461f843ed869d2b12123c3f8898305d65244adf81490a42298412c861d0966462a290c7f113061a74175848f2b12268c3ed95bf02920d3440285b30dce1f844ea91e907d6005c97b948529160df468080250a42192c76283850f96580451095352b5d28863f086cd062a08ac064849101d614d47d789591e3656cc5a249d58fe2260c34e82eb091e56244d187db2b7e05243f08bb293471a743f8898305d657a4aff95c30fe2260c34e95e905d6562424795bf13461f7425d90ff1ed2022c641940d03f60b4c3258ea1262644fc27089d508a6565c3fc8a2101964acc99b8cc98a6a3322ae1c7f113061a74af482eb2b8657fe2ab8149176657fab00cb1116362b5458c8da719b157fe0a483eb002e4bdc1be8025284557ee0a485572bf30bac5d9c0d71765570e3f889830d3a57a41759589091e56fc4d187dd2b8557de1c28da6abd31eac12c927eab8712ec34e87f113060bac87f808b1ed25034750913f09c22754afb846ea1ff006c1f5951d00ca52124d1c9a3010a021c87f55bf9af23bd44d1808521ff020c87f5521a926006495a9520ab234a0c034558d896644faa9ac0d702120322247c69d2b7e123aa6ac6872a6952ce3b08336a86f1e2472b521f8dc20bac0f794d49a97018c0fb8bde935344fc03481412825123e34e921f0fe2260c1a7914122721e242478b1116362c5456a8cd913b2261c4d487010e121f6c0fa933328022bec22e8c729353135421e84e12965123e3f889830d3a45043c4834f2272123c4d487010e121f6c0fa9333201526a626a843d09c245ac4d1448f8fe2260c34e91410f120d3c89c848f05d626a436687db100a4ccc2d98d4b2b225634a1b559d9e36275aac6c535079a336466989d71e362c22a1bcaa127971ca45694d4b83ea571c0898df6935314d438084d5087a1384221916b1ec226b44d58d4b1351487e3f889830d3a123c17586e1234234b43ba90f10e0607bc0fb921f290a) (ReplayFast.packedGroup 6 0x573cb11c2d1046e0a343e5562180ce3afcb0f93491c61587e178801904aa4ad41bd561d8696474ab0dc6870d0a5852939c2d9070e0d0c93956198d0e1a14afb80190dd5585e83e8824ac2b1c94afa5613a4a62b82b08c7f528961cac9964a0d8a92185404680891bf6540a28ec9b5137a311c43e949926624de450f8a5f167a2c9c350869f1b66068c28e8a0cac1f215ca5e560d9ff62bdab00c3e12c020212b05c5310f9558265a48b430ec62d3a9b6cb4525824db2b03c72b0e5a2a92a21d1df0c4e183412582cd0a62510c1bf4ed794fa126c1ce8ed6ac0b46e425f8d5500ca319ab01c1a307ed5806179941aabff0bac97e83a904fe0e02afdc2d7073a44baafcd5d322bd57de3428687003539861ce8e6096ef0e745c282d7066a2ddaaf4c5eb22fd53662a486850f6212e4a6c861d0dce538aaeac017003600f2ae9c1ab02ce05ac2bd55cd8dc24662aa0d541235929c696d83e500fa29c2ad9c5492b65570e06c857c9b9b0cd41c69187225e494c4e581551b9956fe2f5904aab674d442bd554ba046552c3ad55af8e522b9aaa5d02301361d7a67ec5eb19f9528e1a694a29bff17ac6a1484987ca21240c9861d1aaa007c010841f1bfd4e2e2a4938b224153562aa84bb19d146d630e861502ca552a706c14707c61a1c044808b29aa46cc2aa82eb0c2e383464191b4a6334c640d55443804a1f2a760cebf1d82510aad2cc271a7556765d18ec0ab330fac8d955978112020c17991b29b4f369c417445189c21142ac6c3cd15c546ce8d98382ab130f341e88a3700f55526129877b0eb1371e0a48dc7175d54d6a1b94e903de19240b792fcaa5754ac58c4e0d9d82383475fc0651d7d54ae59e85b5164d53d612783809b8f54ac6e354558e82515441854ef8036006434e4bc9958e0b5c56e49ed8c5a47e45d1862f1716094c4f6437197921f9494487830966209c1b8861897931f9ca368bc90f0a209aa74c6191c1a1354ae65441889e123267cc2491c0a33e2a1cc61d02920dd49db87e6a71b1e5c8b84dd58a12123267cc249081a2ffe3f595d08d570bc4a1c837b07060a1ca20440d84921fc420682490d5617b4433852f19f2333c5ff4cf999f219cc0c686c897ff092435585ed10ce1ffc3ef87db101214bc5ff88671baa19bc339938d0f16182498e81412b5a05a41be4cf990ba33e41f54bff97fe19bc8ab81172b5a18843069132a98f1f6c99954bb8dae1d0aa55c4af09cd525e9ff859b05e20212785c2d71e15523e37186e501094ede37186e5010d2e0e7198b830872021a650c2f319411aae12487f1081a1aac9db8e30a91b27649a6543d870a50ee4198c3d101d50c63ef87db04b2327aa16c3cd1da9509e169827d050e0dea0ffc28d03fd4c56a0794270c2d40d63ee91330c2d35fe1418ea7070102860508ace99f30abc3e746aba76e092467c86730cde219c2f895510ffe40d43ed87dd262a35fc42e82af0f9e32443e486ab0c12050430d92ef097e00847bb4d7f8fbe1f6c6a0942d02822f7ca088d7ea85b1f7c3ee87db21220e0c31282550c364bbc7bb50d38eea1b848784cf9849233e49db90d2a81f2ebc12a824b285a0212869c0471a82219c2f895510ffe1f6c3ee87df21a605046458e810c122f7c08e87012822270c977837b0c2a21741f582af0d7a1f3a9dbc249266f219c4034cf984923504433808b0112051c86987ff266e33e43da86250d6e18243e353379a5a346c6af92ef1a0a4ab298ad5f509531ca4a3f440d881a12a2953c6e104a640cc3ae529d9e661c0426c8068a26352ec56b4fd5a63a488a7ddc0250e053a4e08183f69cc30b5c19a8a269abf346c0a3948b2776020a68dc089011652aa67cc147276e185ca2b92ef0fc25732124c2490fd60274340885b1a35221e50b8a57151e221a54eca1314a62a2c443469d808600fc2d8409d8492331404e410796a6041c68f8d8885eb574c5774107abaa2bda04ec249020e027433f864b0fd62a74430869d187e55242a788251042391463c81630c3612fc00f8021083e0bd47304a9d9b9e4a9c96e80791faa2a8c568914f1b111a768988d5e820f33e412485db0fd620141a78cf904924a747499315281e4a5c7a181070c964d344eb8c47266d041e2ed87eb100a4a742a78a9d0b56169c083846908ce3eec29584bf0d39503e94e85db0fd6153c9f5867f0d06503c7588ec70dc610e47bb4eb18dca3ac2a07c54f05e6052407c80170192035430493ff1d8250448b58dfb0e114ffea638380a0232b3455a901115c54fae2d585a701f2119ca078eb11d8d4c561248cf90bb61fac749929d0a9e4c54817930f0c9619fc34190df1d8e3d0c9ff9296a1bf1b9c25d93eb0f56437a9ffd48d002e0f0412c88332bee166a987c54f153a16aca1894f2a45f0e1491753038fa21f1c15882d299f309246628e9319f2402a979c6e30dca26ba67cce93253a33e4ab192f30c964d344eb8c4719ae50f2979ce93253a0924ab185df0fd6153c97985a70b56320c81280f90c3a050403484e509c24c3c9818c3728794c3ea078700a4df18bc63c4cf9a7fe0924987854f0fd640bc749929724de192c9818cd513ae311c66b8cf9158d49be12485df0fd6153c97985a70b56320c81280f901f649bc01f861d0dce050494053ff90c237829e6c763159130de16b839d079a0cd48a88c36a05f)))) (q (q (q (ReplayFast.packedGroup 6 0x185c259813b1d3a4d3a939c09b0f4e4024b0c86e10eea46847b987030eb21f2c04082cf1385433604d87a70226433442987db26d149362a483d5267e540a866c54925fe0abc99f95250c56189c74e960aa01337fc04d81130f4e489472a80670ef6552429887cb0fb60b4480188529dd31b847994e558f6212e45de94d88f0b18a43c283af104d1c6636c871894a31f5c1b041139bfe026c34286710f4e044c70d8b070e521c845598b43059e1b843ba8f730f95044e04d8113141b586439287270dc21dd462a8aa48227026c338960f0d02044c3928afd16022af467889b5188e52624bfc75b022b09f43e541138d0e1a14a499614813725fc2a4809b0226187c30a8c2910be04542938dfb23761ebc99a85e50d8925fe04d81131852051c2a4861f0c2a217c08a852d0a4e12fc9f381e587c2502a08ac61f0bca4a6a089c1130fda026c08a897e822737fc0898b07022a0794506862b23be26643048d4b03ee1c243f193ad06361ca45284c43aa3629461a58ab2941b026c2a486150c2e507c50684d5204637ec9af808b0a02310c1f2936283cb37fc089811503ca2c949528b49169e1b5c583809b0a920ee472a862b23be2944093861d0e422d0c3048fff0e522acc16881f30e120a446fd808d04c539566ff8113022a07945a78b25254a2d2436b8b070136152430b812714a32bd456582d9071a2cec5498a5b14364c7caf589c5139e14fc2a0890d10fa4d5c9768db30482090c4378a50822b044c6ff81e5160e026c08a862b23be189c5708e550e422d0c6a5941d23b139565a785491596502466b89cb11ee348c0e98721168654cc5ef8bef23b104560898dff160e026c2a486150c2e050408a95cf0895079604d88572ab9044e0f287ed0136044c4bfc5d32ad9044e08981e50fda189c8ef809b2c321524a998eb117de1a74371843f1e6507964bf809b03ca37fc95281130c52477c72a8ed7139631bc7744fcd85a207c411b4ee98fea0ccc8e487e31a96586276bc62723be18ac2a493311022352c0fb86e50dc60e146bb95809cab044c31492ba92ff044c31481e51bfe4a9428ed2bb274a272c63787f50e4a512a0f2c1130c4e477c315851d0ae215dc0f293e32bfe4bf41f18c8b03e206ac92641e5822614746ff92a50c52189c8ef809b0a9207941e08b5b2c321fd4a99843f136a26cc7ff8c47171e25fc8668bef8292371cac7861d0a021f2c13e82870b3525fe5718acd135634ec179814901d601fa0f2c09b29162d6cb0c87f52a6610fc4da8c471ffe079228ec1130c52477c315809b0a3a5864a9993530e1114766ff809b2c3254cc79987090dc650440f9827f0b361b9489641e5a19a26aa089c09b1dd2044c28e85490136185c30a81e520464d7c6fd84d5011614044bf8bef18871f6c3ef8d4b2c3a01a4169813f0f961bfc72a497f9bfe044c0f28549013618548118dfb2c1e4a9430b812712fe2fbe96d936292ff1f6c5ad87f5136a080480e8b5b11ea311c9c28cb718862fba100cae3159a2bdc1e18b3d164e58347e68cf083cb044c4bf96188227152404d86170c2a050408981158a92408c97c93c70c123ffa089c5490136185428e8617028e05045d78113253a4edcb0a41139bfe583c2a4941f0136185428e8617028e4f9c0a08baf254a080408a8375049e12ac280941700d238c416881e50f9e20f42a491210af21f9c0e581130461093e00c8ed684031eb4b1241158a92026c30a8617028e05045d788530fb61f7c8908579022a044cb0a84ab0a02505c034824f2c460dec10092a29f7b312c034882705161c0a774c7ed0ba63ef228ed60f0a92026c30a808d1bf6022430b941f2a061ebc04683e10282503c42987df06f63a9c1df8ebf038b0b34b05409b8ce21a1404d86270a62477c3158dff0d0e0714a148b070f5e0b343e58609089507166ff86710d0a026c313853123be0994315960f0d024a94325961b05261ebc16681c50f960094304828d0a3a1fd4199961101ca0c7a0e2c6710d0a1ebc1f094428137026cb0786710d0e1a146ff85491dd250a45a78af51332573c93a843f088e049c29881c50ec2584a774cdff0136583c3408671254a1524b0c897f275a49d421f84470d0e1a14b0a86710d0a14c40e287610c121bfc09f80851dd2058c176831c9dd34aec80487f506663ba410982cf045d07163d787c70f9620ec1668069027e523c0e2808492ff1524a0f912126a2038c06c929d0dc61b944b4927312fd588638f8b40ac331c7c26dc7251605026e6ff809b13321a1c6ff8685013650a42a484db1d62573c77f843f22d60212ae7d12101c60364304938ba3b21c024ccc44b160d21163908b0688971c845a1409b8136112c26dc84510761f7c3ed86710d0a15247b987c70f1218240a096212715112e3428671013620ec4228e3d0d0e38c4167961481371524ae78eff24ea45ac04d843f1d62589a04dc54908960bac3f3961922ce026c3d784db0f960b3c718444b828237fcb0786810ce24a94343868516b61fd44da8c472c4a4aec4cc853100d2112cafb82cd0f961d8438f8b85158d266621d8ebf2c3e25cc3958998ab9f1524ae78eb12242038c06c86090e021b8cb13c725133158963d7952eac431a140a0816d0c364ffcafb84beab9f19c42a4941f2c1e1a1c34291210af2038c08a81132c4214c4034910d05a2) (ReplayFast.packedGroup 6 0x15246aa9605107606247f3414b813607142a480bf0c2a37ec2928509088a37fc2f4814b0929044e04d80bf086e11140e2960f1bfe1524089935f0f5e1eb430a861d1b8e15c40a38dd5049d044e04d80bf088237fc0e281130c56477c2bb8d8b1076583c04d854904020f846029539191603fc1798d7f17dd0806a458e6301fd044e0e2809b017e11146ff960f0a92185430b8dfb0a12051c0a085252a72322c2f4883b092a032c0228b94817f49cc31391df0c56044c0e2809b0a9202fc3048fff1e664c7c37195808297011478040bf813617a408980bf038a37fc2a4814b0f5a3c043758045092e1ef41008849109d080693991df1bfe583c0898f0105a2359c05f81c50a921fb4100414b813617a493986270c56044c05f81c51bfe15240a5808b1e021bac0228235032611c6926861c846b49cc8ef8dff2c1e044c78082d11ace02fc0e285491cc608062388021082e15f410d861d019608d411881270d560ccc0e982012662272c47b8c6f060a28d43fa414b813617a42a48d5d02964c7c6744113838a12146ff809b0a9254cc08987091926477c31381f303da1b8c5f7912c890b02fc0e2809b0a9217a424286271c6a29640a383e31b161874899884f249a1ef42464e359b8e05240a5861c94b3071404d8dff017e17a4242862b2c1e152452c8dd50a4a54e424b80ff008a20ec0658b949bab006ca1480191aaa4fe47f94d8b828e0f8c899885294b317a40d58a590a4a125c0228b952a720d4c06580ff023d2e5688686aa94b3006c12744858a92185430b8baf028e4f9c0a58019097e010caea852b14b1052e2928dd4817f37fc0e2809b0a92023404492730c5612140a5801f017e3554955883b835617a49ae414b890a49cc313862b011202340e2854919d212fc20f929d1bfe026c9398089038a15242428ce90c56052c9268f010dd717a483d4485a4e6477c0e287af1bfe026cb07854907c2214c73187db1e6617a42be80cb0d564dc424246ab95962d3cb048ae1259e57ea242cb5b0fea26d447a871f26ad071624281c501be0bbc04d8e35088a1a1434380170f5e1524a6691df059a475c3e4883b1b1629120e2c6ab0c5642fcb078485003a1a143438017003e58048ef82cd1c6a15dc2b8809b088a1ebc340864b1bfe1524375936901d603043f3883b0f9e145c245915f066607145658af5169e2e5457041c5838a4dc638f8b58838b07143fa536b808a08c29b4c44526d63c02355c6850d0e121400b809b1c6a110493a813f00d20b3435584451dfe1ebcad9848926e21f3a0e2c9b5137a311c43e93a5038938d6242809b0a924c7a355c01f2c1e05248b582f307c20df475f84be890b1a1c342809b1bfe1aac2228e3501361aac2208437090a1a1c34286810f5e02141768f25275a4d8c31591df059a475c3e590bf14aa122c7f3536381361524a6646ab890a2dbc04d44858d0e1a1404d8dff090a11143558e35aa5e386a355c09b090a37fc34086ab0c5615dc85f93628d57121493a809b086e02146ff86810d564eb471a815f26c53c068868f00a6c717a452a8ec9823e3f9c02283528d57026c2f487af0d0e1a14340960f1bfe0f84b0f814104aa3a9c1df90bf0d560b3410987cb06a6122c8af44858d0e1a1404d84852bee00646e6c0432baa17a4249448581361524242948f0bd24662242c549013649cc7a88dff0d0218acb07855b217e12147648a1b14b62b2c57a8b43169e2c94b0482d92bd614fc2a08ae105b237329aed36b06a6047a764cb5b1ace17a42be80cb0e3e2d14960935c890b49cc8ef82cd0c1618343d786812c1e026c6ff854907c2092ca0d8ec914aa0dfc3f182d508420e1401287cb090a121c2be812301960ccc9ae871f15962d3cb04912ea6bb2b1c5138b44a6af2f249b65355aa0e2bc29a9c04522ad1e16034878502954d4634386850dd200643d98a2ca3af00948eb533f9caa55ec00b531f8bd2570a95dc08b097233a2951d2cf16b62b2a939c1130135493628484171aa946ee03284af0106052a88dc1ef223546d61f18147211d3fce3088147281a006451c4be181762f8488c4f25a27e587a764c60d23be4fc4b004d65899a1a7a614caf7298a2b3250ccb4b0da22d120e2c69f1679044e2a48ff28137071404d87a724e63c940898dff0a92187c6148d6510be2e241ea929b109646eca1487db267e1dd49aa41c581361e9c93981c50dc21dd48d08f730eb21c0c3e582ab010107166ff8f250136044ca8f8b4f0f4e49cc57a854916860714045929b236a18ac8ef862715964c7c74e853113961f2c47b82d114322aca0e2cdff1e4a026c089951f169e1e9c9398af50a92493431591df0c4e3a740e284b9289a3b243ad87db159608e408c83c123d507160e29428a49b026c089924d24e73c94089809b1bfe4894a498e550f0a4026abd94289e4b044c04d85492012187c6148b8907aa185425987a710be4a6c42587db219a49343ba93551e494336aa49224a013044c04d87a7201249cc8da90cd0dc21dd48d08d2d1a963a8c381875927fa51149aa8080a36b1524045929b0c56477c3138e9d1f6a14c43e5827d050e0a145cb8d7701054336939900901361e9c089924d0c56477c74e90cd1d933ed42a4808d097246d4043875b1d92037c040935ca19b026c0899009249a18ac74e91df219a54ba94dc3d50c2a)) (q (ReplayFast.packedGroup 6 0x2c945498a1b19ae272c4e78ccd1f4e21f441d8e50882b00fc07b80c10d022d5c20a8b271a522b044bf85f58e3e2c8220ac03f01ee0f84060868116ae1a1c32585f505d610544bf89fd14724424199910d059e03fc0228e5f1f9a08dc159821313520dec0328315218128e64fe8293136a26cc4de8cc710fa39449b28461188e305c38f8b3710da390c4088db31aca0e7c54e49fd8e3e2c4a4bfc4150d0e1a14a4794371a963c944d445f5807e03dc3408b570c960d4c355803f0c961a045ab80f706a614d40608473052626d44d989bd182e331c43e8c511ca2418c82494790bea390c34f86a11aca13b428f8177171920ee16e82db1b66168a2facc470a6a2ce45628b3d08be2e144d38e950ed61da416e82db17250d4e5018a7b14862c4458a92a1157e2c641ce834319e2271c4da89b318de1dac3b488f5198e393c43b8885114e0d4c463858d05ba0b6c28ec45f17310d4e3eb854113f9030601f86810182260c4bf803f0c961a041a98fef0182260c72d82f7077a1c945828ae716121b5c43543bd8e4a2c02060c03f06a63fbc3408b570526192c1de80c11436296c59d8b25160e2d3c7dc8959199a311c4bd88111b660e7c86b40c18d0225fc1de835305d60f8401f8fef0d022d5c34386850c96586428e9109066644e40608ca106f60e0ca478085227e18347b98789087a52aa060c3e105660aac60980c08a3b14d44da89b3137a305c6238cc710fa4f6c04d8e512696390c406869f1ac2359423b876b1af50ef601f85f486a71a0401f8b57077a260c28e87af0d0a215c71e82cf055e47ec1a943bd8d02192c01f85f501ee0ef45928b07169e50247468fb8877b1a044bf803f0bea0ef4355cb5b22110ef634286ab077a00fc07b864b0d0217d45ab89b51366331c41d809a877b1f6c1de948e92ff1c9457e483b8d02192c29a8c9926951aaeb0c899881ef0f8407b90f28beb396c58b4573936a26cc6238cc71ca253f220ac7af07c205246508daf055644fc29587cb004a13648b543bd803e00fc1f0814905e6280476093fe86a70d4c0238681007e17d4343868522be06ac0af816700ca05ac919861b2a262952060c0470bea457c0d5815f02ce05a491980c106f9080657785b515d507f60fa834b008a5712060c0c114a907161c28d2281ef2e8c3068bc6817f1054226409b96222c047dc8b1e80ff2c446b08b1e807f026c01f867110be518a01fc20123be02fc3d3862b1d3a3ed4a4d81fd038a026ca41960f0a9201fc01f80f701064d3c17780df0192065c42987db077a1d640408d7681ef00fc03f809b017e1e9c6ff820123be18ac74e897f1f6a526c0fe960f2852005c6028a7d2baa46b40218c4f181a272c51c8c6f0fea0ccc1a38fcd28fd00fe03f809b017e1e9c10091df0c563a744bf8fb5293607f4a41960f2af64cfc01f95d5008615dc2b9849280ff08048ef80bf0f4e18ac74e8fb5293607f40e28dff0136520c355883b01064d3c03f8853031a33fc2f480d91d9101fe3ef80f700fd20ee05f8dff013607140fe82010d56583c3d391df0c563a744bf8fb52936152441d9429002e1a7451e497f8a4a12e44bf4a3d893642248d590f5248120ee3d3960f0a921f6ca2687592a82126c8d68a7d0f7b08e48f546aba3be1e9c3158e9d1f6a583c6ff8e55219a55ec12987db0fc60104aea875b10a61844801838105a25044118420181361524a668549017e2e240fe81c50f4e4a6c24d8c051d7a0f5400c8043181a4904b078a7d211237fca148617024e33c44da890f040246b4aa08cae8403152405f8b891bfe07f40e287a7253650a4b078a7d09360d0c1ce8ebd07aa00645089089180a010c606924119e226d447a83030196026c30b8141107507f60e28dff013602fca4187a72c1e15240449493040218ac8ef8e9d03561aaca4d94b9049a0b34a4f87db0fc61b8430887cb010a214c1e08a3d03fa34748e48f8b221a2bd44f18c4283fb0ee414881d30f7a07f251ec5cf1bd216ac23f942e8f7b17a406c807f1d5e03ac19987bd147a2b2c57a8a05169d28f69b887f48f7b359c4da89b3188e2e3c1958ae31572220c56842018136071405f83d5040108d638f8af08403022410041c5817e071411a91df0c1652e20e2c09b038a10dc2228dff0d0e1a146718e1a8d573a749c144858f860aac3ac42358136071421b8687017e08068f39179299602120e2c6870d0a37fc05f87a7038a49cc31591df26a23e1c3058e9d293652e43ad8e1b00825754040827d046234fa0e2c6870d0a026c05f960f2926548499f95f71b9905161818a9e817f071405f82010c56477c313809b046a10dc2bb803f1bfe583c22285710a9205149af87af0f5a18748dc9335147a34747c58ed71396309c886824f98862bd20a2c1c5017e080431591df0c4e026c11a84370aee00fc0a2852525b6214c3ef91d72afa1f2a0a2c1c5017e080431591df0c4e026c11a84370aee00fc2a48d55049e022498281450312020c4298d1d05da07ac986920d0639093e2a484372c0a35542bb862723be18ac0d58e091aba3f9c8eb82cd09161f2a01fc09b05d64bf4aff91b503d605240d5803d007e3f9a11ac09b16de02fa100d363017d052e38f9428822701147f340bf829602fc2b8862b02264eb404d8437088a07146ff85491e020114100808b0a4a20ecab584948403) (ReplayFast.packedGroup 6 0x1ecc28e8e632b7a255c60cc9fd1827170c5c04bef95d2170c57749578d021ecc01f82e70ae61acc28e8e632b7a29644da8c47018215cc359803f0d021ecc173851d0a9e398c15787ed0112023411a9365196e1d84a4f92fb0f96255c7c680f919cd1a0601f86b30ae60b9c04680c10a3a19645f788350ae603043d7803f05ce1acc28e8e63055e17dc0468659078228f41498c13136a311c4d98b8f189e1fb42a78089011a2b8c16f833d0d01304e4de887d13662e3c4da898f188e2bbc4fd8a3b14e62bdc5798ad110da203436b833d00ba1d843b4876b0f9621dc44688850a2e22c446f86a70d3e068444880f50f3613d4a32832e97df0304046865914b226d4623933126c928f65018a7b16322ba458a8ad5071a2dac16f833d136a26cca3789c7121e2e3c3b4876b06c25514195451d96ae14724abc08929aa0212340c32b01d630342d58957003e1a0232cc7ed0a9e00fc2d993dd253e16ac23396048ae70b9c044808d018200fca4983e10d661ebc4298e630fb61f745ab8ad7164e2dac4da8d29188e1c7c5608811101a2c846a583850ec21c0451e961f09c226a220ac467237d0b9e14980c1007e160c5ab86b305ce2cec4c18b17169e524c1f087af10a62b843ed87dd018629543818a3d18321c046418acb09c20ba60f789a881872d3c5a486d70a6a2a4c52d8a1b1686582468b8d3313960b8c1708ccd0a42252c44a85a301850b9e2c1803f0d662d5c2fb82e9082a0b9c3d785730d0a196491a8834978f390c5cac7750dc22eda41ac7f50e4a0ccc5ad8b6b16ca2b4c022901e8cb3160c14989fb147629cc568883516d6195432c89b5112a305c7218423172a34b45794b9596d626d460b8e430a6a1b5c38689a7084a23e2342c53515de2b6c16f8b6b067a0f0c4da91e5134e1b34a8c8b388ae714d42c18293152e287c52f8b3d15ee2b8c16f833d078644244da89b3137e305c4878b8f198e220471b832b129643f410680ef0b4615cc32a889111161a1445c8885171b28c41ae4b6f867e0ce455a961d15990b9e2c18a0314f6290c5888b1915d24dd456a8b6b071a0cf485e827b0dae0b9a20ac2e90b0600fc3598b570bee21ac20a93650e3e2bc459b8add071a0cf41e190bc90d721ac52cc71f0fea0cf456e4a39807e27f250cc33d21790ba62c1803f0d662d5c04680c129260f8450c87af10a61f6c3ee8a39147a29543808dfb09c20ba252ac6090f12050481a4a3d811a4c5430a81411bf64a7251cd49305263d44392871f168a2a2c59b8a1314a62b74386cb6b137a21f44da8c47182e0cf438691e50caa196417182e116f621bc408886d084e0e7ca3a4a198d6603041f0948b007e27f4a4787af10a61c943938afb154e50dc81a814112ff2f7c0f9806892971964889486b936a26cc6239331143254ea359c0c10d0f1ebc42b8687222a0abc3e4926f17c91a1e3d7885710a10d761c483f504ce0d72342c88b114e3e144da88f5182e014c4aa8fd901a206bc69746818aaa105c67440c1807e33e43438685018257dc84486812482192c70d90cf007e1acc829483b85c2359479746b38b6a006400b8043007a2dac4da89b3137a305c663887d1c863ee434f84230d6657d2386c5b50a6a0cf46948b6b12aa26d44d989bd18de305c6238cc710fa393c72188111fee1a7c06884cd073e3cf2060c03f19f2030207bc0371b59030601f868116ae03dc32580c12926260c2fb84158e6a09ec28e8293106a15cc01d846108be10543fa870d068621aa20ac9b5136626f460b8c47171e21f46289479082915ce2b98e510fea256419e8c4706a520d65778a3b14e62b445b589b5137a15cc60b887d08c211747218db30d3e21e46b2894a84f72c3458c8ae915aa0e349ba833d16d60b7ca3789b5136626fc623890f171e331c440827b06be0d8477281b51fb62fc220ad1a706a7313c57140f7818254043d988571069030601f8cf90d0200fc5ab80c101ee260c1a984150a3b53f44e58c6f16d62b5a20ac03f15d63fbc5608b5b15ae1fd41e189b513661c9c47a8b8f2a1a0114697909f059e4ca21a9c681007e03dc4c18b570c9617dc20a835305ee147441d9109067a21ac56d8ae30dae3c4c579486ba2120cf456d8ae310d62b4241dc2f7136a26cc4de857310fa51e441d8b3915e62d2c789886a9077118460b8c510076311c14986d7107654ec72188111aca3e8c6d98891073e221241dd4f1167914765018a7b14862c4458a92a115d22c641738b6b15a90b9e1c689b5136631bc623890f198e393c65b876b0ed2221435589270b1a0b9c172851c8d5722cc3eb85411a8e090c9c44353807e105434080f713062d5c32583530a6a1aac4da89b3188e20ec5799577159120ee36b93a518511056340803f01ee260c5ab87af0526192c42b8fef107614d45ad87f5136610546638a17151e2bcc5648adf20c60f0c0778e14882b00fc32587af0d022d5c07b898310ae3fbc41d8535136a26cc4de887d28f21b5c4bf8415198e394422f84610a6a412460b8c51171e28e455d91a7157128e636b94c5046925fe56294c515dd20ee5888abf19e226f443e871f162610567ba85170d3d03de06084730d0200fc5ab82930c9603dc20a8a5b15262d2459d8b25162e2d3c36b853510762b2c4bf8b431a2e272c4e78951199a21f47818e510d3e36cc2308e709077))) (q (q (ReplayFast.packedGroup 6 0x2dac4da8c17178d162e59e8af715c62dbc13d448f807e1c34011807f0e6a17dc5ab851d1702085411a827b06a70cf46bd427b8a6a1fd44da89b3137e305c623890f171e331c4408c5106a6088c2b9894b05be0f0c71b948121fa0cac107820d16f603bc45a8b8d1fb108565888b1904f62ba456a9375071a28620e3c1c704290dc60e995e2804701fc08480c1007e008c1b890090f6212e45de92c9259618746418141029201a44c589a486e31ccc2c594291a360f8c1b886b2804701fc08480c1007e1c34435848f0f6212e45de92c9259618746418141029201a4011898b8dce4a0a435c07f018221ac4f687db0fba211c4c584b9264e1d7a4f6c07f0182262c3d884b9177a4b24a26861d0fc6052477a498b90d60f8c01f870d021201fc5ab90cf21120f8c53e803f270e2dac4da8c171c86108c19e83c1137e220487e89b3171e14d44aa80170032006c4af8035122e36dc6bb8d2d2a8521ae03f886b0fb61f743ef898b0f623aec5c48025250651da4c5c86b0e1a030403f803f02121e9c4abcd5f14fa1f7c3ee87db193e094c91190ed25061922435c0c100fe20ee3d388528b171ccc3d8858b10950dc60a393bb06e2020c3a88ca086e327b41b847338fba1f7c6f0946d107a3a6a386c0c12a3e01fa2c5c4b9177a4b24965946d1032094c3ad44558382086a174c6cd124d030e19c895680ff01fc570803f16ae01fc58b80c10212115459d8b250e1a25642b98b490dae260c4c2897911fe2d3c5498a5b143617dc4358acb01861bb42c589cb12a235a421187331a961c04382878905d11cce01f87e1107647622c5c6d7102220344368d7f073e1da41e4820f0f3a21c438e89431316117428f87330d3e0cec2c5832e81872d2436b8b4f0a6a296c50d8b430186345c3ce89cb139a254429089931ad224e488c8bd890d7335c16b8fa713951c365a7803f162e305c6238d611ad2335c408880d189e032c2118acb070a1d84b048af505d60c7438681ef03ee50a49649415271501fe01f845516ae17dc03f851d120a21ac56f8af311474064677486b8a3a2d5c51c886b1146241251ec1f50e11228e36b853511462b4462790191a52272c4da8ab912a223843fa910505aa0ccc5b2961d019607d493348a3914634fa51ccae926ea28f2482cb1915ee2d2c6998ae280ff00fc5ab8455021201fc5038a7f148e2c3458f8b2715ae2c8c5b5833d0dae26d44d989bd137e34a4623805d171e21f44408ac1102221b440682eb070a0e7c3b0876911122214457870d248213a43d6890511220f2410780f5065d24160d08d35120a1a9a386c14707c60df203fc03f16ae11540608a390e1a01fc5718adb1a522ae41758a55193226d43fa8c29ac3a2d9252ac03f0fc2431c41dc6e52a2101fe01f8b5708aa28e43868535067a44244da8c17107601fc72189550846032c4518727156236dc56481f50e121e2497e48a3867a44244de887d294e14d44aa89b5182e3144623881110da34a4406839f0ed222244528ce30d9a326203fd109136a311c60b8b391852228c17580c1007e01fc6b48811101a032c21183850ec20c7438081ef03ee1f84a0a93b691470424060803f211238340a380210dca07bca9a8bdc90770cf488489b3198e088c37680c1152e2cf45a58d8b0e4e1c9455a8b0914aa0f0436b833d221226d460b8c51137a21f44d98b8f1376262429a89551ad2228c107879d0e3a0cbc194845f0b1603bc41d48a3867a44244da8c17137e220487e89b3198e14d44a5857316f6228c6c74a558f5a522c42993b714a9363e88489b523ca017416b80d09b170424060803f14fa38340a383e305e21b941c1837d29d2070c7dd470d8e1a35ee38f8adc8e1b3d4419e9109136a26ec4d98c17188e26245c78cc718a2088c9b287250e3e2d0459b8a8b10221c34436880d073e35ea5c1c1412a5928e601f80c116322b545b589b5188e28e43938725154e2bec6c585250f5a00fc694880d157e1d8462a87cb0fc24edc37282d12829295652a8b829b170424060803f270e414ca458e0d028e4bcc178908f06fa54d4ace94e89aff20444068db3073e363a6bdc7691112083c1e4879d0d5535de6238c170a6a3c0c85c842910ee222445388f9065603bc0684ce3936a01740684caf84fe097a22ac03f08aa32bc4c14849ab6a556222ac1090182115465788492c41115608480c108aa32bc42485f488ab00fc5ab8455195e338a6aecb5b1ab9338e67186d71fde35766b391e4909354147f788572bae1f6c3f090e51092212a69fcaef1a671b5c16f833d23c9338e7f78b5a8d571c74194845f11f1115601f85f71406290c58892a115aa0cf47f78abf0fea0b5c4da89b3137e23d44878b8f110232bc57483c31dca38eca62838708aa31a4a56820f05961aac4734caf90ae47422b9c4610ae5310e0fa928a98532b6c56286d712af0b5c8f246b3828e0f8c42987dd206a18b430b4223807600dc1118a468ae7195472842e7a7ca2b72084c03f19f215cc01f86b3169e03041738e1712ae0f8457a8c4f138a24344e58c27071a0af45928dd30782153c0448ae105be0d84093861702124bfcade8d012a362d0c5598721160e1774022930f092e1f04a4f41098a9e18741f08af50112493460685a72a3604240858a711565255e3d788528d03581487c457385ce00fc2b986b30d02) (ReplayFast.packedGroup 6 0x44543ed95491fa920ee0fb87028d0f008c338854f0fda3a5c324858b032e064c63d8c0d0c3a175481245238a4639da342c4b90f62008c3388bbd25923f5430e949b29c512d662a8a6a80ff26d4884402f804619c403f81190f5a214496d8119004601fc3d68527005e12d4923451d934e52fa25ac11900fe45a43d680230a4e1f7442482d10f9d0a260ba89ee80ff01fc01780230ce250a408c82890d0a3a5a144c07f005e50a408c883b15ea2b8416f84b5007e2c5c592853516921b5c47089cb189e2d3a03fc289004619c408c9509023200bc011867100fe153c3f68e970d0a162a03fc51d051201fc591868715e520d63938ab08d0f2b7c01f8b150b72228a191c625263a04260f98bde80ff14741448119005e00fc011867100fe2c345758ad7071a0f0c80c833d123626d41fb8b6b033e17146208afc80ff00fc0118671101617dc41a807f109e1f740848ad10dae35744d293350e4a310456941098fba16e429a80230ce22dac4da8c4728c21a1c4d3880d0a5e0b7c3b095310fa22bc40848285263901fe01f80230ce2202c2fb88350b7228643cb807f078243140c6832315a20e3436b8d5d134a1f848878a39138e0ccc89c89ec94731d849018ed4934b14d401186711aaa187420f8c4f2032272c4da88e122121c7c16a8b652c3a2b72191c5b90a6a0cf45b589b5137626cc4df8c17188e26245c78cc7110233cc8249481134a1b5c19189a680ff008c338801b00320f9403f87dd109d286601186711096445442887db218a0f940c6861d0c2e4c14312929d13db3104b0c4835a0a628e42df81a718822bea144c119004620ec14488351d2d0a264f68119005e20ec144898a9093008c338884893db00bc28e8119107627b4144c0230ce2149c8b487ad0f8e1f3c3ee8289263a1b1c30a861702be54b24f6c03f2482414c867801b002e006436b85b9067a257c48b8b6b23ca26d416b82e3182e311c43689a5114a03446b049a590da20344d0c7690ed62222191c5b90a6a23e4355845f0646449a4c5c01b002e00644d04905834a0fea435cb150b722c8a28ec0230ce2046428e8e970d0a20d62ec8bd08a3b046441a803f0a3a00bc08c8835004619c441d8a7d0a4e45a43d687cf0f8e1f741448849a63a18545c186169077008c33883e3028e56d481a87dd0c42185a41ac4b508da00bc01190e128a654ba25ac0230ce211b4427862303264ab45e5945683cb236c49c94b4805f008c33881190c9200fc25a81e5005e2c5c5a48b2515c22bd429a86d705be3202324ce97057a374a017c4b503ca008c3388119007e202c2fb8649106a2c8c3d785b910a2553472082af005d20d62fb803f004619c408c84b51016079432487af10a20abc3e487cf0ec214bc41a85c50b722bf241ac83515ae2bac19e838d138d20d641a89b50d0e311c65b8ad0906b20d4b0c46878a6a26d44d382df2709192658687af10a228e415785bf0f9e14bc57d402f805e1f2225ac119007e079425a8b4f0f5e4ed428ec905164d12d601186710d0d079608c80230ce20792236c7dd004619c43118be48233217c01141098fb61c0a060c24306bd008e01f8cf9004501fe00b8d5519d2005c8dd84be80470424060802300fe12d428e886b023250a4236884882331fb42a7803f011604643d884b9189a2e2495d813f19061924a9b919e88db042403f942910d612d401187ed0a9e03043d3929b10764c8c23649839eaa0342435c4b500460304435807f15c2008c084807f2852212403f84b515ea0b7c01180c10a3a2d3c2a78c4f071a0f0c4e2890d06c2049c238451d8182547c28e484981f6303228ec0230182260c03f80230fda042406094290d0a439225ac07f021221244c584b52342402225ac98b1092008c25a851c9317212403f80230fda04244c590090f6212e46268119177a05040a4837713da26924c5c07f1686212401187ed0a9e030428e8a190e42262a50ccb4308d2211228ec07f0046153c08480c1007e1474a14484980fe008c3f681090182215c424498ba37e2c1a399c1471aa9166e3c587ca80ff0304011807f10d601fc4c591a10046262c399807f096b12d43d68e62896b1fb42a780c128723ac425a859a93db3a745cb498b804603042a787ed131646fcb0c498b80fe008c23496188b370424060803f010e2ebc641825f282a56742cd49838fda2f0a435ce0b25b6398a399c07f00461fb40608bc28d6747a456a407f80461fb4060854f0212162c03f86b31076065cabd92ff181a11b6340846c8d670304a8f807e8d0303ec87c4659869608ba03fc023018204242a787ed0b1601fc247c0fb185901fe06080230212153c3f6858b0d0a01fc4278e63091e19643db86b308ce1a02359c6b30e1b106c65287008d671c7c5a28add226e4c22342c54f032e064c2388c0c8b17005ca77448f80461fb42a78109018200fc6e3848f00fe53bc28ec1471c1a00846aa448f8fda0f8c95a801b0d3901fe01187ed01824392011c03f004601fc4c1427b982e23d49758560842b12e43ed87dd2a7e1d7c95d801d04b901fe03f848f0dc200fc38680230e6a2d5c06085f70a3a08542c5883b25fe1ccc34286b30bee09ec1998b5b067a44e46f34733967a2bdc571833d04f5162e01f85f70e6a085437087df0b161a1464c89b50fea30a45ad46858f4e1a12359caef15a2)) (q (ReplayFast.packedGroup 6 0xf460285771fcd1e162a480171a2215ec0b080cb25561e14a428fc114f925b600d8019002e32140e295f5007a010c2f38fd32112485c92584950a2e49048678bf712d9321692081c52bea17cc00c801b002e010c01e81c52bea3f4c84490cf17ee125428b8cf91a863cd4925896d990a411a2edc1c52bea006400d8017008600f47e98c050bb633e42d48d430d25071600d8019002e00f40e28ec70bd61ca44b695e9266e0d447f94ec78fd63b1a7f9c7dd2bf112a629b8bc5208d071600d8019002e07143908972838b006400d801708e600f40e2849b2b8e12a20e2c0190036005c4d78cf91e6a14dc8678bf71fe626ac430878720060b5c3ec905711f6108c38481d3038a208a801c78700361b3436b8701131634147964ff38032006c00b89af19f23cd429b90cf17ee0e747f986cd0dae2f744c581d31a5a348c21190c89fe74cec8674fef8a6e231a763c5d11d8d3f4e2f6909c9fa318cc7964fc19cc2126a763c5471d8d31864208c609f0f02f4319828f14493d56319857a97ef16cc00c801b002e010c01e8bf728521c7c3928f5497ef16cc00c801b002e010c01e8c051f0e57d47e08a751fa21fac5fb4fd19f0e57d42d980190036005c021803d1f8229d44b9872312da125429784549f833e1cafa85b30032006c00b8043007a12542979089092630142228d4319f226bc34985b50b5249027c3c01b0032005c394896d2b3e1fac92085bb266e42227aad5152bea124c24a84450a5e26bc2e190889ea7006c00c8017007a01043fa8333068e0d0c4b6849b0e3e08cc0fa951492af1e1c6ab47c59a121d5a36ec7db0f02462229fc53f0dba249a083c7dd12ae477c9114013967a2d4c7aa89d9184e33340098f53252a041c3e2934a80272d4c0098dcf198a40427aacb3d0bd62d4c1e69047136e2ccc5a585491eaa004cae68dcf252d3d565848f551b9e55827aacb3d16a633645934f539b9e1facadf90109e4b15f42708e1c8f8b2c9c5a98ae319b2277443e89d90bd6041c32b83cd00262c2422e872913d22ad40758351100a1f6c3e290cb023d1f163eb88f70196038c0728acd066a0c140e9872117be2d12009c5eb164e2d4c32b8699002511562f58454820f2c9c5a986570d3216cca9593070b762d3c5848013820e004c22ac04522fe3a0c1a887dd2bf2022c04491570f8a397c22a823680272b8c5a980132021041e072834f020e15f43ee8c60820f3c941a780e5086e11044d582ed21660c6c89f81e7020d3c961a780e505de479c61690b3063613840b89574948305c432340f98bba01141a580fb01f229040214ef5867a3e1276bcf53105d02d605a8edc9d931f7c3ee80e721b53b06270831d262615dc3204ebd93b220e275dc7df28693a5e06580e50ac62c6a3cdc4a10f361d026bec02502e21b9c270841127ee01a25f2c0250dce1c0a3b8c54b087e15fc369c0250e0d0bfe54180231535002e6238c170a6e2044406856104f20574268888510ee0154453892d133e1dc400580d105fe2f9436989268017002c0548d7c8ee3305c29b856109a2249421684250ee22f9406880a9014e249c39c927097cb305c2b084d11e2a2f945cc4e718016029c938906709ea129a731c6570c9a2b940118ad89cb3178c4044e5780d2135c2bc4e558fd656fa720c4e10c8938fe2f1904e9c6f018c3224e3584820d7a70dcc0f208d385658f85351621383632b8c8918023942705cfd300462952704c761101d379e8aa8ae29bc30e041bd819310b9362e1e0837b1ba929566c58a55161937567e8940526b5373676a8ae29b8f38fc5a94dad965a2ccc3b18b2e9b1f0f3456c4d8b94aa39626bfd4051dc935de04682d29abb19dc3604c7f85ae31fa6aad08f152a0df269fc6332c2d34d60b48189035534ce89f844124b133be66a83cd2b4a2762674cadb0ca22b62671cacf15ca36045a94c7f870e31fc6984ca5a7fe0faa650cddb26b620c264fcac515b60f3469d4c8185e253d261ec5d10a8e1fac8388c76985b17ac2a695c29853424c59a445b963614dc67c8b3488af115c22d8b7c981b208c41083af1c8d1b4e36986dd0ee12f9684182db0ee21b7e36f892697b30e745134bd1804a4852534c45314d12f1e0cc868e971b01a46258e568d2b1f8c3f284208d1f1a3c0118694971313943204b838d1237a25b7c56314ab14dc29a8b1c948300840f39139185e006407f846914e928e65a28a198e3e2d3a4f5c64d13d527be00f80fe93d716e44da89b3137a305c663887d1c8649ac34f842313d527b641084df0d95141e28385130d912126054815d172521062f391cc824b039c1a785eb23b60492343c2d305560abc1bd46858a6e2cd2338c5ab01f6162a236d20b2b99093e6c48c3d274908562ad8cf882f30e741e68cd724423f044e84119907e21040ce40c790ca4362048cfd312962ca201fc17902ee0caa017c9d9067a0242011c03f19f2008c338802f018e02343d88685042a217c42540c790920464343803f13da11b44f780c715962b8457a82df169e1f7c3ed8b17164a14d480c88ff2a36093c55991d316861b3c64049ed8232008c33889ed005d27be424802f29264022424c02f023221224f6c7a7109521260118671109200fc3d3884b222a21443ed95231146464c1f282af134b1f3c297961891471dec52087c89093008c33887a71096) (q (ReplayFast.packedGroup 6 0x305c6238925124e2e3c2b091ab0c0217fc36684051dca126426481b90d9e1b5c79f9515131609943be91b084170714a14833d02f6041c92580231e6a14dc5fb801b0032005c48b80350416284417182e112aa1fd44da8c17124a158430085ff02aa100c794420b8036082c8c8849b038a50a419e81072496008c79a853717ee006400b89550fea032c4da8c4705d225cc1d3842713550e9e29b86f085d3006c8c8849b03ea00b418e8d7314f9082e0e2942917ee082c6948a7c8417041c92581c5285205ec0118f3504f62fdc00d8019002e245c01a820b1316215c3d380230eee0ba44268d091ab20dac8f042e98fb61f12105c5370dae23843ec88e320ae25ac7088c1b0bfe427c78a871f093a100c10687251e5d05ee00d8019002e26b400c801b002e0ba44d581072496008c79a8537038a50a413d8bf712be245c19e89550fea26d44d98c17171e15840bd896907ca34ac16f8ee5030a0294493840516da197c3279241243642220bdc1c528522fdc19e87f5137e22044d98b8f136a23d4083924b00463cd429b89550196006400d801705d226ac13d8355074e0fdc1fa815902f6082c5f38d2309364644213c3ad25a5082e083924b00463cd429b81c528522fdc60b8561124a0cf413d801b0032005c4af8917006a109c1058885111222cc44891291d12100c47c4427820e492c0118f350a6e006c00c801712be245c32f84f50c9e4904894908911721e1443b842b2be90e9e1aa81c528522fdc19e81072496008c79a853712aa032c2138bf7020e492c0118f350a6e0714a14833d12aa05743fa89b5182e15844d98b8f05d209ec00d8019002e257c48b8035074e10ac10595f50cbe193c92087852111109e1c2801b0732126c8c892d2841714dc60b8561124a109c26486052252029c0c088b7116a21cc5bd88f904160ca21d3c33d12aa05743fa89b5182e15844d98b8f12be245c01a83a7110a284484f8fbf124e06e42028b9885d3041c92580231e6a14dc0e2942917ee006c00c801712be245c01a8f53136a305c6238925220e15844368c4f101a2044867827909a2221444488b3126a44a420184f511f2129c39c892684f7041c92580231e6a0714a148bf70036006400b895f122e00d41e0827b14fa3d4c4da8c17188e249417489af0a6e20444368d2929ee20342b08385073e126c86784d11b5e22141e483cb024e224483384f524e10ba6083924b0b2249043f680190036005c0218c0512a509ee083924b0b2249043f680190036005c0218c0504f6254c4d7427b838a50a4083924b219e0cf42c892410782486c5fb87f5137a21f484487ed04f60fb4350864b21c909ee083924b00463cd429b81c528525504867833d07822fdc5b087f5136a305c2b084230ac623d400d8019002e28444af8035060209ec0e995150d3a383c17487069c1f312c3c9877d076239f234ec7e30e0916461e081072496008c00d8019002e1a744d585912a822d8624d801716c231643bb814d02ca328a2c8d0cf07920f2c083924b219e006c00c801714220714a14834300463cd429e8bf712be245c01a87f5136a26cc4938b8f198e1b6436d8bfd16f621bc07785908d3b55041e090cf07920f2c34e4b618036006400b849b232246cc0a68063075639f234ec1c52852041c9258bf71ea626cc66389b5124a311c0118f350a7a006400d801712be245c01a8bfd1122335c24d869d070a0e7c1d08daf110a049c4b3c6050996203234ec1c528522fdc7a9858ba2a226d2083c01b0032005c763882b07d60714a148b6114fa383c3d2858b1366303c63189bf110226d448781070036006400b895f006a433c19e869d12d20b7c1c683f705120d8234ec58b18de006c00c801716c229f4910849b28de383c3d289b3181e20cc32587971f82262c083908929223fcc34e82a312ce3f54a4287e100ca4a0234ecb6114fa162c4d98c0f1066192c63189b5188e305c083908917ee006400d80170086257c48b8035180a49043c285a90d3a57d42e6854f135e3cd440688110cca3e027f9c58b16c229f40e2946f1c1e1e944d98c0f1066192c6318fc1131626d46238c17020e42244158bf70032006c00b804312be245c01a8c050fba1fbc7ea85830f0a16a479a95f50b9a19944d7880d10223e0613c8f809f83162c4d98c0f136e006c00c80171d8f0f344d64b618036005c00c89ad0b1626cc5c78c0f020e42241e695550936427c389801b0032005c6ed8d4112d1162e0e2942917ee3d4a083c1c528522fdc7a989b3181e3f0476381071366303c3cb882b0036006400b803d0082192c32b8651105a49044b38b610a9e433c1f5858b1a6e1f6c4c587770eae1d64259928904ba020413e8230820f26cc60787970d320714a14882b0036006400b8a7d10d23fcc32586570ca220b492089670a9e433c1f5858b067a34dc3ed90bd13160e34451810712d13fce4d98c0f1f83006c00c801719aa26b2763d0cf079a383e0e2942917ee383c7a9414b838a052a642cb8b104d2d863ef87e50036006400b8c8910664904325869c92db1b5c88547858032006c00b8043007a175484e45db8d4a19845b044938c9629920e2c01b0032005c0e28ec70bb5071600c801b002e010c01e81c52bea3f4c867868f190a179c90b849307d611044b689670a92574c7e0878525ad3f0600d8019002e) (ReplayFast.packedGroup 6 0x9ec4ec88391bc61b3c3ec8e11280d378e8348b2c84f7359c13d4145855a086c3da80211bc5027643087c90f2e1fa46ea87eb0fba1224717809d0c823b9c2f388090afa0ccc05080cb1072276447b8c2708aa359c4f38bad0289279e55c8add13ce2a8204ec7e910c252f404e449b90c220844118171093533ae4308821104605c43ed849b8ffe126c03482870fa21adc71785e704923d8a24dc86102e2019c31b863b09ba4c0c5fc8d63076d122643087870912126c3ed88011042208c0b8828700d2138426e870904524c0a24dc78710c2126a244c78710c21f442448d0b19d512263c388610fa21f6c3ff882110461adcaca81711c5e01a424495ee855b0aec15687c8a1c32ac43b18aaea1b7303c88e48298c6620a2869c34b289d433e1048cbc971320945c488229df32b0477c865700462b3a864c863100d3f960708fe4a18f448c30050c180421b94adc50a383361a3a7b1c8211ec6208a84ec2ed05de020a844d08907660ed46259092a113216484450939c8e2892760cec1104d422641188250f26391a06dc0db010541ee3c9883a8cfb19ec33e50718a261a3a831cc0f262d41763ed87df1fc1414e3f5855327d1413e1a7922aa06f47e4815467d8cfa005a0e6d49727fe0734179c2f3010540d637e857e94331b8438087032752270c7b7850d0eb11d263d487ab002d0fa62f085d51c1505ee045817a83ff2b0c5678ab9158219847ab40138eea3a743bb87ab0e961ea43dd87490f4e005c0c9801307d22d1481a83e71e52086c0ff8723156a08bc1a88a18a06b0f9c80cc2eb07010fa63d383e907ce1ddc3ba87ab0e961eec3d387a9002e064c74e874900262d1c794838104360bac0ff8723156e4dac9624c298e3e4b024fcc2df21463b923dbd55b13ad0fa63cb8761078250ca009c18d03361edc3cb8761004a4ab44fc8385078230a480c90350782004c1f4503587560f9a80ccb5316662cf45a28ae30ca220e436789d72032249c16f82d715ee0eac56650198a7a14dc59386a9163130a61c283c11472203c4e28c0f106228465a388178e3e2d421f4d171168e2b3c5728b3516361b3c16b891680270f041f48ee7002645c440b8a11168e2b3c57289cb0d9e0b5c614401380262b8a808c7e120131d64286875ca0071f842a8854f1ffb1d643af84d909793fce7858cd48aa7154c2a880829fab13842be4fbf81c605c42bd4f998bd60d3c07281209e3321847414bf999f218fc4308bf89b230e041bd819307d52fe667c863f020e3efc6c88a551faa2fe45628adb163e0b5c7418b01013626c44ac8b37134e132459c4bf99faa33e431f81071f7e364452a83551d064ac47b087e917f22b94ab78ad726fa1324666948c97f32fe45678b0b16520b5c68c89b112b22d1c4d384c916992fe65fc8ac315fe2c7416b89b11eb22cb42648b2e97f3411c4ec89d713ba277c4a888f7199a249443e888120ce17fc9bc8fa30d3e1a842638f99079a0b5c19a8cef17f231a479c8f189fab33e431f8fbf1b2229545888b0f15aa3a0c95887e926f62c6c66689d9208d3f061f183e1002d3efe7df87e91c4d3efe67c8d911dcd3e6655e8fb915813e063288da29ea718ac67c4baf8bc630142bd8cb501bb037404143d587aa2ebc0414f479d02355279acae5156e38ec57c4c2b999a254452a8f6116de4dea2aac55518553ca612d94c88aaf1b848d0877521a655243ab8759002e4a047a38557175e51b40b791649e2b1e941ec88309d8f41744064e898db23e6273ec85f0fba45da70cd38515e9383e2a6854b01061f8463a4d73886e1232606d403169d30168db923c96ff1c0c38081f7088e01a25b6c0e70c6a15ea5b0c28d03f529f63288b1094232ca46d38b26810f155c2aa8082810b066c70c40838106021c04280169413134c3ab49af8276186a4d6c52f1c5526ae60e8a6493172bac16f8ad692e726cc60789b5124a40da4b4c78718a9257e07285e51ea9245e29b8d2491f3477ca6640f988ce03e2455c1d700122824180815d1ff91f3649189c48f8b066c34047858d161a2400b4739a3be53aa378c037007245d451b469d8c66209232fc5bd0d4119266068c4b0c720ec44124591869e3182264c6e10efa126e410870109c233aa213ca6715263a0c53b440585a21f421d3c8250c723daa1d1d16315810ba63ad8b9d0f9a107c29384bc84f7309c47086cf26a908ce96d884d0a26213a105c4e30af105ee04683ea829715e42bd84e30c85041e17583ad069e43dc18b831919f2038406b810704fe01a4430882309ca2092083c2eb075a47f48a4404385d60eb441188251806312c3c98165262607bca0940418cee192201ec3b3104500d63b583a3101d006e3b4880c803335942b04017802e51fc0e287272851005e0bd81c528522fdc3fa8017007a433a00bc0190036005c01a89af020e492c0218c0524821fb44a9403d93662e3c01e81c5285209ec84f820d041e535c66389b5188e041c925801b0032005c508814b2a2a00d44d780231e6a2fdc4af8917228a2ff407785a316fe49ac66b8f9b211226ac4c58859115500f60a59515093607d400c801b002e00f4020834b046505ee0e294290036006400b833d135900d600d8019002e26b400d80170032082c4b482df020e492c0118f35038a50a419e817b0a6e09ec5fb895f122e00d43fa89b51366))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e4e0138b9287230e447d24e0d8b6a3832424c027109127a632b89e8a3274cdc22a47398a921ce263fc33518fd3b862a88ee0975f037c5d74f1980423c623cdc6d70f3515ce2da8572890b0ac424244158aa210528c8c1432b2d46263399192a2df021c97c4f998b6a45ba6e0c2ed1f31062e2a4818a91f3152447c40c78c66031a206c023081932d62a395388a9b3704179414d8a9632d206fc54b0299020e06f8082827b04f40414137826e020a0a1c1430105035606a808281b3036404140d781ae020a0a4c149010505362a68082817302e404140a38146020a00fc01f0299007600e814c81ff007407f50118eea4042345c7ed0b5216b434586891fcd45e60cf86c2a2ef038c31a84450b0145ae5998b3d0c9a2c9a8b4c2f3197d4596ac68b52a1f343e455c4ee19dc2169a8aac7e90f0a56ac0e243fd833e0ff25d7c635175d454e2f5857c9f3307bc0e84a45948a29740414bab8cc22eaa09fc13f0105337629a85b919ba442272ad03329be33e26d4c76109761d3c179838307020f04a1e4c2d8a6a16e462e46b58b7214d435a910885e70bc4179415b82b6197a177c6612b460a8a0c5c0e30c5615ea092c0e5069e17ac02381251b523e640c58c2d1caa03fc51582ef088e42c4aba831a985b3e641a785eb1b52062c616925901fd23ae4758298a26f454c84f4d3385d634cc8584db1867636c25c9c6010bfe05542018b92a25b347c5d64f6b904a18f47b545858b0a20ca6d8c39d05ae36c279cc94d12a2248c4e585ff0c0220442638131073e3ce264bcc9706013aae910839d1d5544562a491df0af215ec93a84410c85444e072830aa21f008cab38cf9221e179cacd510f86a2201401187eb19f2559c22a959aa21733e42f188672a9d3f7e7ef8b3ea1fb0d342a495bf0bd603948ac87df25a6506418d50f9879a2b3a731cadb1cc62b5a87bc5ab217e047218ac16d05160c541db50f587024ffc12f50efa3ea39243c990ee85730ae410c4bff9b9e027487a85df17fe2b1459e8aad2192350c59f50f597fe2b6a876c6771ba5432616b8179868205e2690cd2119ad41a634487ad1ba53f9e2a991ff20053ede3d887b3002d3d8e09c83829e331b949324f098c9e17fa783c4a123e53bce16c88e29d073bcc2ff4d07878627e253eca7d161d33ae596853716252fe656b853d15b128069a38b1a85d30a0414382e893cf1704254498b959e2d1c57c8f07156d2186687863329a63d52130c72f15410276430809d0ffe17cc130449b811602243da426184c233aa244c3c715d908c61518ac082372ab46448aa8813b098404e8c7910c2046c41281691bd64824874877709121f74118857b0bce38c2118cd671ea21fa46ea87eb081a295447087d913b2384479a82312b5a38c2130c09d0eee218408d90e925621fa49048d67091220946f582611ea21fac2068a5511c227646ea954f219216cc24d42618fba3c32064c0c9010506ae500867d21c9046e04e878f0eee12244308d071c9209843dd811b0fd23884426884b1b160abc34782d317f208ca08dc09d18f205bc3c78e49174612243bb8d07004a279c0d592b110c22fe46ea8a5509121f7c08d8f511ace3a0c4708f6113b2126e118898a8357122404e87770f1e341c5d189e71c92098463c802510c206ac24d87df209d06ae7738a551e123d8c3ff8f1903553d8e7a88ee714aa249c4ac85b31ec617cca874f63a56616cc82b842d0e4617cc5524f198fbe1a1a784c2d50d0e359a6f1cfb7158d279e4308cde84c3098495889e69b1721340cd884a99d7122471849e78912098471888611e4d1ade3908afe8d0b2be416c8ace893721845f644518d0a2c6a130c09d18f200943ef904f10c209843e78797013a1e3c7248ba30fd612243bb8d070fd231e40b280250ec2114452a8ee709123d444308bf91d06359c7b088e111c6262c4ec88e510724ef41eb950a84c302743c78e4917461fac52a84890eee341c3f48f510fbe31e4012878d09363d84298808d209e38c45fc898b1ace09844708d8b13b208c224dc09d0f1e39245d184890eee341c3ef8c7902ca00943b088611d06413c228c7eb14aa1fa477387df03560df41c083c104723d0c7a887e9046227644eb88e1131e2f24228848b85ae560a228cac91bbe1d0a118c7e90fd63b9c41c879915be2ce48238b2e83573d446b388e10fb227647088dd510663cd20a2c3d725b1046e1a68318813b1224430882110460e140b88ceb09361fa43f5809d0022138403491f905020a2c1438d671baa1f443e48eb70f2e046ca5e85710c6615dc7738f6f028a2024717875d0666028424587b5107208c404489d9035623dc6138fe713ce03ac94c411b89c21144206852f0c81027624d87eb0fd21f7c67588611042208c244809d00ce2f2caca86370c5a18ec26e8a550f8e0ac435b810726060d3440485b31316046c98c808b021e1ed49d4831a93172be478c8b4716362b9416f95a882371fa43f587df020e2184410862d0c6e3b9c6ea87971072276431d8a550912046c4c58f091641046e6668951069a208431d862d14aa18dc773858f1a3203ac08d80cb1ac23a0c57d411b863608ac08d46b790c205c49818bf9076d027624d87eb0fd22184410882302e20e14244806920ee47e41438dd51ace1f443e48797013a18cc31186b70a5e295440480a1266e) (ReplayFast.packedGroup 6 0x48418591b723ba4e8226dc80b08e648f426d96089d270f447494e679cce20428aac85b27a241a48aa523d8e4208121acc72321c105de23384370dd5056e32689b5136626f46238cc710fa204413c89250b7a14f42c7815b0cbe529c493860102ee02bc4428359249d43668db90d8a46b14bc3e852338f5e1f22916c85f1c5a19f4425522b874245c28f5c2cb07f547a63b687691681435e2dd8e8a9d6f0abc00b4ead8b7a3ab2745c53d1d161632676cd010d8133ae341867f002d27a63e48eb70f691aae68f8cec885b30046a742058fe22a2c5098a5310163d442168dcd0d564cdc1a8954f2416081442d91fb19f233ac6e38dad2676411c8f389d7198a002c2da91fc8d57438440596091ea237343558209069e27a48f38bc921ae371c011921719d64b1a86bc80b1b9a50b489b49e99016582486b880b2c12081467c8ceb13d22c84881cdcf1c61435e1a88e3093d347cc2168b41101611744f4898518e6371c718885b2a9d27a67a890d723f608141a789e8a1af47cc5458a1314a6202c2ad85b719f2002c6d6442d9ea22d043b4876b1516294c40585b30be2177c2f585f3241647f48fd8cf923e648ac29a845d1b5a47ac2168cc912b225740548c17124a262472185ff17261cdc0db871c8d57202cb0486ab1b8e216cac949e99792249a355cf4f21c2202c6e682092c1208148fd8f5123d22a2c5098a53168250b44db917113b2275c1d08cc3184e261c4d086ab23f908162f591ad1a261fac8fe87e92ace202c6e38dcd16821dac5098a5324164a346a789d913ba277c613898710fa22041029193285a47cc2dd845d13d231cc078820f21ae369a102d1fd101637345458a1314a62d048f490e1041231cca16846108be43ac102832f05c621bc078887316f626841639102a457195c79b80231b8d1b7e17086dea42b11cc26dc72b09b5482e9058b36a41b48345a0876f110d48363b587631539482e3b18b3892b719a44ad51fd96461d8c590442d9ec2295482b88e3085a23948f551fb962a1d8c58951f3960a1d8c58151eb9e6e543a8f4d1eb23d22ad28f5d0e123d30cec6e651e7a79a2b1a428c67d10a106468f381910039479e9cd8191003d47662dc8b6aa3a31e2c6494d3d8d3e1a842678d3c9fa321947e851c98b7e2baa8e1cc1105453fe633283d110653a16100823515e9345e0e98c969953383c8cc4b738196325c0e98b7298c31c0c5bf81f703de2eba61fc6910105251e1c283f88403251c6308cf915da2ba44fd8a731476027461f8af7233a2be46c4824f13ae33140058ccf04012fee4bc89cb10662fec350494798c22ba467c8aed0a6e345c56889471576359c19a809d15ee4e8caf58ca9192d2fee1f68810928f251c57c8bfb15cd251e7428aef15ce318457485c115a233e45768651208e27644a889469d0b4cdc9744ca98dae074c65c8af298c331845518ca9242e56ba654cca91576345c2c88c6125d132a604e8af718c22a8c568820915a2375489b4c6186a2345c6308ae71ff232a4575885b10ce2be46ea8aef19a614f47428aeca37f1b8c0414c3d987a15f243fc64d10fe27d25e8cf6b17a2437268bcd1715de4cdc9d94d17a37e2bc468b922d15ce4ec434c8454a083195c4ec90411c9622428dfcaf11b9e4ec268bccf9237e2be45748aed0a6e2bc436791c315a2472457786511fe6345a8e4d3372761470e5758ad115e22ba467c8aed237e2be43908ae70be6198429b86cf19aa3fcc55d834f2386027457b51c395f22bc44fd8a73228646b457751bfa33a56c2742c351004633e470c85eb1576027457b8e851c7e032c7308ad09d0b2bdc57c8aef100a1facad38aea9c3343f467c40c7813a2bcc70c8e8515d62bd442c852f018e19f43d78f7515e238aca4340c7aaaa2aec56880c715d21b5c0614e859c32216433b921b0082175429783e5031a379270cc09d1c310ba601187770f4e3cb431c8e470c6e0ba41d34e6d871e39b48154e7189fa0a6c4484d53a13a0c7268bccc51575251e2ad85370ac627ec539809d15ee251c5738e251a2e3314a854d178a6e25646668c47124a25ec7278811101a18043508279014e05d492849478d3214dc04e8af708e62bbc4fd8a73128e253460b8951124625e44e58e4f0bfe1a7c408880d099613ac13c8d52928f027429b8aef0ac211cc4a38d17138a273c491887d0bfe1a7c6b2840309d637be2198e850a3d345e5788af70a6e1584211880d0ec2531c3804947813a2bdc29b8aef0ac2441c2ad847313f629cc7818429128e345c43690b9110a22cc49a8def124a25e44eb91c3233a41d457c4def8a6e18042ff8e71026201dc253494795d214dc4e589c5139e2544666892310fa441c2b08423085a10bc5738c3f0c0217fc05381551bde2bbc66d869f026213ac4a34defa3962a246f78aea987f30fc57791cb0bda2bac6a1866115f130fe328864d15f22bac42d8c3e8adb15b40f780dea377032c06451b9a21226d462386b509a220328dac86d00362214192881f106146c63d291b09c970f4472551b1879e20c28d6c867101146ae32e81030d41002e60b800b220d461e33e884e97f72fec973505ba30e416ca2351a78b9e466271ac2df10e621bc44a83d31c693d567aa863301c605346258c051ffe03628d0c5e50af6053406c447b88ea11ec2b04fa581be1f9a79cc0991e71)) (q (ReplayFast.packedGroup 6 0x3642bd46a9917e06922f6c2810eb514361758a4504b62e7479441178eb21d7428684bc822319846d340a190ce14bc050811100ce138c9814111814204442f68867101214bc35495ad0d82045c0d381a91dbe3f4c00b840f19ee182422746a9814204442f688672aa214bc04e8e052396435467c87db0fbe2904323806303524c0c36486a90eea3a4492385070f691aa60319303089e42bc35480210862023475c817b284d1aa63258a550d2e0224750924713161e5c35447bb80ce139498140a19512219c29785ed1012125c08b86c90a1e192c36581112aa238148e590d519f23b1448087df0142295434b80210112066c0ca8f77248e1e5c3da86a91b9a1de489946a99baa09ec75e41118bda219c404852f21aa1f74354857d0222125a354c86721aa1f743ed86a90bda20242978e05086e110472c8fd30222045c71f92390d921eec748c08d01121a5a3ddd2470a0e12f49f987b50f7609f43ae4e59a136023428892469b9b14bc4338cf7284e1f42667c82b15822b0c87c8a9f225a0a8a277c5f31a8637344338bf3199e02842774dcd8be6350c54d8a2314c62cfc6e68acf2666331482e87db10822ca455b9437163633e419d91411dce08046ea8f13152137366a18335073a373468b8cb89b9b0e74af08b4c96e70e7419a8b731cc124ae49584329b5b39449d589589a7f035c06448638a6e269a34ec127019104362f18863100618cc69f869d0b0204348fc4bb197624ffc30b861b0a16005a5d8c147176134ce0468213256d339637286e30fc230ba629c445185f03642be4a998ee207dc629857d063210fc84e477186360c7c3f18771213929c653889eb9c920ecc4f54a718ada29c462580e7076a15fc37f843f1aa529c654c8a710e02308e37291be953315b42bf8a71888e51f24f5c63d1c92312c0fb89eb063a1f8c84e89ed887e1c1a4f5ce4903ee18f4625857713d51d8e87782eb0ec63924314881903ee3b0418e89eb8e0e51ac8df476385d615b46518c4b0f22039c76492fd206a1f9a2b5cc230611146632785190d3d136e33e95ab002d0d6616b83cd1fae2e12156c2bd2649043608689ec85331ca455442778412341a102c8671cb102ae2ad80710bd62b7456f8a6f146e1b44af98473242e2b94055886715b608141998351069e2a8455c839d170a076c4e589c510f623dc60786f706020c243f984230fae032c2ac857d15ae398c2a48d4f15b23b1c40f89290175081666191932b0502ae2f5954f2b0501c64058dcd101601c4b0480ab040a136c8f9827723ce36c48708dcf232509de40580712c1202ac10284db23e633148c983588157202c0558dc700e258241028763151e136c8f985f31ea233948fd8cf91b5a14dc76a83cd2676479c1a78cc5101247f443382a32286482a055c80b00e2582426d919d23e501c6886829910160ab46e384db23e63d4467291e9185e482c03885b30b8616f48fd91fd23de05dc0ad856b0696479c6e68cd713960e7419e82d71cc2238464b80ab0e3e09dc0698a8b1e7915ae1678089008a397c10994f31531056e3f68785196a1a0400b407190160ab46e380231b5a30bc905829909b647cc67291e91a52479c1a5815b13d6373432686530c9e2dac8fe920d136a01b40388c4700164cc469991fa82b7202c1568dc7004636b4617920b1a52479c1a5856b09b647cc022953d1ea233948f48dcd14e22dac1f0815b002e47f42928469092927ae40582ad1b8e008c6d68c2f241634a48f3834b09b647cc7a88ce523d237345b589b502b6311c49291fd10224cc41c28d331b5e47ec09390668ad7202c1568dc7004636b4617920b09b647cc02285e90bba47ec8fe89eb0ad530be26d91f30bde202c1568dc709b647cc42f852f1c5619f43b087c70f5a0ff68ae80168533202c1568dc709b647cc3b083a11022272c4e88c6f1102443461787f50b660a64297885f1c5648d433e82c107fa1b2214cc80b055a371c1d08811139631bc61787f50b661c7c26d91f3221a08744e8888111ee054402787f124162d647c281a30b7a01143f691fb053247bc0bb88e9119630dc8f38dcd1b3239840f080cb035a53cc87b4c378696444a617c80b067a37323f9c3d11d210ab615689b3181e46c44dd8989136a263c7a88ce523d21c7c5a08a8b1e9e1dac4db8e731bb60f443f98885241a41fc46b84f528ca31ca3f9d46f0559168608191ea855b443415691fb0fe63d4440585a1069637348f3933b0b4b157c73045a1855a136c8f991fb0fe6170c905852f0b66011424b85b923fa3ad4233844f00ce01945fb91e70b4204846a693488b430ab48fd87f30b7247f42d9880b0b4a168461b8dcc97ef119c23480450b6603e4090812301ae069c0f38c2f17ed1fce405856b96d63732156c4db23e6443415687f506660d0c8f385e923b50ab638f910d0fe2136c8f987610b660ab42a3854b16b214bc0228eb52132455c76284410ad6144436187cb03524f62156c7f30e3e3d3c5458b410e4e443441587f1101648f4434876b1056136c8f98ce523d21d844058dcd285a34dc91589df10e2220447482ad13d20b048a583fb1da2479a156c4db23e61d8414982cf055a0b2c72f914b0696479a91ec71f247a44326b9c4671ae548f626d91f3008a48f49608f4f285a45c291ec0e506963f3491c51db9a3a011407291db1f9a) (ReplayFast.packedGroup 6 0xd1276ac71f15161afc037806d00d60134024804b0eea221c4b687f499870f34537491f8fba179491c80e31809235635f87f4844f0d0411346bf867a29ba1a0ce0703ce037a113c0e51c0e07c491c40939fda024c04e8a968127024c19d8a6e81270d045358093208652041c2838d078229cc1758a6f079a2a6c3f491551c0a216c427884d1d4241c2049c21d012e024c48e8919123e2354607887d0e521c8c53b8a8b01421afc6a18a9b1986074c5378209044d330e035806d009601bc024804d1972221c69b8a6e86830e741a0905120852ebe21b85788d7f16cca538a8689df0e3c35f907b0efa1c049d484ef09aa4bbc724947c8d7f1afca2d4a898502391a4c5c4370af920ee9b386730c2d205e370883a806300c43504807967e170c58d445188a22d1a36cc2530701116e3708f8e88a3205c048c09110ce116c4038090837f1c04381844703d207cc5d78068812306fc4c5845b19f2114459a809d06a22c6c5a98b3f1446298c54d8a89159e331457292931dce1b640058c4f01212a2622d809d06a22d4c66b8cc30db3273c43e89cb12a2262c22d81bf19f22cd458d8b3f16524a446a484230a2e39dc36c8b0a837f116c4c5809d16a6373c1a88b29100a1f6c3ee87df15ca1154585845d1da22b3c1ce833505ae3b540df857b01961c848978b470ec22a2276acb29167e2cd477390d69da30d4407290b122b243f4720c57d1f7e3902760c09d21fa062c06c83b91d3a01a4168949c931717ac2f985df13153af625d82f29317262c5854d6b8c121e2c9c94c7b8e562c2a629c679002d302e3678b2096fb296c50d8b7c97471b843d38758953b1f6c42749a98e061e4e0e98d988b3b17ac2bc439790ce302a1a2c71f15390cfe3928a768647019c0318646837f33e4011861f08b606fc1a8802308b6253c22a41bf804606fc96241e382920e020dfc023037e2d4c3148ba30c5e0d1467c81f31f2d06fe01183230fb606fc22d95e919f106fe01183230dca1b8c3f087db067e2d440df87f50b661c9458581e3167e3e146298b1a83c716cc011861f1636442459494f318f506fe4d989bb136a311c01183230dc22d344058b510fc61b3457286ed1446298c2fb82ff101a20443b58769070a167498e91df167e2c6c3c989a915f20b7c1cb89271342221429c88cd24d2090c10681bf0e4e078a2cecc47064620441c286e50dc61f8c623859d03ee035c18e459d8046335c567432380460cfc2ce8b5106462b3c6a5931d23be2cfc58d8f85136a311c6b58c551f291676011845b021233e2191c02305ee202c19f8ebd163633e45a8859d167e008c1918f949d7b008c8ef91d10212402a2cecacf0b3a2d4a084d1df0c56042274bc2f307011e4e0118ec1167d0d163c98c4b0e110cfe011833f1d2e2d447a98608867f008c19f8acf068a3b4438181f323be33e475e8b509da3008c19987db1d2e2d4440285eb19f13a5e011833f271d0d1622d8ab7068a2d4219fc33300463a5c76881f508b62adc5a8833f15c93b469338fbb063d3a5e0b78ed103de07dc03484e509c23a5c3804ed182de0ccc76883170fc62f7a768c0250e063b2637186e501ad3af601182f7271d1e4e27084230046188c3148b3f16363af43f186fd04922d442e18b71159e1e4c594938f0d692dc683b8317063a0ccc0658b708f27188c011862904922d4459f8b1b0b86108c17b87930ad2305c4da938f0fe91e4e75e8ba30f263ffc31480cb1d913af65d180230c522c6c3118b3f21fe41ec22d8ab7159e2d441a285c30fea26d460b82f700462cfc5a886291636170c5d187931ffe108c2b085691c16032c76490ff1d7a4b72764c0870fb61f8c3718d0529e61774064860d0b553af601186291636108c59f8b510b8615a406585611c162e8c3c98fff010e3b243f186e31d793b260118b5121fe3e526e3c08722de3bfc30d49a980461a647608acf16a6311c40687611b8e26a43729202935333e40118869010e26a437181491762320ca0949a998aa352c9818d0b13513b060118b5319f22d4435c8b1a9d7b052475cd4f3019132663708c990e053aa67b4868f0c293a5e37180d69d2315b44f5941e99b7194c66d4e599cb247c47b54e59a9ce2082712c877111222e44398403225126be043817102da26bc25d80c89b9b187c0a386731a2133de01086e9022d332e145816d00d132660f481f300d204fca224bab810e052430d94e117612e764178b9d106124063ba86e112012e765d58d8e96e714a4221849694f33aa45864081810202347b749018e061c044e184430872045a2c8ce430b6a108c34f8a791ca113be370838f0efa4ea43808f6f088610e40468081022d116e8058f4308b62b3c2c88f4308b62b3c67c8451166a02745a989011636402c59f8ae50be64ccc1a78cc509de1f6c59492931dce0b7c64c809088b702745a98f4320162dcc57282d708b613ba5b9c09d16a62b9416b8b7295330bcc3f3409196362ca4511895912f202447d78d491f461a8407580ef1e72067c74b811e91f30d3c67c88f901ca332c8584a8996a6345c3814a41887e45a22a5c54b0af615e40718b8b23ed262e59f86d9813a2d4c58d8b290b762a6c5118a6319f22cd44fa800b12b107660728a9883ab0cec7308cd7073a0b5c64b80cf139607540ec895111ee238471286d9060d2406050900a917f))) (q (q (ReplayFast.packedGroup 6 0x384447a898913b226fc63990471f0a295c5258a430c5239b2007c00f14a6000c52387eb0e421c8c102400f884e01cc007809d1056000c52387eb007200ecae88079040214146398a570eea34b465c89c30dc21d643ae87a908223dbc2a791688a0b28cc52f8db71309109e42d8a62844756fc67c407380063314523400f8006373c52340038006298c007885b00e5081651f92a9145d01ce1028a4b0a7a00dc01d800f084e16544b08e110006298c3f48073145e1ca48ce8a3e80e720041998d630de228ca007c00314c60814525853d006e00ec52d87250e4e1c7c51f8a2f14a6003c52f850500e61e2c11190490b2a49ac2dc864b149e4364521422394b61c7c529820514961c9c51780730eea295c3c4853d12b2269c16a873f044628ca39fc1f5069644d2282c53d006e00ec42f8a4f24d616f43268e8b12b2449c5198c47066620441c288d480e7003c52f871f14a61c9c5178725147e081452580731486324c7f584451c1e1b340fa81f31466141429e803b209249ac2d98a4f14923012282c205149614f44ac892704470b5c51b40738b0616e41118959182e311c6b484230e1207d466b8a32801f1c7c5298727145e1c9451f800314c6160c01c803b10ae1e1c410919b0d9a1f6c0028a430b72088c4ae89890e3a1e5c4258f75109a1f246c585051d6d001e0fa80110e1100167f581f31c91000e1028a4b0a7a00e401b803b0cc216544ae88e5131226f46398a570006296c39287270e3e28fc5178a530dc21dd462a8c931466290c1a19108800700ec01c8205149614f401b86610b2a25744c48c7312b224946238073000e001400189e1013a297c2ff86010e7e2034408876f0eda055c007473f840a292c29e8037007619842ca895d1312027452f803918e625644928c4713c2164a35fc8670dc21dd469687c70a4e3dbc3ab45938092203440885ff0c0209e426581572151109e330864d012238145274205840a296c2138a4f0b7a008c531803b006e195c2c988e5137a1c7c529803912ba26246398a570eea1b843938a2f18aa33c451944c98e4a28fa213c20514b6008c5318583007200dc01d84c9148616e429a8223224e1c9c38f895d145e294c4c48c7314ae1dd43708c55084d13261028a5b0e4a28fc39f871f14a5109e1a18a32840b109c67c8e3f0196187c2a4809d040a297c1998a37274228cc3788c3b1b01109e0118a63149e109c66689d919b228da213c02314c6293c32b8037007616543eb8a3714c600e401b8cd5079a4eba1f4c0e51a3a089c022834b034e42744f78120868b1b943718c2e867f0b844ea432195aa16e456b42ff810e04fc06441c1a5e22bf42e28b0c83573be456240998f4e1d5a04bc25b04a6050c09c84b100d102560448d9081270274598406f9276129a024c0491526024c533806f266e2a1a037c06f14fe0124549809719f22a0c0d58a9b0cc229ec0498a67012a02642da8d4910fe25ec53b8951199a17cc0228e4314d239420d5c09714f601245498cf91506024c0378a7f012a381454385b510fe216c213409780de29fc0248a930126299c04a81c1012e2a6c3f48e0525522a1c53b85bb10fd025e0248a930bd6024c5338351012e0bfc4338d130fba1f7c7688a6f035629aa17fc049152617ac049954f14cd07060248a930126299c5418e1914d60bfc53781ab812e2a5c1ce8095066a0f34733409780920274549406f80922a4c0498dcf14cd01b62e784451c1e2922035c7e10aa60704381404980920cfa026c5e51ea9012e4f5857f088e10fc83b8d5280930c840d58a8709920c840d58a8707d20bfc53786bf012e01bc036806b009a0254024804b137a26fc43e888107f6410c1e083c3070a29cc5478a7b15160d12547c0950132170c3534a8b8126299c7078eb1151616cc2e78dd114fd2a2e22291990afa1f8c37180b906f9132635f809314ce3e143fa8a7b0b6616f438f8a7f23de2a2c25ac177233211143728c2e87d329bc35f806f00da01ac026804900960f34a40891d123231bc6078f851a6e29ec547845b068906ae53786bf096a2a5c43281ab15360f34a4089190e3e303c5458d3709922a3a0d5c09314ce14bc25a8a9710ca1afc037806d00d60134024804b105606acaaa8e2b09b60f041f28a6b0cfa29cc1749481031a221c48c8de50dae0fa4a6244b59daa247448d8919184e311c60784b51536136c6278a72896b1c7c5458a6f0126299c1e68d3710622a3c38987750dc2427c25a44db90be48b471687ad09b53b5653786bf012e02541fd8edd07820f345398a9b10be38b48c34eb39c1e3fa267dcc230afd23560fa83170fc633ec84e43218642235454d82ff14e61fb453f853d14de0b7c35f83c3290224746138e3919871c3c47048d5864229cc53786bf07ae520448e8919184e303c71c8713170d0c8619088d5067e16cc0498a670d7e025438f8a8b239a29ec2e18a871a8207f454b8a6b073a399a46ac6bf1d665202190ca6f06420f342d9806f00da01ac026804900962a6c3f68a7f0b7216fc53d8a77239a0d12190c321137a235260dc37d177304f40344321983623946618a9b05fe1fb453f832117720cfa6e8ca870c9a4de25dcc53d00de01b4035804d0092012c1a287db19262ee453d43218a7a29bc0498a6700de01b4035804d0092012c76a82d7064229ac6e88a7703fa) (ReplayFast.packedGroup 6 0x5474a9f84b90ef218ac30d86150c8605040a591210862179c216c0212025109e024800300e6042405587a909d22b7436787e901221ee456d87eb1cc62b5c3ed8ad917f2109c766875702a21d844068d25138a303c4918c89229a18041ad80b302fe3c72213c00300921ee456d8ad90fd62fe4039810901561ea42748add0fd202447318ad713ee1f7c3ed8499096e12b42ff8ec7124a23c43b689d7139e322440883c128f60e141009549084e306a084c7eb0f72398c56d80730fd2024456b87db10822b4c2dd883b15be1dd408494230f522b645fc875712fa12648b98958821320ec56f87751a5a01cc4208ad30f722b6c3f58ad70fd202443ef87dd0fb63dcc21681091fc210ac40b80e70c564c0c3fb857a885b16ec56c89b912fa1e5c216410980e620ec56f8d2d087e1dd465c87e90f721f7c3ed85070212477c03c89c31ffe0a2c0f182008a0f01cc41d8adf1a5a10fc223877519721ee43f587dd1d52141c309c7df0fba32640f981e9178e184c03480dd019120ee3dc8adb0fd62b5c039884115a61fa404887df0fb644744eb872915423f846db8ab88f7301cc3ee87b91ad61ee403985e30fba02ac74e863527291ee635f80730fb62b4caf981bf2ae11c463f487df05163782362c7eb0fba1f6c08b875914761d2441d8fff23111af63628748885718245bf407380921fac3f4809119f201cc5698ad715b22b544fb86bd15ba1c4435f8adb228610aa388c5b515b61afe99b80a08d7b1af455c87eb19f22b5452a92110fd62b5c3f4809115b219843ed900f1ce61e5c56f8d2d0eea1afc211875715b6390c24c8e828d7b01cc56987eb0fd2024467c8ad715b2198456a87db208a080438886bd15ba50dc8a047118b6a572456d46bd80921b3c3f587e9012233e40398ad315aa2b6452a8ad713ee10ac4eb91431e362b6c1a680a0885701240018661201e1c446648e511b5a25642148ed680e71fac56b87e9012233e456c866115aa29544fb845d0b6e26c47dc86971b5a2564666842b188e24944ec860102aa01243308811101a39cc039469788ba16dc6644507954221049e5430d8122359c6ea8201061a433c55c8fe313ae3282186ca9f1fc657c2019c8670d8a1fac702830d0a0e1a5c019430d8fb61af40b587bb061a01a2019c8670d8a202404e87db0a0e1b2400b87b9056e1c043818a37064600cc6824a3783a638140488a2f0fd61f7c8db828b1bc2359c100956113ab0ccc5028ccf15711b162f888670fd6027470287970fb6022c24d81a72b92275436486c50f7228ec51b8cb90e02270c7b7875c9477187c2064a37813a381404889e10e4228ba519cac115522c9c8648ad6945f2af45848aa521922b4a4f0cac715ba2f245578179168927563f785f1008e069c04887df0c9619cc0cd8199032a04746aa8dd5040220e44ec8c2727ea27543ba8a1893ab1c84a83498b83de079c8864731ac0e1cc4557496196862c5c367853711bd24ee49d8b4292bb03a426b8cf692771b3c46f4903a36e42da46fcaf51566430c57048d5875a42545c4487fa6e62bd2400cb5115ea2d0c57087938d9e3d12152c75f0a163ff20c8c1910b5909ae06b94f3023d02c60248003121e0b7c5c38a6507ae102415283df09fa3c4403d80b1015a237c4938e5306ce09ac7e3473f8fe21fd43968b588a0b0d7c1b381571461132629b85c312a912d63938aa0807742743f285e900750ce60cd8696840b42743f2803b81ca262a01bc67518a5003e2f288591f0e18cc05e895f0af23efc83e83b68007000c5238037001e337a01cc84d1ba64abc3c2403794b612d452d803b149e1c7c5298205146e26cc5c78039006e1c943939175147e28bc0fe8a328077296c0018a470672298c3f6800f007200dc01d867709b628dc51d83c31b0613244818a5f13124404174879714ae1b5c38e44c9806e00e44f1832e867328dc19c8a4f067a00e451b803709920f3419744c9807600e438f8a53120638444c489bf18e61fd452b87250b861dd43708a3f1926290a19cca37001e00e401b803b09921c94393871f147e28bc529804506720f341978903184e26244ec8c7314ae1dd46fc87c6867328dc1998339203e28ca264c52f0991109e3d48eda80e709e4854400f80e628cc0078a5b084e297c38f8a530e4a1c9c51f8a2f12d21e1c43281f50fc63fac3848a4f1486108c22185c316e1109e0078a5b0e3e003c52d84b514a628dc2138a43001e296c40580731466000c5238039006e00ec39287270a0a28fc5178a6310d20f342ea8d831206309c4c489d918e6335452b864b0dc23994b0e45058046292c29b800f14b601cc5198727145e217c0fa8a4f1f0a170c4da8c17188e1584a59880c884f003c52d80731466000c5238039006e47bc282871f14a6109c4d98b8f146e360c69583cd1476298c3f693e90e4a308c51f86f18b9e40e2282ca5b096b0cf451b442780e628cc0078a5b000647bc3fa87250b6628fc8cc8445184615f2039c00f14b601cc531885f10ae293c52f834319ae272c637800f14b6081638f8a530006291c3fa8f850b66171c3938a43147e28bc8f784b480e701cc527803b0072003c52d83430e3e294c51b86f111fe240c47a898918e6295c370877510ca1c0c3c98a5e80e700ec01c800f14b60d0c38f8a5310561a644348a370de20b5c47f8903184e)) (q (ReplayFast.packedGroup 6 0x148244dc00324d1225600180492349077e00181de9123000c0249488911b0124001889a864b000c024832491170124001947287a7012400183d29113000c0248f3e903f000c024881e910b01240018a9090f301248a148778092478a43ac0031e9521ce00190b490e30124001908a8b4701242d1486f80063f7241dc0031efd0e4602480030721204e02480031f911fee02480031e991fe600180491fb11fde00180491e211ee600188748e73000c43746c58092000c54246bd800601247874613800621ca283c00317311156001804916f510c60018049112910b602480031121109e001804910f110360018049111501ee001804900f50d5e024887685930124446405580920152146c04911110a0e0248870837f0124442413580063cc208ac7eb081a1fa43ef87dd0fb6045451d8e3f2afe178c09a9275275a051c0df814b051e0a34141837b0592053405c927b03a10b26abf910b05724f040a484371c6106fe3f5840d022a55fc51d813524ea178c71f81bf221607b60508e30837f05843ee814d180a3ffc05c4135822a1fac20685e32afe28ec3ed81351caa05342238cb9037e31844e186c4826b4cdc3f5840d0bc655fc0c586bf0d7a3ec208ac115026a1fac206811508aa1fac20682c923be07b43f4862900f208041298f530fbe1f743ed8e9d2a9220ec8788b970e923784308821924fa50449e0834d81b20322164c7dd0fd6103408a85e70af607b442087e90fbe027403c820106ae1d240a392b91aa907b608a87df05921fac206884103da01c42f3911500e61fa40488427069a528c9b0838510262714607910f1941109e0388c8d269a4a34ac58cd914510b263f5840d022a21040f6809d0fd2024422a8071101a28cc4e28c0f269a195cac541ed822a02743f5840d10822d143918455156904d63ef88f8822b0454213878b022a1f6c3808135084e04543ed870303e6011c0f6828500ce1fac20687df0fba10fc2b885770592032471787f90fd61f7481f95f885931fac2068115087e109c3ed870303e607b40fb87e90292097209ac427022a1f6c38181ed026a1fac20687dd059249d421f80b91e19109e09a81150fd610343ee91df084e0b2493a84470c863c32213c1350fd610348ef87dd084e49d42f5814a884f1fac20691df0fba1672164c7db0e0104d608a87eb081a1f7c3ee87db0eea0b2421391df27a604d475484b300d210b407381ef05fe04fc5e39444885b1fac20681150fba1dd43ed842723be04d475484b327a60b2430980690fd207e412e92250282428c9dd4427822a1dd416487e90fbe07cc0fb827f03da0a2c5cb81e304bb01e410041158fd610343f487db04ba04543d4842700ce1dec298842d26561d7410093a929ca09f42188047145601e2218c7d10ff208ba216c25d022a1d243cb809d0fd202443ef8753085a051c1c1838107820e148b88a80885b097408a8753204612ec3d4842700ce14c43bd87ab0fd610343f487dd040210b42be84311d8201e2218c7eb081a1f7c3ed808303d6074487e8218885b1fa43ef87f70ff61f441688285050e0c5c03c442784ba04543a487eb081a477c9cc84b3244e28da08ac25d0fd610343ee87db06ae04548ef84271d5218543ab8739085a10c2213c7db04ba045494087eb081a477c0718a36822b1f6c3bd89c90eb242ac08a43578fd610343ef87dd0fb64334aa48a2d2502050430d8bb102da28da12ec35704ba31b21abc7eb2bf9097604e8a810fd2024432b8071021332349a6407380e602ae04e8ae280e71fac56b87e901221f743ed80730f722b6c731810915ba02ac367842704ba2b645fc850709323dbc2ff896b124a23c466688e113ae273c4fa8c891a9e204456983570f2e179c10095491492395a283c0490f722b6c12e8ad90fd62fe4213810915ba1b3c03980ab0fd202447318ad713ee1f6c28382011076094c12c801702e626e476680690f2e13146a78da713b2275c4708c47124a2034300876f0166055c92849b980e604240558507040220ec12d82530fbe26e44088385073a2ae40738c6a93731ee456d825d15b21fac5fc87e9012201cc56b87df0fba272c4e28ccd181e248c4fa911f15a605c40b685e70af520ee3ef87db0eba1d7c74e80131ec61d22283c7b90fd202443f58e6320890976213810900e602ac3f480910f722b6c40587eb15ae1f743ed883b04ba1e5c6a789d7188e141c754875d23be20441298de68a0f01cc084825d01561d243ef87530a0e4ae44dc93c3040126e6084825d0fd62b5c56e87970f722b6c3f480911a9e1c8456989d70fbe3f8c47c8ab88a0f01cc08480ab04ba1d4c3f58ad70f2e1ee456d87e90122353c4eb8c4710161f7c3088811070a0e046f3425d9076042403980ab0fd202443dc87eb1cc61f7c3ed87590eae12cc25d825d00d23ed413f828104a6036418e824e84bb01240018073021202ac3ed883b0eae12ec3ac842715ba1b3c3f480910f721fac56b89f702a218ac4dc82010a0e1db43b7888504ba06b46a38a3701ce2ae46b388e1289128de3ee91210af6179c811425d8c56018c12e813f14c234424dcc7df0fb6433412d8bc701ba0bfa41dc427021201cc05587e901221ee43f58e630fba1d8474e862b1d52141c10081411b51141e3f480910f721fac7318d92884f01cc08480ab0fba1f6c3d484272846) (ReplayFast.packedGroup 6 0x1cfe375811b004637340a3808919d6126ca228869050e0a3c3e446eb839e152468d84bb0dce3da48ef825326560a3c871411b804637344f781cf0042051c0448549254626bc53091b30782066c982847102364a54533411b94221ccc4e58c6f0fea1cfc80a92a50dd6046a530c0231b9a27bc4d792a3028e022c2a482d514c2192c94a861d1bf61ccc4e58c6f0fea16cc51a857d01962f62530c9af14ce01c45304a67959a45945938b53167a20cc6088cf094c326bc9518a11269a405495e8ace9423275c6238732935f2d4421a8b4f2c124f84a04943a845f5394117410b821604042be473380e220320e7c1470e66344431489ef288a008c179908f039e094c04a8025070a0f0453089af0fb61d643cb8a1122e228e24d7c1470e660bcca22908f039e065c2a489ae94c3051c399944505e6423c0e781970a9204544d7d02f06991cce0e782f30a92066c0cc941b135e3da20e7c2f3028e022c2a4873303360e0c8c881cf14c204543f34a618a920bcc04587330336051c1c19191039e1f9c01186830fdd27be0a3808b0a9227bc53382f314c2423c1c187db23be51147b48199135e12fc8c884d903861c0a4d7c14706fa423c25993bb135e01a2533ca670eea2e5c9e9825323bd299e21f86e3004227bc0a3808923660bac799944514cb0084044854923be097c7b4857f21c612bc8fc8a9494c33ac48b4919093df051c0cd94450a9229844f78147033651140cb8549260a10fc3ba82f31ffe0322530c14703363444a2285490aee27be0458f331dd21b8c39949d5810e052430d48f9826a20ca420c9a3227e094c0a490188ffb21fc46347eb81fa03223f4c76b0ed206fa21acb3b164a4a3c3268023166101f600b807d056a370219cd4f30b550c9e2a48bb080e7068c0d087fd037d00ce3f587e9012201cc08a80331dce027447c8327167a2ccc8b28cd90a7a334c4ec89dd16122544666887d0be60ce404e832700662cf447c8115166614f43f4809122ca334c584807319b227644ea884114c10c9e47c8033022a01cc3f48091064e2cac29e843513aa0a1456244358fd21fac08a80331dce02740488073064e33544eb8925188e27646668c2711f22cac29e87df0fba1f6c31f809b1eae484ca7888110c0217fc2f98761158a0e140938499069e413c1be93ff070253fc18b83eb04fe070c06b953d00d210d45cf84208b2321f42c8432791f21fa403980910fd633644ec89d7199a311c19389d513de335c4fa8abd1082464c78b49ef93aa045466b8ac293ab17ac04e8033022a1f7c3ee89d4864f01cc3f4809111f233644eb8c4713b2254401981150fd63b9c8228f571022335c1c2839f07420c9c5618b0f069e16d4a6194fe864f00cc3f4811513ae311c408838504021fac52a892513b2254477387df0c0217fc09384cb06fa4ffc1f58173064e04c445b88b9114a0d5c068802b18f90c9e08a87eb14aa275c47c807305c603bc193892691f31fac04e8b270fd204540198ee7012201cc66a89d7188e335c56087df0fba23e42f589d5a166039472093ec91f31fac04e8b270fd204540198ee7012201cc66a89d7188e335c560834f124a27644a88b1d0fbe29545868c4f102218041008385024e0df49ff838129fe0c5c1f580cb04fe070c0cb818d1856159ca098e7b084634b448a43398b222c62193c53d0fd21fac08a80331dce024419c895913ae0c9c2ca43398a7a1fa408a87eb00663b9c03980910fbe311c49288110c020e14093911f06fa27641e08c27199a0ce2404c00b12b101be02a806e8e2324543ac442b9a322bfa19cd5cb0b290c3620587b911710bbe1cd960285330a6457e4285a442309c90940338d7e00ca0ffc507037d00ce99b85f100660d3c8d641f9885a06fa0f6c19f07f500ce0198e3081ff2c9c8b28b3316120bbc58c403390ce027402385f10066045403987e90fd61f6c404833301fe2f745ef8cb90e060ffc3b081f91baa07b4ab141f9835202742f88033022a1fa43f587df03f204740b78f47231e05ec19c41f980421fac3ef89ef01123a6493e41ed83fe0b5c048820127463f8c47f89d718c644bc813802711f103fe2f8886710120ccc3f48115013a00cc3f587df138607b43b0878901fe332c0658e810702359cab193a3225e07fa0f6c86700661f6c38081ed050a4c0c0fc852d0042112207fc9c303a617c44338809013a011c08a87e901221fac3ef86090f1606a40fc811d01fe49f41008d6713aa558a0f6c8671922270c2f888090666027401987e90fb61c043e484490f2e00840fc8711061a558a019c1150fba1f6c2f1886703da210421593371ad6247c38087031ffe10fc14280d90f9200cc2bd442b83da178c3ee87db16da10aa0f6d33703d9298e5938e61158129865a28b33159a1b3c29e95a0867f1b3c8b1400380060cfa024c04916f9297e02490a894b7000c0248e2494af000c024913a94a7000c0248d3c83ab000c02481d4949f000c0248e34949701240018f06948f01240018e70948701240019040947f000c0248b928017000c024800a9477000c02491b49157012445544578006012422b4849800601244244a37800601246da42898006012414449a180922682516c0492b1128ae024928681ef012407b4a298006351a183c00300920c1a4e4c0031e9126e60018f2e91f30124ac245218006)))) (q (q (q (ReplayFast.packedGroup 6 0x92458483cd0d7e2ad43c4931b19a5213e6e78ab50d7f4fbc124c84116a600cc57185f325524ccc73c8ab5159a0ccc10486bf05ae2cf43758b330492062c3048a34908300cc42092a92bcd0d162a38344856734c447e8d2a838f0acc0e348419a06558a3bdc02307c20964810875b09ae19122fdc08907c646ca2a8c6e30aa21fb49f4454d8dc637b2111c2ed1add078e0f1822310b63b9a13bc51709cd088e2a682770402008c019822300f115363c48cf884ef008c0488e63079a00cc67c827717f226dc4eb9461251a076473180330356453c689835114c909de2a480470c9648943a4902f00ce1deca4d854d108205240d5908f19ae0f044e58c271cc634ec73080eb2375078e019864b04ee2fe46708ee70bf6080467c87ff0bce078a2fdc27717f2192c670809106aa17ec3cb901b264117ee325827717f2338477380330bf6305453245fb9cc60e344e08e3b058223fc3e48c470ec232da13bc64b1726306c7738c2b109e080473182df071a024c532833b0dae38ec47f890f06c217ec13b484f8066213a615c3c11e3d306e5c98a650066008c04887ff19f2179c39494a8982b33f467c4a65955a29945544bf996722c8c532c6570c9a02440118092909f213c42583e30f5a29920f1c0470a92489481787490ef6094ca4d854d0eb6078c8559284945726d44d98e89171e28aa581c71f16050c9e2a48629190a05048538ebd064d2ec62358e5c973309fc7244b638c7a31e20a7c63b1c9218a48fc814f190128d62228ce51925241e31d8e490c52094467b46ef8e4e00122c2c7e10af515de295849682bf04740af80c8840b086ca7287ab0eb100165cc85bd155a16cc5b187f116ae00147598b80800b2e642de87f116ae2b6c2bb820516c600145c0420597321fc41028a35260e29cc0118cd7202a27141e68907181e16122bbc7f1040a28d45cc85bd0aee2b6c16b833316ae2d8c2d991df1c922cac983853d073a335c64b89cb11c21b343778ca9166d15de2d98b630fe22d5c3968045173216f4185857717622fe40f98b8097f30b4411b4bb196c616cc03484dd092d1cb6071816b1d5d08165cc85bd0fe22d5c5b185b3040a2ab4369c04506962ec453042058fe22d5c07285b316c62e642de820517f21602102c7f116c62d5c07285b3040a2e642de8c150afa1f8406f872d166e07bc369831c982b2e642de87f116c62d5c5fcc4450e5a2cda5ccc7f116ae2d8c2d98b98978f01141a58bb19fca30da5ccc5f523de0d16222834523310cbe5cc8b3501262cc41a387f513662e3c60783d11066061456c8209065d2e660498b31068e1fd434c8b351366303c5cc91b111192e660498b31068e1fd459a89b3181e2df666a8ad894870e7c6f989c68d6f16e469445f1a86221420b0c2eb06320c5c48a9019012a058400e801f01ad16464a88ccd0b21024e2f88aab01261c8c59645f181262cb45c386b681272df4049885b0121024e2f88aab01262ccc5d88b99198a290a5d8c5f11556024c59981d91487290c5614b9996fa20ac0498b3310ce2cac6c78b1d1912275c62389d9199a3b9c0198b0f14aa16d466b842b26662b0a521cad91b1e082489b45f180662e645618c150b6607d43c48b0f170e2bfc0498b331056282c6e785f1163a29545958ee708ba34646698cd119723e6466683cf165e1dac5214b998f122c3c0498b33105600cc8bf8dcf0b6617c458e8a5516563b9c66b89c5181e31748a68f3a970f00cc95440938fe2024a5bec03316fa2bfc3948b86972700cc7134b879c4e2aaa5bec0331e4d2dee34a82f28d1f0234044868e96ef376434843b582de0ed418c4b6d886223464688210954b24944ac4a9b848208f45254a978a2211ba54ac03305d6096c7d241d98bd60d3c0ec4a93806656fa4f7c9ef094d2a4649a81be8bdb17b48cf4a8f9b8a2c92545c63b1c922074aed40058c7a0012543cf7b00da00166258004950b173c6b94a8381ca392440e8a6e94ff1a2465a4a7b84121baa454c547115129de04687ad176529ce0338e3694df0d2c92e4083810615ea0ecc0e503b248dc06f4a6ba07e0322534d32f29812996019868f002e4c4478f4a6181ca0d2c2f48045299a47740904a118fca0d024f7c93708a91dc6072834b03ea1dc24d7d3031c5e35dc298411f888e047a477c07b11de0b2a1cbc033072d1e2601995e88e7f1b843ab46eba08e347c875448fa9e60472238c7e1240a037a18ac3150e0d073e3938aa483335284567418f8bd2160208fc7890e11046e5118799142d045689f93fe808f02240a381cf00421bac02382eb2366066c68894450c4e0394aff40478dd6073c01081470a92011c3148f691a22371c2578a6523f23f3a023c6eb039e00844f78dcd028e02242a480230236045423889af0c96066c0c7819923660b54508873f13ae311c0238dc70af1011e399848f086e15dc08e811f06a2011a508c5eb023526be04481470dd6046c2388023022a37344f781cf0042022c2a4861d1bf6107c7d282d5091e17ac0118733138a303c03880910a9215f4065873f1cc6298c66c8b7715891cfe011934d0121123e0489295159a45945718b4510660cd42f589d90afa23dc065830522fe4ce2238c54919d611c490e411b80461bac6e681cf0042051c044854910d2046c675944508e2123c3ef849b0e7e0e0474c827d0f91) (ReplayFast.packedGroup 6 0x179c8bf95d88d8b17a451a45ed888e3a4220fca1b15960e4c40a89cb138a238448685430a8a0d84a23812d0486293a10dc8e10d89072690c8b8715ea391431e8b631c920a1c140828b083e17b45a486d70391072e9eb9504839348643e487af1c5e3fac9518ae100462cc45658b4305862acc9b582030436072c68381c90a7a2a3a161c2c32a3517b63d391a92381107e7248281050e2d8c31e9219170e39141c2802325b62e243d385ed2382107c6844b8996920f045b192db2466005c67f819b17121b5c5658af505b2008c5988a1b11c21b1421a85d30a8e36fa5c4c023166214cc29e8b251c2e16ac2e78e2e970f47c48794b0187c60f8400b87ad0eee2e1c5e1850b16021d6a5c3c7770fb61d64580c36b10452bf63f690691c5a005c3c295aa950335b458348d586963abc73f85b30bba03ac14b8b248b5f48240118043075a0bac6ac8b890b5e2354989834b1229218e4318b1692cf2034408886d04f2134452f490592d6272c4b348bd97ea21d201fc9bf110226cc5c783cb007e0fda192c9bf110226cc60789b5188e0c940df82831062291c45e890494cb3b2493349e18fb61b94371833893830cf416b89b511ea0c0c4df888113662e3c63494d7051a0294800465f8c9a197a4bec0e11d922f7a4b2c9a307a9253e24e85fe927326f443e89b3181e46aa496c4dd0f8d240638f95669127173c8be488799ae2714491883307a245341ce8841086222d443a86010b22289c16e8130901307cc7f547c5888a33948d3473f84b639bc75f8cf681430e5c05046a39cc20a1406585330af51a5e1e6913681434cdc04d8aa70142367233acff920ea10b22ebcbf31c0a02442d985d712fa2c3227dc613127111de052832a83ab1dd40ea44338fc216b42d5867508350ae60198bf28137026c124c0331c05086610b821905720aec76d41d58dc2414c12d921f0eb20aec10c41538056009c2b3409b82a6216c04d803317d9026e0a98e2103aa054c01180930a6e026c27d873f013616d40f181530046024c29b8cd7073a092474589cb138a273c6cf8951199a248c43e81a11c8617fc3008d4908ee359427984330a3e4b844a088b30b2113ee56b8ac118164cea0eac1530046024c29b855b00661bb427d8ad7140e2b0442d919d1c4e3d8457e81d5155113ee3e2809b03c6054c011809309f61a5c01386a289f7026c2da86ed02a6008c0498537233a2b4c4ff82d719ae002c4e5895912f2254427d47c582a6008c049809b0e7f27cc351919d15791a8e2da880913e913ee47085b51ca231444b28d488867302c2da8e5118a235243678964849f27644eb8951042b25d4005417f8a6e272c4e289cf12a2248c43e85630c023e8c05380d082a7156c27d817f13b225444eb8537042a054c048809b0ab600cc405824f0ac216cc2e08f6122fe3314517424f8122311c40686510a6e24942ff84cb102209e430081570dda00ac2018055125a10cc2e0800a82ff026c04886510a6e08540a9817f049e15842118d2d2699093e2e0824e8b23029c0aa813082ff02443288537129a254449189cb101a204413c860102ae1d842ff84cb093220cc417914d02fe1e5c39b84f70e7e221a10ac1530136156c10a84fa891704cc45a8454842b0854048865127be093c2e08d6d182e25445fd424fa08e2b4a10ac215012602444eb8c470e661cd4408880d04f2249429b86510bfe180426581570916411412782008917284c52f424f8122275c62385f710220e144ec89511ada27fc1ce8879157a2bf46e7816082a7026c048855b19f2024c32890450916026c048855b19f2024c328853708e6080412789cb138a273c607892310fa20bc419914d27be17fc30084f702fe1b3c22a88e1116a02cc098805102a613c4351424f8916093c04d8b870122156c67c80930ca2202c40883850be61f142c88a3302c30d3c0b047c5812200cc419839d266643e2245c24f01362e1c048855b19f2024c328880b006617cc9998a330b221f12127c09b170e02442ad8cf90126194412786ed129e0ccc662848b0f8b24049a6448b8ca214dc4ec89d7184e311c492880d102217fc30082790996055c3d18651073a0f344f98a9f175a164c245828c8f47335c55c448b8946000a127c09b170e02442ad8cf90126194429b880b006633144f0824f0d9e1f143d287a30916009c4fb8e6113e5122e3678651049e14dc449883321f20e7440889cb09162382449c6510a6e27644eb88e1188e249416a880d102252943008279070a049c0ab837d27fe0a0c1f5817308a91f163288da7105e0e144ec89d711c2311c49282d5101a1ccc2ff86010ec2126409380e906fa4ffc2a987c507d51a96019933281371a9459f919d01351a9604d80331cf24aa456d834f155a432456244fb99f2024a124cd210125026e58080330136216c713957281370244124809b17fd092604d8ac50ab63d8458f81e31c2a33e41ce8a0f01263484449800b1b4e03341e883cd079e256427d80f70d49026e2ad8cf90126283c6628f611012078c04d40ff81fe00cc95482488b2327642c889dc91fb10bc6b4484f93ae24944ec89510ac6055430048419ff2453422a46bf8d7e069207fc0ff150113c6278842d1df91afe20688c08d571aac2044249a52e03fe4208b53109e092435f8cf901fd1afe1cb8ae31082213c59e8b53164e)) (q (ReplayFast.packedGroup 6 0x318c66a882b0d32282c197801b037e0a0c4b788e90cd601d42d0422d8f162cd4aaa8b3310be024c598833d0f6a2e4c3fa89b5188e305c2ad842b0a5e0ff458e8c4f15da0bac26d87db175e0c8c35a91051022108c065838529fe0c744c58c410a5e1aec0b5822d00d250dc0fd4baf885657721fec3fd189e2bb25c9c7b501262cc42e28b9294530f0c1c382d7136a26cc47a890f171e3bc46a28e390606023c1b080cd02fa04cc49388b70a72184a4fbc9f717722cca4fbc10315da024c598833d0f6a27dc2dc8b1d17da0ff24fbc0931a522cc2465c8cb03c11ed60498b310f6a27da41fc64302da039c794883e8f6b2c3c2f0852f10ce2cb42228497151e0114555442b8c9628a459a87b50855020e06f8baf010510ae0498b3115b233544ec871f18de10ac5964a2981262cc44fb80931662217c514867c8f6b2f0c59984890cee2cd43da864b15b2363c66a89d713be311c4408bf9073a2b0c477c8ef17272e4c57f4bf9901e0fd43b082c10d631f2435887ca978755545618bb9820635045764a298a5e38ac44347b58f6a28a241fcac302062bb23dac7970c961ed4576882f13ae311c41f8c4f166520fe3da8aed0206555456147b59b1e1ed43258797106e27646378bb88f6b20fc6c7851310561ed4158809316621e5c3928aff1a8248d4599876128652ee60498b310e3e2cb43d58037085520fe41f8b350f2e192c0498b31105e27646378b8901262cc44328b3309121ab421585830e4a1c9c57f8aab11262c3c5c98bc3158515062a08926822f51c408b4a29966a1ebc33e4a098a5e1f1a04bc25904a6025c00b84ad232a2ee24b8c4df141123be0498725166123063b68282917707d4532961c8da717a4369478b812627dc598448b951e2aaa215c0931662221c0498b31163a12243fa9109085616fc587878b17e512260498b31067a2b62215c09316622c743fa91090b661bbc2df8b0f15fe46dc75943fd966a089642f8afc8443215c3c38d5921d213848fc421f81de168a0d2c3cb08a9040e1c382d906aa024c5988343043e2cd424481751bb63b0c631815507ee0fd40818a47053622842068971034a26d42c488f5121e19ac18183911ff6068c80241a581262cc410f8b3506aa12240ba8ddb070e0d0c7618c6302aa0fdc3fa8727034905561c382d9123a246c47b890f06060d7c7fd82a10302029c0aa848a834b024c598821f166a0d54244817518c63b0c6ed83870686040c460822112360fd4523829b1176239c165804f034908861c382d9121e0d7c7fd82a1051105d61c382d9068627644eb89df11ee243c4408d2f06060d7c7fd83f718d20fd41128159052a05d47d4421f86aa024c598821f0c9610ac59586770cfa2c741fe82cf110d087e1c382d906aa024c598834304422b641e188ef136a26cc4df8589007e23d45c788811a5e087c18148ef833e024c59883430fea16cc4608b2b10be1b2429789f691831a6c215422181262cc41a1835515b234c463f82b3123a246c06580eb11ee309c7f18d2f1c722ccc0e982030442215c555871f0e4a2cb457f87870e12466c9b584390fc21f8c3728a9d059e431406443fd81262cc41a1858919e21fd459585b30b7e217c57f852f19661f3c3d7867d07f919568f28b0e8b132bb44da89bf110226cc5c788f5070e024c598834305b22304514858915b22cac1e1803f228e1c9c32a8c6911de0fd25fac8e7059528a60498b3106862bb416c8387136a23d418189bf110226cc607890f166a122433483f507ee3fec0ac8873014e401a2c4caed136a3f8c599886513662e3c0498b3106860ba456c8b2f1a561b5c2c494c491832bb44da8fe31666024c598834305b20e1c47a83031a5e26fc44089b3171e303c505842b1d862cac59a886505d22cbc56c853f1c7234ac69881af01de0564a7687b9118110ae576842b01262cc41a1858314521fd47c285b30b8e2c3c57f85470e3e1f145964a2981262cc4576838706860b644da89b3137e23d45c788811a5e0c0c7d58ad90786087e71c8d2b18d20fd410f8061014a03d416588ed116110ae0498b310d320e1c56c83c305be0cf45058b1d0dde33c44da89b3137e23d45c78cc7110234bc71c8c6907ea074c10181af043e01841608aab05964dac4738a2908552fce3628afe9787024c59887f50b8a2bfc75a846917862cd456c8beda44223dc6138d810abe484a5e1c52f10be19dc7158c411757069c00b4b9381262cc45478aab008a0d2c80f8b898e3e2cb2547c0931f3d006e0498b310036272c6378a3596d62b624fbc72515fd006e0498b31003634a4561401b81262cc4433880d00362cb43b08b2f0dc23154443c7271555219e049871f1661206e3fa89b318ba46e40fc44f7963234a458b43278dca31d2041c0df0105076e72c862903b60bcc5d54261970e343a0edc629064e206c9e940ab815617ac01981db100902ae56a809b0155076e04e8ae303b613dc56e8a3504c113de2f5818b06a22a8430486c5279505360a6857b0af2036407184470dca3ef20edc09d15c6026c56a8789154217ac56c803313ee344c3ff8d4306660d3c4338ae5157233a43d189cb138a23dc607892309ee221c0ed8adc910f074c65c934c89ef0e7464b8a0506121f5c16d86010bfe369c0aa84f7110d0986569809d15c6026c56a878904c128d604d8ad50066) (ReplayFast.packedGroup 6 0xefc652450d8066037c54c860b032e036498543ab81be17ac7ea86fe83b717447924107839a006c08380ff00660f040ed87e10a66037c2a38a951e520e1489f83ab0a1a1e5c924860b031a0f8c048883113ae311c49287b312ba03a424c84d30f6a078c2ff47b58bc61b0a3d9ce0901fd076e01982eb14ba40bc9f48df5187e03240cb81db0c161ecc129836b18d51ece80c875b23aa44fa305cfb710b9076e3aa9019227e135c26a857e839b00cc2a4902f008e008c1e083eb10ba073430d84bb0dfd073601180910066152481781db01fe187c8ef949b039a0e1401288111dc627143058c0f1066078ca798c76877f05c41df473f9d4e1cfa3c5ca5d0dff037c2f588be8dfb22cc0df46dd813a03fa35dce7926f519ae373874d027a0e0232ad075108117b616c812d11c2555a184c02700520c222b7c20115e915060488b50893b128c24e81fe891705dc17980d929e6044c06481892ba51226a128d9088ef0b4414842219b9608841c28e6a809715fc02584470dfe51f2197c2831aa1006e4778ac300360cbc59943638eea1b8464983058eae42ac3e341038dd24132049c5a305ba150200dc09316621c7c08188ef15860d8c4d98c0f0036363c418401b80362cac08184770cae024c59888ef15860d8c4d98c0f0fe646c464d8431115e10b446489bf11022e3c4da88f5068620b456c82d7230634ec5d68c69041a07845aa830488ef23bc56183631366303c5be810287e73a8c8fc436381262cc41a1801b16563e1467887f5161e2c742e38a8f15fe2aac5438b8884af02a423b40b1878e21cc1f988b50506099c1b1400998c60b7c05880090fed040e12b8867165a040c2458ac284af095c56c856f166612240498b3102062b0c4338b2d166a006c5958a0b161e170c7c289b51366305c6238b8f198e21b46278811101a2bb41c2839f05d617b406582230caa158426881bf051a229406880a9014602942a88871142a2c7232ac5331a2a29522f6c0931662122400d8b2b1f0a26d460b85c316de25543f68d9a84af15bc5998867165a040c56187e304ae26d46238811070a3b240498b3115860c740fa88868b7b308c37e93b889171dc424545a18bd240e2193d4f312a5095e24480931662006c5958f8504ae2c3c2d985c7064e1c9c57f8bc7155516263f089eb088e33ea2b7c1031586219c596856f15da162483b84c5070a024c598801b1656282c2f68b0f15b20cf477a807385be0f0c4da89b3137e243c5c788811a560d7c1b083f707ea099c05680728b13372c59a456f82062b0c4338b2d166a010e42b80428ad324ac22a4275982e26042b085690fa614ec06888a706ae09d413c86f689f71584a67856888570394969405f80be037a081c32f16662cd4081842a89b31b8c4f6446d89f61292081c10305ae2b62081c6d701262cc40818aed0686024c598885715fa2c7432a826190ae0982215c32f1666040c5768b35068e2cba1d8ce5910320ec21fec827076332ac1298e48872b21345e58ba6868f1e9c42b87771ab22c0442691f907621f6c5e58ecc86830b74309432f865e024c598801b1656219c596834119e2095c58e91ef0b66171c3e28afe8683219c596832f01262cc44da8c47170a1d843928bf2865f024c598801b16561ae4587432780362cac0498b310b8e1bbc2de889315fd0c8e20a94f285db1dac1ca89c684af024c51a8b3080bf024c598801b0a8e1bbc12b8b3309121fd44da8c4700be1f84399880d1022335c3b083851586088c0f7856f0e0d095e0498b310036151c37791ef00be2cbc5958257166a0c8c4d982ec8647006c86d8b2a829f18f40a7425781262cc412b91ef24ae215c5618d0f170e162212bc0931662006c8f78b2b24ae33c4561405f80362cac0498b3104ae017c8f7832705db1fd467883411585017e02f82ed065e1ba401083fd15da040c561832317a10c9e4d9805f065e14cc1938ac302062bb412d92b520222b6459682d71e550d063f2809316620d1c1a08aaa87fb2a6441e8e58864720f434842ed84ae024c598848905da1fd212bc05f0dd2008400d8b2b01262cc42e386ef15fe151c53f815b0f66095c7fe42ed9666024c598832317122ccc02f832f07fa0bb457643fd84b6404495a4323936a311c02f832f0dd2219c59682ed15da096c95a8eb10f622ef436e875909b201a43b0883f101e2e141c2822315850bb64da809316623f8c561872705da07bc191405f865e0f04374801b1656024c5988b3500be096c24483fd085626cc60788310f2e1d643ba8b888857122400d8b2b01262cc43fa85b30b8e1c7c57f919916590ff62a391ef0dde317a02fc09316622bb402f8b88865f024c5988b890dd2008402f8aed1cde4eec0b19033022e111c696405f865e2ccc3ba83fd120e07bca3e844700bd0ff60818ac2865f0d5400d8b2b01262cc424483fd136a1fd439283270b6616f43ba832f14310ff67f18ac3064f024c5988a8f0e3e2834555832716590cbe2368afe864b39bc9dd819502c60072191ce071555006e00d8ad8845b50dc89f40758e462db200dc9f71586006caaa8b32803727dc561822d079a024c598833d0f6a2e4c3fa89b3181e26d46238699141621b466a8c6310220e7c00d8e4d23720c9200dc09316620cf44fb8ac317261fd44da8c471366303c4df8881045a0f344368811073e))) (q (q (ReplayFast.packedGroup 6 0x335c55f8811070a027c6e7801319f2058204fc2eb1132075202fc7b10389011e3f1866a8027004c04f8797020e011c299854900be037c73793bb02c6049c08580a10a1a2e2c048903b01d22e7424c8fcb13ad0286009804701be15240508013008e037c73793bb02c63a742f58013008e037c9dd854901d239bc0b1801d01163dbc15a80330b020c44402410b8026011c06f93bb0a9239bc0b1801d03120ad419280330bc6043436180a1227e137c26980e881434eec73781630e7d011e083809f0f2e004c019902f0216011c1798a99027a05240a187511f6e0dec0508397070a024477381190c76369c07f4119a3f21912050c033205e1bfc023c10b002600cc52e86e706f202843ae8411008e40847b64047821600cc52e83790dce02843ae8411096212648178047024e0e5c2ce801b020e027c3cb86450a1a02447738603224620ba050c03314ba3a740858379002617ac050410b8066027c009820b02161d2c1bf828f004a167421d806902da3c32085c0330026027c1058a5d205e04640ab810b0afa15fc0a585e30315052e0a58e58821710ec08580688317179c0198047020e297404f85710c8a12c454b8b7a82af00cc8178013013e082c023801b0232297417582d50dce0ffc08380cb0bd60e5c0c580ff03c606440c982530ea601a4262843b16f61c043d384530f2e0244055853d01fe1fc441789d913ae368c6d38ccd11c2249413c92c10b2a180436a8ba501de055c0ff41938dce0dfc3ae8be9082215e2023c047172d0646083803314ba0bac56080130bd6062c07f8e610155062e72c854b02972074724825306fd046607180330026027c105811908221d4c810857e823317ac019902f0026027c10586e70eba011c0318107149215ec21b8e49236e05ac0a581190d1a06743a4411980663edc08c87fe829700cc52e82eb0036041c04f80eb0f4e03fc0f18797006620140488351105e28bc51989d90bb6309c2dd8c9e820f027c00980330a8e40bc0a58107031604f4105418b8a8e1744524806300661b9c208840f26de16b42d3818b01c648e477080fb0a261a4a083c14b0066151c817809f0026041c03481db0322064c105c2f31b2a2a620c9c0330296041c0348a5d0dce10ec2588b7b0e02119c88141918172297437384b1279d041e0a580330a8e40bc2e8801304a6041c2bc8e1d06ea042e3f182f308224caa083c0330026151c2e8814b03220ebc1298067020e423c3f182f326562e5c6be84170c8a16b42d3810b0d5a200a083c0330026151c2e8814b03220ebc1298067205e0dbc0c981068323094c1bd837f0fc60bcc9958b97082e06420a5c5470ba2027c009874b22220dfc74e80a180c640840a5409f80263b6c06f80a104a60da43f182f3013e174415c820b00d2292421b843f2205082e272820a85731d5c5ba84b1149201a204fc0a106d20bcc3f180131db6094c06f809f0eae2dd425880690bd6292204fc0a106d20db4179801307560da4179809f081e0ae40098edb01be15d423785788aeb0da4179809f081e028415c87e30066004c76d804704a6037c8db837708df179c237409f81421d3c1b482f3013e1a5421b87891c610eae1d885eb0a950ae615c876106d20bcc050825300263b6c06f80ab00660eac207850f0afe214c72491b7012203fc0f18f56875702843a7836906f20db401980131db6011c1cb83ab10b62ea21d5c0330d1a14543e08da485730ae40718b8a857302843a7836905e60bac01980131db6011c06f80ff01961d843f1801b01563b340b782b90756298a15cc0330d2a15d43ff82b910b61f043468514875700cc229840f0a1e15e442985b30122458474743778af2293427284d70ead0da601980131db6297437f803300263b6c050825306d20df40b8806914ba03641d54369814200cc0098edb01be2974129813d017201a41b484e122a50da601980131db61e2a023c25904a6011c91291df002e142c1b489d506f235e2050c0131db600cc05081930fc64f54179419394ba05241c140a180263b6c01980a103260dd652e80b90705064e0c980131db6037c3f182f30ebe10442ce41938142004c81081cd1d3a3b6c6558759227e47e43f186e701723552050c1930142073627284d70eb502860098193204202820c9c0131db6037c019857b0afe179c520954a814301a4aa4801300d23b6c06f87e30dc23a6c0508107872e1912050c5850afe179caa5401380260ddc019837514ba028406f8149017204f40c9860b1d3a1d6c08384bd1ede135c2bf410782f6142c5e740a180260ddc019902f0a920dd452e86e90326182c7fe82a519c205ea009c1cd020e028412d8f29002633dc04e8ebe802702847948ba10ec20e14019902f0a8e096c3748021039a0f0400987b3256a1ec41528ce08f6703fc0f1943b0121004e05081cd04b61ba40108e0502f6004c7fe42b584b600944ae40a1813a00cc15a8a5d06e61b9c050875f00261d72050c0ff056a037c0e684b1082217ac0508a4c838b0f8c1f081c4856b037c08381cd00660bcc54c82b50eaa0e043da87b31d7e12f42858ce08f6b396440e86fe856b37fc15a450d90aa396215ac50d0066037c54c82f302f61ecca588e49056a005c0cb930b01ba2e2c642836b0eb50ad615a93ff17421d6a3d9c107039a0e5c17980df01b21bfc0648a73032e) (ReplayFast.packedGroup 6 0x6c04e8fc1033614bc05a8b25168614f4367810511bd02d63d3803910be02747e082e9033614bc38f87c70f9e2d145788add0ec20b0419e80b4820b01142f79156813b217c33d8527013a1b0436387a710be19ec42587df0fb6542473e81a9020a043c7678e9d1d9a062c25b80c8813b1e9c42f867b2a12212c3ed95491a8200e48db809d02d631040cdd6190101045e4da82d71456302c493409d8f4e008c32384d71d9902060098998807300e442f86e10f4e1dd43ab80230f8e149c7b780812b7a005c1f19526810300e43d3877503361b843ab802302f2020204bc0cb023900e60e28347033609643d387750206027401c86ef0dc21d5c24c80230036025c1f1836b06e62d9c00b84b70a021f1c41e8a990a66037c3fa89b5182e24942ff916b042a3bda04bcd2d038a0d1c0cd87a70eea040c3708757012e552404e80390dde008c00d93fd1ede135417981170a16140491f8ebb06fa03543ee838501922d6c3fa80eb136a26cc6238cc714ee08744088005800a2cf2040c7750dc202020e2c6e10f4e1dd43ab819b0046020638180811a5900e637087a70eea1d5c0cd87ed0072078c85581d50f4e1dd40cd86e10eae07143f680230f0a214c0ed8f6f2a4d076e3f687a710a61dd40cd86e10eae4b6c0e2c7ed176a040c12c80170aa61e140e2409d8026286c37087a70eea1d5c24c819b0dda008c39a809d08b62c5c0f18b5703fe076c5a781d912d623c44a889cf12ce49b20ffc7a70eea1b843ab802303fd078e01181e303ff134c280854d0979078e2ee87cb055609f41698045092a125c2348f6e813b1b843d387750eae02740098b0716761264011801b164a10d429e8fc5154a07620edc7750f4e215c3e341d98026008c00d8b250a7a10d42ff409d80261b843d387750eae42ac59d87ed007202743c281d5890a1f2a04ec7ed0dc21e9c3ba875710a60274ade856f07c6040c00b8553038b12dc28481c3a9e616c204ec0130fda1e9c429835525b62f045a7838d15c20b7c1e0802300362c1c50d8811139627144a8890d06be08e4801819b1686552c6b68b170ba649642d58acb254603ac04e419b8eea2e8a0c9c43708410646011801b0dde1fd44d98cc71dde34a4560418b8eb2025c3ab418981aa0322002c013169e2c9c002829682f3217c2f884da82db1b9ca4d959082c3021c0cd81970c3a52540644157810e33ac62692070dce05220a5c01314362bd45a4812f025612720a1d25909c210ac703925f227e471a092c71f0e4a2b1c2d08abc82332aec57b8d290add03fe3f087db055a5142055c0130f0e1b146a085d30a8e22a42ac863b0c7a10fc179814f29e649e406481432ba625fc9bf40a185be167a04ec6cf070e0f0c69d82b311fe068c47a89271d1215144e4409b88ba14f46c340339112180a009c09b0f12092404e80330026097204ecdff0137027407f809b015609240198abf19f2004c10087f1003602842a080130402027407f8fe312b233e404d8d430bbe17cc52a8ef726f502863289044806702ac009820100660d3c04e8e7901fe2a4c04d8cf915f6313c00d89cb199a27d45868dcf01410436011801a82171d0c54d874081570274055824901fe026c3c48b108157092407f8013015623fc17a40ab8492026c58885eb002608040198fe320962b12050c09d01fe02ac2e88d4304920282055c09b2abd02860098201024a01e2048c1c3195d004e3f880130a8237fc3f880130a8200cc04e885b01fe026c6a18e270be6557a009c6dd01560f3405089d913ae309c6668c47021602440868cd7002601c43b080ab079a00ccaf486c5153e44f4a1f8bac821b02ac1e680a113b2309c666810b0122004c0ec80708123026c0558091006633e45878a5514f2484c55f86a515f6175c9bd410b81560f3464680a1813620ac0488013262e4d341cb81e2813f52dc6394091802602ac019809f1b9e02748aa80ff012201c405085470ba2042c557833b06b231141a78ac68217373c00991550122042c39193c88217027407f8013013e01c48aa809101560f34a1940a1813e027407f809b1b9e4aca04fc09f01421b72083d4f324f1027e04f80330bbe45fc05587f12666027407f809b154e2afc16b817922aa1502050c0330bbe45fc04d955f013f00cc04f80210dc610fc0ec95e91eed027e2a380331d6253cc04f82f30a8e0d3204fc5d10a8e027c05c939b0de230f204fc54700663ac2009c249013e45540094099957e0cd435982ef04ae034c02fd1a301e9004e04e80ff0136004c5018cf9003602ac1aa8a5503c62c3402f8abf05ae335c1ce83351cc2272c4e28c97184e23844919145036618042ff80a7061a164202fc01319f2295404e80ff03c6026c02f83851022272c666834f00661aea02fc013013a03fc67c8a5503c60d3c0198b7705d6027c00d904f06320c5c06b86e727d2106420e8099138a248c300812707020df412981c500be01a44b887570efe14545b088431ac5026604f809d01fe20343b08098813f027407f809b00262c445018cf900361cd405583550066024453e915b19aa27644eb8ccd188e24944088cd7070a0e7c1d08abf05d6027c52a8b77161a18042ff812709960df49ff81bf069e0fac4598935063205cc06b813107fe03bc25384f30b29027e04e80ff0136004c67c80ab012229f466a89d7188e)) (q (ReplayFast.packedGroup 6 0xa943d3804704ba040c2a98afd039605e401c808d010a1b9c9fe8bb0811b0bac3f68fc110a6192c0469364810b1e9c023825d0206154c3f68689010a140c0e140858f4e0274023825d054a021401181790c7e1a2408185530fda00e405f8b830b5611a428480b7089a139c11440bf8d12008c04e81790c7e021412e82a529221e9c02381030aa61fb401c8a99017e01a406d8229a27e0bac97e831904521f2a05fc4ad09ce145424080be8107097401c87a7008e0a9404e8179010658640e54083976a040c2e78a7f01061dec00b42a580261e9c023825d0206154c0e5808502f2027401c92a326ca0a944da87f50b6630642459618854b311c614881084bb072c0428179013a00e412e936500264a8c9d18125102223fc4da89cb0fea23dc60c827b80264a8c9d18d670e3e586457882e715ba4db46958e67019603ac0cf811284bb00e404e8179010a072c38f8b4515e2313c4e58c6f2c3229643698c188397004c042821d02f2027401c802300362cec5a78b4303960926a0491511236076e00994091022272c47b8acb0d9e286c57092a305ae348c47081d703ba076c43a81a311d5072e0098023013a05e45a7803916862cec04287a70036072c57a8c4f071a272c4e28951121a09245838d6d162e21fc57083c306be08e4aa592588493004c5a786d300262bd462789c50d9e2c5c29b87fc8397004c3f680470f4e040c2a981cb0c96214c7e08249002600e422541cb80261e9c02381030aa60bac57e8179169e00e45a187ed011a214c7e081cb1089092658381cb88d217746f4408d8046006c3c281cb04b2439c1c2875b024e204424c87cd0c05021600987ed008e05e401c87a70046006c042808d10a6192c124825919561d643ad83850fc6126487381270c0623c44e7910d10222d3a124c03902f2004c7c5910d042f004c57a8ab313c6546a10ac01312c10236042808d008e1e9c01183e1255e0abc97d86e7097a134c3e54201802624ea042c7ed0f4e1e1442980850402005c0cb8047004608548cb806709a62eca10ac7ed0f4e214c7e080470eae1d6c8cf87e1083609f467387ca8403011c3d385090a061d6c3e5827d14ed02163f687a70f0a214c023808502063f042a985b104021b9ca794201808e1e9c3ab9549042902163f687a70f0a214c023809d07ca4b6c04290030fc2154c128875705a608047c687ca842b140453b42018fda1e144298cff0bba1a2a0ffc6fd0261049662393a481fb004c5a78af503b21f3462740478046006c01c809d02f21d8402380fd0249078e3698b12824b049437781fe824b004c5a78b43164a21fc367853d1a4903f600980471d3a05443b08179013a00e43d38023003603f40928b4f16862bd4406838d0d9e272c4e288f7184e243443f8ae12a361ff41e18ab30a6e076c1af8b1724b21b4c11c954a824b07fc60c80e326ca20344e589c5046a24341c681e30402049413d4201a4b2371416a803b1a4a552c11c835f0d9e0b9a0f1c38d0fae078c92c8dc50076552c11c835f0e3e0b9a0f1d10d024b151c01196190e3e049453f817705ce416c11c8ffc838b312452c41378af615fc2e7901281fb3a7437486e701aa1ba437394f31d3a1f8c37386e90fc21e9c3f680fd109a212c3c282af151a027409b868b02be106c24387ce826f177471e40fd8f4e3a7402387e10fc61ba437380fd0fda071434492db10a503f607e8137031107160098179007228e43e087c3008e1de474e809d00721e9c009802300361d8440689cb11ee271437386e90fc61f843668151038a2d0c57a87fd15c2076c92980db024e3ae20e2c761101a272c6378a59002e1b9c37487e10fda16cc0e28843067107162d9874d0dce1ba415f821703c603740e281650b09078e2d9916d1cee4f720e2c6e90dce1f8c3f080dd1d71011e3bc8e9d0ec2027401c87a7008e08045da8afd0f8207140f182491f82005c10a8edb04b21f8c373813d070509262d987ed0d1209242a391851bba16ac812846b177a53ca124c5b327ba11a420a9440842b16cc3d38bb50fda05e404e80231f82005c7f3885304b20a943af8417082212341bb93dc8403011c04e86ef0ec205e401c81ffa6ca078e5bc8a58838b05e4023803926c9011e0098e9d0ef21d840bc8039169e2d0c40689cb11ee011c36781c4808f0544011801b0a6614f470b81e303b60bac34880470fcd076e0098ae10a86151429b87d7143650240ed41e380262b842a185450a6e1f5c50d8385227e076e4e48aca838b004c0bc8b4f0046006c01c8761013a2cec40689c51246272c4a88b430ef23a743d38d2505aa07143f68afd0f822b8416b8acb227e072c4298fc103b6096c3a6874f148a145458b84691501076e1c081270c0a12645de80470ebd072e3c288431d0d07160098179169e00e43b0809d0046349400d880d05aa273c43e89cb199a2d0c74e877915c20b5c56580e1227e004c5928b3b086a3f145838723156610ac46a8b57219505e63bb8d5910ae3cb40bc8777068e1e9c0118171076e0a1c14081cb23821b9c68491e082f31ddc42b83470f4e49dc41190dd20ee0e5426b919e821f126430140b58e3e3cda04ec0b500261e9c01c885f21da02740bc88510046006c5928b430a7a1b3c0cd89ad11bd02d63d38039013a217c428910d059e269204ec0130f4e217c87680390046) (ReplayFast.packedGroup 6 0x6a043c087003513be2a7801a89cb152400d44df804e296a26ec34b17ed000600088aa899b17749f5421f8a6e213a078c0f1043d131e19d8a7a896f219443044ad93fa036a1b6c55306d9012e4f5804a894f13346f744918a6e253a1f4c5ef07d1123626e87ba890f0eb43b1402b805628da242c5ef0a45120603395fe88eb00ac4dc446f8b06224a03ec6e500f911ae37084ee866b0cd46c0445b811234ca0adc54702b511362f4917688970f3c51641c3838603f221dcc2503150bc631d9078829f0bc40a74321864205fa21ac781102d107e3728dc0877b0ef40c8441d97de15ba20cd51702d9105eaa6818088234fec0c043e3a8be15ba1f0d2c303010f56837856e876f4e3c2a043ab96be05fa1cbccf303150e5630c801a86f3187400d4377957e0dd63628abc86e71b1422285e91c1e2924304436fa9e62e6a1b6d4f303110dae106883a86d30e1c9ac401380263fd2161c01305850d66009841e8393004c0e443518026218a1a7c01309ed0d3600992a2868f004c21a433980261ff2192c0131f050c46009887e8093004c024430d8026200217fc01320610bd60098c0c85d3004cb0442bf8026546a15cc0131f4d0ad600993e08567004ca0442a580262d6213ac013259d097600992ec849f004c7c5424980264a920e5c013156506460098b3a8317004c50d418180262d220bfc01315c105e6009886882db004c5a7416180262c1a0abc013164903f60098b5681b7004c58b40c580262b2a05fc0130fdd01be0098b4280730cf44d540238026001459d8b4f0a82008c01c8af5181a41141e3838d189e13f43d2869b0cba272c4e289d1085a309c486888111ce21fca8d83f9215a0d7a01cc01300722c5c59d8005169e01bc00d80130a8202fc8238ae0817f004c2a086510a6e0d5450d873513b2275c623892519ae204443685930c022b2c1c2839f294a1b3c09382eb1b5e06fc47093ff116602cc04ec13102e60faa037c013169e00142a0806f281220444e28c0f013a02fc9f0938c813b192c67590df26ee20cc12c814905e60f041c1406f8a9e0bac4d1806f21be052406b8eb880df268c17580bf12ca1d24641806e8047004c01c8b3b169e00142a080230c96194400d854f013a1e5c3a48c0d1abe051c1e0861d0c2e45c425987531906462ca04409d8026001459d8b4f162e00e401185410ca2006c2a7865d0cb6192c50d809d139627144a888f7121a02fc57a8c0d078e0e3406280fd024e187430b80db0966320c0d6806902a2055c3d2845482af22d44378133014e158a07ec01315ea21fc1b040db8a9e18742aa861709664274641806901b653cc17f40c580262d3c57a838d000a15041e38b3b0ca22b2c9518390817f153c07e815707aa031405f8c83077e1554179837c82af1ba40818ecf04b60bc4aa481410702009491140bf87aa031464183bf0aaa0bcc05f40fd8a9e0bac4b289a31906031430e84b3290a44fc05f40c5828205b40a440bf989a4ffc2aa8161002d02760098b3b000a1504328801b0c9600e45a78a1b19ae313c4088acb0ade0e7c17589651346155c6418b43294a222c1498157002e01be6af81471a360582011c013000a15040118013162e02dc50d873513ae2774623887d19ae2034408869f073e133c52f86f304e900e60098b3b169e2c5c002854114361cd45ab8b25086a14d405b90450ade00e400d809d073e01bc26281bf19a202d44ec89d710f2254462389671c8502d63f9914d0859027629a88111b3e272c4e281a112a233346078c5d0ac6163c7fb8cd50107453407b406f8026286ca04839f290a0f044198e0d13b227744a8887d1c86359434f847509da0cba01cc013000a1504127802399aa2b82002c0130e6a20ac011801b007202740bc8083000a382c5ab80bf016a286c59d8b4f16862c9421a8b1700de26c405b808d084603146b440b59056382c011801b18e24d940098b5713fa2e0405a8d29001625e44da86a10d3e1fd41f88811139627140bf89511246228493685ff126a35942018f9c80df004c5ab882b1c16008c00d8a1b16762d3c5a18b25086a2c5c04680b713622c1c062926d085203f44bd8979199a311c4928bfd217201bc0ec40fd8026286c34f8517001601144ac849108a627c2062c94d182e2544663897913962ff434f90b9065d011e2ff860503023d02002c083008e05e404e80390f4e001437387570932031438f86ef0046006c79b8b210a7a17fc92d8a58818b004c3738757096e1264010802300362d3c5a18b2503b203f4367853d12d623c40c58fc111c2273c16a9116800b004c0bc8039039600148868b4f16862acc5658db115c10016009821d0396008c00d8039013a05e40028b3b169e09245a14005839600e404e80830dde03144d98cc7000903163fa871f265900160e58023007202740bc8083008e1e9cb0c80450bd2064406287570dd2036400240c5818a13542bb41918fc242643ab8441018b12f428080c4800b17a4022821d0046006c2bd857d08821914396816b0666047407580050dde34a40d581908397008c00d8039013a05e404180bf039608a636996188397004c84e8b4f164a004c59d86d308562c1c1c28e8d13e9070e00986d3254902fe0098f00816f0e840d18d9e811b1db491d8ec712f2131c34f40859dde14f40578fdb11c623c430040838106))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2652006c0a90a8213a400081810ece1b4447089d9136e15040c8818100263d6432d865d0cae1b44493898511c226442f983cd079e115421888d9126201d412281b5001a31cc390846280eb115449b86d1179a34e4006840700ea31ca2f9c1910ca214dc7ac451b8fe6207c41844e98002060405487670eca146c2a081910cb6197432884e903021b440c583c7002626dc4ec89d711c232c4487898f0a7617cc1208243009117ce1af8d3907162a422e5c0cb0d39147e29384f3002d0da60bf83d706aa0da46c4451b83021d943b380a9000213a42a086d10322062c009817f028a0f5c4eb89df1bfa243c44087230dea146c437883b11d206fc1c581a30c160d7a28dc243041a225a274c355062107fe1888eca80031bb417480db030202a42a08761000213942a58827070a07fc2b783c7136e275c48784e90afe15ec1b3801b024e097483b8441006513a627284d5098215e439085e902c113562ca93450035130677f8dfb25a2164a1b3ceff09aa408c9af859328fa3b640b18e2283ff152c41384e523f240340194193818a05fc1a689d2825306440c0911d02ad01de347859280671c840b040018dda0ba40c080a90ece1d940c8876100660d9c03b81290526005c2a08651079e20dc06d89df1102276447b856f03021b440008ca3075a0bac6c28e4904fe0252094c1910a8219441e7883713be22044ec88f70ade1b4406d854102f6000465183ad05d636145cc9148800305fc328818b018a0d347f9800105de21d4146407786ce1bb417480db00660644054854103021d9c3b286d102520604328882f13ae249425080770ade062c2ff8603032615140d181fe8327060425084e90ca220bc64389d70a3624944c781610bfe180c3a385330a7a049c11c815705e247e426083810fc60bcc233819282530d9c0c880a90a8219440c087670eca062c73989d713ba249443e8a5303f2321c390832f0a3e25044a2842d127e04a4300853d0b9507e60d181a103f10d9e05480130a8100ce0c880a90a8217cc0548541078e0d540c8865103021d9c3b286d10316243c492860d00661cf41b3860e806702a42a081910ca2062c0c087650ece18344c789250da200ca306c9250ca21832307c6010be237f21b3c7d70bfa0d9a019c7470bfe090c2a180328c1b1e7c3d087370c0604b409581f88c170fe412082ca8bf72494487902d025629422f9c9d71ab502a637682e90ec2215c05480db1a1e07246ab40a9821a1bb4174885703221d842ad8537015216cc07e85c10fda05842f98dd3109a48043c245f390ae41a457e87ed0f5e1e1400b820121ca1a0407d8045031a154c6ab8d59024604740b8834b1a9902a608686ed0a6e060417488570da217cc054815715fa0c4437990568be704342ad88570ec2355c6ac8171125a167a054c1910b6a06043b387650da2160c1a387af0f5a005c05485f28bef1c8c0e540a9821a14f40c0818b182e249449385e71ac2158483382d50ade02a451f8127035a17ea2f9c7af0f5a005c0c8810d0b6a14f40c087670da2160c1a3818b12b225e404286f31ad2415c4a682d5124617fc83381270be217ec0d68fa3093917c62b782e50295179e49285e7094617fa2f3c925124e419c172888889bf217c4284449964e05b466e8b18844b0314112918087db068c0184225818a08941f6844909be2afc226901c84c70b447ff87c904c6178e0f9847684c70adc131444d889a182436244df959a4e8c0028ac90dae04346b385de88930fb442f8abb000a2b2436b810d0f0e372c4ab9093157238a47228639050e0a2c55f853721862a7c91a897f0e121b8c22443ed821a0fb43c38dcb12ae39140b880690b3e0a2c7f58a8a87db0314562834d159a04944da87270e4a3e1454f8abd06e62afa112c00515921b5c06289f3021a0d542f18acd069a089455c87610ed21dac26f8abf0bce2b141bb8b6b136a26cc4de8c47171e21f440883a10fd2268414188b30bd61f5c43a9147041a0ca41e583ed08aa193c35045eb924a1b7c4d382e3093a011a2f3c0c509b61f6c649901c89bf03141aa810d000a2b2429b85e710be2bf456085b923ca1ad48ec895505c60b844da8c17188e249487d84de8bcf14dc0628ac506ee13247c289b5182e311c492805d0dbe158443684de8bc71bb40628d4110ae1e1c130834d158a2bf41bb8abf158206ac3fa8cdd08c2117435a89bd08be21f4253869e844b0314566834d0e4e1c9454f8abd101a272c6378373157e3e148848ac5044a2b021bbcac5018a170c2e383768bbf14dc791433b96ca05fc19d81ca8bb70b6464e45d78352143436145d18bca139425b400185b60002023c7d7008d0ede1db8ce2809715b402543e987d21b4a2ddc063254d169e2fb86448b4317dc323459f8bee190200ec5f70039007e2fb801e8b3b17dc31f44c18bee130225ec5f70979130e2fb84c28037186c00d45958c2a006a2c9c617003505260a4801a827f04fc00d45858c4e006a2bac62b003515c6317801a8aaf184400d413b8276006a2aac60d003505060a0801a828f051c00d454f8c1e006a2a5c629003512be257801a8a9318b400d45278d06006a291c6730035145e337801a8a2b19b400d450d8c4a006a285c6230035140e310801a89ef187c00d44b98972006a279c67f003512ae255801a897712ec00d44b38966) (ReplayFast.packedGroup 6 0x3d9a135c20902fe0cec65e422d8dca38ca0ecc6e31b85057600081810006057400981d913be22044ee89d7131e243c4ec8c27045909562a38f92845b01bc415819103161d840bf82b5045a15bc71d81cb0ee203141a68c5b213e34ec1778387228e1bec7d580ad041a0fd41af873d0d8a01541658161099e239c22b842d0cb6230a116c82b056a05fc36b816d00de06440c58761090e03141a682ef0df62eb402a81cb098a3e848fc8239104e178c724420782c206440c5815704923eb47be8888806313140188fa082bb0604000806f0ec205740628cd7138a303c0ecc9b7079a05fa0aec6c5020305843b880a98e52072a03ac1f518aa16f4384406b8292006a032d11d18023f12001c00301b60b54000806f03021d840bf831105ae0b8417180c50ee20394243816d0ed61da4362816100ca15040bc807524b209240354075888e4bf40fb89ae80d706440c58157068e336405b89d9051a33347d6861280cb05840b68191031604340218157068e092405b828d093a184c05481d8808703946e285bd0ab1000e16a800100de06443b0855b000616cc2e080fd02c201d408687ed02fe0c4416b80c503fa010c2a8859d00d62bf4032815d020253cc11186e5045905763f6815d1b7e020c3f0920282bb15443f6810d10861e1434484c302ba095420f415d8aa60dbc06b93e3019204f40348b9f21ed019689c8fc304d6020c03290be80eb1d84000806f0006156c07e81910b82058416a80750fb605fc18882d7018a05743818d4b286e07bc0fdc069027a0db203ac5410ec2000403780030b66156c07e81910b820584009818100ea154c041864b105e27644c3815d06de114c639817f05ae082406281e583fa072a0aec6e31cd1020e2a983230b5501d6000806f0ec21b9438181ef010900561a681fd0675000e000807502da00542a081810106000c15a81e50fae158c4db89df11021bec19982fb018a2eec1d6831081071f5c3ea82d50302131426584d10ac225346078bd3002626dc6ed8747078215bc018c23923f20dea001c54103220ad404187d703161dcc02a8997133a267c4cd893d0346146c4a4890b13b227744ef895110fa22042b185611f4600c40ae865d0cb610941fb83f908aa000c1638348810715043eb818b136e01544ec89512bc901d600a85410fae00040c8818103161dac3b4807505b60b7466b89cb138a273c4a88c0f10fa57943f989b701e60f3c3fc40758a820b540378181018a004c15a807522e2072c1c28c4280eb15040bf82b505c2082403a89b6802b0c44000819101060074062810d0316060400589790ab6202c2ce80150fae0b54037876106aa05fc17082e303f6441c2b080cb0846570488d855129e6154c064813d0fda1f9c57e81cb040e210c266823f8e520582103d11b0aa61544a79810d27c601a4103864b0d121a7c2618276840f1fb442985b1099a1eb420d41fb8ed625344a88923139621b43f48047893a22cc023406b8fda473c03593e881070004037816d0106021600e80c48107010c18840158fae1f54000819102ae0d1c00e80150a8204340418951199a15842c6808509a22fac0bf82e108f211d2041c10d0fae06040c5891d12d625ec30085ff1f46336c05987370e7a128c25080830ade17c416f82e506b609cc37d80490e720aa448482070691020e059818b06aa04c445b800302fd0056000834703f60d1c0ab87d7032233342c780af047e2e444bb8015010508fe666858d09da25442b0847b17d6129a0fdc9d9002620ba041c1570fae25ec4bb8ccd181e31744ad8082816b303c62e80b480ab01544cf877281071f5c0ab83470106163a054caa51f5901d63eb89d913ae25444c38c470ac6158463988110802212200fc7d70ca2431c417400d8292153c37187e680030034000801d85ae05fa000c76103021d943b386ed05d202a400084e9001a0ad42b78541018a328c00f801d005a032c3eb833113b226da00ec3330ade03141d682d5062601d4048801d02ca049c2a0819102fe07ec03485490ca2449482341fb8a824f8c0f883eb052607ea00ec165003a07ac2a4806883f705fc17182e1039605943eb86ed0ab606440c581fb00ce167c2aa854f0aae05241ff80030e722514146823f034627644ee89df12a221f4440872f07ee0584018884901fa159c20a846708461f6c210401f89d215bc37682e90ec2328c1d680a90002003415a82d5062e0c641da8075012209fc0348549003e007406b4091a0324ffc048427f82fe0b8c17082d50632032c18b87d70a8206440c5827f03d6364406b829307fe1ce411f89d9066325443798566847f1fcc631845483cb253460789b680eb02240488094801b02a415a817f0002003429a81570152150400984e90ade060437682e90ece1d940c8876100ea196c41c89d913ae309c4c3898f03ca0cc41948c730e421c8c075833308a605840e5834d0bba01140918ca31fca42fc2d441e58a82064432d85390a76004c0c0818b041a20ec30981bf11b60a745e684eb0346321a03ac53502ae14e429d86d10be61d9c0c8818b00ea197441c89d7131e08fc106861303c908fe0c8865d10722764613817306620ca4390872301d60ccc0b081cb0bba011467a40758be6062c43b8c210a6a14e43b286d118e61c8437a8463125e24cc49b886f084e129411f8bcd112e)) (q (ReplayFast.packedGroup 6 0xba2028c17f00fa0d340d7810d0302150404d805101b60004376817b1a8205b20bdc0c505ae062c3b587690566488434b8e6111ee32c404780cf060d01f60d7810d056a06042a0809b00a2036c0bf800103161d8417582c905d205b403e85030a1a44fc03481f7063a0c5c00980cb066645c417283a10fae1fa41b58cbc80fb1d84000809b035e0b24174810d02da0ad40c0854100a2036c0c5807d0a6614d40ab85150b2616544db89d7188e21b43f4883b035a15340a4407d8ec2000404d81af05920ba4175817b00fa032c18e822303ee0bd4048417b8ec2000404d81af059205b408682b50a820e14009917080fb1d84000809b035e0b2417482eb021a0b94166837b012a0e040bd807d05eb05040a48069095e14b421e84e6859b1d84000809b035e0b2411c81af021a05b415a81810a82014406d817f03160b32172c7610002026c0d782c902da043417482eb056a06042a0805101b605fc0c581e103ee0a4411c82cd80261b5c97289b722e20b8417189d913ae0e844a8898f0fd2159c3a389350a0e127c88c42c98a16328a13ec4231d921c1a0d7c09b035e05b46a0800083c309f41668d90835f06bc2a08013035e014406d853701360d540c085410ed605fc0c582b522e220c41d089d70fd222cc2f541af830201c404d80010ec2217c26d81e10f2e28240b08729039633040d780c483c3026c00084db0fb6217c028807102fe06043b081e105ae031466081cb02fe0b5c06287610e52058410bcd4b0a5e4c0a0f0c6d709b61f6c42f8afd02ae036c29b817f06a2231c47f8985129a23cc0f080c51982072c19d82090e3a0cb45db858683c3136c3ed89a902fd04063ed8bde813704041a680c502fe15bc1e1805101b606040f082e902da3f8c4eb809b021a14dc7f188ff0ed61bb41c3817f0786062c84f82bf0dae0834a6285db11e6033c10b8d9883c300043b0886503c2142c41041e18ade04040628387069a05fc1e1831100a2036c0c087610a6e078436b83390bb6238405088f3019624440758d2304ba074c09386f5057b01bc11687030fc21f8c37180c883c3014406d85370ade05fc0c081cb02b31b5c861410180020404aaa82e8820305fc2b783c30622014406d80010302062c3b0815902021b5c0e58c552aaa330411687090fc21f8c371816d08460e340f0810d10be08cc29b821b06722384325894d12222a74425856706c20ab42e541e182da0e342a080131a1905660fa81cb0ade014406d8181020305fc1e182bf0dae430c613853713b2043404dc9b70a8101460ac809b00a204020acc1810ec200040bf809b1c5205b43b4876b0dda062c06282b3069a0b5c0ac8541021a217c0d7856f07720f0c7f188ff057a36640e982bf1c72072c106826303c2047c03488cf02a20b2215ec56f031623cc486836106be04ac39d8243134221d419c41af90be04340bf82d715fa136c0ab87db0a7a1b5c46388f3135105660bf82d70ed61bb40c583cd0d2e39847559221035e309c4908bad02b2085e0f088cd1341026e000876101350146000876100a2026e71482e880a311340004003868e05840ab8249013500060c086d700a215040868003000201bc0c88761000e0a340b6821702ae0d1c29e88c711c6271447288f119ae313c40889f50c0203142b7838502c2049c17580911fd5085e02885410002001c0018761042d0ade92c843f213a151c2e9925922b213842d3931302ca07bc1b642178a8e1fb4037828d02da1b142e982b7042e076411694f3273a0c9a15bc5d30a8e1fb475882b705e653cc93c8dc4856f154426c80c505660d3468b428d90ae255c0e48dca800f060436b80510a820434001800100de1d8406d8537056e05b442b89571b9605c42cf828d15fa05fc2b78e452186001c0e5428d8322036c29b8157068e0ae407e828d0e3225ec6c38d4908ba118425342b7800601442a082b7018a06040288541021a000c000806f0ed6064406d85370dae062c47189270bbe23c447f8385071a0e842b787e905d6310c15e42c78846415a15ec17f01b614dc0c581cb0676082428e9147079610b45258f08856f043406d81810dae0e742ef428d81fa415a13fc4131c2505760c8818b02ae0d1c47c405182ba036c4158003000201bc0c08761002609fc146805104e6092c0b68179057a0b3c16382b6857b036c4158013030209cc037828d049605b4172817913d20b4412f82bd058f0e1416342e5845a01ba15ec82b057a0b1e15a9170857b0acc1758d90856f1f444f487c9057a0adc1bf837b02821f8c685897e849713bc36b8277045a09b4325851f1ce60b3c4eb898f05520b1c2b88549103a01a40f9824b08ed0b1e413801b23f212642a684d30e8e0bcc3e58239057a0e0a154c5550292209c3718d7523f109b6116813302820524371854d0e0225fc27085948267164c1bc85710a92153425f955300d2140402ac2d10b350146000800302ba09fc146801301b606042b7817f043a1b5c415806f0322062c3b082f51bb6202c4ec89d713be32c4470890f131e22040288385070e09e41c58827018a15c42a481f500d211dc02a82391f4101461eb853b06be0d84120826d048620ec30988e7132e22dc165877307f201440d08132851b06042f980da84ff004c001826b839620ac0bf82b504d509de8fa88230a9247e2139c157068e) (ReplayFast.packedGroup 6 0x3c04981910096060417f83a30ca239cc4ec89df11ee309c440865103020004062818b069a0ad40bf82ef05ae460c7f98c690a8a004c106849d28a902ee007809300de012c0628157068e02ec103853d025305fc08dc6cf1fe502ee049800f068e055c037804b018a066c0c082ff023627644eb8925074614f484388e105ba02ec1e783d10bfe128c25080488177012c062811b13b206040ab83a30a7a238416e908713be22044eb898f10f600040c5835508e6156c00987430e82128c309850711b624a45f180bb0dee0bf417c83f48237003c09440938126003c0cd910d0b9e0d9c0a7848a81270ebc025800f069a066c37787f5136a26cc6078349097e0ecc049823106cd024e3fa89b3181e26d41ff8c95054e331c29e8e8f03061c547a7811b2106024a203c4070bfd0ffe560911d15910ece60784bf054e331c5078b37163e2b147fc853d1d1e0ec684186cf01250ebe0cd83a38a960d9e2f4900d0af647e407184a4840f152c3bb8827032a47e202fc6510ade0f1c06283871b1205fc10389d913ae277c6778c270bf6220405284151f56017a124c0c502ae01bc2b782d9078e0cfa118c54b1c920ebc007804b069a307425f83490f2e0f041d84207832605fc70d88f283331b9c2588756832b12cc00d818f87fe051c3a440bd8fea26cc607939f0cc22bac64a8dda809b2b043308198801f18cc02680bd144a216463c8169001e178484b400f8c66013451280bd1bd6255c3198a250bca118400741878a8e1fb42e68677084d013631985e5009a219429786cb035231e4410404d8bca012c1a686331fa221946a085d11ace3754026818b02fe05842a080c5030215bc0c39055096d061e1c38699054619844ec89d713b6277c6778c27121e220407790eb1ff60d7c1fb806102560a24121823d033e12743cf84591f1213fa026c1870a8e063c585872b009a2d1a0c7c633030e17942a3814d009618cc454818f231a2b1a0c3cd411baa18cc0c3906d08ad061e319906d009635046b385d11fa217943198187031e15ec2c084251ae1063e6a0804b1ace21941a680cb01c631e441483851c460c0c47987c9181e1e5c65041879bc60e8a087d0f90461012e92b804a80e72cfc1e38aee8097012c83b863b031e043c931842b049210f41d983ad030e375403981950fea26cc607834908a106563c1863b09ca12cc2ca801b0d1e06543a4912a80e7012c1d68dd520ee18ec0c7810f24c610ac124843d030e01cc267845680e7012c83b863b031e043c931842b0492039421e84c5075a0e140c384e5040e15fc3c683670b2a192c3fa8dd51366303c2438d8914462b940398af88857012c83b863b031e10f423c8d70840f18ec27282f5040e15ea17ac4e5093e15ea025c2f5007610ac072804b0981133e60e834889870f048a48dd48983443408744bfa01e20bc3288b1e895f006c77f8592894b31e4413449f89ca1354260857885eb0bd472489eb021e039420d8730890f20cc59f447b8c9a194459442f585ea1ddc41342f5a4ae555417a447981ca17944af8461884a16021a4cc3905462c7a17aca71021e115c538810f05ea284439842f588c229c44138c790492043c0c3941f20462e043fa82f51366303c2208349273d1186931810e88af31ec5a344419baa30e47ef8ca085eb0bd43288c1d2699063e072818e887b41dc1d6856d0f22111c2c48315862a15fa09bc547026d10962099012840f12cc26a410f884a2f4439a817f030e3f4492b87770322150415a80e5040e152c724881d1506411c32881cb13b2275c6138925021e0afc2b7410f85d6094c2408de1024e043c8f0420781ca06440bf8ca328fa209c45483110ade063c1c28157068e42ec35589d913ae27744ef80ef184e3334487887d11020ca4729835f07ee0fd40da81a304ce081c5f84425884a495c2a044279b7e29b46f44425aaaa05fc1e68a7105fe0644212854b1c92411c32889d7124a109c0ab853d22c6180418880e5024e1202213c191084a152c0bf904713b221ec72483b314e20bfc000806f24b2497c21181cb0dee1cbc0e9816100763612212ca7100de020453085f68843151c930441f8412072a0c7c441031d106e1d98a6e830f0cec92f83e914e2066a0c1c1870305105612b80d28793194c22a41a5879206920ffc343137e220417789c0835f1ebc42b8b630f9105160bf81ff0add042e01e8865010205143259468807b1e6436b850b0c66036c29b8e4704ca1cd4000818b007a238448889910e8252ec2518d410ade0f1c0d782430cca042a01ece470f1e21946a08e470ade0b6401e80c4851f2084412828f0b2a164c5e59546829712e42ca410b8ade0604000874304821d040c5810b0942052c1c5903d00911006259875c87ff05041eb8ecf02910f5e25d86e70ead0f2e7f1907286df1f8c373814907010dae8f6801a86b721d482f8612806f176401b4327897216ec07483268693192c2ca43458eae55242598068806f00dc3384059808a0162198c0690282164a193c07d010e0c8e25c85170b290c4e60280e312050c1e259859485f71e5c8e042f58282006a174c5cf06890b96226823e859b05242c9421798aa085a164c5b3029906be29b83c71072275c49284910bcd05ee3308fb88137019c03185a080fb140c286806880a3125428891568003026c00080511a82))) (q (q (ReplayFast.packedGroup 6 0x243c607931710663284a2e9555017a06dc6ef410f821e4d0a0e4d30115f1043eb0c852f10ca003caaa834d039226cc0878c0f0a1635049cf864b2bb9043e1a689b3181e4d3408786610cc6281c5868ad70a6e0f3408b41c9839212b20eac1470a46164a0e4d1090be906de1c3839083670cf45724183808a123a0a7c175136a20cc6ed88f5121e0e420a6c2bf03950366294844301b104de4ec82d71fe104a657c846b071e0dc4567411383fa2a9a080c3fb04e20fda06cc4b309cd02ae0db82108153470c88440a5867a38e2035c13f0b25019629b8f0280bf13bc2ca404b810e0b32007c04b014a003c146805e8097017c02587870d89012e0528541001e064402580c500be01943be86e100d615bc16c8387078e02a46ad89d7121e0d7c11c875d201207643808447097902a602580a5018a01ac2b7838705b2003c02f80650dc21df42a0854b09ca40ac7228315087e02a405581cb078e0afc13580c191fe1e5c487920e81571b843be897f071e08b409f93a90b2642ac918851e815315042b783c7018a0e1c0c881571912276447b838f03a60d346d5406b801e017c03286e10efa02942a0819100960314035817f05ae131c0e5838f0e0207cc2238e49206d01ae272820680cb02942a0804b018a00040c080650ade0b641e380131bb61b5c62d945513b2238409384990a6617f42a5801a80cb02940b0804b00d60d34032406b814a02a2032c0a50a82003c02f80130002060436b819102c21e1c0328e7513ae263c3a0804b018a076411680a30a8239d44ef888113b2309c47b818b056a05fc84f82ef05ae0834634849c80cb003c02f80a5002601940c0824b015101960c086d7000206440ab8347223a01944eb85330a7a263c2a587290e82072c24c81d9045a01aa052c05f015602944ab8dcb0f0e39241458fea814b003c055805f12ae372c3c38a8a807f0f0c1c387f5014a26d44de803f03fe15142a1890f10fa14640608a4e8157017c3c386c50156044c06c92f500be1e1c025800f069a040447989b30fea16cc37783d5037a34bc0ec822d03a653cc93c87028203003c1de86512485036602f804b069a040406c92f4820313942a582c90fe90366025800f0156152c272805f0f0e209c06c8e45104226cc60781010c96149c28f84f3273e1d2429886e103a9040672284e50b2616540b1902500d2319c2d8828b020103661a686ef0fea26d44d9890f181e04a476193848157017c3c386c525ea012c007805f069a04dc0c181b3015626cc60787870ca220bc0fc81c88157151c3c387f50b6605340ec814f01b202aa0e4c183026e194441787252ad106ce377847b0fea26cc6078cc7036607243c384bf03f308c43cb83f283671bbc3fa89b3198e303c23d81b31cea072658589f5165106ce5918df1160906be16d83408307003c1de41378226017c3c3804b069a152c2728827070a47e4223857f0af2032c2d9856b03a6047a089c05f00961e1c3928374812704b41e2405f8306012c02f8225012615bc007806f0586072c0bf804b069a01bc36782250ade0b6408688571a1e07247228d5718f237ac0b481130a8e1fb409b857b0afe173c0d7411382ae000c29e811301d602820d7d16704fd060e02f800500be156c007804b021a0894049834d0e3e060c3f68f5115e20e1c50982e715ba1c9c557819311fe246c69583f501d60b04b0c815b12a606bc42b8e2b08fe09520c9c38705b223d44878e89124e34bc1818ffb06be151409581b10f72229ca6840a5870e1fd44da89b3137a00fc0ff88f5121e1b7c7cd8b8f10fa14641818d3b014a293a0c1c6ef0fea26d447a8c09137a21f44d98cc7166e2c845788b410c9a01cc29e82d91a5e0e1ca62853f060606cc7fb813b8a0e3c8205dc1f90d4d024e130805e80e7068c32f405f88a2024c025800f00be13942a38249207602ea02fc093001e012c2ad80730322060c2c1813b069a017a09dc19b0306173c0258073018a024c2b78387078e152c2bd80cb0276192c41989d911ee064a09dc54b1ee210dc2e7857b05ea0bc42c98127255602e4321813b18b61ba412882fa8307012c03980c5012615bc1e382d9001e01bc0cd834702ae3b0c4ec88f7067e17a402580c50ade0e1c2a5857b0196064a039c04b012601cc8c0834d0ab6060c4ec89d713be23dc4878881181208d416c83c7070e34bc7fd94ad06060d7c0d8812f052a416445088d70a0e3e6c8304183801e024c0398183035719445c040738356066c03985cf0a9615ec04982a713b223dc025834d0196024c8c08dd704690a9e3258d888357066c039854b1ee210dc2e7857b01260bd4178804b0b26049c95580b90c8604ec3748251094a359c6ea91c1070a1e5c7428dbd1bb501ce025800f069a024c37787f5136a26cc47a8c0f198e06ac0268349097e30249a08073054e20b47618ff915d649ac29e83b08357012c007834d0dde1fd44da80931366303c487854b0252060e419871f268104a632581ab2722164c1e394ae81271144049800f207614cc02580bb018a04a403740bb89ca037c0d685470fba14cc1a691ef0dde1fd44da89b3124a303c6638c5d229a20bc4ad8e8f1dde115420386af0e7202bc38a8926812711440cd800f012601bc05d82f123f2060c3bb8827029e173c391848b039508c6419882f07821e5c1fe41838336) (ReplayFast.packedGroup 6 0x3c441393ff0ae215243f1897e81e30e1440e8d23095e3de205ccae5167e3bd44d98b8f067a0b5c8a38cc714461e1c59480bf0ae6072408b80b91f5e33747dc845f01e22c2c44a81ad0782021c09987e70dc605248d9837d0d1e207402541338fc639a417940b98c963e543c3826d045a021a006c03d167e2b9477a89b3171e26d460b833d003e1e1c007800d09de02e457287870a3e04cc57c8f351c7207d416782030cb104ce17583ad194615549ff40b9807a2cfc5728ef513662e3c4da890f003e1e1c0d08af91e6a375416f8c5503ea08b409986e3024e02e491783608343007c3c382eb194615c42a4806903ee00b413e8b70801b2b9459480bf0342072421182eb1946446c2b88549001a441403480cb0901068670585608063003c01e8031069a1fd44d98c0f003e00ac0dd878703421e64650824b096908c662a81f50fc63b246fb4031807a06c4015801f03da26cc6078031269907b67c28ef5002a4e02018c03d036200ac00f80311f0a00540efc725277d00c601e81b10cb6007c3c386ed101626d44c78799136e32841e0844b09860bac6518031133a08e42b885490e8601a41328772837706c40dd934d13b233346378f851dea005456b913126f906ee7318ef5182234da0d8cadb067a068660e8d368057003c58d8ad5079a0cf43fa90631365007e01e800f03da064406d800703020bfc015801f0b82012601e8191001e036c29b85410ca2062c15a817f10663d147f989d713ba15bc0628925131e017436f887d075a124483385ff024e128c25090190e7208e444887a10e85007e01e81ed0322003c06d802b0a8201bc00385370ca206040c580131cea3d64390801f13b2275c4ee821f016625444c7887d1e0615843cd94bb19b61a7c214832f037608ec024402b83da15040c0806f05fe00f4007800701b606440c58013005616d415a817f025e068439189d913ae277c29c853b0aba21ec613898f11021bdca5d81b104d221bc30981df115a236c13a8d3b213e03d47d5829c8343094412e402b83da1504009806f05fe060401e800f000e095400780db0a7614d43eb8541007a06440c582b502fe04bc135872313b2275c4ee89df10f6309c4c7887d110252ec01580c5069a34ec84f9147041a21bc45688e901ea0684080402b8a76062c17b82310ade08f412181df10de1bdc4a18721085e0fb4015425583da150400982ff04aa0976062854102fe3c2c097425583da150417f801304a31504037812f0e4627640e588e104620c42057c1910316055c1a382731442447466880af13b2275c4a88ccd131e3c0c72894bb0e82117c0dd846c8493427406b831a83db07b49a1423185d60eb41a592d324520c5c070854929b508462ff869f0806128423e84a6840f24942b1859120cd03de3f980f683f31c7c77a8adc805f4f7c0178adc81ef249c05780f683db07b400789fd120207e40ffc3cd1af507e638f8add005e20c20f6c03d170106de2a4830682f710ec4f94145872e281a097c2b5106104b61d68822822f47d413b85711895043e16c838720ca34ba085c8f524fe249a05ec725246a2bea050c5372bc9024e2dc85f4809b2ba455f9565078e05d4a2c403d90ca01342a082b5007a1ddc0498821017a142a049c17f2aaa031416b834d0eee1cd400780db10ca01bc3678d410ade0e1c0f685371de623843ec8d07014217b4472891113b223ec107825d06be024c6d5812f01ea418446e88b0812719840bd883902c21e5c504403d809a15044328181007a41ac026818102fe003c06d854105fe004c6a0856f0622024c0ab81b706a2275c0854093807a219429a81450102192caf6404d809a024c0db80bd021e4d0a05ed5550eee21946a086e11806208405e8e45022e391a087c04d036e024caaa834d0eee21940078d411baa359c08780cd15ba2b543678fee821f0d3448c89b3095a2f6c8c08235295a0b0491a8b02819b303c5c79029194102f64328f2d15120e9a049c04d0b06003c6a08dd5036e02f458d8ae5169a2be419e853705be056436b88c70fb227e405088f3122608349a186ed2aaa2b3c1c38d2f0126176c1af8b55047a232c45640bd809a06dc6a08dd5001e02f456a8adf0a6e1b5c4db89d911c255546b340bd819a043c3c3804d036e35046ea88650d32003caaa8d67017a04b429b8bdb03f232f46508cc313b107e63cb8a092ad104b65018b1515d22afcab29317070e316c65e89d9124204ac096812f041a0d6c35440bd9baa26d44d980bd11ea303c3668ca10e0651747c88dde819b35ec02681b71a82003caaa8d67069a3d446ea8583095a14dc8c08235124e231c7f9838711fe275c47986630cca0c0c65080cd0fed06de432850b09de145414740bd936a26cc6079317106214dca338dde809b219405e87772aaa01346a086e1180620847228e470a160a0408bc28b20121d745f284bc809b02f4aaa834d0eee219400781b71a821144aaa89b511ea003c1a68d67180e37544d98c0f18c607b402682a3161a2b5c29b811683db21942858f2c836f1fd488685b3038214bc02280510f8d02f60878d41001e02f458d8b2915ca2d3436b81c8821f55541a640bd821e35046ea878710ca02f42978a090fa21e5c24d82c10562328400b89d913be144c63788810fea16cc0f68de4817b35046ea800f03821fd44da89b311ea)) (q (ReplayFast.packedGroup 6 0x5fc2b78387037a08b4adb838f0e02021ca1b81d303e610e44bf8dab027e23cc0878c0f09250126007800d0eee0024015846b007a012403c838f045a021c0f995b70dc21c0421c943712fe04fc087864b1baa017458d8b3f15ca04a45df81ec80bb0d3476189d902ea31bc1bb87f4809300f41a68d671baa003c57c8ad1083a27ec5748aef1dea26cc6078b8f21d60cac644914719aa007e32d865d10ee0122004c00900de003c06d8541001a1cd415a817f003e03141a682d701a200ac2b7838710660da44ec89d713be23dc48788810d9e348c7788c691ca60174ac3402b801a1ddc0a6800d0eee063c8fc8f29010e00ac0808c6504b20dbc9574101a3f20dfc1298103104d0346004817f003e031416b834d056a01bc00780db0a8200f40c8818b001a192c1a3865b0cba040427786cf005615bc161838702ba244448e89d906be0fd46ed82a104ce291c5fa402b8eee063c8fc810f06f2094c25d8e96803f00240bf82b500de15040068777007a007c2b786cf00560ccc19d80d10a9212cc4138385020220cc7a289d70a660daa080c64b068e13bc0db40d18eee41dca3e857100d20b440f8822f08ed00ae0048541001a007c2b7806f0d9e0c440bf82b5001e036c01e8191031600ac2d985c102c203444198f4513b2277c61388811afe102471d9147041a03ac0e5886f069601144748123033e0402068c009007a064400780db005617040b080fd09de16cc2a0800d003e15bc03786cf062205fc15a818b0eee192c34d865b0cba06dc732815d20ee51f448e89d90ae20fec6ed806905821e5c95f83d70106035c3ed841b0e220c72015c0090a82003400f856f00de1b3c188817f056a003c06d803d0322062c39a802b10663d144ec89d713ba277c29c853b184e243c43e88811afe10248a38fa3041a184c45b88db0a0a28c41ae8246805700242a0800d003e15bc03786cf06220bdc0bf82b5001e036c01e819103161ddc32583470cb6197427781b728fa15c4034826502ba24744ec802b1e2a1b3c21688a1037e10bc82b853b10ee0c3c47f8c1701a2204a0aecc2711c221dc6bf414d8a9212cc0ca80e9010d043e0db8593020715c403440f195aa170c56d4009807a0024609800f0959002600484508057068c1c583f68013003439a803d001e00240158dd5095a0d345c08d670fea26cc5c78c0f136a243c47a817b19421fcc63187a508aa08d446c870b021e249c55c88770651012632d865d081a22c45aa895480570034004834d0fea26cc60781ff0eee20c441987970c960f5c081804b0ae21524034834523f2094c1b74009807a003400f800f095a2e040fc89b51366303c6c4803d001e003400f84ad1baa2e0411a8ca11af6197432b833d1dea26cc5c78008803f1ddc0c783ad194640642b8854928e1003601e800f001a064406d8007030200ac2e086d70092007a015c00d007a003c00380db0322007c29b85410ca206040c582b502fe20cc25489d913ae27744a88925131e1b7c43e856320ce12442ff8cdb0026029c51f84a109461b5c3a187390476115200fc00d003e1e1c376803d056a05fc0e489d913ae23dc613890f005615bc18880f1018a0d3403c83871ff635141808303024e03ac0e980cb057903c600681c913b200ac2b7801f184e1e1c118814c8057007c006817f0a8207244ec8c2711ee0ad400780db007a00ac0629183083e0b5c37680f102b900ae015801e839300340ddc541002604ba0d0cf5f0b863d920c9c9250a6e17fc00a84a3035e22da018c651187219547fc88b5002a25e44da86a107de1fd200ac537182e081a006c00d003e1e1c01e800f00624f7440380b90376280c9508ad50226068400a8727079a275c553819303fa2afa0ddc5c30a6e2b6c7ef83cd10621b5c39389d9155a23840fe82d706ed068640393dd0172280c588956525422b540898651002a1c9c1e689d913ae277c55388f7184e263c44081fd06ee460c16b8ff305de31a41068545117a127446d94648063003400f803d001e00c40d08b1b169a2cfc5728af90a6e3bd416f896c834337543768039088227644eb89dd18de249443e87f5082e14dc0d886510422045e29b8bc5187100e65888ad515d2194401c4031801a007c01e80311366303c08b8b4d1672411c56f4117803e00c44da8925182e00343c386ed007a003c08b8b1b15ca14dc19e86df0ac2255436b89a70846032c02e82d505ae2b3c1d68ca3147a00b40488165156e049c2cf8605098a128c3948474822f003400f80311366303c01e81b10ca24d32089cb11208e2b52018c7870fea0ccc1a6833b24523f0c2708a3c801b003c01e800d100e02e400f93dd006210746ea804d0b862b6c69b872702ea2ab40fe8ac4809b0134393811281732c542e18b388063007c3c3803d001e003407e80310b863f7c1258f648063007c3c3803d001e003407e956504963d7a015c787194615c42a4806903ee25f4016400d807a003459c800f162a2d349e28adf082e3bd44da89b3181e2e3c644802b15e632843f980088057003401e8b4d001e2c5459c93c515be3bd44d98c0f19122c8c4da88f5003e00ac56480f1106900ae006800f03422c52006c6d70056007c01e803114462cfc572833d1dea003456780b9022e28a457c411795ca3bd44da88f51f2a03c608b84ef0f0e09b4116851f0552) (ReplayFast.packedGroup 6 0x44018819100de003c06d8009000608940868005000e060403288ff12f20d3429b87210d9e062c0bf82d7228e23143ec804920ae264c47d842f0f3600ac19780ba80cb00c400480050302000c112810d001e01460bf82d706a10126067839b210100c600480050012043400780310a6e12b2018c009000608940078011006203c416b8f51124e26d4081403180120434007882b000601240188537069a1fd44da8f51124e00f46b340499c160d343fa89b51ea2249c38f8bc88063000c008834d00120894086800f14062c545888ad505ae00fc01e8ae880230024002800900060894008817f05ae0d34086800f01b614dc037818b10b200040c082ff006216cc1a88721118e231447f816111e6264c8a387231de200ac0e580490fda19dc90d90ed084e0f043cb85531a761d040d68a4b01da1272024c5b31a820054297935280630024086801103020bfc0008003044a05fc16b834d001e036c29b806f03160d4446388e3118a23fc4a688f311e2264c8a380a100ca1e6c01581bf050621c421681a502fa03b40c283290c0e083424e402b83ba0e646914015801219eca8240118012216400886772436010400a83e5031a30d4b0c4015801200f4008c00910b235048869619008a17bc2978e2b00a24d4c26f808b07c9000e004800500220024001800f0056422406d81910b8205840fe81cb02fe043429b818102b200542b7402b802201bc00185b300120434007802b042a1c840b09555008a0d2c42b92091fca00c42cf400380060124235801100120434024856f062205fc00780db000614dc0c086d702b2415c0e584230f0e28f2001c01100de1b3c004810d001e036caaa80030a6e1c840b0804904020ce44a685630196215c90485dd008a0d2c7f2830a80930024001803d90ae2bf200cc64f0791000e0048005001204340089555003200542b78311001e036c29b817f03021b5c0ac81e50005006600881572aaa00241a38005002201bc367955503220024086800f01b614dc0bf818b030200542b7831106720f0c10d8977110a0fc435040118012001400c8011001e002484493dd03fa0682018c4e10aed00aeaaa8014802300ac00887f506660cec0fa897d24ce25a2008c009021a004429b802b136a305c2b0842310ae372c4ab8787147a123483b4011801200ac844800f15aa0cf43fa89b3171e215c3c3801500222ba451e94fa805b0cf43fa89bf110226f443e89b3198e26d44928c6f1406382c58686df0c9a252c935917b00e632b434f85ff01de13b4251849d0e721ee422a81a50df62f9c11d88b9058a22741c48130805700240028019aaaa0024086800f10ae006438f8af1166e2c4c56e853705be3bd4aef89b4803348241d682eb025a31e4989816501210056007800910ae16ba006c6510a6e26d44d989bd1272305c4928c0f10fa00642b085ff229a41d420189ee8013002401e800f00561bb400a834d001a062c0c8854101b605fc0628651208e14dc16b8cef1fe6275c09a86eb037224942ff9067081602b40be87b9116203d2006c015069a00340158009007a003c0688015069a003401586e100121ddc01e800f005a16cc9ee80fd01e20ddca1b838f0e02074c21c80310b861c9c556822d12fe03540c1816902d640aa018c2d7079a280c58881130dd627644eb89df1d12500410688f7110208b465382ef014604ea016c34d0fea26d44d98c0f022614dc0168d5b006100b65c78c0f15b62b141e682d7230620c438b8926802b003401586e100121ddc01e800f05ee32ec19d80490322150406d82b502fe072c32890470a6e27644eb8c27124a18042ff812709321d7486881c70e921ea42358701243e0afc0b983ad05d6316421180151d420ab44f3802d02c10126006802b19760cec004803d001e0124068cb1b167e201c29b8f85136a305c5ca856080930124006802b06aa11aa024c00d00561b843bb803d001e01249ee80fd083a46f40998ca3091210d43808b8d04b610e40b2836c809300340158cbb0676002401e800f0fea26cc6078113009200c456d4049801200340158cbb067600f43fa89b3181e411c7b2402b801200f400780d1005601240c8854101b601bc0bf86510a6e1e4a024d40500921142080c33d01e101261a98355009203c416f84ad00ba03344d9404986aa1fd402480390ca214dc59b8adb05be3bea068c0d10322150406d806f02fe0314328853702350346228834d02020342081c05d095901263fa89b3181e0122080c65116222cdc56d8ac50a6e0b5c77d805c80570024006803d001e0bdc01581910a82036c03782b502fe15bc3288537208e0eb417589d913ae25444928d6d0c0205840938c591e524ffc63283eb02e6065c0168563002a032c1998318805b16cc07e85a90aa6119c69f401593b2309c4a889d70a6e087c2b1801504ae260a015c009007a003c0158dd515f22b4420e8aef18720cf460e402b801200343bb803d001e0eb465182eb00562c6c57288070a6e0cf44aa80cb005a4b4c48a83811bc205940e6859e80570bac0068777025a328c1d68009007a003c015833306762d7418c83b503ce167c06b86e7033208143df8e5f2c3100ae015803d001e03460248c191839017677a8b8080931c7c9ef402b88a2002401e81aa8013003400486e10eee00f4007802b08d60124062834d0a82)))) (q (q (q (ReplayFast.packedGroup 6 0x12ba083c60912fe08b4083418f8a8e174c6728a4925ed02ee7f189b50fea0ef42e38b0b00e7026c569403d807a06540c7885f00de01cc39181cb0e42058429785e10175065601e8541018a01bc089817f05ae0ad434b8eab0e261bd43db88308327248c24c85fe831f00f4089818f00de001439989d1110204340c881130e46076a0c7c123007a1504037807302260acc062818b0ab6063c4ec89d711ee311c84294a51d2a203c1ab86f5114e365a0c7c18f068e064a0c7c1910fe6326c39187210d9e044c15980c50ab6160c0c6818f170a272c43d81950302004c73a89b717ae2f541e78be108aa1bdc46c81dd03ae09120cac0c50322160c0c6856f0a8e072c0c9864b0ca2031c051859306f215d425d8e9d00d20bcc84782d1078237e43e4419399aa05fa0c7c1130dea007464b418d8fe6044c16c8fe31bb60f1c76188ff09fa2f640bf82570fed026e7f188ff07961c4c18740038006026a0c2c003056d05f600185a682f3000c2d0417780061122011c003004505d600193648233000c08c417180060efa0b6c003069d05a60018a6682bb000c8b2415b80060eda0aac0032635053600191c48297000c20c413f80064a5209dc00325a904d6001824e8267000c99e40578006015a098c003212104b60018a1e8253000c5a54123800605e208dc00315c5044e001816c821f000c566410380062c6207fc003167903d60018b5281df000c58440ed80062c9a06ac003077103460018794819f000c55a40a180062bda048c76f118100f6001871f158e2d14039803d021a00145e48f5100e24b045c2912f138e272c06588f7184e2384180853d03a6586459087ed012230cc26d80eb15e234ac56e4091800604340028bc91ea22b1c5a28071170a272c470853d164201cc53f910d184e23dc2d9815b02ee0b3c13d936b1f820bcca72821307060dec69a8182807b1c7c01e8b2101422d1c0398091136a275c88687f52c3216cc2978eb526a6143c28480cf0cc24f7a067c4e509ee165201ec0030e3e2d1496080a10d322d1c5638a130b06033cab38f51168201c401e89cd138a27444c98c0f11021d048d88e731d2613d4218888d094617e40d788c6819f000c03985830e3e2d1496080a10d322d1c2ad8091123626d44eb87f523623a4c90a80cf0cea258c2e440cf8a8e160c34c84f70a2a295c2c980a326810246001871f01222b1a050c0030e3e2d149608ac7168e02840018b37168a275c56e939727bd031e2c287790329014e0018052817738ac33e90d90d920b446598baa8163000c4da892700a70b5c571404f8006287c57b933d05b20e1c0ba8ddb1d86318c0aa94ad1d260fdc14d8a4711ce0b2c027805318d23d6c05840858eb2228c3e482ab05a501ce0018073010a05b406280db0046000417f80bb021a007448b40bb80060214039816d018a335c4e28c0f004606ea042c9fd000601cc8c0871f168a1ae459b4073869a02ec039806f0d9e036c0428003018a05b41598a27017b157c96340bb80e601bc019807300de036c06280bb003a043429b852f0d9e1c8c2f781cb008a0b1c24b40bb869a0214039806f0d9e036c06280bb017a000c29b85830a8205b434c8cd7139627140bf82b5184e303c1ef914714ad02f600180c502da231c4e288f30566203c37a83008177000c0b686cf05724882042c073010902b61d280cf144d01ce4fe800300e604340028f510e3e2d140388bc9122d01ce03996188147050474e818e80e7000c38f8b45168e460403980a111fe2b742d292128143000c048cdb7168901ce00180730baa460438f910d0a5e2d145098343008a3ad43fa849708ce26d4680844f188e3f8c00584e315e213bc0ca803c80e7000c8c0871f221a14bc5a28a13164216e42f78343008a3ad49a987f5092e142476f8465136a34042278c471fc6002c01e839509c6063c57840658fea26cc6638c0f12b6206a028c7f502f6012600589b4807b000c5a28071170900c63938c308033150c2a287390d7a127400c8602802b13bc28f800e802312ec1bc400f8296164c0a3801680132afc29a8ac0800f14dc74f4003801e00240868003044a001c00885b310ae00146e589570f0e05c40188d41018e18dc00a8e2301b605fc0c092350a6e01440b088ff0b6e05646a281571c2e072c075843312fd00c600380091b96255c0b880110006043400780fd0b3e00f47224015800e00246e5895702e21e1c42b80110006003c6a08e47002a388c1459235038219dc90d90ed01fe2f7a008c00900060894008817f05ae04340028181000e372c1c28787001e00c406d402d8b2e1d0a008c0070012372c4ab81710f0e0014001822506860434415800f00221a642cf87f502f639144da89bd06aa00f447a887d0056336c11082d715be398c0c9402b962a00b456a4011800e00244ab87871b96001408680110a6e00ac0248adb15be391c36b828b066e415a024c02b0022001c00489571b960e143c3800510ae000c112810d0e4a1c9c0188b39160a2ac4723852f080900c629b86d720ae1f6421188fb29f21c22015c0090006089416b8d671a822b6a008c0070012372c4ab81710f0e215c001800f1622192471180bc800f00240018225021a003c00880310316036c0c88537000e03f4002803d03020bfc0bf856f1ace0f0c1c380510436246c34d8d30800f) (ReplayFast.packedGroup 6 0x3d46db8ace8023007c00889f3157e043c01a8ac1001216e488489b5136626fc60b8c47181e331c44090fb12b646c440d839f138e43e437d40358022043c027800f007a145427781191b922b2401a87250fea1c9c55e85b3153e14bc2eb8eb5008a016487c860908d2119c5b98dfb22e20bcc0348379070a07cc0a38a69002d00d636b8583021e27cc34c89b5137626cc623898f1312303c43691b1106220bc69b83d1111a1c9c27a84f90e821d1c63989a1036a2342008c01f001e00f409e8011006901566dc9108806b00d4096810301da05540a581292212334436b89bb1366030c8f28989181e0b6c16e91b11c96168c03d872718e6234c055403580aa36e43fa814f0b6600d40e0409f8d7e290a02acb0d1b721fd439385b3154e4bc401ac52f020a3ad402285170a222dcc2eb805500d1004609e8011027606840078515007a14bc2ea8727019e175c022815d02362dcc16b806901ee32f2008c00f027a013c1aa801f02ce00d400887250fea2c141ce86d7277e2b4c4eb82d7021500462c18010806b00f4007801f009e04f40b380350fea1c9c1ce85d50a5e13bc28a85d700ae1e648b883cd013e2a8202bc05715bd027e75a804500b211a42338b731bf601a41bc81f3028e052400b86e508b500d6007804f027a160c1aa80118d3226d46238e95137e22044d98c0f137626244c788f518de4d341ce8b8523623a4c1848a57111a004441684f509f21b5c01a87e9013e1d1a0b3d565073a45c41e68ad4827b003c01e804f0232007c09e81a1001e00f43ba8327020a04d209ec13d0382166209ec775064e05b409e816682db2c346dc87f50e4e4bc40828aa682cf36e40a7d1091dd904f63ba8327020b14bc08241198eea028c370851509de164c1bc85030a1a01f425d834504a60bcc3cb848907060e141e0917112fe04d2027c01f001e00f40278b1b01ea15045678af91fc623fc4da8725161614bc88487270bde2ca455b8515008a175c5728b7300d238e407bc1f305a2080c9b5404f803e003c34c804f018a036c04d856e815b13d4446409b82263f8c4eb891b07260b6405683c71bb63a4c1fb8c630f4a1afa027c01f009e026c07b41099fc6023a07bc1a1203a070406e409b809e007c007852f0136043c08180ed014204cc8848387029d026e9d1809b13e62afc55d8ac100120f1c2dc910928de271c4d989bf181e220478a86fb00c9026e9d1803d011e3f8c48d89b513ae1fd42d983c71d86376c1fa864b0f2e0b042eb9244811f2bac57485b90231013e027808f203a003c027808f2746160c34c80f72709013e087804f043a04d2047c08f1576026c6e493a68137003c80b803d0dc20422047c09b001e023c01e40f79baa03da047c5d509de14544f0808e813746bc04d84b48213175428a808e81ef3f8c4eb891b1e2a3a4c52b408f8a5e50dc2eb897e80c33f8c60f401f801e00f4226801f022603142a08161056604f407b810902ae0604000801308ba203c4e589c513a223dc4c38c0f110231cc3948e9310622794030808f079a2db209ec113007a03142b782d91fc63aac4eb81d31bb632e4009401f801e00f400f84f709ca35ac8d08eb11ffe247a084c0f709ee13940ea86e10eea1d2405f83d7153103de27b80f6803f003c01e844d027a059c07989b5188e042400f81a082cf13dc01e84e5027f35ac11691a0827b003c27b803d01ef13942e690b70a2a03dc09e85cd1ffe0c4a09ec60902ce463a07bc4f709ca4682079c7f5053216fc0e740dd8fea007e4da8fe32709003e007801f0226031e2a08023017700040098079856a50ca00fc00f003e03d456788071a51007e007801f158a03fc69480ff16222b6c02bc5a50509007e00780790176031c3fa89b51366303c66391b1003e326c076813f02aa015c66c8e51105e1c5407b401f8fea26cc60791b1021e04b45c7858302ba046c41982d70652007c69d40c78fea26f443e89b3181e26d46238c17007a1bb402d89751272204407982791b7221b48d88a3b085a297c45084d109f502ee0b68abe80f3170c55f8103073a2b541e6806d8d2e1c4c8b8400f807a003c08980c50a8201b40e590c902fd01b60c88541022601b42b7807902ae02ec0c080010f6e447205dc0bf017501e6091854102260dcc03c800100262e144e28c0f025d01e63ba8d2d03b2111c06e406d82263f8c1e389d719120632007c06d1f2a01b403c803d235e031c37787f513663d9460781950246003c06f903b26ed031e0368f6500da01e48d7803d018e0ba409e40c78a8e048c4d98c0f001e0ba406381291a6e046a063c9b3181e31bc0ef8011a4422b22007c3630f2e1eac41788310c9619441e0800f018e028c8998011041506563938ab1223a2aa20b4c727019d04f676987f480db00f4091806d027a2b3c5628ac11d5a1e5c1b18dc8827b01b409e813f02d104f603686ef0b3102ee3ba819903b20bca036c123007a01b405d901c82134e9408740bb807a048c03681a1007a048c03692f5007a048c03680bb0346063c1de806d088e10fc06e8547027a1d8430481950ca2042209ec06d088e10fc179822d1c5e0b440fd40dd85e6151c3708775060a25fc1168749027a03743f541a387aa1662036c4450b9e11bc036860910123fac0348577045656520d0c72501dd06663ba8cbf045a037a0cac1410aea)) (q (ReplayFast.packedGroup 6 0xce41ac85450a860f4c39c824306ca17f43a2400fa3922b9a004c011001e00f40048113018a150415980290dc21dd402781570cc214f40888cd70f2e27140c98756809f1b84089805501b614dc0274055822617340bf90c90d46072c318863512fd00a60c581130302000400986d7170a27344e28993181e52ec3cd87411ff239cc4db829f094610c40d7898c801300240d0901d25ea1c94036400980120044007803d0dda11cc226800700aa2b3c0878abf158219848dc80a90b721ad466e83cf07a200a202ac44d00aa03d459486b716350156226800700ae04b4076814b020619840548cd102ee01541e783d108be1c5421881af23c9015e226800700ae335c69489cb0b72309c9098ad680af1134003828515a90026008800f007a015c00492f50a5e1134393807b156d0026004901d0012004400781a100b200c2004c00f007a015c004801100fe1754226852f0cf202240d380fb07ba1b0c2d4800302e201cc04a8483138634b438286e504bd01fe226852f00f7175433c81a701f60114361800300e72dcca15811c80af015c97a80f5159e003c01e844d1636335c69489cb0e4e23dc55b8073169a2b940ad86d705ae02f202bc057203a01ec02b803080f7015c008800f00b20682036cad3079a0e740364059807a016472d853700a217141428ad280b317642a3813f031e18c431a843f020d015e02b9017001e00f402b80731bbe2b2436b8011001e00f42268abf0a6e043c4f9852f1d6a016455c90f908a6108c69b92e522e248aca1989d905c60b841cf89a10c26127444f40738baa14bc370877519721d2491887570f96005c284822b0929015e01e800f0022015c09a803d001e004402b844d1ebe14dc39382851541015e226852f08e6160c34c821d1d6a114c2348017052601cc02b810302ba046c0948537026e26da02bcdb90fea01ec29b8cd700ae0a144e589c50dae261c4708c0f18e60b6c83a8ff916d901ee5018ad50b920a1434b89630a8a150c106850680e71dd4918406180a23d7a02ace01221100260088009022603142a0856f05b23f8c1c988ff1236275c6ed83c71d561e941fa8be70cea239c15f82ca80130024007803d00aa03d45678af90d0a4e8c7f189b50fea1c9c39285b3156e2c2c226807f034e03ec0228097144d015602a81a100aa01ec0048011001e00f4226810300e619e42ea81a701f61c9c067804507ce0474740819c80ab01ec00793a300aa40741e3803d0a5e20449d389d10f2e372444087750e360fd202ac07b001205cc008800f00aa3f8c4eb93a30d3211cc03086611d8501867f189d700c20b6483a8811144e272c4e78027011d01ee008800f270a01ec55d407381da0f1c054401f8e4a0f8457d86d70bbd0026008800f0d3200f40048113018a15042b782d91fc60e4c48d89d701aa026c1e38ddb01b60a8c5ec8eab07ea004c0ab80cb03a60b043ba89030f7a0a42004c0090342002480e800925ea01cc004c011001e00f42268009003e03d40768103026602a200fc011001e00f42268009000e11cc376801f159e2aec5608abf0cc246e405485b90d6a33741ec83db0053334422f8568803f0024007803d089a01fc004800f007a11342978699003d0026007803d089a004400480f5159e2be43428b1b072628142ef81d30dae32e45a64009801e175401e844d00120044014810f0142040c16c853702660e1c05683f707ea067c1608727019e3ad4022846908ce2dcc00b817902de060c10981e926d500a6007803d089a00440148abb157e14dc9d293a713961c2cadd40298b0600f4239869900f60b640308fe30726220c5028a2713ae272c4e781d3005232e49cf86650cc6023e7f189d71e2a10c449f88af07260b645aa85c9111e177c36d835a8013002480e800925ea00240d0800900e74e1402ac72500e50026007803d0dda113402a808f159e043c55d93a30011023e02a800f007a1134008808f00ff03d457c8b1b16523f8c03f408f8bde00f4226852f0d32007c06180a0803f00f4084808f2746246c00f83c722961dd43a4871a80ab003c29785d501562b3c0878abb27460f1c82280551ccd02ae01e800f089a004405580f515f21a1458d93a31fc6177c47f870f1afe2b92055c03d001e1754008807b0156030e16c844d0a5e04cc08183870a6e02b4a5683f70582067c361864b1eb204a43ba87490d6102b648e891911c2303c3858dda8157003c008807b27463f8c4eb8f5d0baa14bc361819f1fc6246c6ea83f680f700f422680a115d214dc1428ad080ab192c8bc4035850e0782004c3c71582043c4f98abf237216e488489c7136a26cc4df946f182e311c44080090df6297a004ccc7181e043c1768ac113e62afc00491b9185a43ec4ad881b0ff63c1200fc01f1fc6246c4da89d70fea21ac1e394ad07ee376c3d08c6305820a243cb8dbb24a9007e574805515d5004600f8011022603142a080db006a055c29a804f850a05fa01ac01102260acc2a080c5009e003c34c803d0b0604640c0800100261b5c5c2923b139a246c4eb89931d2620c44178741079e02b2008c04f003e004458d80f5159e00d435b8b28806b2b3c007803d0a2a13bc01a88ff136a1c943fa8727161616cc55b852f0bae3ad40228ae50c1211a45b9806905a207cc3e5936b04060aec50e909f006e051c1e08130806b) (ReplayFast.packedGroup 6 0x217c01f803103ea1dc41a58f1914ca25f438287030492587418f84130ec21f7c1c28233006e07044e34037808200da01fc003002e00ec01e800503fa113401f8727154e2a8c5588aa115520b7c96f403d8076005c002810d007a1bbc3fa89b5188e20343b08055189e4e1202ac00303fa1b1402a403d8006005c08681850e4a01540fe938527ba2c1456989ff15f62dac1e1803c80ab1c9c5518ab115420e3416f8054809b474c001403f8bde14bc42f810d0cee3574620848d02d605e201dc017000a00ec42f910d2c3214bc715867d0e3e14bc42f800500e22bc465b838d13a2271c44085b30d92067c17383f6807701c488696190e3e000c5788b37071a271c2e181e2802f000c00b803b026a007639281fd01dd005e00180170076007457c838d15ca0b7c3938ab719762d3436b85df0ee22c6a00ecdd5007600fc00e8003071a32ec3938aa105be204406689c4807f00ec8d7821d00b24e1200ec01d0df1005e001803b002e1c9c55b872503fa2c2a01ec6d705be0e344da89b328de311c48789a7171e32dc1af85391dca1fa40da889a802f000c6ea803d0076005c01f801d13661fd40e081fd029e013201fc003002e02fc01e803b197601843cb8ca113b2309c637814f007d018600187750dc20f5c84e87e72406021a00bcdd5007a005c3928727003a27144d987f500c20f8cab493a680c300ec6278059800607f4551401d981e2e3c65089b70e2651740528ade802f000c02c85151baa00ec3708775002e276463787f5141a16cc21a852f003a175c03440178a2a13bc2c186991942362463187970f4a0f5c3ac8757111a12cc25c8173002e47fc126807d00d601a202cc03d00b22be459f80631635016601e8dd50e4e01640308aa715462ab4031c38d0b86349a030c00303fa00ea01ec00300c2139401e4061800600ec03087270ee22ada030c03b1baa016417484450dde34b43fa89b3181e4b8a02cc0030e4a2b9c506838d2ad245c202bcb7f0005014e0a28a02807f2804a94403b82ea000c01f871f16424434b0c80530fea44241528b130076089a029c9b5188e4c22028c3e92c3100fe01f81751baa1c7c5a38af116260e34886961900a22cdc2c58003009e1fd2028d0bd005d013e26e8eb4807f4434001802d2c3214bc542909d044d00f627b93a0805b4434b0c80298da6000a00fc2f700050076281877f01b10026277851500fa0024198401195a6171456a400f83aa0c8c00b400989de0c1a001c34d0006044c1598009000a00040c08225003a043436b800f02ae14f4852400f80121fb40018113056600140008181044a0074086800f09b60042007c0090fda001400181810dae044c1598001044a0074086803d0bbe44bc06d80cb0a8e174c454857d088e10fc0be80631f7e059403980108007000c0048029044a001401e800f009e1c94077844d02961fd2007c009021a000c007801f0382014472d401f8012043400282250006003c00f8029007a00b426d87db007d007e030839d06420b5c00f403fa86e17bc297885f26a625fc33d81a90d9100b601485ef0a5e003c001800910be0894002810d005a4d4c33d9508805b4e8c8a889b5235e0b643fa801f80aa21aa007c029007a1134004800f09b61f6c48f806700c625fc018400f805200f4001800910be089400280d51ace003c22680dc801f11341d5800f007e3f8c00f88ff0fc214cc3f280df014a1c9411681e904061c3c3898b050ec2074411c802c807f003c7f189b501e5007e6b5813f04c646da001c009044a007c014885f15fa02841c38053000a04a433b810d007a1b5c01f81030a6e531439288f301de0c04a348c4103a6000c0d4807e807f007c014803d089a068200fc0090052217c57e93a30cee0894002810d007a359c01f8057270a3f8c4da801f0fe9015ea348c41000606a464b81d300fd00fe004867710be2bf4a8485d90fda00f42a3844d1ad61c346ee402980120894002803d00521bbc3fa803f009f043407681290a7a1b5c058403f8dde1fd44da8c47021a1bb4027880d1d2a1dac3b4817b0f4601441ab82d7114e00fc2a289a6807f23d40698334805300a40b4802900120894002810d007e016403682d7073a015636b85df1ebd00fe014803d05d200c2014c009044a0014086803d0052046c09480ff0dae00fc081853701623e1201fc2d7000a04a409687ed021a156c2a383730ba6063c0778447087e171c083803f00c6038c7df80a111520bcc0b280568053160c0048225000a043402a80590dae01b4014807b27ba34a203dc009044a0b5c1ce8cd7144e325c4e580cb03a6309c470853300f501fe3048ea500d101ee02285dd0012089416b87ed007a13347588785059e4dac101832d01d616b487b846705e6057a014c06d05ae04349d181250052177c47f891b26ea2c447d58099144d01b60788d2880b302e40288b1480ab00f410e80090fda0894002855b0a8e0dcc2e9818f088e10fc083815100c6038c7df88a902ca015436b805900da01ce179805680db4e8c09295eb144e325c47f891b270a1c94a688ad3114e3b748a388ed04de0b2a02cc2d51c3e015e75890f480ab1044694404f8dde2ce450b8b230c9a14f43fa89b518de311c492923b1c9e50842ff84cb14bd00a620e805115d100460898815138a24344e689930ade05fc0c586d70f36))) (q (q (ReplayFast.packedGroup 6 0x1e004800700a200d40064009800e0144006801700120014008885f09b61f6c01880038bde14bc00194370c12019c02d81a9011e1b2c0b280648023001c004800500a2003400b8b65021a20ac00886ef0fea26d460b801f00a6002c0158b10803f003400e800700a2007a008c007001a00240288043002e2d940868f5f1eca3e142e180110991000e10b800280eb01d400140438086000a052c421000502860c28002813f070c001409b8286000a04cccbb0005025e4be8002812b1dc4001409394de000a047c223000502261138002810f10d400140859422000a03fcc23000501f606b800280f74274001407781f2000a039d4dd000501c6969800280db4e84001406ba5fa000a033d13f00050196846800280c736bc001405f81ce000a02ec0e50005016e070800280b30c5c0014055863e000a028c2eb000501361d48002809307dc001404783de000a020c1f5000500ee0f3800280730d2c001400da21a0024006803d2c3100b600184db0fba217c17580e5274248e48eb93e32afa3f044238c56801b05d40048005005a01c440689cb18de12b4020805d01e10026001800d000e0bac0048035802e05a2017c00309de048c17586e1014643c404284890a3e1d4c1bc400d8006003400382eb0012007e018801780060d2c45d400d800600240fe8f950006002400b801d03fa1bb40068b651ebe00bc00f814e801b000c00b800d0a5e00240fe800716ca00747af8537005e12d401a89d913ae277c4a88c471102054c406886d0df61d8401b8727124a001c1aa8ab1134e1b7c3f482e3008d00de00181fd05d61b8421a8219004e50dc734921f0e9201a409c836c806b000c00481fd000e00bc006852f10621e5c01387272791009e00187750dc243c421a8bb2803f007c29b800706aa26d44d98c6f182e311c4928c0f02a62034408886d1ff209e4013402f879a12d2013cc631476297c48284d10996159c89480a71305005e001800903fa3e5400180070012003400b80bf0a5e17bc34c81fd16ca0074175802f0fea26d44d989bf006e305c6238c0f110205144368039106220cc3cb864b00c2175c01386090dc61b943e58149006a0b4c15782ab070500be00180070012003400b852f0bde07f45b2801d005e1c9c0a78aa6801f01f40074039879e0f441e68ad7185a027c01d402f800626fc44089b3181e001c5b2800905d600bc1904037800626fc44089b3181e001c5b2800905d62b54017c3cd19aa20c432587970bae18243e582c1006a0fd41c28686802f000c29785ef0a2a13bc2eb84cd0fb650dc6a58068801b000c00481fd000e2d9400e8017001a288c59f8b1b100e01247c2400d800600240fe801d1ebe000c0038009002e07f45b2800d00b63d92006c00303fa00347b240178006048c0fe82eb005e1dd43708017014639a4042808701ae29ac3a4402f8006048c0fe82eb004e1f8437186e51d92052424080c9282640fca79913f2b32123403b4027800650dc6a5913f00d2050407082232825003e00182eb0146005c00740098012443200dc00301ca13942f494cd0afa15d42c2843700d24bf40f58149090100260049618802326d4013800a8013004400480030a5e17bc02284970846001c175822713fa01347d98c17136a2962008d6190012114401c871f166e1944017400982ea0024b0c400f810e006c00784b302290026001800705d60044113834b008a17bc29794dd1d6a3f3424b8069081e01f41dd800900a2041476280370096322c0f38121062e032c1c2800300e201142f7852f092e108c00382eb044e27f402685f50a6a1594647880e80a3145402f404d8006001c175822713fa013c049400980060d2c0228fcd29ba01a400480a3006e041200bc0030146005a008d61908a2000c369812318320044020c1c50e65004600180070146005c001800701460bac043801120324ffc6d78c6507d60de40cb87530eaa12ec3a78189068900e600186d313f9005e12d8f290dd244fc3bc84008023000c0038385227e14ac00380a30ef212cc3e383790f2e192c6d34007802e2d9400180550ee2005c19981f514ca001c0868c5500822f7c5b4876121a6108c1c28039102a272c4a88fb30022040201cd2cd002d00460088050806f140c28b84ab0729001e001801706662d946ea81b3006e00e402a81fd197607d45328b691a962f7c20b897d063e01345ee841302c6053416a84af000e4b92028c33d064100e60018b650ee2014201bc003002e01045b283330072176402a81f514ca31546a5897d063e2f7c3b08385029a06a401b943a80232d94027833d0021013e0278002807300e402a4041867a046a01cc003002e01040808b65066607f465d81f514ca43045b48d4b082e25f45ef831f0aa6108c0d88163029a12bc08b803880ab0d4c00b40418006005c5b28771045100fe29287a90f95003629b85c30ca21fd44b9800c807714d403240378c96463a012c0030a5e17bc0fe834b008a3f3424b84e301a10076001844501ca17a481c858101be11c40128222802f00dc0b48003006e007401d8037002e068401ec0030696217c29785ef1d6a01147158497081e3f3433e90d919d900ee01b8169000600dc00b800502521b5c086834b007607f40fa877114ca25f46fb870502064f7416a84230a6e415a01dc175006f000c01d8017007a) (ReplayFast.packedGroup 5 0x3c2a080110002004c7c082e50321004600d800a801f001c2a080150022003c0008013000e00bc03c85408023001c00a800b003e072c11f84450056004200ac007001615042b780490132072c00a87971bb6276461382be802b001c2b780490016005405f80608037001c37087750132324c1924015805e001c005854109de003400a80ba801b001c2b78049005e001c2a0856f078e0e3400586e10eea02640e5817f06760c4415f8209018232f2005c00700de17dc0178031000e006c037800b02ae1504006866101b600d401189b102c214bc02183550d9e0094088900f1b460e141cf83a113b2275c3b0876d06ae0ae449292311172419c09380b3013a018a012c797000e002c0ab8541001a1984037801b01b626c40b080350046010c0288039020a3ad402280730bde05fc15a808b090a103c74e8ecf19aa457c01f807d13be067c16080711102251a00dc00b001a010c003806f0bee001c02885410112001c017803102ae198429e8191013e023466880b700360f3c3d2914d22e2334c4ee839f065e363200dc02f0a7a3344330808d003648ec4ac897913ae27d46d984f11721006e01780310ede294c0df80b512ed0036003806f0bee001c021800d001e0004005806f0a82004c39081610302006c29780510072041475a80450bde121401282b5025e022c28b8511081e34043e589df22be012c1608881033e00ec1fc838500b1006e003815701b614d436780fd015d003e003800f00450036021800700de006c019400b800e01bc2fb802f0062001c02b804300a2150404480db056a014c0cd804f001a002c0c089d7136d003601c8051011217642978eb5008a01cc24b807708ce3a741dd800d0241014e003802f001e014a02bc00700de17dc003802f008601442a082b5009a008c029c001002650ca026c09b0149010e003806f0bee001c0178031009a036c2a0856f078e0e3403786cf0086055c29a831106720c3415c89c50cd2199c48889d9196e21b41af8ca101220a8422a4043800e00bc02680db008615bc1c6806f0d9e176418885df09de1454019852f1d6a011424b840f077634042ca404d800e010c2b7804900ba021404485e500da48e403d857d1afa024a021c0070ade01240378023008617da024c007005e150400080131dd5010e003806f005200ca01ac007005e15040c080131b4100c6003818a805f001c089401189ca0042015c05f00fe182402b40158eea1b8487880990146003c01780150a3e0de426b8066803f010403a811f0c12017c0354011802215fa007c00f009a014405186d9001d00462c2857500d60124034400d81d201f2004c09700d5)) (q (ReplayFast.packedGroup 4 0x36c3f68583001e058400885dd0c96020c3728047286e002200ac007001604340028181000206440068051002e003a009c00b001e0284086400f805e001c018800b021a064400281810dae0004037880d139627344e78951132621f43cd800f01b614dc390817f0026055c07e88fd1a921484abc4013800e01bc2fb800700160014000806f0322003c06d872102c204340c0817f0b060044325800d15fa1fb42ee8039008a020c010803b14ea08dc03b87bf176a33d2008c02f00621b5c48b82e305c214dc40689cd13261e6c4e7887d138a248c4e589871d8e12442518739125e2244231879d041e1c72007c02f000e002c0028001021a064440689cb199a01bc007815713ea058401485f6801f001c03785f7000e002c0868005030200040c8800d00a20132006c007005e00c40bf880d139a264c3cd89c51246243436b856f06220ce41c683c324a60d7c095823d0486090400c400b800e00bc2a0800b001e003400880db002a006c0ab86610026001c04c81cb047e00bc01880990dc21cd433085370dda14bca1b8087004e01a43cb81510222403c6d1839f13ae297c49284cb0bfd006e003802f0a8202ec003800b0132072c11f800b001a1dd400a852f006d0056003802f0022031a009c0010026368a008c02f000e0034005801f0396) (q (ReplayFast.packedGroup 3 0x5642b784db0fb6000c11f4001800e00bc00880db001e0034005800503021b5c0008017008200e416a809700aa0ae41c290a08023001c0bf800f0016043400681570a7a002400281810dae00b404a856f2186072a007c007001600240378081007a001c2fb400d805e001c005800910be2bf42b7838d000a060436b8001021a003406d880f0a6e0ce44e2400d8016002442f81868013001c017800b000a00040c0810d0322003c376800902ae0d1c29e923b12b225e44fa8161003a036c40680fd1d8e35242b989cb13e20a5c2518951094e161a004c007002a072c394800700160434002818100020644009800d02fe) (ReplayFast.packedGroup 0 0x7001e002c086800d02ae14f4004885f000a06040bf80010396))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449783 : (runProg 6 (evenMask 217) (s2449783,get4 s2449783 0) p2449783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h46 h51 h52 h58 h59 h61 h64 h76 h91 h115 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449783 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3100 u116 116) u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z3916,Z897,Z897⟩,(R u1 Z1644 1),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z3996,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,Z2420⟩,⟨⟨(R u76 Z556 76),Z3575,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1291 u58 58),Z4105,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3776,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),(R Z2169 u122 122),Z2786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3205 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z955 52),Z3936,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1687,Z2357⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4033 u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u76 Z577 76),Z3619,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1334,Z4125,Z1334,Z1334⟩,(R u120 Z2040 120),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨(R u32 Z749 32),Z3823,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1497 32),Z2211,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3246,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z3956,Z1019,Z1019⟩,Z1730,Z2377⟩,⟨⟨(R u65 Z408 65),Z3472,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1163,Z4053,Z1163,Z1163⟩,(R Z1902 u69 69),Z2482⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,⟨(R u32 Z1386 32),Z4148,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u57 Z2080 57),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3866,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2234,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3301 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1054 u69 69),Z3976,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u51 Z1763 51),Z2394⟩,⟨⟨(R u76 Z459 76),Z3530,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1231 57),(R Z4074 u91 91),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1949 70),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),(R (R Z2138 u46 46) u58 58),Z2753⟩,⟨⟨Z868,Z3895,Z868,Z868⟩,Z1575,Z2260,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3104 u116 116) u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z907 51),Z3920,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u1 Z1656 1),Z2303⟩,⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),Z4000,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1836,Z2425⟩,⟨⟨(R u76 Z562 76),Z3582,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R Z1295 u58 58),Z4111,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1997 71),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2183,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z988,Z3940,Z988,Z988⟩,Z1701,Z2361⟩,⟨⟨(R u1 Z376 1),Z3418,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1132,Z4038,Z1132,Z1132⟩,(R Z1876 u5 5),Z2462⟩,⟨⟨Z584,Z3632,Z584,Z584⟩,⟨(R Z1344 u59 59),Z4131,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2048,(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨(R u76 Z778 76),Z3837,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1512,Z2218,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3257,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1028 u5 5),Z3960,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1741,Z2381⟩,⟨⟨Z417,Z3488,Z417,Z417⟩,⟨(R u32 Z1174 32),Z4058,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1912 6),Z2486⟩,⟨⟨Z625,Z3694,Z625,Z625⟩,⟨(R Z1399 u12 12),Z4159,(R Z1399 u12 12),(R Z1399 u12 12)⟩,(R u121 Z2096 121),Z2729⟩,⟨⟨(R u65 Z832 65),Z3875,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1539 32),(R Z2245 u12 12),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3313 u96 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z3982,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1777,Z2401⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨Z1237,Z4079,Z1237,Z1237⟩,Z1958,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z673 70),Z3735,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1455,(R (R Z2143 u46 46) u58 58),Z2761⟩,⟨⟨Z875,Z3900,Z875,Z875⟩,(R (R Z1583 u91 91) u96 96),(R u76 Z2264 76),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z3924,Z919,Z919⟩,(R u65 Z1673 65),Z2311⟩,⟨⟨Z315,Z3382,Z315,Z315⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,(R Z1848 u116 116),Z2431⟩,⟨⟨(R u76 Z567 76),Z3593,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1307,Z4115,Z1307,Z1307⟩,(R u71 Z2003 71),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R u71 Z723 71),Z3805,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,(R Z2194 u59 59),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1000 u116 116),Z3946,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1715,Z2366⟩,⟨⟨(R u1 Z383 1),Z3427,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1884,Z2469⟩,⟨⟨(R Z601 u5 5),Z3645,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4137,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2059,(R u52 Z2667 52)⟩,⟨⟨(R u1 Z798 1),Z3854,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2222,Z2846⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3261 u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z3964,Z1037,Z1037⟩,Z1745,Z2385⟩,⟨⟨(R Z442 u12 12),Z3501,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u120 Z1202 120),(R Z4063 u91 91),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1924 6),(R u57 Z2493 57)⟩,⟨⟨Z633,Z3710,Z633,Z633⟩,⟨(R u76 Z1421 76),Z4166,(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R u121 Z2104 121),Z2739⟩,⟨⟨Z840,Z3879,Z840,Z840⟩,(R u32 Z1544 32),Z2252,(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3320,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1071 6),(R Z3986 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1798 u115 115),Z2411⟩,⟨⟨Z493,Z3557,Z493,Z493⟩,⟨(R u121 Z1260 121),Z4083,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1968 7),Z2547⟩,⟨⟨(R u70 Z679 70),Z3754,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2154,(R Z2776 u56 56)⟩,⟨⟨Z882,Z3906,Z882,Z882⟩,(R u32 Z1599 32),(R u76 Z2268 76),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z949 u91 91) u115 115),Z3930,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u65 Z1681 65),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3388,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4012,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2435⟩,⟨⟨(R u76 Z572 76),Z3614,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2013,(R u51 Z2610 51)⟩,⟨⟨(R u71 Z730 71),Z3811,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2198,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,(R Z3950 u91 91),Z1004,Z1004⟩,Z1722,Z2371⟩,⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),(R Z4048 u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,Z2473⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,⟨Z1379,Z4142,Z1379,Z1379⟩,(R u57 Z2072 57),Z2706⟩,⟨⟨(R u1 Z808 1),Z3861,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2226,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3293,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z3970,Z1045,Z1045⟩,Z1751,Z2389⟩,⟨⟨(R u76 Z451 76),Z3519,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1223 57),(R Z4068 u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1941 70),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z644 6),Z3718,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,Z2112,(R Z2748 u125 125)⟩,⟨⟨Z856,Z3883,Z856,Z856⟩,Z1549,(R u76 Z2256 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),Z3992,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u52 Z1802 52),Z2415⟩,⟨⟨(R u76 Z504 76),Z3569,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1271,Z4089,Z1271,Z1271⟩,(R u7 Z1976 7),Z2573⟩,⟨⟨(R u7 Z694 7),Z3759,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,(R Z2164 u122 122),(R u120 Z2782 120)⟩,⟨⟨Z892,(R Z3910 u91 91),Z892,Z892⟩,(R (R u32 Z1611 32) u64 64),Z2287,Z3085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3101 u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3917,Z898,Z898⟩,(R u1 Z1647 1),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,Z2421⟩,⟨⟨(R u76 Z559 76),Z3577,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R Z1292 u58 58),Z4106,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),Z2170,Z2787⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3206 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z958 52),Z3937,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1693,Z2358⟩,⟨⟨Z368,Z3413,Z368,Z368⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u76 Z578 76),Z3620,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1336,Z4127,Z1336,Z1336⟩,Z2042,(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨(R u32 Z755 32),Z3830,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1499,Z2214,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3247,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1022,Z3957,Z1022,Z1022⟩,Z1731,Z2378⟩,⟨⟨(R u65 Z409 65),Z3481,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1164,Z4054,Z1164,Z1164⟩,(R Z1904 u69 69),Z2483⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨(R u32 Z1388 32),Z4150,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 Z2081 57),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3868,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1535 32),Z2235,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3302,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z3977,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1768,Z2396⟩,⟨⟨(R u76 Z460 76),Z3534,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1232 57),(R Z4075 u91 91),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1950 70),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z667 70),Z3725,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1452 u61 61),(R (R Z2140 u46 46) u58 58),Z2758⟩,⟨⟨Z871,Z3896,Z871,Z871⟩,Z1576,Z2261,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3158,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z3921,Z909,Z909⟩,(R u1 Z1659 1),Z2304⟩,⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),Z4001,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1838,Z2427⟩,⟨⟨(R u76 Z563 76),Z3587,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1296,Z4112,Z1296,Z1296⟩,(R u71 Z1999 71),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u71 Z717 71),Z3794,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2188,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3211,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z989,Z3941,Z989,Z989⟩,Z1704,Z2362⟩,⟨⟨(R u1 Z377 1),Z3420,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),Z4039,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1880,Z2463⟩,⟨⟨Z590,Z3633,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4132,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u120 Z2049 120),(R u52 Z2661 52)⟩,⟨⟨(R Z789 u96 96),Z3839,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1513,Z2219,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3258 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,Z1742,Z2382⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨(R Z1186 u56 56),Z4060,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1915 6),Z2487⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u76 Z1415 76),Z4160,(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R u121 Z2098 121),Z2730⟩,⟨⟨(R u65 Z834 65),Z3876,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1540 32),(R Z2247 u12 12),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),Z3983,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,Z2404⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨(R u121 Z1249 121),Z4080,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1962 7),(R Z2537 u115 115)⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,Z2148,Z2762⟩,⟨⟨Z876,Z3901,Z876,Z876⟩,(R (R Z1585 u91 91) u96 96),(R u76 Z2265 76),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3925,Z925,Z925⟩,(R u65 Z1675 65),Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,Z4009,Z1110,Z1110⟩,(R Z1849 u116 116),Z2432⟩,⟨⟨(R u76 Z568 76),Z3596,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1309,Z4116,Z1309,Z1309⟩,(R u71 Z2004 71),(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨(R u71 Z726 71),Z3806,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R Z2195 u59 59),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1001 u116 116),Z3947,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1716,Z2367⟩,⟨⟨(R u1 Z385 1),Z3441,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1886,Z2470⟩,⟨⟨(R Z602 u5 5),Z3651,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1375,Z4138,Z1375,Z1375⟩,Z2064,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u1 Z802 1),Z3858,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2223,Z2847⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3263 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z3965,Z1039,Z1039⟩,Z1746,Z2386⟩,⟨⟨(R Z443 u12 12),Z3505,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R Z1210 u96 96),(R Z4065 u91 91),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1935 70),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z3713,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4167,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R u121 Z2106 121),Z2742⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1545,(R u76 Z2253 76),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3321,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1073 6),Z3987,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,Z2412⟩,⟨⟨(R Z495 u12 12),Z3563,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u121 Z1261 121),Z4085,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1971 7),(R u52 Z2553 52)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1465,Z2156,(R Z2779 u56 56)⟩,⟨⟨Z884,Z3907,Z884,Z884⟩,(R u32 Z1601 32),(R u76 Z2269 76),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z950 u91 91) u115 115),Z3933,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u65 Z1682 65),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3390,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),Z4013,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,Z2442⟩,⟨⟨(R u76 Z574 76),Z3615,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1319 u122 122),Z4122,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2016,(R u51 Z2613 51)⟩,⟨⟨(R u71 Z732 71),Z3813,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),Z2201,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3243,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,Z3951,Z1008,Z1008⟩,Z1724,Z2372⟩,⟨⟨(R u65 Z402 65),Z3469,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1895,Z2474⟩,⟨⟨Z610,Z3670,Z610,Z610⟩,⟨(R u32 Z1380 32),Z4144,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2074 57),Z2707⟩,⟨⟨(R u1 Z809 1),Z3862,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1530 u96 96),Z2228,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3295 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,Z3973,Z1048,Z1048⟩,(R u51 Z1752 51),Z2390⟩,⟨⟨Z453,Z3521,Z453,Z453⟩,⟨(R u57 Z1225 57),(R Z4069 u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1944 70),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z647 6),Z3719,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,Z2117,(R Z2750 u125 125)⟩,⟨⟨Z860,Z3884,Z860,Z860⟩,Z1550,Z2257,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3331,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,Z3993,Z1079,Z1079⟩,Z1804,Z2416⟩,⟨⟨(R u76 Z507 76),Z3570,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1272,Z4102,Z1272,Z1272⟩,(R u7 Z1977 7),Z2574⟩,⟨⟨(R u7 Z695 7),Z3760,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),(R Z2166 u122 122),(R u120 Z2783 120)⟩,⟨⟨Z894,Z3911,Z894,Z894⟩,(R (R u32 Z1612 32) u64 64),Z2289,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3102 u116 116) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z900,Z3918,Z900,Z900⟩,(R u1 Z1650 1),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,Z2422⟩,⟨⟨(R u76 Z560 76),Z3578,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1293 u58 58),Z4108,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2177,Z2788⟩⟩,⟨⟨⟨Z35,(R (R Z3207 u122 122) u125 125),Z35,Z35⟩,⟨(R u52 Z964 52),Z3938,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1695,Z2359⟩,⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4036,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),(R Z2460 u64 64)⟩,⟨⟨(R u76 Z579 76),Z3623,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1339,Z4129,Z1339,Z1339⟩,(R u120 Z2043 120),(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R Z761 u12 12),Z3833,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1500,Z2216,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3254,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1025 u5 5),Z3958,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1733,Z2379⟩,⟨⟨(R u65 Z411 65),Z3483,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u32 Z1165 32),Z4055,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1905,Z2484⟩,⟨⟨Z619,Z3691,Z619,Z619⟩,⟨Z1390,Z4151,Z1390,Z1390⟩,(R u57 Z2083 57),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3873,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1537 32),Z2237,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z3304 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z3978,Z1057,Z1057⟩,Z1773,Z2398⟩,⟨⟨(R u76 Z463 76),Z3539,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1234 57),(R Z4076 u91 91),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1951 70),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z668 70),Z3727,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),(R Z2141 u58 58),Z2759⟩,⟨⟨Z872,Z3897,Z872,Z872⟩,(R (R Z1581 u91 91) u96 96),(R u76 Z2262 76),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z913 51),Z3922,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1661,Z2306⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),Z4002,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1846 u116 116),Z2429⟩,⟨⟨(R u76 Z565 76),Z3589,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1297,Z4113,Z1297,Z1297⟩,(R u71 Z2000 71),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R u71 Z720 71),Z3801,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),(R Z2191 u59 59),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3231,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z991,Z3942,Z991,Z991⟩,Z1707,Z2363⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),Z4040,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1881,Z2464⟩,⟨⟨Z596,Z3641,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4133,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u120 Z2051 120),(R u52 Z2662 52)⟩,⟨⟨Z792,Z3840,Z792,Z792⟩,Z1514,Z2220,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3259 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,Z3962,Z1034,Z1034⟩,Z1743,Z2383⟩,⟨⟨Z431,Z3491,Z431,Z431⟩,⟨(R u120 Z1193 120),Z4061,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1918 6),Z2488⟩,⟨⟨(R Z628 u69 69),Z3707,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1416,Z4161,Z1416,Z1416⟩,(R u121 Z2100 121),Z2733⟩,⟨⟨(R u65 Z835 65),Z3877,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1541 32),Z2250,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3318,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z3984,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1795 u115 115),Z2409⟩,⟨⟨Z486,Z3548,Z486,Z486⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1965 7),Z2541⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,Z2150,Z2770⟩,⟨⟨Z878,Z3902,Z878,Z878⟩,(R u32 Z1590 32),Z2266,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z945 u91 91),Z3926,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1676 65),(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),Z4010,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1850 u116 116),Z2433⟩,⟨⟨(R u76 Z569 76),Z3602,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,Z2005,(R u51 Z2606 51)⟩,⟨⟨(R u71 Z727 71),Z3809,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,(R Z2196 u59 59),Z2804⟩⟩,⟨⟨⟨Z88,(R (R Z3235 u61 61) u64 64),Z88,Z88⟩,⟨(R Z1002 u116 116),Z3948,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1720,Z2368⟩,⟨⟨Z391,Z3443,Z391,Z391⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1889,Z2471⟩,⟨⟨(R Z604 u5 5),Z3661,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u32 Z1376 32),Z4139,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2067 57),Z2700⟩,⟨⟨(R u1 Z804 1),Z3859,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2224,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3291,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z3966,Z1041,Z1041⟩,Z1748,Z2387⟩,⟨⟨(R u76 Z448 76),Z3510,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1216,(R Z4066 u91 91),Z1216,Z1216⟩,(R u70 Z1938 70),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3715,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R u121 Z2107 121),Z2745⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1546,Z2254,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z3988,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,Z2413⟩,⟨⟨(R Z496 u12 12),Z3564,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R Z1263 u91 91),Z4087,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1973 7),(R u52 Z2554 52)⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,Z2158,(R u120 Z2780 120)⟩,⟨⟨Z886,Z3908,Z886,Z886⟩,(R (R u32 Z1609 32) u64 64),Z2270,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3934,Z951,Z951⟩,(R u65 Z1684 65),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3408,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),Z4014,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,Z2444⟩,⟨⟨(R u76 Z575 76),Z3616,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1320 u122 122),Z4123,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2022,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,(R u32 Z1494 32),Z2204,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3244,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z3952,Z1013,Z1013⟩,Z1725,Z2374⟩,⟨⟨(R u65 Z403 65),Z3470,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1156 71),Z4051,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),Z2476⟩,⟨⟨Z612,Z3684,Z612,Z612⟩,⟨(R u32 Z1382 32),Z4145,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2076 57),Z2710⟩,⟨⟨(R u1 Z811 1),Z3863,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1531 u96 96),Z2229,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3296,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),Z3974,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1754 51),Z2392⟩,⟨⟨Z454,Z3522,Z454,Z454⟩,⟨(R u57 Z1226 57),(R Z4070 u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1946 70),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z650 6),Z3721,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1449,Z2119,(R Z2751 u125 125)⟩,⟨⟨Z863,Z3885,Z863,Z863⟩,Z1552,(R u76 Z2258 76),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3333,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z3994,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u52 Z1811 52),Z2418⟩,⟨⟨Z513,Z3572,Z513,Z513⟩,⟨Z1274,Z4103,Z1274,Z1274⟩,(R u7 Z1978 7),Z2577⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),(R Z2167 u122 122),Z2784⟩,⟨⟨Z895,Z3912,Z895,Z895⟩,(R (R u32 Z1613 32) u64 64),Z2294,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3103 u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u51 Z905 51),Z3919,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1653 1),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),Z3999,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,Z2424⟩,⟨⟨(R u76 Z561 76),Z3579,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R Z1294 u58 58),Z4110,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1994 71),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1482 32),Z2179,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z972,Z3939,Z972,Z972⟩,Z1698,Z2360⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z580,Z3625,Z580,Z580⟩,⟨Z1343,Z4130,Z1343,Z1343⟩,(R u120 Z2045 120),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨(R u76 Z772 76),Z3835,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1506,Z2217,(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z190,Z3255,Z190,Z190⟩,⟨(R Z1027 u5 5),Z3959,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1736,Z2380⟩,⟨⟨(R u65 Z412 65),Z3486,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u32 Z1168 32),Z4056,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1909 6),Z2485⟩,⟨⟨Z622,Z3692,Z622,Z622⟩,⟨(R u32 Z1393 32),Z4152,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 Z2093 121),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),Z2240,(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3307 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z3981,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1774,Z2399⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,⟨(R u57 Z1235 57),Z4078,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1952,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3733,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),(R (R Z2142 u46 46) u58 58),Z2760⟩,⟨⟨Z873,Z3898,Z873,Z873⟩,(R (R Z1582 u91 91) u96 96),Z2263,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z916 51),Z3923,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u65 Z1670 65),Z2309⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,Z2430⟩,⟨⟨(R u76 Z566 76),Z3591,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1306,Z4114,Z1306,Z1306⟩,(R u71 Z2002 71),(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,(R Z2193 u59 59),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z999 u116 116),Z3945,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1710,Z2365⟩,⟨⟨(R u1 Z382 1),Z3425,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1144 71),Z4041,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,Z2465⟩,⟨⟨Z599,Z3644,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4135,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u120 Z2054 120),(R u52 Z2663 52)⟩,⟨⟨(R u1 Z795 1),Z3841,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2221,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3260 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z3963,Z1035,Z1035⟩,Z1744,Z2384⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,⟨(R u120 Z1196 120),Z4062,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1921 6),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z631 u69 69),Z3708,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u76 Z1417 76),Z4165,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u121 Z2102 121),Z2736⟩,⟨⟨(R u65 Z837 65),Z3878,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1543 32),Z2251,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3319,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),(R Z3985 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1797 u115 115),Z2410⟩,⟨⟨Z490,Z3550,Z490,Z490⟩,⟨(R u121 Z1252 121),Z4082,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1967 7),(R u52 Z2545 52)⟩,⟨⟨(R u70 Z677 70),Z3750,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,Z2152,Z2771⟩,⟨⟨Z880,Z3905,Z880,Z880⟩,(R u32 Z1593 32),(R u76 Z2267 76),(R (R Z3050 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z948 u91 91) u115 115),Z3929,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u65 Z1679 65),(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4011,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1851 u116 116),Z2434⟩,⟨⟨(R u76 Z570 76),Z3613,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2011,(R u51 Z2607 51)⟩,⟨⟨(R u71 Z729 71),Z3810,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2197,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1003 u116 116),(R Z3949 u91 91),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1721,Z2369⟩,⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1890,Z2472⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨Z1377,Z4140,Z1377,Z1377⟩,(R u57 Z2070 57),Z2703⟩,⟨⟨(R u1 Z806 1),Z3860,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2225,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3292 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z3969,Z1043,Z1043⟩,(R u51 Z1749 51),Z2388⟩,⟨⟨(R u76 Z450 76),Z3517,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1220 57),(R Z4067 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1940 70),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z641 6),Z3716,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1429,(R u121 Z2109 121),(R Z2747 u125 125)⟩,⟨⟨Z854,Z3882,Z854,Z854⟩,Z1547,Z2255,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3327,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z3991,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1801,Z2414⟩,⟨⟨(R u76 Z501 76),Z3566,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1269,Z4088,Z1269,Z1269⟩,(R u7 Z1974 7),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3758,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2161,(R u120 Z2781 120)⟩,⟨⟨Z889,(R Z3909 u91 91),Z889,Z889⟩,(R (R u32 Z1610 32) u64 64),Z2276,Z3084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3935,Z952,Z952⟩,(R u65 Z1685 65),Z2356⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3410,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1124 7),Z4032,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1864,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u76 Z576 76),Z3618,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1321 u122 122),Z4124,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2034 u56 56),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,(R u32 Z1496 32),Z2209,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3245,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1017,Z3955,Z1017,Z1017⟩,Z1727,Z2376⟩,⟨⟨(R u65 Z405 65),Z3471,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,(R Z1901 u69 69),Z2477⟩,⟨⟨Z613,Z3686,Z613,Z613⟩,⟨Z1384,Z4146,Z1384,Z1384⟩,(R u57 Z2078 57),Z2713⟩,⟨⟨Z814,Z3864,Z814,Z814⟩,(R Z1533 u96 96),Z2231,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z3298 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),Z3975,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 Z1760 51),Z2393⟩,⟨⟨Z457,Z3524,Z457,Z457⟩,⟨(R u57 Z1229 57),(R Z4072 u91 91),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1947 70),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1450 u61 61),Z2121,(R Z2752 u125 125)⟩,⟨⟨Z866,Z3886,Z866,Z866⟩,Z1553,(R u76 Z2259 76),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2419⟩,⟨⟨(R Z526 u91 91),Z3574,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1275,Z4104,Z1275,Z1275⟩,Z1979,Z2586⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R Z2168 u122 122),Z2785⟩,⟨⟨Z896,Z3915,Z896,Z896⟩,Z1640,(R (R Z2297 u46 46) u61 61),(R (R Z3099 u116 116) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449783 ok2449783)
