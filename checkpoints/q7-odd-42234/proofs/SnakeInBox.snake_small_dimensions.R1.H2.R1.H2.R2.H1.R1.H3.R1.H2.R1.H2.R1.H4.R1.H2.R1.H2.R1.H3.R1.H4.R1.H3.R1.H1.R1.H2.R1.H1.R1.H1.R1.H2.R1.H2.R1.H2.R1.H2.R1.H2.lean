import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 126458467762266) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687883331) (lf 62129454243941)) (node (node (lf 927837191354318982) (lf 3424615) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 15906480331) (lf 139104127639725)) (node (node (lf 48932092846103) (lf 15704563818) (lf 48932092846103) (lf 48932092846103)) (lf 11437260579666835947558) (lf 48934106603545) (lf 132507192107217)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 12987084339227268874272) (lf 3383707))) (node (node (node (lf 172037) (lf 3408193) (lf 172037) (lf 172037)) (node (lf 101716168335525) (lf 139653412798566) (lf 101716168335525) (lf 101716168335525)) (lf 14564335815) (lf 16175145189)) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 16040730831) (lf 62129856929871)) (node (node (lf 32437539397651) (lf 12214919222) (lf 32437539397651) (lf 32437539397651)) (lf 466999) (lf 8255135771) (lf 1859763)) (node (node (lf 87650737709102135901454371) (lf 117659019165736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 15504007363) (lf 3293455))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 58827831861283) (lf 1663051) (lf 109412288176133265261412394)) (node (node (lf 5704491029) (lf 3219847) (lf 5704491029) (lf 5704491029)) (lf 132503030849705) (lf 14430134467) (lf 132507192090831)) (node (node (lf 120409073868947) (lf 2031751) (lf 120409073868947) (lf 120409073868947)) (lf 136351858360472) (lf 6241820749) (lf 8255266875)) (node (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 107598678076771388835266596) (lf 3195163))) (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 129206509461699) (lf 62129722712109)) (node (node (lf 84023517438318590189256710) (lf 11274616837) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 990910679573217476) (lf 8855513644349823500462)) (node (node (lf 14832345243) (lf 14362484822) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 1040471) (lf 8658083953)) (node (node (lf 56628003282983) (lf 125358553464916) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 13208364209916567371846) (lf 3506473)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 16913219674) (lf 1384489) (lf 1384489)) (lf 14430036163) (lf 1621357445551783976)) (node (node (lf 401425) (lf 3309929) (lf 401425) (lf 401425)) (lf 3288719403) (lf 14832738501) (lf 139104396091597)) (node (node (lf 84628054252200188107210760) (lf 2031749) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091763) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 6778806339) (lf 3293449))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 101716705222793) (lf 139653681234026) (lf 101716705222793) (lf 101716705222793)) (lf 15637995657) (lf 15638241449)) (node (node (lf 12013723795) (lf 3506545) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 1071971074416656582) (lf 62129856897071)) (node (node (lf 10404224882845128286226) (lf 14228185172) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655833) (lf 121510733373595) (lf 958565)) (node (node (lf 15235063971) (lf 128654135607336) (lf 15235063971) (lf 15235063971)) (lf 1144019321196298414) (lf 8634112179769926238370) (lf 3195157))) (node (node (node (lf 237585) (lf 3375445) (lf 237585) (lf 237585)) (lf 129204361732267) (lf 58829979623499) (lf 131407546245323)) (node (node (lf 117108525703317) (lf 3408255) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026295952) (lf 1744981) (lf 132507192058031)) (node (node (lf 1286173) (lf 17046757502) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 121510733455517) (lf 16980476124)) (node (node (lf 95119098552483) (lf 116560715481146) (lf 95119098552483) (lf 95119098552483)) (lf 5033746499) (lf 130307497681093) (lf 3440925))) (node (node (node (lf 647185) (lf 3408225) (lf 647185) (lf 647185)) (lf 4094042157) (lf 1053955576194228418) (lf 62129722662957)) (node (node (lf 100615985504407) (lf 12482723845) (lf 100615985504407) (lf 100615985504407)) (lf 3825623061) (lf 990910679573102740) (lf 1974385)) (node (node (lf 12684861589) (lf 15302008932) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 8523571287) (lf 3187075)) (node (node (lf 56628540203047) (lf 16644735060) (lf 56628540203047) (lf 56628540203047)) (lf 55531042086981) (lf 13208364209366475784230) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 131956697071716) (lf 31339370061863) (lf 31339370061863)) (lf 15503909063) (lf 128108608659625)) (node (node (lf 1450129) (lf 3457387) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 101715094446217) (lf 17046741118) (lf 101715094446217) (lf 101715094446217)) (lf 101717107859607) (lf 136903762043033) (lf 1007733)) (node (node (lf 270365) (lf 128653061865496) (lf 270365) (lf 270365)) (lf 8523341871) (lf 6913024035) (lf 3244301))) (node (node (node (lf 188423) (lf 3178821) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 2064632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15637979273) (lf 16712016041)) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 12396716465226540220432) (lf 61030076833839)) (node (node (lf 102815008792731) (lf 14630838362) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 990912328639266970) (lf 16712007864)) (node (node (lf 12013887651) (lf 139649252048936) (lf 12013887651) (lf 12013887651)) (lf 4228358193) (lf 55531981545509) (lf 3277079))) (node (node (node (lf 1286289) (lf 3490133) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 12175256455500821782594) (lf 1071986469458690250)) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 483379) (lf 12544200349672429617172) (lf 131407411994831)) (node (node (lf 2214830101) (lf 11275477032) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 139103053717661) (lf 2089087)) (node (node (lf 774711505958748292) (lf 126456320278586) (lf 774711505958748292) (lf 774711505958748292)) (lf 14161584323) (lf 130307497435301) (lf 3227941))) (node (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (lf 7315365933) (lf 7315497035) (lf 132507057873125)) (node (node (lf 118209782145171) (lf 14362001413) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172407341076) (lf 119311441748119) (lf 62129722499121)) (node (node (lf 2214846491) (lf 16107044881) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 1056861) (lf 3260675)) (node (node (lf 127004935774371) (lf 125358687682646) (lf 127004935774371) (lf 127004935774371)) (lf 15369543875) (lf 131407143526599) (lf 3440943)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 128658296356966) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8486466157489704943750) (lf 16712016103)) (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 647239) (lf 9298240007367613317292)) (node (node (lf 7969822186296669536392) (lf 10201653272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 16711884953) (lf 1007667)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 15772459235) (lf 3162383))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (lf 58827026571307) (lf 1044949476048404616) (lf 61030076801067)) (node (node (lf 5704425491) (lf 3252619) (lf 5704425491) (lf 5704425491)) (lf 3288703017) (lf 14698586323) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 15704580202) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 6241869901) (lf 8523833451)) (node (node (lf 2751766563) (lf 119858981978166) (lf 2751766563) (lf 2751766563)) (lf 11806492702015303909424) (lf 107598678076773038304280644) (lf 3473689))) (node (node (node (lf 1417349) (lf 3473751) (lf 1417349) (lf 1417349)) (lf 837765199746654370) (lf 120410282221763) (lf 1071985919098699946)) (node (node (lf 47832447000599) (lf 1089553) (lf 47832447000599) (lf 47832447000599)) (lf 3691405347) (lf 119311307530389) (lf 140203773452495)) (node (node (lf 85837127663781805736280084) (lf 12483436602) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911276699) (lf 745551) (lf 17114710206)) (node (node (lf 1368103) (lf 16912957498) (lf 1368103) (lf 1368103)) (lf 15235342531) (lf 1062975421309026468) (lf 3375401))) (node (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 100344827939109294114947140) (lf 139104127639781)) (node (node (lf 7896026202252887867526) (lf 15301640197) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363716799950563344404) (lf 118761685827734) (lf 111225898279995991998988336)) (node (node (lf 4228112407) (lf 2064401) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 729121) (lf 3449251)) (node (node (lf 100617059360931) (lf 16644751446) (lf 100617059360931) (lf 100617059360931)) (lf 15369674949) (lf 1044962122311188646) (lf 3260721))))) (node (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 128657491050586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687948871) (lf 57731273498665)) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 14027432133) (lf 139104396091621)) (node (node (lf 48930482233353) (lf 16107044869) (lf 48930482233353) (lf 48930482233353)) (lf 11437260579666835947542) (lf 5973401625) (lf 132507192107185)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 1859683) (lf 3178761))) (node (node (node (lf 303109) (lf 3440961) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 131957099724906) (lf 92919941079177) (lf 92919941079177)) (lf 14027382921) (lf 132506789388457)) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 13893198023) (lf 62129856929839)) (node (node (lf 50031738724379) (lf 12482723847) (lf 50031738724379) (lf 50031738724379)) (lf 3825655849) (lf 12765696388745191309338) (lf 1728691)) (node (node (lf 11208532131) (lf 119858042454056) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 15504007331) (lf 3326223))) (node (node (node (lf 9740061023700435124228) (lf 3391821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 10994520702001000833058) (lf 43435877294147) (lf 109412288167125515646877738)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 14430134419) (lf 132507192090799)) (node (node (lf 837756402579759250) (lf 2064391) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 6241820701) (lf 8255135803)) (node (node (lf 6778331173) (lf 16644489270) (lf 6778331173) (lf 6778331173)) (lf 4765294659) (lf 107598678076773038304034852) (lf 3244315))) (node (node (node (lf 918828892453732484) (lf 3440987) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 129207314800843) (lf 59930565189709)) (node (node (lf 84023517546408279781031942) (lf 11275378728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824099) (lf 990910679573217428) (lf 9372026984762365821102)) (node (node (lf 10805813397) (lf 14630469649) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 712735) (lf 1056895)) (node (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (lf 46734412128323) (lf 13208364209916567371814) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 139652607492186) (lf 26940786663461) (lf 26940786663461)) (lf 15503777987) (lf 132506789404901)) (node (node (lf 663569) (lf 3359083) (lf 663569) (lf 663569)) (lf 3288719399) (lf 15906480325) (lf 139104396091565)) (node (node (lf 84628054252200188107194376) (lf 2064389) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107957927) (lf 119311441764505) (lf 1085498367919390896)) (node (node (lf 855771900802187414) (lf 119856968712216) (lf 855771900802187414) (lf 855771900802187414)) (lf 4228309039) (lf 6778806307) (lf 3326217))) (node (node (node (lf 1351813) (lf 3391811) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 16644964464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564335813) (lf 16712081641)) (node (node (lf 14161207443) (lf 3539313) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 1712209) (lf 69826572574767)) (node (node (lf 10404368998033204142098) (lf 14362001415) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466985) (lf 120960977617098) (lf 958549)) (node (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (lf 1144019321196298398) (lf 1876069) (lf 3227925))) (node (node (node (lf 368657) (lf 3391829) (lf 368657) (lf 368657)) (lf 102815948431523) (lf 58829174300739) (lf 131407411962059)) (node (node (lf 702645114753925252) (lf 3441023) (lf 702645114753925252) (lf 702645114753925252)) (lf 1080961228892078224) (lf 48933972254741) (lf 140203907735759)) (node (node (lf 2214830107) (lf 10200743953) (lf 2214830107) (lf 2214830107)) (lf 94905178124557991190806554) (lf 139103053766861) (lf 16980476092)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 11880144576919061954627) (lf 130307766132933) (lf 3490077))) (node (node (node (lf 647215) (lf 3440993) (lf 647215) (lf 647215)) (lf 7315267629) (lf 1053962173398221003) (lf 13429734148749316948012)) (node (node (lf 118208171548823) (lf 12483338298) (lf 118208171548823) (lf 118208171548823)) (lf 4094058533) (lf 1761367) (lf 62129856946257)) (node (node (lf 14832345237) (lf 15435874321) (lf 14832345237) (lf 14832345237)) (lf 499771) (lf 6107619359) (lf 3195139)) (node (node (lf 88858040197222780681601030) (lf 16913170516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11953868503918561476612) (lf 128108608643271) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 16644866148) (lf 57727649128485) (lf 57727649128485)) (lf 127007486173379) (lf 136905372803303)) (node (node (lf 1712273) (lf 3506539) (lf 1712273) (lf 1712273)) (lf 7449468971) (lf 5436465223) (lf 9298240007368016167084)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 105015642742935) (lf 16711885013) (lf 958563)) (node (node (lf 270361) (lf 131951596797976) (lf 270361) (lf 270361)) (lf 8523341855) (lf 7181459523) (lf 3260685))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 17047683198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14564335753) (lf 9150666052579048063144)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 16174948559) (lf 69826438324303)) (node (node (lf 120407194837147) (lf 15301640199) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 120410617757850) (lf 16711876792)) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (lf 4228358177) (lf 59930430971973) (lf 3375385))) (node (node (node (lf 1417361) (lf 3539285) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 12175328519692063703115) (lf 1071986469458690218)) (node (node (lf 30238247673875) (lf 1089543) (lf 30238247673875) (lf 30238247673875)) (lf 417827) (lf 12544308438262711230484) (lf 131407411994799)) (node (node (lf 6241394717) (lf 12214255633) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 995415378645057692) (lf 8523735103)) (node (node (lf 1026913085091496068) (lf 128655343566906) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15235326147) (lf 1062977070778040516) (lf 3309861))) (node (node (node (lf 1695889) (lf 3391845) (lf 1695889) (lf 1695889)) (lf 90673421238059478307651620) (lf 5436448837) (lf 139104396091627)) (node (node (lf 118209782210711) (lf 14362386518) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950966112292) (lf 118761685926086) (lf 62129454063665)) (node (node (lf 270367) (lf 16107315312) (lf 270367) (lf 270367)) (lf 4094124061) (lf 761889) (lf 3326211)) (node (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 125908377182403) (lf 131407143297191) (lf 3457327)))) (node (node (node (node (lf 873787397950718084) (lf 3309887) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826474012186542088) (lf 131956831289446) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14564253893) (lf 136904835915945)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (lf 91277957943850287122169894) (lf 909391) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 11274616839) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 1117012018962530456) (lf 811059)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 15369789635) (lf 3211535))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 1044953874094915720) (lf 109412288176133265261609034)) (node (node (lf 1946361877) (lf 3449251) (lf 1946361877) (lf 1946361877)) (lf 7583703085) (lf 14295916739) (lf 110621361574202983892762670)) (node (node (lf 102815008776339) (lf 16107044871) (lf 102815008776339) (lf 102815008776339)) (lf 101717040758936) (lf 6241869853) (lf 8523833435)) (node (node (lf 3020202019) (lf 125356540198966) (lf 3020202019) (lf 3020202019)) (lf 11806492702015303909408) (lf 107598678076773038304280612) (lf 3490073))) (node (node (node (lf 1679493) (lf 3490135) (lf 1679493) (lf 1679493)) (lf 1053937981860438178) (lf 129206375243971) (lf 1941613)) (node (node (lf 47832446984211) (lf 1187973) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 121510330785989) (lf 140203773452463)) (node (node (lf 10805813403) (lf 14227767313) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 1040475) (lf 2089150)) (node (node (lf 30239321546787) (lf 139650460008506) (lf 30239321546787) (lf 30239321546787)) (lf 14161633475) (lf 1062977070777794724) (lf 3408169))) (node (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 14027432139) (lf 130307900350669)) (node (node (lf 7896026205551422750854) (lf 15301910628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363716799950965997588) (lf 118211594469526) (lf 111225898279995991730552880)) (node (node (lf 253975) (lf 2064529) (lf 253975) (lf 253975)) (lf 139100906021021) (lf 663585) (lf 3482023)) (node (node (lf 127005338427555) (lf 16913186902) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 1071984270166769830) (lf 3375413))))) (node (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 131956025983066) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12027664488512300269574) (lf 62129454243881)) (node (node (lf 139273) (lf 3506535) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 14832771277) (lf 132507057823949)) (node (node (lf 84628054252200188107210772) (lf 16107217008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437233557518980268054) (lf 5973385241) (lf 1085498367919587536)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 6913040483) (lf 3211529))) (node (node (node (lf 565253) (lf 3473729) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 16644915306) (lf 128105521160359) (lf 128105521160359)) (lf 15638143175) (lf 16712016101)) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 16040714443) (lf 69826572574823)) (node (node (lf 50031738740763) (lf 12483354682) (lf 50031738740763) (lf 50031738740763)) (lf 3825655833) (lf 121510733439179) (lf 15168323762)) (node (node (lf 11476967587) (lf 125355600674856) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 15772442819) (lf 3391763))) (node (node (node (lf 11342651529) (lf 3440973) (lf 11342651529) (lf 11342651529)) (lf 10994736874783114616866) (lf 50032947060803) (lf 109412288176132714901618730)) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 14698569923) (lf 140203907735783)) (node (node (lf 981871590655615122) (lf 2064519) (lf 981871590655615122) (lf 981871590655615122)) (lf 94902964506261946789871642) (lf 121510733455565) (lf 13946306040904549089338)) (node (node (lf 6778363941) (lf 16912924726) (lf 6778363941) (lf 6778363941)) (lf 5033730115) (lf 130307766132963) (lf 3277083))) (node (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (lf 7315234859) (lf 129207314768067) (lf 59930565189677)) (node (node (lf 100615582834835) (lf 12214255621) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 972894631594852500) (lf 9372026984762097385646)) (node (node (lf 12684894365) (lf 14630920282) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 1040463) (lf 1056881)) (node (node (lf 30239724199971) (lf 128657088397396) (lf 30239724199971) (lf 30239724199971)) (lf 55530505150531) (lf 13208337187768711561254) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 14430101703) (lf 136904835916005)) (node (node (lf 1187977) (lf 3391851) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 15906611405) (lf 139104127590605)) (node (node (lf 101715094462613) (lf 2064517) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 16711885015) (lf 1085498367650955440)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 4228309023) (lf 7181492323) (lf 3178765))) (node (node (node (lf 1613957) (lf 3424579) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 16913399920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15638077637) (lf 136905372803241)) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 7583965263) (lf 69826438324327)) (node (node (lf 10404369013426501156891) (lf 14362402902) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 466969) (lf 120960977617050) (lf 136904835801273)) (node (node (lf 12013854883) (lf 16644374568) (lf 12013854883) (lf 12013854883)) (lf 1144019321196232862) (lf 59930162520133) (lf 3211543))) (node (node (node (lf 630801) (lf 3424597) (lf 630801) (lf 630801)) (lf 129204227498147) (lf 58829979639883) (lf 131407411962027)) (node (node (lf 954848892909928580) (lf 3473791) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466419) (lf 51132995510293) (lf 140203907735727)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 105016045559987) (lf 139103053766813) (lf 16980345020)) (node (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 130307766132901) (lf 3522845))) (node (node (node (lf 9961593105864873607174) (lf 3490145) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009381) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 118209782161559) (lf 14227767301) (lf 118209782161559) (lf 118209782161559)) (lf 4094058517) (lf 5839052823) (lf 62129856946225)) (node (node (lf 14832607389) (lf 15436226662) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 761945) (lf 3219847)) (node (node (lf 96218610196643) (lf 139652204838996) (lf 96218610196643) (lf 96218610196643)) (lf 11953940561512599404548) (lf 131407277777095) (lf 3391789)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 16913301604) (lf 57727112224777) (lf 57727112224777)) (lf 127008023044291) (lf 16175145191)) (node (node (lf 1204243) (lf 3539307) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 663631) (lf 8855504637150434525356)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 14564368537) (lf 958515)) (node (node (lf 88521290514576) (lf 16644243480) (lf 88521290514576) (lf 88521290514576)) (lf 69823216705591) (lf 7181459491) (lf 3293453))) (node (node (node (lf 581639) (lf 3211591) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 17047715966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1044953874766020804) (lf 1925227)) (node (node (lf 1677893651) (lf 3506547) (lf 1677893651) (lf 1677893651)) (lf 62125695688745) (lf 1080978823360118928) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 15435874311) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 1810525) (lf 136904768684216)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228325425) (lf 57731139018789) (lf 3408153))) (node (node (node (lf 1679505) (lf 3359063) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 47830433718291) (lf 1106053) (lf 47830433718291) (lf 47830433718291)) (lf 417811) (lf 12544308436063486509076) (lf 140203773485263)) (node (node (lf 4093878293) (lf 12215001142) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 1135028616360984732) (lf 14093889002893577404478)) (node (node (lf 1026915284114751620) (lf 131953878499386) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13624729795) (lf 1062977070778040484) (lf 3326245))) (node (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 6241787981) (lf 132507057873101)) (node (node (lf 6715326495144419672198) (lf 14630469637) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363716799950966112276) (lf 118761685926038) (lf 111225898279995991999184976)) (node (node (lf 2080595991) (lf 2031633) (lf 2080595991) (lf 2080595991)) (lf 499757) (lf 729169) (lf 3350935)) (node (node (lf 127005338443943) (lf 128657222615126) (lf 127005338443943) (lf 127005338443943)) (lf 14295867589) (lf 1071984270166999238) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 16644882534) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15637995717) (lf 15638257833)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 14027448523) (lf 62129856929895)) (node (node (lf 7969822190145161560200) (lf 11275395112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 1794139) (lf 1666398940121808946)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 140200551866551) (lf 15369789603) (lf 3244303))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (lf 58827026554915) (lf 1044953874766020744) (lf 109412288176133265261609002)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (lf 7583703081) (lf 14295916691) (lf 132507192090855)) (node (node (lf 120407194820755) (lf 16107233392) (lf 120407194820755) (lf 120407194820755)) (lf 136351858475176) (lf 51133398294605) (lf 8523833403)) (node (node (lf 6778298403) (lf 126456051843126) (lf 6778298403) (lf 6778298403)) (lf 11806492702015035408416) (lf 107598382910851810972958756) (lf 3522841))) (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (lf 1053944579064430763) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 47832447049751) (lf 10200743941) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 121510599237781) (lf 9372026984762366017742)) (node (node (lf 10537361557) (lf 14228267092) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 745503) (lf 17114710206)) (node (node (lf 56627600613411) (lf 117661971955796) (lf 56627600613411) (lf 56627600613411)) (lf 15235375299) (lf 1892455) (lf 3424553))) (node (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 13758980293) (lf 130307900350637)) (node (node (lf 1253401) (lf 15435874309) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 1777753) (lf 111225898279994892218925104)) (node (node (lf 516127) (lf 17046683665) (lf 516127) (lf 516127)) (lf 103916332482716) (lf 6241787937) (lf 3514795)) (node (node (lf 127005875298467) (lf 139652339056726) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172895966150788) (lf 1071983720075411622) (lf 3391797))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 16644784218) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893165251) (lf 62129454227497)) (node (node (lf 270353) (lf 3539303) (lf 270353) (lf 270353)) (lf 1433647) (lf 15906513101) (lf 132507057823917)) (node (node (lf 84628054252196339615170568) (lf 2031621) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437260579666835849238) (lf 14564384981) (lf 1085498367919587504)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 7181475939) (lf 3227913))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 16913350762) (lf 101716705222821) (lf 101716705222821)) (lf 14564253833) (lf 136904835899561)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 16040714439) (lf 62129856897103)) (node (node (lf 50031738707987) (lf 14227767303) (lf 50031738707987) (lf 50031738707987)) (lf 3825655849) (lf 121510733439131) (lf 7852564565)) (node (node (lf 12013838499) (lf 126455112319016) (lf 12013838499) (lf 12013838499)) (lf 860289795624386718) (lf 15772442787) (lf 3424531))) (node (node (node (lf 6198790635083801870468) (lf 3211601) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 58829040083011) (lf 131407546245347)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328720) (lf 14698569875) (lf 132507192058063)) (node (node (lf 981886983818403986) (lf 17046683655) (lf 981886983818403986) (lf 981886983818403986)) (lf 94905178124558541550665770) (lf 139103053766869) (lf 139104127525053)) (node (node (lf 88255274378863047984037892) (lf 139650191573046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644342851) (lf 128108474425541) (lf 3391773))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 3288703013) (lf 981897982156300482) (lf 62129722662989)) (node (node (lf 118207768879251) (lf 12214902838) (lf 118207768879251) (lf 118207768879251)) (lf 837769598262853778) (lf 990909030104334484) (lf 9372022478413690945710)) (node (node (lf 14832378013) (lf 15301640209) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 1040415) (lf 3162371)) (node (node (lf 56628540137507) (lf 131955623329876) (lf 56628540137507) (lf 56628540137507)) (lf 55531042021443) (lf 13208364209916567142438) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 128658162139236) (lf 57727112241189) (lf 57727112241189)) (lf 15503843527) (lf 15638257893)) (node (node (lf 1319057) (lf 3441003) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 101715094462601) (lf 17046683653) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 14564384921) (lf 1085497268139327664)) (node (node (lf 270367) (lf 126454038577176) (lf 270367) (lf 270367)) (lf 8523341879) (lf 6913024067) (lf 3195149))) (node (node (node (lf 73735) (lf 3490115) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 139654083887216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15638143173) (lf 16175145129)) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 7583965261) (lf 61030076833871)) (node (node (lf 10404369013426501148690) (lf 14630469639) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3825541145) (lf 120960977551514) (lf 16712007896)) (node (node (lf 15235080355) (lf 16912810024) (lf 15235080355) (lf 15235080355)) (lf 1144019320927797406) (lf 59930162520101) (lf 3227927))) (node (node (node (lf 9887797121271134814212) (lf 3473749) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167038635) (lf 58829979607107) (lf 129207851638955)) (node (node (lf 954848893111279748) (lf 3506559) (lf 954848893111279748) (lf 954848893111279748)) (lf 450611) (lf 12544308438262711230532) (lf 140203773485287)) (node (node (lf 4093878299) (lf 11274616849) (lf 4093878299) (lf 4093878299)) (lf 105016045559979) (lf 139103053717709) (lf 139104060407996)) (node (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 128108474179749) (lf 3391779))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 7315234853) (lf 5167996997) (lf 13429734148748914294828)) (node (node (lf 118208171532435) (lf 14228168788) (lf 118208171532435) (lf 118208171532435)) (lf 3422855189) (lf 1540279456911376406) (lf 62129722695761)) (node (node (lf 1302559) (lf 15704662122) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 761937) (lf 3227907)) (node (node (lf 100616656707747) (lf 119861129461846) (lf 100616656707747) (lf 100616656707747)) (lf 14295802051) (lf 131407277777063) (lf 3522861)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 139653278580836) (lf 57727649128457) (lf 57727649128457)) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 647243) (lf 9298240007368015970476)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 136903762026649) (lf 1007715)) (node (node (lf 88521156264080) (lf 16912678936) (lf 88521156264080) (lf 88521156264080)) (lf 96114251522628260181950494) (lf 15504023779) (lf 3326221))) (node (node (node (lf 1122439) (lf 3227975) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 972891882010476680) (lf 67627280850987)) (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (lf 7583703087) (lf 14430150867) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 6241869909) (lf 136904768684216)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (lf 4094042145) (lf 59930162274341) (lf 3424537))) (node (node (node (lf 1286277) (lf 3424599) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 129206509478091) (lf 1062978719843958954)) (node (node (lf 47830836387863) (lf 1187845) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 12544308438262509764628) (lf 140203773485231)) (node (node (lf 6241624093) (lf 12482723857) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 745559) (lf 2089198)) (node (node (lf 1026915284316102788) (lf 16644522042) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14161600707) (lf 1044961022799544484) (lf 3227943))) (node (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 7315497029) (lf 132507057873069)) (node (node (lf 7895918115861830975622) (lf 14630821978) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363716797751540088852) (lf 972895731106496662) (lf 111225898279995991999184944)) (node (node (lf 253979) (lf 2031761) (lf 253979) (lf 253979)) (lf 499741) (lf 1056857) (lf 3416479)) (node (node (lf 127005875314855) (lf 131955757547606) (lf 127005875314855) (lf 127005875314855)) (lf 15369609413) (lf 1071984270166999206) (lf 3211569)))) (node (node (node (node (lf 73733) (lf 3375425) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 16913317990) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13356277897) (lf 136905372803301)) (node (node (lf 10109040946669330530323) (lf 3375473) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12819243183) (lf 14027448519) (lf 69826572574827)) (node (node (lf 1269787) (lf 12214255623) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 6107521051) (lf 1859795)) (node (node (lf 2886000675) (lf 116559507521576) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 15772475619) (lf 3260687))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (lf 58827831894059) (lf 1044953874766004360) (lf 109411845445267746617638954)) (node (node (lf 5704458261) (lf 3195259) (lf 5704458261) (lf 5704458261)) (lf 91882494582086001678942224) (lf 14698602707) (lf 140203907735787)) (node (node (lf 120409073901723) (lf 2031623) (lf 120409073901723) (lf 120409073901723)) (lf 136351858475160) (lf 51133398294557) (lf 8255266907)) (node (node (lf 3020234789) (lf 128655075131446) (lf 3020234789) (lf 3020234789)) (lf 11806492700915523780640) (lf 107598678058756990325784612) (lf 3162395))) (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 120410416439491) (lf 62129722712141)) (node (node (lf 84022336846697872777953286) (lf 10201636888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 121510330671253) (lf 9372026984762366017710)) (node (node (lf 12684861595) (lf 14362001425) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 712783) (lf 8658083953)) (node (node (lf 30239724216359) (lf 119860995244116) (lf 30239724216359) (lf 30239724216359)) (lf 8338874188302428700867) (lf 57731273252903) (lf 3457321))) (node (node (node (lf 1695919) (lf 3408231) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 14832738507) (lf 139104127639757)) (node (node (lf 18143619768341) (lf 15436128358) (lf 18143619768341) (lf 18143619768341)) (lf 93694038668630720082395158) (lf 5973401685) (lf 132507192107241)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 138551150084252) (lf 5973352481) (lf 3547567)) (node (node (lf 127005875364007) (lf 125358956118106) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 1908841) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca442584fd0a262e444ae476b91821daa3c7c78f00d909b61368267077d16d64b785870b6a25cc32e88730e4e25dc5ccc51312b921ce3008873036e16e44bb8b9787c217745c5c093012202340398071122a1434318822f046a10e419a8b8a972b0b3c18145b58e5216d25c9c6450c7a11c42284b8d831e0e341de45b59096024c04885b5171a196c387862d12ed02ee05d82f48b6b13f42da89770a2614644ae894d172302fc26a4b8d90e606dc4b785870b720f845c64b8f86d60eea5c6c5dd01260244046807300e22454317822f087208d44bb83350a1a2e2e103801908312af6049809115791e363c6804e95cb156c5724b8989fa14644a68b87817e134a572c52b12c91da657285b88ecf1da43b34b858e1e25ca5c1cae909a52e0605f82f4961312fc584483b917a20ea5bfc3cf08fa0ff25bec4b90a592dee3a6874b0aa22c925bcc1f704652dde24384830ba52dd636481fb0bed2dce374841114752dc6549846696c3105c5b04b6f803210542fa85f90d9208025b6c48907f92dae2cb85d696d3156c5034a678a9a299a5b3c4a5093a1c32259c6cb09661c325b2c40f0be92d4638f84e48ffb2d443fe4af98a162be25b1c1ef06312d8636385f496bf07f418c4b5d87fe17f25adc27f00c5170e48385c302022374587c519161d2d6628c87349627144439a45c3920e170c395872911da23e408088dd0a2e2b0a2e1c10111ba2cd40118021066e0ce447288e1059e0bdc3fe88030eee1df43ed885116261cbc27e85170b852d5e35f87569627008c00f85ff16252d5632d86f896a7189439a4b5191861f6a42bc8bb10ad21564638854966b14643994b139626086a3efcab110e1040608089068f471664392477580da1dd43d14101966a04043ef8193004a008400f810b0f6a1ddc4258b3306d2242c3a6853509a223b42a3855711e92cf60a085328fbf23c43ef8b1b8a1a2c3e18f87328fbf23c428680d1020223c4010801f0fbe1dec3dc819302151f7e39787df167a2c3c58d88e48203241c08084fd01fa1ccc3978b3d169f18c419d4b4d82820d9a5a5c68500c51f8e3bf87e28fbb22ec3ee4b49866a18c439a4ad3804a008c5694b4787f2174a592c68916492d163528b438b0a17822e1caff11d916f62de87130b852d060fb85f6967f0b741ce8360967b0094011801f0e661cbc19a85ff0c56186431288e1120623f447c82bd0e52161410f85bf16772c9c3ed4b398db21d5a59bc4110be92cd618f832f15d62382599c0230042007c08582f116632ca43da4b2f85520202596c61f0e5d2cae5948820961f008c00f85ff0c622c3a594c8c30ff92c6e2868b1a964f230c4394b258d16018a3ddc86f0f752c8e315872e96431ab42f44b1f87ea138258ec807118e207a58dc72f03b22ae458d47bf917a1efa58dc8fd0c62078c4704b1989361d5258bc3690e992c561b482f08f3701b4095879b0f8323043e04b138bfe008c00f81e3043e23f415e861312052c4619a82dd062d2c3e10d88e0961b1dec3ef4b0b8e3a1fec46388ac9613118c2994b078a122b0a582c68f00c52c0e20484f69603142439a4aff804a008426a4afd8a121cba57dc41109ed2be625b84f695ef293c3fd4af58c622b6a579c77710fd2bc6318872e95df0cd45754aed88ca14ca525c40b14952bae3188730900b1dfc4024ae98efa2142573c5090e652b9626a8ae390ee229c4274ae185ee214456fc86f10052b76461884a95b7143439a4ad98b7e2b5e53a880095ab231c4624ad38b0a16fa3ebc2e105be006a17dc8b90fad0bc6178871505f5204e3c0881295a318343974acf8cf21d2a566c5130e5d2b2e286872e9593100c24d85e0958f10442fc4837917220da562c513158718943974ac187fe178255fc4b70a0e13da55ec6c50e192aee309872e9573104430c850d0bf21c7c27b4ab78f8a1fa644d87e8956b0b3c19181e305ee1794559c7fb1563231c43e4aaf8b0a16ea549c47f15251de625b850909e903fe16788c511961e043bc87fb103e202c17a83bb01fe0c0a556c28904852aae1e2846f08a20fb441d88bd10612aa62eb85d509161a1c0314a9f894e2a7a553c6db094e0202552c2570cb12a8e2c3865d0c792a860f8861b0bf1222e463888a953f0ab40404a9d8b46006a54dc5870c892a660ec81b4952f0c843008717057a078c0e185e3152b086443e88c70fb12a4e240874886a71c8c1a9852c9523091c1b14a8f84f21d2a546c5a30e492a2e2ce872495131b2c3ab4a8791461bda542c0dd01b629f2541c3010bc62a064068a7f914e220a53ec1e703d2291e523800694f712943ab4a7981660bda53bc1410a5929d63bd887694e703641814a7183c60c02537c4fd09e628e2536c59f0e4929ae2ec85d30c4e0742528c007038a2942534c4c7098a006a533c54b00c529961bd8a4c94c70b8c172801a94c3194c32c82830902018a52fca4d0e9529760db81b48f1f1e6c3b6c04f0eda1e3a52dc69d0bc529663b480b90ecf1d9c0034a578b4a119432b4a558b4a169c00d4a53800e29460278767117a1e32527c8c7100d2936340867f00c5292e3908a3c949310442794407880e117c1ef4a4780da1dac460879a948b1e6c0364a4387a60f3c3284a4183e217e251fc0ed09ed28f60fb85f89477284c50e8601145528e64f484ff13f128de0a1800900c5) (ReplayFast.packedGroup 6 0xc3461c895494ab201c46d8915036e0bdc16682d10e4a25645348527034a0d923ebc31f100e151c4ae853506d21d1c2e985d507c206dc267885110de200c1788bed05e51dee3938781017e2ee2327c60d12d21c9c3bd40a992c225dc2868977100e258425f807100de236c48a84f509e602a43ad8733061e0e9c3eb872506b2193c53147d780e225dc054880712c21d6c25f84f50e660c3c03780730eae0e9c279872f0bda1c843158c230dc2192c29940a9900e258425f897709e60ffc27a80d112f6151c4ae88db122a25fc0548c1d01e2253428287d70e4a160c52a896f153a25b4399872f0d5a0c7c2ff85e1017e21f40c98b9f0209312645d87b68faf314432787d6815325fc038806f075e02a2327c3d50a6502a64aa880712c212fc4bb897b09ea13cc1c787330e5e2fe42ff831f12aa0ffc068806f122a25b405480f50672254416781e30606203445388830bce314c62440a992da17fc1ff80d100e6015405480a70c9e2564312862b05ae25a44b9830315022d12327cc2706ce1c943278532980b16143018c049853141c61448119052204262cc017014e2e9262bc7390ea9315605681428faf236c48a87d698a301bc02882dd05c2050a623c6cf0ead30c634e896e900f201c4bb4c218d8a1d5a5f9ca7f10b12ef617387248e17024c048869b0d5a1c2c339896e900f25ec62389691862014c0288c5112fe1d6c399872f0eae0c7c2ff8bf30d8a308431686ff12da25443a5836906fa0e7439481c312aa0b3c0f182f3177a201a5f9c9730eca1d5c3ad87330e5e18644b689730d360e04029805118aa196c3a5836906fa313c1ce882312aa22ec4408bf298ab25b44b9872f0bfe25a4318895118aa22ec4518bc898ab18c44a885ff10ea301a600c8a510492f8e049809100e201cc6008be30e1d314e04980910d361c2c5ff867312da1ab44b74c518ab62592627c31f07760ee40c982bd129a0ce44a84c4d8c321cd2625c0d1022e2532622c625188931263528972988f25dc3128c46914b229c4524c4798621cba622c3f90126023421f4c438d06024c048861f0e1d310625b84f295bf214456f82f4987f0f842674c3d87121d5261dc65d186930e606c80bf059e134c1818a4f109130de1b4874a986b161c2dd4a8586062a14180479d8f3a01b2619c60b0ba530c602880550aa630be2898976985b1a0c3a54c2b8b0221b6437886c985312dc5244c27802e05045d24c258cba16ea611c5270282308c392435d8e46119452b835d0a65308e0398071122a236c54e8a550dc1308636286bf12da16344b748c5918a307e463889e983b023c04680ed066e046a60dc69d0b1a178260cc2d106d60bca60bc2cf05e530561b48c138cb61d2a605c0b31815303e1c08c0f0ded201e403887d060230462f18381181f1a6c3ac4c0d81da2be2605c3e109c930265ed8724980f1ca40e18aae980b070c2df4c038c5625da600c09301221c325ffc0930122184c3864bfd8c562b2a5fdc65b0b712fe6049808d17ef104430c850d08792fd605f82f697e717fc312863112d225442c28bf183c6178a5f7c63112a12fb616780bf12aa0cdc4a64af383c61c742f18af3115d2fae18088cb101722ec4054be991962f9e45d888097cb18643974be38ce61b9a5f0c59f0ca12f7e42d886f101d2f76312873097b7005400b85a88ef717fc3bd4bd981260234039891500aa236c20c83fd08712a7648a88db0b422a725ebc1c305e12f561ff843697a71cac5c34bd180de01445e7c0af02892f3604980910d7e19cc3854bcb8f02144c28c895d017e25325e4c2bd0ded2f1e29a87488ef725ec2da896f0b0e1dec2dd865d178b18ac4b9477b8c56014c2d580550d2a1d245cc853510ee1dec4278b88970b06a439247818b6a25bc2c385ab09fa0154029851312ba2f1c3c0862b12e61a5432e85bb10ee1dec4278bc48f032eec5e3851312ba16d44b785870b5613f40498091011a01540298b850b7621c443b87810ef621f442784d309aa14d41f0897b08720ffc3a48695157a1c344b6869b0bc12f1e28c894d0b6a17fc5dd8bc7157a1cc43ad896d063e0e043018951066a255406c8bc8978f17fc5dd8519129a16d44b986070c0225444b68bc712aa0364398875b063e0e045e4c2cf05ee2bdc1814bc78122023419a8b78978b134c29a877c9787131c0a14bc18a8e14aa5dfc3350631033e067894d0a3225da5dec8c70ff52eee2b0897e976307f42fe4ba783fa17e25d2c4690a65033e0678976904f23441dd877f8efe209a067c0fd00a2236c06747778d5a1782067c513019d16d64b78587036e16d43bb887f12ee2e945d88ba6977314644a64ba592ee16d43bb880917492ede27e8bb5832604125d2c72d063e06dc048808d0386254419a8339045e25544a681d9059e0c1406c8ba497670b5c1814bb181220234115823503b217fc316861b12e6296c4b64baf8122023419a8234975b1ab42f14bab87060c0a5d4c5870cc60fa42dc45b58b6a2e9e0e18950974b14344b04ba38c261cc25d0c807173f231c3d94b858126024432d865d17092e7648988d7010602dc05e8a5290e7184c55e477d8e9225ea2dac1b7012202342da896d12ee186c117823503b207dc18f833912aa2534167887307c214344b0894d09fa024c04680d9060a203c3be885b09de2e6e1ff843890e7)) (q (ReplayFast.packedGroup 6 0xf2a3d3c8c30f4d068646181a082b3230c0ac409f9186027a416c8c310c1205646188148fdb231c3f64829918e217a139c82904e51e9641487a4903320a440c47bd90521ef23e4c86f0f911e8643787a0905721bc43247f390de216a14dc8a705351d1645f87448e3b22dc38e47f1916a1c723f7c8b10e391fb6456871c8f9f22cc38e4479908611e23e6c84508f10f2e41583ca8f9720b41e547c9905e0f2a14dc7f305351f1e3f8829a84e71fbc13947a78fda09ca0d0c7cf034105663e381588f4b1f340ac47a18f9605623cfc7c902b1027e3d2809e8f2f1e9c04f406d8f4201b23c9c79f00d9013e3cb804e8f231e4402747738f26013a003c773000d1dc63b880068edf1dbc0034aa58b4e2a9207fc32501fd2a763948a9c8f6f1c9c3db48758b0a21d25b7c01316dd29f60198a7c815f02b40574c59898e3162613c4c7184d2c862c68b2096b30ce45ac4c6b8c0231aa62dc03d18b5319616f8c6498eb0ce463a4c078c06301a5bac5a316e92ea63938ba8954f00f455340e18062038215fc089057d030e01080c2838f008c0e340e38062038a06fc03101bd07ae01981ea880b00d420243ed804a0fb2555c02515550fae01283ea9543168c5504041803e0102258c08b0961010e00f804295b7189456d4c1d8a2230725b6c02d16d9106601e8418896b024c25a40cb8052032a066c02901990b1604882c48593024416442cb81220b2a023c037008d065e0478196955b09845564a9f807a2a7a07ac03901e903de01c80f681f300e407c420580760812100c03b040103ee01c80fa858f024416341d78056075a0cac08f0329081e01d8206840700ec10143fd805a0ff20eac02b03a9074e01581d283a300ac0e8487788fa21da5bfc02d16fd324616e8c68991f064c19683ba991b05b42aa8c8b80c20dfa644c4630a5523164628754990f118c3284c858e0e12843874c8388c6167c36886509903118c2544891897e13ca446c8a711211ffe45d87fe8cef230c44646758cea19dc0314c7f849e0d7a3ccc79900d931f614c829706011e5602788670f291dae3b5800698f709541af4c798cba27925acc63116b10456022811498ef06b40d5835e98eb011428c811a98e703644c34c7183ce16442f14c6f84ae0d7a636c4bf0e49307e313873090fb307c43e4c0987ee174a5a5c36706be057c530469380da1e643c146878d0e2d2a348c69100c21a4a057c0af181131ae2c286a50bc531a60fb8314910322ec44085e298cf181c5e44c6583fa0c72631c05f00ba1a52630c4b90a8e1d345be8c5f8a560a0c0af8a9300c5317620785f8875706243bc43a9875601ec1d44ba78b462e9a5e7c2dd0e4a0d7c1b2839b179d316e1cd8a9e98a715442a7806298a3017c030837c989f0cdc3994c4b89fe133a622c32705ae30e61c18300915f22bc38e4be383961752597c03b165d2eee366839f0eb12ee6014802d09c92ede30f85da973b09f41be4b9785a20b3c4d94b8b8e561ca44f04b89896e14242714b3b874a1d6a54ec1c31106301a535c01700322ef21edc52d0a5e0f6c2344a698b0a161c50c4a639676086a3ccc8bd0f31220e56b82f290ef0f3c23448758bc21f7c2dc4859805205a4592484d805200b4273484b815225da403c2d105e51ede2678ae30b7d0c3606884ee841b0e7418e40a9900e25ec2a3895d0f6e25a43938be312e60c344b687b7041a02a4403897b0a8e14d44b486010b0a257427f808f011a01bc02888db00aa15844bf875b153a21345dc85e110fe220c46188a71096216426984ef016602fc625484d87fa2dfc00b83d3098a14cc392835902851ede10680a9061a13ac049808d122a01cc534420d92f6298c403875b07020c345f189730a6a02a42a3895d1776083443f8881118622ec4258874841b2f8c4b9880712f61d94531875b07020c344b68a9d0152151c4ae8bbb041a212c426884f118622ec453882111421edc43b89690b0a18043938519129a30e41b4874b0cb616ec2dc86f7036e0af45cb8950841b2f8c4b9880712f6298c3ad8381061a14d4054854712ba2eec43a88bb041921d63db89690e4e2e223dbc8230eca19e43a58369189e2f72106c80712f602a429a854712ba13fc106872b099d0836054830d12da25ec5f189731776014c46d83e1041a1814300895112d22e2c0e586790b3229aa106c3e1100e25ec054830d12da151c4ae8be312e62a7428c894d03261edc43a84ff0126023462283ff080213b421c86250c6225a44a885850e4e0fa41988bb70bc604240ee820d173a19a42dd4c45900e0c344b68be312e625ec54e80a90a8e257427f85350bc21c4c5c34c398326313c1dd8c238e620cc45f74bbb80e201cc370875717752f8e403897b0a8e25740548c4312d21c9c5f18bcd17962c8a5f1c97b061a18ac5f14bed859e29ca5eac2bd0df92ee6049808d17a92e7e30085b8953b1a6c352875712fd29a6312843f087a0fc420c430d861a311c531cbbb015129562898c4490a322ec426430d8c320c3439747d785ba1c92186c0a9100e0c342cb896912f6151c3bd895c861b0c344bd464f917621d2186c0a9100e151c4ae864f061a2af45dd430d900e151c4ae872b0a6a02a4403854712ba193c3bd89690e620c7c27e807100e61f5c28c894d017e2e24428886f100629542eb841b0bf217d4371875b0702) (ReplayFast.packedGroup 6 0x28d23d5c56d0f5621345184d0d8026003c01d4d0b8c7a11c43224ccd8b3219f42ec484d909a27a2630c667095e1bd2426c5470e9212e4426897718c116f60e185bc8f5715b428e87ab13d626bc51a832b0ac227ec2848afd0ef203446668d0b142a187c3068a2d143e1a9461e4d0b8e660cac168838911aa0dac3fd8b29149e20841818c8f138a0cdc4cb4ccd91a21dfc464881511961ffc168838906d633323d5c7ab12fe340e68489ec8f570b4428e8d0b12ba23bc4cf895b124e159c2b2856113ba12fc62f8a671a1e340c4f0868f07120dac3d58d0d0eaa208c41087ff102a0bd41a48347013205343cdc2930f351eae1b582d11196232446887ff102a1dfc17a83490772323c1dd809902960acc06187ab0f39343e18f832f0e6614444c34d0392ba23bc2b089dd097e317c2a68d031046228c686865b149a2c944f289e70d3e319a686c74b06d20e241dc82bd17fa279a62fc74d0e92317c2964d0b9a12151c3a6874905060d0c028837c9a13151c3a484b9109a3182683c4b90a8e144c2714d058d7a17d2657c81911a12c1e27e8be48adb2c1c64b8caf0ada282c51989ed0a6e26c46828cff142d32ee288872f0e66183430f8337144232ec5174d0585a2070c68289990a221cbc399831f066e271c1c188d506d61fec59487ed104216141dc8cf794420af43098a2e8adb2c1c64b856d19ed34062a185410ed92da62ad8a088adb32bc5b4855b13be281c2b68d00994f1ef4443456d8ab6258c49788f50aca159c16881c30ada34144c585110e660c7c19b89b9187a0e2446a836b0ff6293c40987ed060631f41a485890b16291404e876a8adb070c2ad8963125e23d42b685731a0e262c2888733063e329c1c48821171d341e0e182d1065e02fc17b87fb0fda16142868be5140134161978ae1817e2b8467c4b6996d2156c68088cb1a071ffc46a4d0193fe33fe2868ac299fb18345b54cfb8a1a1cca67cc505170d33ce0688778960f33cc5838c9719f633e2335c66b009e226267dccfb0ab627fa67dc2d10ab6281c28487330ef20c7c068838911aa0dac3fd8b29149e20841818c8f13720cdc4c54cf999e633de2ad89a299eb25ac49a878e99e72c1c64b89b1142e28cc284873311aa0dac594882119de33c615e8bfd145d33be45e88c713320cdc4e34c0b964e2ca42df8c0b05ed33b625b850b19d703b427a4b07960e2da45838a3299d307840ee8a4699cf175c2e9828103a133964d68ccf1455338e15e83b899c303b418b4b07960e325a66fc2bd1179336e33c8cdb18a61d2266ec1e3128132ee65d89c699b71a3c2cc874b04fe09dc2ec86530cae0fcc2528b7099b3008401182f699af28ac34f8a2499ab166433c87490e96174c2448cd382da154a668c77f11a1333e15e832b0771333617a8349191e0eec0a5809902e204ac06187ab0f850e561ca8302999719843b64cc98a2e313a663c12714a5331615e8a2e9987144c5f24cc18a261cca65fc337166932f64f8855713fd25964b28013001e00444214cbb86d632e615e88b8996f0fb4003c007106532d626980bf13121464399872f063e0cdc30c89b714e227ca659c61919630cdc3984caf8e7a1d0c5054cad8f5e1e72655c82f119132a632d8748994f0b4456e8b29105e0bdc40385890b16030405c83710ece1e34652c54107d2133a41fc76f107d328e4ef8ca18aae277264fc85110c532763e08a4491ab0dac46a4c9b8e7a1cec4e64c97992e156c64cc56113dd325e4fe85571415325616b83009927092432a4b4b84ae2d2a5d6c4af095a1e3a5b7c42b085e1c225a2c2a7055606d254ec1fb0bf9252612b86750ca5251601e803909ed25062c68bac927b1a7431d49398b0e16e249bc4bb0b4a1c92498c5a10be924b63038a12925324a44cd8329130124a6198832713052496004800b05cd24864c580d913712476272816b09c1246602f8142922b00f401d85fc921b270c43781ab062922ee0d288ba91ef18044d348d585a20cac0e182f2918f0e0c19383b8918711941ef48c18a262d4a45fc65104f2196245ec19306620efa45dc27503a122e616b8383064e078c18088b7963a0ee245ac603153922ce2d08b6e916318045a2401b920a006a457c8f3115d22b647788ac914f239c453489b921a226a437c90910dd219e488886690cb2404432486191be218242fc8ff10bd216e471885a908b23ac422484391ee210a040c8db0101207646d881c806f009c01b4047804e011a020c0850081010e0428042808300bc0204043805e010a040c8d50101004e009808080230044040400f801e020200dc93d003522be496801a915b24a400d48a79242006a44dc945003521be4a0801a90cf252400d48659272006a430c9190035217e49b801a90b7247400d4845924a006a421c9310035207648a801a80ef01dc00d407580ea006a01ec03d003500ee01d801a806f00dc00d407980f2006a01cc0390035013e40e804e800f207400347d5903a1f523c5c81d0f1501b6433806c9073219c41c478990ce1e223c9c89b0f251dce44d87728ee3226c3b847f991361fe23b7c8b90edd1f4645c87d08f5f22e43d747ab91721eaa3c3c8b90f0d1d164608744907b230441e47e791821f9a3d4c8c10f511f9645e87e48fdf22ec3f747cb91761f2a3cbc8bb0f2d20be46188ae88f3230c23c43cb9186))) (q (q (ReplayFast.packedGroup 6 0x359630585970d0617526b1ca250b0e284a6b0c3891abf0dac6474d5d85be356e2d387249ab3057405180ca9aaf20544104d558c1e2cda6a9c537140d354633c874e9a9f19e42ec40bb85a20dcc05d4d4d85a233da6a5c4fd1472265425f8cea872b0b5c1ca4d4983260eea6a3c4b709c935160ba809d0255350e0be855f148935062c286030b7d34fe008886e820f270c08389949a7b1ab450e41078ac233b44fc41018042007c08081069a770fe42ed4d3981da046269bc8030f76041a69ac3f909c134ce3e2812a9a6312fc697c51119d534b605c84d29a5729fc3e7456d8f3215b45224d298b3e17f2587c74d0e961a3c53347ab8c2a2cda2b6c78d0f361daa035c2d10ada1eac03589af146a2c3c4cb832f071233da693cd0119f134962cc85d49a2f1e64522879d0ede1e34680879a998b06ac12c4b0f998a2c3c5184cc5935e0b44518838906d6331446a8a151a2e348e2b089fa9a2f144468d872f138a187c3068a2d1972287a662cb290ac227ec25f851109ea32ec07689c49977202418180d109e9052e3ed821880d71eac168856d00d61cf43a089b11452052c4cc832f017e32ec4018b2915d2208467c85350e9a1d241b48673198a22f265dc2f505ee0da40e18acf142d052e39e8741145226c438b8a33065624444bf836b01fa25f44a3890f05a214645f28a210296285c0e188d50c0622d440088030cb629d45868ae90e9216fc29a8a6707d20f9c12f8d1709a613fc4fe8d1b1a4232ea68bc0c101721e343c8876719e31e1c0ee80410435052e56786790b3218943a485d504fe299a035c06b13620cac1688cf10296266467bc36b1a21052e67889b1146625f44a3890f0a3a32ec4fe8cbf138e052c67788d5142d33be28c8ac2829713fc1b582d10ff6200c5948a4f10262ba4410830306020d2422183bb0772036c0ed814b0572345c0954cbb86d60b4465d85111a361cbc50b8733138e23543fd8b29149e20841808cef03c633da678ca3319e213fc28289fd1332346c690c383138d33c64d88a3312fa251c48782d119e227f46908999017e0dac1c2838705ea200c5948ae91042134c2af88bd0a8615043cc82b90f1934865198383197e271a68fcadf09a534763f688710b7533c6168836b0706271c68d8999017e0bd4594882119e222f268dc511189d345e3e187c50ede1dcc2a0879a84170b7c170886680d701ac10589ac9a2b03b457d420b8656082a57dc50f15f5343e0fe84171a1932d60428089043d0a5e1478297043130763cc8a450f1a34041f484d08f370f8c267420b8a3a01ac4d685670aca15841c4820b0eaa3074168836b1a220b4449f89750f361fec5278813060632b404e83488f370b4468182f5017224fc4ba8cad0f362022656c30318fa32b40704c1d85a20e241b58d11132a30744e1479b902a0d243cd8346983b27e425f87e981da0ace28784f48417232c3ff83711a060b4466c88d10efe232440a838906d6110c1dc8349068e201c17a82b3033a02e4095893f0f861f143b787e916360912035c06b0656082a426c955129a30744b0421397fa2412105c06b0416345c16883431a2a15843a98d1b0426205c411884d0e9a0da440383490ff6200c08f8a4f15d214b425f83bb0af215cc65a484d909a196c34d82d10686152c2a6836b191e0ee445a82bd1a3a24146878a669a3b2c9447988df11fe144455d4d1b8686345434d874b0e920da4628854d100e0df4594827d1042346c34d8d0f991e0ee415e8d0e9a3718ac3834d198a1a2f9268bc1c30686158468a8567109a345a68ac05100a602a41be874c909b345442686790d1e1a0c5338c5f097e27dc34f89f4909b34544f884bf18be1534592884c9a2f0d0c3a5874918a215341be874b04fa1d242a680a906d21d4c2b081c30d360d0c68d8b291042323c1dc8d17057a34646874d1b8e9609f43a4854d01520da40df81b903861a6c168851d0686340c17a80b9017e345c68c8d0f057a1a7c35583b9104220541a48347156f04ac55b82449a1f01644c98d0f13ed346630f87069a2f01644f88d0f1319345647d86790d06240434f8904909b2934508869f141d082e105884d187930662c389f4909b232c109c7ff1831082e61e806b0aca159c1c488cb0ffe340c0e1851d041623443bf836b07760ee404382bd109a24cc341893a8417232c3ff8d03119220540df81b903860b4428e83430e961d241b480a90a9a0bd41a4834706fa02e409580590f8a1f043f488d10efe232c5f381b707760ee404382bd0566082c1098a45048a250449989351276165c3068aa886e30dc40df88069a2714645f242b58dee1bd415a8bac9637164c3f7406b8ac2268458d895111c615844d084bf18be299c2a6854b05a20d0c035869b0ea60dac68789811a2302fc6478b2b05e9343e25f851109ea13cc07580e7028614cc25183d508d2251452687f98b4e0934329406b92a2238c2b089a1097e317c533825f0ace246c470894f0a3a0e24035875488870dac0c783ba80d7232c3ff8d0311a21dfc464881505a20e241b5884d07720d241a3880705ea01ac04c819d02561f0c3e287d10ede1fe43b981c707ce0afc2a084430cce12bc23c4d0385a20dcc64ec0c105e92136468877f1192205446587ff05a20e241b58349068e0bd41dc809902560a2464e47ab8ada1eac39e897f1a06) (ReplayFast.packedGroup 6 0x239c1c183210e961cbc32d862b00361d9415e88b91c06387a541cdc511be1464484405b9b8a237c006800b0012391c02d8dc511be03ac0138029022e060c71c8dc511be016c0758009001a002c27a84bf0ab6210a109c50b1a8d016e6e288df001a002c004805b1c7622b202dc8e700b624441c78dc511be0b3c492800d001600246fc87170e761ce44218865097e38fc28887250f4638342cf88fb0672217c42d860315061a941094df99b8a37e4004800b001a239c02d8911071e015c0ca8dc511be0b3c1908029004e045c06883031012156c42184bf0e56239c16789250e4a160c4174df991be003400580091c8d378619083830e86378246dc25506cd016e02d87650eae0204482405b9b8a237c71a8e3b00ae236c02d8df906d2242428887570eb61d3454f88910aa538ee2858bb89bf3015c0ca8e3b1bf1392624c85e09bf3371446f88e7059e0c840148027001a002c0048df90606034408b8e478a2221ba6fcc00d001600244058823077221bc006800b001214445fe8e0d00360ce46fc4e458546194a721c2ad075d390612a839f06cd38fe006800b001221ba71ec2cf06420e3406e8302993b1cac1bb8c9c971f0c841c18b8e83031a7c62b41198052009c0048119023a060407d4dc5801a002c0048dc510dd36fe3b58dbe9c5f1cfc2c687f09b8b0034005800911360024006800b1b8a22bc2868e2e9c77239c1c0838f1c731d6c4884e27854e0d9a6e2c00d001600246e288ad1c4e38de2ab88429b8b239c06c850303260b3c19088d9003a1cac05f81050f6a1ecc56e8b29149e21545c382f5060636f427785410a860dd46e24e35801a002c004889a95bf02fc2808adf170d38ce399872f0c4e0cea718c00d001600241b4874d113538be07e8b4f8e662d3c39747378c561cda716c2010bf91ace35987989c5720c43c18041017e0faa714c0990251389e01680290a8e389625c84e69c4718445b54e218a122ee625b8bb89c3f23ec56888fe9c3b0c0c70dcaf705e911461e284509c33293c1824a8383c60c8c5414925801a002c004892510dd11d634e858d15e5110e1c0875c82af0e1c221415388e611d4267415182aa0eec0a9815109a505560ab815509a5385e15b8c7d0ded385612a86529c270e3c1804c3d8e7a30f2708c6bd0f5516b656e882f0b5a133a6f3cde70329020636686cb01012ae60ec80d11571383e2fa85f90d920802706c0570052009c08e811901d60652705c5890b161d9a6f5c059004e00ac1188235053a0b1a492c9251bd62b2a268cadf09a138262888df386721cca6f5c5ff0012002c006889b124a37ac477872b059a143431286310c3218ac39988fb10b6217c00d831f0386382443d8c070cb61d2c1b48df305e6239c40081e3161a0af410c4e09863e24946f588ef0e560b343f1880505ee02fc46f833711ce0af4703c1e3043134e601480271a71381615e88c69c07070c30382bd1b9e208c1dc4df380b2015c6f94e01823a04640c081949bff00b4013805b1bfb10ec6ba843e924b24944794dfb8d9e1d6251bc51317712496391800d001600242b085571222210c3ab875b055a24941d083591bf60202492c7570eb60ab439188db00b2015c02d8925074a020451b8dfb894a14ca529c3e907ce294a6fcc2bd10b537de2b089109beb1d7c0354df385ba0df26f8c519022d37be0c383a69bdb02fc0824deb8e4614245dc4de98a1a22ba6f3c1830eb530d60e28c349bcb19f433d806297e713bc5f985e487af0f5c24f84189bc710042018a4696b71d2c3a485d502da2d6a6f0c3031bbf204438e4ddd8a022e426edc501017e2b7c26a4dd986c209dc1b34dd78522067c1214db58b061c7c6da85b89bab1c9405282e30079374e6338b27114137461818dbd071a1e626e7c64f0ffe16ec6e6c71b05e5372e1ce835e9b9311bc1f54da99b5216e2528c1bd14a134162cf8d049b8f162c169882e9b8b00d43b68dbe9b871b643ae4dc1830a03d26dfc49902fb05f45224dbd86060a541824dbb816a0b5417a4db9808a10ea52dc58d14b536de0088013007136d61f084e0848b067413182449a6f048c3d04cd98042007c2e18cd91a6e23726d9c7bf1a8936c657487f09b5f0adc1dc4b81865a2e026d6c28306f930ee30381c3187536ae05487489adf35bc4d64da994ea1f3a6d3c08b01121bea582c68d160932d665a81c312cd36962cc8679005600b42ec4d6f9ade28c26d1c035006213ba6d0c58d105d16f61f486670b79367e2c3865d0b7135562cb8d548a7b14f42674d6f871235bc594882119c935be1c4873d1ade1d546cf88d09adf28ac34d869f0d4a289450e88d51ade284a6cfc77f19c9338e1b58ce299cb0dac6724d9d8662064c1de4d9b83c632526ccc59103ba178a6b7c59f0cf2183c6b786529a930e246a44b518a2618941fc8b510bad365e3c387909b2b0fe42734d9382e616026c8c11f0a65363e25784770de936362c9876e9b1712dc28384e09b13025c0704a79836e29e26c3c4b90a8e138a6c2c51916a5360e31285d49b0312dc25c8c969aff0fe42724d7d81162eb26a6c32d1a992c4e19b8b129af7186459b4c4d8a3231326bcc4bf149314345244d778712333e1b58cce9aeb127c25a4d738a2634d26b8c5d91176195a6b7c8bb0ba935b62a18d6b8182134a6b4c5830bc5359e26382e10e49)) (q (ReplayFast.packedGroup 6 0x40c3918d7310dd085e14187230d2a318c1fa84e109ce145406541038012151c01c803d157e040a0b9c17310dd05f628a811682e705cc0be88ae82e70024391817282fb1d242a38e3682e714244a2415582be050a081c8430aae22ba06bc27504b1020624a817c80b70fa41f38a50805b1264277402b83c20a5c2f1402981ae05cc082402789aa070c00683e705ee0bc438d82d502aa16ec3b782710f210076004803b00720b3416782d1114e0834422400d837a0b4c17b400b81b20412004c00912221d8c00e4009803a003400580090eae240402d8b3b01010076016801d12120cb446f8d39004e23ba00ec00d00160024437802d09fa016c00e8b4911c5009e02d800d0016002428284ff11be22bc19b8cfc803b00b427e8733005623ec0e18029005a016c006800b00120cdc4308501017e22bc013885f11d6180c3ed8821003a301c32d821717fa006c15e821f02060efa10bc00d001600241b48e46803b00ac47d872911b2234c00e887910f62ba440282f705e228dc16a82d306ee38c429a8a5309ad00a6016800d0016002445684fd177223cc48484fd00b6140c46f8337005100b602d800d00160024660802d1be2237a02bc59f0da63852016c009001a002c016805711fe21bc004800d001622b410b85130c3237fa15cc18501ed085e2898aba805b02fc01588fb120a00340058009005a0dd451b8b291042380442d82b9117900b605f802b11f61ca448288d9001a002c00e80091bd2070c016884f10a629d440282f705e21c6c1b483771136383401588fb18261702016c0bf005623ec39484d5120a02fc01588fb1bd2070c71088210f6a330407e820906821ca402b88ff11b2234c006800b003a00241f483e71bda0bdc4008a75004e23cc5c385350a861e340c9889b0216041406a87670e9a1d242c583690cb60efc10b85ba804f186401680270822143421d4ded805623ec39488d9003a37b426985430f19388601588fb0e52236400e8add16520bdc178837709aa38361f48e349bd3330402d800d001600246f488e29c030034005800900b637a466040579982016c006800b0012015c6f4c33510dd28de1ba81c505e1015e004800d001628dc6f488ad0972210c02b855711e537a600680090016016c6608e3f066e218402b88f3005623ec42d86030b0a241405f88eb0f6a21fc0c9810509da15842f089110d3638043ae4a37801a002c004886f00ae23cc51b800d00160024660805b066e21842b08e0d122128de006800b001222b451b8e3e83830ae40e0821880af015c25f805b001a002c004885b1982241448483371c42218447780bf11d61ed46f4850d09e937c619b886e924b37c42f148eb805623ec0e18729164e2ca46038d4105e20bdc13883771c7101661ce875a80af0034005800910b624944758e450cb6016402b800d001600241be8e478e96226a722c02b11f624146f34e3b87021d6a6f3c36b05a222d2492c009001a002c421805b124a0e742ad8910924b00242ee80571bce051471d800d0016002442d802b11f6249456b8c069c77002402b85dd1bce0514006800b005623ec660805b0cb61ca4492880315d2242419b8e2110c223bc05f84d3178e226a492c00d0016002442d8cc1120a00ac47d805b124a070c71f83371c42218447780bf05e20da41b04e39805623ec46c801d08ee38d61f38ded0f19379e02d8925001601ec0798de69c3f03cc18e4df984060aac7224ded91a6007416a82d30ecd3306006800b001233044374de980b60034005800901a203b46f68860998337e46f48911198223bc706c75b1c0300ac47d872700b60e041ce8d4d11d537a6399800d001600242b08de89bf3237c28c802980ae00a40138e009b8b186421c4da586ea0adc6be4cc1998238fa69cccc900b533f602d85111a7124160058009001a2414195885a920b242418f8aea913f1b543ae429f853e0b1a015c00d00160024437889f001a002c004802b12031d9400d402b805a0034005800900562edc341889a913f00b401589091c6a227c4828683176d227e4848df90e6200ac0168df90bb6196c71a8da512020034004800b121233f442f869d00b60cd442d8605057a227c37b4ce3877225063bf8852913f002c004800d12120cac67e8941070238d46d2890110be1a7402d889f11562b543bf8ce3108a0e744888dc50ea937ae154820299fb00b40158cfc92831ba471a8da51202242402d802d001a002c004802b10be1a746fc85db0cb638344a083351bd525060ec800d0012002c42f869d10b6080c15e860505561bdc4518be712821d644884e0d80160024006805b124a0c5418e831f066e0cd4068886110b60af430286f71146312439784fd0a2623bc6f6c1931bd937e631289089bef0aac1014df183b20c726f3c20306393716006800b00121ce44328da51135353e14a828b0771351e2cc8d4e97bf2f7c27742db85b620ba378c58102331bc41df405b80b623cc6fb805b1b8a237c0148027001a002c0048119108a38fc6a3875b074203ec6f84d4780ae379a541c375037e0bca473c37505e6099c1dc41199b8a237c006800b0012046445688e70a2e21ba473c05b1b8a237c02b8029004e00246f3811701f606243ad4119801a002c004889b001a002c0048dc511be016c54181190e56242419c885b00b2015c1a1837d06d6) (ReplayFast.packedGroup 6 0x70c20c477b814a25fc112897710f61dfc0c9884b0e9a1e041b48e3b077510662e282f305e20b3416780bf0e4a25544ae84b717a10a361dd83bf051a0afa112c419044a25cc6178c030e5e25da20cc95d044a25cc4bd8977014a25fc5e6877b164508964bd870b12da180442589770e92196c385896d0b0a1ca46038aaf0b7225440db8aeb08320cd4112441981220234318822e844b0f843858093011a01c40398207044a0064397850d083210e23c0c31f18451c2e052897f188e22744ae80bf12ee257439385ab0126023402a8bf90c3225843c0870b087d22766618976860b0b3c18246bb913a1aea6f5c7fb05e537a600b80ca8e1710f41e683fc814b029438589770ac22584052869b0b8a35ea385c70b12d937961358271077d37563c28040909b16142f140a5909a0e244ac80a505ba1714392807100de01cc2b08de512c136d60eb81b497a30b7403784b9097a12ec5e8881d06ce06ac18a831d066e03da426cdb512ee029417e84eb109a3754468877f1bd237ac2e287d69bd71d8c6b089589bd301c403780731bcb12fc2ad89649bab1d8c2e2807100de01cc3aa8c3d0e762564386896494f31ca4035470d85ba31b2052c76312aa02944a8870d17fe25b453c89769b9b19a43c64bff864e0e3c2c2860303c6178c4438a7f1022233470987190ea929e62b08bf912c1231632781c30b751c36385896d0d3625dc4bd8bff12e6212c4aa80a512a20c9c1c787630e521d243a6865b06d2380a385c97b0d4a1c2c4b942698d3e231463340a581260244052897304d21a6c4bb862d0e1909a64bb80a512e625541c78763015209a462b896f12f60a5e339874884d302944b9862d12aa0e3c465880b0ffe02a4048808d0e520c841678b2504d20a5c0ec895d12c208bc53c8b88852f02440468321059e2c9453981d9129a0ce4119426990161ffc048808d06420b3c59281d9045e08cc0db833917ea2532052c977014a36d4134894d067214446124269814a25744aa838f0ec6244c04188d70a0a064c19485650ace0a5c411886b07760ef413482b7148a34042c0837717590a5e4aa83290ffe312442885050e4e082414b4db58ac22582115c61b040e08aa052c0a90b8a014428986310e6a0ce42b08961096e2e2406580a50e493096047808d00a2047408d80a10199299e15b8a66981f18343984bef898a1c9253bc4c714ed125624a849b0de92f661c78a7297af11942954a3d8c2228f25e2c2bd1733303c1dc4b15857a0efa2e2c5c512ed2af61ec8418908f09ac1dc47df863a089418b477d8702323a2e4c14106c912c642384b08b8b1f7c4b485970c4a024c046859b00e61714286841908721724054877c8fbf171428987df162a25cc2d585c50126023402a8ae50a1a18ac5cc47df962a25cc054807300aa167c2d08613157a11a43ef897e962b171458a860112da167c5fc85190a2625844a6895d0e4e02fc3c04b9997b20f6421c4b158b8a160c3948b15178a167c2868b98978b25bc2da8c2497332c542d2896d0b561714054851317b218c44a88c07170f196c3be4b158e5216ac2e284fd0152244c04188d710f221ec57488050a262574286851912c225345c380bf0a8613543c0897b0b3e169c2d2881d17b20254318805b12a21d341978b1495cb0f4c1fe47df8e3e2b92323c1410a611716054872f0c8e17143be46478e660c7c39785ff01521c7c4b4897b0e9a1d241b4865b0e52191c4ae84e31b6a02cc43d8631100a2f5c4a8464792d21cbc5918973015225ec3a4865b0c8e25fc02980550d2a167c4b685a50126023426483fd0c6210dc4a883ff180e1f7c45846478e5e2f144bd80a90e9a1ccc3a480530dd2015439785c50d2a191c3ac838112d2196c1b4831f17321ca47018bee97332e644bd897701521d243398dcc97332e646e6c76512e52e664bd897701521d246e686ff0e5e2e643bdcbfd12c2310c3bd89689b9b25dc04980910c561c326dbc82f101229ca6abc74d12f534e663b8200815702ac07d4d0f8c5a0cd43984d0d8cba18ea67ec3191bd60c5a463c38305ae231c66dcd57068d2f4e12b8656913b1dd444e48a785c60b9445345018a022f4a660c4b70a12138262fc48d02da018a629c3790e95304e3a6874906f6238a5dcc23f0c892dee0fa85f696b72554008800f0026229a5a5c9d918722712389c5f70bea102c0fe803c8b5f16bc3894861929a0044009800f10c12c96167832106012c3e39183150632062407b43d7887e0f5c21d4b0582d2032a389c7131b992afe55f83010606078c06c898e91730af43b288b8957f27cc6cd89ca9553014c028839d06f9299e15d878e801300246db4a6580122c12530c0091bc9297e0048a5e94a300245ad4a4d801237524a4c00918bd25160048b0e922b0024687491180123432484c00919b52416004894891ff00245a54077801201da03ac00900e900e6004803880f3002403c403b801200ea47dc009128900f6004803c91e7002448a48ef8012314a343c0090d0d19d6004867491d700245bd48e380122c9246fc00914cd23660048aa880c7002403148d38012298242dc0091499210e0048a64852f020c46b8217817e064c51b810b1a4e1e14021417382da05841b141038206144c437410380120a5c0818173103a210c5928a4d042e1d32421c7230206138c0b4874c852f)))) (q (q (q (ReplayFast.packedGroup 6 0x3d2714c051098a018c46f84590a553886028837b06f20d4403188df08ba14ba5f6c051063217e45f685f69c37129470ac4bf0a66212c2958e0d82c233d2701ca631a810ec619181e30c06161439481c30b7e21c443d8a4f0fc62014180821907620bca100c7210bf224c415582009c03131444d4dff946a1cec50442598cae19441538258908b0144008800f002621126f6c6511bda19526f8cb59131537b62d382a504b1379e02886831812294269ac05107f234d42e985d7123a123414080629bc7174c2ed843f0b3a01140e84ddb89460f5423344618032118412d4dcf8c3617da563c61d158d372e078831c9b93072c5a24dc78db61d7267ac18519e9370630785f69b57061c2964d61881a13ca542cac91509355e3c68799059e385a28dc0450a35353629181771c5103be07780749a970624058422980a208a40234d4988fe11a25d5c321175534b64e781c31339348e190832b133534360c483a69a0714cc2958161028533e602e855499eb029c0a14ce980a21d6c5f68756801301440078008989f16146274cc58b0a2e7a627c5e10c0618044d54c4388f614cc2958161090a155223dc49d08f612d261dcb7f0a6614ac0b084890aa930d61f38a8498631cfc617cd2b18352ed605f832d1769309619a83670356080a60bc3a3182d308e36a8756982f1b5c3ac4c0b855a1b82601c32109fe0b3c06c80bf032629cc5d0810497f3386c5394bf580a20044009800f11352fb60c48a9e97b3070c5704235808a08d25e9c04504652f461558070979b03cc27a407180a201c223ac60508e92d963948b649797082458b4adf89922b7a5e2c32917b12ece1928bec92d319944b44baf8e5230ea36fc05102ba018a36ec6dd00fe1b7a5d6c729181516b639385ac96cb0cac701405b8046016a597c0351bc52b863958ae0962f1d440354adf8a0a352a568c03319d12b063958ade953b1ca46e74a838e56376a52ac7631a9125fe3958d4c92f723f467a49778b0e34324b9c72b17e925be1958de692db0cac54145bd8c0e16f24b4c729186925863948dc692bb1d8c6b049598e5633e23bbc58d0eed25563568c56801b1ca40064081811602024a8c72b1a5925363958d029227168c54e48d58e522352488c5a717a5235e3678d2890e70f146e4485f85ba372a2e2c2a31989035e0d280d68573029c6e0421580a20044007801310bd02ae5b280928153029c15c409380a2003c009801111e5023e4d681f7143902360288b2e80e30044488406f9a4628d2028c05112d225fc0378071065a25dc5d9894c80e301444b4897b12ee310c4b9876514aa25740378bb3129a02fc05480710e621d3419a836912a20bc4041c2bd16520232038c06f00a225a42e281b70baa175c04783e107f225cc4ae808300e20bbc17589770e561d945d98baf129a254428282bd1582023641088bc810701444b485c50bae0fe44ae872b00de0f844018ae912ee2ecc4a68505172101c6037805112d217140db85d707f225742ea80ab12de023c4b983e10cb625dc64e872b0eca06dc489808311ae2ecc5d7894d12a214140c980bf15060af456087b510422284082810b1b3a05e410a82b517aa1a8c5d6406f92ee25544bd805112d21714049808d14aa310c4b9876500de06dc2ea80ab12de01c44a68519184a10f419c83ff12a20af44ac896d0c0a21cc43e8c1a92b301c44a6805112d2146456840718b8a01444b4895500de06dc2eb83e1178a29544ae872b064202fc0c980710a1a258406c84d5103b0414039c7bd10a501c607e80511c6625a2037cbc500a225a44bd8c4312e61d94039807100de29544ae872b059e0c842e28093011a2c5c4118bcd0a6e25945e5894d017e064c5fa8b8f100625643dd810501b225842868c6d087e0b9417183f110392f2e58b88a300a225a452a8bca962f01444b48a5512ba1cac05487ff162e0d325e6c05112d229544ae872b059e0c844518bcd15c225325e6c05112d229544bd8bcb8a32309419c895117962b444b64bcb80a225a46218973057a1d9430288731b552f16028896914aa25742828cef12992ece0288969170f0cdc6c24ac195ba13524bfc62512ed21ce32d80ab18621bda1a6c321182d08ae1c781e3164908961718724819f12dc39240ab80a225a433c897a814b0b741ce831481230054065408f80a225a4341897a80ab02fc19282f480a70e3c592405192f625dc052897f00a62ff44b08bcd00a217143928729044a2534047808d00de01545e58c4f0156045a02ac977014a25fc02980a90e92033c39786ff0ead014e4b98977014a25fc054874d06d2014c394805512a2070c3038091063e373c41188a30eca2f12048c977044a2cd44a6405592ee08945ac894c80a725dc0548b8680a325ec4bb80a9014a25fc3a683690e92196c5608955059a16ac029805100aa0c841be82e3069a07540488951116a25b44398dfb0d2902464bb8225129a02440468071067208ac11a4ac192ee02a4029805105ba0df46ab4aa9958210da44ec2570ca5212e25f84fa8f0307bc18a477b802a0332385c383176516d60c78419871a0eea112c72912f625dc3bd80a512fe212c112887b100a1c2c4b6805300a21d243a6865b06d21e043b28973179a0df420c8955059e0bcc45a85b512a218b4397441986d202944bf822510f620146878aa912a2) (ReplayFast.packedGroup 6 0x322477484a917ae29dc5be807700f20d443a78bf49c0318ac30c86e499133ba470085c71dce12a45eb86251e4a21bc2638c89001d3c960c38075098e14b276ec4b91dba14b2791c2ad192637b2790c74f06f20dec1fb806297d33c1c5f489549e2329dc7884647898e191a78fc72b13d5144627d84f30a220ae278ec6e3012535be4eb8d6f14653c6e4ec8b1714693c664eb82d106913c4e08088dc9dd33ba4789430f85a20dac1a4411d822e0c3c08e4f178e5601aa78ac07f074d3c4e48c84b91c0212a45be81411e2314ac787c877079e01e2786c72914293c2e51386ad143d3b760ae8edc9c0324645be818702ba12e476e49198e9224642548e009c5b186c7164f0986b21c92700cb7f14ee38042954f0783c6296a77ec321138524662548efd16fe3b945bf8f05123214ba782c52b1e07131426380789233004c007891907f93c063938a129dff3bfc39e873913a53bfe4ed874114513bf62548efc82bb028c0ae4efd96fe3b8c2954efb8eca28b2777c9d90e82289a771c4c5098e01da75eceef142912a62548ebd1dee004477184a91d7a12e443b852a9df328d43b08a2c9def061c5be4ef5861e1cca778c7290b7d3bb67768a149dc7169c7734ebd89523b8c75e859d0b9e3bc477a8011027e14bc43b82570ca6183c31086e49deb0b8c1548ef384a206d2778c39f0742004275ecee309522dfc75e4eef8b723bb6513865d14593af675e852f0a5604fc25f8011073e01ba775c9a5141a283c4dd895517d23372771cee30e3e171c5bf852a9dc73b8c774c6251d7d3b363aa8ecb0d4a3b32773c2ad054a194a771c4a900320ff45bf805f1dc601847734b85970a28d2773c74903ae18c45184ee39dc63b960c3852e9dc70054008808d02860a942988723036934f61d283a3002112a62548d3d085e01f425c801516fa05742714ee193b229e450a415d82ba050a76fc59d05be1c9276ec42f09c53b6e0d687249a7b34f42ce85cf1b063afa74fce9f134d3b662c685e29daf27446af898e9dab27544bf89929da710bc20e84f29b6b360c5184d3d895201f400c801507fa2dfc02f81430a5d2e1639c8a2694f734f451244a9895218ac6da44a985c63afc25484b916fa0d4409c835b0c620fd40318b8514f53b4650a8a1f135e27141d8c2cf07613b3e2b089f09d9b15844f94ecb945e3b262b089f694f701fc164828489533afc31284a8840b08140da44a99d7e29ec00c83fd16fe120c20e861909513b1e5348a0f0b1a2832762c9ed09fe27f2254c9110dba12a2761c56113f13afe3a48a309b6b3afc5184a7b9d7e28c43128db5097229ec2954db580323afc518839d05c601fc1fe8b7f00c214ac29786190c621c7c1ad82051b693b0676084ff0a06261a760c9dd0a0a262275fcebd08aa399275ec52f06a21d3a75dc37b00c53ae653e83009d6f003c69f4eb5891a194207dc185014e03ea759c5491711086e0e1832b04353ac63108b4697af13145eb4eaf83c21ac42f14e9180223a42617c58d185d1da639387689d5b151c4a2874914ca206e0af8b7c872f206c1cb4eab8b2e18442fb4cc78246331a754cb7f0871136e2cb84da9d4f0b7c0fe8c65062a03a41a04ea5975e19746e94ea380760c72750c2df00e93a7e66789d09d3b14dc4ac4e9b8d9a1d626b0c5071ac13a660f9831c9d2f0e8c1d280128197139448e80ca94971874525431b86660c6a74ac61d1caf1b6472b431b874a03a418d4e83882a00f270fc0f31d05316e1d28e1e8bd7105c62d8399073617aa749cbd10bf128f62cb8a3c9d23003c009886694bb08dc52e4e818d8e1b2400445f381e60e9463285f31d0213ec26180749d1f119412c4e8d882a105c007803c9d17004c0078011115d17ae72a80930bd61c7c27d4e8983fe245427d4e878f321e0c0214e85846608c413d82c69d071b6436d80089d03130427d4e7f873a1d7273ec0d917691ace35a86b29cf707dc18c4e798a5a14ac09c845d00c539de1dc8b2b05e539d619b8335008d31062848c4098ff0de463f4e738c62144c19a87349ce31d0439f89cc9cdf2c3c0f7803a9647144c5914e6d86d20dac59f89d084bb09dc12e4e6b971a35f26cec7651b3939a60e585d69b3b0af46ce4e6791aa1ca42c28b0a84a7094c00844db8c1e02aa1fdc71f0bb20fec26d8e658e9e398e1bd837900c539863a687491cbf0dec5324e5d88921e3a423c37911dd09c6138884685b30c9c16c81db1c25396e0a28063030e0de462fc24b06bd01460288c5e982701446094a6580a22992530c05114c1297e0288a5e94a30144528494980a225224a2c051128934260288d08922b014448a490980a22422482c051120923fe02888fe80230144008400f80a2003a009c051002523be02888ee8d0f01443434c5b80a2316a33ac0510ce92166028885891d7014447548e380a2238a46fc05111bd2a9e0288aa691b3014446c404780a2011a54fc051153d018e028806291a70144469485b80a2216a421c0511085396630a86c71caf103c2fd4e5580a201c40078013002200f42fd4e53856e0a4c37c454580a215242a280629ca309fc0ea4e4f82be0512726c33319c134fe02880131a7d392e3b5876d05a625b2723c05111de1a5a722c38f145d38fe38a8e39871e0c0a71bc0510c3210e421a8519008d38d6028885b0ca538c627984fb0a1e)) (q (ReplayFast.packedGroup 6 0x1d8451549198ec628ca2e3c1c3133d0d564f28bb51321094e14e8284840b0e3c4e141b9898a14aa086cebf1eee06e408d83e104a6246453b852b0a5a3c447c2835310ee0d54546837904fe01fc2e38b7f085e18c42718205160a06bc08645c78b8e189c102410d821a3b42102c7d7040924661298f770372046c7888f8505c6317a129cebf1eee06e408d891914ee14ac2968e791efe0d4c09f827f04a63d843ae42538c56118c0dc889b0b4e3bcc12949198372046c637874f123131be1718c6e9f0f0d5432b4f6f85c63dba7c2c52b0a5a11f409c80629f070e3c4df4f81827e0d9a7bfcf77037239e41bc874e9efb0b943924ef38b463bcc0fd80109ef70b8c78e4f778e923dda7bcca1713620ec44e34f77897e01bc7bac11b0eb53dce51789b1138e0b3c23a4f71838626ba78ec07700f201d478e4d8d9b1a1e72722ce451381207606c881c83db1c8c38f81ec9edf095c1b34eeb93760e3c77541ed802207b4779cef300213db63288f470dc93d6e0358f5b1eba273c4ce8f6b8d3e3a927b4c3ad01ed3d9e51a8a1f142a28b44d789c51ecb1a945ff4f63897214ac5be8877065f01f40ae41b983723d8c30c832e9ec706e468487490e962db446f827f0b8e360a7b0c64b0e490cbe18681b91e1a0f842ff8631065d3b4e50688d5134d2b661c189bc8b9f070c218c4ff0f6d0cbe4ec8a1f142a26bc2c281c315b22352186c6250373173c75f8a310a8e1884314860f086210bc29a83e11da628e4792890712ea275c50e8a2b135a27a44fc82bd0e560b44195836b065e312c424885310aa20143bf880705ea0efc6678157037202cc05c818d070a2cbc18681169ebf1dfc6674c4583c6311270cce191091043618a810d06393d3e2638f4e9ebb2c5c4ea4f5b962e274a7acc0a70071348669089da9eaf0e244e843ad830a14ba129c2530ca62f441d686e49e9f1c8c18e80711e9e00ea7aac6fb04d61bd27a9c98719be267a7a8cb15134d34ce3b98d329e9f1c8c0fc831c9e9b1c8c5a28ee29e970b5c4e149138126244c47940a1814200e27a4c74113213d1e32882a70cad324e36b8c92972327ac5c889969e8b07240da42498dae09243294f43827a01d2750c2e11d413d063ae852b1e7b129443b4f3b8e52284a79ac38f13653cce7618a329e63169c12686569e1315844fa4e01932a14144f44d9b871227622e7ca310e9210b62a38b6c87a7003c0a1434f869e1a9434f8a18869f286c3568a228237046c1a783d3079e10b2254c1390a6510b62628f08869f3ccc2e784a9069e1224799862b02360f8420e83fd0972151c2a2842d0c6218641278f311b36169c70084631da20e6c1cc8bf49c0319541568e01167b2cf403c4f31873e0e8479844a99e6612a42e7c5c70b9e360a254c34f09123ccc315842f02360f842ff841d07fa151c318861909520e7476844a99df22e1476383811e1a12a446488911d9a28d2799c34f023628c4797cc5311bd3c9e51c8d9f93d23c046448a13144a367c5154f099e1214ca77bc24f0cad306660c89f09b373b9c12786530cae118c3724d3f86b614ca686c18900112fa65198a25135a28745158be913852afe51883a991be0de44a2411b8752189408d83a9069e3ce431486211e5a36d208dc3a90b8e173c6c1811a823b26cc4ea899d130a0c8c55f8b1d1b39046e1a7811d067a3ce408d433d898a3bda08dc11d0752171c773834f085e10c430786290c420cf426385250ca21b5408d83a51a7d0cf67738f2702370e0419e83a71a1a060c08d8f251252366c4118f2f1392267c66789e69e5f24a46cd88231daa275c66789ac9e4f0e943928f2f1e4d3bde00b84651ded3cb63b18765145d3c5e4ed8f1713d93c9e1708d3e823b0d3c08e8017098a3cca77ac9c9162e27b2268c9e913ae289450e84cf0b1a0b446d8432f93d2275c4d68995017e0cbc16884d0823b0ea41fc811c99cb272c06c8984823b0ea42e785c7069e0e042178d830862107430786290c4204744488ce49b6b27a43958d6e99cb3bfc7928a331d9a23443bf8ce513ad0eb60da8076823b360c6da811d13d2275c51289ad143a270c515874105ae1cac23a411d8a9a0e941d18195075a131c79280cd0702047477a4f258eca28aa791c76513cd3bd64f489d7190325fc4ca43ad9e5a3cbc39243a99e4e0d3c20e842f085a3c9425c84df0a8e15141f78f3507523cec5188c81055a0eb2640cc810ff22fd47738f2300ee3bd479e4f3b9aba06240c3807505c202c279ac34f1e4e3c9426f842d086210bc20e85471e763ce43188757055a0e9c686873303063cd279fc9d906d622e279ec7210a5202c279dc3a507463cc679886d517e93cc66408bf49b37202c4eb89ad143a366c4e14ed3897e3b4a793cf31069e3c9c2a38f3b0c5618c4770cef91dc13cee1a78f271e73151c5184f3799ea14ca45cc9d9138a287c51688b9135d3cd608b833a9e670f3c77b4f319e4e12e4795834f0a8e15247948f2d146218643ab84a50a6602bc0a14f2f85be0b8403c4f2d9e5621dc0078ef69e5701f40c388770a653ca615687569e4f0d3c792cb7f16da005c2628ef786a214ca774c07f0759322643c8ae9099e27a2254cb271d790d460b0818702850d3e7748c8906a2171c2548d5106f20dec1a7806308fa195a254cc891dd212a45eb891994ee226a1a8c9191dee) (ReplayFast.packedGroup 6 0x6147cd4eb588ba3ad27ecc6e10eb92e967cd889119ea10245d24edd9dba38927ebc9eb0a0227ea40dc62110353f2e7e58a1c9f6f0e8403a83d3898e3eda0adc17f02b60f4a7e9c47f0a6538965be815d1c493b9e2cc8ee70ca6035c2ec481b903628c4686cc1311be1a2c629481b81021d6c518881b1ed2284c37fc0811f82270c1c08d0d103617fc5ab86ff0a6a3bf461aca39143a16144fc89e913ae0b5c5128741105e21fc4048975127e241c2688ac918693bce33a8ef29f9731144e14fc1874a0e8c7deca891d6d3e5e1c08f969d871d047de4aa9938a27ec55489969a1b12fc3ab8f9b15121d6c3668d0c9b270f4c0098ba48dff1d5c37f87489a4f33a427a4c6b874a2fd2582c1891f352aa60c9800a92ef0e7c47f80768d73131435c482781ce00e2040c08114650a2e53f88a50d52213414586f68d271aa43758d93148910761278fcb14ae219a1d4c0b900b50206040841d160902061d48a130e520ea450985ff075210743198a3114562aa44ca8fc10d26289450e808113d23f4c7614693944a197450e82090d250a5641389548103197439c86a512ea24fc4838f33097e14ac2208977111e223433b864f10a22f9c46688a112d231ac3aa86f5052a349c040469383260cb43528975127e14d42a389e9017e14147ea87b510fe22845da810b18d61bdc2b2817b00860a2c3494fd595ba25627e9c4b90a0e138c6ac8b7c9f9b16147e64fd190b615347e7c8430e993f36557805b0b711e2e3c588329f97093c2e44fc99cc61d2a7e1c14100f12aa6554850f1d852aa655484bf1e652aa620e8a2b1f82289432e8a1d069e0ea43198045155225547998ceb04092aa62ff8aa89f8328c420e8a1d14563f047e488431f853f26352858513ae3f1e39e82d11f8b32ac61e4fc39f46398a7e0ca311f82216c2a6874c9f831d2c5184aa9919623343278be7114a1bd425585ff0b0a1a9455f8aa89cdf12fc26284c71cdd107620e8a329f7f0b8c1b2441d92321072152c2a506c13ef616887ec9f7711042974bc38a562f0c2974f8b848e0d7a40dc54711d61d2440d88e2883b18bc20e4f6d97b63df2747c4b909c11e0616f87809b7f0bbc26a4d4b80f211a269fc0190b4a3a3a602c45d12211fe61728f6d1a96003a20eca31083a1a2c46f86730752304c4eb89ad1426287451286ad187a232c3ff88d4883b28c4086841d0a8e362c761441d87523da44f48a1d0ff228943568a130b0a26b44ba893f120e17fc5ff89c303860cac7998adf097e3e6c06880ed132a02fc5da87b50f721ecc5938b2914fe2b546028973001a1074757895507ce0b546df47f994620ea40868f330ff2151c6c547f99ed23ccc25f810d1f161fe403589d68ff32fec1bc824f0b9221bc63782e30ff234fc1b2813f1c8534fe1cd83991d6e118c3608d3f0ca93ee625f8fb691ff169c17188fe9f6f0b947b64fb58d6e100c2f04f8b8b4a11947c54fb38082087a75dc08701120ef2249c4930bc1230e4618c7f1d75230e1b0835f02723eca35cc5a5118507860f086b910993ece12780629cf300d401985e497f7237c73c4abf8bfe0f845fd8abe9f6334047d7c1910b01125e24b84509f5b0ddc1dd4fab81820ddc1784fa99c4a14546ac4fa7934a2fc44dd4f5f81e2102401e43a99466246431083a9143a28ac3528629135a275c5158c3d07123d7c4684fa5965e17827d1c54b0e912fa631489ac82eb0b5c1878bab02ea027453e43a98c5228c41d48a6506f604e43108679069e196c2ff8a1d144a1ce42c68be905ba0d941b08237070218f44aa8fa1911a23325f4c20517d13e7e07280389f3b163c2f04495892a12644518be70eed3e6e27d842509e935163e08d449f33172c55f4f97823e3c62102c20514653e562a28b7c9f270d6422f8532875328c41d487489f230e6c1cc801099bb078c66e82cf1502384a7c7c2e306ce0abc09f80108b930b942e44f8d9222095c0da84630ca60aac3724f8b88120f7a7c4c4c50a5a14ac09c845900c53db60a08a771bb20d84299854502da11fc2aa4407880e01e2793c72306cd229e16e88a698f73b9c63d4ef388c61b043284db588be004a67cc06119f1094e63b825295cb09fc1bf442f8b36167401c441d943a1ddc512410d957e1864086411b98022f52086c11b0eb60432186c4c5002604fc299410d92322afc0868a310a8e187430a8db5021a28c42a388df157e122429a811b07c217fc7bf830d083a2dfc5728ef7085e18542798f26957f046c3ad8abf1f123bcc0868489061a0ff426286310c562dfc299854d002e2b947968f8b028601f47b68f5a9f133bcc186810d09120ff455f88df085e107429a83e10bfe224451c8f891f1a367a7c4ca3907c218bc7c44f8d94ae09dc3a54f8b821a3cbc55f4f899ed23224602ca1d135a30145094abf9de60434244830d07fa131461d425384a6080a186cabf07e20c327c2c3891a413dfe39185271bb13dd603b86e0957f189455f810c9e1f267c0f189b49de73dd4779810d083a31042a3806e9da314cc7688dd905ca3c3a7aec9e70e563d727bbc99f13ca3a944f045cf9356279c2e78a109eb73c5c5c58f5a85470a9c15185fc84a70a8c1294a9186f22a427b4cf0113d13bce79c810c9da30b8c12583669d7f0cdc7b443cf8ec628d20dcc587144d043608683cf0371317e1c189ce960b))) (q (q (ReplayFast.packedGroup 6 0x20431882451dc125a67ae8a2e90eb28b43528a34907f27644f58a35132e366c4bf481b9fae265a34cc48d0d311f7e4f689fd1582266237fc9f713ce2b044c946338eb61d5c62c8c0a8b9b0d3c34e8a288b73058462a43b58daa2112143c1a300750916315808082ab2d5c792408182aa3c945188d090102188412242598d1a3e8a122cf6914261bfc3ad415582aa28c20e4c52b1c1a14ca0aac1c90c520724040881b048a3e642ff89ad02aa2a145828fe51c4a27a44d689d7144a1d0450e858d145609641da86e1050e27e450e869d0e8216344ba893f120e0b44195872b04ce30bc3f787ed070e100c45187fb0f322f244a683710a4b197c3c643b593d226b44eb807f094a14ac299854d19ea050c62a801504060c741c0826682ab206c5158081057a09144eb8a250e8228742c684b913d20554221826785a21cac667877f0e39096650e89c31f962a04783415583923e6438f84c5098e21bc7ff88df097227a43918a1d103628ac1228a250d3a275c3a0858d0bfe3f9412c84a50a5e0554168872b0e9e1fbc32d8a8684b33f947cc8fff11be1b845a285cd0e9e31440aa83da848b07247cc89d7103628ac50e80810b3228c433c8c870bb20dac12289ad117632e432989c30dae2cec75b42458b3219e42ec8ccd0396237c69f886f04b2131c22e8d5083932a1440d86331426275c5158a1d12ea24fc48380810bfe09145128fe51462099c25c84bf1eea3da44f489f9147206640e4825d8cba1d042c282d11f763b0c6178385070e21c44248403165e29144b48d0112a10726391871f11be07243ad8f4d074e07bc7a2825d151d099e40d82450bfe28ac4eb8a13144a19743a08a851fca1a6c50e893f120e1494296852b1dba047c22084a51ed227a449e86e1111e225433b82870c9e1ffc40c88a1155e1bdc37a8267061e0e1c1da894d1af914962ff881b13ae091451885471ed215342a58535150a3f9434d8a130a4a270c5d28efd070630d2292c2d10a3a17fc40d8a2b1462151c4f48f690a6a284c512865d0e8228742c2893f120e2b7c29289f90fde367c44783e707d230bc3f8893d1546100c57484510482254441f45259f36034407689951faa1ed45da4245950a28c412284c5098e21bc7f6842591be14943408f30848b09145188a8501021b5c36a8eb702de28745098585103618cc4eb8a2b12ea24fc48385ff0e520b447ed89f90fbe151c46f85b913d2097c34087ef021a1c744178da911461094402881110fe0fa44e18efd129a2b246ab47df86d60b4439486d70daa3adc0b7869b0b0a25d449f89070bfe2f5c296852b1b5616b4099818508ba19240cc87df00c604344e18efd04be2adc1c18ce313d236cc59788750bc20f9c1f4887f0ede2ca44a687908b7327e44eb836b05a2284c2c28975127e241c2ff85350a8e237c4f48a390d02043421289c31dfa0e0c2dc45ad97ae3d0c296424594622a1404086d70daa3adc50e8a130b0a206c31989d714561ca41688fdb048a16b45eb852d1b56047c0c287df13861fbc1c18817061d16b654280810dae1b5475b8a311fb6287440d8a2b0c6609144fc89d706d60b4450987290cb6043433486350d3616142ff851d0a6a151c21289e91472270c77e87ef0b5a0e0c68f8817104621fc18783471b6603046388170848b27e44eb836b05a2284c394865b021a199c33486d70daa3adc0b7869b0b0a25d449f89070bfe09145eb852d0a5636ac09e8185088221bc0cc87df13863bf41c18ab713d236cc6718b2f0bc221fc594834d129a16dc3c883cb0edd338e15b81e907722134558881e8fbf3a843ef424593f2275c1b582d114261ca432d810d0cce19a431a858512ea24fc48385ff0a3a14d42a389e9147210944e18efd070636cc21882450b6e0adc67184ce884b151c4f4854d0a6a1b5c36a8eb70d3617fc1d28f370e4a0b8475080cd08ca1ae429983ff084a10a467a815b0bc2045c43f899520032b742804fdb93ae3f6c7cd80eb0a8e03cc4ca89e913860e0c4bf4fbb8e820b4438e87cf10322234187893d023e3eea70ec0c1075136ce06d80b91c3916e67b48d1f017216e2644c817069116e67b48d1f0862030402d834599123f32122c38305ae3da42c28d1f0862030402d878d068a1f94122434586d60e0c16b8f691912133c2dc88490cce293c409878d175636cc1a24a858eae0202218c7190b0a0d3421888010ff60f9c53f8a4f15093ffe34781cd0bb13ff625284689ff7270462289aa9ff309fc1be4ff793ea29cc4c84ff58032166c5de4e258a8e38927bac4c7098a3c0c7ba4ba59c362e9278ac9f30d3a27da62cc07d1e292e967cd8ba50a1e316407a4ff387461d727f8c07d002e117c0a185329aa33544296827f02be018a703c9d113aa267415e8e069fdf14bc32487489fdb1d2442d86491f5314bc0af874c956f3ea47474289870629ca0b8c3b907760a240b88ab69e6f1c843258f370fbd3fae4da8959130522fe38f88df0a4a22fa7f4c95300b53f9e25384a507be01e27f2c07d00f61b827f1c5331e623d0a643c6d5190d386e2538e1a814f029c62c853308fe14b2703c99d1c0e26ca666c1cf19993f862c785910ed6350a49ec58d12793f7e4cd891f12a626fc34e82b49fbb118c45f4b05960a1d6a635c75b055a31aa582c2ad097e2c147cd8a9f1c3600227edc4bf0a5a) (ReplayFast.packedGroup 6 0xff429783db16ce128c24e8229087109165c58ec70a6a153446f88e305861d2c3838c8506d209fc34d86e7055608b418f87df19561d5210ac9cb0ac2276a08ecb8b00d6348c00ec7630fbd006e00e8081042a32c400d88b90eb61d5c10a83a5153e02043988e75066a32c4397801d0a1a0e0460584a108720f8419e894504b204741b487470a6a2944706858306a209144e4898512b21d944a08c8e848b1d94398831f0eb60e0412282d1150626444c0874104cd0cf63ab84a5174a15346cf42458eae1d6c60584a507021a6c7bb898713ca357c4a28259023a1d044108747102a2944187871f1b21085645c80810e5e00742868731063e1d5c3ad82ad07021a6c10a83a702de061c55b85350a96153446f833d14be216c12f836904ee2c3c3258a510a322e2c5cb84fd0b860ed42188351139209144d945c3972e1d9437f443197162e5c1da83510b8633dc122ccd917f236cc68f898f1296245c4c680c10b0a18046718245037a31c42188d2a8b8726d44ee898706ab357c58e8bb2842b18cc00ec7570eb60ab40408b5715120d54398831f19623a5c1d28d3d10c2003c4228215003a22b405f886506d6163439582f51d861fea1aac8b916ae2ff4040872f0e620c7c3ab875b055a0e0428e8b97074e05bc0c38b4b0e3e379c28c83551e862e2c76385c3136a260c4df836b1e91170e5c58ec70b863b1c1b58f4706d627d44c48f499d861fec5c04f4797f236cc4a589171322263476188490ff615c44a6880700b6312a2e1c9dd130e170c4f24de784b21a0c5284355972e13f46f38ec717160d547a1c9c91a67272c4c28c031365170e5d987411bbd0d5667b85c306062024407882f0f761d041aa45c38b8634ca67bc9b519ee260a699cc7306d625fc4c68989129626446d987411d861fbc424881f0ff6205c652815111ce34cc1874c7398e627725a5ca8916ae25242998b4b0a9602bc2348bbd80320f745de48b981022b2c45c4f3784822e4a798c4810ba53b7624485d297f302fc1928bf89dab10ac3874b9b89fe064c06c8329051220244078add0f761fcc625810909de0f8401f8b9a917301bc4ec8f1f13d627ec4bc89431216020476e8a2d1df622e439a8ed51dc30dac16884ff032602fc196897f1702347c1c38385165220842af83bf148a0aec6804edd93f627ac3ab872f0d9631ac3ad89c50702300c76ac519132d3a867a380d70cad3a7e19c87309cd727742b089ec8037006c3ab4e4598b21d726d5c3831305366e19c8d84969714b4299847f08d2366c7fa428985ae0ca414448b9945a276477d836b162a265c19c833711712c561b582d1063e064c4bf80bf07060bd44e28b29066a208458a89ae960b0bbc2694ab385ae377c6224a85891a12143874081950a3424040411d84b225143ab89490e92131433c8a651ffa057c29740818102189408e4351939627746d58988823b0204318811c848b2cbc73585e0823b2a140408b4b0eae1d6c1568381048a2c141a88b970c660e9c0c3872d156e153452f83691566146408e876512522e2c74f82bd1c8a39dc0e18a0c9d3f267c4bf898095672a145a5824506a218cc3ad8757055a0e9c0c38ab70e5a1d945594ab79fde1d5a559c081150a2d2c399831f048a0d443ab8b050e5a1d6c15683a702de18cc5cb83810d3617fc29a854d11be297c12f836917162acc4ce8d2d156d2ace3968b9715663a7c736cb2b1da52ace5c58e4511c2246c4a7899f134a266c4d08db319c613fc68f80c11cda06f46388ab3069939b627f8b2f189e39ae43f855f15ba15b2722ccb9057a26ec0e18e76961f3f8c38f86568e5b26ac4ea8a1b14222a3c7fd435196962a140408757048a2c143ad83a5197e2a7c023801b181612942508ba50a6a152c05783510a6613147068765085a2c3c39684369c1b26ac4ea836b06560b4437f4b0f96962a14040875b048a1d5c65f801b181612945d2854b015e0d447638b051d820e0434d85ff076a38945878e6d1c1938964e7899d1d4a274a706ca8501022d2c3ab869b048a32fc00d875b07020ed47bb8c0b094a2e942a580af1d8e2c1476085ff161e28344d3898f06561ca41688d109beb27c44d08ea513e902be0578d9a961f3ddc29a83510a662c3c0ec85e310fe2b745c582d109a620bc05f8f48876b3b544f3401b8eb60e941568381076a1b5474b8d3d001e2184456801b1b571d944bf4d9f96da13147f84d9b802e131c7fe8532974b1d6c3a48c6317492d2e0408625010218c45a54d579e5a279c7228ed4969702045a5862b1e5a2f0c78b872900d626744d98d571b3625a26abcf6512d12d2e0408631169531564e78a1713c226341c4897e969731540408a851aae12fc7cd850d01e2072427983d5094600f416f8c6d0b4e2d2a6abcd3f1aad366e4e88df51441355e4e78a1717161d7c58b4d3f8dd21ca47968ccd80d63c5c643c561139531560408631010218ac7968968986b36c42674bc3939e285c5c58763162d2e967728bc2969711a402f854b19ea14b257bc50d09e52b7e7358bd4950b2a1450f4ab7857a39da542c0810c4a2a1245bc8b716490ed63ad8757182e0e941da4175870605d20b8c1bd02e12a165428b97010218c44ec8a15135e271419181e316962a3e57b88d4950b2a1404082450eae18c44ec8a15135e31ac4b786d51dd92a1e1c28fe0950b)) (q (ReplayFast.packedGroup 6 0x2416756890891730c0c06e80db1d71085e1968216804f2bfc01348b78eca3b8215acda7056922b63948fcc90cb1ca441748619e5a3d6a3fcc1410ff121162c68c3084d31ce4134483b865a3442409c321116d201e3958d1e8fef3c7c5c841479cb6051a3e5c6031c05039627f80e485131cf414447c98e562fe2145c60105151d1e1958cdc8dff1c847bd46e78e562e02203cf03080d078630181e08d631c9c65244df89be3d8a356c4c51e9d1a262c68eae8c9714145da420180320802319c2cf175517964848cd48b9b1b5c4bb45c38bba17322c7c5a3176115c625b8d60892f165c6e0446f891a391a230c59d1b9107fe0ff891488a7169c482445186863e12221c59d1ffd0ea62a38e8e868b11bc24b428d8e3e3d3212ec07f08c10926237845080a30a0c02841ef9b1e0fb20adc57b077904560438089077d033633c8d24815f0a34057801b1472020428e8907127e25d450e89e913f23ccc515872b05a20dac3b28ee1132a097406680e5068a1c5c2c185850b1e164450986790baa174c0db83e105e61fec4018b2910262ba441084d502ae02e43b887c502562a1c78c40e58e5603042a18d1e819b0c7c1958efd135a01140f780cd05c2039418b8319074a308c04640cd90de16942628bd708ca153446f85330392216c0668ff10492056c08a41ef8f0207bc1d18e84868b18d4515876506d60b444f4872b13f228744ba89070a3a0d142cc86790baa174c0db83e107e20fdc179880110062ca45868a7f15d2208426a8c4b02ae02e429a8d51098e21bc0cc81cb034a26b4329860500561a6c7d2434594561d941b582d113d21cac4fc8a1d12ea24fc4838a3b14260d1405c82f51002200c5948a7514fe2ba44108ac909aa055c2218aaf0cd20ea460e4443838a16dc1458c1c868b1d941b5872b068a20044018b2914ea29fc57488211f9a2b2465281570cd21e343cc83a98d52353c2f1434586d60b4439582f5100e07140de83a90886199c2a0834488871d941b5878d0eda20ec3b384010886208c0ab8453110a17942f08d4f09a31a9c52244538f92157c229444388022f9c3e58ac908a5097600d89e90e5627e450e8a39144a16347618849088635b412e444380363ccc2b88efd065626b418f82d113d21cac5128741143a16343f7888f102e0dac5158a3909a2196c532893d0a9a11047dd852b0702110c3c08f7489a313440e581cf11be1d3c628837d02be0f6c781852c84bb1cac50e858d1d8621244388a2b12ea24fc4838a3b142610cc00089510a6a09722b8c01b13d227e41688a250e821cac50e858d0f9e29fc76187fb10e21fbc4478823102e28ac34e876506d63ccc4ba89071472055c17a894d100e02e40db843309a2196c532893d0c7a15342208237047e09047dd852b165e110c38f87230bd22a647ba44d1803627a439580810bb617541f0871f09a214d42968f971e8110ce3958a2b143a25d449f8a3b142619747e6428d80360a345ab8f32851b006c14689d6876b1ac40f48ed8851b02bc1da801b14722874512872b05a21d042c6882f11920a3451989190d5a30f2146c01b0e562874512858d0e820b444fc87ef102e20bc4048ec30ff621241b58975127e241c04083fd1dfa270c64e828d070638f45928bab01b60d1c0f481e70abe15c411d856c87fb3f043ad428d943a28942c6872b05a21d0476187fb103e0dac4ba89070dd20bd44038c9d01720ff42688535051a284c218c6830e910a361b5872b100e23540e28d010fee15cc14643fd836e25d449f83e100b6284c34185da876b006c4f440af9462006e0408acb117202bc040801b052f19e42cc811d8ba600761fb8a508037006c00e8f2d0102047474f8bc31a7e25a208ecb8b023a006c00e8f2d040e0a5c4e888fd126a25ac4f189f31dc2263a14bcf2d040e31545c58c870d4a16147e34207840e275208ec01b003a3cb40408f171d3e0472144c389187a32bc187424593ba261c14489b48453120434a42158a1a13d47af84f2823b27b44ed872b0239081e1c483b4823b27f4487894712fa26647708a2e815f006c00e8081015e1cc439783351e5a143478b8c87040e01aa057c01b003a22e40578949097e04746778f2d1aae08547c28e6b06a215844bf8998823b22e43a4874d050600746288694815f006c77f801d1172020429a854b0a9a04745328a510b061cbc2868519015e081e3958e6a823b007400d8081023a3cb474f8f5a823b14d45c58ec700363bfc00e8081159602be7968b971d8208547358f85105e1fb446488491d9a134c05f8998803b006c45c8081015e19cc14b874b0a6a0da45fe8207171604746878cb10e620c7c10a806b05a20072103c5991bcd047619e82970ce61d2c46f827d0e0e1b0c387827f0e621cbc19d8433045e081c21285a71db502be45c80810e5e04745fe80ae823b25143418749048a237a057c01b1172020408e8731063e32c46878b8b045214d42a5854d11be238c3a5836904fa1c1c64286e7015e01ec15682ab01ee0c74166801d00d627244e58ac113090476040811d067b1464397411d97fa22e45cb801b1dfe020410a8f85023a0b0e4a286830e92237c397824584fa09fc387842b176d047611485350a9a237c471874b06d209f413f811d0e0e321437382ab045a0c7c00e824484531d244a4874d11c61a24262815f0e62) (q (ReplayFast.packedGroup 6 0x9e2da83eb176a100c796835b171602bc37885610b0a180427f803506861474487897d13620cac15e8027104621ac45188b50c6a157c2b1841d0d5229143a288b10cce19a43758d01124f3ebc3b648b1857a0cac27f86010b0a301c5ea887110f215bc2bd87ed15d20efc17684d2883b0af4195860108321bec32d857b077e0ef41b483810e9e31bc20e88de804f070c2c2860109fe00d432788510fba1ffc2de8027150e087c05f8dd48de30fac2da8bb508063cb4458882310d6228c5ac85610412161430084ff006a243c4be8999017e0cb40c9855f0ac61bc43548a450f321e0c021810b0f6a23b65938add150d1bc62af8193065a161430084ff006a31843be866911da150c1bb86f091db158c2af8193065a02fc27f878d0eda1e643c282b700861bec085856f20021ed23bec32d0c021bd437b856f056e1df245ac5610c02228c2e18da7111e161427f8035121e28a432e8ca49163082430084ff1716193c5698b590ac22072456c2dd177d20764be85cf133116d65da84031d950fae2018e6a80571a9420c86690cce0af419586010b0a193c3ee8be71de200ac4588fb51b320f0c1f5883110661e643b3804f07260b541bb8e768833374c603440386b62ed40578c4b0cb63f447638403141e28344f089f114221a743b28419134a18145e488a317ce01647d3441995de2d644dd8689131902f60c984ff0ac635f405e881d09a5100e1ad80af18963f4432d8bb50a3a100c2da88f112be24ac4f989f713ea18043b28f151bea3a943188aef16b21cc44db89891d820c7c0c985cf1046228c37b86f505760adc256877d0a6a150c3a68d7d06d210623bec193017e3f543da864b021605ec74345cf90a231243ff82168b6b100c7638b8b068622b4411886b111e228c2e787650b6a28643be89a706560af4752860717aa2e6435186a1095e0dd41bb856312f51df65778b59137a1a244c745b58b6a1df43b286010ade23b23bec7650c0223b427f80350ac61df465f8d23116a0dd41bb89271fbe35f41678e1705162032493c02511ca0ec447048ed97aa1bd434e89a8916b18043b2811517320aec15b82bd11c223b44d445b589fe180401a88b50a6a15042a1874d06d216d246ec2b70ded16d630087650c622bbc5ac8731063e2e6415d82b70b6900d601a803100662fca2dac765022a13fc2da8193191e2ccc3b68d428b6b1d944c188dd0b6a249a45acb590efb13fc3b285630c0222d4424884f156229d41458e7915a62a0c49381930efa1602493c6010eca252c4c888ed8d3a0d1437a48b58c021d9427f8aff0a02252c4c889170d3a1bdc37a82bb056e0d122e7cec71436288c2e785350e9a0da447689ab0656070c60388b510f60b3c40289c105e232fc05f899291db2bbc5ac89c113261a2671d8c028b9f13fc47689ab180e21c443c887b15622ba44028a9912a2180c4d589711276240c5c585cf07d20f9c56486891c96158c52248ed924e2bbc5ac88531382264c3de8976915b13fc763864f10a231243ff885715fe23b4456896b14322ebc4d3821716cd22b627f8a9915fe301c5cf86011b4616ec6578535099a1d341b48c071962253c456821705aa260417a8cbf1a4532c63188aef0e620c7c17a82d5059e3fa2657c50112a2016c4a78b59129523b627f885115fe1ffc624864f143625c460389ab042e23b2493c50111db2d644c9440393ba278c476892713ce3c8c4f286010d3a100c7bb882311461bdc37a82bb056e2d644c3877d8ac635f41bb877d0eb5312e797874888072f9c4058c4913ba256c47689e50d3a306c52d8f77080610045778b59136a261c76083211c7a29f40c980b500150d6e0378bb51df62e2c05783430a3a27ec50f89eb1216250c4bc8a15145a18041ad8a271dda312c34e888f1146329637b86f505760adc2b18345895a1a74300858509fe29146be87e7107a030454c8769068a212431f8ab11bae296a1adc35b0b9a2fd4618c3a11861312e5f387ff189221443278a15143e28b4300858509fe25e44858a271d7a2ebc60d83e1135e085c1ff8631132e14646dc45cd8b9a0b940a08e40986304fc7b7807b1f6e1a66232830c8b9b1b5c12a85cd0b4a119432c435b913e118c36a8aa51e063c142998cf90d320d6c32a4c25938225c470e834c983b33e434c4bb5815e34345da4bf985ba0c5c612831c976b2ed40374bef8b4a2fba5e1ce1d05e52ed60578bb195122eec3ad83a117e912a623184a91de52eae03d813f0a5a14cc23f8c8d19f215541b2816b0ff22eac234801904b52eae232825700e92e961938e12972318144d74b8187463a6a43ec60118ce21f45f84b6796b2263a5a5c6e71319001e1f680d5000d035e33c80cd01ae194a58ec321065a260a587c76313f92b2e1b582d10dce23544c042c38c3e0b0a316c62d1d3d0cf6315833c956f25444564487890e12d202ac72b00a91f4644687ce8b5b2f5c43784c70b590be6395878d0f221d9c3e880b905ea0be419581c6870f0e1c1874a998e5635b2543c72b0d622a0c3b68d011ad52a0e33481c5155d02be00d80af13ad085e3958216804f1cac013497789fe39f245bc72b116d25a63958db2929b1d4476642698cba09a241dc72b1075051e00a81468f930b3c3e446ff85ca1bfa4a4c7611aed25063028f06922b1cac6ee45c38dd2170a484c2e11b95) (ReplayFast.packedGroup 6 0x2f40cd82fd0b56242c4d78979128618940968a2d067a0cec398412d86420b3c451882317920af45c686fb03de0874560812c843b12bc15e81e3059e0dd41bb87951afa225c1c5866d0f8e18dc23a412d895a12bc19082bd171a0b3c07283b907161e640968d7c83df150c2be8de5005a35f205ec027017a02a20cdcb910e8902f6057835b00b22712054c02701520f3c1618f2c815308740148007083a009c0578647015215844d886050ac226c415e8947121e0c8439588a310462f2437d819b1332064c2b7802d1bca02f20cdc8a3057a1bec2558bc90cb6208c1908b8d0c4a14640cd83f71cc61d3c46f825f0af600b41df83771af9066e6f185d30bb610fc13f82750886166c2e48036815302a430288f08153228c411819b0ac226c44e389991b3a2f2415e88bd05ba0e0432d836906c20d7c3a780a91176237c129831c83371584084412d92da1ff40df402d87160adc1de4029805a107401380af0052366c1ad812d0202265a096c35b09fe07bc096835b0a02271429a839d066a02941f58a770f02166c01d412d86b6265a014c02d000e208c20e8027015e2d6440d810100521d8c7968d0f138d00a60808193065a02fc10484ff0b5604b4424885310aa1ef46d1855f0c9600a408580d1010a010c3c187890f32222430482b7077a0e041c88b11138d04060c9832d017e13fc06c800b0f66293c42a810109dd04b628085350ac229dc4e382dd066a39bc1f58a8b0b36219a080c5df09da0c1206fc7c5025900b60578027083a001c4518d9b0059035653386fa805b082427f802d103602fc196819301be21244298ab110aa1ef440285e11b460404325810b01aa010c3c187670b220b4c2f1819b12e5037e27f872b15fe082440d80bf065a064c28089150a6a15041e38f2d01be22143dd810b010a010c3c28d010ade3d5476540df83260cb405f820909fe16ac2f0878b07da042c41987b50faa2ca406f84cd07d6160c2f181d9115a29dc21744cd8ac2271a1e3c2c3043b158451a40df865a0b3c63886e712e60dd40e3402d89fe0d6c01680df10b900b61ad84ff005a07be42980df8f7a22d2016c35b09fe00b444287bb116900b61ad8bb11df613fc6d185ab0bc221ac4cb832d122a28b445a8979138a157c0f787b3059e03644188a4f1ba1001e378802d0c0a001c47880271b36037a084cb87138d037e20e84ff0de200b4302800717ce312442880270b5602bc06f881b017e0cb40c985010c962454085854101a21e2c20083c70bd215843be40df90ae13fc6d1856112fa04244cc402d883a1bc437480071e5a009c05783430a3a1e5c2d588a91036215c27f8da310a21cac57f8a9917ce17843ee84cd115e00b406f832b057a36642a0821d037e296426a45e188023e720dfc7830f1a01040df821e843b2f9c3ff85ab0bc20fb4458883305aa25b402740df970e254a016cbe7115e366415e832b10ae13fc6d188510e562bfc3ee85ab099e25442f088b10fee1d9c3b8804d031e1e0c3d8804101be08740168ad0899b215c27f8da310a21cac57f8a99101616ac16783211c7a25ac2a084cd09aa02e447885e703c6384c4be496b8b5622a440d885709fe368c428872b15fe2f9c26789510bc222c402685e711e315844d848a990ae13fc6d188510e562bfc5f38c49017e0cb40c985010c962454085854101aa17843c58d99196d1e5e013841d000e2d6445444cd97ce31c42f084cd07da32dc41880db0f2e1efc09648a9841213fc5f38c4910a216ac40d80bf065a064c2808915021615042f0878b80861e2c1f6481b8ac22662084c19309fe215c4058c4906420364277802d0212158c2ef8043060e1e0c1c587988fef1d9c4188cb703de12bc61588a8800f02bc013835b0de2312420e84ff000e181447889ae800f25e4485880b0b5625ac4d7832b000e2e1c4e285e703c6036c182400797ce366427f894312163124428899710361fdc32585410bc2001a4b5c4ff189223c66cd88b5932e02fc196864b1552034416e839d066a0c5a458c5ab196e366463888af970e266a2f0c401078e1782435c335014a0fac0ec8d688efb271c0ec88ac8e8b17fc5168a890e620cf419d8c6b0ead1bc637880270c8e01ba378c0af004e0d6c378833d1459179e5f38d991016078c71e85e7164a0e2c59746f1815e009c20e8ec106b631245168997177602fc196864b15122aa40688bf5073a04fc5fc464785863b2a2dac3a10eb5107601380af06b627aa201c6f718020efa1f5c7d7066a39ba1adc94504b2398a013c403004e04667678a16806b21ac45186fb056e159c2b28a451f62299a013cbb5004e27dc4f9840313fa1a9430083eb1e5a0d6c5c580af006a208c45181191bea268419582bd17fe106437d89b70cb60b745f7841d0702056a20ecc7f1186237c22e8c050839046608c8b591d8104664fe8b8b006a159410488a310d6208c4fb89f30d4a24ac4af85b50322150c1bb858116b2262419681190ef916d64fe85650ace27dc4f986010d4a3184495895f11e2299c37d86f70af619a46be8b590722262419683bc883b191c457403593ee27cc4fe86a50c0224ac4af88f10c9e1f743ff8be7150600d44d0832b03860af42de8d991a82087c1f38fab0eda1e343c2876700820b544b94035841218c474f895f11e2262476085ce804f100c01385611441)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221420586ff1e3a1c940fd86e3051a10bc123813915ca0d7a442c5f90bea0aac371481d87a6001c40d8bd70c32075c01e88ff0da600420ebce931225046607b80070232075c2d085a30b3e1f7c2a5842d096a309c01e8e368fbf001c2cf85a30b421c7c53b852b1e2200f423d8e3683af046400381d711be07bc7bf87d70e4a1bfc30c840b040114a646f8f7f03de0f7c2948a910d731b8c71645cf871e16420ebc11901ee001c53b83530c32173c39184c51e3a07ec3718247051a0d7c1bc81d683f717dc0fd81ab1f02395208cc0f7000e186c08c871f0b42168c2cf81f50a9610b4213c4b5184e00f401b843883eb29dc2958f11007a00dc23d84388233001c30d811911be3dfc39281ef0dfe102c35c85f903ea0c320f7c54b1cc6237c2a6885b049e07ba08cc0070e1a186c10480f71e5a29dc1a985cf0e46131478e8aa103e217dc371842f048e0a34150813906be3d140db88b100c60da42368427063e3b2c7358119099a0b3c3ef856115c2262208cc119059e133208cc1191cd63b04266881d13fa26241c7883a903b150c2b0890f128e25f42b1855f0ae620745338823077d133626689b6884f1cd421382328b9f1c94295852d0b9e1bfa1a9c3530e46230c33f845d0e9e3e1c29743538e4a2fec1a986810e9d1c3619a8c908d73237c1ea85290bea2a44371435d90b60d722e7c3d5027e07b62fc8bd10be903de00385970c1a03dc25f870d0f121c9417280391d0617e42fa85cf040207d425284650dc503de003860d0b2e25ac1e9873101ee31742078cef110a2a840fe833a81ef001c306896b0e6233bc0f6833b07a618342cb80f70e2601ec40d86e283db25ac00383d30c1a165c0f68cf9191a1ae43e385d50ba6072c1f88f1c8d730f4c40d8c6f17ea01dc20583f10d7107b61e980070c1a165c44b88fb027e2fd40f681f50f1214ac2fc83d500ed225e1e9881b17ae2fd444b807692d7001c306859712d601f403f8c5d14b2103c26d84a1150e25dc71b8a7707ee22147318c76950f165c3a281f11e09296625284a30be925de2a588df1cc63dfc3eb8d3885030a0472f85d292d7001c304860d0b2e245446f88551efe0fc437f8724922b23ec09c8a651e42174a47dc52f07b611f479848f98a6605041ac88910e4923c625287890a6605044488fe6916b0e841cf8bf4916318c419c8bd2915f163431e45e38c0a2f22115cef9143e28d451689c5045626bc43a8321059e203430281e314fe178c38b859083db01ec03f8ee3039607b2456ca1f142a28b420c89ae91530b3c65548a78b0a2b8c5cf42cb8596285244bc2e308c223fa448c59b0b3a01e2444cbe3110b101c1f8807890d70b945a642818bae339c45d82808d5b078c352859085030b8c1af41d585020752217c2471e4e14b2123ca7704a2091c7c4807681ef0f4c21780f70d59219e42a85d30902018a42bcf73145101561678054885f1e2416e87d70b3610bc75148558bae0a042e9481b8d3204fc1e98f6f00e91a6603d807d0d31001e00384bf0036143469388908fef01f45d547d591f224cc4b3878e8f8f123434b4039807a00e427d4325864a25ca0f9c2c103e608ca3c5c3f119cd1e262ce8224854b0a941b2422b943e26bc11589c48de313d427980e7081210bc11288fa8dbb1c3c38282a10589179e07980088037001c5fe801a81eb23ec07a8b028b9f12fc288853289070b8c6ad443d836e08ba157c43d0876120c25a41af937631144d2401b8036001c28681ae84a70cd460f41af835e179c79682af15862bc412943d98a66352429642b98a0a173a157c5e70dba001c15c82ae8597289c5168ea5135d0abe16e84bf112213d410a840d01e63e44008825103f20d7c16582ae85730cd457a41af8bce001c25f835b1eda14342f380070f1206bc15c42178a0a085a15cc4bf09ea1bc415c80f50a6614b403e8d48835f179c36e8007169206ba0d9cea5134d06be25f87d705ba22441ec88fb035e06cc2068f911f1e0d7c165c27d05951e262f3835b1e5a001c25f87891a621e2c16147b18cba319a3c5c78b144228bc4d88a290b863a923c5c34f0f161e5e4df89c11d4a266a3c5c38f09e613d41ff80d10f020d3c406880b14fe232c6278c5714311e267048006891f1d3c2478e628f030c845ca477d937626fc32e89c08ee32cc432547458a9a237c53281cf0ba91bc625f84f309ea0f5415c85328d0b09fc0eb466d81da2d8a2f3c5e71e5a001c3368609142a287c5168f67135e21d420c865b0de2169c34246f185ba001c34282571f1a244432981d708c61b9413f8c7a8d0b12fc10a466d800e191e2868af08c133f4462545e7800e16643868cef0a1a38ca0f7c1ef1ded16465f587548af736c44ac447393622f644cc441d913e2fd21f5c473196d094e51a8f0b04a50f1e50f8efb145a3bb47638a15138a289c34e887d135d0b0e5068a11142e26943028eea84a7287c50a8a35135e2ffc4e2421d8d0a3022106c05f00ba1a5a013c5d9021a1752003c007004e27ea0f7c52906c5009e013835b015d001e01380af000e0d6c50f40a98a6a0ee41de83690afa2d543a74007800e04b4054419b80e2004c0048b5b114e0832096c69b0ead02f606d84ee815302bc013835b00dd00a66ec825a800f009c05780a906b6001c5d88efa800f02bc01380a906b63c7c0148007083a) (ReplayFast.packedGroup 6 0x305c04085b5073a227c0cd408189720a9c186875b182e0e943ab80810daa1cc400783091ec2340a186c2a7061a16d430485cd083a0a9c18686090eae1b5445a430d96460dfa153c4b9054e2a243ad8757094a14cc1ac839d11f20f1c18683db8a2e37ca186cd5906190f1e68483c6854f0a9c59186e10ead0d761d381870a660f6400b8bbc854f2c8c15343579da62742153c2a70eb20e7c1d18d0906ae145c6f98f3e86af0e8c2898b4e861b144c18642a78d360a9c68485171be63bec67783da861b1cbc25c8d8709ca0d7418642a7854e0ab425c83571a12144c562872f0d22043406543db9dda22b21abc86b06ae359c1bf83d38a262bc21bfcd091e7d0d7625c872f1f3213921acc08115990d5e5628bda861b1a4408641f58c2607d214ec6d316f50a360fb833517da31a2125ca5907aa07b2046c0d90b6a0364003808d0c262eec54481f58d8a3952046c0d9000e07d412586190119092e00380d903ea2ce400741f5873e371a046c007011a168c06c80110db202aa046c0d9000e023438f85a10b3e165c01e803700f207d45b68439090a12d2046c03b044202346e3801284431b6420985f4805301ec03a82e5005107ee1c789c483af1864046402980520d9a0dcc2a1053a17da07dc9f113762ecc4c640f79bea27da06cc00701ee343406c871f0b46167c0eb814114ee04642998cf900fe115407d411982820d5c53b40d9800e03dc309811916ea036403e81fa81b3046406c80f71a1a0b8c0038613061905ae02f8c8a8233001c07b8613054a04643638a590bea14cc2098fc2823303dc68680d9000e184c04683cf03120e6c09f8119170a0e045d58f2b0a660b34172807507aa17d410085f910961a6c0b58a351e3e1d5476788cb03721fba0b5c61316d6088439841199a1a001c30981191e0612a208cc00702d6023207dc55504b605b42e440f781ee03ec38f80070b46168403c81410a66128c252847b0b2e29dc5b6807f00fa03641d786190bf607dc71b40fb81b203ec00380f700fe01f41d781fd0231089629782e30a96237c731819784960d9207dc0d901ee3c0c11287251f2601e207bc007032e0a3438f859f01f603dc0a083579fa6309a146c0070c32036414682e3032e001c186c08d175612fc037428d800e18640cb80d9000e02340b58885051a0a9626284c700750a3609f80070fee14cc1ea86fe82d704fc34c8075098e05aa046c1ed011a2a7c2fb416b800e14b42998c8d08fe11942aa803b02d60b9415287f8832f001c30c8007032e165c2cf85a30b4203dc2a58b6d084d065e003861901b2001c0cb82e3151a0a341ab85f7011a04fc1864357855a1b8a186cf2d000e03640cb82e318da2a341468f91070207640f881ab06ca0da4731854b11f614bc220830d145e271c46189b0861b3cb4767877d061a161c151869f1d950a8e39c82a2861b23fc4df42a38c763e8462b428d85c6388421282570e9e0d9409c885a832f08940cb84c50c123c720cbc225032e1c943eb83590a5a14cc2a6828d1e3a0f5435c82ad055217f2146c35706ba38d403a8e42844b131c7be419780761314392828d06b21534299835d07aa221206cc0d91a1a0f4c003861303ae065c03e807f03f71b1c05541d78b42168c44d41979a1a001c30981d705c62dd40fd80110d7a04fc6ec836106fe017c0b683da81f303e40cb818a83af34341e980070c26075c01d84c5051a08941ea830d0a661b2409c85f70aaa0a7424684850e1100ee01d803d0bf10a36295852d027e07b41ea803c83af0f4c40d81d70d7a19d404988f302723b8c57642259a1a33e400386130bf217d43648bd104b604fc64683628233186462e40fb800e1c7c2d085a30b2e0a3207bc0070e3e16842d1859f0fbe186c0fa40d9800e03dc06c84bf080e03ec1e98c1d187604641518c8304490a8e00380d9097e03ec1e9811901ee30ec2038c1d085e08961128cf91e3a3a0c1ef847f0aaa05cc151825a885f0f4c25f881b00ae00e60098011007103ee00380d9080e12fc07d841715ed03ee2a584bf01f6167c613811881f7237c2a584bf03de1f5c6368c2705c61bfc07d8e831da214a44424407897e29dc29680fb023316842d1803881f71c943eb82e31d06144206cc0070232036439085a10b4601e40a083d314ee376446f40d9823201fc03e80f7000e186420780ab094210bc06c83d301f600645508b6d1c6d03ee7818c3b080d03662178535000e046403f807d0c3202ac368869b18ba076452c840f01ee153446f8977032a3dfc3868aa10e4a14cc07d82cd05ca31d42038b8b1d820f8426689ed13fa271c4cc84cf0642036470c44cd9e5a1e5c39c84cd0b9f0c842e7479793ca27d47c189bf18062642217c119000e01fc03e861901561b4434d8c5d03b2103c07b8a7711621bfc03c881d18ee2a841b48f2d17161e5c2178a2e8f2f3b3c3cb88ff0b0e1ce4167882f10120c84709477d8efa3b3c47f865d1d9123fe5118f831352230e15e8812916301fc03e84c51b6a14aa44bc2cf137520760fe858f18ca0c542528ebe885f28a44d882479d4a285a08cc0f7000e04641e982470e3e16842d1828d9876310c01e80371b89091e08c83d301ee001c1238c1d0c32075c442840b0dfe3c7439281fb0a4e389c37141d787a6206c02b8013002200f40eb424782320f4c003881d0c32)) (q (ReplayFast.packedGroup 6 0x1bd432f876c81531cac2b184910dd22a6405485ff147606341c08b250f0207a40f380db1a2e0aec1ba83b881532a64167872b0ac61a74107869d11720c0400180050bc207a468b8be71146088204fcadd09221ba404080af143a27e44f48975127e241c51c807f0a3a1cac04f85ff0c0a28ec08089ad132a06340228381015221744088e3d01a902a630085ff15ba2a64167872b16521ba42b180d5101a203c405886d1046239c05481e903ce177c05e8d1681531cac59488e714fe22942c6882f15ba1a742f4840101be0adc14d80a90c6e394c11e895107d6133a06fcadd15321cac33b8b290d3a16345228d7d0eda340432f8951099e160437c8b2f15560edc31f819d05e5035656e8a99059e1cac5948b25117207640f481e70006345c12f8375058e10f4179409f93f202044f48add14722a643958491143a1a74057834312ea24fc483851d0ac6027c06f89ad17d206341c08151101a229453f822102a60ed46be865f01a90546167872b15ba1a7445c85e1110e2f9c3bf88a302a1037e0f1894115022a64395869d14b62c945f388a3041d027e167872b164e1ba450e8975120e284c2198a831752036c05c877301be027a1adc6e103163ada110c2bb0cc21bda0c6c75d094a056c29a88df099e3dfc1f088f082b729dc2978891031905460a88da715fe158c0a9865f14ce056c37d420f9b4e2bfc2b1838b148a054c32f8cca82a7369c57f86f70dea054c533418d911204e4532418b87421d7207cc1e91099009e6108a2b041e03e4040807f13d227e451289d704420d6c168836b135a0cac072818d004e3adc36c84da804f26b4195808113d21cac2cb8d67074a1d7434d8ea7004e17fc0c5418d86d60b443a08385047e336c667418b8f1621ba013c16f057a0dac168893f120e009c41188250ffe22941b88d7d0df5009e0b782bd0b2e24fc48383bf117a06344ca80e918ca062c43781331c52299412f8d7d0df6228c3ff82f3036e009a110c22114250c6e3588ae3175108864eb808113d201fc1e389ad12ea24fc48381f704423adc18d88b713290d6e51e82b5094e0d6c5534355947a07dc15a831b154d0ad60fb8eaa844307dc74a420f984228ac77e80f9138627e404089e900fe0d541108eb7144a275c3a0838305ae25d449f890702de0d6c395836b135a03944b482bd199e099c40988c71cee20942c98595047618e410788a50ece149415a435b8b2e18443a288fb02660a0653285cd0a2108866108a2b01023da407c8355147201fc49f89751d6e27a44fc8a251386284c4eb816f05ae161c32e87410fe22ba43588efd04030b5c3a087ef111e1fc4574871d0efe20441c182010c7a08fc2af836c84030b5c1c18c7d09360db207cc05906b603e41d0807f080e30845158a130442308407c83a1040210945124221984228ac61080f90742080404083811ed20a045128a130d46161c32e89ad057a270c193893f120e23145b2882311460dd41bb8ade840301fc040861d1caa02ac110840f03921c7c21a8b3c8393168c0f88c5c81f31d7436c82010e3e03e430789151efe237a07cc201098e1314391875d0d36308403f8407027e00a4348836706c20b1c0d281ab06f603e40e4877d085d104e5158281925a26b2100c75d0db2046410087890c1e165c44f803b07e20a02100c75d0db2046434d8c21010201fc203813f095214cc1ec84590e4a08040e4c1c91455080621a820083931874213407f810201fc209800680ff22d44eb88c313f212fc04089e900f601fc0e48ff307461b5c5e889091a0611ec1ea884b01a203b44ca82d106d61dc437341c983921b5c3ab41c9916a275c4e18383118627e425f808113d201ec03f851b039213d4476c50f1901146e00b88ec88f701fc0e481f900ed10d65bf847b115a146c21a48f391be3e22476c4091c61236646c81cf00c5230e04084eb082602bc45ac39f0eb522c6366875686db2bfc1b68a44868b2874515869d12ea24fc48383431476284c32e85630abe291447688a118c21bd437b82bb14ce0d1454c8ae9112522b623d8ea8913f18a43a2891486db054475d8a670eda0db41dc486786da1db240ec2bd1f6507b6306859703d91fe64dd83c713351fde1b4834c85071d341418748827b005c09e8d928fbf07dc72b479788b214ca3bec045045d07e61d181f905be0c7219fccb5129d02060408d09146108b619f822c8e1b18a473446ff87463a6235ec60f0b2e215222cc4a307aa0f620a1c05f08b201d40a146b9873e3e2a348c3a1027e376233ac1930652002a320c5970e49133626686408c13102c1ef40fb9376317c07d45cd98a21d3a2e5c5a10b4601da2aac61d045914a66188eb6839b16740e685d48a232994031874f04fe1752141cc631b5908a61418228827b04f41ec44cd8e2e18fa106c59714b221dc2e9820d10cd12a62d085a300e910be5158427944a284c212cea5135910762e5810c88271b6c3ab44078db23ada081c2e3020508862d082208103144c5f28080878f235456b8bae8393072423483d900be33d21bfc19107750d661ea893086ab1b6472240f9827e03e2186c3a31b8d0c260e1836b05a239da0b3c32b130100de0078013006d058e0ca816302ce138a153c01700320b9c49b419b93b227141c1819a81030f4c040419b93b227144cb835513f50206153830d05fa) (ReplayFast.packedGroup 6 0x1ce439d8a02832f0b8c0cb42298e520bd2112c6671b99083e0fb8ac682070b94081420d8ffe21444f686e705a2276c06c8e9d141508061e1840483fb354c4f441f5965220bc4b082f105aa07be3b383770f1907b65d98503174219d20ebc61b0e6106d62cf819b8c360a320c6ca5908d1056e0a88a3082ab102c1f8843882a3018c5328c0882871c8439183de823327ec2ab8a0881cf12342a940e59456287452d8a24815f165c30785d28153024c2e982a108561c12049ced50ba5020619381e3152a2fc203fc027139901c616886e6807301544c2403787c217fc2ed4027810200dc0138c47000d009e01b8155004d00de0138081006e12fc3ab875b055a024c01c8e1b151202347924037804e020401b8071000e308477d4071946200de0138081006e2cec038800716720c340fa800f002601fa038c037004e014659d8f2515122e0475b4037810201c40038c21010201c40038b39006e1d6c3ab86db074e37bc02881190a6a009c04080071e462c1c5c58b970eca2754511893b138228441b587410642161c403871d186a2014612407f80222402038c081004e00dc7928c21015d00de040808d004e343479240278102009c0038c47004e02040038c21006e0234038860d0b2e083403f84bf0e4a14ac29980e50b7101fe0408027000e00dc038860d184208342cb808d00fe02a45c38d670e261b6407380e5074a1c8c152828d18ca07f41d683150a6a383478f89eb13b22c544cb40a98102009c0038037184201c4306807f0152039c07287230b2e0a940a1808d1dde276451689c5135e0b5c1c18327057a3c7c1b588131cee231c0ec8a5c8287165c0f881cb0e1a17540da848b04f21a5a073c5970c1a02ac55381ec81cb02040138007006e01c4306820d0b2e14ac2998cf90f8e04cc76e80628153020459c800680e3020401380071af2009c038803701020234003875b0eae0e9434d86c503362d6416540718eb6009c040808d000e01fc59c8013002201c438f81d680e3003c1ec8d03001e050c23440378102009c00387570eb62ce43678037030e01c4028c60d0b2e251412c88fb00a22942038c0370152020401380070eae1b3c59c875b184201c426284c700ea2a8408c854b085a12d471b4071804e1d6c01b83a50102001c3ab86cf1672023403f835c806f02a40408027000e2ce4610808d00fe003c0388011006e07b430c88ad0bf21c7c68140a98102009c00387570d9e2ce43ad85f1154e17b40c3872f083602a435e88df11f502a60408027011a0ffc3ad80070eae1b3c5538093074a17b439784fd1a2602a4210816f0702308469980e701ca14d408cc7490e9a08a477240e792fe260a072cb8b0e5e13f4398831f01ca039c5cd89f681cf2e6c1a840e585ae26244c8898d1326245c4a587410b0e197461a83e9040102a64ee89c9136a31cc5ef8244804f02a401380e501ce118c2068e1481cf02a4013807f1d6e2cec4e189d707063adc04089e9097e035c64040e58152009c0728e1b0ead0396013807f1d6e024c3ad40a980b202a206ac5f318b502a651889c3010227a401384bf00fe035405480e50f1204640ad884b01a2054422a845f094a352c3ae80e703dd054625f815b00fa14cc0a08e308233009c25f878900fe02a406a8eb702320d6c09f886f0a6623cc43b86bc81cb035425f818d109616d40a88eb701a2270c04089e91b8603940f7c381132a0ca4167864b0f66293c181418d81aa0634206835a831b12fc20b84151d6e062e09f83d882b712fc25384a311f21d720a8cf6d1c61039625f841701bf143c27940d781d60aca049c4bf0312061c3cb884a8073003c01c40278102009c06f80af0d9e167c04984631fba19642e2840f0bf9024e01380df010202bc51c807f1462167c0498dfb1d6e061c1c086cf13ae02044f48b5702a228ac22080d70e4e270c16b859f13f23bf41b580e502b625a40c540d781ae284a0c5c36b16520bcc17a8add0b3e25d449f89070d6223544d68153038a06f470e85350f1a16b43b38e0b03e22d741e5415b85ae20244108c39199e07644d6861d0bed054e56e8b291786133a07cc6a901f1024e6fd86cf0b3e0e9404941519dca22fc29940d78cf23b9c20e80d6820334b470340df804e01fc04080d50a521b542318aa51e063c142998cf90272050403180df10dd03566118eb70d320e8406a818a81bf169475a40d5827e3dbc06a80750c9a21aa06ac1ef06a5027e53f8bf0804f28c4013807f0102027c50e80af07fa39fc16e835b1456129406f85ff0c0a28ec4d680d502b61c7c3a240df810201fc04f8027015e39fc1fe835b0942129434d82dd13d228e428e80df01aa3dd411281390a4e2994790848e81bf28ac50e8a2513f225d44838a13068a197475282b7051626b437b884f0f722004451821717ce265452d833303b2029206ac72501aa14ca05ec27504b5027e0138081015e027c6868a2a815316d47de409f9dfa01fc0138081015e1ba41ad89f91386289451c809f1012208443f88a1144a28744a089ad010227a42b1807f0dd20d6c2488975127e241c39582cf0152214c4288805193a02f42ff8a3b0202265402280df07022c9445c88e703d235f45228d010eda197c1f184470f99037e3ae84a5094e12840ad843911be1d147bf8ed101ab050444840bd8d3a08841da8d7d148a))) (q (q (ReplayFast.packedGroup 6 0x944013801b1a0a1b242fc813d035a1c941528aa1174e0cea0d6c30b035a0b9a09ec4c702790bc63a4874b02da1c7c397822700c6398c13e870f0e0e3214289842104a2009c00d8d05084a1b2409e84a8844f05b4030854f090a1b740bd837c843b187c341821d0e621d243a5816d04fa018c2448485176e089c36e421d8d06187c387872f0e921d2c542816d00c610ac13f8bb683df188410e400d801a28dc0f782f088a320ac44940e78e9a039c3a544379846305c211cb3b0079017e395805e85cb0ce462642c185820b92157c50d0c4a2fdc2088d5509420aba1d6cc0b0ead0b163b08c3c84a31d24669874a841f16740e840a98b2e30ca01fc03f086d024e15e808080bf3c7c211805f13ce27a45d18abb0c262e2c2cb8683012602a42ea827b044e0b1202fc9e90846346402f89ed13ba009c2ab89de80bf108c4f4805f13ca1a7c3b08451119a2294107860d0c3627841d68c67133d083e5c589e9084614a43b0805f13ca1a7c38a87110b2e0944563820f03b2173c4da425193d2108c294845111a21dfc465880b0ec2017c4f2869f0e2a1c444cf8251136a0e3c1938e3f15721642128cb13133e165c3b087510dd2261c7a98d9d06d20e041c489c90fae0b741af84c504a2129a294c56113b911463b089e900be279434f8c3d139202342af442393d214a44f38423133e278c02f89e50e2a11444da8f0f12820c9c44388110aaa0c0471d89ec88a327a429485631e46278c211899f13ce017c2288d1b130e16b4455877f1c7636722d6c9e713ca0eac67f83ac8ac727b4003855f8ab6277a2aac99f136a3c3c5d245298a522cb45c54529800e277c2868ca088a3001c6514423800e114202fc9eb00be2e2c172c5990cf22b3c3a4816d00c609fc6c142c18cfe1d2454984890561017e02f85991715017e4f5805f00c22e2c312815083e70b9403a41d583ee185c6348e7b03122fb474085a303ee185c2fd8e59007a0b040f985550846075438442878032005414385ef0ba9149e36086c3007914963938a3705ee003417882d506ee294a18cc6030f2233c452941f58656070c30185850e4e2c9c5948c071de228dc17b847707ce1c640fa420b83b2078c4e3833701da0c64391820b081228fa253c015174e1c4c25386e28a23131432044938c021a9c24986f487cb1dac1f2876c845b18bc116450385ae377c64a44ef8e3e136e32984a50cad131626184c100e9128e27785571241123e1cc88da891b0af43038218891701f4774447b8a6e282a0f6c1ed07a627b20f6c63109922bac19a83390e5e271c4cc850d017e27f40f682a1011a325a1d7c6011505061e1b2835f030e0eba230c47f1bb5054e3958add08be134c32d8c3702a5117e5938add156d116659c875b08ab0e841cf803c82f702340bd845193be155c32389dc82f7023429a84510eae01643ad82ad07020e8401e86d915121b54323817b16b2262c2ab898882f71cac07e85050c621cc418f80bf12b221244298add15d2064c52787bd0efe21a422a810500623c4c3b2817b191e16041de83771b49115650289c11436288c1678e2e88a302343238c96818f031c03a4325859e0c92223cbd714ee01d221ec007146110e612b8fbe886b12f425d80750e3e10ce1fc870c885f1b44369803c885b17dc62e86e2884f131c262807480f314dc4dc4077882213ea03ac07500f201dc01e44258d921b1c01e441d93fe181c4d1422d8efa08b220dc6c50f550e961d183a50fbe00f2018c03100660c1448f440f8c522d1a203c99316b226aa200c94b129e2d644ba43fd874a00f21f5cb8b0fda1fec1e5cb8b06d60bcc1e58acb0b8d0f664d188d513fd0f2e5a589e0878f31643ad43b58a260ea21d6cc7913c10eae34e85e2874f1cfc6d042b18cf216646b842758c22165c2fc41a990b61d3a0b5c53715c100f60048eb680273054179400f85a2399a004c00f004e259400485571d1500460e18bac801f002474885611d15002628680110026003c01e800909f103d602e824f1c69014e02982c7000e032e68c806e80a701bc0298d19074d014e7198053143e186c39740539be628542c285dd1e1a27141678321079e28d41c7899700de064c25b827500a607640b580f5144e3db44aa8cbb0196234459384f3079a2afc3bf889b077a0b8c20f82b10e4a06a4117416b859e0c8451a838f1bfe20bc65d40f5896e120c50a85850bba3c344e282cf06420e3c1d580f506d205ac72883bb1046193c3ff880b05ea1e0405980d109ca3acc27b8abf083e018c13e822e87570eac40d40f5896e13cc206848317ea09542e480f480a72714190806f04ea12dc4cb83cf146a0e3c029880b1046232c647855b12aa0da45048a27090613cc204889b0b923ee412a83ab075d0e9e0378509138a28d41c7833b0e6e08aa13ac9c5059e09d21b8cc6301cd0dbe023843e86db2bec3d580eb1d0100ee51e841503ee18442cb8c5d056a242401d82df18ca11842f3435d889a1abc31d435b92c6009c4be43538ac2155c4e380271371053e0c8814f077d0d161b78866862b168c25485cb00f23952186c5a1079a383a163cb6914690ace1b2835f030e390a150cd2108a23cd20cac92113dd05fe1c789b880e701cc085416582ca05fc0ca429b8ab626e213aca35132e27144ec895d1046202c6798e388207398c081836084b7) (ReplayFast.packedGroup 6 0xb4417a880315d23a7212dc03f132508ae4d186ad140107ee11581fb1469096633c8a3104b212e433e85451ae5096612d80270cf219c477c8259107d096e02f825b0cf219c412c8281004e3be468980271add0a0633c8b59146102ae14e80aa84b7096c33c843c84b719f42a284b90cf235cc5184137826e01d212cc25b011a298409c867d04b1096e33c8a3084b312e42a2853108ca08be3d181f385c607ca055c03d0da202aa0a9c4eb0aae054c76541c1819215242714153804e2812008c2cf0b0a0c8c3018010807f28b40a989f71c1226ac28c8d13143603f465f872f19de27042ff8a110e5a1ca412d84a9059e078c0d683b107c228b40e185850e520cac31a820713ce0fa40e08149193a030452f885b10022ad47318749161a0ffc242803f043507064b889030f2219ac3c38aaf0082298a0d6c729065625b43fe81c082a728b428c8d13143603f44b8893b12060964117805f13ce001c5028b59080e32fc69189c1059e078c3978cef0bfe28442548635076214dc1f481531002200c53a8b0d15d2301c0e081ac84b308bc27f89e6845f33246778a110e52344c50d80fd13822d642038d090e5a180c254820783e20de442188ef0e9107c63a6855114bd073628b80a70a8e361c06481a883970b3c0e18d1c83930cdc0768d2f0e462d7c26241b98c3210445d382f0833720c42ae879881b3029c06c418d86a626da06cc0271469029e05381b90a96153446f801b076a001c01380d90c1a165c34785d3039a0a9439282a5004e06341e68ff111090636152818d00ea02b429940a7876a001c01380d9045e186c0e581c9059a2e5c146833503360d646348e7b0916029a0e5c02703d9072601383b501b207240e58c86839307c4013801b1e5a0ed406c8207027a0e240e58c5500be072446488d1105e1dfc2c38d5f1321081e7968207145d08be013801b076a036443041b9837207c600d83b5004e036402f8b591e5a33341da81cb9af2001a0e4c1811e1106e60e48017076a001c3a482830c1a165c12c8a650e62359c0c681b9067507261da800706b2009c06c82830c1a0a0418a8fa88373006c1da80070c1a009c0dc82a50a62057c4a241b98c1a072c0e481f115421c346e7841f0dc606e4117428380360ed401380d905050d662d085a300e90c563a4801b076a001c01384810c3211ec1ac8315031911ee25286e31ffa01ec2e5824a889b05a47fc43b584b60ed426f8d06827b04f40138b851dfe096e684808c827b04f412d844d08b211ea226c44d144d11ee12d813d00b212cc50c89bf0abe11ec263c4c719de0cec5ee447b8966096c50c801b027a01644df847b141e14a44d484b31406155c32389f48abf04f412d801b08f61554507852907a626a2294c2bd03c6181419087190abd12ce259813d0e7e096c00d8059137211ec500869d07a6268c54b8528896704f412d873f003601644dc8a0108f6277c259817b0e9a0da43238b5913de1d6c4c583810f91157e0e18a9704321a6c3ec8759149e0e0453845559cc223bc3478c528a532b144ff44ed87a6277a263c17b1cc112ce39f89a30d3a282454b894113fe21fc7308add0a6a2564677898a84b7096c514873f141512a600d8a051356288c19082cf074e078c3a3858d101221fc5178c1114e1129e01e80eb09f1128e167838f0ec239da250c257030d12261b38e4f06bd066e391871f0335059e196816686e30dc4141447b940a1cfc511444d8e7e2822215c6d50dae00f2212cd3d082e163a210c28306e2089a1f5cf231eed0cf623d89ec863304c41b0818909f10c2e0f88ac685e3131452442e7939a272474e89848543113472e42458fc61c72113c74b18a2094210ec3830a05006e315801a835b2a64335415387d2070c4b68c9d05ee054c05c87db063106564f889cb1342003c4f9403991aa2cac4ae401b844e304c01c872f159a143400d875100be15844e58b0f162d006e01c82270e62006c3978519159a0c7c60986730cb608740ca8027027a308476383eb1d8e06b44e4830b13a106b616883cb10062ba40d6898113463a744cf41ad85a225bc0e18a01131e05ac4f141959dfe285c51489db0b0e0bc207dc389139902c605880748073006c113874d1826343c0ca82a10ce63bfc398831f0c5a1cbc1b4821d0a1a144c0f6805f048a03ec40f87fb007229542b0898881f72e5c52787ed035a03ea122c05f172e26cc3b18cf6832b1cbc27e8731063e18b41138c131a1e006c3a683690ce62c8c5fe805f004e04f45cb821d0eae1b14763871d100a204401c8245032a1b9c6d54195972e04f402f871d10220b9c29b89b9032a1e0201cc9b300722722173cb97027a017c38e87f10fe62ba4408833d1fd6128c2768302844f006c11387030eae0b9a19ec05f13ba262460c857a844f006c34588df0e5e089c00d86730d16237c477821d067a05ec09e8731066a2e5c316831f00be14d432d8bfd0eae1a6c3628ec7105e1c743e787f1101220644468ae91fd61d6c1c083031fee0654672863b0a3e0c3a19ec73105ce12cc19e8421116200f2210cb3b06750fae17889ce861704f4178899d139a26146038ae31d390bc616883ea85cf006c397868b11be089e2868c96835b161c7fb413d9ce2274c3a18a0280370bc43a4874b02da1cc4397822700c6398c13e870f0e0e321428c85130842)) (q (ReplayFast.packedGroup 6 0xa5a106cfcf0e91082e3b987910f8a1dbc1e28d4c83a31e443c3881c8397268c5e589cc835b031427240198032169c123410f84fe05a403141098b32083a06cccff192e017c0468011829601ac03f400d801a189415780d9052e28d2006c2af001a144c50b820d144216144d8860303861ca451780d9146a0af408481ad10f6221c6038d410cb60f840e5807f021e271c5f880110d361c7c44e8144821f0b74087874f09c21a141bd871f028a095c46984ef03a1043e2a888ef06f2043a0e5c14b14f2285a087c2dd049e24dc0878bcf06ca13bc2d380a309c906b64d88a17001a036451a880511aa081c03f41098c06070c394854709720ea400883e1138e3504223887b00fe201446a400d82960834003833d13da285c51089b1146a006c517832b001a1c6478b847302120cdc0e5410993620af438c8a170c06070c4be890f128e271c7bc81e3152e0fa410c81ad0fb61f8459381f510da301c265841e801b26c450b820d146a006c5178007067a27b4510810905aa0b4c00687db13da161430181c30e5225f44878947057a123410f820b0f6e0fa41f383cf0ece200c7158b82841727b427e8ec50a0a082c4cc43cf87ce14943b38e2a801b070c394897d121e251c5938b291a8216f41d783e714a6030400641099362285c10689ed000e28d400d8a2f02120cf42398337067a27b423989b102123c5c0e5c4c3192d042651085850c06070c39489c702120b3c0f1886503961f6410c887f0dda2fc2106c2af136228bc7968d191986344c4cc8c97011a01fc1b5820d1046337a0a5c3cf00363cb2008c1e30646070c008814a896b004443f42af803628d2084c109138d0aa613b8654848f194c32b84a508cd07465a286e4830f0d7c1598187055217da087c35f07360e6401e4109859e1fb206cc0d913da043c157810903da26c2084ca2114520d3c51786050b1a3cb412382bd05be285c46081090222074404042df8cba1062109c62507f22c040888212848f3cb41048a2f00c2091a157c9ed069e28bc51481ed1362011c0308f2d048d043e66189ec81b30364796810f03da0abc50b8a29145e197451089b1069e1062157c10f09920cf464b81ed1362132402f8a2f057a0abc5c3899912b2214c10a87bd0efe0b7c32588bd1b3a03441b4836b070201fc63b831c855f288409e8856821f0d3c5178a29096a285c0f6855f0a32313464b82af0822043c27c455f808e0abc64b44b583da3a944d843a5874a0cd41468c68869f1a6c3ab834f01b212d464b44d18e5227c225ac4b5069e157c09684d08abf0d3c34d8757145d0d3e1a78a2d014e157a1a7c69f069e289a2afc55b0abd12d634d84b4869f029c2af869f069e15a44fa434f9a320d3a2afca050d3e280a2a4c50d06761cca28dc7f9137d13c6502855713ed137e0e182bd06d639da268c5c31441133643a8a1e888f12e46ae844689870b740768ce119fa0a0c7c844c18c3a2de225ec11f0a4501861fc86250a2610fc21d849f00c112d630c8b370e3e2922259ca8114e1128625084c489531aa426844a38036285224dc98b017e277a249c01b1389123e2b880d700790c4e2c780f1062616842fe448b817e01ca244c4f3090b1c7c52084c4830b105409a4017802e061400a40179eb2061400b441f8d4e1bac4938692846b1adc724410193ae01fe080807f1395040668c810083a306dc5a8407f8ac2155c03f41c1834607420dac28d036904060e08007139a040431282350e5d0b9e538871b17e1083e3128b4680c30fe424384b5168e176c030820e813f1a943028761013d0706562810183820f4c08041cd99d23102080c41f13aa12144e889cf133a180c0e0851305ce26143998cc9063e07344d98d2d02021ca44ec87db03e22ca43fb42e78382275424289d105ce073421b85130e6603f419d4485883e1d944ea42e793b2122c4e68d090383001c4e6848b0382276211ac50d0aae272a0e0c0070036070421041cd93a61a7471241c1939e272400389cd13a2006c4ea86010b0a23a44ab8923044e1d94244865b10b6261417381490a0a02fc196819310a21da42ae848503820fa453341c1904638ec1de410d8a2e070419c80a7039a0ea46c3885b089a0df4086827d0469027e19582cf071e078c5388591101a1c5c04f448993aa274400389cd0912122e2ad89da891332fc11389b30cb633bc4e78b59133a18142c28529039512162b2855900ff01fc4ed448189360a3c3cc447b8d560e443aa443d85aa02e417b441f80362762203c4cd0c861a8c3508d8c80e701cc269402b8e5200aa01ac7630069072e39481ca876b1cac2bd43b18642128a1aec58509250d662c2887c86a7017c77a430d80320c32134c76104d10c562c6835c85e3130428d42e185be19b2014c13b0051070625c81c081f3180407c4215898a0852152c2dd091d0a763678be0851b292c09a414589760a3209ac2df028901d609a8074827704ec03a40f181e201d2062c0c500e905060a08074815b02b403a428d897a01d2051c0a300e905161708074812b025403a4017802e051200ac01502890a0e206850f09f10a063918281098a0c5c69e839d070212dc5448adb13d2275c2068f2511da13e2140c4f1096e03b45a980f300be13042618723132a27a4141828113ad0a0e01382fd073a24342444281865a02fc0138a0706d6) (q (ReplayFast.packedGroup 6 0x37c428283291092214c52787bd100a191c4f7800b15de26e2005c32d017e002c5d983b300a90ca6280864713dd08ae42a85d3087e08ac5bb86968457174c21f843b0cf635d2105ca010d4a268c30289b902fe078c115820b0ea9094e129800d19fe3262129c26719fe195c677898b0eae1d6c15683d90dc20e044f7825313720f1c6018a090aaa277a173c3291b3a1814173881e84a7195c02c825300fd195e677875b16720e8c4dc845900fe303c18f8381140a262c32b8cff13dd195e0c982d70eca29cc4058823171d094e129826780362822129c25313462814500876507b2280c2c6813d0eb60e04562826713bd0f661608a0886fb0214504408386d61d944d1808307b1091e3a4874b02da31441be825104ee0a9c1234143828607ca17dc6a3054107ae2b182fb03d5195611f823b0541193641b85628c7f33cc1ca449f826a03c467e43d787f210ec21f849f157a0f5c69a409f84f21ca404f46398d361a943ac800c85530aa46f644b38966250231bc1cd00bd18be0538c9684270f4c00d80610426011a1d6c75b00360eb20e6c1cd0ef118b609a831c867f18a42a8833e80cf18a42f88067067f299419f462797ce03922f3c54f0bcd0d161a2834884b71d9412d46218e52128a30fc7291349184e28b872e850b1d3c14288ee8c1b1ca44ff415382a627da13cc7291375061e0c3825704f21a52087c10f0e9917f628384e289d300f4794875a888713a427288ef08860512109c21300c117ee2ad8bc1140d0ff61fe860711ed0ff64d5860314350c4609a831101610e8e1d183fc8be30fe46c545ef8c4234ea2f6c18f0b95179e1fa8d8a89bb169c32b418b869e335a0c4c629067e031621a8d9480a704fc029854716f9014e09f805314620314013806e818b12e43cb8c4080a71a64029407d8a2628c2029c13f16fa3ce409f8b7d0a8e3e5401381f31bb201f41cd81890972120c05884dd018a014a03ec4b900fa062a2f2c9f91e66155c0138a0686ff0ddc1bf42c18bca189c16042e79562293c17345e18af6116a251c4a31421107e2af845a813f283404f89a48417232c38d88808093012420f402f805e012410541d180920742254c02f009212a20cdc02f0092066a203c049005e101a150c049005e0a82240c049005e12021a2c04906890896024822488bf00bc024845e87cb012401783e483eb00bc02481f48a4b012401785248bbf012401786ba8b9f00bc0248a528b9b00bc0248d1685f300bc02482f8806b01240178034837f01240df42b980920ae2015c049005e00aa2e5c02f0092299a10bc049042d05d602481748b9300bc0248cc68b8f00bc70545c5805e0124359405b805e012402d45c380922cba2dcc0491a0115b601780490ad916d60178d7c8b5b00bc0248cac8b2300bc3b5458f805e1dba2bdc02f0ecd15a601780491489158e01780490f39157e024802f0f31146601780490ee913de01780490f2501b6017804900d912660248772892701243ca404f8092013a245c0490f2111ce024876c88b701243c64401809229f21b6ca13143a161419ac33514390d6e3b2849313810cd64eb89ad1566270a143c7ed04373d2c4eb40ab8c3a167c0554017802e13da0ebc50f06da104445984f70b46209a098c1df03d2269a017c02f127d00ce14385f880631874208850f091100be017821b125500be0178d19126900be49f802f06b6075a017c21b125624fc017858519fe24ca017c033005e39e444387e306b624cc0988e79110e204449f821b12562bd418f833500610d6e49f821b19fe24aa170c33305c1075e499860103ad086e10d8557125d0cfe69d81cf11dd086e0138561128d075e49d801b128504c610d891a822b16742cd81ac815f183c2cb84110bf22dac0d184c509e5022e1d083610262297a044c5ff0ba628ea043c257049e04ec098845b00c50216502801b140d0136024801f1b2e010a025c049003e00bc3c74049809625d402483d3129d012e02580490801012e4ba804d000e258c196804a809b25e4042804d12ea006c3b08970810b01244a7897503ae0134024894f12ea0224043831f06720cd44a58953071e0b3c1de882310162f1459283031572257a026c049129e25d430d835b05ca1cc44a5831f00962bf4026895e80eb1314034c41101bd019e28383f9086a247200ec01d015d019603a8062809b155c2b0835a809325d44bc801b12e21d94024404b810a021c02f895b0a6e1414245404988e625f4096897908e60d6c0328067009601a4024804d011625ec00d89710c0a08246d388a30fba2f9c08a87d50b0a2fc44a98cbf12960cb419f411599fe0452239c979003625c410487510ebe11cc4b380d9958a0362239c06500ce012c0348049009a022c4bd8979003625c435286051b4e228c3ee82090b560cac19f4461871e25520e9c1a703a50cc61f784e0811725d44bc808b014e258c68c81158aae257a045c97908e6022c14b8966811712644b8876508e625d4045831f06621cd428c894a811711cc24c89710c0e16ac2cf82090112022c19f87db161a1f7459488251146235408a86fd1b4e255c1b4865b0d3603d43a785f50ca2237c2304499803625d2239c61912e907b62cf8e10801b07b4006441f927e241c52343cf898a34521e2c3ef1bd213921d4c14106c90cf60f98364855f1264202420f8c52) (ReplayFast.packedGroup 6 0x161430381c305a6077424687db164e2ca400985ba84b3094414d89c684a30ce41ad805f004e02344e38b171365045628a8114810b28c4792891900a202140a4874910b21794116c4b70bf905260a4875a84372a3c7e5414991de09fc13b827d029215440fe8027045a316410d86bf055238d41ee8b70845b2a241d1421b944a0e040a48c21043617bc79d421b943a163477e89c313ae009c50387430a060cd40ec822c83fb211c609405192323c940bc89191e4a2d5c5128c2100a2163450e4051923201444eb836b13860e0c10d8027140e1d0c4f481fd00be241c51282870e3a212440c825080a3014448c425397022a2421142518e7e0d241a38123024a049c11d823f048215642bb856c83d3017c1d3402383d20e2c180401f803e008c10f41d18b8e3bc2096c19713c6017c07e8233141a286c7048d1b19f6269c1fe89bd063e074441188a3025a0af450f8c670cb61d2c1b482459c760ee20e8c2cf134e28340e188fd0c9e1f743ff85bd12da32740e8423399fe065a118c2cf1b79085653280c90885082e3f482e1098908260e78d3a812f025c18141fb8db21b6c70f83a3007a31942f984c518b606160c284fa83c70e8c0f0c425082e131418984fa83a702640a68128825704ac065c7c10ad100ae227844904761782007c02b001e032a015c02b000e003c16341c99a82132c0fa41a982760d82037c3e90a79014e2e2845a80572c8c0078ef91986003c16383d3001e01bc28984b9142a28b450f8601099a26bc7868f711e36072c4e281a905ba014c25c8a1f001e07244cb84c900de285451a890b0906111c3eb85450b4a093c0a083a9054a0da401e8cdf1612208c01589fa8397161425a8bf083932d6466481c90c26003c31581fa83931864309406f99fe003c0374119817e1edc42988050a4901563008585105e1f3c6d4887f11422234145835d00a9003e013800f0e5e143408c400f8c6226bc00789c5064e18ac30c8a1f03c6189450a8585145a3c347b882cf0a52091424641a99df60d3c165400f801e01644ec400f8c32287c013800b0c6226bc3128a150e86003a0cdc0b9018217820cbc17f13e5042612c8108830f27d40bfc5610aae0034013800a82f31d6c3ab83a10d9613a20a4c55111c5051e2a788ef0a8e398c0a38196822b0fe475880fb8e3e0452073c5bf07c206b200cc54f11de151c1268018810b23ac51840838d362d0a040c64d0809015639f893d033621ca01ac23104f608ca005c25313fe002c4d18267140a1d940bc8267140a002c4d182bd0eca282412989ff006a081c0f8860d00fe0da40e1832b01060b4473b898b070633244dc4035941200d4040874d01ce05840a4874b0cb6277c1338a050016268c15e876500aa094c4ff88f503860cac042836b06ea01fc59f89b901f6193c3ee87ff0b7a0c940e840fb941200d4040874d01ce058412989ff00aa099c50287650016268c15e874b0cb6070c195808506d601fc59f89b906ea052447a882311462e345e48bd50b6a1aa46238a008103099c502800b13460af401a876500aa094c4ff83690102196c0e1832b010b2a7441188a31731020612989ff006a28241288a93053a28042c2836900be099c502876500aa002c4d181c318a2020402c89b881030cac15e82cf010239dc1c0863880af1d2c63180e680ab002c129841d06f900d6006803513be01546ff8c9b040e04f202ac37d141201544dc808501f6015a0bcca0302370d3c75240fb801a1d7c374803513be002c4d1825313fe360464b87d7042a30a42d38a0114060d3c16f408580160cac4d14057801a03ec03f800b13460af43af825313fe0c24129860c80ab094c306800b001a1d7c17e89a3064e082c12989ff071e09a4501859f057a1ba401a89df00aa23bc340808507720da40e580f5049e015c15982c903a60a12042c38f0016268c1938823103e202c56a85610eaa27bc34d863f01ea01fa02ac00b001a1d7c17e89a3064e082c12989ff071e09a4501859f006a277c02a8823101615844f78d8119822e2431f8c41079a293403f40558016268c006825313fe09a4501859f057a1d7c374803513be36741dc898b06d2145c3a781a90cfe03242718723028a18640c381ca806b003401a8a0900aa094c4ff87270a6a02143af800b083a26e44d181c3064605fc15e83b106d21d3c32d85730ade046c1de4055801a2824042875f04a6002c20e8035137227fc39389a311ea015438b8719027a326c0e18323057a3d9457083b114020da42cf817909fe27bc6bd8a490da61c8c25041798e4e0af40e183b106ee0dd419187b707d207443ed87d915ba293c4a882d90b9d01560068a09010a1d7c00580351372268c191820b1a32325a01aca09001a02143af82530016107464b89ff0e4e13244d188f5006a262c24d80550372280202ac2bd0ebe1a940fa84190f6a208443f88a10cd2192c66f8d9d03c21bec0bc83770b6900d6006800b03920cdc26181ca801700d4006800b0c3615844f7850d0822122201acb591316002c30d83d313be0e943238034801728041e989df16b2262c005864715de00d64f786891371002e5ac898b07a6277c104825313fe23d4005887910f62ba43dd8805042d002e5048085001a0f4c4ef8b591316002c12989ff00be082447a86a50a0a150430082b9075e15bc01a400b89da))))) (q (q (q (ReplayFast.packedGroup 6 0x332413d80091dae208c3ff83d3008e01841ab417b985200e20a9c06d007209ec50d8c2913cd01b60a9800f0072084c1e9817b001201fc006814b00d61884036861e82f7073401c4153807209ec00489e71e4614345a483530e5e189421b834f1eed00e665f815300722bbc760800900fe001c005805f02ce061c29b817a830f05fc4ee40398c3232cc0c3800b004e003c05381b5052e00e20c3c51d02a6061c29b8ca2830f054c28e8ca31966054c760800900fe017c577816702f705fc1688989017e0dac68f41539ce633240bf8047198609ec004807f131226844fb836b02a6208c15487ff11aa27c201cc009001a01fc0bf8989134200e44f841538eca337a09ec027001503de40587ef0b0a06ba073c1910bd902f631e86550c7502360fd81e30eb90046004801080db25243528cd105890166004822680af00240734055834a02f2004c27b0012052c013805700371d94278400980aa03dc007817b003632a4004401b80ae0a140cb40098036002402b818680370024007801b069e015404681530016017c14281cb14d216ac02c813d00260d0c14e83ad09220b3c30088450fde36a441787cf0786223c451887f05162a8c1108a5b1bae1fac41c806d0ad6101207bc055011a002c02b8009039616ac007801b069e155c07b405584f60f4c02a415380ae13c202ac009069e06cc14281cb14d2016409e801307fa0154167872915e60a6c4d5405580120d3c02b8153001e00240e581b300b2004c1ac89a9099216ac09e80a70016187c02a41b383960a140048a1904f60d3c50d83d30365072e142827704f609e40e5825d04fa003a154c5130c4a0f5a13ec02700ae002402c80130eb60e042aa84f1141e225c19084b307a6269213cc1cb04ba009c02b8cbd001e01642634277846628320e5c05700121d44317800e80af09ec323805900ae072c573833b0eca00fa0e5c009001e029c005827704f233fc004834f0c8e003c053800b050a09f402b8509096e04f402c80130c6e2b9c19d803f039606cc50c41cb8992072c4d4865d00ab0b3c02a427999fe00243238285027a01640098a0f1422225c4d28a0d058618dc23a40578c8e01642a4800f007e00241a7864719fe0fac01f87650c8e01641428009027a017c0468cff04fa00fc286834f1d8e004c13c812d00ae1ccc1b48e63063e11b41678af30f9e1c7447089a9134a29d453f888d100a30bc32e83af045231c449e83c903350a7602c80130012017c1428ec7027a00340a582cf105e2324230429b8cba26a2142ccc308b209e2103ccef0676303a004c20700120972103c207011a09fa004c7570eb61b540044279811a09e200bc24f06be0d8c39081f31dee295c1ea801680130e841cf800884f7006c0074207840e003a02cc27b00b20a142238547001d0a1602c80a7001d09fe2ad800a84fb003c00d83fd0946283430289a484f7023402cc05904f3002c13bc55b001909d616881250fde3222134c18f07260eea133c5cb06420efc0168375083d09760068a3284b3113c22485e0823723bc08d4251836e351a0ffc6a311b904ee2148116822711cc258402985ba1f5c53685a30b4200a40788e890639026e07682dd19d613ec20a85eb19c20c746328113062204ec0ff40978136025a125c5071afd091e16a858e84570bc4413422388020c1210ac51502350826262825709dd051e2a881468017002c503411b828a0cc408d41fd8c5208220eec1c30919021e7ac831c80cb09541278087007a115c12e806482ef036c2e1412b871a15a204cc36b05a2208c41087ff102a0bd41a3830f052605dc04c814d025506363fa82be82b70adc08c41118616104426284fa8193003c518407d8c1e165c5a380c90cf201f2064c18d029e0fe43078597019234d428986bd168e044423780c503ba031c0ad41dd8c1e0fe40c6811116d6102c0ee822304e901f6064807d1a69077606483f90c1e165c5a381550c121274243418d8c1e165c1fc8b6b19ce069c2cb872501930fe4064818d08862b14518418d896e144c2f241118c1e165c5a38683198628c2064c43507f21af43078b6b0382125c2cb8b4709b204441fc86870e0203241b7411189b210d41fc860f0b2e2d1c08882150d1a011c6fe411189b210d430783f90b2e08ac02381111b0a28c2079c60f0b2e104426280f301e20fc412583de829f1674219411b828a138427183f5018e018a08cc06d072d01e60fe88ea8033270c009c0790a261ccc00c80130675039e1e383ac80f301e4312872f0a1a063203cc9bb0032004c49480e7137a16144cd89b5138a006c4e0860513061414003807911ca3fac0e1811881cf34640c640198c8e0632009c0130a2e0f6c397899b06b618ac67789bb01ce2714103801881cf270408d89be8033004c28b8d091a2626f467789bb0b0a0f6c4cd81c30e5e18ac4e082790bfe26cc28d896f11aa0a9c32d88010e92091c53a80190e3e039a009cb35002633bc4dd4013936a271400d89c10672266c30381c304b2094403c82bd06b60c7c02f80fd11ca344c4de85850026053c778887910f62c9c57487e311421d5c26b821f0d36030402086f718c21e143348472829f181c0e182bd07ce0fa40ee87db1042087c02087830f0e15ec21e80b91002200c53a83af0916053c0c883770f4107761f483e7164e07d41d7819a8027) (ReplayFast.packedGroup 6 0x25c2c3800705390aa61a58645023e11040ca429d89921ce40288fc4830b1fec0c2418f8c2a0a2a0c2c4c900a225fc46a8059030a027a0c3c03100b1057e2d580c900c2009c146865b030e063c12e8233005e057c12d816f09c2095c14e850b1ab105be43b832f04ad057e12e82330e9e00bc27384e302be00bc0b7415f9e7a095c5b7815f1739063e119874f031e398a114c01902120b3c114429f8a2a2c7a14ec56100f5063e12e85610bce01ea0c3c0270307156c12e41178322063c20f4045863e04241958187013d009e2d5828d0192196c013806111d605243a44027812e04f439f85ab01920a3432d84c901fe0a7427e806d02961d5c544817904a61b34362803d004e1d6c06b80eb008a060c26287490e96045c0b6877a853b04f429b85ab01fe025c39f828d0cca198c2c380990eae1a6c362829b0026094c0bc875b003204045cb8381105e30d438e887f0b660f9c40c8b4318e20abc2e4834510690a6e2758174816f02dc0e541e187461b640f0428d812e01fc32e805681ab370c3ae8dc701aa00f200ec60f0b2e0072145c411174e0f3a088c0d102210a1e2b8828587461d7213fc4c504121154637427d8ba6176431488ba84f71d847b541d79a2a075a13cc51d0aa5005628e801484ef147423542698a3a119a005c5310015096e295800a84af14b400541418282002a09bc1370015092e2a6800a826704cc00541398272002a09fc13f001508ce2a3800a844f152c005421d88c6002a10dc4650015084e22e800a840f109c00541bf897e002a017c4b900150086010802e803f007c0df40bd8e7e02f2102c50f0de10096012852482ef1c8c27940dd81ba05da0ebc03103ad07ee25d83c483e3188c46c41e38ec609a20cdc021033506b60a281ac83ab1d8423d41cd804a0f920e5c0250b9d06e6395843c836b1cfc18a41558c1e05520d9c59d0e1906be39483ae830b0ccc0c241a9896e092a032c25700c9051e1718146830b03b417084c5030900d6022861d0069065e297800a830b061473d41958a66002a01ac1f7051a130401a829f18d1061e30b81f71d562d0439081d481cb01fc009809f0c0a0392003c00714f501460038050810b001c042417f800e086a0a4c007029105f60038f3a82f7001c2094175800e17920b7c0070bf5059e00382868093001c0244089800e02220b1c0071ac5054e0038a6e8297001c70040e5800e0392098c0071e4904b60038204821b001c48c4109800e3bf2083c0071e3103fe0038f0081ef001c6b7408f800e023a06fc007020d03660038b72814f001c1a0409f800e26b204cc007120d025e0038a2480ff001c515407b800e27e2036c0071471018600389e880b3001c4ca4057800e284a01fc007147500e620680de804f001c1b6401b881a10241d1862c8027001c50e4011800e189a007c1f303510036003890713ae2894093812304b1002616b8ddf0e15001e0bf800701fa003a003c17f04f6001c004807f0072003412e802709e2004c1c1801107a60d42007c00713122d64008400d8072004c004807f07060044003827b00361d8c0068823119625744a6856105ca2622006c03f0e5200e400987630642002403f836b0706001c00d817f0ab615940078989191e03fc006400f800e00440078751192e159c2b2855b02fe00e4009800900fe0e0c4058321172e00fc1b587ff0452025c1ca876301fa04342d68d8913ba0a243d68c9d1a8900fe01f80071d9d00fe01c8013001201fc1c1817f000e09ec4fb87510022002464b800f007e2d641a8401b801201fc3a1873d00d90046003801b0022015c0bf84d080af006c06c403f8212029a00dc01b1986016200dc01b04f6001c004807f0072009c2788ad9134e1d9466782331cd9006e007801b0072004c2ee800900fe009c005874304f6001c2788059172e00fc02b83c703e213a41b4816f0eae1a6c1908cb91342187c4d288e10b0a027c417821d01b621fc0f381310b86313a00dc02704f6001c00d405980b2018403d4059801e00e4103805f0022009c13d800900b2311c1b8407b800e065a030c00900fe017c008802700161d0c00385dd001e00fc0bf8194807f009c01c82c100ad003604c8c3c800f002401c8b97002609ec03f800d0c8e0184661838306422b9c67f833b007e1d940038a0d09be269a003c0390026018428684b7000e191c573833b091e01ec0b1827b007e1d9467f8afd0642002403f800d004e002c3a18b9706d632e44d28585013e034457c842902fa02cc58582f4813f16146f040618c8e0034003850d00721cbc68c8cff0e6617fc19d80270016003c02c865b0072004c190800900fe1d0c5cb827b0e5a1d94096836b197223844cf89a50b0a36a407b882f043a0f9c40b88a3101221fc1ae8174801b18dc003c039001201fc006814b00c201ac00386190c4a027c310400795fa001a030c0070c622bf2003cd19001a001c13f4039801201fc01c80610992017c0b3850d169201ac03084c902a6001c007803904f6002467f84370841059e030827b0992054c003800b0072346c12d8e9d10a62014004807f05a214345a48cff02ce0f2a0a9c1b9007101b6005802704b9018601c806d00c206e44f1406180720184046815300da002403f876504660dac664898f03260cb41e98f5116560d5a030c06d001200340a5817b1eae)) (q (ReplayFast.packedGroup 6 0x1a7404c8c3509a615742ac804f0006001422783c30a4619142f4814d052215b2027c09907da20cc060804e82b3009c12e802500ae05140648147886205246164145804e097409e802500ae0324097c431185a05b408ec27902f2314206ac1e101a904561e88a6a81fb165c305830d0ba5037e0a5803300d9007601280570cb600740644027804e009402b860f004a015c013865b01bd03a60fb842c81bf165c08e80c8804f009402b865b0ab6009c02980c8804f04040088027012e004c2c6800700be1ce40428fc480cf146402488411e6d014e730874b044e398a025c59d17c500de2cd83f30ba5009e0128097004e014c0098085006e232c405804b05fa037a025c0c900ae196c00c804b0202311404f833f0e91014e012807d00ad014623680fd1a15009e04b802500ae03241968193010a1554080838906d60a54013403792aa0e3c06f402780fa004a00ac36900a1004601280c900220b3402b865b05a20b3c08080191f9209740ba855b037e089c3eb8a8b04ae166c0a04011825e00540ba8011004a0b3402b82d1014e040414080a51cfe19045458df6802b05d409e801100b2064c042871b059a009402b801500c2052c29b82d11d3a0404424885315ba0e7473f8ab10f7a21a412980d50d36192c2c0807f002603443778924802b019c0644011804a015c32d801100c2009c02980c9059a00dc09e839d022a1c940a283fb028e068c0d2874f063a0d9c1bd80e9002904562cb859b0b3a3e7c18b831d0666080c1558ff280a7004403080850e2a009402b865b022a14541fc80fb0192155420780f6806f0b440804027802201840128057004e2e5a008c02500ae196c264803700da00cc029812f099201b404280ed0416027c00982cd012e0b441958101073a094c18e807f03b2181415e869d01ca0044443882311461f8c37d82190afe0bac1df4053806e13f4264806d00a603fa097c2cf003103fe2628ceb09ea035c1154053804a015c2ce825d006e132403682cd0e4a156c0df40338b2e183c03a8d55082200ca01bc65b01922f1c01280c9025e09740ba8085059a015c04b865b01fe014c12f826b04de0994330807f006e05644248ad512aa004c2ad815f837e19020acc66100fe1c5432d84cf07c202a438a84d300262554468877f05d209c201bc25d0e360b3438a8719012e0e0409683910726338472680ed063e027c18e81d903820b4c16a8d650026001c0ac88490fb2133c01b821882b32ac44458565164219141e4804881ff021438d82cd0e2a1c640128057012e11b42388477099e212456a888b0ab606fc3208013000e255461e86450702040407ec2371cc60d7a029c1590192097404287150e32026432d82d105a60b5407f86e901fa014c4658851153103fe080825d010a01fc3a481810e96232c4648e6310a220b407f822682b3032412e865b071204043a4874b1cc6156c113412f827a14dc0ba82cd0e2a1c6404b82d1059e0b4c16a810100320e740768e4d04a6035418e809f00fe004c0ec86610cbe1814072801110fe218c56e80ff9532134c01084ce8137198432f845a80a7013c44c866e80a31d3c064404b80ae009e2aa80c8804b067c029810102be132404b802704ba1ce42d5828d0cca198c2c3809900a2012c16782d305aa006407e88cb1192234442887ff17ce19dc3bf802505da0ba406080bf0336078c1dc83bb0926116c02c85c50fd62ab42b0864500f6113c22583c90136045c0098d4f164100962d580ff0992026401285370a86072c26a806d029606fc0a9820b002607d404f40258b5603fc264895909a6135c02c806d0b6e0094105832b013d03f639c809912aa315c2b38b19053a03f400986b5022e156c22d87c10b7201140608377025e056441040fd8e72315c35a8567163215a2065c4fd19d601b2025c25d025a012c1c9839107021324166809905a60b54065806d01da3934670831d013e0c7c0ec856501f9063e2d580ff0a86030401284d681fb070c07e85ab01fe157c024878307ce01040c787cb0025032e1c983910aca045c2af84f70ad2116c3e285b9153203041bb88510f3e156c097404b87260e4426485ab01fe026402c814b05aa012c2dc85650ad1012e1c983910096156c2b280cb025d012e05f832d03260e4c1c8895900e61594429804b06ee1e920cfc02704ba075c00985ab00a6057c07f80970e7219942c387ef1196067c0428954833f097404b8013000e15942b385610b0e1ce42d580ff105e21fc3f7888f0ab60e3c1c885690ac61f9c41b81eb0486067c0028405164107ae2b4883d0e72161c54d8b93000a0f243bb8b210c0607aa0ebc02704ba156c0ba80530202009c0eb8381037e00a409641d78b560a340af84c9004e097404b86650cc6075c41188cb00a2011639c80990eaa2c6414e869b0d6a045c22d80451f590a7639c85670b8a1d520ebc1bf02a621443ff812100b202fc2d580ff065a25cc2db84d4813706fc04d41538992052c090c61503ad01de02c807701a2192a029c5ab02be03fc04b802704ba1ce414680c90cca198c2c382d102ea156c2b38565053a0e243f781bf012e1ce404c8817111e04841a382a906e6014a090c1bf0686132404b8099047e09042b485b908e603041b98107023e048412b81950092089c1e084691ffa105c0a98045100d0a7612e85ab01fe) (ReplayFast.packedGroup 6 0x42415e83bd0afe1be202ac12d021a09740c580830176232c40588cd114a05d406e85ff11a21dfc428859700220024030807f00be015404f8109057a0ef437c857d018e30fc2eb405584ba020c2cb8175021a062c05d88cb1016233445280dd0bfe23443bf88cf10da01fc6aa84110062221424284a500a903762cb801100fe2f2404f8027158e00c4096801903b22c7408883068177020c12e818b012e004403f810d0ac2035403d8027013e0af406e86f70df217fc023c4ab051602ec023815502690376455877f1292040416e80ba8107097404b818b0012018403f8099021a015c04188cb119a22943d8809f02ea00c415c805880ab01640c98b1d025a0ef4379855b00aa1602041c00900c2025c086825d0316158406a807b010604041c4855b037e036e68a897f00b1020e12e80970ac201ec086818b01aa020c208861d090a00a206ac12d18ad014e730805304962992069cb2715ba20bc6df85c0819f14fc6b540c3889e012205dc60f08222e9c28840b5882234a2053c1c30391024619681090656024402c409b8ad2157c239822507d23312048c035013d020e03f807d812e015c13d809e80771b4c368803d027e065c10986491cc900be42d80a6804f165c30882b500760ab40744009810a00240178147120a01f4009807f0022025c013809f0756228c5f389410136006202ec0b501a60412006c2d3048d0026017800904a60024006832d00b233b40ba400d801200bc0068175096e141c1438bcd0855005e3a18125070d003603f800d007e002402b8013005e005c080836b027a1d0c04c817d0022025c34e8175096e33b402c81930bce141c20180e5057601740fd8135019e16a40cc809109ca0f8449c887110f6222c402893d017636ec12c4009801a004c01780170202015c09e817d0992042400c80f1007e01fc077800900f60a9c061887f0105030e080858505a20352004c0130032040416880a5070616141b58743013236dc0b38503105e002413a881f0ff6079c43f80dd01b60dfc17a8b4301861ea425440f191d605243a48859045a05d2077c09700220e0c02b80130b0a0dac1688099007e01fc34e80d5104221fc450815707720dfc1ae8c610b9503563a1882e801b00bc006802b82120cac196809f00b2308401a400d805e3084017807f0056003203cc3851b5d003600b8101001a20841b58019070638146478059013e00c40ba400d805e0034015c07902e90036017805702fa005c08082d106d62ca417981bd038a205409e8743013200641c18107068e08dc610807f001a160c0b185890b5e16c436785c90cb214e4257844108f1003640a802f002e04041b5813d0e860b4400c8383068e041c02b8c470202048c09381250cee02640088097001a08fc01585b50d4215a40e684730a7211e2041c4b7027a179c2838571010609a408d8681192613d4077803c810715c409e85e704d2141c25b85a70e4a06c40bb865907fe020a03cc4b701aa078409a875d082a387c27d4017802e12dc0ba4017805e05d42f385070ae201e473184550906046c02e8681002d028e08b85810a76028a052c0f91502008a051c47301f501e62f38e630ae2141c03c813d01ca09dc08181f307de10240a1408f85ba0352038c31f02120cac04780a4805f09746c0855b02ea03c408082331b160fbc28384e3005e179c12b811f02ba028c36f81330512169c126807081e3360412e81750ab6141c11980f10256138a078c29f1cc61d32014c7d70b461f5c01485a107320e6c0788e8d09f5002e109800b018b031409f8526806b0ccc01a412b9ab2095a017c02f09c600bc12d816f09c1043e38c8522820715c435c845518523f6207dc55d0ad103ce1c5812a81cb1a5403188ef09c605a43a7402b8e7e18d400880990c7600ac31e40c78b2e183c20885f9034601d402c84c50ffe031c07984fa818f06dc19280188103004404b825d0026001c2c68ed90eee08d431d88af0ace0a441e48080818b04e406284530281031610d85a50ca102c612a86d70ca5029e328821300c502862cb8b60812704e412b40898426096a038c69b1c69015629a825a806f04e4005402787f218a4064833f018a009c20785d70d1a043a013c0c9067e03140a7859b018e29943a4402586d601c200ec0570c46012c2ea871f0e42166c0584011812e196c0128057004e097409e801d002616340ac807f01921a7400883f9006e0064044859b00aa145407d408987f201fc009840f0bb2022404f81b70125015602c80550a9e0cfc2ab809f00f60b9c0d48381070604046ac810280ab17c40ba403787f2026c31481fd029e0cfc0c4840f006e176c3a782151ab21c84050844d0dfe0e7402a8366813705d41fc84b70a0e3b7c48e809b014e07ec24f409b8a0e303420481ac809f143c07680ff050607e437082848023009c12e8025002204f404b873f003a004c2c6815900fe198432f817500c214dc02f80990cb607a43f687f10fde21fc45088491056223c02784fd0296039426b855d0ab203fc0cc814d0182026a0a6c69d0b1a1cfc3df855f029a148c227819a829b1cfc28f8bb903a5039604b801300fe013c2c6873f0fda1fec02b83e1099613f404b801300fe1a742bb857501fe16740d980890bb2027c07286fb036e084417b404f8e7e16343f7888f0fe220ac3f688490a6e))) (q (q (ReplayFast.packedGroup 6 0x18429b875100be00343ed882110fe22842ae855902ea00dc0c8837f06ee00d41df82d102b500de03f813d010a15642ae8013008a026401b85cb008600ec24580590f0e0104105809f0386087a022c66707d2229c0374043835e07141ba8882807714dc0c980bf02d601cc13681c3009900de09e855905a2040473f82cd01321a6c4268c6103b2172c62d86f708560042006c007001204f402b800f00fe00fc01580130b0a018429b809900be2c9c56e8b29035e033c0378951099e122c22f805b07ce072c006865b00220bcc0cc836906d6040416e839d167e217c0458065046e10ac32881a10b4a0764043402b8026018429b809900be006408482cf014a00d42ae85590abe007c22d809b15c601ba00fc1af15ae009a007c0070056001c0048c2100c2017c00787b50fb62084450801f011a05d200fc07f027a018429b808500320b3c01a801f0bfe05ec0ba80d90062121403b403581820ddc403401f803201fc09e80610ab215742ee80570ea205d400f86350d9e00d4257866718c21bf414785de806b0264133819300b202d401881d903ba027a00fc0990022025c18d81ff0b96099c2af8193003e0164018809e801f04f429b805715ba2ca40678e9d12a2133c02c800f006a027c46a8101005f023c0ba400f80ae016c5948b27027a00641678027069a072c1b4836b0332162c080802f0b7617fc0bd89610e7e025c367859f015617d41d0840b001d00be32d80110d9e167c3298237034207640ed85f70c3a027a014c2d101321fbc3f68817111e212400b80cf0179009e0e28375069900961f082508017156407d40078306001c0148599004a19cc086800900be002c12e8101162e188c02580cd0ba6081c0f781cf07e207c409b8026805309740128007005e00a40808389021a0024030897f00b205d40df87e88017009400386730016001c0128673018a398c21c8207007500be00c82cf021204b402b800904ba001c01286e9021a017c0ba8567005e06fc01b80130b0a00ec080873d02fe0dac3f788171046232c1a383b9187a0a4c1308481031900ee33980c51cc6009c0ca824f04360cf201bc02503da001a017c175037e00ea014c673018a00a4005c2270426002c488820680530a9416e8e6308720d841b282070736093c01e8063043a092c01b40278076095c1258062800f09742ad825d00120184086805f000e00a4080838912fe0164035801d841605d2003c09704ba1ce401280270d0616ac086800900be04b400c8007119623243ff880b102a00a40808b97021201ac1b5830f0c660bcc17a811f01a206dc059801c8053014c0134007812e09740138025021a03542b0800700f606fc341860b0152057c05088771aca069c2cb868304b606541258227015a07c407e40278306097404b81630012009c003802900da06fc01780cb029500be086800900be00ba014c25d004e001c009805702c6025c0128009028a0184086805f02ea13ac0df802f05fa00a43f4805880531ce404c8029105e1fb43da887110921fec60382168053159c2b2832d03261ce41698043072225541518295119611041bb88510052096a021c2d305aa158c02487af07ce038c06987b50c9500be12e8739003222a406a40298a6a092c11384cf09a6018c12f80b6804f00240308025004e01b40df8152804f05d40df805702c6025c004806104ba0094086805f004e00a408083891d860612013c25d0e7204b400c8109059e20bc3f68821119221243fd88e70d620112012c25d004e00942ad8052804b0094013810d0012017c10780f6804f05d401380570026011c004807f004a097402f855b037e00bc080803b0086092c04940439cc6297c012403b844e0222017c5850e7a0b141688caa804f0094013860f052d009e01788cb189200942cf800900c209740ba855b037e01dc06b842f004e09742ad8175037e01f401788d10efe232440a88cb0ffe015c2ee800900c2009431a810d00be019c021837f02020154168836b061e08a447382f3068e02e40b8402f804a167c023825d021a156c03e87550e7a009c080802f007501f612e855b004a0e240218100808f0024030802504ba043402f804680cf024400940278e761cf4013810080ab036c080404780fe1a9400981750ab61d4c021810101ee25fc0c34043841a00be12582271cc6297a013c0f5005e092c106402584ba0434004807f00c200440c580270026010c0ba80551196233442887ff114a178c04f8067041601640128e9d008d019e01380130022043412e818b012e010c02a8739119219dc45788cb0012017c2c6801905b61ce42ad85650ace014c0808b97047e2c6c0334055830630f4023c0530201010e04b80270026097439c818b00220024030807f0132043402f8057007e12540ba84eb0086232c46488cd119e193c5f38677114a24e45d48c1b14b622bc49e86f70442080407388350fce20f423985b91bae092406083771a6d010e004810d04ba009c0ba84eb00fe018404b818b00ae004c008803f092a1ce404c80d503aa159c2af878304f601f4021820b00b2052c0c982b9065a02fc447810b194e0202013c25d0316004403f810d010602ec46588cd101622940ba80dd0bfe0154013809f057a011c37c405582ea02ec468877f119a229412e818b0022002403f810d025a01540a58031013e) (ReplayFast.packedGroup 6 0x2fc02c8175001702340274005827a1cfc195832d013e01641aa80130b1a1a740144003800e04f404b873f0022002403080010a6e04c417e807f001a1d4402f8343000a002c410855d0ab2005400182bb0772046414c8239003e04f404b873f0022005c010c7d10c79007e38d863d111e22544288b0504e500561ce82dd027a0cac196809f00b239342ab807a8007000c004805f000e04f4030807f00020d0c006800b114215742ac80050042009404b80110132165439f80150fda06746f540038012017c003813d00c201fc0008343001a002c450855d0a6e15642d58005004200941ce82dd012e1cfc04c801f000602e44a888071092214c038888b100a163434e805105f1007e04b802d0b26007a012c71b05aa0b4c00f4021827a025c39f80110a6e064406780c11092214c0ba888b0f4a023428f893d0025007e04b80110a6e0264018400b80be01840028097027a2b7474e805900160aec010855d05a604f429b8559003d0086594813d00be25b404f835503d2004a00fc13d15ba134c4a88677012e1cfc008871b05de1e9c11c8e7f00921a6c227863a801704f429b8add019e19dc416839d05ba0d0c04b8011013200842ae8595027a1cfc0058237047a0d9c15084bc800b04f404b853701320da41bb8375167e217c08f82370aba001400f400b8e7e002a00fc13d012e004404c8015002f16340178012802b1cfc3e7888d001718f417d8642800b0b5416982ed04b2134c64f810e800301fc003813d0012018400c8109059e14dc3b2800b000204041b58383100e001441d880910421c2c0ab80790ab2158c3d785571b1100060058007027a00240308019059e042429b807f0eca000440380bf017200144048821002a0aec1224015800e04f400480610a6e15642ae82cf006a02640ba84eb001e007c0098473004611b42b18e630f5e00fc07081e7060900160048061001a017c56e8b29099e00941a640018016042400c807f002e2024410886911421d94003813d0012018429b85590aba0dd4167803501320054000800502ea13ac0078037002612bc200858107662c9200ac765000e04f400480610a6e15642ae800d0cf200541ba8369059e00d404c85ab007e25444298805037206dc01d8d47019a11b425785ff04f216040b083b708721bec0158094807f001c09e85590aba003433c82cf02ea003c13f8013045e008c1e08048802f0034003800b0cf2005409e800900c214dc02f8add099e0f8400685990cf2174c003813d001218a413e82b109b611fc22a817304f1002e003813d0012018400c82cf021214dc01a807f0eca026402f8097001604041b58383100e20ec05c8017101220840ab80790ab2158c3d7855701c218ca00bc36b0e7e2b7440a8017068e08ec120823f0ab21732005c007027a00240308019021201fc006805f0686002a01bc0010eca0b3c23982670f5a03cc2b4819301c2079417f403184b200b401884af07c61e6c42887cc80631cfc23984990ad21f1435181290c761144291402d812e00443b280990b1e012424582b70d4612bc37c402195ba134c2678951105a1cfc01b879b0041002e04b82cf0a6e00d404c85ab0016201c05f80b9005a16342c985950026164401888090aba156414d801e80630b3c04c8add165200dc267834d12da0f840db8e23013d00b61678537012e002c40380b90e7e00443b280990f9e1fbc38e8031111a208c402855d0ab20d34473826303760e2c061840680171cfc1678537006a1d9404c83750062164c2ca817509d600dc3da8809104221a42ae8559001600b44a8884910a620a440281b9007612bc22485810a460ecc04e8302807711cc24980f30ad21f4c18081df038d00de39f8add105a2544269858f04b21f0c6a640318e7e0b3c29b803501321fbc3f8871d076a218c57488110aba15644a884d302ea13ac00f87c108e611246a6402d8b22007a015c69b1485007e3d6856901c208c2007c00d000e1b3c6aa400b83260174016859100150036003813d00120214006814b00da003c5ab825302f2025c00c8101003e009e00e88210af22e3a00fc1210e3e106a007c06109fe1414036814b09fa021402b805f00fe003c01f80270fb6007c10580ed013e0cac0e182bd0432076400d84f8803f004c2c2813d0a6e006408482cf003e06440608377193a1fec40187ed0a421e8200fc01f059e0294404813d013215742ac8537013616d42b4855f0ac621e43278473044a1ebc57483e90f9a135c22280b91b12088a013c01300c201b40a5809900be2c9c013820b014e027a013c01300c2026400c8109027a017c1678b29193a029459381af004e156404d40278aba04f2007c07f0a0a015c04c808d012200c42088019013e05ec16781c3057a003c3ed88211142086410f8b8d03b2077c02088d70f0600442af84ad17a9003e0e18b2715ba2ca42de818f12da0bdc0dc845b09960742006c08500ae00240308007027a017c007800d0dd22d5c0a280970056202443480370212009a01bc00704a60032013c73f002614dc2c2809900320b3c01187cf0e3a00d461a888d100a0fa40da80270226028a015c007001a2d5c04b800f027a0024129801d8026006416781e8801b015c0078007027a002403f802b001a0cac196809f003a0162006c009000e04f402b8085001e01fc01f802b05fa)) (q (ReplayFast.packedGroup 3 0x9c036814b09fa165c06f8411015e01a403a8d550ba21c8c5a286d9094d000e0008009000e01b40a5810909fa003409e83430006001433c85990162081407f820904fe115401e837906f63dbc07581510ef6059409d84f8800b004c00c82cf00c2026402f8011012e1cfc00e858d0d3a20243f687cf0042008c3fd888d193a24f4002837504c60d32002c4490542116c1c687e51bae0c02001c00700020024036814b09fa00342cb841100d200cc3078d550bf21c8c53286d917a20dec18c4001801a001c09e8009025e001c0008437000e000c080836b05a2025c008813d00120184000853700fe003402f8005100e) (q (ReplayFast.packedGroup 2 0x52c036808d01da082c00586790b320012005c0010012052c03680030016001a002c4f90812006c2068df90356068c26e8d4708fa09a2001c001001a001c09e800900fe0064098814b00da000c080836b000a19e42cc800f002632e404f8629019a012c2e98ea1098a04541fb803904d1001600c813d012e) (ReplayFast.packedGroup 1 0xc9001a001c0008c2d086205b409e80090239000600084fd001a001c09e80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h41 h47 h48 h59 h60 h62 h90 h100 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z4134,Z945,Z945⟩,Z1760,Z2648⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3787,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),(R u70 Z1941 70),Z2788⟩,⟨⟨Z537,Z3930,Z537,Z537⟩,(R Z1344 u59 59),Z2227,Z2888⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,(R u48 Z2461 48),Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3615,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z979,Z4157,Z979,Z979⟩,(R u100 Z1830 100),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z396 65),Z3827,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u71 Z1994 71),Z2809⟩,⟨⟨Z586,Z3950,Z586,Z586⟩,(R u32 (R u26 Z1376 26) 32),(R u47 Z2292 47),(R u121 Z2943 121)⟩,⟨⟨Z814,Z4038,Z814,Z814⟩,Z1576,(R u121 Z2528 121),Z3388⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3670,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1022,Z1852,Z2724⟩,⟨⟨(R u26 Z440 26),Z3868,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1196,(R u121 Z2104 121),Z2835⟩,⟨⟨Z625,(R Z3974 u60 60),Z625,Z625⟩,(R (R Z1427 u90 90) u96 96),(R u48 Z2340 48),(R u57 Z3123 57)⟩,⟨⟨Z858,Z4073,Z858,Z858⟩,Z1640,Z2566,Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),Z1890,Z2757⟩,⟨⟨Z496,Z3905,Z496,Z496⟩,(R u121 Z1258 121),(R Z2164 u122 122),Z2855⟩,⟨⟨(R u70 Z668 70),Z3996,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R u48 (R u47 Z2388 47) 48),(R u32 Z3273 32)⟩,⟨⟨Z905,Z4116,Z905,Z905⟩,Z1693,(R Z2615 u59 59),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,(R Z4138 u62 62),Z951,Z951⟩,(R u100 Z1774 100),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3799,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),(R u70 Z1949 70),Z2793⟩,⟨⟨Z552,(R Z3934 u60 60),Z552,Z552⟩,Z1349,Z2252,Z2908⟩,⟨⟨(R u71 Z729 71),Z4022,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),(R u57 Z2496 57),Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z994,Z4161,Z994,Z994⟩,(R u100 Z1835 100),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z408 65),Z3831,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1153 71),(R Z2005 u111 111),Z2813⟩,⟨⟨(R Z601 u5 5),Z3958,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1381 32),Z2311,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨(R u65 Z828 65),Z4043,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1582 u96 96),Z2537,Z3413⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3707,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1034,Z1860,Z2729⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,(R Z1214 u96 96),Z2117,Z2839⟩,⟨⟨Z633,Z3978,Z633,Z633⟩,Z1451,Z2362,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z872,Z4079,Z872,Z872⟩,(R u1 Z1653 1),Z2573,Z3454⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3759,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1071 6),(R Z1901 u69 69),Z2766⟩,⟨⟨Z506,Z3911,Z506,Z506⟩,(R u26 Z1272 26),(R Z2169 u122 122),Z2859⟩,⟨⟨(R u70 Z676 70),Z4002,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R u47 Z2394 47),Z3318⟩,⟨⟨Z916,(R Z4120 u60 60),Z916,Z916⟩,Z1710,(R Z2620 u59 59),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z4149,Z956,Z956⟩,(R u100 Z1780 100),Z2677⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3806,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),Z1958,Z2800⟩,⟨⟨Z567,Z3938,Z567,Z567⟩,Z1356,Z2259,(R u57 Z2915 57)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4027,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1543 32),(R u57 Z2503 57),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,(R (R Z4165 u60 60) u62 62),Z1001,Z1001⟩,(R u100 Z1841 100),(R u100 Z2693 100)⟩,⟨⟨Z417,Z3837,Z417,Z417⟩,Z1163,(R Z2034 u36 36),Z2819⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,(R u32 Z1392 32),(R Z2327 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z835 65),Z4047,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1589 32),Z2551,Z3427⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3713,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,(R Z1874 u5 5),(R Z2747 u125 125)⟩,⟨⟨Z474,Z3886,Z474,Z474⟩,(R u57 (R u26 Z1223 26) 57),(R Z2139 u41 41),Z2844⟩,⟨⟨(R u6 Z644 6),Z3982,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,Z2374,Z3211⟩,⟨⟨(R Z892 u90 90),Z4084,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1675 65),Z2586,Z3491⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3775,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2780⟩,⟨⟨Z516,Z3919,Z516,Z516⟩,(R u26 Z1290 26),Z2200,Z2875⟩,⟨⟨(R u7 Z688 7),Z4007,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1486 26),(R u48 (R u47 Z2438 47) 48),Z3323⟩,⟨⟨Z928,Z4125,Z928,Z928⟩,(R u100 Z1722 100),Z2632,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z4153,Z973,Z973⟩,Z1798,(R u100 Z2681 100)⟩,⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u47 (R u7 Z1976 7) 47),Z2805⟩,⟨⟨Z577,Z3944,Z577,Z577⟩,(R Z1372 u123 123),(R u100 Z2269 100),(R u57 Z2925 57)⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,Z1571,(R u121 Z2519 121),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1008,(R u100 Z1848 100),Z2713⟩,⟨⟨(R u26 Z431 26),Z3854,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u32 Z1174 32),(R u121 Z2096 121),Z2824⟩,⟨⟨Z616,Z3970,Z616,Z616⟩,Z1421,(R u48 Z2331 48),(R u57 Z3116 57)⟩,⟨⟨(R u26 Z847 26),Z4068,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1609 32),Z2562,Z3436⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3721,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1051 u69 69),Z1883,(R Z2752 u125 125)⟩,⟨⟨Z484,Z3901,Z484,Z484⟩,(R u57 Z1231 57),Z2147,Z2849⟩,⟨⟨Z656,Z3988,Z656,Z656⟩,Z1466,(R u48 (R u47 Z2384 47) 48),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z898,(R Z4088 u62 62),Z898,Z898⟩,(R u65 Z1682 65),(R Z2592 u122 122),Z3508⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3782,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z1926,Z2784⟩,⟨⟨Z524,Z3925,Z524,Z524⟩,(R u26 Z1294 26),(R (R Z2221 u111 111) u123 123),Z2883⟩,⟨⟨(R u7 Z703 7),(R Z4011 u62 62),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,(R u48 (R u47 Z2442 47) 48),Z3333⟩,⟨⟨Z935,(R Z4129 u60 60),Z935,Z935⟩,(R u100 Z1733 100),(R Z2644 u123 123),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4135,Z947,Z947⟩,Z1763,Z2651⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2790⟩,⟨⟨Z545,Z3931,Z545,Z545⟩,(R Z1345 u59 59),(R u48 Z2230 48),Z2889⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1535 32),Z2488,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3616,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z980,Z4158,Z980,Z980⟩,(R u100 Z1832 100),Z2686⟩,⟨⟨(R u65 Z399 65),Z3828,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u71 Z1997 71),Z2810⟩,⟨⟨Z590,Z3951,Z590,Z590⟩,(R u26 Z1377 26),(R Z2301 u41 41),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z821 65),Z4039,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,(R u121 Z2529 121),Z3390⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3672,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1025 u5 5),Z1853,Z2725⟩,⟨⟨Z443,Z3875,Z443,Z443⟩,Z1202,(R u121 Z2106 121),Z2836⟩,⟨⟨(R Z627 u69 69),(R Z3975 u62 62),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,(R u48 Z2342 48),(R u57 Z3124 57)⟩,⟨⟨(R u26 Z860 26),(R Z4074 u60 60),(R u26 Z860 26),(R u26 Z860 26)⟩,(R u1 Z1644 1),Z2567,Z3445⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3737,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1892,Z2759⟩,⟨⟨Z500,Z3906,Z500,Z500⟩,(R u121 Z1260 121),(R Z2166 u122 122),Z2856⟩,⟨⟨(R u70 Z670 70),Z3997,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),(R u48 (R u47 Z2389 47) 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z907,Z4117,Z907,Z907⟩,Z1698,(R Z2616 u59 59),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z4139,Z952,Z952⟩,(R u100 Z1775 100),Z2674⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3801,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R u70 Z1950 70),Z2794⟩,⟨⟨Z553,(R Z3935 u62 62),Z553,Z553⟩,Z1350,Z2253,(R Z2909 u128 128)⟩,⟨⟨(R Z735 u111 111),Z4023,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u32 Z1539 32),(R u57 Z2497 57),Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3623,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,(R Z4162 u60 60),Z998,Z998⟩,(R u100 Z1836 100),(R u100 Z2690 100)⟩,⟨⟨(R u65 Z409 65),Z3832,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1155 71),Z2011,Z2815⟩,⟨⟨(R Z602 u5 5),Z3959,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1386 26) 32),(R (R Z2323 u111 111) u125 125),(R u57 (R u26 Z2956 26) 57)⟩,⟨⟨(R u65 Z830 65),Z4044,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1583 u96 96),Z2541,Z3415⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3708,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1035,Z1864,Z2738⟩,⟨⟨(R Z468 u90 90),Z3883,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1215 u96 96),Z2132,Z2840⟩,⟨⟨(R u6 Z635 6),Z3979,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1454,Z2363,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,(R Z1661 u41 41),Z2579,Z3456⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3760,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1073 6),(R Z1902 u69 69),(R Z2777 u62 62)⟩,⟨⟨Z507,Z3912,Z507,Z507⟩,(R u26 Z1274 26),Z2170,Z2862⟩,⟨⟨(R u70 Z677 70),Z4003,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R u26 Z1482 26) 32),(R u47 Z2395 47),Z3319⟩,⟨⟨Z919,(R Z4121 u62 62),Z919,Z919⟩,(R Z1715 u36 36),Z2623,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R Z4150 u60 60),Z964,Z964⟩,Z1784,Z2678⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3808,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1126 7),(R u7 Z1965 7),Z2801⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,Z1365,(R u100 Z2263 100),(R u57 Z2916 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4028,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1544 32),(R u57 Z2505 57),Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,(R Z4166 u60 60),Z1002,Z1002⟩,(R u100 Z1843 100),Z2695⟩,⟨⟨Z421,Z3839,Z421,Z421⟩,(R u32 Z1168 32),(R u100 Z2043 100),Z2820⟩,⟨⟨Z610,Z3965,Z610,Z610⟩,Z1409,(R (R Z2328 u111 111) u125 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z837 65),Z4063,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1590 32),Z2553,Z3432⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3715,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,(R Z1876 u5 5),(R Z2748 u125 125)⟩,⟨⟨Z477,Z3897,Z477,Z477⟩,(R u57 (R u26 Z1225 26) 57),(R Z2140 u41 41),Z2845⟩,⟨⟨(R u6 Z648 6),Z3985,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,(R Z2377 u112 112),(R u47 Z3231 47)⟩,⟨⟨(R Z895 u90 90),Z4085,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u65 Z1676 65),(R Z2588 u122 122),Z3495⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3776,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1079,(R u6 Z1918 6),Z2781⟩,⟨⟨Z519,Z3920,Z519,Z519⟩,(R u26 Z1291 26),(R (R Z2217 u111 111) u123 123),Z2878⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4008,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R u26 Z1487 26),(R u48 (R u47 Z2439 47) 48),Z3327⟩,⟨⟨Z929,Z4126,Z929,Z929⟩,Z1727,Z2639,Z3540⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3611,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z975,Z4154,Z975,Z975⟩,(R u100 Z1827 100),Z2682⟩,⟨⟨(R u1 Z376 1),Z3823,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1132,(R u47 (R u7 Z1978 7) 47),Z2806⟩,⟨⟨Z578,Z3945,Z578,Z578⟩,(R Z1373 u123 123),(R Z2272 u112 112),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z795 1),Z4033,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,(R u121 Z2522 121),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1013,(R u100 Z1849 100),Z2721⟩,⟨⟨(R u26 Z433 26),Z3861,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u32 Z1178 32),(R u121 Z2098 121),Z2832⟩,⟨⟨Z618,Z3971,Z618,Z618⟩,(R (R Z1422 u90 90) u96 96),(R u48 Z2333 48),(R u57 Z3117 57)⟩,⟨⟨(R u26 Z850 26),Z4070,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u32 Z1610 32),Z2563,Z3437⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3722,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1053 u69 69),Z1884,Z2753⟩,⟨⟨Z490,Z3902,Z490,Z490⟩,(R u57 Z1232 57),Z2148,Z2850⟩,⟨⟨(R u70 Z661 70),Z3993,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R u48 (R u47 Z2385 47) 48),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z900,Z4089,Z900,Z900⟩,(R u65 Z1684 65),(R Z2593 u122 122),Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3783,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),(R u70 Z1935 70),Z2785⟩,⟨⟨Z526,Z3926,Z526,Z526⟩,(R u26 Z1295 26),(R (R Z2222 u111 111) u123 123),Z2884⟩,⟨⟨(R u47 (R u7 Z704 7) 47),(R Z4012 u62 62),(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1517,(R u48 (R u47 Z2444 47) 48),Z3335⟩,⟨⟨Z937,(R Z4130 u62 62),Z937,Z937⟩,Z1736,(R Z2645 u123 123),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z949,Z4136,Z949,Z949⟩,(R Z1768 u36 36),Z2654⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3791,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,(R u70 Z1946 70),Z2791⟩,⟨⟨Z550,Z3932,Z550,Z550⟩,(R Z1346 u59 59),(R u48 Z2236 48),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),(R u57 Z2490 57),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3617,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,(R Z4159 u60 60),Z986,Z986⟩,(R u100 Z1833 100),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z402 65),Z3829,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R u71 Z2000 71),Z2811⟩,⟨⟨Z596,Z3952,Z596,Z596⟩,(R u26 Z1378 26),Z2307,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4041,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,(R u121 Z2531 121),Z3403⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3674,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1027 u5 5),Z1857,Z2726⟩,⟨⟨Z451,Z3880,Z451,Z451⟩,(R Z1210 u96 96),(R u121 Z2107 121),Z2837⟩,⟨⟨(R Z628 u69 69),(R Z3976 u62 62),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1449,Z2360,(R Z3129 u62 62)⟩,⟨⟨(R u26 Z863 26),(R Z4075 u62 62),(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1647 1),Z2568,Z3446⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3739,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1067 6),Z1895,Z2760⟩,⟨⟨Z503,Z3909,Z503,Z503⟩,(R u121 Z1261 121),(R Z2167 u122 122),Z2857⟩,⟨⟨(R u70 Z673 70),Z3998,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R u48 (R u47 Z2390 47) 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z909,Z4118,Z909,Z909⟩,Z1699,(R Z2618 u59 59),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4147,Z954,Z954⟩,(R u100 Z1777 100),Z2675⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3803,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),(R u70 Z1951 70),Z2796⟩,⟨⟨Z556,(R Z3936 u62 62),Z556,Z556⟩,Z1353,(R u100 Z2257 100),(R Z2910 u128 128)⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,(R u32 Z1540 32),(R u57 Z2499 57),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3625,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z999,(R Z4163 u62 62),Z999,Z999⟩,(R u100 Z1837 100),Z2691⟩,⟨⟨(R u65 Z411 65),Z3833,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1156 71),(R u48 Z2019 48),Z2817⟩,⟨⟨(R Z604 u5 5),Z3960,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2325 u111 111) u125 125),Z3098⟩,⟨⟨(R u65 Z832 65),(R Z4045 u60 60),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1584 u96 96),Z2547,Z3424⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3710,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1037,Z1866,Z2739⟩,⟨⟨(R Z472 u90 90),Z3884,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1216,Z2135,Z2841⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1455,Z2365,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z878,Z4081,Z878,Z878⟩,(R u65 Z1670 65),Z2580,Z3458⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3762,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1074 6),Z1905,(R Z2778 u62 62)⟩,⟨⟨Z510,Z3917,Z510,Z510⟩,(R u26 Z1275 26),(R u47 Z2188 47),Z2863⟩,⟨⟨(R u70 Z679 70),Z4004,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),(R u48 (R u47 Z2436 47) 48),Z3320⟩,⟨⟨Z925,Z4122,Z925,Z925⟩,(R Z1716 u36 36),Z2626,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R Z4151 u62 62),Z967,Z967⟩,Z1786,(R u100 Z2679 100)⟩,⟨⟨Z368,Z3809,Z368,Z368⟩,(R u7 Z1127 7),(R u47 (R u7 Z1967 7) 47),Z2802⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,(R Z1370 u123 123),(R u100 Z2264 100),(R u57 Z2918 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4029 u60 60),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1547,(R u57 Z2506 57),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,(R Z4167 u62 62),Z1003,Z1003⟩,(R u100 Z1846 100),Z2700⟩,⟨⟨(R u26 Z424 26),Z3840,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1170,(R Z2061 u112 112),Z2821⟩,⟨⟨Z612,Z3967,Z612,Z612⟩,Z1410,Z2329,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z840,Z4066,Z840,Z840⟩,(R u32 Z1592 32),Z2557,Z3433⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3716,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,Z1880,(R Z2750 u125 125)⟩,⟨⟨Z478,Z3898,Z478,Z478⟩,(R u57 (R u26 Z1226 26) 57),(R Z2141 u41 41),Z2846⟩,⟨⟨(R u6 Z650 6),Z3986,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R Z2381 u112 112),(R Z3233 u59 59)⟩,⟨⟨(R Z896 u90 90),Z4086,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1679 65),(R Z2589 u122 122),Z3496⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3778,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),(R u6 Z1920 6),Z2782⟩,⟨⟨Z521,Z3921,Z521,Z521⟩,(R u26 Z1292 26),(R (R Z2219 u111 111) u123 123),Z2880⟩,⟨⟨(R u7 Z697 7),(R Z4009 u60 60),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 (R u26 Z1492 26) 32),(R u48 (R u47 Z2440 47) 48),Z3328⟩,⟨⟨Z931,Z4127,Z931,Z931⟩,(R u100 Z1730 100),(R Z2641 u123 123),Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z976,(R Z4155 u60 60),Z976,Z976⟩,(R u100 Z1828 100),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z379 1),Z3825,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u71 Z1988 71),Z2807⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,(R Z1374 u123 123),Z2276,(R (R u57 (R Z2929 u41 41) 57) u59 59)⟩,⟨⟨(R u1 Z798 1),Z4034,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1573,(R u121 Z2523 121),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,(R u100 Z1850 100),Z2722⟩,⟨⟨Z434,Z3866,Z434,Z434⟩,(R u32 Z1181 32),(R u121 Z2100 121),Z2833⟩,⟨⟨Z619,Z3972,Z619,Z619⟩,(R (R Z1423 u90 90) u96 96),Z2334,(R u57 Z3118 57)⟩,⟨⟨(R u26 Z854 26),Z4071,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u32 Z1612 32),Z2564,Z3439⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1054 u69 69),Z1886,Z2754⟩,⟨⟨Z493,Z3903,Z493,Z493⟩,(R u121 Z1255 121),Z2156,Z2853⟩,⟨⟨(R u70 Z664 70),Z3994,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R u48 (R u47 Z2386 47) 48),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z902,Z4113,Z902,Z902⟩,(R u65 Z1685 65),Z2594,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3784,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z2786⟩,⟨⟨Z527,Z3927,Z527,Z527⟩,Z1322,Z2223,Z2885⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z4013,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,(R (R Z1528 u90 90) u96 96),(R u48 Z2450 48),Z3337⟩,⟨⟨Z939,Z4131,Z939,Z939⟩,Z1744,(R Z2646 u123 123),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,(R Z4137 u60 60),Z950,Z950⟩,(R u100 Z1773 100),Z2660⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3792,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,(R u70 Z1947 70),Z2792⟩,⟨⟨Z551,(R Z3933 u60 60),Z551,Z551⟩,(R Z1347 u59 59),(R u100 Z2251 100),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),(R u57 Z2493 57),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3619,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,(R Z4160 u62 62),Z988,Z988⟩,(R u100 Z1834 100),Z2688⟩,⟨⟨(R u65 Z405 65),Z3830,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2812⟩,⟨⟨Z599,Z3957,Z599,Z599⟩,(R u32 Z1380 32),Z2309,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z826 65),Z4042,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1581 u96 96),(R u121 Z2532 121),Z3405⟩⟩,⟨⟨⟨Z188,Z3690,Z188,Z188⟩,Z1032,Z1858,Z2727⟩,⟨⟨Z454,Z3881,Z454,Z454⟩,(R Z1213 u96 96),(R u121 Z2109 121),Z2838⟩,⟨⟨(R Z631 u69 69),Z3977,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1450,Z2361,Z3204⟩,⟨⟨Z868,Z4076,Z868,Z868⟩,(R u1 Z1650 1),Z2570,Z3452⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1069 6),(R Z1900 u69 69),Z2765⟩,⟨⟨Z504,Z3910,Z504,Z504⟩,(R Z1263 u90 90),(R Z2168 u122 122),Z2858⟩,⟨⟨(R u70 Z674 70),Z4001,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),(R u48 (R u47 Z2392 47) 48),Z3317⟩,⟨⟨Z913,Z4119,Z913,Z913⟩,Z1701,(R Z2619 u59 59),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z955,Z4148,Z955,Z955⟩,(R u100 Z1778 100),(R u100 Z2676 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3805,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),Z1952,Z2797⟩,⟨⟨Z561,Z3937,Z561,Z561⟩,Z1354,(R u100 Z2258 100),(R Z2911 u128 128)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4026,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1541 32),(R u57 Z2502 57),Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3629,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4164,Z1000,Z1000⟩,(R u100 Z1839 100),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z412 65),Z3835,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1158,(R u48 Z2025 48),Z2818⟩,⟨⟨(R Z606 u5 5),Z3961,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u26 Z1389 26),(R (R Z2326 u111 111) u125 125),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z834 65),(R Z4046 u62 62),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1585 u96 96),Z2548,Z3425⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3712,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1039,Z1869,Z2745⟩,⟨⟨(R Z473 u90 90),Z3885,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u57 (R u26 Z1220 26) 57),(R Z2138 u41 41),Z2843⟩,⟨⟨(R u6 Z641 6),Z3981,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1456,Z2372,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z884,Z4083,Z884,Z884⟩,(R u65 Z1673 65),Z2583,Z3479⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3763,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1076 6),(R u6 Z1912 6),(R Z2779 u62 62)⟩,⟨⟨Z513,Z3918,Z513,Z513⟩,(R u26 Z1277 26),(R (R Z2194 u41 41) u59 59),Z2871⟩,⟨⟨Z686,Z4006,Z686,Z686⟩,(R u32 Z1484 32),(R u48 (R u47 Z2437 47) 48),Z3321⟩,⟨⟨Z926,Z4123,Z926,Z926⟩,(R u100 Z1721 100),Z2627,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z4152,Z970,Z970⟩,Z1789,Z2680⟩,⟨⟨(R u1 Z370 1),Z3816,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u47 (R u7 Z1973 7) 47),Z2803⟩,⟨⟨Z575,Z3943,Z575,Z575⟩,(R Z1371 u123 123),Z2265,(R u57 Z2923 57)⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4030 u62 62),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1560,(R u121 Z2516 121),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R u100 Z1847 100),Z2709⟩,⟨⟨Z425,Z3841,Z425,Z425⟩,(R u32 Z1172 32),(R u121 Z2093 121),Z2823⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,Z1411,(R u48 Z2330 48),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z845,Z4067,Z845,Z845⟩,(R u32 Z1601 32),Z2560,Z3434⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3719,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,Z1881,(R Z2751 u125 125)⟩,⟨⟨Z481,Z3900,Z481,Z481⟩,(R u57 Z1229 57),(R Z2142 u41 41),Z2847⟩,⟨⟨(R u6 Z653 6),Z3987,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,(R u48 (R u47 Z2383 47) 48),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z897 u90 90),(R Z4087 u60 60),(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1681 65),(R Z2591 u122 122),Z3501⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3780,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),(R u6 Z1924 6),Z2783⟩,⟨⟨Z522,Z3922,Z522,Z522⟩,(R u26 Z1293 26),(R Z2220 u123 123),Z2881⟩,⟨⟨(R u47 (R u7 Z701 7) 47),(R Z4010 u60 60),(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R u32 (R u26 Z1493 26) 32),(R u48 (R u47 Z2441 47) 48),Z3331⟩,⟨⟨Z933,Z4128,Z933,Z933⟩,(R u100 Z1731 100),(R Z2642 u123 123),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3614,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,(R Z4156 u62 62),Z977,Z977⟩,(R u100 Z1829 100),Z2684⟩,⟨⟨(R Z391 u41 41),Z3826,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1144 71),(R u71 Z1991 71),Z2808⟩,⟨⟨Z580,Z3949,Z580,Z580⟩,Z1375,(R u47 Z2291 47),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z804 1),Z4037,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,(R u121 Z2525 121),Z3386⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,Z1019,(R u100 Z1851 100),Z2723⟩,⟨⟨(R u26 Z437 26),Z3867,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1186,(R u121 Z2102 121),Z2834⟩,⟨⟨Z622,(R Z3973 u60 60),Z622,Z622⟩,(R (R Z1424 u90 90) u96 96),Z2336,(R u57 Z3122 57)⟩,⟨⟨(R u26 Z856 26),Z4072,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u32 Z1613 32),Z2565,Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,Z1889,Z2756⟩,⟨⟨Z495,Z3904,Z495,Z495⟩,(R u121 Z1257 121),Z2161,Z2854⟩,⟨⟨(R u70 Z667 70),Z3995,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R u48 (R u47 Z2387 47) 48),(R u48 Z3272 48)⟩,⟨⟨Z903,Z4114,Z903,Z903⟩,Z1687,Z2604,Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3786,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u70 Z1940 70),Z2787⟩,⟨⟨Z528,Z3928,Z528,Z528⟩,Z1343,(R u48 Z2224 48),Z2886⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1533 u90 90) u96 96),(R u48 Z2453 48),Z3339⟩,⟨⟨Z942,Z4133,Z942,Z942⟩,Z1746,Z2647,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
