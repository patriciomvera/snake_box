import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (lf 97318121808009) (lf 141300197744825) (lf 123710025162911)) (node (node (lf 10256777044239291965458) (lf 98966247473176) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 62126769446957) (lf 3837319124235667931144) (lf 62129454243941)) (node (node (lf 4093911069) (lf 131953878499386) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 53331750412365) (lf 16980484269)) (node (node (lf 3422871587) (lf 139654889193596) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 1117015867454455960) (lf 16980484317))) (node (node (node (lf 630813) (lf 3162411) (lf 630813) (lf 630813)) (lf 11611234467) (lf 4765294659) (lf 53332690051105)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 1080969475564880044) (lf 8560262138234951729288) (lf 66528037642313)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 132506252353741) (lf 1892527)) (node (lf 125905424130211) (lf 1564735) (lf 999920078253801626) (lf 141304359002305))) (node (node (node (lf 1543675923) (lf 3277119) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 125907840344261) (lf 9445746397716005191888)) (node (node (lf 101715094446217) (lf 105565196386356) (lf 101715094446217) (lf 101715094446217)) (lf 270246767524872212) (lf 5436448837) (lf 128108474212521)) (node (node (lf 12819095707) (lf 2080894) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 423386749323591702) (lf 16174948529)) (node (lf 56628003266595) (lf 96111964126363120197550110) (lf 139103053766861) (lf 9482770506747171700928))) (node (node (node (lf 86321931657363) (lf 3293521) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 118211393167559) (lf 486445941139210276)) (node (node (lf 102815008792731) (lf 117659958689846) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 10625756967207516225564) (lf 136354475212896) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723839311931) (lf 66526963769417) (lf 1876149)) (node (lf 1035927981531652258) (lf 140200551866527) (lf 69825498701903) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3195163) (lf 1597603) (lf 1597603)) (lf 128105521160329) (lf 141300197728441) (lf 140202699612375)) (node (node (lf 100615985504407) (lf 109961363914776) (lf 100615985504407) (lf 100615985504407)) (lf 11216124835161333678124) (lf 119311039013063) (lf 66528037642343)) (node (node (lf 6241624093) (lf 109964048269376) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 62127843418185) (lf 139104396091565)) (node (lf 93469629776035) (lf 139100906021037) (lf 51133398278219) (lf 2089087))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (lf 12550791339) (lf 13356277955) (lf 436900847076114464)) (node (node (lf 3246879172297385738248) (lf 1376296) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3557187619) (lf 1486237360290627659) (lf 136904835916005)) (node (node (lf 6375612447) (lf 131954818023496) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 1080987069898670284) (lf 17114652847)) (node (lf 99517413531813) (lf 69823350956091) (lf 1810525) (lf 141304358904033))) (node (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 56629748359235) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 119858847760436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 7315497029) (lf 136904835670185)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 122060287959238) (lf 141303419314353)) (node (lf 10847144907794660253730) (lf 106115691405487) (lf 1135030266232520908) (lf 3162371))) (node (node (node (lf 98966516703378) (lf 3342685) (lf 98966516703378) (lf 98966516703378)) (lf 11745452199) (lf 127007486173379) (lf 15638241445)) (node (node (lf 120407194820755) (lf 126456051843126) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 6375989319) (lf 68727060930605)) (node (node (lf 106113677893785) (lf 131956697071716) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 123709622509769) (lf 17249018073)) (node (lf 26940786663433) (lf 9371810785588751483038) (lf 52232909938719) (lf 3293453)))) (node (node (node (node (lf 145138219417609) (lf 3277089) (lf 145138219417609) (lf 145138219417609)) (lf 8560118005452542083208) (lf 141300197695649) (lf 140202699579599)) (node (node (lf 118208171532435) (lf 123155503644696) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 14832345243) (lf 123158187999296) (lf 14832345243) (lf 14832345243)) (lf 94298575369917379513745432) (lf 12396716465226540220488) (lf 1974479)) (node (lf 29140078370853) (lf 139101174472885) (lf 423388948615282714) (lf 8523595838))) (node (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (lf 3020251173) (lf 1613893) (lf 123710025179297)) (node (node (lf 84122774184073) (lf 125355600674856) (lf 84122774184073) (lf 84122774184073)) (lf 3959840803) (lf 13758980291) (lf 132506789404841)) (node (node (lf 4228112407) (lf 1753174) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 5839151123) (lf 62129655578672)) (node (lf 1026915284316102818) (lf 69823350956079) (lf 68725718605901) (lf 141304224686305))) (node (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 56630151012419) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 131953475846196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945622) (lf 14832738507) (lf 9150666052579047833768)) (node (node (lf 53328528793625) (lf 139652339056726) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 122060220711062) (lf 811059)) (node (lf 100617059377319) (lf 106115691372703) (lf 1826911) (lf 3227907))) (node (node (node (lf 47830433718291) (lf 3342687) (lf 47830433718291) (lf 47830433718291)) (lf 1433767) (lf 1035941177416278210) (lf 57181517660230)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 1712335) (lf 13429788193594314162220)) (node (node (lf 864779649745649816) (lf 136354877866086) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723839311925) (lf 119311441666201) (lf 1153058409375531192)) (node (lf 3837174995301750308872) (lf 35738356228129) (lf 69825364418591) (lf 3244303)))) (node (node (node (node (lf 11275534473) (lf 3162407) (lf 11275534473) (lf 11275534473)) (lf 1342097980676988962) (lf 9445602264933595545760) (lf 9371954918370892693662)) (node (node (lf 963857191877664914) (lf 136349643374616) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607917) (lf 128107668906121) (lf 62129454227497)) (node (node (lf 12684861589) (lf 136352327729216) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 132505178595529) (lf 17114734799)) (node (lf 10773132750418941878306) (lf 9298023808194401697964) (lf 122610379350219) (lf 17114587327))) (node (node (node (lf 1695903) (lf 3195197) (lf 1695903) (lf 1695903)) (lf 7315267629) (lf 1459208065542299714) (lf 123709890961569)) (node (node (lf 119307817394327) (lf 138549740404776) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524986916) (lf 14698537163) (lf 136905372803301)) (node (node (lf 10805829783) (lf 1884262) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 52232775721031) (lf 17248952553)) (node (lf 56627600613411) (lf 69823216705583) (lf 12839366271999406604316) (lf 141303956250817))) (node (node (node (lf 29138736029715) (lf 3195211) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 12027736546106405347394) (lf 59930162520101)) (node (node (lf 50029859659795) (lf 102266795671606) (lf 50029859659795) (lf 50029859659795)) (lf 101717107859607) (lf 15906513101) (lf 15906463915)) (node (node (lf 53330676293661) (lf 139652607492186) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 53332287348761) (lf 2040037)) (node (lf 127005875364007) (lf 105015911309487) (lf 53332690034719) (lf 3350935))) (node (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (lf 62125695688745) (lf 44535120453701) (lf 15638257863)) (node (node (lf 1946378261) (lf 117660227125306) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 14966972615) (lf 16175177901)) (node (node (lf 2617548835) (lf 138554572243056) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 136904298930329) (lf 8389492796)) (node (lf 101716705222823) (lf 292768064666533920) (lf 140202833862875) (lf 3178773))))) (node (node (node (node (node (lf 141841429446674) (lf 3227927) (lf 141841429446674) (lf 141841429446674)) (lf 128104984289445) (lf 141300197744801) (lf 140202833862863)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 3837319128084159971336) (lf 66527500755045)) (node (node (lf 6241394717) (lf 136351925076026) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 62127843434569) (lf 132507057823949)) (node (lf 11208532131) (lf 139101174472891) (lf 1794139) (lf 16980484285))) (node (node (node (lf 630829) (lf 3195179) (lf 630829) (lf 630829)) (lf 12550774955) (lf 5033746499) (lf 53332690018385)) (node (node (lf 18143619768329) (lf 102265856147496) (lf 18143619768329) (lf 18143619768329)) (lf 1080969475564880040) (lf 8560262142083443769480) (lf 66528037642281)) (node (node (lf 2214846491) (lf 123158724870216) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 132506252353737) (lf 2089167)) (node (lf 99517413499043) (lf 35738356244535) (lf 122060556427418) (lf 141304358969585))) (node (node (node (lf 1812111379) (lf 3309887) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 125358017388738) (lf 8302034753247350751392)) (node (node (lf 119307280490633) (lf 109963242962996) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 6241787981) (lf 136905372803273)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 396364601467912214) (lf 141303419347177)) (node (lf 56628540137507) (lf 96114251527134608856825886) (lf 139103053766813) (lf 9482770506746634698944))) (node (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 127007486189767) (lf 15906709733)) (node (node (lf 120407194837147) (lf 119858981978166) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 1695823) (lf 62129722662989)) (node (node (lf 106113677910169) (lf 138553498501216) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 53332287234073) (lf 138555109966004)) (node (lf 1384489) (lf 140200551833775) (lf 69825498701855) (lf 3195149)))) (node (node (node (node (lf 13020446866) (lf 3277083) (lf 13020446866) (lf 13020446866)) (lf 6789194545579406164104) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 1245208) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 128107132035271) (lf 62129454243913)) (node (node (lf 10805813403) (lf 1572928) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 62128917192781) (lf 9298240007367613317292)) (node (lf 1351717) (lf 139100906021021) (lf 51133398278171) (lf 1040478))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (lf 12550758563) (lf 13624713411) (lf 436900846807679008)) (node (node (lf 3246879176145877778440) (lf 117659019165736) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3557187603) (lf 113813212455107) (lf 128108608659657)) (node (node (lf 2080595991) (lf 136352864600136) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 1080987069898670280) (lf 1144046262184165550)) (node (lf 125905692598437) (lf 35738356211759) (lf 53332555817037) (lf 141304358904001))) (node (node (node (lf 3422740499) (lf 3293509) (lf 3422740499) (lf 3422740499)) (lf 12685025453) (lf 47834058006599) (lf 9445746396616225063072)) (node (node (lf 7969714099905612644488) (lf 123157382692916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680295) (lf 7315628109) (lf 9150666052579048063176)) (node (node (lf 8191210140627843104918) (lf 131955757547606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 270248416591036442) (lf 122060287959190) (lf 132506789224625)) (node (lf 96218610196643) (lf 106115691405471) (lf 1135030266232520860) (lf 3187075))) (node (node (node (lf 98966516727957) (lf 3211615) (lf 98966516727957) (lf 98966516727957)) (lf 12819226795) (lf 127008023044291) (lf 15369543845)) (node (node (lf 120409073901723) (lf 131953610063926) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 14027448523) (lf 68726792429645)) (node (node (lf 123705863938201) (lf 136354743648356) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 136904298930391) (lf 17249018041)) (node (lf 3837174995301750325284) (lf 9371810785588483047582) (lf 69825364451407) (lf 3326221)))) (node (node (node (node (lf 145140366901257) (lf 3195173) (lf 145140366901257) (lf 145140366901257)) (lf 8560118009301034123400) (lf 141300197630113) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 125354526933016) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607919) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 10805813397) (lf 125357211287616) (lf 10805813397) (lf 10805813397)) (lf 94300641436780481776779288) (lf 12396716473473078771788) (lf 1974447)) (node (lf 55528357437477) (lf 139101174472877) (lf 423388948615217178) (lf 8523595838))) (node (node (node (lf 647215) (lf 3178809) (lf 647215) (lf 647215)) (lf 7315234859) (lf 55530236715075) (lf 141302345490641)) (node (node (lf 101715094462613) (lf 126455112319016) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 14698520779) (lf 136904835915977)) (node (node (lf 6375596055) (lf 1785946) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 6107586627) (lf 62129386946608)) (node (lf 1026919682631049378) (lf 69823350956063) (lf 68725718605853) (lf 141304224686273))) (node (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 56630687883331) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 136351522422836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252231819058266134) (lf 15906480331) (lf 9150666052578913616040)) (node (node (lf 53330676293663) (lf 123159932829786) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637226) (lf 1777753) (lf 679987)) (node (lf 127005338443943) (lf 140200686117047) (lf 53332690034775) (lf 3260675))) (node (node (node (lf 30238650343447) (lf 3195245) (lf 30238650343447) (lf 30238650343447)) (lf 1564847) (lf 1035945575865450695) (lf 57181517660198)) (node (node (lf 981886983952629915) (lf 105565599039546) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558553) (lf 13893198023) (lf 16175177957)) (node (node (lf 1008894837821505688) (lf 138553901154406) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311917) (lf 136903762043033) (lf 2072701)) (node (lf 97318121824421) (lf 35738356162593) (lf 105784551419033653416149022) (lf 3260687)))) (node (node (node (node (lf 13423018121) (lf 3211559) (lf 13423018121) (lf 13423018121)) (lf 102816082665643) (lf 9445602264933595480224) (lf 9371950412022486253726)) (node (node (lf 963870386017198226) (lf 138548666662936) (lf 963870386017198226) (lf 963870386017198226)) (lf 132504104607913) (lf 8560262142083443769540) (lf 66527500738633)) (node (node (lf 14832345237) (lf 138551351017536) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 132506252353743) (lf 17114734767)) (node (lf 10773348923201055662114) (lf 9298023808194401697948) (lf 121510733373595) (lf 140754602934462))) (node (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (lf 4094009381) (lf 112713432342723) (lf 141302345474209)) (node (node (lf 101715094462601) (lf 139649252048936) (lf 101715094462601) (lf 101715094462601)) (lf 270246767524986900) (lf 14698504387) (lf 132506789388489)) (node (node (lf 12819112095) (lf 1966192) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594008) (lf 52232641470535) (lf 16175145169)) (node (lf 30239724216359) (lf 69823216705567) (lf 123709890977997) (lf 141303956119745))) (node (node (node (lf 29139004497941) (lf 3342667) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 113812943986883) (lf 486445941139456068)) (node (node (lf 50031738707987) (lf 105565330604086) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 14832738501) (lf 1663147)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 104466155389082) (lf 66526426882121) (lf 2039989)) (node (lf 819750800968704162) (lf 105015911309471) (lf 53332690001999) (lf 3178761))) (node (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446959) (lf 44535120453641) (lf 15503777959)) (node (node (lf 4093878299) (lf 123157785346106) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 1695943) (lf 15906676941)) (node (node (lf 2885984291) (lf 139654083887216) (lf 2885984291) (lf 2885984291)) (lf 95507501207548606221221916) (lf 136903761928345) (lf 8389361724)) (node (lf 128104984289447) (lf 292768064398032928) (lf 123710025195679) (lf 3195157))))) (node (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (lf 128105521160357) (lf 106115557171377) (lf 140202833862815)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 11215908654132681343016) (lf 3837319128084159954952) (lf 57731273498697)) (node (node (lf 4093878293) (lf 138550948364346) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 62128917192783) (lf 132507057823917)) (node (lf 11476967587) (lf 103916399665325) (lf 52233044189267) (lf 16980353213))) (node (node (node (lf 147339658756124) (lf 3244331) (lf 147339658756124) (lf 147339658756124)) (lf 102816082649251) (lf 5570617411) (lf 436900847076180048)) (node (node (lf 18143619751945) (lf 105564391079976) (lf 18143619751945) (lf 18143619751945)) (lf 3691421747) (lf 8560262142083443753096) (lf 62129453998121)) (node (node (lf 2214846487) (lf 125357748158536) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 1008921229322191048) (lf 2089135)) (node (lf 125905692565667) (lf 35738356244527) (lf 120960977551514) (lf 141304358969569))) (node (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 125358017413317) (lf 9445746397716005191840)) (node (node (lf 119309428007061) (lf 1474612) (lf 119309428007061) (lf 119309428007061)) (lf 12148056213) (lf 7315529805) (lf 136905372803241)) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (lf 2287666513556575436826) (lf 423386749323493398) (lf 132507057856721)) (node (lf 56628540203047) (lf 96114251522628260181950494) (lf 139103322218701) (lf 9482770504547611443392))) (node (node (node (lf 99516339658901) (lf 3195229) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 127008023060679) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 123157516910646) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 5436465223) (lf 62129722662957)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 66526963769369) (lf 2039929)) (node (lf 26940786663461) (lf 140200551833759) (lf 52232909938767) (lf 3244301)))) (node (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 141300197728433) (lf 140202699612367)) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 128107668906183) (lf 62129454243881)) (node (node (lf 10537361557) (lf 117660629778496) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 62128917192777) (lf 1974503)) (node (lf 29139809902627) (lf 106115557138605) (lf 52232909905947) (lf 1040446))) (node (node (node (lf 13691617436) (lf 3211569) (lf 13691617436) (lf 13691617436)) (lf 837765199746654370) (lf 13624729795) (lf 436899747296051232)) (node (node (lf 3246879176145877762056) (lf 119858042454056) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3959873587) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 4228112411) (lf 138551887888456) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 6107619411) (lf 1974385)) (node (lf 125906229469349) (lf 35738356211743) (lf 68725987057755) (lf 141304358772929))) (node (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (lf 15906250925) (lf 56630151028807) (lf 6913040483)) (node (node (lf 7969822190145161576596) (lf 125356405981236) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 279255615845777434) (lf 118761685827734) (lf 9445818463007429755056)) (node (lf 100616656707747) (lf 140200686117051) (lf 1135028616763637916) (lf 3195139))) (node (node (node (lf 1237015) (lf 3277151) (lf 1237015) (lf 1237015)) (lf 1433771) (lf 127008023109831) (lf 1062977070777794724)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 14027448519) (lf 68726792429613)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 123709622509721) (lf 16712016089)) (node (lf 3837174991453258285064) (lf 9371806279240076607646) (lf 69825364451359) (lf 3162383)))) (node (node (node (node (lf 145140367032329) (lf 3227941) (lf 145140367032329) (lf 145140367032329)) (lf 8560118009301034107016) (lf 7121298999747529801888) (lf 8265145767599913156766)) (node (node (lf 118209782210711) (lf 126454038577176) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766697) (lf 128107668971721) (lf 66528037642341)) (node (node (lf 12684894365) (lf 126456722931776) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 114912858317001) (lf 16175128783)) (node (lf 55528894308389) (lf 139101174472861) (lf 414381199000682522) (lf 17249067231))) (node (node (node (lf 148439304618014) (lf 3211577) (lf 148439304618014) (lf 148439304618014)) (lf 3288703013) (lf 55530505150531) (lf 141302345490593)) (node (node (lf 119307280507029) (lf 131952670539816) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 6375858207) (lf 1835104) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 6107586579) (lf 508966138500743216)) (node (lf 1026919682631073957) (lf 34638576148527) (lf 68725987057741) (lf 141304224555201))) (node (node (node (lf 84672462880915) (lf 3342663) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488486564) (lf 56630687948871) (lf 6913024035)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 279253966913847318) (lf 14027432133) (lf 1941707)) (node (node (lf 35736342732825) (lf 131956025983066) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637210) (lf 53332287348809) (lf 6577340466)) (node (lf 127005875314855) (lf 140200686117039) (lf 53332690034767) (lf 3285391))) (node (node (node (lf 47830836387863) (lf 3309933) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 1035945575865442498) (lf 468430992672604198)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (lf 66524816023607) (lf 14966972619) (lf 16980517101)) (node (node (lf 1008911880453079196) (lf 139653412798566) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723839311901) (lf 136904298930377) (lf 68726792364093)) (node (lf 101716168335525) (lf 35738221944865) (lf 123710025195735) (lf 3293455)))) (node (node (node (node (lf 13423149193) (lf 3227943) (lf 13423149193) (lf 13423149193)) (lf 11745468587) (lf 9445602264933327044768) (lf 1843297)) (node (node (lf 963870386419859607) (lf 139648178307096) (lf 963870386419859607) (lf 963870386419859607)) (lf 864788446912544936) (lf 7969930299079227113608) (lf 66527500738601)) (node (node (lf 14832607389) (lf 139650862661696) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 123709085556937) (lf 2089191)) (node (lf 95119098552483) (lf 9298010295745849426076) (lf 122610245001371) (lf 141304359002353))) (node (node (node (lf 13825851550) (lf 3162431) (lf 13825851550) (lf 13825851550)) (lf 7315234853) (lf 125907571876035) (lf 123709622460577)) (node (node (lf 88520954912905) (lf 100067638165556) (lf 88520954912905) (lf 88520954912905)) (lf 252230719546621972) (lf 1679437) (lf 132506789388457)) (node (node (lf 14966595743) (lf 2031736) (lf 14966595743) (lf 14966595743)) (lf 9150418326558640242840) (lf 52232641372183) (lf 16175145137)) (node (lf 56628003282983) (lf 69823216672815) (lf 139103322218715) (lf 141303419248833))) (node (node (node (lf 1243008891927830546) (lf 3178833) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 4228243499) (lf 118210990497987) (lf 486445941139456036)) (node (node (lf 10404224882845128286226) (lf 109963377180726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168998) (lf 15906480325) (lf 15839346858)) (node (node (lf 10625612834976808796184) (lf 126458870415456) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1548349) (lf 48934106505241) (lf 2072805)) (node (lf 1035923583082487970) (lf 140200551866551) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 44535120437257) (lf 127558852591782)) (node (node (lf 6241361947) (lf 125356808634426) (lf 6241361947) (lf 6241361947)) (lf 35737953542185) (lf 1827023) (lf 15906676909)) (node (node (lf 6644080675) (lf 138555109113976) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 1117015867454570648) (lf 17249050845)) (node (lf 101716168335497) (lf 292766964886405152) (lf 123710025162959) (lf 3227925))))) (node (node (node (node (node (lf 1597587) (lf 3162395) (lf 1597587) (lf 1597587)) (lf 128104984289417) (lf 106115557171361) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 11216124826914795126824) (lf 119310502125765) (lf 57731273498665)) (node (node (lf 6241361941) (lf 139650460008506) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 53331750395977) (lf 139104396091597)) (node (lf 11476983971) (lf 103916399665309) (lf 52233044189211) (lf 1153060608667254972))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (lf 11745452195) (lf 3615931174303144902723) (lf 436900847076180000)) (node (node (lf 3246879176145877778452) (lf 109962437656616) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3959857203) (lf 1486230763086635074) (lf 66527500509225)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 1080978823360118984) (lf 17114652879)) (node (lf 125906229436579) (lf 35738356244511) (lf 122060489179290) (lf 141304358969537))) (node (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (lf 15906218155) (lf 1630279) (lf 9445746397716005126304)) (node (node (lf 101715631349897) (lf 117659824472116) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163456660) (lf 6241755205) (lf 132506789159081)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 122609976533143) (lf 141303419314385)) (node (lf 10846928735012546469922) (lf 106115691405495) (lf 139103322218653) (lf 9482761497348356702400))) (node (node (node (lf 85772108734610) (lf 3277149) (lf 85772108734610) (lf 85772108734610)) (lf 1450159) (lf 118211393151171) (lf 15638241477)) (node (node (lf 102815008776339) (lf 125356540198966) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 6376005711) (lf 68727060930637)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 66526426767385) (lf 17249018089)) (node (lf 31338833174565) (lf 7084410014100092207262) (lf 69825364451415) (lf 3260685)))) (node (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 141300197728417) (lf 140202699612319)) (node (node (lf 100615985488019) (lf 119856968712216) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 12684861595) (lf 119859653066816) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 12396644407632502292552) (lf 2089201)) (node (lf 55528894275619) (lf 106115557138589) (lf 423388948615282762) (lf 8523595838))) (node (node (node (lf 385055) (lf 3244337) (lf 385055) (lf 385055)) (lf 1417261) (lf 111063963566275) (lf 123710025212113)) (node (node (lf 88520954929301) (lf 123156577386536) (lf 88520954929301) (lf 88520954929301)) (lf 3691405347) (lf 120410282221763) (lf 132506789404873)) (node (node (lf 6375596059) (lf 139651399532616) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 5839151171) (lf 62129655578704)) (node (lf 125906229502117) (lf 69823350956087) (lf 53332555816989) (lf 141304224751809))) (node (node (node (lf 10134659219) (lf 3162439) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 56630687899719) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 126455917625396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945638) (lf 13758980293) (lf 9150634525732254580904)) (node (node (lf 35736342749209) (lf 138552827412566) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 999917878962077846) (lf 811091)) (node (lf 127004935774371) (lf 106115691372719) (lf 1135030266232406172) (lf 3219847))) (node (node (node (lf 30238247673875) (lf 3318163) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 963883583378350274) (lf 1892455)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 14966989007) (lf 13429734148748914294828)) (node (node (lf 123708011454617) (lf 131956831289446) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 136903762043081) (lf 141303956185305)) (node (lf 3837174995301750325256) (lf 1581121) (lf 69825364418639) (lf 3211535)))) (node (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 9445602264933595545776) (lf 9371954918371161129118)) (node (node (lf 819742003801809042) (lf 131951596797976) (lf 819742003801809042) (lf 819742003801809042)) (lf 132503030833321) (lf 128107132035209) (lf 62129454227529)) (node (node (lf 14832378013) (lf 131954281152576) (lf 14832378013) (lf 14832378013)) (lf 101717107974313) (lf 123709085573321) (lf 16175128751)) (node (lf 55528894341157) (lf 7084401006900703232156) (lf 423388398255423514) (lf 17249067199))) (node (node (node (lf 1433759) (lf 3277113) (lf 1433759) (lf 1433759)) (lf 4094042157) (lf 55530505183301) (lf 141302345474265)) (node (node (lf 88520954929289) (lf 136350717116456) (lf 88520954929289) (lf 88520954929289)) (lf 29140480991253) (lf 13893198019) (lf 128108608430249)) (node (node (lf 10805829787) (lf 1867876) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 1761367) (lf 17248952557)) (node (lf 1368103) (lf 69823216705591) (lf 68725987057693) (lf 141303956250849))) (node (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 12027664488512367419458) (lf 1876069)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 279253416822489110) (lf 14832771277) (lf 1941675)) (node (node (lf 53328528777241) (lf 138553095848026) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 66526963769431) (lf 2072825)) (node (lf 127005875298467) (lf 140200686117023) (lf 69825498701915) (lf 3293443))) (node (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 1646665) (lf 57181517430822)) (node (node (lf 2214830107) (lf 1523770) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 1695947) (lf 16175177933)) (node (node (lf 1008911880453079192) (lf 136355548954736) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570810925) (lf 123709622395033) (lf 8389492828)) (node (lf 128104447402149) (lf 292768064666533936) (lf 123710025195727) (lf 3326223)))) (node (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 9445602263833815416992) (lf 53332690051153)) (node (node (lf 963870386419851410) (lf 98967321215016) (lf 963870386419851410) (lf 963870386419851410)) (lf 1080961229026328744) (lf 8560226109437932765320) (lf 57731139051561)) (node (node (lf 8117414157133615939732) (lf 1638472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719513) (lf 132505178579145) (lf 1892559)) (node (lf 99517145063587) (lf 9298023808193998979228) (lf 122060556427466) (lf 141304359002337))) (node (node (node (lf 1204243) (lf 3211583) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 125907840311491) (lf 141302345441441)) (node (node (lf 119307817394325) (lf 102266661453876) (lf 119307817394325) (lf 119307817394325)) (lf 270245118056103956) (lf 7315497035) (lf 136904835899561)) (node (node (lf 10671579287) (lf 2064508) (lf 10671579287) (lf 10671579287)) (lf 9150449853405299277976) (lf 423386749323591750) (lf 17248952529)) (node (lf 56628540153895) (lf 69823216672799) (lf 123709890977949) (lf 9482770506747171700960))) (node (node (node (lf 1243022086335799314) (lf 3211601) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 4228243495) (lf 127007083520195) (lf 468429893160960036)) (node (node (lf 10404368998033204142098) (lf 1490998) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168982) (lf 15906611405) (lf 1941613)) (node (node (lf 10625756950164884652056) (lf 131956428636256) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738222026805) (lf 66526426882073) (lf 2072757)) (node (lf 1035927981531660455) (lf 140200551866543) (lf 53332690001951) (lf 3227913))) (node (node (node (lf 10256777031044749778962) (lf 92369177608216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62125695672361) (lf 3837319128084159971396) (lf 1908841)) (node (node (lf 2214830101) (lf 126456320278586) (lf 2214830101) (lf 2214830101)) (lf 35737953542169) (lf 1712209) (lf 16980484301)) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 1117012018962432152) (lf 17249050813)) (node (lf 128105521160359) (lf 106115691389089) (lf 140202833862871) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0e22786769347268c4a0831d05ba07540e88a35168626343d5829b083a1c6409c803c9687268c4a0831d05ba075449c81cd036e28d44e1813f011e28cc005838106fe00b433b84b10876111c2174b418a5a24ca59fc74f0a852ce627f84a293470c7416e81d5127207340e88a35134619fc4c686830d1e0a6c49b891f0f16177459c893502da1ef42918b3d8e061d3259dc43d0941268e16e81b70f1617442f389330ce619dc326844f126e247c4d1803d01d6023c1ad89d90b4d268e25c85a701da002c21e89a2967317442ee85e7126a24cc3de841907020dfc01685210b76191a382c2e705de23141be84148a7b19cc33b87510a7a0b4a381c7050e052cde3ab893e9667242c3d0893f0f5624ec48f867f166622a435b86c1127224dc32686e10cba196c338872f0e6210842728235050a115c4158b3590f6213a599c1bf16631c7449c4b2f8cba19843278438965b19343394b2b8f761e9c594c93514322502593c1d505b92c9634c8aac96470ab41db8348964326ac3c68b1f8752236a58ec1d705c92c6e2db877b0202189a58cc3bf0be21e3a58bc0770aba150a58ac3db13c12c4e2e285c700592c460a483e8961f1a0c33a4b0d87a2022416f4b0b855a2c261d182ce960f0f943cd4b05854e0a9446c4b01807a27545804b0387ca2c06309879a95ff05142a84afd90f61fb257dc2a705712be61ee82e495ef0a944e64af585061cd2579c6810cb52bc62a4864d145d2bbe15282ef05a12bb63708a9495d70ccc20a4ae9812e2b9e029835495cb111c2a44ae38d0228e255ec55515792b8600781ec95bf179c3c54add87521e3256dc2cd0ced2b6616889d3059d2b5e3f8803495ab113c2a14ad38846129a568c7a114dd2b3e370865a959b14b45574acb86ce1dea564c6e10eed2b1e28685610c492b1615282b8956315945584ac3832a2792560c1950cbd2afe36f865a957b14343124abb832a0ae255cc08d063e034255bc08d01a12ad61ae877a9567065415e4ab182b6189a557c0770a812ab6141873095570d7415c4aa98b52191a553c1d70cf92a96286873495470c5420f4aa1886e196a54fc52f0f952a760df86749537055402d80a68f9b21f43e649bd937a00d254cc23b046a0ff254bc07705a52a56286872e9527016c15d4a91836e19ca547c301054e0d7c15c4a8d8fc20092545c3d31373075453f499b93361f8a3e5c7cb13712a26227853e950f0f4c20e4a8586e21dea541c5b10b66009242bc87b10ad0e6e21584cf08850e661cd8027073128fe2908a3e95030c740ea821293fb0e544fe4a7f863a0b7253ec16d0b8e191253dc79b07ae278253cc095007929de33e871703b529d626d844294e7003c05644898a9612242a84a718272051420d49c78b86271a537c3d30f3529b6199816f01a129ae2bb864893bb1c5c4ee4a698536105a533c27104252996133874c94c7067c530c1cb0421297e1db8a1a94bb0ebc3c64a5b8bba29661d7878e94af00d41e088418fe621dc4204a55836e19da41cc87d1071294e1d0878c94a3113c3384a4f89ce1e2a526c329142927fe19489fe90e30ca414d84148fef21c43ecc0350fb21fda525c36706912926286862a948f14b42e98590948b10a423847038e0600b2521c26d06a52906232854c8e0f1c1c3a64a3f8e061d32384c7070e1128f61e98a02947719343aa4a398c9a19c251bc64d0ce928d61e382de94670f741aa4a3184de00f2517c4470ce128b62f0878a945728342a54a298ad2152a513c5f50a951c26384802c944b17fc3cd4a2388ca153a510c2ad059d201e43d8806943f05241f5480990fa202250ec6e10d02279250dc5dd0f1d28662ee878a942f0e843c74a1585361072509c3610ef5284630384b90b4d283e1c18354941b17443c54a0b83aa0b92504c5d10f1d281e15282bc940b0f344d64a03862a0b7a500c60b0aa127fe14d841e93fb0e4c01649fb888e15324fcc6090aa11f563ea80de93ef16b43bd49f5889a19c24f9c7cb1042086240ec879103927c601a84e3007927be22a867093db119433e49eb90f2214a2f2c52d0bca115429f48278f5a15a42ff86488fab202c3ea8827043127a615383670571279e329852f0ea92796326865c93c71b9c374802493c313ec4ed49df89f600f24eec7150079276e139803c895f039407680eb095e002c10f8225005a12b401e44af81ca03ac25784b5005a086c01e49d9897608ac00549d7837e19ca4eac3e107be00f24e9c07d00f6267a4e8c0570579273e07685a2939b01dc16849cb837e0b3a4e4c5530a9226123ccc79906a91836307860d0079271e2e0802c938b0e2c4d749c38e4a2706391803c937f1f8c43e880e937b1fbc4ddc0250f9f1f3c3f149b98f92000a4dbc4bb0db926d600180250f9221ec3f049b38d2a19724d8c7ed10f621724d7c7010dfe00b24d6c37d06a926ae1db878c93531b844d3c3710ef1269623285489347116c25a842e93431df43cd499f838607144cec003006a1f3443e87ee93371f3c4ccc7ef0069265e046854c932b075433e4993919e1a2446849918602236a4c7c8db061622824c6c9390d1224ea4c5c98b128a1584490498b8aae156c4914989930e236c18088bc930f0bbc17a88c092e3261c4b589710d0225da4c3c98712ce1a244b449878d061a544b74985927a260e49885571269) (q (ReplayFast.packedGroup 6 0xbbc5b88a6712822e7420b841904ea0a6c14a893b0e6613fc5ad888b17162eb63ae893e97170bbc5d582a50f1a0efc1de8b8a9757070c32a867296b71b042b8801702d22d6c2524b9d86ba0e0c1c0837f05722eac49f4a678f362e74308801716020a3c5334b718eb212dc46f847716e209d414d893b175a1cc439984c50eba26c64a087bf0c3a1e2c3c68a4f0a1e04d41de89b0975b0a6c49d84130d822e6436f8795138615442a5814b01ce1174243800b034219b25b8c6c10ec2231425b88df054a1d6449e82ef16e22eb45d7893b0f7a2e1c1ae838106fe0ae4381802d031611043364baf8eb21d744a0872d0f7e1e2c2e88a28975b1b043ac893d096e237c3b088c505de0a943d087ad127e2e1c1ae838106fe0ae45d5c02d031611043bc8ba98dbe19b2420c03510820f0a5b8c571002e033c068805708260af40c58214945724dc5b88a2b174a24ec14d86c7082e2e9e1ae838307020dfc49f802d0a3e1de436f874c974b2e0449f8383082e106413a82950e621b7c3c38b1317472d741aa4b9d8f3613f430985ff16020a3c20b841d070205ca5cbc6c90ade1dc2515cb71059624c45158b9d172e25024d8c9b100692e5e5cb8936974324dc106818b0cba1b8449f8b9f87061ed45c34b9d926e1eac3d0893b127e1b845cc8b8c973700dc0f04b9984ea1cc25cbca39172b111c5c9ca0d0aa12e462eb878a971f08ac1a94b8d8f421eb45c3837d0ec52e1e1aa8b5d082928ae498856f0f4e28ac4a04b7d8ebe2312417c64d08ee078c5b486e30dca2cb451c81b7038a111c105818b0cbe10c42108439093a212427f88790e6620bc1424b638f422cee5be893e93a301441aa42cb896e237c49881e300da0b2c32b86c10ec223141528b6312821d6449e89d105de0b4416983bf077a06dc0e18b3b11162e0c49f8b8704ea2e2c14d893a97171cc439986e9149e00d43f7887d17131f8c40989e30336016c15e4b87882e08345c2c35d16ff062c15c4b3b8d82022c2b88017010e084c108828f034200f400584611675274636084b711be1d8446282a500da274444582ed05a606dc5bf49d18ec223143608571002e1d6449e82ef054a0b4c0db82130422104c0c589d101a52d8e3608b630f36184c2ff861116020a3c1388417083a084c1c080b702e52d8e25b88df0ec2231415286c100da1e9c49e82ef05a606dc5b18b7f96d62dee573809716ef04fc1aa4b6b86ba10345bd4b638116270a165c4b711be24dc3268b63127a2dac4a08b7716fe222c17d8b83127e2e0449d829b0d8e0b2c20b813906ba0e043bc81730dbe148c3a64b83870610645738139012d2e0637087310ef209d41ae841696ff2ddc49b89310116005c5bf893f16fa24ec14d86c7082e0854109837d06fe060c0d94b7f802e15c41c1841708320a3c14a8169007a00b42308515093a10ec53a84dd0f0d2df63708b6896ef12dc46f893716c624f45b589410c9a24c45b8888b05f62ddc49d8ae905971b1c14d84b711be10541ae837d0ce61e3446281b705962dee15c818b04192ba609c840f15d12dde4a0872d1472111c5bb87b5126a0e0c25b8ae7012e04fc0a381390f1610542eb829516f324cc4e385a296ef1efc5bac78b0ad22dce2e8854896e324dc5b58941126215c45b04b6b92622dac5b7c79b16db184c4e14b6b896e237c326847707de1eac3d0893b127e1b8432e818b0e6219cc13a8259036e2ccc1064b698c9a19743988673031609d45b3c1b704152d962d68ac896c724c4364856f0ee21e9c4a08b618f1617445784b5f8a4605b459e4b5d826e042c0b94b5b888200b25a5c01702de15dc0684b49927a24c42a989850abe222c00b8a6c967f2cfc338466b8cb61cbc21884ff093912de18e82dd03aa24e425b893d0cd62d2433f8b5b0eb21dc449b86850d02247c49d85750af60a6c5a54b5b96920c7416e81d5127212dc5ab893c96b30d743bc4b558dc21de2335c31d146a12dc49e82dd03aa24e409c866b16ae107414d8b5496af1ee45aac93b16571a045a7466b8cd624c418e84b7127a2cac20e841904ea0a6c49d8383127e1d645a9c93716a31b84398466b863a28d416e81d1096e24f40ea8939039a06dc04a8093007a002c335891f16921a145a7c759126d2d2618e82dd036e075449c84b7169224f25a5c41d082e04540b94b498eb22cb449b466b88ce1b242b7866a8abb154c2ac855d126a247c3dd89bf8d921dc2335cb490ee21ee43ac893b126e1a0433944b7863a0b740e681d1146a1d9425b85530cd624c44c2855b0abe247c4458085002e2c340b7800b01a600f422d8517094607ec20a89a386fa0e04034466b8aa6023404a8093111600f4005856508ce24d42fe8548896f268c498831d05ba074451a8095007a0734049800b08ce023444581d512721d940db806d07de12dc48f801b0d1e270c4a084f709fa19dc33985490c9a16043c6878b085e24dc30e8135087e1d8438888c50eba199c335893b060e24fc10a8275052a1cc4399802d08f603d405589e3137e058225bc9a312620c7416e81d1146a025401e81cd0126002c23381d512722d2c34184b6969b16b43bb4b4b863a0b740ea8939039a268c49881d1146a025401e80930016119c5488b498c9a12de49b843d096e10ba5a3c79b168b13f40a3803c93470c7416e81d5127206dc4d1891f0d1e) (ReplayFast.packedGroup 6 0x24c431889411472111c5068b7b0aa118c635b89390c9a12dc46f847707de19cc0e28b328597062c5d4409b896e237c5948761118a2d1c44582ed054a1b0404d82cb0eb224f4318882f029a2e7420c463188ee078c5a3888b05962ca404d8759127a157c25b88df0ec223141768077054a1b0416981b70422062c15c835d0832053405580150fb621ec3f682d104be2d9c14d893b051e09d4318894114ce0efc0b389f08c63222c3ac893d0abe14dc3cd8b510c6215f25b3c4b711be2ca43b088c5168e222c17682cb0d82026c20b841d06ba0534515882f0eb224f2417c55f105d2d1e04d8017096e237c5948761118a0a943608759127a0bbc5a5828f052a2d1c5b3816902c600b401e84410a2a13ec24f4b67883211641ae805705752d2e20b8b850429211e43e88469347005c4d18b4a965324dc04d8b2916ce0a6c5d2893a97270e0c589878696cf12dc46f82cb1652222c03b809b082e10741ae837d029a231415282ed0aba24f42af82b905a620bc0c58b668abb12dc46f888b082e0df446282ed083a05341ae80770d9215745158b3b801a02aa594c937013612dc46f82cb0a6e2cec13a829b051e24ec5cd8b4716962d245948939172610641be83830ec52ca649a864d16521e6c2e8860d0e6619cc33889330a0a114c29689d30a812d1e04d801705962d1c4a08a67134715dc0b780d3134610625cdc6c90af61dc259dc017126e026c25b88df082e0d741be88c5054a2cec49e82ef0572062c10a820b0d6e06dc596893896771b2459d49d180a20434034484f830a06ca22cc0170191055e0a68414813712dc46f82cb08ee116413a829b1276213c49b87590136250453387b5127e1cc439986e71361026e25b88df0596026c22c884f126e0a3c2068759127a14dc5a48761118a0bbc152829b1276104c13a83ef06821e243d087ad127e24d44e8888b0afa01dc16982d104be2d44417815702a20f0c41f887d0fc6278c3984b518d822cc43998b3f09fe111c25149d191be231415286c1002e032402b82bd031608445a881e113a2001c21e845f00d2127c0148b6b89e214a25a8c18706a5213e22c829b127609d41658b511282299c3da884e93a327440054b69802e15ec0684b518f42213e5a8893e88b312dc46f82cb08b21b043b088c5054a213c1ae840f0eb22da2515c2a516fe0852427c4b711be11643b088c5054a1b0404d82cb0a6e10540a68759127a2d24177882f042a084c0c581ab036e0ae415e82d3020a01dc03d888b00ba05a43fe802d10f212f43f2802506ee2eb222cc4b711be0b2c49b8a2b08b20d741be8383081e231449f82a5109e2da649e870505722dac0c581b7042a0b4c00b8b6380ee222a427c9370f722d5449d4459926e28ac04d84b711be0b2c29b8415029a2da449e8b49105e0854109818b16c625040db814d08ee078c596893903a62e4c445807705f602ac16980150ea21d4c3ed865f0a82150c43d85ef0842213c22c4b9382c62dde38f803c96c71eac49d8b6316612da649b8a2b0f762cec5c34a2b8d8e24ec515835d07062d5449f4a2b896e237c16586c9127a14dc04d8b490d8e24ec35b8939082a0534515882f801a005c445807705f602aa04dc4b7059614dc04d840d105d026e25b88df01361d8446282a50d8201b416585370eb224f417782d3036e084c5b58017082a04e404e409b813610341658537096e20be5738b77013d026e49b882f059614dc04d8b9312820b2c5b4893b0f7a299a5b4c4b7059614dc5cd893f0e5a1b843df8b69002e15dc0b780d3082a268e02789a297370e0c20a8ae70272027a5c9c937096e1ee43d7893b127e1b8459d8b69813a04e45ac84149677005c10a82130eb62cea2aec55d0eb6222c00b821504262cee0c181b3049e090c1a9409b966212dc1658537126e1eac49d87a1127e1b84417866f0c9a2da400b809b013a2e840028b9a905f0b2c35b86c7127224ec4178207145728ac5b189409457299c3da8b3a905f20bc5158940905f1b1c49d86b7127212dc165853714ce1ed449f882f0dc202740a3813915922da42d484970932190a417c6c712761adc49c84b711be0fbc00b8577105d299e50c893494571b1c49d86b7127212dc16585370f4224fc3708b69002e026c5ac8ae6859712dc46f8931059624e423286b714561d843ac867d118a24f40db82a505de2e0c533894105a601b45c94b8385a601b45da4a2b92620b2c49c84650d6e28ac533894117062e4a5cfc417083a0e0409e8172970724c451582cb12721adc25b893708ca2edc14d828f12762e7c5c18b81127d2ede23286b7082e10745b8837d07020dfc09c809702e600142b481b30a9208342fe81d3007928ae49882cb127211945158bb58aa21e545d9ca0d128128ae515840d051e24c416589390d6e119425b8b7b173f15c400b808b094600f45c6c4ef0a9128ae49b8931059624e42328a2b16e22e345d78b9f17621cb449f87bf0dc215a43bc854f06ba18d420a4baf8ade15325c6c931059624e45b884b7171a2ebc5d8c70d12752e361c18b8c975f24fc370877906ba2e365748414968b1adc232856f0cfa15240e98b4496e31adc2328571002e084c25181d30a9a152404584ef007928ae49882cb12721e9c5c684650ae21e542a442cb926212dc46f81e3059628ac32b86c10ec21d64462893d054a))) (q (q (ReplayFast.packedGroup 6 0x2e2c445856d14da034c57387330f1601a427f85d10236190a31fc2090c7a1dcc39687bf127a12dc46f81e30c6a0d741be840f118a1c1415287790ef60ae415d86e10dd2041c49b89e30d5a1f9449c8879175620540cd40e781ce002a31ac4150c6a18fc0b78ae90a9518f6104893d096e237c04d891f0f421eb449f89350ac203fe07f89310e3a24e422786770ce22cfc3a786530a7e176c4e940ff896e237c104893d0136247c49a85610a1a078c269872f0e661b8437486e704ea24dc38e89c30ec224e44628bab054a0bbc31e835d05720aec0cd881710de1fa401285b701fe18b231ec41502c604e42c0854a89a717443048ac7059b16b44994209866a0b3410486bf10a625044f8893b0536105c20e838106fe00b414d8931066a1dc43c58a190ba2179c49a89330c7218f42cf84d30e992bc631e874c95db1d844624a2b8e621de41bb828493e30cd41048757127e214c4a086bf096e237c166893101361d643b889370eb61b844628a19126a15e4445801b05da27c41ae873104ea28aa4f8cb99082d214e16689310136247c3ac8853126d26c609e841c90a720bc59846bf859a24c404d891f0d7e1ad449b8939105f113c51c47af8dc22d3a166c335013608243ac82cd12761b1414d8771082e10742b585730eb60dfc5ae842580360d6c4278214859b0cd41048759126e1d5c49f809b123e1b8416687710ad62a5449a42cd8136247c10483350eae24fc3ac89370dc21ad449c8aed126a15ac5ac841708320a3c0b3803d0bfa2bc2104c09b123e1ee43d787bb127624fc49a850d169e07e6370872e8137026c19a893d0666222c19488c5096e237c152820903c60fbc23b82e7084a25040fc80770abe0b441de83bf0f1602a62ee85ef006a1fcc3f6887710f620443ed8015015202ac02d816083f3026c1998209059a24e435b81f912760a6c5d3841b1096059c4ee41f981360b9c19488c5066a24f425b88df054a078c23b8333111608242128941165224c416689390d6e11940fc8b75109507e60fc867c859b24c40f184b711be026c1738335127a0ccc19488c504120b3449d829b0d8e11dc445842512822e9c42585690a461d3436f882f06ba0e0c3bc893e905f106c4d8816d0ce21c0c3e4c64d126d0b3649881e3096e237c23b809b05ce0cd449e833311160ca44628209084a25041528bab13e22ca441785690f9226c45b08671126e194c3c682cd0eba214c49f814d171609d420d482f911610944a08931054a20bc5ca4b2986ba0e0c49f87790dc224dc3608b9c905f07141f7888b084a250449a882f126e1d7449f8b8b04ea212a417c64d147220bc257893e93e312dc46f809b05ce0cd449e8329118a0a940f184770666222c10484251282154c5b089370d822e743c585d116f6152a4d8c44716e61e2a417c6e10ef2196c1bb8421105d1f265068b84884b0a94212855f00ee0b4c3e482d090a702ac053801500b21f743e6c7cd0005212e5d1841a905f1cc43978285098220c421c886f10951f2603b879b0ba22abc2a2852f0a6214b4499860d0e5224e45d584550006267c3e4812710f602ac3ed8014884b2dbc4984209896e237c04d8329118a0a9419a833311160b9c23b83ef03c6109403b82d305a2097c1048941077e1e2c53385ef0f7a1ed401a893b127e1fb44f8887b0dd21b9c41589b1050a1cca104c09b05ce12dc46f8335127a0ca446283331116109429b820907de0d043d587a10f5a24ec49f89350afa2cc4152807705a20b4c12f855f126e1b040f18bab167e111c229845510a62abc298899f024e20bc59c862a90a71e242ef83c310a620fc43e8b32884b026c19a893d0666222c25b88df065223141738209126e24c4152847703c62d4449c8b2912822e8449d87bd126a15943c5878d0bc617841de8035172a1fb4166887b0fb600540548059133e194c33884250ea92e8649b847707de1d745d04b9585a619dc0368b949743250449e8bab054a24fc5c5878d04b627c43748b8996660a1443e882c93e324fc396872f13e21dda5c2c2d30cee2e0e03684470a9d2ca61f787ab0f421eb449d893f165224d25a8c6c108ca19f40db8b8296530a945d58b29038a214c37489c302422ccc43e87ef105a00d414285050e652cce3748b88965319dc2238b828413026c1738335096e237c19488c5054a0ccc445847703c6082403b82d305a2097c599894114ce1ef43da8b2912752cce1f787ab0f421eb449d893f126a1b84429c7310e5e1de4285837906ee1fc614287cf804a1f3c41642098412026c17384b711be0ca446282a508ee24c45a8893b0f561ef44a089350f1a1e2c1de83bf0ba2178401a87f110f2214c5c2893908ca15440368b3305a52e1632686710eaa2d9e2128456909321e44244b5181360cd425b88df081211dc335894116522d1e3da84af12692cce0db867c895f2e444998353044628344e3859f095e168a594c72d127e1b843978ac913e3130c4d8466b85ce12dc46f8329118a0a941f781e30f421eb449f89350dc21de4398872f06f20ddc28580250fc621f441682850c63096c12c82ce8413026c19a84b711be0ca446282a50666222c35b86c7041224e449d864d0c6201dc335894114721e2c29d87548cd7222c49e855f0a6e19343d087ad127e15f459f86e1088e19aa318c6b71272026c25b84090666) (ReplayFast.packedGroup 6 0x24cc07680eb012e00f427d8550966710545c3801716b606ac10a4b2992722d5c04d4b19933624d2225c335172e112a580c29b1276026c49c898d0d02140a57ec6d90b49278e1778aec90a703ac1aa47ef8bce24ca3f6cb4508ca2eba3f1c10b0831157635086970a072d3c49e444b92621d645cd855c841310f4217420788c6117c42941578eba24da07fc14306a9029629689308137055c1038333089624ec14d809b127e0e0c20d884b02da140a04dc44b1276082449e809b123e081c199888b0652231425b88df05ce03fc0ab878b0ba2029449a87e306ba0e04203837f0ef600b42d487e98a42191a3f1c4b711be026c48f8209127a03fc10382e70666222c19488c5089624ec14d80a5126a055c20d866b82ce171a053c059014d171e389866a8a7b1bdc37c802c8897026c48f82070666222c19488c5096e237c17380ff02ae0fbc0f1844b127e0e0c3f689350a0605b42e3841b0f0e09d436f87308a0726bc3c38b1309a7088c1a9444b854a134a103c157096e237c104893d0136081c49a844b12760a6c20b841d06ba0df41c1816f118a24fc00d82a505de1de415c8b4b03161af4358820b126e24e40db86590ce5112e1038935041224f407f8157096e237c04d891f0896231429e8275052a1ccc39885030dbe1fa417782a50f1a0ef41df80350fde21f43f189f113c52106083877a8a7b12dc46f8209127a112c46282ef054a081c49a81570136078c20b841d06ba0e0c0b7893f00362e045a58779126e14f43568bab1271112e0ab8761126e2e043af893e840f082449e80ff02ae12dc46f820712760a6c20b835d06fa0e0c1c0837f118a24fc01682a505de0ae43bc84bd047a12bc31e878d145a112a107cafd0069081e25b88df041224f404d891f0ac203fc0ab850d041e231415282ef0e5e1ccc13a8631082e10741c1814d127e18ac2f084af0c7a081a107c15706fa105c13a873281ff25040ab84b711be082449e809b123e03fc199888b0ace083c49a8a25126221042968933155f17e43cd4841955e17443cd420f841224f404d891f128203fc199888b0ace0ca446284b711be0b9c0ab82a50036078c30e87ed12760a6c420893100ee0b4c0db884b06ba0ae40c5820f0d6224e4573c44f167d21063cd871b0c222c023f6c61d054a222c1f7850d0e5e1ccc13a82390c620a14416887d0fc61fb449f838310951fb602d89e281ff055c07f87e112691fa65c9893e8fc3270c302879a81ff18fc04d891f041224f425b88df02ae1f841c1893f0ac2187407f47e1882e09d414d8545127518fe387893a8a8b14343994157896e237c104893d0136247c0ab893b0f561ecc3de8941127e24d43f482e706660ca444588c5014b15142b0863d054a12bc0f1878d0f160ef42f080350fde21f43f188130c7e21043bd8377004a1314264862d090a028c05282d3057a05e40cd4545895e15143f0887b0fda1e343c583bd0bc200d24cdca1912611fa625b88df041224f40ab893b0f5625043de89350f6624fc04d891f0ac212bc14d878d0f160ef42f080350fde21f43f187e9118a0a94177863d0a8a21043bd8377004a0d742628415029a18b2420c5b50eea009411e82b88fd30df443889ad06a609b409b866b8e2200f231fc6eb0dda009231ec5b70bb70de43bd45458ef21ddc1bc83770b6a0092257c3bf0813178c3c742079336278a0abc2070412026c48f81570666222c25b88df06522314152840905ce0fbc0f184af0f6a24fc269c78d077a0efc3f486e900b6278c3f087e310f621f43f6882d006a0a14281873280b7016c1bc82ba895f1e243968935095e1efa225c3bd1379081e104893d0136247c0ab83331116159c25b88df0652231415282e707de0d044a087ad126a1434103893100ee0b44169825f0896177c2ed8840889718ac2a2815108962102103c09b123e1eb449a850d02ae0ccc10485810f4224fc49e888b096e237c19488c5054a0b9c1f781e30cd6134c399872f04721c7449c8b85175607145c44157896e237c104893d0136247c1f781e30c7a2504103893102ae1ed449f8b190f1a1e2c1de85ef006a1fbc3f6887d10f61f8c415863f0dc2278c49b8761118a2a0e15282ef13e30de4436877a82af24f42ad89410e5a24d43df850d0bba0e0c399862b04ea055a4f3cb7f0cd921b608382ba840f18f44a0820713cd214e429803c840f081c31e89410e5a08243b987bf0c3a14dc49e84b711be026c48f81e313e21b8437489370ec2231415282ef0f1a1e2c1de83bf15ce18d413a87330a0600d43f787f310fa21dc3f1886d13c617cc1bc8a830ef52b9e2e886e1126e1b7c1ae838106fe1dec29e82b9005a16a40be818b0eaa19b42c284cf1457167c49949f18c7a1cb410487730f7e12dc5cc8b590c69081e31e8941040e279e49f8383168d214e07383548a7b1ba43bd82b90576066c08388170a7a278a3f4c7790e5e28ac1bc83770a121f3a35fc0250a7b21bc3f44207841218f44a0893d096e237c04d891f07de078c10389310ab62c643c6878b077a17bc01a87ed10f620ac31f86e1126e1d8435688c512720a94177844f13ce14f44e98b3e8c7f1de439882370509104e2f3852d0a7d081e104863d12821dcc39687bf0c7e09d4209840d040e1afc3568b528d7f082449e872d096e237c04d81e312721b2c32b8761118a)) (q (ReplayFast.packedGroup 6 0x3c2424bb5928222a449e83050eba24dc0ca869d175e0d741af836506c6242c3c585e30bc21e344d583a10772237c4cc820f137620ac5dc893b0dea1e1c2e18bb5138d2ee63718bb78a161cba5dac72d05320a2420d841703d60c7c0db817314e20b9207bc2a707520d7c07b4baf832a2bea5d6c1950cc103de15d834907ee112c1fc804301ee09dc02e87fd15ad2ea649a8941174f1e2c2eb8932974b0c145c2c2a717092e8e2238ae2974314342b18624973f14d43e84b9d87521e3a5cdc08d0a952e662998754972f06f40dc899c972716ac283c5070c492e2e14183f697130c7c5c3c08d05bd2e161b18b8183220ae25bfc555123d2dee14182fd07ed2dd61db82d096e709e43994b7187760ee44de4b6f80ba1f4c3ff4b6981b626d25b0c7fd0fc92d7e1818afa96b719345984b598f1e25025abc2a70ea92d165a280dc96a7049402480f701b92d460ae8b4b8fae2042464c8c90ba6231a5a4c935168f24cc2e98930968b20244cc4b3f967e0c2c180889e967f229418288c0967b2cf417c830511792cf644f82ef11412ce652188de90ef0d7c43b495992b22ce44a985e712892ce62eb85dd128525664b289510ba62562595c6110c2600f258fc4ef09f2128a587c50b0a0a26f2586cb0d11420c3c4414b0d85f60be443f4b0188561692574c30f001e07c2561c26d04e2062254ec3a9076e236a54dc78f14862c7a53ec14301dd290e1db878e911325b445d897511e2193454e487d90fa22242b08567112122264918565111121f64b088990ac624aa2acc87d0ab1283e34c86a312d521f643e89450abe22424f3c09305bd21f62ab8565111921ee37088cc8ab325844a68559113121e60ca89e890ef0a9c17e8aba90e70e8c17883f690df12ec2174865855a0e8c17889ca90c3064c4f24503854a140a422c3c7141d12de13084b6804b2114012403590de00d2001c86f0005216643788608fcf21dc3f347d790ee1f5a3e9c8770fa51f4643c87d0902b21e440a480390f2200a3fec8790ff91f7e43c87de907b21f4439482390fa2192410c87d10b1206643e8822902721f440947fb90fa1fea3fac87b10791fce43d88208fd721ec40c40358fea00d23f3c7f3006900963f580248fcb1f9401247d78fce0092001c7d700051f4e3e980028fa31f4400149e38c9a2c3a4d1c2ff1535213e3408b2c8fdb0ce45b4473f863e2c3239bc68715851c163da8a7c8c6b090c427455d8ad61522281c751055e066432e44b784820a82225c15b05fe0fe2212c11d0b9e00ac1cf440d802e0342203c4b90db9101628a849c840f191c320816f0afd07f60b4841e815312e42cf409d802e128a04dc09b079a294c4a0409b8136027448f80a90536157449d40a9813a247c05489390136081c0fe809d123e02a449c809b0cfe0cd420b841d0eb21d6c1bf89370d2e24ec4ee813702c610920fec09d123e02a449c809b03fa081e49e86a1176107f604e891f01362d3c34d8697127a1ee449d40a981361a3c3428502813b081c1be88c5096e237c152837f070200b41ae809b0cfe027449b8759088224f417786fb13cd027604e829b1276081c202840d0e6e026c33f8695127a1dc42ba89350e7e1c744a0409d881a1cdc04d844b127a02745958936813b103439b844b16022504103837f070200b41be88c5013619fc25b8441013a101c199888b11be24f41778ae903fa13ec232803d12622c64054851d028e1e2c32385e7081f16ec49941fd888219f40fa81fd0cda136424f409d881a112c20e840f040e2c044a0837d118a12dc46f893d05de0dfc1c0802d081a1cdc04d867f1346059c28e809d08ca15a424d440f881a107439b8b011282081c1c08b1908ca2dc40b98b9f02721542103c09b0cfe1cdc2068207081e24f414d893b0d2a290c49b42078e6e103420d8635013619fc20787050e1a081a31ac7290c691c1639b840d082e0a3c04d867f081e24f414d893b0d2a278c49b46358e4e00f409e879a881f0cd420c8771173615d45d1440d8c6a026c39b840d0fda12dc46f893d081e1c1459c893706fa2314152867f17392ce649e8b2b8d2a2ec231ac7370e1a18d2594c5690a912ba619488c5066600dc13889ed013b222c04e88de8c6b1cdc3f6893d013624ec34a89370cfe2ca43d682070c6a290e14789e396560d541a986d70e3e08ac336803d087a039a103c941096e237c49e809b12761a5449b89e314860d541038352813b0274054420786522314199888b0e6e12dc46f871f045600f41038143027e154405446358f5a25043f6893d096e237c4f18761082a23140b7888b15d218d4054c47707de078c4988b4900ee1e2c2f880a916670ef43c64b2b834207cc103867c96531fb449e809b12761a5449b8b010eba1efa580c71d0e6d1fb63d387bb128224d439b87ed1335212e00b80d28e7f15bc4cd4737813619fc49c87370e7e0e041bf802d109624f44c686830536147c59e8936909719fc595893b0536147c37b874c8e7f1cdc49c809b0cfe1cfc49e898d0d060a6c49b841b16be105c199884a8e7f0cd458084168e6f12dc46f8939013619fc594893d131a1a0c39b893713c61cfc1ae837d07020dfc462802d054a11044f3473f81362ca449e898d0f7a1eac4a089390d0624dc58c873f053612dc49a809b0cfe0d541a9826d16660ccc3c585d10bae) (ReplayFast.packedGroup 6 0x24f4434878a86c72cdc0abc97917fa0d8c31c893f127a0d7418281568c7324fc3d883a90742242c37a87870c72106c14c8b128e0b14843254363927a0ea44bc8bfd060a1e2c2e8893f12161c14384836302af2ebc0ab4363927e1ec418283a9076e0e84153835d06ca0d8c608875d126e065434e82bd00b21e1c2de89330bd62fcc5b88bd50cba132432f4c278ace2eea608c93f1116237c48587b11821308e2fa8c2297b7055c49f4979831a22a23f9c231068d1ebe34a88b082fb05f40cd418d92f21ebc0c6461f8606222a2c3c24b053d06364bc878b127624f41b382a7060a2b2c3bc8c070572304c373818d0f1a100c1538367151a187c3f9858717b521a656583670ef2132c182840316e217ac4344be58d7e2f92610c5a91595303e2d885b316e1302e13d83f692f32cdc4bc47f78fee17ca4bcc97911512eb63008b8b8bfa00f24bcc9791842303c49d893f17fa1e2c49e801d175a1a8c3ae878d13562e2c2f5830513561e343518937171624cc5d78a4f0b7a0d74605872e984b06540f64c1387721e32608c16f063e1062605c6df0f0d2e2e498893711be302c4458ab982de15b455c4979982630444bc8b8b12353086607878b127624f449f8bfd175a3082611c7050b7a30742d1816701de014c5134c218ba2055c49885690a92111c2328ae312712eb62f785e71759307e3ed8012975b0c145d286a30eba24cc49b85bd175e0d741b287870dbe1e345d6872f09822dc260ec5bd0bea191260dc50f004a218a605c30315260a9c5c28bf318162dc260cc1670835305e2b68b9a97170ea45c54c15949e13a42414c0f97fa303c3e08c119822304e18282fd123130466088c131716242a609c3a912152e2e1af8b8a982325dc182891706be2ebc3ae8968981f1ed449f4c0d8ad22692605c1950dc60af432e805917a93026338874f0a7d2e866038507151a158e2da86e70eed141e2db836b0ef5054628685631742141c31585b702a1301e1b48c058dd21de2601c3690ef13006049800a97fb2ff44624a55888e2952597c571173506e632a81b90ce5064e42389bb03262cba5ffc7df0fc92ff6053894097f703542d34be78a1613243974bd98c9a25d25bfc25b03dd187e35f882906ce0a9c30f40a797b2029c5bf878d0752242c3dc87af86ce1de43d7893a8c3f27a45f3861e97e309fc374873097df1afc0ca8be590ea1bba5eccb37014d2f4e1af8b7a82a305444de4bd189da14a24e8c9d10b3d029e053893c915b1ff402e40a7926a029c07bc3051151029e07b8bd1115a160c053878c97a303dc5e98bef17a12f4e5f28bf09697189c312812502ba142c5a54abd8aaa143455e81030c552e9e253859693a3050c2d247e782ba1f9c408486d837e2882201c2a70805187e5e9834a81ef24d45d38b7f17b203dc3c5440386ca21b207bc8a90c3e17842f18403060624fc49e8ba501ee242c54987b312761a8c3c68bf30e5e132c4dd44038bba17842f185d10b5224f44458931060a03dc2d1890b13a22fdc046854b0ae200742014bf986be0d22201c08d063e03242018b8697b32f645fbc9ab11bd2f665bf8bf717f222a43c783a907720eec181893f127a242c2b28ba50f6624ec5498bd897f322a42f085e3060624fc49e8ba501ee242c3d9893b15261e342f085e30772083c5fc4a93854e0d945494bf9927a1a8c5468bb902ad2fde454878b16fe17442f185e10bba24fc49e888b12620c14046854b01ee154c2b8890b003a247c18f87b312761434316814d019227443be85a297eb0da43bc8233068d2fce1dd83b913312186376886096eb0ab45ba4b7f96fe23125e1c78f07720eec3bd87770c4a2f0c1b484c513792ed64d588bc915b2fbc4564b7f926a2dfc5da8bf192662fbe2d68aca96ff2dfc4a0412b8256012406f4bed8262049c0554be98c9a1a1c32f4be7825a2fa25eec25d04312dfe5bf893490cf16e43eb886690d3132c2dc8869170a00925bfcb7f0f192d865b0805c97a324f418282a706ce2b2c31e83490f1e16d42f18be896ff2dfc45445078b6a141a118c17b04620862053c3b711420ea41dc83bb07420d9c5e88565159618f43bc85b5014e1e2a5e8c8a510fe0c7c5e8855717b92f461b38acb0c7a1de457d85b5047a20125bfcbb517da2f9418182e707520edc46f890b11162f444988be70aa62dfc3b88b4f0cfe1b0c3598195127624e437089e4900b26ec402899897cf17741d483b907760d9c565863d0ef216d45f789bb17cd2fbe3768b4e97db2ed45f2830512792f4e0c68218900b17845e18a4f0b6a2d4431540a787720edc1dd82a70bc2177431087e71332202c40289bb04660d2c06f8bd3014d2f962c18acb0b6a18f41dc83bb054e0d9c57d8b8517d2063435f8be506952fae57d8b85136b06344da4be9854e2e1415d87d70086202c06f4be7901e2664527815d0c552f96414821897c706dc4274be18d861dc25efc5ef0f152f765c388aa97b708641a54bc38bc22f0a5dacbb511892f66587862497af11942a84bd58ca2193c3e64bb5976a24d25e9c04901012f4619b85730e7e02342a582df0c0e2f3e1e7803c979b0d7c2254bcb923a0e8c4784bc9811a29062b88a40978f11b401e4bc581aa0d225e1ca4f0c492f062b784a484f31cc43978279161d2ed65d48b37176a24fa5dfc13d08352ef600781ee9777)))) (q (q (q (ReplayFast.packedGroup 6 0xe8450d4d7f8bfa350a69bc6c71a6d35f617d88bc98df05240a085a287c70f941f1803c93e705bc324417f86c20ab45098ce9180e28841a48347099603f45468c9102fe27ca097c5950b1e04bc6374d7b8d8e1d326bcc299083d35de048800a9aeb051402a4d73855a1d526b8c083001535be23c88d09adb051c0a482de9ad7074453f4d69839e08426b3c75b1189359636185230aea2f843208337066a00646b1cc43094610a453a4685889e1a1451c4d5d8d8635726b0c3d7138135762ba849a9aab22fc15688bc9aa3240447e88a30b9623fa43dc5a70b3e04440774797804e173a279c7590a92152c6ac8d551aa213cc59b875b0f2e357409f85a30db616a41ad87771ac221ec4684d618eb22b2c6afc9010dc223f26aec7250079356e02980ee9ab334ec3cd4d55966e0b343ac875b0f4e1ddc6aa8d578dc2233454289129aab234454289169aa71a14340892895e7193457942cd859a24d26a8c54b0b4e04fc39289de9a9f352c2d3859f0222353626b85ce9a9713ac266852882ef0e6c2d3859f0222136c2e7417583a20b72089c17502ee044c00b80ce9a93051c69a4d47836e2cb26a2c6111a8711842a44d4188ea34fe25084a309aa110a69ec7a5144a15ac2ff854b0a9234ee0a289e09a73005c10a4d37802e084a69ac27100792bde04a854a82af0ad40ab45cb8dc21cda1b1c2b506c506360f1818c89571e2425540a7856a029a176c2ed15ed17262e480290b95055e3c4815686c7078c1b1418d8f1206324bcc69113ad12ae15a8978814f1e24053443f895610fa5c0c2fd17012ba63538ae890c31a1c4304c55863a315267ec4f319f930a60298c289a67128427684a49a631b846744d2f85fa21e2658c053196134b61db8a20958b0dc41748ac49a570ae416082ab00b934a602c82bc9a4f32943994d2587ba0b72691c08d06320b8257cc1b715f134862ab8c9e9a3f06140d84d1d8fb6004c0f74a2f945e127268dc07b05a534660ea808d05c1345e0e682dc9a2b001403442878b3a0d5212dc3f907fa096c1434d138012110a688c2a505a501ce03980aa9a1f0dcc3bc4cfb8ca233ea686c3d314fd342e3c6825f1659342611c823f07f9341e26584c50c59341611b82869a07178c2544d018dca2a3267fc5d714b133f6216847099f705e432e4cf982060fe267bc371054a0aea67ac52d0bce2a22679c00501dd33c63c781310a8133be1b9877904720ff265fc27b197d0a0637482810e6133b603a85f10a8133ae3b086cc99d30d843bc4ce78976167a4cac6ad13292ab63518aac99cb08e41fb4ce385ca07fc16f4ce181da0d62420c37910820b0266fc0ed0b49337606980d1009e027a559c305156530f62518c3d0949336e01a881f038d10fe21f84fb085d336611586dc870f0e141c3802c99af08a466ac27306a5334e3bb877b0dce0dac5464cd18cb21bba667c4df023a00b25cfc533173d333608580f085630ac43aa4b458b2e163c09680fd1689332e3758aa099930f5c3cd4cc78f660a6c3a64b099236241458488ee998b148c3de864a99870a9417482ce9983252443688f8997f0a044de4cbd821e03ba5f9c2ef1589139e2738bf2997717c4254c3b30f21109e25484268a87150c274854099730c741e38b26996f063c15482bc996b0c94659c6c50ee132c609f80989523193454882e4995f02345cd85510ae211c2656c375195716cc3bd4ca98bda1e3a653c09505c921364268438994b096c3c644338866193c32f4ca38fb60042650c5e70f1d1e763ce879a993f14b42e98540993b13f42cf4129824e04a43c74c9b863e023451a4c99811a15b45134c9784de077264ac27103b9324612f8c90992706040bc82b8992309641fb4c8f89ca144a646c62d09ce1442645c2830a892e061b68b8099130db415c8c87846a0fda642c36f02b20fe2641c70f0f8d3206114835a98ff2ffc0084c7d902a066a63dc4e90ce131e615282e905a131de13983ea936b06444da4c758ad6152a5f0c7b917c131ce2d4877a82670efc16881330f1d31c6263877698df010c06e4c0586ee3012636c3bf00e60b42635c5d70f1e16441d080d506a929a63d98a6898d3100c265886690d315e44344b5586ce2d5203ec07d0a8120ee3eb883b06f5319e0758c6398c6169a632c0eb0b45318e36d835a98c30e0c1a94c5f86fa0d4a62ec267053d10261dd840898b715c42a54c5984f61cc262bc3670ef131560e883cf05c5314e0cb836d0571314634e81950cb9313e0a683f8989b193c32887ca90e70a0c4394c4b8bce29625e8c4a117a21292624c3cd0f4e1e6a623c13f0b451bee37e86fb005931160df865305a601ec3e84b17889e2c5a621c6c3094931062298455133930fe29184a2987b10a423a4c3b8a46192a42fc355048a0d6a287c2830d461cca0c9c50f0326217a61cc7790eee0dd41b984c3183530de3a882b8986b04f40b84c338b46169c08e84d1005930c61bb86ed0ef130b632882a90ea911e632686810ce21e2c27484790f1a30b409a86810c9a1b84397820f0fb2217442a865b09d2108426084570bba143a617c9bb182111e6340864d0dc21cbc23c865a985b097c4274c2b8f5a2892614c13f012d30462748bf3826a26625d7c2d104be0b4a5d2c05905560aea434c16f01a517ae2f5878a8c730c145d7436386c62ff430e893d174a) (ReplayFast.packedGroup 6 0xebc48c498f931e0bd417c88a49d9b09041a94e2f84360d4a2cec9d1193a09b401e434f869e1674760835b044608a4016811900163b347174287850e3b0a1a7c5a5069e1b72766c14700a93b2e561803c9b43167c2d184cf1b41355635786b11aa93b261758a969b2b365447542078f7a081a762c21f00593b06115835a9cab395453eca7d1d82337c7624ec79a1626f2710ce2100793b1666c800a9d8709b43954ec18cce0e6a75fc47911f939ee0ec82dc976b39ec6a884ab17693af61368c9d0e5538a6714854a9aa3354445f48659162244c43288e69d7724541d188e89d7324ec45485cb11892abe3d28aae94fb199c53e4eb78ef638f445f8a8511e53ad672b84fb08e13a4671e8e91117d3ace044803c9d6317d42cf4eaf95ba2302756c74b083902ce16e80b305c93aae08183fc9d53240425588d09d4f014c0054bcb9796241a752c8ff07522452733c147027e1682727ce6715ba393c47d4c9d89723272751c21d051a09524e5c2ad05f2272a750cdb11d2d3a7e47d85dd11f13a76125839c9c4b17d42d18e250a9d3a6e73e8e99897217dc2cf4e979a6a391274ac347025a037a19dc33b041508e639982390e5d3a4e49e89310abe222a5eec34b17ba0d22748c37111e51f8e08787e29d1f07ec20a417f91ee24ec46f890b1d0e05fa746c41708360ccc5ae4e8b9b9e0662744c917074623aa743ce8711bd2a6e47b8a9b1281013e027800a94fb29d41cd8a7d0b3d3a1e1d1890a9ce324dc738893e84db09b436e4e8585de0c1c4414e8391fa26ac4734e81807239f25ecc8ff148623a2567c96d17b22b3a53eca7508860e6c014802b14f91836392860c9cff06740c44e7d806e1caa73dce610f1939e64808acb11a139de074800a9ceb00f44c8c1d105ba0b9419189909ce738f43bc4e71927611e449c4e6f91e60ebc46c4cc582ce3312736c3670695272e1db89ca9cd7088436e4a7d8b4a29f4734c0050459399e48e890d143224426aac70d0d9d2c165828d549ccb0edc46f4e638ebe2ff2730c905076e23ba72fc8fd0752244a72ec4db0b3d38d648283a9123538761d1891286a338d41a88e1c9c8309ac132825486a310ac36e827306a239042d34e5b84461b72567c96d12f62b3c4c04e5993c2395e30485489c3b387472ac66714e9394e13982230dba12e43954e358cce38d2713ce2712a1394627e872a9c9f286447c4e4d95962312725ca131215392617c89ca9c67001c25d8e329c8f16fc0164e39807238e2200cbfd11ed0ffe1ff84010c9139160c4800a9c8723dc4a084ab118927ce3d689f29c6b375471a4e41829213f401e4e359c6a3872203c221080e00f271fc055001538f61b38361118138ee47e8a13122538e601d83ec9c6f2414477891b12e6219445c4e3594ea0e6c0038e338b4e04440a080ee9c3b199c70e40a9815200f2718c8e705f6224a70ec39b1c3a09cc64e803c9c5f00f427a8cde9c5b15442a48573185138ae2ad891e9c53356c2d04cc191c233044554e2791f212ac4634bf9854e2fe24c8c0530131261e4c388ed05d224624c3c987132138960878d5a8923124426a84449c47068c12a4e21844a062270fc3e1007938760a481410b41386e1538a4a9bbb257447f89151bba233a6c9cd93115d38664c0894f0bba258a709ce13128d385e4ae85dd129138564bd894b0bba257a709c5dd12b5384615289ca9c1f269c4854e0d871600b2705c4c310cd38260a2813f06b5381e13783ea9c0b04fc029809e9c0700a4015839c9c031ef44f94dff8d062cb26fec1ad06520b1a382c7bd0e0937ee1478df9879e10726fbc29b0d62084a6fac43b093e37ce266842e9ad3067c6b44a6b8a4629aa6f8c52d0ba6155c29f4def83520b1a6f6c5490a9611b46f5c08b007931fe0ac815b18fd0f1642183c496d3035c5b44de98736127a6f3c0eb0079379640380dc9bc707446864de187ca00f26efc28f041537765e688949bb711ac0054ca787ca329a6eccd350cf9375e1e383549bab13f46e9c14913b52f3e1e88bce9ba31c845bb47178e2e00f26e7c8150fc9373625d822c9b970c5c59347278e4e00f26e4c7191a6905ce1c781729b8f1f1c3cd4c8f8902323c24242a18426084412482a09b8b0c5c0ba4ae1861e2b826e1c249053d37063938729007936fe59585509b0f17ec6c34dbd84c60a7a6ddc31f14690e361c7838d005936e62d1859f01ca12cc0164db78712134a6dac79f1449334e669888705ea220a669c30d05f6236a61ac64b186a1902607cc130f1a17ac1dd8c07181e083c6694db3803212726c8c3a31b2136c6113803c8e8f1d1c3224daf87020dfc0164dad87160e240164dab878e0b72672c23f19c9321e11d8c869b531c4c01e4da79b4e22c434889669b4f1a0c34e88b29b4b08fc41d4da386a60d541118da181ca00b26cfc64d0d06196a55bc323156d367629685d315112b562ad8ad49b37093c0d94d9986462e1a6cbc2ff174936564bd83af122d364e47281bf12b9364617a817e9b1f191432484d70a4d1fee3fd880e9b1b15242a88571012d34ee1708d3b0cf9362e0888d5a81ff052407f41db84e2076a116c6dd04da08b26c4c3a305ea2b62349c1bf0d2619d2659c3350f7232ca6c3c4b3005a16fc6c2c0e30b4527b635b89ec9b07024c17241a183422b0a6adc13f1ab5360607283589437)) (q (ReplayFast.packedGroup 6 0x14844234f0d870a0a5c11181a904a93c2e04a85c69e1303b47758a1106b6182c783c229007907960f2893c9e0b0c5416e4f0387923bde1e5803c9c4708847114e6389763bb2706cdaf1b45379e63882891a163c025f4c4e50ce11bc66d18db71c1914462838b70845f217428841e58f1601c436785d11df6079477b822f0de2398c47f422f8ba23bdc11786f11cc6228a378cef904460e243888cd71bce0d62117c67f1dfa19342e88ef70ee61cb449a85e10bc6266441e875f17fa231453e88f718a22fa477c84c9045e1bc2687c3a1075223dc6db8ef88fb736dc4e341e59272079445442898dda343a0f2c1e51df601c4367828905f20c3c2e8893511be222c2ee8b2f12610a263968f03127e2184638867f1dfa174423b89350bba17842f189311332083c4dd87db105621742db82890a221dec080862d0aa61594009888b03de2e6c72a4f03927e2184638867f1dfa24d4780c5e10bc626644dd85b706ea1dea77fc7770b5236e20f2c0710d9e3bec0f2893e9dfb06f45964cf98996196a0f2c67f03c93046111802c908f1bdc25985bb09c107966388d0b0c3a11dc2c181e50f19079e1ba8cf90ef507963268135165a275c0dc867109d230443fb8035108e114c620853b108610e43aa8be90566079c0f283c098e31bac6388d9e83cb2184617843906ea2fa476e81e51d553bee03889369df3271c6dc4ef78dea16f43d885230f0e125432081150aee168c2cf8137096627f40b84abf89661382077c67f08622afc0774d1f8486347a5b3c4e90a762d9a77ac16f14d53bce1c187869dcf042c0b84ecf8a4615a43204eaf908e10e2750c3c706a539f622e800a9ceb222c2b3891e99332f3c16f4c698a4200b2622c30b061a21fa038c75d00e12e5647b8add12152e1675788be95b724044d588ea94a317ec2d1407180e225024b9c5a702221bea43dc085001501c63b08070834b194c3384071834a01c443d86c11c85024e049848d8aa212342a5487b80e206943328adb11ee198c3348ef10da219fc3c683a119c6024c0f182c912e61e341d0878b14a2174456585a9193a168c73e8e748127024c04a800b1d4212e427e887a92e725cc4968c45129d294646788c314a2231a56dcbf715b529462f78a5095b7069447b48638ab6113c56d8ae682af231417788de80e325043b081a50d7a01c40ab44818fb2218c240415791a6240c45b83630f1901c60d286bb0d7a19fc2c1815711ee2ff430e8b9500e225cc45988cf1596315c1828b8480e30b2403888a7115631165ef8a51889e1e34528867707720eec32a8cda830f061c64a42e386ce0a9c1a340718f1a0e841dd83a906c6230c46088c7089e156c5288bdf15ce19dc329806d036e2e5c1718071063e2202289c6551889055e2898905117223540ab878c8a27160c28988b3119e23fc1828bfd0c3a2b2c62b8b85970a31a2289c5130a6e160c47b8bfd0c3a3264454878d06c63b3c4614ed5860a0c3c4404ecf87720eec1b188810ace003c3c587f7149e11342414b7f837a2dfa289cb950a2623fa5cac78d135622841b188bc8a272c1459e88a311b206fc5ca44818902120c260851282ab05544de46658cca03ba0d2c6630349374e6d78dd68db31b641ac424786fe091c1a9497f8f7e107a1a7cecf12fd06963ae81a4850f0f6c1ec803c834b10ac76a81a51de2002c77384fd1ba60a1a0d2ccd91dde12cc25c81a5005a1cac07282731d810a1e27e8ec309761664259834f050d3b9e0768eeb139e169c7298273096612e40168ee700793bc625d842f09f63b0a777ccd90456062425c82710e553bb622e842e9dd703b44e7885f06aa169c723811d09a2173a24ac647092a191276ac941141a3b52773c1451dcd3ba608e83589dcf046c02a4ee59b72391e2dd8e469dc715b47004ee18aa2022c2c04ed58e22294c76a4edf99fa154276ac7131c23319c01e4d5587923b524d0c3770ef51e5e107882b05111aa601587968ccf093c1cf449185f2384210fc5a701da087c10d800b08ce124a215c42b09b603bc35480ef0e3a1242249c03d01d6169a248c0ef0856124426d8667088a1adc2de8edf085612444e386671dc91246077842b0b52199c6aa8351927e091649d8ac9126d05de375877681df10ac122817706a22684333839b0856136c221824502ee169c2e18007092203bc01c8ec30cce10ac26d8177092216f422286c71dbd1246333839b085605dc72d89c682ef199c21584db0886001c222849309220e6c12285a902ee169c2df8ee31dc203bc09b86490f5a3b62772c39b1cb53b8e21584db0cce110c12281770b7e0e6c2d38007088a124c2488ee101de00e409b86490e723b0a770c42b09b6199c1cd824502ee16fc72d802c953b2a745e54edd8ef624fa76cc93f1c97392c47b4e57944a18dc72b4e55915206fc46f46a98d521acc2224a9b9b5e0d5a122ce55001210ac2cc85d109b60d444db84fd04da3b6401e860f028e04f476e822d004e091412085cf15363b0c33384450d6e3b7e3af840095371ce4386875d0836111436381dd05ca2a6a76ec223005a047407f4edb8c0e182c01e4ed98bee17ec01e4ed786a6098420b4ed58526106a747c31d1d1e29fa3a3c7470c853b4e17c88de9da3247c2b08934952f237c54b888a9c3b387447e4a7d918a0654454442b94fa10ac2ce4ecf91da) (ReplayFast.packedGroup 6 0x1b343658e8d00ae043c00b842b1d7a352c5d1849c81df01c405486cd0d963a3402b810f002e17045b580ee840b2b8c0778447171a14a20fbc5151d85043e19980170b7a1ed40b78577092a30742fb85fb19ba37ec01e40579d1a01c405486cb00ae24640fb810f138a10ac6d685c109663ba455f8cdf091610bc00541f78152015c48c8e8d03ee1f1410e89af0b860814087421d8152246474687870de2043a0fbce8d0b7a02a474c8e9b007a335c087cadd1205015e74680570f0602a40fb807900ae09a403886cb0d9a005c78b8e8d193a3af46a584b31b5a24e410e8be3044e0e5c08a810f023230cc4258459028e15c430c4227849e092c105421d802e0c8c0778b210ae223cc47d88d914b623e20fbc0571d1a1e0c03880a90d9615dc03c805704d21b3400b8f171d1a19fc2158f151b5a24e40fb839702d6046406980cb064601b459088f3117e087446c41f78c9a092c127884f15c606dc223820b1c4a0c8c59088f3117e23e446c89ef08a60ebc4e98aee80f302a449d405784d23c5c74680a903ee1f143c386df135e03d4102893b00f224544678ea511fe015c180835f189d01e603880a90d9611dc36681e30cfe193432e8d9f0e621cbc4278ae3046a09642608cfb09ca108454687e513761fac59a87cb041e205441681c708ae01e40cc8285043b0ebc577420581ca2bf46c041f784d23c5c746807101521b2c366893b03ee08140b582270dbe087427f8057922a233c75288ff06020d7c15382bb00ae2f1408f44ff80e202a436585770d9a005c25bc67f0e5e13fc077421d804e36e42fb85fb043903be33f864d01de28ba113c20502d615dc00b842b1de23a6474d821d096e0344069803d00c2013c1138e96843b300c01e4205935e3a6475e84b3005a3a6c1458255043a00f20fbc07101521b3413481f7040a32743958cd71e3509a6746807101521b2c36689c70c6a09a41c4824b096e005c105893b17c61e4648a8add11fd09a631a80a91d1a271c38080710d961b3400b86f10516392c12a8269041612de1918f1884d302a474686f1138e1c042158ef10b7a01c436586cd0cfe06dc005826903c23944049808519c60e845968e170f210a2e38084b705161b7427b872a9ca7245c56e89008de3271c38085c11ca61bc231ac0a91d1a271c3808f1700e21b3431a81f7040a093c36e84f70b361cac1ac8f1b84e60b7478ccb2111ed3c5e3af8e8c9e2b147455f4eff8ef21ddc11d8109098e219a751cea30c853a3674689409df738643c54ddf8bea2ca24c8c3cf1321072e0e58dde9d8f08ac0c44eb18b6a1dda734ce69126d3a3674689389d47122c2a44e8d80e224dc0548e69927611e449f4e4f929611e44a74de78eaa0aec6e6c04700b936c6303860b1b5136162fb85fb1b51351e37b8ee898cb31942e340a981522502687c22306b12efe0a48bbe980736040728a6984d60d5229ec3290352082a0f2cdad0f0d02a63c580a90a7a07924e7c0d517f1248618e88719a2e279c005474586be0c041fb473b9242177449146f98bba24d229ec5d10a7a1cec2cf84b30df11cee2e8853d0b821be63c683a111ee343c4d5890b11be27f418e8a688a7b1bd47878ef907120a5c1118e4b19c2002a288c10304b50da6376865d04761de2110c10b0a2107fe14d83290f7a0e3420b40a981521e2a0bbc5b502ed02a6054893c82171bb460140a980e224dc054853d0df21d143a186df139e19fc07a85d1021624fc47b87790eee0da449a85e10bc616d476389388217391c323810b0b4502a60388937127e273c054867f03fe1cec11088f70b8e048449a85e10a0e16d449c88c51a16083c423cc31151908863bd8777047e088239dc42b108e391c01685d11a8d07fe05481e50e7607fc33f85d1126a24e42e38de70b46167c4858141026e12cc1c688709a8f36142e341ff83ca1b1c4e780a90e761cf42e8867f0b5207fc3bd8777047e1bac47b836b126a17842f18e69096633f42cd802d023601546a38ec71c2d351e04385810a911cf60048dcc83ff273c2d4877b03ca1b1c054873b06ba1744005819f0e2211c439e811102360b1c2d381ff156b1b6c0c4473d8e2200b425986dd0e721cf46d8878d0b4e0e846ad8e8d1402393a39dc5d11c8e10ac423802d0d8e2ad439c873b0c82191c0b5857e956b391c7588e991b0e36a2242c7bd13fd02a60548efa84431dec3bb86eb090a17842f1822115960dac76388ce890b23ec56588ca844322fc6a388fe8153273c2e880a903ca1aa46738221156a002a110c22111ee26ac46f81cd1cfd02a624289cf00e2079405487629c97067411082548153174472581a900560e3477f8ea30151392e2e88ce70cfe2ad400582211cfe06dc3c68b2d1d492ad62d180e90b8d121603885a9156a1d8a008c01109092ad60f289cf127e06a414b8ab504aa0874388803d1dfe392a786c8ff1426245277fc7bd02ce27fa484c8f5142624224e7c5d1139e1be449f86df1dfd273e03889cf126d3ba62598cd89a8f18f476349cf8cfe07942e88f0d139e36e42e88f0f1a8e08ac1148ee90b9e12cc789c5a71e2303b40054ee9823603942d384b9001635d67758d750079351e7748d470b9d3ba60728ee89e1f12ec38887130925351e25986dc939f1aa467389cf1272088c0058d471cfd3c362e8807103ca1d8c7868ee4908f))) (q (q (ReplayFast.packedGroup 6 0x15bc2a48d590f4e38dc3b78d51109a21b2134c269012121e61a28865160a1f54151809110f21b2447988b911de235417581bf0cd22c22479c0910d9223cc334876e91e702443648eb890f324dc33f828a90cb1f5404882a30cc62192436c901116a2344697891690cb24fc077c0ef126d21363708e7281df03bc47b482f9ace3084239473d8e7a24ea3eac2a30fa91f163e284728e6f1cdc458818d12d91cde23c86e10e6e22ea3f5c73d0e891ae62d1859f19fa38b21cbc6b90b463a642938397006e26423eace6912811f165da896d117623c446b82eb10f11e16754897a8f0711e425588cc8f03137c385477f976a235c5da8981120e25b443c88ba8edf219447e47459d0625b2134c2450ede1e6c134872313b51cf623c89408d7312cc2dd859e88e711cc48346698f4e1e6c1ea8d608cc71e9c53744739d7e2402151c9390e1e250449f80910d7224dc048847305460d1447b86c50c6f22a4462887712150a8e47b80910d8609643ad86c50c6e2c14331866911562384151888c8cd31b14332c8a911be39544628ec91115198e3db86c30d8a007419b816f0af203443248cdd028a3ab231bc6370d8a18ee45488c514fa222c1b38b5e8c6f0c8436186c5003a05bc2bc80d101a61d1c04285bf00d113fe0c1800a89cb297c4554245848a152a239c0910e1e1b141ccc75b08010d163ad809085470edc17b886c84eb399447b42598ad6289c122c54919fa091212bc5210719095617588d2848b167c6c585a6842f06ac12a419d8f421e6a048c091127903a61d18bcc8123024411a80e90eba1b32074c09100ae1c8c39280e90f42061e272879a81d3015c39287230122061c2d18ce70b3e12cc36a86db007a31bc074877f0f3503a607180e9005a0674005418781221d7c02b87250e46271c3be87810f0a1e6c1d088c5042e2c1447b81871215048e1fb83f904ae048c3ea42179bc21e6a0c3c74506be2a3c13a818b04aa085c36d8bfb068905fe2638cf88153233432688ce81230244122823500ae02a439186630cd21d8449f8725007a09640fd82a30732095436d81870b3e1e0c2d38e33027e0b940bf41fb8f5a33220bfcb3d02fd02a649f80570e4a091433187230ec21b0411a80910cca00f412c802b0a4e18dc239886f0f061b6c05485a3072e03a43d684fe8153015c12286630cfe024436087610e461c9401e82590cca18dc239886f0f061b6c33485a90e7a1e6c3d6863b0732166c12a814b03f601b473f800b01063a4c0548f0d0ef62b9c71e88f88f07169c7358e768e7b0f5c75b463784d2289439e8cfd0b4e167c09f8637144d1cf62a88e57188d09667238d870b3d02461228665046a015c391872504b21b0433487611a9e024439e84750f8a24fc3928723007a1fac0ef87830b52167c2d186db01d239123f5c3e50e7e371a3e2c57d1b650246731848d007a04fc04880950016169c0ef8ab48e7b339c368c6a90e79096649f82450cca015c3918725046a1b4412c847310de1d84331867f0a5600f449887830b52247c49c859f0b462afc22786db01c603a433b802d001606dc73f47839c9a23da12cc783007a1aa42cf85a3027e09623c1c057007a1cf42388ee11d691cf625d8ce712e61cf2395c2ad1b111bc601e808919c51b2e4b488fd1226364447346398276051406840ef92761b8407744959c761ddc3bd8d5f0dc20d8448b4245927e08d424a80570e4a19fc2c18939007a048447b8245127624dc60386e1143a1de46cf80710e5e3bfc0848b0e8c6b24dc2cec6e112751666194819f058d13fe0058399033b06740c481fb1c9513961eb803c896f0a5420a449982720b7a24ac72300ad10ae1f08eeb00150e5e2d18647026e00f219dc9391caa2a5a145c939126220bc48f42698c1205140a085a704b3123476f42358e1e015a113c3670c71081625d859c83ef23dc077cce9121502a6484892c80f3021c0054071965a09643984057928201c449b893d127219fc03880a90d9611dc7468f1700ae1b7c4d780f5118a01e407789e51b3e2f9c5718197004a108442640ef93ca367c3978ae3032e13042728c1a8127159449a4057927210ac03880a90d96024c0fb807101521b2c7468f170856024c02b80ef13fa1e1c3da8b1881df03bc0fbc4b303ee2afa077c0ef0f8a08143c340ef81de08166d68b9481df19340778e5315c62e143c588f716ae2b7429d890c81df3a6c64e8cd70079015e04980571d1a01c405486cb0d9a03bc10284b31d79081621582051d0227f45068c9d0b4612345ae8c29007a09cc74742058f6a3c542b487871b5a308a077c07101521b2c746809300ae03bc3e287871d7a12cc7408dad141a168c2468053197903be2fa85691d36168c7738ea281273a342de8b191d1a271c03880a90d961b3433f853701260a5407784991276026c3c5884f036e08140c5820b063a08765fb88f6840b2b8c274864d08ee279432f86e30842115c7578850821f088c670409380ae3c5c03880a90d9618d449d80ef0932213c0db8a0d01523a3437880710d9610ac73189c70d9a024c145833a81df02a407786070b323b0a077c0a900e21b2c077848f0a9103be03880a90d963a3449d85bd0b82081202bc93900e202a436686cb1d1a015c08780ef0ae22c62077c07900e202a436686cb002e03bc36f84b681df03bc03c80710152) (ReplayFast.packedGroup 6 0x19c62487570eb60cd435c87a3065a39643cd4345879a1e6a19ac6090eae13cc43787690f360f7c1ee89e1066a0d12437c03908551ae601c84d0866b13dc52f40ed8546292c076875b066a15bc4e98cb308010cd63ad82a301da019c30586071496274c200833519660a6c362857300360962354c8cf11ae23546b788cc81db1d5c4378a4b054603b42b786a910c636c42a58d43143630a435c8c63000a0f2c04b46a9854603b43ab8a111496273c303860b0d521d6c3ac803d079208a47068d35005612cc0da86dd1c421374731800a939f15bc2a4854b08c2117435c822b1c121d6c3ac803d0792276412381b515851ae6005804f1e120f243c140ed8eae28444378a4b05461d644e98db101d91aa630586071e120f2401e40ed85461ae435480ed145e002411589cf0e2206d423881891c5a077c619829c945f3c3c0054a118136292a076cf0901da0f2c1e48a11007921be52583c705460c8451a809505ba21bc3038d3490df21bc52583c706420b74706802b096636e426f8cd9192921be1518a4b064228d404a83c713ce28bc0ba8d17007a002c25a84670b4e167c07287570b9e136c4374a4b8546292c033860b0b8e274a19dc08d064e0cea148c29114cb0744109433b86762e1a14eca6906b1099e3a682670539292e3ad8a4a94bf38b42d34a4b93a61d5c1518db10e261c44268803c945f0c940ba8eda93b715242a58cfd13b5289625184a109aa14a20bac3d902e90bc617482f1113d286e2a4854b085a276e61485a693b33bbc66b886d849e06d2349c54919fa167a1cfc253073d109626e8444867728c417042a3926227643878759084a27643b2882f13b624e46b3833b0eae1ee414d86c5066a21b41518c64867724dc45488df05d60a94349886306751a4e46f864d0d26247a4edc4250eca20bc1e3832105ba383437b8ee9192a171c4368c6693b31d6c3ac84250eca20bc3ab89390136231449b893b127e172c45449d38eae1d644e349cf84561c4c388803d01d60d646a38386884b1d6c2124693889e1a4a2a2c68b0a89069622981a487c30f843cd44258eb210924e6c6e7176d27160ad8b3a884b1d5c212442b87c203ac76080370c1e10ac249c4bb0925109621289c5138f39c44a049c58eca20bc3928723007a183c26849bf888e126a212c7110e1e1d5c3b2882f137e186407f8143028e0524212835b10be16941cf811900aa27624dfc765105e1d5c2688da893631c3c4a044d1806e03ac2d185a709a210942e7835902361e0c4ec4991883e099420c49879c9e251a4b9c57919b9242610a821104c60782481c335137d23ce2ba8c3a9173006461e48798f6e1b0c2918a6490db1ee419a829b09fa18640a489b0905f20bc3068bb290cb1e2c4a04863866e15ec5f041ab852a06ac1ff484d8aee0594322409d8aee148c04e482f80ce24f2383c51f0e0d1fae372819713c91f5634788628de3371437847c58d4e2b823c1c0ed1ae90d8e3c4836280e31a04038477f87923b5a3b7c7b91ac913ce69e84f28e7b1a0c685418d856a06320e0c65503811cde3438efc83f718140fd453d852a14f2334c2a71cd919967198ce68aab15546ce46638a46357231dc1d9178d18de1a08a9c8a4b0ad44c34137826e3332246c253199d0ffe1998d38838307043394399992219ca1cbc04317b9019e3ab806686632d8c49840678eb2019a196c79b0e321c6c1a242599a6a084a128c531153d05c62bc8170836715e4198877082e30ce43b8406780ce24fa08bc7b70a46045c3b8406780ce02440b882510ad609640d987bb0eb61dc41738321066a1dfa12cc56b0a9615743d28d5884a305c4033809103661eec12c896712d223f4128832d0eb6359c331882f072e1cda196c9690cd21faa128c9690f7615d4128877112da0cb419a878284b3096449c431b8f7615e419b877084b306cc0b882590cc61cf212cc17104b2354c145425980ce06cc3dd8171012215d43b8832d066a1f14128c7bb0aea1dc455781fb07aa0ffc28b803c836703bc0b8c06704a206ca08bc2590c92190408b813902e109663db852314d619040638d6284a31edc49c8251064235941968335066e2c1433282591261094647b890b04a234f4246425191ee24dc12888f7073224dc47b8331067218da128c31b064a18da0d9c8f700ce02443db87710a4a15e42ba801b0eb606cc49b875b0c7506ce14d8213042a060c6cd81b3083e094457845258e1e242c246cadd12810e66485888b1d0e237c49882ad05e62732033cb371ace019c47b893716aa24ea1a2c56f007a05040a28edf0b4d019e3878939127e019c3ad8473068a25ec4b68b5511ad0d1673480678eb6019c1a28399120a260448d8e3511aa273c2d1439992821d6c033834511ee242c46282a70752168c06a8a4a821b17745ce40678eb60e6449a834500ce02443dc87710ade168c2cf86b919fa154404a8d5b0fc60f3c27b803c80cf02443dc8771068a1d6c2d1859f1262019c2bd8b5d1282100414d8a1b0839019e200829b096612e429286d50e990146028810d00cd0d161a287b909190d161a2848d8b523b621a2c75b01220d141ccc33508010d16151829b07310a8e15183450b9d0a8e26f82a2868b047408b841e8547135c3a64269979a224a048c0910eae24e40488759068a0a8c04887d510ca21e413486c9091a)) (q (ReplayFast.packedGroup 6 0x284c6748c0709961b84433893708062bb2249c0a90bf21c942494411927e104448546d181521e7c49f43b581521eb43cf87a908560ed449f442b8e4a10ac01e469d807a07ec485466587ba1e6a307c8a5061e221a306cc3915e9150e2de8c6e890f02a42fc82730f35104647b8d9111bd0ed647b88df1216364449d43258c1e2c1a054c0a905171c7403342458d6a0c92054c0a91279067648a8927191622ca054c72305161c94306803d015210ac38e8091048a0f9404a879b08aa28f44fc854b0ec60ed40ce848705be0b9418e841103ba052c0c180e30df619b2122c60d05161c9401e80a908561c7412283b50e1e183449a893f11ee237c49c898d1276222c17d8ba11756150c500813f0b461d842d48e4c8a87111c3b08671118a194c1b38ba50f950ed6215808b04d227e43c186d108e109e6049888a848b02a413c419d8b020912054c75d0c1a0a2c392803d076a0674332871d028a27e42388269088e0f941eb870f12e202a20cec75d05161c743878725007a25c40ce809513f20e762238542833b1834145819d0e4a0ed401e869d1402022c3af88f71d0e0e7234ec71d0c1a1c3c4b8828b033a1c941da803d088e1c0413480a98ebe02a2134c08b18b502a63be89350f5e19c432680a912261a7413447af9d7637723bec8fd147223fa380c71d051618343cd8725007a1df43c14543927228e449b43b59df21c04111838919c226dc70f8b8f00150a2e49e872305161ebc392892b076a1c742a1870f126a24c449f88f7007a24e44c6893b0a0e2e840d28aed100e04842c182a706ce1cfc4458307174a27a43e580df02f60d2a2a1c60d0e4a204c1dac28b0f5e2614392871d05af24d4498893f11ee237c01e893902421c3c4c6893b17420ab45d581a504a2150c3e581c5076a01ec16b492b851609e63d787250e3a1c3c4b88939126a24fc47b803d126e24ec2838121165a2ee460386e1143a33ec62b82791d15204e1458de108ab320c3cd428b8e460a2a1cec935121623145e6888a851724c43ae89850c1a1c3c392839d0e3a25c43d7809115a224d401e8939126e242c1f28b2d16b60a2c0db8671088e115417282dd00da0224173857d1116271469f44558f361df4673439d8eba1c74306870f0f5e1c944b8871d11ee237c01e8939126e2d6c3388455073a242c1eb819c89270f74391849300791ebe392860d0e462754708472b87fe060c0f046c581121b122a1c20f0f9601ec2a1469d9c3a239a34dc6a10d46229a2aec55d12ee1a744b4455d941e1ebc45b44fb89f625dc4b4869b125113ee2ae84fb1255177e00385de8abb1a542ae45df88ba363203ec5df00f906664098198873b069439542539a9637a208ac417083a36bc1c68253022a0e72466c95d0d1e248a349c693124e1a6c4b346978d2e249c350896e846b1abc11a469d8d3a22d2292c5251312234a417ce851afa2202206c33308190f7e1ef8e2e8983131c26086248fdb117c217478399ce168c238813f13f11db64a2868512b51d9e1078ba08d8b0c6416f46978d121a3c4944297852e06a410a46938d061a3c4924667889e1a3c604460988323a7420e455d8d42249227dc69712d50bb6477894f05da222a276c16315d5134665882e4864b07541928d3b164d11be27b842d1bb101ae033871d176601aa1cfc4db08890cd648d83af11dd093e18d87bb0aea128c481801880d7019c38f806a821f2a5c498406b80ce1c34268806700d61acc3ab839f0ece1db46c7813b05e101ae035822b09a21d5c0338ee51ace0e7c1d0855d079603ac1ac835d049e06240e7866680d7019c08786b309a2261c29382f11dca009c3ad8757006e0cd4466800b0f0604ec03587670af21922087c4d10eae019c772875b004e13ec01b8335119a002c3c18145079601ac0878573144d043e03384d10eae1d6c772802709da00dc19a88cd00161e0c1d081450276043c035835d1ace182433e846f0fda199e3c6897b123a2dec45d46099ace06dc3c6891d198623c2276c4ed09f715741cf44ed87b62332268c4fb09da3c0c3ab806705e21d6c268455d93c23762276c4ed09f71c7c03344ed8eae019c1cfc49305e31c8401e411789f619f2033c117054617e40338aaf043f1c8c4ea41178eca20bc15182f10bea15ac2ae854b073e045c3dd821f1a8600f41e48608843f17d42a5839f0d2633f42dd8e471b5e087c1a983c70792276c01e816f065b13b4324411785460bc42fa856b0a961d6419689d30d86045a1cfc0eb028a318a196c2a305e217d42ae8cfd0b4e03ac2e382a305e217d42ae8cfd0b4e03ac4f087570bea1d6c1cf42f185460cb417882a313a61c4430487131ded18264c38e0c85e30a8c178832d9b0a274a178c9d30eb21d6c3ab82a30e220cb4389860902e224fc178803d14a6124a0b8c7b70d8a05c2304c711007a124c1d0878d12e50cb61518713065a00f21cfc98718c63bac0728da30c120e7c3338eef0015261e01585bb1b7122e63dd857512060c6c45c497392a223c446b82ed113923362fd849285e324744b688f111ae22ec1b882f1054a2aea437c8fd11fe241c480847912091e8e19b816f12e51da611186fb0db91ae64c389488c1312ec6738e47091a396a279c12907f1124e19a80eb1dd63b040054335806e00e4249432d81d60f6c42f8e4714a10a8e15180ed0c12) (ReplayFast.packedGroup 6 0x103403181630ebe02140d48087039602e416d81ad015203b402b82d685b706a4027840d02c6005c19986b703a600f20d6c1ad05af30f42508a2509aa0a5c01640b9809e005c19980cf00c6021420681630352021c0e5875f016a29b4005845f085a0b5c0d6804f081a005c19980cf00c606a40b180870016117c01e8c5501710b5e05480ed00ae167c6a68c3c839739f42a741a985ae021400b804f016a29b40e580a901da015c0d48295005a14542568e5d094906a616b804f002e29b419980cf015203b402b8063016a084c1ff8183001606a422d8df500590b5e05a80170d6e118c2518515005a082e0d4829507fd072e3af804f002e0ccc067806314da06b40e587610f5d072e19980170536146410983ff0946060c22d800a835b1b0436387ae810b1d7c027840d029a005c53685d1010a2c7c36086c70d6e1b2402b89c70c2226141c8809f8c4e0246166893e810b013c2068163002e0ccc067806314da020c0438e7d002e013c206816314da0212043c19f039600f2042c54d010718540548618809f1d7c02780910116021c041809f0d92015c04280b501e202341998017035a0b5c147826f041614f40cf802d001610ec2588eec85af00f41f6846106fa0d64111822b005a002c21d8404835b0f546a2803c816b0ccc03281691095013e048808b010e02141998017009e06b422e849d1be6021419980b5109605a438040b58666019405780b4835b002c0cf81cb007a118424e84ef1a85013e048808b010e020c04f86c70d8219fc0428333002e013c0578169035a00f4380843b0016067c0e541ad886206b20f0c53d005906b66a28d43141a2b3a027c091013e1b04041808b0d8e021419980171096019405a843b009e067c0e5803d1a8a271a048c333012202240d68065015e1d7c0f082d70a2e147401e83cf01690b5e042809f01221d7c0f086c70d82020c4e389f307a6180c37841e18106027c36480570d8e1b0403682da835b020c04f86c900ae1b1c360808500da0ccc0d6884a8123020c04f86c900ae1b1c360808500da0ccc00b809119ba06b60b7849280af02a402b4091813e1b2436086c7010602140368333002e00e40a28163028e212c03280b5005606b42458475085a07840488b1313e6271a048c9851262026c49a8091073507860a28147006e00e4702806d0c86399c4c2875f03c226b416b41ad828a02d436486c70d8201b40d6804f0876127428e84d7099a399c249c75f05b7261424941ad828a02d40a386c90d821b1c03680090ebe0b6c4c281ad093a352c26b8e6709270e44498839b993e24ca0d6c75f130a00240a28e0500da0e6c53a8e67035a1d7c0f08985006e00e41aa82d785ae24f21c8c95f12c6256c1668ac885b7147424e8a750c8507864c287bf083206b61ae81ac813f020c0428017013e00e4045876103c200246a041e1810a0ccc04f81631096020c044801701730b14484409f810a027c3be89df010a1df40418333002e0a3c1ff8213033e074424980871cf9027e04180850666005c0318065015e078402780b90942116c22e803d013e0a3c53241e18012067c3b08a61007a18fc2308d3e8173013c21d838d005a0a5416d4083810a0ccc00b86b703a6020c01e846309e2128a041c6b70666005c6b48085010605140b1800b1096117c03284a30942135405ac38d096e00b2042c333002e021435b8d69016a00e444c88a5071902d600b8333010a1adc0e981e1016a02e42b885770af600f42318391071a244c40982c692270e3435b81d3007a118c3b08a81013e001c3af8443083e127c28c87be8723021435b801707221b420e9c1d3051e084a452c0830016117c6fa4899816a021435b8333002e35a405c82c70f0600f404181450016105422f881383e619f2368c4630a2a127a1c8c0b5010a1d840f086b70666005c6b480b90ae215dc2bd843b09b6002c24380530ebe0e441638783007a045c0f9871512fd0e461cd855306ba01b42d281ac83c31c74042c085066615dc05c876103c21b443d0839101521ebe49f82cd06a11b4620f8419051e35821c8c7ab13fd078604280a90ae215dc2a9806d06ba0e440d6c1ad129e258c64f8956835b0b343bd4085866602d43b08085035a0b1c1c889c6835b02140d6875f138d021605c8333002e0a6c3638d3707fe060c16d838d033e06b4042800b0ebe10ec4e380170d8e147c368849e810b06b41998017010a1d7c4e386c7033e06b43af89c70536084c13881e085b71e0c109841505b607823c1c03b006e0a3c1098a3108291df619980171096128c250816909aa1c061c68def00591b4619980170da2021c230845d0116002c531803c8da30ccc00b86d104260ffc0c184930e7e02140e8803d08b618fa249c1e1007600dc24946d185361d7c35cc761138d1a7635c89508c7f002c04f85f9833e0734108454387361374116449388ea001c04f44878106058c22c442b964e075469d4411860e0aac69443b589e213f432443259bd6152a093c127024a0b42145c561125102a614580a912790bce179889881531c8c31f83b501520c94392869c864b121c21583ef08221c94192803c885710ac243c0a90bf2121c3cd803d0a8602a21dac72301521ea449d80a90f5a242c05483b50f3e124c47b86d10e4a00f41f2870106020c3446286c511151c06054861d0b06))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb434c430982ce191a043c309010d144e3a885128c2b193430a448b8c9a122a12cc00904b101a62b08a4880c31a043f5400b80c2002a031c063001500fe01f800a800f001c03440f1800e03c2002c00501e1025e00280968133001404c481388c215c42a747ed8f5a1c9433c4335866a2602395c72b11791f6e0208d1087cb1c941f289c0843f087c3eac7a50fc11ebe39286048dff179c47083af1219099620f8265083111c66b388d2885b1e2c2f08c13085909062a585510ad211c209bc16f0aee190a029c3c718c221141c1877f082e10643f184ed048200b451a8d1700a6002c09b86ff0fb60812131c2dd04c619e2343c5370c3a174c3438e1484cb09946e147818202042424f409f811a027a343c0a912a90bae0df82eb0d0e30923bec3cd08311d9e5428d6686770c9c2b98b9b132e0cec4f38766867715cc4cb846d1736052419d47679bb6151c58e472b91820ebc46b429791ca0a5c47041df84de077a38bc13b1b1d03a648d889b11de23544b180e912091c2e0e789ec8b8b17144fe46f191ae25b4483891d10ee22ea047c08f00151b5e0b787bd083d1b5638d8678891b0a4c1ea841c848f137c24682468da3105476686c99b7a0b721c9cb13072635e2356c2931bf119e653781fb0cf11a660b785770c9519ee3da87868cf3180c01e463f8e461c94581803c8c6f231c46485dd0152235a302c6030c09186627e8082853f106420f8265053d1816302803c80bf02ac056804100bd18563408be90e5d13663268651039110d63e68435137511a627b86dc87d70c7451a43d987b232020f5c2830d3207aa01dc03900760fa20a0c35906a605041f5424786aa091c088802c885b178c3b3442584560d621c8c65317310e3e2a485fd06af15341c8854884f309e449e421189fa3762101c54d0a92051c6e842019cea24f208bcadb12f5030e08b80630186002c0e7819f0dae0622061c117058a0804234842d08d6045c3af838f0df60ca438e87210cf219ec01e8211041a058c06182950e161e0426c89d110ca174432189588403045c027875f071e1bec21286d50dae018c162842f0016073c0c441f387960d4a08bc11702c6374208bc329058e1854147820303e6080408b80c90e3a1b5c2a1803d028a04fc1ab859f8b3e09d613a89408c2b0ca420a83a10e3a167e3c68940871f00a4013838f00ca37f4385457f913a0bec478457b8aa2152c23285808adf052457f4543979e372a29fcdaf0796106a206c16f0aee103229ec6470c8a148c2bf4519975a154228ac4c315e913fe054894289e324dc34a893a89db090414f44e98abe2b3226ac319170d11662bb801708b104f60c78001196e0ae40828b608227005c5cd808d156e04f408941a1834207544ca89e1028a0b82258c3331429127e2ab8626892723c456f88e08917354c3394487963e289223ac78b09d219da231c1bf05f21a44339875105a60b3c09886530cee06e43ea807700f631043e58c1f16fd116e29685e7168a2b4c29f44598a461b1c25144498ba2290a210c5750d8630fa129c25312c510162b48a2287ef04742e6439b81161c5a1c8c547028e376216dc56f08ca1acc2a484fd1bb2051c2a641db83b619f216bca41011627720d0c99508d6075435681171b06002c58e81a114f10b0e3dd857512050a5e2ee85d304ef23c405488e284b310a453b4253923623bc4c08cff12ad084e4a080a904172d0449841d3979618dc73741cb8a42099a0d6c8e3075e243a0d4c60118e9060e48088fd15c623fa0aac6e31a0103b64788975037e344205fc449089a267205ac42108ad027e5cd82e105be18042fe8a30810f0fdc1fc827702a902160a3808280ab26541e889e0809f0ccc00b804f052e027c35b81d31ad2015414d8df707fe1c5401e81630192018c05a845f09fd015614b80bf005a005c04f86b70666074c0438063090e00f436884db009e02142bb84630ec2094c27e80550b3e026c0794087852e02fc016809f0666005c35b8d69010e03b422f800a81db027c19980170d6e35a40058085002e027c35b85770ec2094c3f640bf813e1adc105409f8ebe027a05cc9370d0624e204fc761009e005c199809f029a032403180bf088e02e44e3829706660a6c3638d37016a0ffc00484fe8173027c0a680850aee013c0548a3d0f5e0a6c36380b8817f027c0a680850af615c42bb804f017e02a451e818301720a6c07641838d8e03b61c8893d126237c449940b9817206b205fc57b066603b40db89c7053634da04fc0850ae215dc2bd8553066602fc2238761013e0a6c69b81b701db24f449b89e3127102fe3b0808505ae02fc031829704b206a401d85710aee15ec2a9804f0666005c07681cb042606b41ff8183147a0b0c05a87bf15450b5e14b8259035200ec04285710aee15ec2a9804f0666005c3b0870101da072c0158515042606b41ff849f1b76060c2a14297809e0ccc032816908b109663b0804f002e0ccc0b180c9006e02142b885770af6154c07681cb07fe06b416183d109d9072e14d809f813e02a44e341ad8666005c3958212835302142b885770af6154c1998017007a1d84147825901db1b1c02b809e8173013c00b833301920a3c3c182c307fd02d61998017052e02d4016409f87222d1c04f40b5802e147c24f80878876002a042c04f0666005c0678a6d016a) (q (ReplayFast.packedGroup 6 0xe5c32b804317c908ce18288a905de1eba021c2a706ce0afc62b82330696010c5fa812d07421dec08382fd15f61dcc37f8305151e0bbc18388a900ba1fe440380df0b0627dc3d287af91ca236c2588e848f4b222c485809105361c0e3de88c0874f023c01e4397854e0d9c15f877b020e2bec08e8397008e0e9c02e830712790e9e1b3877b18ae132c0be82a70ff21ffc40387d7186208cc5fa896d06960eec2c580de872f0a9c1b382bf0ef6041c62b84cb15f604743aa8397060e01644b58c4d108d0e5e153875518ae0d9c15f877b020e132c17e825d072e2f94119870d0696259c02186550ca62dba1cbc3670ef6041c62b84cb054e30c41cb42fd9276097608e893d05fa05f43968c570dc230141b3877b074e25040c6870301fa19a412e817b18fa2092381cc570dc20d9c3bd84cb180a0a9c3eb86bf059a202c40b88290eaa066c12e804d02f63a521d3c3670ef6315c2658c05054e2bec15f8307020e0e5e3eb86bf0ffe20a41cb42fd86ce04740be872d0ef6315c2658c05054e16cc49e89410fae1afc3f287ff1052063412c8afb057e0c1c1cb425986ce1dec2d98c5709960a9c17e870282fb0d9c153825918ae1dec26586ff0f2627a415d8403047a1f5c35f880b102e20a4485825d00860e9c06f858b0eaa05f45f5865316610e9e01783a7046308c4171425d86ce0a9c1a4866904ba08c23c9c30112151c0e16687548dff047449e425984b21bc6392872303f600f230fc48d0c09045620b8e0302290bfe326894685fb162c5cf817b0cd10966054877304b10b3611e8dcf02f9047608e8941059a1dcc10f8258823b0474166c2cd00cd047608e82cd8eb224dc5aa8bb084b30244565411d969e24e412c82a708f219343aa890b126624ec56587b904160d9c3b982a7056a0d04048858b059a0d2465983a114fa22a408e861f15f5096615383a9150a386c12c8b4f0e1a24e4033864d0de224ca12cca850752386c07e89a709960b8c1538bf506ce096402186bf0fca205c3fe893b13520bf457d82ff00b90bf60bd819b07520ad41a081e317a63aa212cc2bb057e0bf40bd893b0d7e26a412c46f18b161d52359c1fb0b8d05f632c817c8cc70a4c3de816f04e6107230dc02b004e173226fcd23192e2e1a24bc2c708531d840d8442191e20be445d40578d62015a1fbc5050baa18921dac36517b90c9e2b8849d094a119402b42b18ca20ac212cc817033508360ea820c83b3023417281d904b200f2133ce7b1d660b7a12cc56d0aad02b60808105015906b63c5878d0dfe06b2125c51d088212920dac7ef126106ce56588f6824b1acc2ba80bb0a46218c3ac824f0032277422f84a514ea331208ec31b066e05bc20e84191c06092c016811d0232192c43484970039031e1438352818315d425284a308521e9205dc6c30f6e148c06080bb0056137413340bb818204942ba86c30f6e1dc429180bb11e61904063816502d62c7c210803d085221e43818442817703042ba86c30f6e1dc409283270366148c3ab821f0eb229d412c842900ce10841fb80bb018e153432483b50c35030638686c30f6e148c2ba8771024a310c063864b09be1d64331864909f202ec060832703661d5c10f806707ee17340138111036a186c22e86011d9638fa30dc5d10c3603fc3c986f089bf00ac26f82668f27074c3c941258a461edc3618575003210842528429024a1e963ac84428d4b1a9413f86e915491e064d48d668e5702345c382871baa204a166c56b05470b34151870d059a01ac47b893b0eb2359c5aa89368d930f4c18f816f1182106412586c8872f017400083968e2f16b44d045018baa16ac28086248bf329042b884650d5624aa1f3c72b0f190f962d987e4865b17fc2a4832d1b1d087e3d7821f0bf21e943cd82730e1e270401c8716843f1ebc10f87a50bf2240c05487570f3607ec53d8273007a145c1da864113e605b400c85cd09b6127210fc21f0eb61e0413985f90f4a0f941f38b3702763a4463986448f031e943cd45f98e3a15ac49883e50eb215ac3c482130aea15e42fc892512ce239c58b88928bf324e42b587890426087c47b864d1ae6237a2c8cd670ec5033e0468ab91482007203ac52d0bd201d42a0409d802e17e42918577013a1294214806310f6033a2abc60115ed13ce1d984f2868735642a441258052148426d8c348097174c2d6877b047e155c29685410f02127c3aa8591024a012c54683431bc925663de829b0a4635ea2edc5b30bb51d060b387bd0e82148429f48538796214a4aac3231a31250e2a6892b8a92022c108439b88da0e6a489c5f119e1243e3de838d0832105c0b68909853200b2482c5d7148504fe482813f00092416753813f01e1238e3d68a8691ab31ec3c548d39a760b723eac56d0fa923260948160918f0bbc1528132895317b425446798f5a378c33c44b182de1ef425847d5863e027a04cc14501310f961f287d48aab23d42aa88f8918305bc18f841c914b348c60b81d1175905ce14d87ab07a628f44528a4d027205ca452c3d3063a105a3a6c29b0a461b1c37a874c8dcb372c0ea86b11a750db6638873d1379065e372836d032e30dc4d9489987621e3243bc719007921965b2890080ab01544dc481f8e7e37246864113864615c408947e18f3e0f943f047eb903e072221acbd50cba196c0c784348d03) (ReplayFast.packedGroup 6 0x29c02682bf088e11940d780af0ec2369c444854b089223da0d7c04308ca111c02681690152237c027832b064e0e3401682c7035e0d8e47b8da713562222193c04308ca111c3b2804d02d215c446f804f0a3e0d8c2e8854b016e0c9c26784db1c510d8e054876111ee369c5218888857f08d40268571057e147c251834b816e153215fc1690ae20cac1c685cf005a0afc16381a30a9a02dc6ad80791602128215fc571049b02bc2a6404d82c608940268edb037508961be845d08c200f41e4829d06a6089478840a7808601f405381bb8ae21522053c0430ebe02a423286b880fb010c76d85d101521d7c3b287bf11be0cac03e80a90696250203ec37d0efd010e3af82a111be010c054804f065602841f7824d01220afc1ab8265072e0e841ea83d7007a23dc271872d0eca2614105847714421c546c98cc100fa06ec107885d06c6008408080a686c71f9c1b18626837706ec0e288b2872f02a4132835d0f56106420b8163052621da1abc7ab01520cac1be8a05079a0d5c3f1841702c60a64078800500c6125a15fc765130a02a404883ef12760afc1cb88f706fa0f341a98261082a0534313893484c309842764397926202a41b142bf96920afa1b1c9330ba624d215fc26501221d944c2820b127e301c1b589310a822d2c49a426581223b72126c04f065605bc2bb87ad057e09341ae838d0a3a1a042d48edc849b02a414f8265049a106430d8e410c0a19121abc37d0ef9010e021834d963225021a5ca4311ed0cb61d08b588087010c4a082fd836a1e2a021c8df067205bc17e8577065a237c176875f069600f428b8643127e391c2d4803d0eee1b7c25c840700863c4a1a5c38d10a60ce647b89ab12810cb617e88df02de15dc176894106560e341778313935623da095c347069a03ec095404d86fa013217ec32b0bee17ec01e816f0ba2237c4a08a4305fa0df447b42fd91ee0bbe1e4835304c21052176c51d0b76190a150ced305410b8e50b8418857f1eb40b7861f1de9093620f824d053d0a8e30d829e8543013c454422782de0cac32282270d3217f428e803d071a264214bc5231c02198c5d642918e3600f212ec6a11529068618e81a084b31cfc4ee42538d6e11942b8894284671eb436a86c8846317f460b42278c02213210ace2b1261083631b88ca83a700dc01c80c7028106b63ab893c81d3026c07441a993560a5c3c5411d91ee04746b340e98d6a06a4386871f035a0d5c2b5857301d106b6122871d035a25020d4c7570e3a09146b38759041a06a438689411276074c035822683a723dc0e9811d05d906a610687210d6a11ac23682db007a006c38680e90c0215ac0d48d770272073c6c7876b054103a6122871d0eae1d6c49d875901d2024410a825281d301ac0748e9105461dea106c2450e3a1c8435a83390419089e1138957123623bc625894e841b2504386871f007a08340d64227921626a449b42159aae1dda0d6c1ad00d63c62106c7570ae6022c3b881a90f8508160488a8484071b844ad41ab97fe00520c6c5ff0e5237b20bec7ad065904de0b7831d0aee1b042068017109606ac044824b005a046408d8783007a145c58f8136825b1f8c09f4115812a3742083c46b0405037e6528284814f3234313405786561b5a026c22907920d4a021c4bb040a396c723400d82fa2504021804d06ce00343bd82b5167e029c11382ee808701341b3800d0ef6078c02187930805010e62b83670ef6132c021823d054e1f5c166880b01bd013608e800d18ae0d9c3bd84cb008608f412e82a712320ea41718e1b02f603f435f887500ae1d542c5804c80af08f4668400d84ba0034083804306ce315c3bd823d0996015c08a82e302f62fbc62b83670ef6132c021823d0fca0a9c1668259009a1d5208ac04318ae0d9c3bd84cb047a041c00680570fae20dc3ff811d01420fbc15383b706c60b341898de680af047412e897706ce1dcc15382b5068203d42db80fd080625841a482e70f7a05bc1d08608801b041c1f780430316097408e8367054e315c3bd86df047a132c17e812d0b6e16cc07e8403044e0d2433482e711520e840bd829b04661c0c4a98057170e08541ff8115128a0034491898b119a06344ad819b0cda205c2188859191d04b662b83670ef6132c021823d054e1f5c405820d014e078c16680df8eaa0a44026800102f60d1c1a583bb01bd01360218c57047a0d9c3bd84cb0d7e20a43eb880b054e2f7402680df005e04b4118420d844e0afa0c6c23d0cb22f743aa88290a6214bc001410784ba04741b3810712ee225c0c682910419041e08386ff014e078c1cb829106ce083444743978dfe160c1b3888b041b0c1c5d28c5706ce1dec2658043047a0974153830700b61f5c35f886717ca202c414818f17ba102406f4115863a0832083c6ff022a1c441b3877306821dec113810705df100c15f41078f7a0ad41738e85020e22a215fc04306ce1dec62b84cb047a18741488866844f010c62b823d06ce1dec265825d044d045630e804304ba0d9c37f8c570ef6132c11e8115044f089c182840317c9045608e811510fe0a4402b888e8523010c62b823d06ce1dec265825907c904560218c57047a0d9c3bd84cb054e0c1c02d886704b21f92083c29b179e107408a816712b200f400d829080870a9c1b382bf04ba315c3bd84cb020e))) (q (q (ReplayFast.packedGroup 6 0x27fc09d816d1462078215fc3751d550a8e37385148543057c1fe429f861e2ef214bc16f06320df41e384190f7a1b42020c2f5054a0aec6448aef08961f9402088ac84d7019c59b424f8ba6127a105c2a5175d07f601a883083bf0ccc0fe41b5862a148428d8bcf121d06c63418ce5190e2792033c759043e250449c806712161dcc4e381b1036a072e52e88de836b1edc10f8941196a154c2ba856b123e24c410581b5151106c610f893700ce24cc0c485b10b66250449c890b11521cdc4308a8d034f12a42f5820e83132a144854119875e237a069c5e70c9a302439b89ef19da163c22981a6800f15e4033801d066e21a418d816f01a2034c0a38119000e2e2a09fc04105a1049601581ca81a7034c3a386490c36046c63441198f6e15e418d816f066e034408c81250c72051c20e874b1c01049619b816f0f6e06c43d141198af205bc19b80d110d21edc01c851b0f46380432584f509f20e7c08d842f1a2a21ea060c03d0a3617f4771400782de023414986d7083a21b408c81df04d606240038078814f1b0c29180a705861dbc09280190bfa18040608bc0824b1b0c29181250ede093c27c88b88183030401e84dd10f104b619083c7025a0b7c16e8381027e3b041ec81dc85231e6c6b68618851b1e9c19086651b5628d427e8d48824b0b0c092422f949e083c11741ab835602aa132c587083106be0d7895e8007000c3f5425587222b62128c91705ea23aa126c9230eda2572124c00d11ed090e4a7894712961a745b284fe846b1cfc2e3422795ba243204ec6c7013904b61908a35078e04b46eb422584a22a32065c1651ae2032a0ddc9fd0cf506c6356803c834f069c25341af8d0e252a0d3c8211331061616c8e3e82e3054c65f4117994a1cc2079c19106ee2fca066c10910cd02f62cb8593173e16bc3f240bb967a22dc12a88ec81631f2449c40af85fe252203bc07705ee0b52053c17110c602ea04cc2e101320b7203ecbd912e901363bb81170dc21d12021c043009a2ecc23281ba809b010c026816f0ae201f42fa82ed071a08946ef407d809a1d7c021832b014e01f41be80b10f5a1ae2053c571052d01f6021804d0ebe15c446f82a1009e01f41c680a7015e1d8405887ad128221bc1b18b8316e902c63af816f0ae2013c19582a3044d02be2b8862f0c66089a053c8df008601340b78827067101f6026804302de15c428e882700fa2ecc321407d91be010c026816f0a3a209c3b28571009e136c3b086cd137e0d8a026c07d0ebe01341ae826480fb01343af80430ae2237c027832b00fa02bc16380a7088e119422e846100c61d8406680bd0162152c079818501fe184c1b14185807a185c3d5848c81e700ac3b2829f0f7e184c76540cd9d96058c04580d0814f0cac05782c700fa00ac021875f0ae2013c3b281af0a92153405880cd0ec234fc0798dd5014d03ce14f87950f7d033621d8df3093902be03e802b009e10a407982c5009a010c2b8832b019a2db405740cd82c6022c06640f3830a069c03e8029009a010c2b888df009e15241348d43134a111c002803d06b21c941b140b78e320a42057c4fd0c2d01f602680430ae201f405b80af01e606c40b1861706962c7a0d8c0af008615c42a680f3015e010c026807d016e15c4027832b0116185c58f84ef0162126c16381b106560b1c02680270492090c09f841506b238e2079c0af0376010a057c043009a01f405b875f0ae2237c027832b0eca111c232845d08c203cc11a8169005a152c057807903460b1a11ac76506561d841b1854b011600f41e48419082a0a4c3df40f38656185c2a381630292033420c841500ca24243df40b78ae20cac11a86111656184c1ea824d02d200b414684170f5614a405b845d0a8e0f7c07982bf017a12943b08442857f0b1c0d18e3e816f15c42a680b7090d093659583d50c2215c4027832b083210543d5828d0a5200b403280cd058e151c24d81b18ec2344c0d842358ae2013c195854904d2177c2a58461007a1d8438d83d5088614a425280b7082a0a3462e407d808615c4027876500fa05a40b1802d046a0afc2a4824d08c20a4215fc169005a0cac595828d07aa1e5420b423582c601343af80430ae2013c1958765046a25043df824d0ba2185c3c78461074206bc1248416849b06ec2328cea846b058c026804311be013c19586af0d760a6439c8417046a185c01e81bb0792111c1b1423588c213f40dd41af849a0b1a03ec75f008615c4195876500fa1174230848f035e0344069808b00ca00f4016828d0346105420f8e4107aa1d0c3df407d8ebe010c2b885490656174403e8b2b07aa1e5420c407d80fa0cb4053c4190e92105203ec76512821efc171404d86560134053838d008615c41128235057e00f42a4807d052609cc20a42bf8ae2181c2a442358116182c2a742258152010c46f804f088e11943b0836310a60892053c04d0ebe1d9405480430ae2237c027832b0056029c3df807d053e0df42a4844708ca0afa0d7c06300f20332053c02b008615c41958765046a147c053837d10a60bbc1128edb0936136c6d040a780860b5c28f8765046a02a4021857111be013c19580a7019a06bc24d8447057f1d841b141af8052356c26784db0b49029e28f8765046a02a42b8876106c6111c25180b10a9901363af87650152010c2b888df009e) (ReplayFast.packedGroup 6 0xc92142c50d050a15121cdc7b509ba1e1a161c9430736152a0ccc29b0e121ecc161400b81ca109408f800b0976145a06fc2370fe2037c6658437105a19440cc86608a7b14f401e4395897228aa161c39503bd09de20382c30f1609da2c3c5590b0712e411cc4ef145507f62f185e10e6608e465281fd01bd16062598a2a8afb058c2e3457b945a102460987e68af312cc28b857581d6171a2b9c0e50a2d10e6346868908710bf617e8307111915c678183548ad71374515455d9cf629e416f446b89fe145216bc2d70f3510be235842e8ab3103c26f802c8a9f03ac27885148a37146c27786468a7f1af43de829b02ce28fc29f4547871a148477145418bae07fa002c0f1000a018a29ec0eb06a9143e3d98ef289070bac2a4447f89ea136c01e4457812a11ba0a9c15902a626f2226c69b116a1a9c49443979122348444642d98116370213dc45710a221543e681c10fb101ae1cb82d8802314342b0850f0e5e1ccc13d847f089a14f42ec8ad70fbe120c035815b17ce0042241c62d1a0e16bc65f447f8a1a1ccc13d82390a1e1584241847f17ce31fc034862d0bb217542d789bc8a7b14343158b9300d505f62b6817c8a630c1c47b800d113514be35788d28a531cc426287328a4b100c01e426f9a4609bc26a40bf8d1602fa131c31504c504f6154813c84cb16dc13244c1878e1302013c0270ed1147e2c185cc800b160c00240f18b0603c228ec5830b91145e2d289328a2b168c49944ff9e2224ca25ac4b5126513ee2e1893289f3166c49940e381c624ca072c0e5126503ae075893289ef170449944f58c1624ca278c5fb126513be2fb893289db17d449944df8b7e24ca26ec5bd126512e625c893289b7181c49944ad895a24ca25dc4bb126512ce2598932899f002423581da89830c7c368422182ee08820cbc301032d0b6e36582da84ab0954179429f8d4e0a7a19cc30f0671127e3538c2683e70c6426f41d383e6074a04ec319013905ce24f817287271ed41c943cf879e35aa196cbcf06590ba61748cf689470c5464c44a18f6a1d3224fc7ab0da912761948700813f15b404f44038ad235fa128c2510805126e278812c82af055c0964471932611c2247c5a1126512363c988c4890f169c499432387b60b7a170cee51265074660b8bad03a2023419182e081d31a24339407980f203a2003c0070a4902ee00380ba8903001c2ae446f800e15ea236c0070a79118600384fa88ab001c4e44201800e080213cc00704f1114e0038454869f001c1a74207800e081a225c0071d251126003887c8887001c2ac433f800e0cfa21dc0070f8110e600388b68853001c48c440d800e15f219ec0070679101e00388ec8807001c4bb433b800e1efa190c0070ec50c0e00387c685fb001c4a642f3800e2612175c0070b010b6e003896a8523001c369428d800e1b3a135c00712e1012e326804a84cb05643134255800e09e40898ed080972d34375804a848b179412a421f855a14b451d4171800e334c47682f3123104b6003893c817b02f44b1411d927624dc59288a881d3002c71f40bd800e25f44a78983193d02a6132841c814f0f4c148879b05ba09c459540078eae24fc003811c812302a4499406b82b205c2033c0bd0b56164a003c75900d62cdc003809b00ce03a4003c06b166e24dc00389390e1a24ec04887bb0f02242a048c937000e24e438f872101221d6c01e8b370e1a24ec37088c513521de4485835d03e502460358b37000e24e4390871f007a24dc386893b0dc209843ad88c513521de4485835d1e063062003c06b166e19bc003806780ce359a003c06b0eae087c4a08e690f6e24dc454812d0cde237c3ad80a7118a001c48f888b001e0baa035c06b0eae24fc048809b115209143ac89370eb623142e5893b0e1e2ea2122c75900d624cc3ab893f126a24e449b870d0b3a2d32102cca1126102463ab893f121601ac048876683db270c63b412d80d60814485828d1282359c12288a9169e1d6c53e812d064236ac0db82fd06760b6c445891f0606003c34f81ec840b04b43ab8b4f1ace24fc4d48bb0825b1d5c49f806b1ace04b44858067040904b63ab8759048a01ac14689c70f7204b2122c75700d624fc04d824501221d9c48542458eb62314122826a87ff165c31085948283335c36e814109ee031a19bc30118a506160ca8c5115660ae4082c10502a9039e62082ab066d03160468b9b0aa211ac58a8b8705ca2c74062818501ce18ea09fcd071d610116022813e83e31a8c0f843e5898210e21efc2ab0fa10f5e38f8bcf13710f5638f8f02868b0e0c3d083450c32050c3cc43c58ce619dc3298456850b08e4142439f84be295a05bc0b7072f1c6c59540b78f56332405b436382160db205fc75105520aac44c80bf0ce10d2e227820f1946120219cc56714e50cde2988754865b0c7c13343278f7a1fa40dd406f96ea31b4037899e86371ed43c3864702da26ba17fc29b0652105a0fdc72903f61c9a080c1010c590bde5d68c1685df097c33b42ed85361b5a171c3ad13310abe67d82af059d0b663ce82d78e320f8a16ac6550fa106260c4893e85a31aac2328095180210f4237842e858b00d41e242c38b5a2b1a0ffcb1b0c4a1ddc3bd8bc3098a36920f0cc450c1d07160e283ab059d05e614086730fca05e463e413b8a3614843de81ff071a)) (q (ReplayFast.packedGroup 6 0x10654688070f9603745968a3908a2108c65f820f07fe097c1fd40218ebe000c02380af11be231415280931da2242c17982790aa61c3c2468091126a24dc24d893b032e07b40588939038a0aec29a853300ce0914020802102b204f45cf87cd15ae096c13d40678b0a162c2c4817f027a019a15dc8c5054a154c13c82f31da207b4180427b8a0a18a2122c3ad18f201b44fd867080830a940e2893b032e24d45dc8b0f1376096c31480410e6507b623282d90a9902be387848d118a024438e80ae82a70e4416a8754815f09ac49a890b11be24dc058893912760a94008875502a614b42ea85d904f501061f983f50081000e09680470fc2011c3cf875f118a1e2414680030aa60aec1a1821301622d5c47b4003851a1d7c02388c5091a02443c4870f04d60aec58280031b6a07b41ce856e8007084c1f28755015e000c47389671c3a0912001c6510c9e193448a88e911fe0d7c1d1800316150c06058875485771e7c392860507c2270a146c71d008d096e2ea830081b7180c30283e31b89000e156843510e60d2406d8002816b07644a040479282011c05a81d9972224d207cc8df05ea242a05ac0b501f210a4146825b03b223dc5ce8940851b03e44a0834f0f1e096e07c8941085202d42e8825b051a2b7447b428d8aea36b46878b7884b7174409140f99216250405a81e501f207641d488f681f302d40f281d9008e24d447b878f0bc2178c44c8035105203e45be41d98aea076427b857883b30f646d6835506b20f6c111803d005a12e427d857283630d6427d84f71821049649a890b19fe237a091c4f70b0102d605a81ac818b1b642b940b58eba242c05a826b008e25043af89351276123449b8939118a266c52e8bb9032e2b8c46f84470f1617442f085e30aa21154036808d1116056c4d18cbf137a0ec41fd40b5921602d40238941172a297446f899b17221c8438f847f007a031422b40b5926a011e0968941008e02d207cc2a706be1fcc54740478eba1d7c48588c5091a24dc38680b101f223dc1d482a706be2a3c5ab8b9d17f2321c02340f98eba03e42a986f50f621e341d08db716261e1c6d6838b0a4230d432581650b8d03e63af88c5091a242c49b870d127202c409288f707520a9c1af8a8f173a2d5c0d88bf9008f0d1c15d818f008e163407c8122824b24dc3af88c5091a242c38689390d0602c437a87b10682076438984a90bd622643c6820f13322b5c1d0882b104236dc589878706ba36b409287550b4e0ae2092c521097a24dc485872d05560f7c22d8931175a3b3c323891f024a053421981e31532096a092c28d024907964a081cb8396242a08ac7b109ba13b42aa85151d9e33f408a85510ada30a20ecc6f50f6213742bc81e4816b1d7405a41d19b2a23ac45a849112dd060e5cb80e8816b06b405a875f0919060645181d1110902d605a890a82ab0d041c485eb0f1a1e2c09a839e816b02d44a0411589da1522073c1150e422eb205fc4ed0a9502d605a80bf01ce3c642b48add0f16174408a8ae50305045608a8404816b25040738389017e0e3c49d81d9039624dc16488990bd612a429b84770ebe2b5c4f5881d016224e446280e915c6055405a8ac103010766073875f0396294c0ec438f8ad219fc1358465071d0fe61fd8d0507f1039e073894088571adc21540e781ce2e52212c5d10729071e29485be81cf039c4854185896613820c0c181038d039e24d893712621d7c4628adf197616ac058893901ce19c20aac20f030a336c67d81551925039e3c588990a76039a05fc0bf02590e2626e842509da14541ca8389044603ac66a803c817f2504485875d0f1a24ec2e183af07620ecc1d088df0ebe231424681d9126e065c48f8461127202c44fa848b017e16f44cc820f030a26ec66d836f19250766390871f0aba00f40ec833f012a282a2e4c7210e3e17042d045c3923e24dc4988b950d0a2b7c49c85ab8b561c8438f85c189e200f22dfcc1b0e6516ae26e85a18e421c7c2cec03d01d614522b5c30d11520744445442589da13742b584b3097636b4016846b01ca10922aac4ed0ad5142e2aa88fe87bf0aa41ef4435874a302a0bdc4351331035e1af82a707221d5454782bb17f20d1c29a858d01ae162c0bd8ab10fa61ffc6e643b5854e2e7c5b48825076a1f921f2c94b12de23ac2d0824482a71a540cb82a5038a1d541c881530b5616bc2c4858b0fca019c424818f07ca197a0a9c6270c4a0fdc285815284f71a5415283910eaa14d413d859c82ab0dbc0aa45bd8dc62a822ddc0a1067d039e61680e68b4f063c5cf45a59186159c44045a387b6052a1a1c5ff0685168674489008b3b267c4f14239896a08e21a1c3430a95043618588af1156043445141cd923a0c2c45d4099839a02621d5c04500b90c062ec899885c70eac17140418602321402041db8d5611940ed459b881e15641c682990cd6107a2cbc27307d911a623484f885e31c7c25985171456050c17844f98446396c78184f9153514f61c187210e3e3c0c29e451d8122147427043258ada1c8419244e78ada0c9225bcb330f16139c3c641cf839e3b1a10bc29506fe088c10b426d82de161c781826d06fe12da136c16f0ab209b42598daf001600b2136c26d007a13c451545878972009c2c34593806617ca21bc7210e3e3c0c01e8163011603ac0a54325975a) (ReplayFast.packedGroup 6 0x7c423e8192822b042432e817f0476219a075c9bb0fca203c3fe88c900bd039e4cc8a4f03f103762a283c481af00cc65281c6816f224464d88fa816b023462a82f6815f310451c40858c9a23541b6406f9d9e1c4c5d6404780060c82022ca2b097611aa020c4bb085d00fe2768c0c8043153c42f855880071d743af808500de22a40d680af126e000c01f804111ee008435987b500de2df40ca80470b8a2c4c14c866b083e106c1d08273016a237c71c833d09ce028405282a715f60af41b2804500ba1fe46268b56816b000c58982990b8a1ed4335841b07a2171a023c003008223dc15381950dea1ed402340af80de03dc5be403f8ebe04b401f806f015e024420086f500060e0c2ba81b10a1d02be01f870f128224d405a80a5007e000c05783830dea143c2d48c6a816b00fc05b80b4815f1004037c75d00de26c4042406f810a1c3449c80af010a1d7c386806f01ae008406e80418e22010206ec0a502b1008626e80210b8d035e001875f015e01bc06b80a501362c1451d80ea81af01bc05780d701cd02be0428003063a0a6c3d985c707a2126420e406f8ebe1d7404280b71282021403780af03b2000c199829b0f661c4c23f812313fa15f420f40af810a02bc001829b0d8e1ecc38389fd0dea331c2e38a71177e1222057c085016e250403782eb015e021408a871308fe152c78580dc822b0764037c08500de000c0b78199066615b41c98705037502de05b800280df021400184a1015e0a6c359817b022a01bc4a0417b80060a6c3d9831d024f171c0b383d1083901be0d686930162171c00181570dea1ecc01c81670c0201041938b0511ee17143aa841b0a660e8448f88df1272222c51089f500dd03ae4ad88e7120a23f2057c70d0109029e2b480ae810b06b43af803f8eba029c0758003007e049c56887a107a613f43f6863f010a24dc2408a911271029e001803f024e19e400187a1063a029a093c0eb007e049c3788002824f00fc00187a10f12049c109834502b32c1418041278e461c94595818681d71c7401fc03f1281031609386b708ca13d4108403f8eba00fa035c4f90972009a01fc93b0ebe00fa034c71f00c32f3c133403f926e0184062803f000603ac0358bfd00d2078c1f788c5145a304c2048ad713d6083c4158695127202c43c58ae3050a2d9c5ab4069863e02841f78955085624c448f85dd00d22af42bd406b818a03ac47b8b9100d503ae01f893480c3018449b406b80060f1c4228db718c208a40354061807e03140018061126a390c1e388451b6e31841148b9100d703ac072803d005a13f4091406180c2222c18388c480c30314001806b07ae078c16488f71116231449c8a9318261a54030864d0f1a213c46a8b710776336c3718cfa818b237c0628312827b14340fe40d780060e0c06b410588fe0412062c8df0f1600fc09e89350bae22a40628939016225e20aac07514ad04f6035821c824f1c2c5eb8dd1185235dc083c4bb090d035e06b8cd7020a11fc07f8618820b0e542ce40e7835223da06ec5490a9633f4614848681af000c27d84f7135e00b41118468818b14f400140af8aae1492049ced51151010600187b51e0636dc6308b13008101ae04d8002807f1d7401f405384be0a7a01fc941007e24da020c0411e0d00fe0018053007e01ac164875f07de24e43c68dff074206dc0aa8a7f1c8501ae05780030162237c49c89d71356024a01fc93700a600fc073800307ae1f54164875f07de222c4548a7d123e1f140aa8e42807f24ec035875f02ae17ac46f88c516660a944638ad7041e00fc3a78b9f031e32dc15c8105136500fe03580030ebe17ac46f88c5118e2ccc4cc82a50eaa2f544d588f707060f540628b8f0ad2041c01f40c580060e0c04d83d5171e0a44267803e815f0e3c230406b800613742aa84ed018a12cc606852713fa0c6a029c94100d602bc00187b500a623dc06e875f01ad0376001875f014a231426e8021018a12ac1e7803c81af23140588b56818b13742c1405380060e0c1e3884500a631845c7831f063a08a40ee84d0815f000c05788df014a26ac26e88f707060e6c4d780e5018902be001875f118a02c446f893916ae25e4049c8f7013622a2035c94100d601fe56f893080d713746e880218042000a023caab0f0d0106001838307961e1c1aa80e1135d008627881230a2a06ec07189ae80231f3400840158bb2049c31340119002266403f820a80071d740968003008e1d7c462848d0042004413c82f312160954035808d126e29f4454893b151e07ac57c88f68023000c3af848d051a00841648047118a02443c48935121624dc05889390d0601043a98213066e01ac49d801100ce00540ac85af190a0dbc31383f707320ae42c6825b058a063c40c8bdc802b011c048890b0ebe23143c482130ea60cdc2998683002a23dc54780d7074a063c5cf83b50a022b5a00ac04700d624ec3af8bb913760052020c0470e1e24dc14689390d0602c4001890b126a1d7c24680210592011c46280910f1224ec02081590b5e32141b7862707ee0e642ec8b5705890106023875f118a000c246828d126a0104485401587ba242c3ee8b2d036e3494172806d011a222c19f815b0156078c00a4041927624dc04889390d06065c058875516ae0aac02080678242270a020cc2d00821b8c2808c5902f5)))) (q (q (q (ReplayFast.packedGroup 6 0x22cc152800d13e21ddc0c380f311fe1b7c0018983129200545a8824e80071c941e68b2b0e46270c0b1808b04d2052c6df8cfd0a56291400180e1004e00b2008c3ef064e0bbc0508101118a0cec04885ad0f1202ec3bb877b030e1ba41bc83670022260c35f80251086215419183f70872238445582a5037e392400a83c5078618c42a24011864e0bbc05d83ef0142040446280910b5a0cec21c877b06ce0de43bb86e9030e14dc00983f7004a1f944dd885b11be0a945d58391002a2e7c0088049894e26642ca8049175d004e3c4856111be0a9435f87e510861f7c00988a9037e39245bf819505a504065fe8941126a007c0e48471119e22f4468889f14321e2c3c681bf0bc617841de8ad7133227ac5f889cd066a0f144dd850d0b6e04043bd41c9817607241a38a19066d0d1e47488b3054a2ccc4f880f3095e0d16516856313790cde21c878d0f16178c2f0863d180a273419a80dd10090cd62f085e30ac2188c69381fd15ae295c0df89eb0789072605d801f12de23ac45a8691054a06fc72480f313e20efc1de847515ae1f9c4cc87970fbe26ec0f781c9027d0bbe177893512820cd464d833704190cee00f893a866f326c4c1863d01420fbc1938337180a0cec1a1ca1912910cee51684390f1628644e685e3115620140128b73037a215428683c4866f007c0974335803e2504193878d14320e845c48e268647174c5a58d20832326ec3f8819085df1cfc4e142df91fa219447d420d841a1e2a14fc44f05dd007e09688c5003e12340fc80f70413026c12441f5930623e474f866711e9069e28384090109028e2d68934803f1c3c00f405d88ba082201bc50b11f5008603f8940803f1c340968021053e028c02388c5003e2502010c941118a069c2e3829f05b2008405181f90c3a00dc0e5805d0b760c8201bc0370072011c35e81cb121602541ed89a705be0b9436f81f50a32291433641a783f22314051829f0042069c4854321812a0c8a0d3c5690a46176c54289a71132069c2d485b1151a3424389814d175a190a02ec90b11520dc43bd85b1113212a402e8198853f2504462802106420a7c0d6c939126206b448f429f86420b6401080a30b8e0f2c300829f03f2011c29f81670f7a195c39685db12720cd43a08aa8866b080448f88a911161a3c3bd877706ee2f9426484c517750a7e30081670f7a15b40458ee30c8a052c2908111053d0c8601085c7014601fc143c1670f7a148c30085690c91059647f88f9035a23d2010c70d0146011c16c816512820c842148a5d080e15d42c38713050e008401e4241888210f46d78dd31d42039476284fe82cb250446280a3008e0b641908241003f07e432b861d0e5a242c00f893081130f6401e84f102ca02242d142418b0e15d42768515090e156425d82230b8e38241204321808e028c16c86f30b8e153c207806b0ab10bce2768583145633f42a880951b5108f6348868f114d0626006890682bb36bc016821b018d028e38680a282b70bcc76885f904f1028e09689410146011c32b872d02b624d2051c94103122ff41f7872d118a07e449a893911ee22a4348863d145a08f419088df1caa2ccc46380f31a22083c5468797101a16d40f787771a0e028c0ae432197220c8211ec935145a22a434881f907de0bcc13c85650ac2326c46f8e551666231c079820f0f2e34720c4c941126a1cb402383270cae056e46281f912160624707863d145a0dc444c8d030b6a083c5f287f919de08f40ad8d2a864f026c16c4321878e15d41ad86db063707ac3c543138ba20bda181c31d078e0a9c6e9843f10e10bde2ba82eb890e12e42b842d9918a23dc00681f884f71c8c4ea8b6d04f50b561e38c9b1bae0d4c5ae826108350b1639082c18eee2d3415dc5a902090a9e1f583cf14f1000e001851c853f000c28f4291800614c205ec0030179062600181888487000c121428d80061642142c003066909f6001835084f7000c229427380061aa2133c003138d096e0018e18848b000c7304237800638d210ec00308750866001833a8423000c48d420b80060c0a0fcc003127d07c6001892c83db000c4a7415f8006173a06ec7e5194a097c4f580dc803f2a144d384cb001a1e345ef8cbb113226641078821104620f440686ef003e342411e85b902be10442af845a83d7174424341dd8aea0d5414e8f0308fe076625c84868393158400941c58d06342c638864d06d200d409483b303ce1f3c1fc40358d06193446a8d0b010a00d41ba88310a221dea0ddc1b106d632aa0d8c10b0d06193446a8c7106da2dc465441ad8ab633d20d4c54f0b8d06660d38cad151905560aa8ca0832f1d4c159891318821f644cc841310b6109c3e6419582620f0a0c9c4c30e5d064625b8732831f23e465c88e0830f1b9c2d8877682ff179c274417b801a24020acc91114ba2392099c721020904be4af8a19129504ae0018efa80bb007c0c8827d17020b041fe82ab02be1fec02e41158eea04ba073cac90dc21de40848b330d2a16c409589bb022a12a4073412b8dc21a5411b8730822b26ec41d881b076e34b459982af0391008e08486e1022a1d44328813301ce202440c8839104616e4011821906f60edc0958b7481d7159c00780ea82472b243708779021217ac6078b650b62048c41d8a8d113212a410741238d2a08ec13f86610e6a) (ReplayFast.packedGroup 6 0x2374286802504ed002e00f895f11d6002c45a863d01e612bc599801280f7028400f8001193602dc75488a30d462f2447a850d0f1600965b985e300d5000e46289410006011c19d802500bb231c02e406b980a18f41a2405d96663014541834512690096602800d0002068447288d9110618f451685651722009446e86a10a1a349c0a885e3133201744dd402583420312001c0031281002e145895e80070004129804703420fbc0068003180a002c350892311ba23d4516863d095e2ccc4cc89bb0e421b9c160400b84a6078c00588c716660092024c5eb030e26f2012ca83180a02840ad8935002728b440287e7027d002e47288dd0a1a07f413b40038002003400f895f12022e44390847f086d00060fc80030002055c009800b0fda25d2005c013000600040ab88cf01ee0c1c44a80b51292011c00688ff15be002a009c8c500020124000801302ae000c00687ed120d004e0098001060e0c140ab8003004a01ac07b800d052204dc0b2406b801a0602012c789003e0092009c0010026012604d80f6802702440098188806713b460b40138122000419d868902ae000c00f8013004a00cc3c585f10bde03dc16483ef001a0a4409b878d11ea0a7c52b4033801a23e2012c00d08e5004e0ab800309da305c148400180022312008c0c70ab2103c123806a800324e400880a70682011c32b833b000618741f78689180a00940c385db0066012454687e510ae036429681a507be054c3aa80310136000428986f10925000600087e507be1f5c3ff86bf102e26ec41f88a10336004c03d80e1140d03661f7861d068200cc06c40e187562ebc1e140d98de22542024c3ef0c3a011c32b834100661fb44a040318a5a00c42f480d9174d00ce2ed8689030e30143c685eb0f1604d44dd8a8d0d7e1f9441f8999100e215c40b8b33022e070412f8049173e03a40cd87510ca60ae415e84a702290096048894101aa0cec00880a700061e3401288a908c624c2012c3410c3a0fbc454878b026a1a2401289f112621d441558bdf034a060a012c78b026a301401289bb12621b9c5ef811714ad00963c58135107e03841e0825f1686035a008c00306760394008802511d2029c0788975054a061c2f589f1180a2ccc46389bc8023000c05380f101ca009429b8341067618741f78689030e30142ed809b020222ec07688f1037e26ec15282cf107e214409883c3006618c45bf867700220f12080c5db180a061c2f5878b0bda040459989bc820322844dd883f009103c61e68c2a81cb24e40018091004a0cec06a89410d1214dc30e878d0f1604d472a88df08ea0ef43fb40d58136029a012c939014e326c00180470fda0b241a08657067618741f78c05013600942ed818712821a243c685eb0f1617b452b81c104be03a43298a8d0fea0124009887e804b000c19d80a701361fb40128940818f13b428a80e5020a16042c1815c804b13b43448c9b0f1a1e2c45480c719360b241a083ef004a0352070c135107e21ac2c983c081ab04d4445891f001e2dfc60a8a56818f13b40128200814f092446240498d121e343c585ed0782349c0de80d716fe11ec33b402794ae1e32012ca291652100c053844708ba08a46008ac3018e19c40c5835d186d002e199816f04da1bf437d85590702002a00ac5f107761e3a009c6bf0fca205c06a400383f224d4462893907de000c013832701c202442d6833b105e10e40c387770ef61ba41bc836700260fdc01287e51376216c46f82a517560e4400a8b9f00921f42009c43907de159400940e1867620bc4a08bfd068e02ec21c878b0f1a0a942f185e1077a27c44cc8c05139a26ea06ac19b08221f4203ac6890f1a03844e683bd0321017625e85b51b5e1ddc36f84c5042e189401685d101ca0baa013c003004e23141e9805d126a024400f85ad00ea110c00687170c7a2d343bd835d01aa1b9c5468807126203765238c9f16a6093a06ac0910b5a05ec4a58a3301aa291a03ac0910b5a1dec1ae80dd171e325465389c280bb009c46280910006007c1f7805d060e225c44885ad00ea110c17e85d316362d343748b4b072d01d6462800302020a4202ec1e3004e2314048800307de0174078895d1122061c0068c050bb623ec4dd83eb101e01b40808443128a14b403a8ad502c206aa078c027118a024400185ad01e200343bd835d11ee0fac6588a3281e3009c07881018e460a9a078c8c501bb02442d681b280bb009c048801f12be16b404d8e78804f000c00f89410432017413988cb11a22e443c5842d0ba218dc45f802705aa0d746d7877b0b52160202ec94100ba2ff419d80dd126a0fbc16483430177286405d40dd926a14dc02e833b17fa250416483ef127202ee21c878d0f16178c2f08c050c7a273406e8a5680bb078c4a080bb00ba24d43c68c0507de0034164863d0686038651686890f16273450c85e3027a26ec52b885104be0f1202ec01f1282011c18e8219000601743c683a1001a248447d802706060c843f180f080bb02ec023800300ba00345c8802711fd017602381e307de1a243c68b910f160e840068027027a248447a84bb00b902ee0238003003e257c0068b91120204bc013c3c7054e248426d84b508ce0174241400383f2000c49a401188f61cca001c3ef01420c9c1778101118a024405d8047003e16b419d801111d2)) (q (ReplayFast.packedGroup 6 0xe845e784250f1d00c64a08031007d015600087bd065204ec2cd83090b8d00fe13a878c806307e449b8941127200fc01888f7037600cc326868311aa0da463884791216222c1b083a9038a13cc043403f926e00fc49c4053850e149201fc03f1281012600087bd062a049a01fc03111ee06ec1338001062a1ef401f859b00dd011e341864d06d21ddc0668778807f00043de83150b360bca018c1f90172250449b88f71272042c017c1a71269009e08581a7115e272c472402581fa2c8a00fc5ad0a81003608581a6800f0ad4000c12d118a07e4003871d12820cec006802506e20004246877b0b663014279801991320122006c09112820b64000848d004a0cec1b8877b0b52001c279889900d6172449a4007825a07e449c800d118a00941b880010032001c023865701220cec34481870ef616cc46f89a7158a0ba4152801f072226d40df87da803f0b340bc4019825a07e401280191272007c0068091118a24ec3c4821306e200042468689030e1dec2d685b3126230144d389bb151a1f944078857034a0f7c3aa82b902a60b346cb803105060a8200cc93906760034462802506e20244344877b0b5a24d42ff89c3194e0254017400d825a2504000890b004e014c02a803f001a187400c8a5d11d1009e029802680330dc400080070d120a043c6877b075e0062029c94103f2000424682c9118a0cec006861d127230140128a850033269c2658018804b0004485401986e213cc44c8689033200644338283057d00660cc886713e21d4415480e911aa336a006c12d1282000400c81591282000400c803f00aa237c02981e3001a009c52e80251229015600082850f19014e00f89410002006401f81d1180a1e2c0ac863d0bc60d14599889911b500fe00083e6804f000400f8d950f19006600c8941004e07e40f182d9068224e434888c500020cfc24682c90676383c602878d0f161b9c1d082dd036e03a433b875113e230bc44c80bb1221009e4a081f905b20d0449c88c5067624d4012c78d0f1604d4602863d00ea226403540199282009400c8941011a009c19d8935003e000434b819d0f1a1e2c1d085d105ca00be52a8550804f1e2c2e88b2e8033250400c802582560834533801f129600046028945121a18f444c8d03068900664a08a531b310006000812c80230dfc269400389da0b82000c001002207ec001401183f223140088157000203dc02a804680232504462801100fe000c30e801101aa006401f83ef08960cec6028027126200bc454891f004a2a0c46f402f97be3014225847711be0a944638b33041e203444588a90662043c02d86a3119202ac0f481c6804f007c19d8c05089612ac00080470006187449880271152247c012837913e221043bd888b056e014a012c88b17be003c0538025137600ba013cc050d56090403980270d4622a2013c47700ba009a039c37910820b2c3bc402797be035c16483ef004d01762f8878a80a7040c19c402f93321e346528052804b17c40174019918a250400c833b004a01ea00cc8c512820cec00c80d50022301446f82a5118e2ccc4988bdf133222a435189f113761b9c0c987768033007c06a84ab0002000c00c88f6807f007c7214019863e05bc51a832d098236ac6d781d7081e08e443d40139296225c0bf88ea8023000c000801102ae004c07b809300ba0a32009c0010342011a008c0030002011c008833b002600fc04088d7117a220405a8019113e303c45f8b33016e1694461800f010601cc02485b3015102de2b486ab03b6092c6e8822b1b5e074a05acc0f013622fa040c081007f00fc46240a9815a1dea041c6e904fe1de411d8ae880e704a4039403f8002000c009803f00220cec4a08c05003e082422688df118e2ccc5418201111622a448f800f010626ec053c6e70a121ddc263849e8107266460a878a802723140098081867600444a0807b980a176c46f8b33118e012202ccc0f11ed004e00180010ada02fc0458dd0802323140008003008e017419d81a1059214dc30e83ef0022222c4a088a90026061c100891f001e30142ed87e50fae200c40888c9067202ac02c80810bda00ba008c01f0002011c0d080031c860f1c008405d8342033a017cbed0f1d004e50680128007000c0fc400b969a24d2001c0030e3a0002001c8c5000624d400f894100ba24ea001c93500f6000400f89410006011c006800b00322e44041844d025e301451680a7005e01ac3c58d270a1a1cea017c02f0bc6054448f40a794322232041c6ab049210341208bd1094a34cc6a584d71456145c0a1808280f7250401289350676017605488de804b000438f832c80170b2465c818f143223ea001c8c50016000c00f8941004a113403d80a7126a0174054cb33118e01aa02eca2d180a220c450805d11b9029e005800300f60cf40128449003e00040238657043225044af878511d622d431e80f30f1a0e841628be50e4204fc0a680a880f724d400580250676007c001844d00022ff410c8941172201ec16a835d0ef6025e39082ba80f728b46028885114623d402ec50d16e601ac2f18150804b002c00080470006007c10c89410d56119433e878d0f1609c41d085d100260cf40ed80a908de04e404b401388ca1aac55382d10aa1002e0018bfd128202840008047003e0fbc03d85f9089a002c02e88e51142) (ReplayFast.packedGroup 6 0x9405087d5062220cc47b89411826083c00a8930808300042c184b909be103c0548486807300043b08049008201440048039128223dc46f8a43035e1cec70986e104ba24d2020c049004a012c0fc800900a2011c024805900820bc42d4804c808300041c68445018601040538063023604442cc807880a3000402480250086012a024c001008e25045298dca808f00043b0803f8012099a01dc0bb0842237c17c84e480131c3400440399282091401c402f9da622a200fc01f12690036454830f11150026006800901f20092014c21105ea237a004c00d0012009400dc90b061622a2004c00d0036000401481e30012003439680a1013a00c434989391282242c49b8899042a193446a891f1262187465d834a8053003401480088037009400d890a805300940f1856b12150026012800d005207340048025021a242a004c001004a07840f9826f09aa002401d8b11195d00a60068029128208dc017803984b61e3a017c001005200940068211061a222c49c811304de348c26a81f1036e0fa4347856f088e28dc5ed4029800200a43b080b8805300040068939128200a43b08936805307dc376802e80370c34445400d83f2009400d800d00b600a4018888b061e22cc45881bb114500360148047001a06b44a0400d801a25040b787bd141a29aa014c0010036011c00687bd004a0b9c0148b0d0842010c0b7801d013200ae0008293053200ac2ac808f04ae081a014c02500360b9c00680470092000401f80290f7a0a4c14c802b0ab200b4236807b081600f4256848f0072014424b403f800206d43de816f0d5a00ac323840f0ab20e3414c8056805713bc2e0401b8002011c00680250ec200ac00d80950afe015471880ab12b21b7c01f40ab8376059204ac001003600ac3b08047001a12c41d0820512ea241c4788951043e25b202ac89505f623a200dc001001a025400d802b0f7a1de41ae848505fe059c2cb401b8dbe256400d805509e2171a04ac0010056011c006802505ce010c25882ed071a103c290820709e2165a023c001001a1ef401282e7008e02545868421008615b40b7801d01a2022c06082930133294c20e4095801a012414987110125016e45d830f1139011e006802505ce00ac023804b91be0bec44540478962011c0a4866307d9011e000854705d900ae015800c807f1ddc2d988f7126e06c449c402b85360122013c5a90b05003604a800d007e00c4000802508422c34021804700b623dc01582f9004e239a01fc001001a02540f18761007e010c349802b125e25d4483896511e225444b6844f0a0e0ab432686750eaa0da466581c3044900ae00080430056093201fc025016a221417d88d880570004003805b145a260c1f780250142010c0fa85071826102410787e7106604fc1888805055a0edc5fa400d8002003404a8761005625d44b28951009625b2015c001012a00343b08b9112ba256c47d89450c9a1a0c29685e70eaa1e3c15882b307760ee4057400d928200043b0802b004a369c11a80ab11ee02dc18788b3001a22c2015c935128202544c1802505ce02fc01580c5007d00ae259802b0dee026411640c5897612e400083cf01320e9c251403f87de00fc00385a902be04440f581fe807f000401f85171962280a05fc00703c60b241f7802501420c4441988f7081228b4609820e817722bc17c88e4816b15fc05a88e505f6224205ac507081202dc17d88e9016a239a05bc4090a0e225444980b5945a0d8a04ac935128200043b0809511ee2ce42f0874504421e3204ac0010e220252055c8af061e224204acbcf012609c47824093800229e42514025804a07e2009c01312f5009600087610049023e00087bd0656015c0b782930532146c20c803d028a13c4064820700ca31a2012c093004a023c47b871d0129023e049808f01dd02a6028849c814f1c7c1928001012208642958185071a018c0ef816900ca0a3c08f80e30079018e000838d005a127414a8e2300c5023e01280690122167a034c001062a01a400083150e3e2f3c2518f051cf6157465881d7007a023c0a38106812b2504607893a80b324ec02c8940802f00043578577065e005c22c8d6908be277403180ca81271c3401240878002075418b852e80f71ef40b384f108d900960fc80010ec20092039c16f02f9009603980ef00f61bc4012408391be0ab41804081800205bc19587ad07a6098c4714075801601d403e407b80f607e203fc49505be16b44af89111a62256a03dc0010ec201cc0128091001601ec03ec20312bd01ee0398025012201d62d6827c80e71c3c012406b81b61ea416b402580021d84012405d800205bc195856d01a100e601c84ef19e6123a014c0010f7a0c54014816d09be243c28d8bce808f08f449386a71165007e003801e80631d84000402583f2250401280311cbe1e32018c0250f220094018864d0d060da447b8227002a021448583a903cd00960fc8937128224e402380310c9a1a0c1b488d511ee017400a836d06d61dec01288de805f00bc47b405d9356238202dce1700f9011e49b8939128223dc018826700021a0c3268369034e24d40dd831500921ef40da829b0532166c0dd868318e219341b481a7008e1b7c46a873d126222a400a836d133203d41b58819005a1dec25980fd09c210c451c878b037214e40cb8bdc807f))) (q (q (ReplayFast.packedGroup 6 0xebc44c8bdf1976079c4de402d801200b402b8dd0806700cc048800503c900ce016802f8012010c1ed8dd0805b00c40168021000a004408e890a805b00840f18031005a00bc02d402d801201441ee80471385008e008893a804300c402c40178062005a00cc4a90031005e005856d0022005c010802d006624ec0c680228067005c008802d000a24ec0f1866f0042002c2b6890b11be24dc17a804f031a2502016c021002e002c30e8005002209ac02c8033131e1ddc485802d127624dc058893905062bd432d8e550c2a07bc23e8c3880670164010801703c600be3bb802d802209ac00285b10b66242c49d88df126e02c449c82f513660da430a89bb00920b8c1574021801600240108041170e0c841188a30802f0024002800b002e1ddc008800b00660244002821d09da00242b685a90072153c322864102d61334275803f005a00f410d83531c0e01140178ec6802f024436f8003044600dc0a0400b8062004403a803100b21ddc048894100aa002c49886f9000a005c3c7400b8b520024099800a80b3004431a40558012002c00280550022082c02c834c80af0f6c0234055804200240208b87011a0c8431d83a107ba15445048940801700c402d805513060044005805700f9016e04880518062014202cc3dd0cca011c30c4057802200241a085ad04862d3452380dd0ef6174c29680fb101608fc2c784bf0fad01560188005001209ec028c01104cd001e0038122809f001c073404d800e03aa000cc5f0001012e003805e8093001c74540478d8a0002021cdcb000101066918000807f0e1c000403b935a000201bc385000100d61be8000805f068c0004029833e0002013c3170001008618c800080231c3c00840178232242a008c03103f22504008800503950046008801700020c6404f80208037242c2d888a9126e24e443087370331005e00480110aea022427781d8802300140088029128100464a08011004e005c0028124802f0004004801b000a369c00b8001063200243958982804f001400e80268057242c46f8a59115224dc49a893910c205dc39b8f00803727741ed86c4802f242c4548937126a24e4681873710c205dc0158084802307e400d8011002e25040f1872d006a00bc35880051216237c1d78a5919421744498856d058500d600088a5006e06b200bc011003625040008017013a078c396802f800a242c49b88df127212a414482f5006900464a08011000a00a6386802e802300444a0872d0051006e00d81f8807313b4515403780020cbc372401b928200242ba801b14a60d5200ec0090aea0f6400d801c805f1a4c768890b126e247c49a80b112720a240bb89f51a06342c1b6802b9e020992013c0090aea009c1ac829d06aa287c36d8486805300140f1890b126e24d446f82f5038a24e41298a5b12610046002847703c61cb40898255010e0042013c00100120e1c004857509660c6a00ec0090aea0d541d083db0f1e00f42e881d880370004004835d070e1dec2d485788023242c4a08937126a24c449c85dd038a1e3c63883f107660ec4117862a800b00043b0800900220094002801b03f10016000832b06fa024450283cd18be347c13082c7082a01940b180048037000400880250012006c14b801d1276008e00388a9128224dc0178122803b0004012800900360a5c30e801107de12044a08937005e24ec46f8ac90dc21de40038b330045006e0008011004a00241f782190036010c0038009068222a449b891f126a09f449d86a50dc205dc2db883b0ef1006e000832b06fa0f1c20b82611d4100460fc8001001200941ab832b06fa004400e8027003605bc3de80571aaa10641d083cb018200ac102894080370fbc00d801f803e2502013c00100120df4768821502de1ef402e8d5501160302008c001001200941ab832b06fa010c1e3825900222e3c24b8c950165009604d800880370004004837d0aea26b44a083a106261e3a00ac00106fa0772004c0010ec2009400a801b002a00940048029004e094416d86e103ed0026004803903f10026000803700d6002201cc01501dd00de00a80090122009c03f81f8802b009400a800d00021d840008015001202440128037005e28f4119806d011a24d469081ec806f00540048025006e08cc0174037804e00da00ac02500720054025403980021d840fc8027001200e40fd8036807300040278027002a002404888f7006e01cc0528082806f002403a8090804f1c3c004401580021d840048027002a000451e806d01221fb405e401580020054004817301221fb403a40278012378c3918092802b00040038009004a28f40368a8b0592078c1f780910142013c0468311106a207c0408037017a24ec051800b180e1dec373836b137500260128015003600043b08025002a0124014800901dd00560008761002a00940068015004a00bc0fc800900b200e4004803f004a0b9c030802704f900e600a8025001a07e40128039001223dc00a803b04ce01640344039802a00940178941004a0b9c5298b86802b009400a804b000200e430e81e307de013c01881f9001223dc4a0893b000e303c6098c0708c209f448f89370dc21de41b580df1c161cd200ac1f91282000400a8047001200e46e588f70742150c3c785d11276303c02040158002001c023854309c60b2401c81e307de) (ReplayFast.packedGroup 4 0x24c41f78c710022034a007c005089600241a0888b128224dc0588939126227bc685817f02a9000e0048575000606a400a85588007003c0048575000a0004005803505ee375c01d85d107421e3c46f88bb12ea22744a881bf00ed00060058001000600443bb877b047e242c1ba89371272005c4a0401180362502001c0090aea00440018015806e343a008c001001f2504005801d00550006004800b07de005400f801100021ddc3bd823f00a6002c00282011116171c0068941126e24e4454891f024217ac00780ad06d9007e0028279003d0046004801507de00142d480a30b5a16c42d9888b001a250449b893911521ef40378011123d005e254808480232184026400b80161c3c048893b0c6a24dc0588939030e2b242d9807106d218545468067041d002e133872d004a078c002888b1216250449b800b127100061e482290001002e18681c4800b07e401880050022126a002c005006224da002c00b000a0084019890b005a237c3bb85b30046061c3bc83730fca207440a8a8d002e0294556877906e60bd4281875518b2313426c8d1a800f001c4544033802e24c2005c0110066002c0188480801700cc005861d000a008c01c87770ef2042448588a905460dcc43340398046005c0028033005a263c04886e90dce242c498894111be)) (q (ReplayFast.packedGroup 3 0x1684004400b804a00140008003001e00bc00886350026002c3bc8cad06e600644a040118012000400880150ef21ddc1ae85a9008a005e07f8dd0802b000c31a40118052073a007c00f000a00940b881e3000600043378011128224dc49d804f11bd004600080090c6a025c3bb400f80020024013817506422dda005c005123a221c46d817f1219000e386800180060004048800b000a003c0f086350eee1de45a685b10b66242c49d888b126e24e445483730c2a2bcc57a807113761f94306847d13321ff42b3814f0095003e04886f100e9000e387800184ce002c00280010896000c0528941001e222c49b89391152) (ReplayFast.packedGroup 1 0x4b4018800309360002001c70d006202e4000c03103f2000438e800b00060014004800d128224dc003893a8013000400a87790eee0d742d48009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h53 h58 h59 h61 h64 h106 h119 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u117 := (R (R (R Z4118 u42 42) u53 53) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,Z989,Z1620,Z2415⟩,⟨⟨(R Z500 u3 3),Z4016,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1178,(R Z1823 u164 164),Z2648⟩,⟨⟨(R u6 Z647 6),Z4086,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,Z2013,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z806 1),Z4167,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,(R Z2275 u106 106),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3517,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u117 Z1037 117),(R u1 Z1644 1),Z2439⟩,⟨⟨Z527,Z4033,Z527,Z527⟩,(R Z1213 u72 72),Z1849,Z2664⟩,⟨⟨Z686,Z4103,Z686,Z686⟩,Z1408,Z2051,(R u119 (R u117 Z2845 117) 119)⟩,⟨Z875,Z1534,(R Z2324 u105 105),Z3294⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3610,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),Z1731,Z2482⟩,⟨⟨Z567,Z4050,Z567,Z567⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1918 6),Z2689⟩,⟨⟨(R u71 Z726 71),(R (R Z4122 u42 42) u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R (R Z2193 u59 59) u171 171),(R u119 Z2895 119)⟩,⟨Z911,Z1555,Z2363,Z3312⟩⟩,⟨⟨⟨Z448,Z3694,Z448,Z448⟩,(R u71 Z1139 71),Z1777,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z609,Z4067,Z609,Z609⟩,(R (R Z1372 u89 89) u123 123),Z1952,Z2764⟩,⟨⟨(R Z763 u8 8),Z4144,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1485,Z2240,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R Z950 u67 67),Z1576,Z2390,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3443,(R u65 Z33 65),(R u65 Z33 65)⟩,Z997,Z1626,Z2420⟩,⟨⟨Z506,Z4020,Z506,Z506⟩,(R Z1187 u8 8),Z1830,Z2652⟩,⟨⟨(R u6 Z653 6),Z4090,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,Z2023,Z2794⟩,⟨(R (R Z840 u89 89) u113 113),Z1516,Z2281,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1045 117),(R u65 Z1670 65),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z551 u140 140),(R (R Z4037 u42 42) u106 106),(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1225 57),(R (R Z1876 u5 5) u53 53),Z2675⟩,⟨⟨(R u7 Z695 7),Z4109,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R Z2061 u72 72),(R u119 Z2850 119)⟩,⟨Z882,Z1538,Z2329,Z3298⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),Z1749,Z2486⟩,⟨⟨Z574,Z4054,Z574,Z574⟩,Z1322,(R u6 Z1924 6),Z2693⟩,⟨⟨(R u71 Z732 71),Z4126,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2217 u105 105) u123 123),Z2903⟩,⟨(R Z921 u3 3),Z1562,(R Z2376 u106 106),Z3317⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3749,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u71 Z1148 71),Z1784,(R u122 Z2582 122)⟩,⟨⟨Z619,Z4071,Z619,Z619⟩,Z1376,(R u7 Z1976 7),Z2768⟩,⟨⟨Z777,Z4149,Z777,Z777⟩,Z1490,Z2254,(R u122 Z3090 122)⟩,⟨Z957,Z1584,Z2395,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3472,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1001,Z1632,Z2425⟩,⟨⟨Z513,Z4024,Z513,Z513⟩,Z1196,Z1837,Z2656⟩,⟨⟨(R u70 Z668 70),Z4094,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1396,(R Z2034 u8 8),(R u119 (R u117 Z2835 117) 119)⟩,⟨Z856,Z1520,(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3550,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),Z1693,Z2468⟩,⟨⟨Z555,Z4041,Z555,Z555⟩,(R u57 Z1234 57),(R u117 Z1884 117),Z2680⟩,⟨⟨(R u7 Z703 7),(R (R Z4113 u42 42) u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R u57 Z2080 57),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R Z894 u66 66),Z1543,Z2337,Z3304⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3644,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),Z1758,(R u57 Z2497 57)⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1940 70),Z2698⟩,⟨⟨Z746,Z4131,Z746,Z746⟩,Z1468,(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨Z929,Z1566,Z2382,Z3321⟩⟩,⟨⟨⟨Z478,Z3757,Z478,Z478⟩,(R u119 (R u71 Z1155 71) 119),(R Z1795 u67 67),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z4076,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,(R u119 (R u71 Z1994 71) 119),(R Z2777 u53 53)⟩,⟨⟨(R Z786 u72 72),Z4155,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1494,Z2258,(R Z3103 u123 123)⟩,⟨(R Z977 u148 148),Z1593,Z2401,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3498,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R Z1027 u5 5) u53 53),Z1636,Z2433⟩,⟨⟨(R Z522 u67 67),Z4029,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1204,Z1845,Z2660⟩,⟨⟨(R u70 Z676 70),Z4099,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,Z2043,(R u119 Z2840 119)⟩,⟨(R Z866 u2 2),Z1529,Z2304,(R u119 Z3257 119)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3599,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1073 6),(R (R Z1715 u2 2) u42 42),Z2474⟩,⟨⟨Z560,Z4046,Z560,Z560⟩,(R (R Z1291 u58 58) u154 154),(R u117 Z1892 117),Z2684⟩,⟨⟨(R u71 Z717 71),(R (R Z4117 u42 42) u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2175,(R u119 Z2890 119)⟩,⟨Z902,Z1549,(R Z2351 u42 42),Z3308⟩⟩,⟨⟨⟨Z424,Z3663,Z424,Z424⟩,(R u7 Z1116 7),(R Z1769 u3 3),Z2548⟩,⟨⟨Z593,Z4063,Z593,Z593⟩,Z1356,(R u70 Z1947 70),(R u117 Z2736 117)⟩,⟨⟨Z755,Z4139,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),Z2230,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z942,Z1571,Z2386,Z3328⟩⟩,⟨⟨⟨Z487,Z3854,Z487,Z487⟩,Z1170,Z1800,(R u119 Z2626 119)⟩,⟨⟨(R u6 Z638 6),Z4080,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R u71 Z2002 71),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z795 1),Z4163,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2268,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z982,(R (R Z1610 u64 64) u160 160),Z2411,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3425,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z990,Z1623,Z2416⟩,⟨⟨Z501,Z4017,Z501,Z501⟩,Z1181,(R Z1824 u164 164),Z2649⟩,⟨⟨(R u6 Z648 6),Z4087,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,Z2017,Z2791⟩,⟨(R u65 Z821 65),Z1511,Z2276,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3519,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u117 Z1039 117),(R u1 Z1653 1),Z2440⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R Z1214 u72 72),Z1850,Z2665⟩,⟨⟨(R u7 Z688 7),Z4105,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2054,(R u119 (R u117 Z2846 117) 119)⟩,⟨Z876,Z1535,(R (R Z2325 u105 105) u125 125),Z3295⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3611,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),(R (R Z1744 u66 66) u106 106),Z2483⟩,⟨⟨Z568,Z4051,Z568,Z568⟩,Z1312,(R u6 Z1920 6),Z2690⟩,⟨⟨(R u71 Z727 71),Z4123,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R (R Z2194 u59 59) u171 171),Z2896⟩,⟨Z913,Z1558,Z2365,Z3314⟩⟩,⟨⟨⟨Z450,Z3696,Z450,Z450⟩,(R u71 Z1142 71),Z1778,(R u122 Z2578 122)⟩,⟨⟨Z610,Z4068,Z610,Z610⟩,(R Z1373 u123 123),Z1958,Z2765⟩,⟨⟨Z771,Z4145,Z771,Z771⟩,Z1486,Z2241,(R u122 (R Z2998 u106 106) 122)⟩,⟨Z951,Z1578,Z2392,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3446,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z998,Z1627,Z2421⟩,⟨⟨Z507,(R (R Z4021 u42 42) u106 106),Z507,Z507⟩,Z1190,Z1831,Z2653⟩,⟨⟨(R u70 Z661 70),(R (R Z4091 u42 42) u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,Z2025,Z2805⟩,⟨Z845,Z1517,Z2283,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1048 117),(R u65 Z1673 65),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z552 u140 140),Z4038,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1226 57),Z1879,Z2676⟩,⟨⟨(R u7 Z697 7),Z4110,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,(R Z2062 u72 72),(R u119 Z2857 119)⟩,⟨Z884,Z1539,Z2331,Z3299⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3639,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1097 70),Z1751,Z2487⟩,⟨⟨Z575,Z4055,Z575,Z575⟩,Z1333,(R u6 Z1925 6),Z2694⟩,⟨⟨Z735,Z4128,Z735,Z735⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2219 u105 105) u123 123),Z2904⟩,⟨Z925,Z1563,(R Z2378 u106 106),Z3318⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3752,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u71 Z1150 71),Z1786,(R u122 Z2587 122)⟩,⟨⟨Z622,Z4073,Z622,Z622⟩,Z1377,(R u71 Z1988 71),Z2770⟩,⟨⟨Z778,Z4150,Z778,Z778⟩,Z1491,Z2255,(R u122 Z3091 122)⟩,⟨(R Z973 u148 148),Z1585,Z2396,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3489,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1002,Z1633,Z2427⟩,⟨⟨Z516,Z4025,Z516,Z516⟩,Z1198,Z1839,Z2657⟩,⟨⟨(R u70 Z670 70),Z4095,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1400,(R Z2035 u8 8),(R u119 (R u117 Z2836 117) 119)⟩,⟨Z858,Z1522,(R (R Z2300 u61 61) u173 173),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3581,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1067 6),Z1696,Z2469⟩,⟨⟨Z556,Z4042,Z556,Z556⟩,(R u57 Z1235 57),(R u117 Z1886 117),Z2681⟩,⟨⟨(R u7 Z704 7),(R (R Z4114 u42 42) u106 106),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R u57 Z2081 57),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R Z896 u66 66),Z1544,Z2339,Z3305⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3645,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1760,(R u57 Z2502 57)⟩,⟨⟨Z579,Z4060,Z579,Z579⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1941 70),Z2699⟩,⟨⟨Z749,Z4132,Z749,Z749⟩,(R (R Z1476 u89 89) u125 125),Z2223,(R u57 Z2928 57)⟩,⟨Z931,Z1567,Z2383,Z3323⟩⟩,⟨⟨⟨Z480,Z3811,Z480,Z480⟩,(R u119 (R u71 Z1156 71) 119),(R Z1797 u67 67),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z630 u69 69),Z4077,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1381,(R u71 Z1997 71),(R u117 Z2780 117)⟩,⟨⟨(R Z787 u72 72),Z4156,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1496,Z2259,Z3158⟩,⟨Z978,Z1595,Z2404,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3500,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1032,Z1637,Z2434⟩,⟨⟨(R Z524 u67 67),Z4030,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1207,Z1846,Z2661⟩,⟨⟨(R u70 Z677 70),Z4100,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,Z2045,(R u119 Z2841 119)⟩,⟨(R Z868 u2 2),Z1530,Z2311,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1074 6),Z1720,Z2477⟩,⟨⟨Z561,Z4047,Z561,Z561⟩,(R (R Z1292 u58 58) u154 154),(R u117 Z1895 117),Z2685⟩,⟨⟨(R u71 Z720 71),(R (R Z4119 u42 42) u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1424,Z2181,(R u119 Z2891 119)⟩,⟨Z903,Z1550,Z2357,Z3309⟩⟩,⟨⟨⟨Z433,Z3670,Z433,Z433⟩,(R u7 Z1118 7),Z1773,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,Z1365,(R u70 Z1949 70),(R u119 (R u117 Z2742 117) 119)⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,(R (R Z1480 u89 89) u125 125),Z2231,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R Z945 u67 67),Z1572,Z2387,Z3351⟩⟩,⟨⟨⟨Z490,Z3866,Z490,Z490⟩,Z1172,Z1806,(R u119 Z2639 119)⟩,⟨⟨(R u6 Z641 6),Z4082,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,(R u119 (R u71 Z2003 71) 119),(R u117 Z2785 117)⟩,⟨⟨(R u1 Z798 1),Z4164,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1502,Z2269,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z984,(R (R Z1612 u64 64) u160 160),Z2412,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1624,Z2418⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,(R Z1184 u8 8),(R Z1825 u164 164),Z2650⟩,⟨⟨(R u6 Z650 6),Z4088,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2019,Z2792⟩,⟨(R u65 Z824 65),Z1512,Z2277,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3521,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1041,(R u1 Z1655 1),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,(R u57 Z1220 57),Z1851,Z2666⟩,⟨⟨(R u7 Z691 7),Z4106,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R Z2059 u72 72),(R u119 (R u117 Z2847 117) 119)⟩,⟨Z878,Z1536,(R (R Z2327 u105 105) u125 125),Z3296⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3613,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),(R (R Z1745 u66 66) u106 106),Z2484⟩,⟨⟨Z569,(R (R Z4052 u42 42) u106 106),Z569,Z569⟩,(R u122 Z1315 122),(R u6 Z1921 6),Z2691⟩,⟨⟨(R u71 Z729 71),Z4124,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1449 u157 157),(R (R Z2195 u59 59) u171 171),Z2897⟩,⟨Z916,Z1560,Z2369,Z3315⟩⟩,⟨⟨⟨Z459,Z3743,Z459,Z459⟩,(R u71 Z1144 71),Z1780,Z2579⟩,⟨⟨Z616,Z4069,Z616,Z616⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1965 7),Z2766⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,Z1487,Z2242,Z3052⟩,⟨Z952,Z1579,Z2393,Z3375⟩⟩⟩,⟨⟨⟨⟨Z141,Z3469,Z141,Z141⟩,Z999,Z1628,Z2422⟩,⟨⟨Z510,Z4022,Z510,Z510⟩,Z1191,Z1833,Z2654⟩,⟨⟨(R u70 Z664 70),Z4092,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,Z2028,(R u119 (R u117 Z2833 117) 119)⟩,⟨Z847,Z1518,Z2289,(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3546,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1051 u69 69),(R u65 Z1679 65),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z4039,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1229 57),Z1880,Z2677⟩,⟨⟨(R u7 Z700 7),Z4111,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,(R u57 Z2076 57),Z2859⟩,⟨Z886,Z1540,Z2332,Z3300⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1099 70),Z1752,(R u57 Z2490 57)⟩,⟨⟨Z576,Z4056,Z576,Z576⟩,Z1339,(R u70 Z1935 70),Z2695⟩,⟨⟨Z739,Z4129,Z739,Z739⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2220 u105 105) u123 123),Z2911⟩,⟨Z926,Z1564,(R Z2380 u106 106),Z3319⟩⟩,⟨⟨⟨Z474,Z3754,Z474,Z474⟩,(R u119 (R u71 Z1152 71) 119),Z1789,(R Z2590 u113 113)⟩,⟨⟨Z625,Z4074,Z625,Z625⟩,Z1378,(R u71 Z1991 71),Z2771⟩,⟨⟨Z781,Z4152,Z781,Z781⟩,Z1492,Z2256,(R u122 Z3092 122)⟩,⟨(R Z975 u148 148),Z1586,Z2398,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3491,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1003,Z1634,Z2430⟩,⟨⟨Z519,Z4026,Z519,Z519⟩,Z1200,Z1842,Z2658⟩,⟨⟨(R u70 Z673 70),Z4096,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,Z2038,(R u119 Z2838 119)⟩,⟨Z860,Z1523,(R (R Z2301 u61 61) u173 173),(R u119 Z3245 119)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3582,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1069 6),Z1699,Z2471⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,Z1269,Z1889,Z2682⟩,⟨⟨(R u7 Z706 7),(R (R Z4115 u42 42) u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,(R u57 Z2083 57),(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z897 u66 66),Z1545,Z2343,Z3306⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3651,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1105,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z580,Z4061,Z580,Z580⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1944 70),(R u119 (R u117 Z2729 117) 119)⟩,⟨⟨Z751,Z4136,Z751,Z751⟩,(R (R Z1477 u89 89) u125 125),Z2228,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z933,Z1569,Z2384,Z3324⟩⟩,⟨⟨⟨Z481,Z3816,Z481,Z481⟩,Z1163,(R Z1798 u67 67),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z633,Z4078,Z633,Z633⟩,Z1382,(R u71 Z1999 71),(R u117 Z2781 117)⟩,⟨⟨(R Z789 u72 72),Z4157,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1497,Z2266,Z3178⟩,⟨Z979,Z1601,Z2409,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3501,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u117 Z1034 117),Z1638,Z2435⟩,⟨⟨(R Z525 u67 67),Z4031,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1210 u72 72),Z1847,Z2662⟩,⟨⟨(R u70 Z679 70),Z4101,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,Z2048,(R u119 (R u117 Z2843 117) 119)⟩,⟨Z872,Z1532,Z2317,Z3292⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3606,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1076 6),Z1722,Z2479⟩,⟨⟨Z564,Z4048,Z564,Z564⟩,(R (R Z1293 u58 58) u154 154),Z1905,Z2686⟩,⟨⟨(R u71 Z721 71),(R (R Z4120 u42 42) u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1425,Z2188,(R u119 Z2892 119)⟩,⟨Z905,Z1552,Z2358,Z3310⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3689,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u7 Z1124 7),Z1774,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z4065,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1950 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z760 u8 8),Z4141,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1481,Z2232,(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z947 u67 67),Z1573,Z2388,Z3352⟩⟩,⟨⟨⟨Z493,Z3868,Z493,Z493⟩,Z1174,Z1812,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4083,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1386,(R u119 (R u71 Z2004 71) 119),(R u117 Z2786 117)⟩,⟨⟨(R u1 Z802 1),Z4165,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R Z2272 u106 106),(R u122 Z3196 122)⟩,⟨Z985,(R (R Z1613 u64 64) u160 160),Z2413,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3441,(R u65 Z32 65),(R u65 Z32 65)⟩,Z996,Z1625,Z2419⟩,⟨⟨Z504,Z4019,Z504,Z504⟩,(R Z1186 u8 8),Z1827,Z2651⟩,⟨⟨(R u6 Z651 6),Z4089,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,Z2022,Z2793⟩,⟨(R u65 Z830 65),Z1513,Z2280,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u117 Z1043 117),(R Z1661 u161 161),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z4036,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1223 57),(R (R Z1875 u5 5) u53 53),Z2667⟩,⟨⟨(R u7 Z694 7),Z4107,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R Z2060 u72 72),(R u119 Z2849 119)⟩,⟨Z880,Z1537,(R (R Z2328 u105 105) u125 125),Z3297⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1093 70),Z1746,Z2485⟩,⟨⟨Z570,Z4053,Z570,Z570⟩,(R Z1316 u89 89),(R u6 Z1923 6),Z2692⟩,⟨⟨(R u71 Z730 71),Z4125,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),Z2214,Z2902⟩,⟨(R Z919 u3 3),Z1561,Z2371,Z3316⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3746,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u119 (R u71 Z1146 71) 119),Z1783,(R u122 Z2581 122)⟩,⟨⟨Z618,Z4070,Z618,Z618⟩,Z1375,(R u7 Z1967 7),Z2767⟩,⟨⟨Z775,Z4147,Z775,Z775⟩,Z1488,Z2243,(R u122 Z3089 122)⟩,⟨Z953,Z1581,Z2394,Z3376⟩⟩⟩,⟨⟨⟨⟨Z161,Z3470,Z161,Z161⟩,Z1000,Z1629,Z2424⟩,⟨⟨Z512,Z4023,Z512,Z512⟩,Z1194,Z1835,Z2655⟩,⟨⟨(R u70 Z667 70),Z4093,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R Z2033 u8 8),(R u119 (R u117 Z2834 117) 119)⟩,⟨Z854,Z1519,(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3547,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1057,(R (R Z1687 u105 105) u113 113),Z2463⟩,⟨⟨Z554,Z4040,Z554,Z554⟩,(R u57 Z1231 57),Z1883,Z2679⟩,⟨⟨(R u7 Z701 7),Z4112,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R u57 Z2078 57),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨Z889,Z1541,Z2333,Z3303⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3642,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1100 70),Z1754,(R u57 Z2496 57)⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1938 70),Z2697⟩,⟨⟨Z745,Z4130,Z745,Z745⟩,Z1462,(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨Z928,Z1565,(R Z2381 u106 106),Z3320⟩⟩,⟨⟨⟨Z477,Z3756,Z477,Z477⟩,(R u71 Z1153 71),(R Z1794 u67 67),Z2594⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,(R u71 Z1993 71),(R Z2776 u53 53)⟩,⟨⟨Z784,Z4154,Z784,Z784⟩,Z1493,Z2257,Z3095⟩,⟨(R Z976 u148 148),Z1587,Z2399,Z3384⟩⟩⟩,⟨⟨⟨⟨Z187,Z3495,Z187,Z187⟩,Z1004,Z1635,Z2432⟩,⟨⟨(R Z521 u67 67),Z4028,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1202,Z1844,Z2659⟩,⟨⟨(R u70 Z674 70),Z4098,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1403,Z2042,(R u119 Z2839 119)⟩,⟨Z863,Z1528,(R (R Z2302 u61 61) u173 173),(R u119 Z3246 119)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3585,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1071 6),Z1705,Z2473⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,Z1277,(R u117 Z1890 117),Z2683⟩,⟨⟨(R u71 Z714 71),(R (R Z4116 u42 42) u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,Z2170,(R u119 Z2887 119)⟩,⟨Z898,Z1547,Z2345,Z3307⟩⟩,⟨⟨⟨Z421,Z3661,Z421,Z421⟩,(R u7 Z1113 7),(R Z1768 u3 3),Z2541⟩,⟨⟨Z590,Z4062,Z590,Z590⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1946 70),(R u119 (R u117 Z2730 117) 119)⟩,⟨⟨Z752,Z4138,Z752,Z752⟩,(R Z1478 u125 125),Z2229,(R u122 (R u121 Z2973 121) 122)⟩,⟨Z939,Z1570,Z2385,Z3325⟩⟩,⟨⟨⟨Z484,Z3823,Z484,Z484⟩,Z1168,Z1799,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),(R (R Z4079 u42 42) u106 106),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,(R u119 (R u71 Z2000 71) 119),(R u117 Z2782 117)⟩,⟨⟨(R Z790 u72 72),Z4162,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1499,Z2267,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z981,(R (R Z1609 u64 64) u160 160),Z2410,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1639,Z2437⟩,⟨⟨(R Z526 u67 67),Z4032,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1212 u72 72),Z1848,Z2663⟩,⟨⟨Z682,(R (R Z4102 u42 42) u106 106),Z682,Z682⟩,Z1407,Z2049,(R u119 (R u117 Z2844 117) 119)⟩,⟨Z873,Z1533,(R (R Z2323 u105 105) u125 125),Z3293⟩⟩,⟨⟨⟨Z368,Z3608,Z368,Z368⟩,(R u6 Z1077 6),Z1725,Z2480⟩,⟨⟨Z566,Z4049,Z566,Z566⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1915 6),Z2688⟩,⟨⟨(R u71 Z723 71),(R (R Z4121 u42 42) u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1427,(R (R Z2191 u59 59) u171 171),(R u119 Z2893 119)⟩,⟨Z907,Z1553,Z2359,Z3311⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),Z3690,(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,(R u7 Z1127 7),Z1775,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),(R (R Z4066 u42 42) u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1951 70),Z2753⟩,⟨⟨(R Z761 u8 8),Z4143,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1482,Z2233,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R Z949 u67 67),Z1575,Z2389,Z3353⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4015,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1176,(R Z1820 u164 164),Z2647⟩,⟨⟨(R u6 Z644 6),Z4084,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1387,Z2011,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z804 1),Z4166,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,(R Z2273 u106 106),(R u122 Z3197 122)⟩,⟨Z986,Z1619,Z2414,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
