import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 15906480325) (lf 59930565173323)) (node (node (lf 1319057) (lf 15301640197) (lf 1319057) (lf 1319057)) (lf 8120606761) (lf 52232641470535) (lf 1153052362329948336)) (node (node (lf 87421711769747) (lf 15033573472) (lf 87421711769747) (lf 87421711769747)) (lf 106115691421857) (lf 139103053766869) (lf 3227907)) (node (node (lf 2885984291) (lf 138550679928886) (lf 2885984291) (lf 2885984291)) (lf 127007486189767) (lf 9445746397716005191888) (lf 3277117))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (lf 12819226795) (lf 14966989007) (lf 13429720636300764741676)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 11584825526706189451290) (lf 119311441764553) (lf 2072795)) (node (node (lf 4093878293) (lf 13422362648) (lf 4093878293) (lf 4093878293)) (lf 5033746499) (lf 53332690034775) (lf 3211535)) (node (node (lf 55528894341157) (lf 15033958496) (lf 55528894341157) (lf 55528894341157)) (lf 1477224663142154248) (lf 59930162520133) (lf 3457353))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (lf 3959873587) (lf 15101206735) (lf 7449960551)) (node (node (lf 954848892909928580) (lf 15033171975) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916399665309) (lf 12765570287955625001034) (lf 16980484285)) (node (node (lf 2214846487) (lf 14362001448) (lf 2214846487) (lf 2214846487)) (lf 55531042086981) (lf 123710025195679) (lf 3162395)) (node (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (lf 58829979623499) (lf 1062977070777794724) (lf 3359063))) (node (node (node (lf 9961593105864873607174) (lf 12080021509) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 51132995625029) (lf 16040960209)) (node (node (lf 963870385950048390) (lf 12080783412) (lf 963870385950048390) (lf 963870385950048390)) (lf 4228341807) (lf 68725718605901) (lf 70926889590881)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (lf 8412670172895966150788) (lf 12987084341976450596896) (lf 3309867)) (node (node (lf 837765199746654370) (lf 126458467762266) (lf 837765199746654370) (lf 837765199746654370)) (lf 1679437) (lf 130857387475110) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 8707709976289488486564) (lf 5436465227) (lf 13355938164705535475754)) (node (node (lf 1543675923) (lf 15704342533) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 1540278906820018198) (lf 811059)) (node (node (lf 120407060603027) (lf 15436226662) (lf 120407060603027) (lf 120407060603027)) (lf 141300197728433) (lf 123709890928797) (lf 3449251)) (node (node (lf 87650737709102135901454371) (lf 117660227125306) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 127008023044291) (lf 9445746397715736690848) (lf 3309887))) (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 14966972615) (lf 15906726093)) (node (node (lf 46732801122323) (lf 12482723847) (lf 46732801122323) (lf 46732801122323)) (lf 33539064504349) (lf 136903762043081) (lf 1794235)) (node (node (lf 10805813403) (lf 15033171992) (lf 10805813403) (lf 10805813403)) (lf 13356277955) (lf 6510338127) (lf 3326223)) (node (node (lf 125906229502117) (lf 16644571256) (lf 125906229502117) (lf 125906229502117)) (lf 128106595147973) (lf 1603340847750594596) (lf 3244363))) (node (node (node (lf 1286289) (lf 3506559) (lf 1286289) (lf 1286289)) (lf 3959840787) (lf 15101206729) (lf 7449960495)) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (lf 139101174472877) (lf 12765570287405265141786) (lf 1153060608667254972)) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (lf 117111478853827) (lf 122610245099679) (lf 3522845)) (node (node (lf 1035927981061849222) (lf 128657088397396) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12175328513094859710530) (lf 1612349146651181126) (lf 3490135))) (node (node (node (lf 1302663) (lf 12482723845) (lf 1302663) (lf 1302663)) (lf 12752183462) (lf 1531270608053633044) (lf 16040927409)) (node (node (lf 2214797335) (lf 12483436602) (lf 2214797335) (lf 2214797335)) (lf 106115691405495) (lf 53332555767837) (lf 17249050849)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 56629748359235) (lf 141302345490653) (lf 3309875)) (node (node (lf 1053944579064422562) (lf 125359358771296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436448837) (lf 16712016103) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 5302214727) (lf 1941613)) (node (node (lf 3422740499) (lf 16912449541) (lf 3422740499) (lf 3422740499)) (lf 33539064487963) (lf 122610110881943) (lf 25233981561)) (node (node (lf 981871590655615122) (lf 16644186232) (lf 981871590655615122) (lf 981871590655615122)) (lf 9445602264933595480224) (lf 139103053717661) (lf 3383707)) (node (node (lf 93469629776035) (lf 126456320278586) (lf 93469629776035) (lf 93469629776035)) (lf 8486466154191170060422) (lf 6778806339) (lf 3227973))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (lf 11879702701) (lf 1712209) (lf 15906676941)) (node (node (lf 83417800140907063963435012) (lf 13422362631) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570810925) (lf 136904298930377) (lf 68726792364093)) (node (node (lf 12684894365) (lf 16643981336) (lf 12684894365) (lf 12684894365)) (lf 1613893) (lf 52232909938719) (lf 3277077)) (node (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (lf 128107668906181) (lf 130307766132933) (lf 3211601))) (node (node (node (lf 1679517) (lf 57349) (lf 1679517) (lf 1679517)) (lf 33538661834773) (lf 5704933443) (lf 16040943847)) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9298023808194401697964) (lf 1810525) (lf 210015311740990)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (lf 125908377182403) (lf 1008928926440472734) (lf 3277089)) (node (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (lf 120410282221763) (lf 13208364209366475784230) (lf 3440987))) (node (node (node (lf 1695903) (lf 13422862408) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 121510599237781) (lf 17248919729)) (node (node (lf 1269787) (lf 13422960712) (lf 1269787) (lf 1269787)) (lf 106115691372703) (lf 68725718556701) (lf 17249018049)) (node (node (lf 106113677910173) (lf 116560447045686) (lf 106113677910173) (lf 106113677910173)) (lf 56630687883331) (lf 123710025179297) (lf 3522869)) (node (node (lf 4094009381) (lf 138553498501216) (lf 4094009381) (lf 4094009381)) (lf 7315497029) (lf 15638241481) (lf 3506533)))) (node (node (node (node (lf 1089541) (lf 3473779) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 7449731143) (lf 68726792478797)) (node (node (lf 10134659219) (lf 196615) (lf 10134659219) (lf 10134659219)) (lf 32439015923739) (lf 122060287959190) (lf 17181909208)) (node (node (lf 4093878299) (lf 12080021528) (lf 4093878299) (lf 4093878299)) (lf 4765294659) (lf 9298167940976811278492) (lf 3260685)) (node (node (lf 55528894275619) (lf 13423345736) (lf 55528894275619) (lf 55528894275619)) (lf 44535120437257) (lf 6913024035) (lf 3342663))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (lf 3691421747) (lf 12396644407632502292496) (lf 139104127590605)) (node (node (lf 117108525670547) (lf 14362001415) (lf 117108525670547) (lf 117108525670547)) (lf 106115557187757) (lf 1117015867454570696) (lf 14020102025498287898684)) (node (node (lf 14832607389) (lf 12482723880) (lf 14832607389) (lf 14832607389)) (lf 55531042021443) (lf 6376054815) (lf 3277079)) (node (node (lf 56628540153895) (lf 128656283091016) (lf 56628540153895) (lf 56628540153895)) (lf 8560262138234951729288) (lf 129757943210180) (lf 3391829))) (node (node (node (lf 385041) (lf 196613) (lf 385041) (lf 385041)) (lf 12617949332) (lf 5839151123) (lf 16040911023)) (node (node (lf 118209782145171) (lf 1187864) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 53332555816989) (lf 2105473)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 125908377247941) (lf 70925010329681) (lf 3522851)) (node (node (lf 58827831861283) (lf 136353804124246) (lf 58827831861283) (lf 58827831861283)) (lf 129206509461699) (lf 131407143297191) (lf 3277151))) (node (node (node (lf 139273) (lf 14362386518) (lf 139273) (lf 139273)) (lf 3691323417) (lf 120960776315028) (lf 15638077617)) (node (node (lf 50031738740763) (lf 14362484822) (lf 50031738740763) (lf 50031738740763)) (lf 864796144299327646) (lf 123709890977997) (lf 3162371)) (node (node (lf 1008894837821505680) (lf 125356540198966) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 113812943986883) (lf 141302345474265) (lf 3359035)) (node (node (lf 11611234469) (lf 138553766936676) (lf 11611234469) (lf 11611234469)) (lf 15906480331) (lf 1925227) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 15906611405) (lf 59930564976683)) (node (node (lf 1450129) (lf 15301910628) (lf 1450129) (lf 1450129)) (lf 8120606745) (lf 52232641470487) (lf 1153052362061512880)) (node (node (lf 102815008792731) (lf 15301640209) (lf 102815008792731) (lf 102815008792731)) (lf 141300197744829) (lf 121510733455517) (lf 3326211)) (node (node (lf 2886000675) (lf 12886425658) (lf 2886000675) (lf 2886000675)) (lf 127008023060679) (lf 8302034753247350751392) (lf 3309885))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 16040730831) (lf 13429788191944442740780)) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (lf 855787295844155546) (lf 136903762043093) (lf 2072763)) (node (node (lf 6241361941) (lf 14227767320) (lf 6241361941) (lf 6241361941)) (lf 5570617411) (lf 6510338139) (lf 3244303)) (node (node (lf 99517413499043) (lf 15302393956) (lf 99517413499043) (lf 99517413499043)) (lf 1477224663142137864) (lf 59930162520101) (lf 3490121))) (node (node (node (lf 630801) (lf 3408255) (lf 630801) (lf 630801)) (lf 3691405347) (lf 123709085556937) (lf 61030076833871)) (node (node (lf 1237015) (lf 15301640199) (lf 1237015) (lf 1237015)) (lf 106115557138605) (lf 12765570287955625000986) (lf 16980353213)) (node (node (lf 4228128799) (lf 14630469672) (lf 4228128799) (lf 4228128799)) (lf 97926090784102505085681668) (lf 123710025162959) (lf 3195163)) (node (node (lf 127005875364007) (lf 123159530176596) (lf 127005875364007) (lf 127005875364007)) (lf 58829979639883) (lf 1892455) (lf 3408215))) (node (node (node (lf 1302673) (lf 12080685108) (lf 1302673) (lf 1302673)) (lf 34638307680279) (lf 46734814781461) (lf 16040960177)) (node (node (lf 963870386419851398) (lf 12214255633) (lf 963870386419851398) (lf 963870386419851398)) (lf 4228341791) (lf 68725718605853) (lf 1729453183732744288)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (lf 8412670172896167501956) (lf 12987084341976316379168) (lf 3457325)) (node (node (lf 1053937981860438178) (lf 128657491050586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436448843) (lf 15638257893) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 5436465223) (lf 13355929156955920744490)) (node (node (lf 1812111379) (lf 15704563818) (lf 1812111379) (lf 1812111379)) (lf 34638710399019) (lf 1540282755446259734) (lf 679987)) (node (node (lf 102815008776339) (lf 15704342545) (lf 102815008776339) (lf 102815008776339)) (lf 869299194305052832) (lf 139103322218701) (lf 3482023)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 127008023109831) (lf 9445746396616225063072) (lf 3350935))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 16040714439) (lf 15906726061)) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860085) (lf 123709622493385) (lf 138554170359994)) (node (node (lf 10537361557) (lf 15301640216) (lf 10537361557) (lf 10537361557)) (lf 13624713411) (lf 6510338079) (lf 3522835)) (node (node (lf 810742502000967812) (lf 16913006716) (lf 810742502000967812) (lf 810742502000967812)) (lf 128107668906183) (lf 1603336999258325028) (lf 3260747))) (node (node (node (lf 1417361) (lf 3539327) (lf 1417361) (lf 1417361)) (lf 92484965266054652776169490) (lf 8265082710607389065360) (lf 7449927759)) (node (node (lf 47832446984211) (lf 15704342535) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472861) (lf 14967087323) (lf 8657952863)) (node (node (lf 6375596059) (lf 15704342568) (lf 6375596059) (lf 6375596059)) (lf 125907571876035) (lf 1008928926708973774) (lf 3522847)) (node (node (lf 1035927981531652230) (lf 136353669906516) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 113813212455107) (lf 1612349146651181094) (lf 3539287))) (node (node (node (lf 1433735) (lf 12483338298) (lf 1433735) (lf 1433735)) (lf 12752183446) (lf 12544200348022960848916) (lf 17248919785)) (node (node (lf 1677910025) (lf 1572881) (lf 1677910025) (lf 1677910025)) (lf 106115691405487) (lf 68725987057741) (lf 17249050817)) (node (node (lf 53328528793625) (lf 102266795671606) (lf 53328528793625) (lf 53328528793625)) (lf 47834058006599) (lf 123710025212065) (lf 3375413)) (node (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (lf 6241787981) (lf 15638257865) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 6375989323) (lf 68726792478821)) (node (node (lf 5570224147) (lf 16912523388) (lf 5570224147) (lf 5570224147)) (lf 34638576115755) (lf 119311441649815) (lf 141303956185305)) (node (node (lf 1286173) (lf 16912449553) (lf 1286173) (lf 1286173)) (lf 1153027620231053472) (lf 9298167940976811344076) (lf 3178765)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 6778806307) (lf 3342661))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (lf 12953460911) (lf 53331750412361) (lf 15906676909)) (node (node (lf 83418980732527781374738436) (lf 13422878792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723570810909) (lf 1008925627905638600) (lf 1711438235534458972)) (node (node (lf 14832378013) (lf 16912449560) (lf 14832378013) (lf 14832378013)) (lf 46734143692867) (lf 6376087631) (lf 3162391)) (node (node (lf 30239321546787) (lf 123158724870216) (lf 30239321546787) (lf 30239321546787)) (lf 128107668971721) (lf 130307766132901) (lf 3244369))) (node (node (node (lf 1679533) (lf 1105925) (lf 1679533) (lf 1679533)) (lf 11363464594523139899412) (lf 5704933395) (lf 16040943823)) (node (node (lf 84023517546408279781031942) (lf 16912449543) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9298023808194401697948) (lf 53332555817045) (lf 210015311609918)) (node (node (lf 86441664369572614550798358) (lf 102266661453876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 117111747322053) (lf 1004422578034032798) (lf 3391779)) (node (node (lf 32438613270563) (lf 125358687682646) (lf 32438613270563) (lf 32438613270563)) (lf 129206375243971) (lf 131407277777095) (lf 3490139))) (node (node (node (lf 1695919) (lf 14227767301) (lf 1695919) (lf 1695919)) (lf 3691421737) (lf 119311307415701) (lf 15906513073)) (node (node (lf 32437539397651) (lf 14227767313) (lf 32437539397651) (lf 32437539397651)) (lf 105015911309487) (lf 105180088500219139439820828) (lf 141303956119745)) (node (node (lf 123708011454623) (lf 117659958689846) (lf 123708011454623) (lf 123708011454623)) (lf 56630687948871) (lf 123710025113761) (lf 3424567)) (node (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 7315628109) (lf 136904835899593) (lf 3359079)))) (node (node (node (node (lf 73733) (lf 3506547) (lf 73733) (lf 73733)) (lf 12819243183) (lf 7449862223) (lf 68726792478765)) (node (node (lf 10403094675) (lf 1105944) (lf 10403094675) (lf 10403094675)) (lf 11584834534455804051498) (lf 118761685827734) (lf 16712007896)) (node (node (lf 6241361947) (lf 12214255640) (lf 6241361947) (lf 6241361947)) (lf 5033730115) (lf 9298154428528259072156) (lf 3293453)) (node (node (lf 29140078370853) (lf 14228652116) (lf 29140078370853) (lf 29140078370853)) (lf 1477224663142154308) (lf 7181459523) (lf 3375433))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 3959857203) (lf 114912858317001) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 14362402902) (lf 117110136283283) (lf 117110136283283)) (lf 106115557187741) (lf 1117015867454554312) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 1572904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 46734412161093) (lf 105784551419033653416149022) (lf 3375385)) (node (node (lf 88859811120685952419553286) (lf 136352864600136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 8560262142083443769480) (lf 129757943210148) (lf 3424597))) (node (node (node (lf 647185) (lf 1089560) (lf 647185) (lf 647185)) (lf 12148048020) (lf 6107586627) (lf 1076488969238724782)) (node (node (lf 118209782210711) (lf 327697) (lf 118209782210711) (lf 118209782210711)) (lf 34638576148527) (lf 51133398294605) (lf 8658067577)) (node (node (lf 14966595743) (lf 117659824472116) (lf 14966595743) (lf 14966595743)) (lf 7822338331541218279556) (lf 12987084341976450695248) (lf 3227943)) (node (node (lf 10994520702001000833058) (lf 138552827412566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 129207314800843) (lf 130857454854342) (lf 3318163))) (node (node (node (lf 270353) (lf 14630469637) (lf 270353) (lf 270353)) (lf 8120623145) (lf 118761551593620) (lf 1153052362330144976)) (node (node (lf 50031738707987) (lf 14630469649) (lf 50031738707987) (lf 50031738707987)) (lf 864796144299262110) (lf 139103322218715) (lf 3187075)) (node (node (lf 1008911880453062800) (lf 126456051843126) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 118210990497987) (lf 123709890961569) (lf 3391803)) (node (node (lf 12684992683) (lf 128658296356966) (lf 12684992683) (lf 12684992683)) (lf 14027432133) (lf 61030211084387) (lf 3506535))))) (node (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 138555109113976) (lf 15906218149) (lf 15906218149)) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 1712273) (lf 15435874309) (lf 1712273) (lf 1712273)) (lf 8120508441) (lf 1540282755446358086) (lf 1153051262549885104)) (node (node (lf 120407194837147) (lf 15302008932) (lf 120407194837147) (lf 120407194837147)) (lf 106115691323553) (lf 123709890928845) (lf 3350935)) (node (node (lf 3422871587) (lf 109963645616186) (lf 3422871587) (lf 3422871587)) (lf 118211393151171) (lf 9445746397716005191840) (lf 3162431))) (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 13893198023) (lf 15906726117)) (node (node (lf 46730922074131) (lf 12214255623) (lf 46730922074131) (lf 46730922074131)) (lf 1548349) (lf 123709622509769) (lf 1925339)) (node (node (lf 6241624093) (lf 14362001432) (lf 6241624093) (lf 6241624093)) (lf 6644359235) (lf 6510338135) (lf 3260687)) (node (node (lf 125905692565667) (lf 15436611686) (lf 125905692565667) (lf 125905692565667)) (lf 114912455614661) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 630813) (lf 3441023) (lf 630813) (lf 630813)) (lf 3691405331) (lf 14027432137) (lf 61030076833839)) (node (node (lf 47830433718291) (lf 15301927012) (lf 47830433718291) (lf 47830433718291)) (lf 106115557138589) (lf 12765570287955624935450) (lf 141304224653533)) (node (node (lf 6375612447) (lf 15033172008) (lf 6375612447) (lf 6375612447)) (lf 97926681079912863791333380) (lf 123710025162911) (lf 3244315)) (node (node (lf 819750800901554310) (lf 125358553464916) (lf 819750800901554310) (lf 819750800901554310)) (lf 58829979607107) (lf 61029808365639) (lf 3424599))) (node (node (node (lf 1433745) (lf 12214255621) (lf 1433745) (lf 1433745)) (lf 11437260579116744491030) (lf 1531274456545771588) (lf 17248936169)) (node (node (lf 18143619768341) (lf 12215001142) (lf 18143619768341) (lf 18143619768341)) (lf 4228309023) (lf 53332555767885) (lf 17249050873)) (node (node (lf 14966841503) (lf 128654940913716) (lf 14966841503) (lf 14966841503)) (lf 1630279) (lf 123710025212121) (lf 3522861)) (node (node (lf 1053944579064430763) (lf 136354072559706) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5167996997) (lf 136904835916005) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 6376005711) (lf 13355938164155175485482)) (node (node (lf 3422724115) (lf 16643981317) (lf 3422724115) (lf 3422724115)) (lf 34638710399003) (lf 12617996332616565440534) (lf 203416228479026)) (node (node (lf 120407194820755) (lf 15704662122) (lf 120407194820755) (lf 120407194820755)) (lf 1153027620231151792) (lf 139103322218653) (lf 3514795)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 7896134315035445444742) (lf 6913040483) (lf 3547567))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 1450033) (lf 16040845519) (lf 130307900350637)) (node (node (lf 46732801155093) (lf 1572871) (lf 46732801155093) (lf 46732801155093)) (lf 68723570860077) (lf 136904298930389) (lf 2072701)) (node (node (lf 12684861595) (lf 15435874328) (lf 12684861595) (lf 12684861595)) (lf 13624729795) (lf 52232909938767) (lf 3195157)) (node (node (lf 1026915284114751620) (lf 116561655005256) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119311039013061) (lf 13134568224772871192612) (lf 3342667))) (node (node (node (lf 1679505) (lf 3178881) (lf 1679505) (lf 1679505)) (lf 1482805) (lf 5839167571) (lf 7449927727)) (node (node (lf 47832447049751) (lf 15704580202) (lf 47832447049751) (lf 47832447049751)) (lf 139100905971885) (lf 14967070875) (lf 7449862207)) (node (node (lf 4228112407) (lf 16643981352) (lf 4228112407) (lf 4228112407)) (lf 117111747289283) (lf 1008928926708973726) (lf 3178785)) (node (node (lf 2751782921) (lf 138552693194836) (lf 2751782921) (lf 2751782921)) (lf 120410416455883) (lf 1612345298024710182) (lf 3359067))) (node (node (node (lf 1695879) (lf 1572869) (lf 1695879) (lf 1695879)) (lf 12282282134) (lf 1531274456545656852) (lf 15906709713)) (node (node (lf 2214797333) (lf 1573009) (lf 2214797333) (lf 2214797333)) (lf 106115691405471) (lf 68725987057693) (lf 141304224555201)) (node (node (lf 53328528777241) (lf 12886392886) (lf 53328528777241) (lf 53328528777241)) (lf 56630151028807) (lf 123710025179345) (lf 3391797)) (node (node (lf 4094009387) (lf 128657893703776) (lf 4094009387) (lf 4094009387)) (lf 7315529805) (lf 136904835915977) (lf 3424613)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (lf 91277957943850287122169894) (lf 7449731147) (lf 59930565189709)) (node (node (lf 3422773267) (lf 1187847) (lf 3422773267) (lf 3422773267)) (lf 34638576115739) (lf 122609976533143) (lf 140754200363224)) (node (node (lf 2214830107) (lf 16912621692) (lf 2214830107) (lf 2214830107)) (lf 1153027620096835744) (lf 8265136760400524181660) (lf 3195149)) (node (node (lf 29139809902627) (lf 136351925076026) (lf 29139809902627) (lf 29139809902627)) (lf 1646665) (lf 7181492323) (lf 3162439))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 12953460909) (lf 53331750395977) (lf 16980484301)) (node (node (lf 83418980840616371454885892) (lf 14227767303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11658617006051033448476) (lf 1117015867454570708) (lf 1711438235534458940)) (node (node (lf 12684861589) (lf 12080021544) (lf 12684861589) (lf 12684861589)) (lf 55530236715075) (lf 6376087583) (lf 3211543)) (node (node (lf 56627600613411) (lf 125357748158536) (lf 56627600613411) (lf 56627600613411)) (lf 7969930299079227113608) (lf 128108474179749) (lf 3342673))) (node (node (node (lf 918828892453732484) (lf 1187845) (lf 918828892453732484) (lf 918828892453732484)) (lf 103915996881045) (lf 6107619411) (lf 16040943791)) (node (node (lf 100615985488019) (lf 16912539772) (lf 100615985488019) (lf 100615985488019)) (lf 9298023808194401632412) (lf 53332555817037) (lf 1720445433782452286)) (node (node (lf 10805829787) (lf 12886376500) (lf 10805829787) (lf 10805829787)) (lf 125907840344261) (lf 1843297) (lf 3424547)) (node (node (lf 58827831877675) (lf 126458199326806) (lf 58827831877675) (lf 58827831877675)) (lf 129207314784459) (lf 131407277777063) (lf 3277149))) (node (node (node (lf 927837191354318982) (lf 14228168788) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421721) (lf 121510330671253) (lf 17248886993)) (node (node (lf 50031738724379) (lf 14228267092) (lf 50031738724379) (lf 50031738724379)) (lf 105015911309471) (lf 105181121531399715726917660) (lf 17248821441)) (node (node (lf 123708011454621) (lf 119858981978166) (lf 123708011454621) (lf 123708011454621)) (lf 98530627489893313900199942) (lf 141302345490593) (lf 3522871)) (node (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 14027432139) (lf 16712016073) (lf 3408231)))) (node (node (node (node (lf 172037) (lf 3539315) (lf 172037) (lf 172037)) (lf 16040468655) (lf 14027448523) (lf 68726792429645)) (node (node (lf 10403111059) (lf 327687) (lf 10403111059) (lf 10403111059)) (lf 11584834534455804051482) (lf 122060220711062) (lf 140754200363224)) (node (node (lf 2214830101) (lf 12482723864) (lf 2214830101) (lf 2214830101)) (lf 5570601027) (lf 9298167940976408625308) (lf 3326221)) (node (node (lf 55528357437477) (lf 14362869846) (lf 55528357437477) (lf 55528357437477)) (lf 12101424440460528091144) (lf 7181459491) (lf 3408201))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 79174032212100) (lf 79174032212100)) (lf 3557187619) (lf 14027448525) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 14630469639) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472891) (lf 1794139) (lf 17249050861)) (node (node (lf 1302559) (lf 13422362664) (lf 1302559) (lf 1302559)) (lf 55530505183301) (lf 123710025195735) (lf 3408153)) (node (node (lf 100617059360931) (lf 138551887888456) (lf 100617059360931) (lf 100617059360931)) (lf 8560262142083443753096) (lf 127558718357668) (lf 3473749))) (node (node (node (lf 385055) (lf 327685) (lf 385055) (lf 385055)) (lf 103366241058964) (lf 6107586579) (lf 16040960233)) (node (node (lf 819742003734659206) (lf 1187880) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638576148511) (lf 68725718605909) (lf 8658067553)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 8412634141899923931268) (lf 12987084341976450695200) (lf 3162411)) (node (node (lf 10994736874783114616866) (lf 123159932829786) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 981897982156300482) (lf 130857454854310) (lf 3342687))) (node (node (node (lf 663569) (lf 14630821978) (lf 663569) (lf 663569)) (lf 8120623129) (lf 120960574849172) (lf 1153052362330144944)) (node (node (lf 10404224882845128286226) (lf 14630920282) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 860289795624386718) (lf 123709890977949) (lf 3195139)) (node (node (lf 1335331) (lf 128655075131446) (lf 1335331) (lf 1335331)) (lf 127007083520195) (lf 123709890896033) (lf 3440955)) (node (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 15906513101) (lf 61030211084363) (lf 3539303))))) (node (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 1695823) (lf 13355938164705535475786)) (node (node (lf 1204243) (lf 15436128358) (lf 1204243) (lf 1204243)) (lf 1405189058061467672) (lf 1540282755446358038) (lf 811091)) (node (node (lf 102814874558611) (lf 15435874321) (lf 102814874558611) (lf 102814874558611)) (lf 106115557105825) (lf 139103322218709) (lf 3416479)) (node (node (lf 3422904355) (lf 116560715481146) (lf 3422904355) (lf 3422904355)) (lf 127007486173379) (lf 9445746397716005126304) (lf 3277119))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 16040714443) (lf 16980484331)) (node (node (lf 46731190509587) (lf 12214919222) (lf 46731190509587) (lf 46731190509587)) (lf 33539064504365) (lf 136904298930391) (lf 1925307)) (node (node (lf 85837127663781805736280084) (lf 14630469656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 6644392003) (lf 53332690001951) (lf 3293455)) (node (node (lf 125906229436579) (lf 15705047146) (lf 125906229436579) (lf 125906229436579)) (lf 119310502125765) (lf 1603340847750594628) (lf 3195211))) (node (node (node (lf 9887797121271134814212) (lf 3473791) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840803) (lf 15101206733) (lf 7449960527)) (node (node (lf 47830836387863) (lf 15435874311) (lf 47830836387863) (lf 47830836387863)) (lf 139101174472885) (lf 12765561280206010400794) (lf 139104127525053)) (node (node (lf 2080595991) (lf 15301640232) (lf 2080595991) (lf 2080595991)) (lf 112713432342723) (lf 122610245099727) (lf 3277083)) (node (node (lf 1035923583015338118) (lf 126458065109076) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12175256455500821782594) (lf 61029808365607) (lf 3473751))) (node (node (node (lf 1695889) (lf 12214902838) (lf 1695889) (lf 1695889)) (lf 105015642742935) (lf 1531274456545771540) (lf 16040927441)) (node (node (lf 1677910037) (lf 12482723857) (lf 1677910037) (lf 1677910037)) (lf 11732412989545260630046) (lf 68725987057749) (lf 141304224751809)) (node (node (lf 8191210140627843104918) (lf 136351522422836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 47833655337027) (lf 123710025212113) (lf 3457327)) (node (node (lf 1053944578930204834) (lf 138553095848026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7315497035) (lf 128108608659657) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 7449468971) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 16644087928) (lf 1812127763) (lf 1812127763)) (lf 33539064487979) (lf 122610110881991) (lf 2039929)) (node (node (lf 837756402579759250) (lf 16643981329) (lf 837756402579759250) (lf 837756402579759250)) (lf 1153027620231151776) (lf 139103053717709) (lf 3547567)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 8486430125394151096454) (lf 7181475939) (lf 3178821))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 26941189365801) (lf 8781650092566125297862) (lf 16980484325)) (node (node (lf 46732801187861) (lf 1572999) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860061) (lf 136903762026697) (lf 70926889492573)) (node (node (lf 10805813397) (lf 15704342552) (lf 10805813397) (lf 10805813397)) (lf 111063963566275) (lf 6376087639) (lf 3227925)) (node (node (lf 1026919682631049348) (lf 117661166649416) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128107132035269) (lf 1603340847750348836) (lf 3178833))) (node (node (node (lf 1417373) (lf 3211649) (lf 1417373) (lf 1417373)) (lf 33538661834789) (lf 6107603027) (lf 13503516619794991923246)) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100905971869) (lf 999920078253801626) (lf 210015311741022)) (node (node (lf 6375596055) (lf 16912449576) (lf 6375596055) (lf 6375596055)) (lf 125907840311491) (lf 1008928926708908190) (lf 3211553)) (node (node (lf 2751766537) (lf 119861129461846) (lf 2751766537) (lf 2751766537)) (lf 129206509478091) (lf 1612349146650951718) (lf 3391835))) (node (node (node (lf 1433759) (lf 13422362629) (lf 1433759) (lf 1433759)) (lf 104465886920854) (lf 121510599237829) (lf 15906709681)) (node (node (lf 10330320810210796666888) (lf 13422362641) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115691372719) (lf 68725718556749) (lf 17249018081)) (node (node (lf 10625473221738958618640) (lf 109963377180726) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 56630687899719) (lf 141302345490649) (lf 3424565)) (node (node (lf 7315234859) (lf 136354475212896) (lf 7315234859) (lf 7315234859)) (lf 6241755205) (lf 16712016101) (lf 3457381)))) (node (node (node (node (lf 873787397950718084) (lf 3424627) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 6375989319) (lf 59930565189677)) (node (node (lf 82814444134824463330082835) (lf 1187975) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638576050203) (lf 122060287959238) (lf 17181909224)) (node (node (lf 1946378261) (lf 327704) (lf 1946378261) (lf 1946378261)) (lf 1597507) (lf 9298167940976811344028) (lf 3244301)) (node (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (lf 44535120453701) (lf 6913024067) (lf 3227975))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (lf 864788446912544912) (lf 12396576851988690042896) (lf 16980484269)) (node (node (lf 99516339626131) (lf 14228185172) (lf 99516339626131) (lf 99516339626131)) (lf 106115557187765) (lf 1117012018962530504) (lf 1711438235534327868)) (node (node (lf 14832345237) (lf 12214255656) (lf 14832345237) (lf 14832345237)) (lf 46734412128323) (lf 6376054863) (lf 3227927)) (node (node (lf 56628003282983) (lf 126457259802696) (lf 56628003282983) (lf 56628003282983)) (lf 8560226109437932765320) (lf 130307497435301) (lf 3375445))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 12617949348) (lf 5839151171) (lf 16040911055)) (node (node (lf 118208171532435) (lf 196625) (lf 118208171532435) (lf 118208171532435)) (lf 9298010295745849426076) (lf 68725987057755) (lf 210014103650366)) (node (node (lf 10805829783) (lf 109963242962996) (lf 10805829783) (lf 10805829783)) (lf 125908377215173) (lf 70925010329693) (lf 3457315)) (node (node (lf 58827831894059) (lf 128657222615126) (lf 58827831894059) (lf 58827831894059)) (lf 120410416439491) (lf 128108608413863) (lf 3342685))) (node (node (node (lf 1187857) (lf 14362001413) (lf 1187857) (lf 1187857)) (lf 8120623157) (lf 120960776315076) (lf 17248886961)) (node (node (lf 32437673615379) (lf 14362001425) (lf 32437673615379) (lf 32437673615379)) (lf 864796144299327662) (lf 123709890978005) (lf 1157563659344150720)) (node (node (lf 864779649745649808) (lf 123157516910646) (lf 864779649745649808) (lf 864779649745649808)) (lf 98531217785703672605851654) (lf 123709890961617) (lf 3178809)) (node (node (lf 90673421238059478307651620) (lf 136354743648356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13758980293) (lf 1117020816129425608) (lf 3424615)))) (node (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (lf 11745452199) (lf 14027448519) (lf 68726792429613)) (node (node (lf 84672462880915) (lf 1105960) (lf 84672462880915) (lf 84672462880915)) (lf 11584834534455803985946) (lf 123709622509781) (lf 2072811)) (node (node (lf 4093911069) (lf 1572888) (lf 4093911069) (lf 4093911069)) (lf 6644342851) (lf 1826911) (lf 3162383)) (node (node (lf 55528894308389) (lf 14631305306) (lf 55528894308389) (lf 55528894308389)) (lf 1477220814650114056) (lf 1876069) (lf 3424585))) (node (node (node (lf 237585) (lf 3359103) (lf 237585) (lf 237585)) (lf 3557187603) (lf 14027448521) (lf 1957999)) (node (node (lf 810733704834072708) (lf 14630838362) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916399665325) (lf 50033349713947) (lf 16980484317)) (node (node (lf 2214846491) (lf 14227767336) (lf 2214846491) (lf 2214846491)) (lf 55531042054213) (lf 123710025195727) (lf 3424537)) (node (node (lf 127005338427555) (lf 117661971955796) (lf 127005338427555) (lf 127005338427555)) (lf 1663051) (lf 129757741613220) (lf 3490133))) (node (node (node (lf 647199) (lf 1089576) (lf 647199) (lf 647199)) (lf 103366241058964) (lf 1744981) (lf 17248936173)) (node (node (lf 963857191810515078) (lf 12080021521) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228341815) (lf 51133398294557) (lf 8658034785)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (lf 8412670170696942895236) (lf 106390194929471084095471648) (lf 3244331)) (node (node (lf 102816082649251) (lf 125358956118106) (lf 102816082649251) (lf 102816082649251)) (lf 1053955576194228418) (lf 127558852591782) (lf 3375457))) (node (node (node (lf 1187977) (lf 15033171973) (lf 1187977) (lf 1187977)) (lf 3557105689) (lf 1761367) (lf 1071986469257216176)) (node (node (lf 10404368998033204142098) (lf 15033171985) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691421873) (lf 121510733455565) (lf 3219847)) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (lf 118211393167559) (lf 123709622460577) (lf 3506491)) (node (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 14832738501) (lf 61030211084331) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be647686f91222295437c891111ba067c470859f01060204026804b0d260c54163863d0bd21be44888693010a020c033806516791c1e50387ec8df31be4383882311da2d8452e88dc96c719042e54a5d810602040cf88e1058e29743484b61922a1b6c3484b5f867a169a5aec33506ce0e7a5adc6a10aa51be637c8b5992222d5e46e828511b12d5637486c896a71bac3644b518c261ad25a7c1b90b992d2e1528256965b11442298a1a8fd7163c30a83410b4d1be63f5890d0b1e1be45964b498bd22d0e3728696965b169c30886131691215e050825a8df702140418b2c8df323740cf88e1032e06743dc8193112a215403b804910ae2d0c47c8b4b11e212bc25888f5120223641a08339089a2d3423384e9008e1c4c37d86f90006021c060825a969b225442a8077014a02ac50d4b4b8b4a23740cf88e11066064c19f88f50b3e01340258b4b0c7a1b0412b4b49969224525a5c4ad1202095c1528b49122a1b7435a4b49810a020c03380650dca1a145a3c6810bd2196a5a2c2410d192d0e25484a311e20cfc47a46fd905e1bf250fca1f00c12d060648488967f183430483e7078d2a660568a98967b196c3404b3b8e26011a504ca0910492ce62268b37815a119a59ac8230d212cce37a88ec94e729cc2d34a1d8df62872598c36f09092cbe152831511d92cae595882a965b18443424b2b8e1a119a594c33f164f169c592ca7108c92c8e030864f0e4e1f6c4074b2183aa076426184c101ea03ec1e283c114351e9641687a485a70cac1fb836085a30b4c02782d0963f062c12d4b1d8b1a163c4fe865114012b0e2238ac294ef0b2c53b4b1b87fa0fec2dc4b198cb206fc2ee4af987162be258bc3ff06b52c561c48b130bb6127432c865701b601d2589c0150712176c2ef865903892c464f484a713a52c3e58789b3094e26ba587c4a909622742586c3ff06c12c2e040808511f22404253858896131a8429189e4960f0b1c12c4b058702176a581c5430b012c06517869095ff1a1410e867a95fb211457dc7090d211e8640887a095f3195c2ed4af78c2216e257ac2df157d2bce537882294b7296c2e44af1953e21da577c6b315db29ac4184aeb8e221fcc2e64ae980322162573c5f50d352b962928abf15c7295c24247c5904e1f12570ca2109092ac642087c0954f1bc434c4a97948e1fa2545c5e90bde29f653e88848033006455d888c94fb2b24440478780c20b9c392880d0f0d214e1b785c88e671ccc416874c881b103455847dd8042007454b4729856e095a382c7dd0037018438287288033214c0618a8b0192219453e886d00361c4434c883f154e21fc256887304d61a5c177826d153e1ee4383879d00312a9e13582f105b221542aa8abf0dba22441638aa704b204bc0bc4adf85560a7256ecacd0d9d2b6e3f988410f352a2e43b80c314fa214c34b886d0bd22174545827910c92b663dc88350fc12b5e11c886095ab0ca41c74ad38c961b3a568c63100a92b3e312867e959b29ac3f44acb94e62912564c021003e2992563c3570b712b1631a8684958718c43424a178c6a285a52dca5b0ff52ae650387ba955316342e44a518b1a173200dc01b10a72ae4430401b8f3609b4135869905de1a5c00ccaa910a6008400d80190b86071c008818b04ae096c16280c1095e2942560c2e904d52afe29286d2957b0e0c2ed4abb850a217255cc27f10b92ade3678ab594d61f7a559c22500e92ac620786ce8edb20d43b64aaf8f3a2ab641a87ea955717d434a45d18c821742384c70910491d06416874088371b4c20d86d08e8720bc3a14aa98bd22212553c6e70d2e0064163826d04ae0c540c581fd0bde06b2552c3cb065d2a8e24284190d9d2a86388883f0da52a7e010801d15312a762f7869495370d6402a4a99889a11a231dc63b00a92a5e273846c952b06340f14a9390462a4641a8832951f1bcc34a4a8d89461a6a545c853003209b41358225038e00440c5825704b60b1418180c11513128c34c4a4f804200745274a878dde1a62542c4a30d292a0e2f486949503179434d4a7f89521a5253ec6f110d929ee38387f494f31b7c29186d28ee3152424e470f8e1e1dc253bc2c900a91efe234870d8e1a1efa53ac6e70d3129ce2348a718fde20443de4a6f906a1ee2536c4a7149129ae420883e94d3291c4104a6789ae1ada532c58d0b551d6e40f875a94c717bc34b47798e221de2530c3831499297e1ab83bc94bb1b6418a4a5b873e1e8e38687a294b30dcc242841b0b91295e3e288271089295637886968f2f207c3cb4a538b2a1a32528c86f06de0e7a296c4550a5a0dcc2424a4f889e11a2526c4a10935292e163831494931bbc34a4a4790821fca522c33f0b55290e2c685a894830b0c02a4a3f889e1a3251ec4a3093128ee2de85bb080218cc02a4a398b7a16ec200835a946710ac5194a378db61b4251ac58f0c26181a3ffc8410ffd28ce11480749463163c3064a2f8fd620d44114a2d90221fe2506ca0d000528ae050846694530ce42d34a278e161fba512c19f1289288e19f846494431f0438887b69433000c0d08a18943f1c8437fc0470dfe1c5250ec6f90005286e0018a19808e1be44168712942f18dc02a4a158f4a20b43d74a1385be1b42508c383092d283e19f89b2941b018437e882f0e41282e390806094131acc503c709106d) (ReplayFast.packedGroup 6 0xf7a419c5c9152e169a412c68d16ea1212389c9090f8224543628911120a2c2c28c84d10db61c4c48084f711ea11343488bbf10460cfc41a88f110661acc2f58bc68e271f0448a86c512221b6c4828b0b00ee215426885250d22208c4128835104e20cc3f188450d6e1acc2ad855d140e2afc08f81f50c2618742068213008e193c389880b905a202a39cc061019e1c94406873896c3119453885aa8f73225c24246c58a321ee428088f5171e24143728b0b09f624045cf890909a21b1429285f516e623c23dcc519122a1ee427b89010dba14643dc84f712022c2c2688b6116de17bc48286a50df52dbe48a8b6d0a4a2e825b0c4d10a322c2c5cf87b909ee24045b085ef12122454042808316de1844312890d0c822bbc5034b6188fe01fc47889151212021404180650096019c02689050b1a1a94486863d0cb6184c33f8b9716c101fe2fa807e9797184c3594b4d836217323dcc91516162e7c2b280850102012402684d111ea14743778589096223644788909089a0dbc5e58905010a020c2f786850d061844312863f121a16543dc88350fea17223dcc7b91066200440a846508ce1aec304868d06760ccc0c381ed16992f2e19f84650f7220d43ce8bcb073d2f3e32885da959f02140418651159d297e2578a5e8f77209c3dd4b9f8bd22db434b47ed904e1fb2585c5190d422c2a39fc8270e7d1b1e363884696172d5c4888565173e15543778b0a973f23e45ab8911009201345cf851c972f2e5c359479f904e1e7a5e6c4a114212f2e01d88dc9783047c2ae4bb78b2a19045bc47c18d4214623bac78d0ee91b1e51685c88d7f20d45e045198aca02140408049009a1f0428c8515176e146a28cc6bf12221464283890111fa1b7c2918691104a209c3634b8186de2cf624285c9112f28b43e3407f810a01fc44b806707760ef41a483928c4f0214041863f0c821a04313890c8d7f2f2c28c87c10d3e1afc042808300ca019c5418b3c8d8b0214041806500ce1b145c0868497971b9428c4bc9970e1b3a5e3c08501061844309867f0ca2243228cc5650f8201240268518978b18fc3684bc385b209a228cc08501021464599858894bf17cc52f4bc190661aca52fc08500fe297a5dfc69115e611925dcc5f1158d2ede3748588971f18bc04280830dca2e0e2f78684968f148c36f87f995fa1b3a3e0c565009201343fc85550af21f0447c8b0b093e244428d883f977223623f9c33108c91f063fc88fd0092013426884551706244425684b111ea146c46c88f10fe6241419f84650f6e21043e0883f0a5e2dcc4848b8f0c7e2d1a3f9cb831222013402487f9095a146c46c88f511fa15e4268852f176e02b43f98696970723f42978b82977b17c434247238e460182504ca090d212eee1b7848895272a4c3484bab8bc616e25c1c7f90af2020c0408bab11da0c541638b8297730a0c5dbc8ed16f623825d5c7f90af2134448a86db175623b23fcc8fd0092013428a8519120202140418bb7122212bc25188f111f2115429086e50ff217a435f86848ff31b94042808312120dbc24287c70f9220443f387f910922ee436286810bde189c482890d0b1a2d825dcc6e50106020431f86d705b20c4c4764bb791b20a0c4708a4b8106020447686eb14951b1e36f80850106020442286cf0da618fc16c88ed0dd61b1a5dac0610e4a20343a8816e8d8f1b1c3404ab5956a15723f2c7e70fc9174e1a885b90ba60cba5d9cbad0ab92ec615286b6975f0aac35b4bad95621f7a570c5eb0be224242c689048acb15945704ba7895a1a625d0c08501062e9a5cbca47106115965cb89150a3e134403380630aca244436d88ed17422eae041808106260c5416c82a50da62ea657686b6974f1a1434186110c7e2e963598ba395da1b3a5d0c5690996153a2b2c565173f128c5cecb6d0d312e6e17488e89733157435b8a910fc12e5e2b2806700c61404283854e972b16542e44b93817609725c8c19f1485159602680490aca132c28a46c5810a020c34186c50cfd2e3e04280830dca17a43414b8d8c22169a5c5c08500fe0e0c2f684a907752e26254869a96f306e42e545658aca15a45bc8699122129ee0dc868d0b9629ec40a4773904e1dca5c3c8450fef209c3fb4b8590921c342324b7996f22e0e5be88e09703189c32d4b7f85b21b5a5bec28311b12de62b48b7911da2dee041808114952de6570804d0092147429e851a96ef18bc2dd4b758f8620d440a4b73889a0dbc19f848514421192570c06700c6132c2a946c78d8e0c423f9c44d0be61794478890906de1fbe5708b6a8e232ac4410470b8192121a37dc7f30df224342c786fb120212c425688f111ea113419f8a450fd21fbc388870b0f82204c41f87bd0d1a11942688b72968f121c36b80c301920b645a34b73810a020c04086ef0d06161c31f851f0dae121c16c826301862d1e13588e48df724343f986f90b1e167c29286fb0b521fa4388883f168e0214041804d00961b6437286cf0c7a18fc33f4b478d2e1fce37c890d0b1e17d45a388f10b521fa438887f316c12dc62268464968f2434042808300ce019430886fb0d262d1a37dc613122a1b9437d4b6f8d0a2db637888ec96d711342334b69808e0f1c3d2871296032c042d44b618bd22d844844b67838217825b2c1c10bbd2d861b78a5d8c821722503c5250d9d)) (q (ReplayFast.packedGroup 6 0x22c0a380fd0812084c619c743141530c65ec8945128e24fc49a8941128608ec22a8afd185f227442e88db0da60b8c170869109a6208c4158a6f0ece1da43f28467098613042c885930ab6022c2048a0c97b30a044ac895f12ba134c2278691168e208c410882b14de1d9c5588a6b0fca130c36980f905c22f62616c59314192f664ac895f1142237c4ae895b09a6113c24284670aba130c2438419023a022c0728a0b0e5a02c25ebc455090d2d8e49d828112a909de13b827b16c509de49a8277126d2d8e140895096132c244ee852f13a12c262918525139d235658489ee91a327bc26b89e4919b02f416282589193032424548bf917e24dc462c285123522fe13e827b122d22ee4be861312f122de0ad817891672b4402a83590b7d22ae1118227032106fe0df85e0914f17c42dc48a38bd6176a44fc039006a126a44dc4290725224e2ca8b62911f221c4c1488b85be25b2443c87512d9220e5b7887d8c26169a43cc58f0b4d009e0138bd890eb0b7c369454d80de1542012c027004a096a2a5c54d00e2152a438c06d00d21542435c16301bd21061a983b49033206442086b290cf11ec09b847690b7036413548418d6a0aac4af84d712b920b6008882c906b0144087482f807200dc2f0481b831a206a416c0bb104f096c12c82030359206640c86b2903f12bc2f6869a903b12bc2f9869a903707e40d54819931a135c4c54817833a290a409c6dd140d005e43c8016902321d440b480d90ce204a3f3c89310211f6e447880c8fa7222c3f347cf90e21f6a3e6c8630fa51f2642d87ce8f57221c3e647a791061f223c5c85f0f5501d643587a6806721f43c54023804600ca007c00f00e9003600680748017002c03a40179176005a40bc8b7002d204e45380169023235400b480d91a2005a3f3c8cd002d1f6e45980168fa7228c00b47cf9136005a3e6c8c9002d1f2646280168f57227c00b47a79156005a3c5c8bf002d01ae035801680d301a400b40398072005a01bc037002d01b60368016806b00d400b40478f16011a001c78b000501863ed80608e33203438c4703901a1c0a3c6c80d0f551c0640f87008e6f207c39b472f903e1cba3c2c82f0f4d1cb6417872c8ef720b43c2475d905a1d723a9c8270ea51c9641387248ed320d45eb4727906a1c9a3b3c8350f9d1d9641a877a8e9721043a5476390821f320fbc78d03ed1c763c6871c82a71e340a941278f1a049a04bc78d012d1d663f387d28eaf1f9c3e4421590220852395c8110e55062640881888d1b2074346475590361a323a9c8170d191d2e409868c8e932064346424b8ed2092a10ac767042907de3b281f68e571d8c0fb41898eae0622393c75303111c963aa81888e3b1d640c441538e96054a093c749024d025e395809680c31c9c03047198e4a0182023c71d008d1c5e38b80468e071c6402340038e06000a380c701000530ae2c78a3e906716344194b15801e2c52589c00f16252f8e01c8be280ff12bc03f45d18b2a17425c4c5e717c9034601680d082df01ec0b740b3803a02ca05ac01d0169034e01680d2819f00b406741bb805e06ea1bac03106e90dde0188376868b00841a2434380420d0a21cc07d087110de03e8436816300740584b178be62e22586c6e716f52b3e2f18ace95ab00e456a402980522c5a225c02916190e4e01c8392871b00e41c6439180720e421c7c039071d0d7e014835e846f021422540bf804a02fa060c025018105de0418236807b02040bb4033806600f20bdc08102f505e60408178946700e451940dd806a037206fc03501bd038e01a80e281c300d407041cb806e072a0e2c03703890d6e014835a835f009c0d741c9806e07220e3c037038d0d86014836086bb00a41ae436380520d8a0d6c027035906ae01381aa97fb02045fe4b0b87ee2c2a169c02905a5294e25b8580902b20d440a8a52985305d418a4c278cfa108c34243db87b610ba612c6dd1385201640888048edf209c3b74c158a5e2702400c83510011c86094830e8e2b306432380610e4220bc38a8c150c3618640234c2386960cba610c3550b81307e22a89be983b111c2c34c1b8c5218ac02a471f8e3e01825cac36f172930662768c1785661ada60ac6b50d660acc15884eb008d0b961728c138a561b4a38dc0470fb61c6a608c52f08aa1212607c6870b4d303626b89c087fb19f41fe8682981705d41884c098b1a271237ec6fd00051e4602383430e2e207c3c84c078c7e0d942ed4c0589ae1aca601c523180319043674bff8a3e1b3a5fec155025205e25fdca690d212fe615286b497ef0e1424b4bf587b20cba5f9c45513812fc637a84490d052fbe1aa85b897db06c4061826e95a318cc5684795905a1e525f5c24105be0a725f4ca1312d92f9e0e0827097cb0e042ef42f982c2059451e42f785f201bc17b4bc1906e1f8c2768bc10d6d2f8e1c6841f085619fa5f0c5110a1e01525efc50b0a1a01525eec16505f52f6e12d8257026a030251cca3917b300a42de4b298b1a2ca2593c44f164d2f5e40a868c94b700ec52d4aaf955e0e7a559c03715652f5619f899897a72e844cc4bd1930e26144c58ba1889e288a5cfc4a915552e5e19f8b60915f22bc03a4b8f847608e44b54b75894611e251fc33f147e169c513881896df16342c789fa968b2d145ba870a8e3f20b438f4b0b8656) (ReplayFast.packedGroup 6 0x2afc63088451086211c42487c50ea61d9c3f28485090e091c120824912a230c4260855b09860f8c07a82149863136426a82158186237c45088610d3e259434c826d123212bc0d880c712ae0d9c1b587010e461c5c117864903ae08525e8c2d908aa08ec62b8c5d04fe163c618473988aa2f444b48c6118d22afc42287c50ea6121c120873898d30b7c4a8869f0d2e259463288450f8a121c633c0c304d5319636786410bd2258a630c58f18bf1a7c4b24c5b81f6286a5e8c45504762f444a78c5d0eaa1da43ab8c5a98bb163c5ecc69f12952f465e8823b08aa2f6462bc76910861b4a5eccbd9189f09fc4994bd988aa2afc42287c5090e030c5ec4c4d8dfa1cd40674bd98b1e09ac618870b17b130c634f892e97a3067c11d845508be30c43a587550ed220943ef876b0eae1d64421848715d21d460a6879900620b8436784190e321c7c3988751189a130c2ae80f517a1313611d84d909aa2cec1538253011209fc0594c318b1a30c44ff8c4b8bd21a5a618c58f0b1a1a5c34f85e913f52f6634f897c97a309fc0b74a4f901e193a47ec5ed0d291e6603e807b0ac11e564f8895f04761a7c4f6858f104a1a6434b84af13660dbc2f489ea863f0c7c16c8794806723f4007800b001a00ca1bbc3250ab5000e1a280030f250c96192840b08ce1194054839707d20dda3cacb090f321e543698845108621243dd87c50fca2f446188c4d189e11542428487149e24fc5ec89ca949f1d9c52784d308ce1304232855b0aba0474044832107ca0cfc03e8c4a989f27645ec8940989b27dc5ec8946989700c462f8c5d126a310e11d87689863250c5ec89e497a325145ec89ee8f332c244c6898710d222a44c789531316262426986d3189e113c4228a6f0ece1f145e88b7116d6130c2608395067202bc0548c608f2b2c243ca89c5138226fc4ac89cd0da6115411d8845189a1d4a3cacb090f2a274c4e7895b13a21b4c22784d31896210a3cac44d0f2a277c4ae89e70da608ec4228c430ea51e5622687991102230c4f4896109a608ec3698845108621243dd87c50ea61d9c3f2846516d6121419284c10ab60f941cb80a90f291e662268799126a257c43088a111be1b4c2698845108621243dd87c50ece1f942328b6b090a121c260855d067e0d0419c811d0112317a3ccc6d30476113442288430f761f143a98767149e121461884d3098210443cc4c3198ae27c218fc31f1861318e3b187ff1642182218fcb09063e26344c388691152239c4c7895313162624269844f189e29bc3b38bd108ca2dac26184c1072a0ce405780a918c21d5c55888490fbe1b4c367855d028610541098c33986603f2630c485090e31740a3876901fa08f43808744989f261c4c6898b089e134c47388a90f861f844218485090e156c2ae86d30d9e102c0a0821300361c643da8747189e130c3e887bb17a211941ca8341086d313e0a0808f022a03f218fcb09063e256449a895f12c2218445088df12ba256c269844f189e29bc3b384650986130419f8341067203e407a80fb18be12143ab88490da61b3c1708295082a282c3b485930df9317e556841118ba1da4123870118a21ea438b83c90c2e205a62ec58d0b263142627c95912b6113c3e18843090e21d439cc0c304d6254218fc23b16120c7c4e289bf139a270422a87390ed231362c78c498d3e272239cc9c108aa1f0c421848710ea030c1358970863f08ec5848c491102251c461890313d2274c4ef84d308aa313453787670ed211945b584c309820c7c05680a901f20f9462784850e721e562088377868a1e3c3ca8a1d0b320dda627c757156221243ef86d305c230d239cc485090e10441cb855b0fbe29ac369887505c21ce2626c45509a6240c46187c30fc2210c243855d0da605046264c4984762c24623844f189e25142698c5d14de1da4232858d067e2524624893c98bb250422787c318b7210c2438875018609ac49b4c5990ea314e3b48842989f113c5848c4f18a627c462b87c31086121c43a80c304d625da62bc23b0ed2163c34f89ec98a7113c11d84d318a61f0c3f08485090e156c2ae840b15d209cc13f873309861f443dd87990ea51cce0a080f501f605bc39980ce8f33164c2c8858d006211945b5833f01521e6262ac16f0e061d42629c4d3089e08ec53787670ed2293c2328b6b098613042c685910b26163c19f8341015e02b405480f918a2121455887df0ab61574204878d82de0f243c6875098a300c4208879986ee000c3cc4c4f889e23dc45c89d109a6312c3f088430da60b8c626c2e104fe30d2625c23b14de1da4232858d067e27544d78c498bda1a5a623c943188b09fc4934c438b1e310634f89e2987f139461ec34108c930ee1e487010f5130c65848c30985b16446164c379132235c4948c35124d30c661889cb111a27bc4a688cf121e27dc4f2899513b2259c269844f047630dc422884310921eec3a987670fca119c2c88593098615740458117015a287407c8c398e9a05ba61bc23b089e134c36986cf05c60b8413f8c350fc61f843dd87c50ea61d9c23384850b22164c261808b0832283261ac44f09a6156c2ae840d0e321d440b78115023a130c23387bb0fa130c6618898d130e22a4473898b1312134c2278691168e208c410882b14de1d9c5588a6b0fca119c26184c1090e1b4c2ad855d023a))) (q (q (ReplayFast.packedGroup 6 0x119419f89569877092412384d3089e211442188490f761d9c3f284650982156c19c8341067e102450e8c378f5e10da5ecc4d3089e148c46f88a110c22f6436986cf05c60b8434c84a91232255c052833f08ca1edc3b1874b098216442c9841514192f66269844f108a210c42487bb0ea61d9c3f284650b22164c2c784c30982156c1a080fb081230ea0fbc1f70eb7251439cc27f125107de01382150eb60a040fb446389d2139437f422f8d0e118c2d541f7989e07dc39c822e886b00ec19d843507451ce62918c44845f08bc4f28739188108be11782a784fe24c2117c6cf0da60b84171823b045e113c269827f186e1a7c3f187e1125e1d4c3b38605098108be3678697189219045ec41f790861d9c422823b18c2272c44688cf121e279422784d30a461d4c26184c101ea03ec07c8c6d064e210c3b3884b164216741e083c30c021bf450e8b3b14160a9c0cd822f03ed31866308c4498e711442298a1c98c3318413f869718d317bc4954c61908a1eec13f86990952248c4908a23889e134c5114c2f84fe248a5ecc5e9138d1d6e11d894f127e250c22785230eb6253457e86cf0c7e2f644a3869f129632244a485e318c12f66291844f185d1d6e4a18523127e113c5ec823b1912312c4a44027842a009c4a2895f151231a2013c215004e24d454489670e670a1448c41bb88ba1c02013c215004e06ec1408c97151231b20ddc02717b2253a013c027042a31cc4a3894303761c9e544894c8377227442e88db0e6609dc1308b470d223264324875b0376208c2c7823b0ed2324c22e8701033207643934c998a462d1c34886490c8e20843918a6b05c61b4a639cc730429325e5448a04992b241c4638a1e98e70a0413f8a891261218e2fa89b48ea30e5c2ad40278ea2218c01387510a46250c639895c9927166c648c45b0ed132360b7856298f306dc0da8a0c804f1d440138863928a27bc140895e804f1d4410a8c77004e218a399c641168d153e26a8a9c804f009c2a788490fca210c3b288450e121fdc11d8691129a27941398c6d12fe19042ca8c89112617240db81b506ca1ccc1ab84a1149a219c23d80d9017d1cce22d888d119e11743808a1d0f3208ec4dd862f06da1c8c39982e3053a0a9415482a70d922cec2688a9d886a156a2a7c6cf0c8231e41408bd8804f2a746478027179a298455e842d02c6153a013cc7b122226a4013862f15f216e456c83590d0a29dc11a8be10d9131ee1418281122d318655e85db07162b646304c758b7a16e4635c20503553186317867a95b32c6c11b4a9d8bc6323a3a8c21509462a72399c45d08b603e450643778f4a2cea10ac2150ea20ddc4b4894f14c60a04502437794c631845318b0918f61a7c1bb8959126a257c4b3895d12ca11342698ad9108a210c42487c50ece1f9424384c30aba0a1413d873295b321d436789510c7e19044aa8c9112c50dde5848a6318f61a7c63a8c6b0476167c22a83770da62b6417182e10b8632246464ad988aa21d4367863f191e324c269862f0cf616e421883310ab62b642324c9392e2266c648c62f0cfa17742dd8235038206aa647c9fd0502252263dcc8f12be259c4ae8c7b18bd323e11d8c9108aa323c4f78691104620843b48ab114d6121436785c50bc627aa648c9c113ca1134348882310421da45588a6b090a1b3c2e285e313c1323e11d859f08aa0ddc3698c9105c60b842e18c890d3e323664688cb1216323c500437788aa211442487bb0f8a1c243a987e5090a121c348803115d2272c2698376992308ec36982e305c21a7c2f189fd191a241c4638c8f8d2220ac14187e5186932364e089c7139211546444c8b815a134c2334751842a298c3a84c898b2a19043b48c8790861b3a640c42b071931f62f285da8ea3085463b875112be218e4b3895d12aa218c470869f12ca31ec31785bb0b720d6453b86c9168e2f8431f81fd0cf931ee5a386410bc6258a3a8c75113b20a044a04751961231f463d894d15fa1b3c31f869f129616543a8894898f72c2463e8c8118f5321631785b899030a043438c6d0b2a27f44d488450f8a12142f1836513fa32045b2827312fd32061b289fd1902176a641c351065d320631786570b7616e40d5835706b208d411b868498ff178c2ed4c7d847631f44a6894308aa1da459a4c7d847631f43b4845518e531f64218c7b850231e6367863f18da19044fe87518c5e178c2dc867b0bb60d5c1ac831f883e08da10acb09042a27e44b089d313be08ec22a831f13ee1d4442287530d3e27d42ca8c4b13e51d46367869f0d2e27d432085e913e50c7e1408946842b0a2418f82150ea231de4b48a0518df0a044a747518ea231864ec89410502256a3a8cb090ea2257c43088a111be259c4ae845518c21a445a3882310421d9c3b48ab114d6091c1248485090e1b4c20c814d05c20a5439184c906421c023a8cb0918d631bc3a88c75928631ce14089e498e30b8c1708a1e8ea308ec22a874b10421d44348894c8ea3117c0cf8281111a08ec22a876910861b4c3aa87590eae1d2c3b587df0ea22092637c58f17b2163c1408c6d8d3e28023a8c751090d31ae4a28c69850227ba10acb09042a31764a0895b18af09fc4924215842a1e564a18c4512b91ce636786411896278210ac4550f2a1ce410a8c3192d22f46627894e842b0b6422a8bd1126a) (ReplayFast.packedGroup 6 0x83c5cf895691a3139c2ae816d1142237c0fb8a0b10c21bfc20c8957101f17d434b478b89ce1e2c403c19d0c3e32144ab84a9092e0e0c521896288c7228446f8a0b09ce218437f878d0f160cde50586ff0e3e118c1a080a5066e329c0cb85ac8fab255417082e305b2139c46f88a110c21adc35982a5055a0abc18781690f1a1bfc50585290aba1f7c53586cf0c8e03aa3c6c61d0f17298c4b0472d881e1c9e32480ea881f07dc38f8c550e9a0fb4646420f990a0cfc30e8197165a119207fca0b0dfe1864075c6a512c9028e193855d0ab605bc204874d041e167450e408981460a2401386ad0112251446d889d1286135c29180ff175e0b6417182e1106e20c441d893b0f761f1453587e501d624fc207894d122e1a64251855d128213ce0748bd6881f24ec4a289430a46227446d8283081d03ae291844f166e103a044c0a3004e09fc044892901fe249a044c27f125209fc051802709e603ac22f808881d70a0413f8027014613cc07582e105c60b6414486ad11a2233c48789a9175e20c441d8a6b0fca103a279c2e105c60b6414486ad03362ebc41b883110761d8c53587e5124e148c36784f311e622d4207899a89e7148c3dd82e30476113c3a984c109861054302832701ea083e232855d0ab60fa43c6419b89ce303208ec71f023a30e207fc4d70a462ebc57686d2811f051c04780fe81cf10cc1b583a08147028c3ad40d389e61c0c3ea40a381a612f411d80270556028c073893f11b621740cd86d3108a210c3e2870915221d945d78c190d6a0a7414d84eb03de1c0c3a38691129a1a5c34c84a3095e250449e8cb101fe051c245836f041d0686006878a833714944a08c9b0e4d039e11d82ab185e0a0413f80eb0da6211442188490ede1f143b287e5053a0a6c54884bd04760aac5d78c190d6a13ac0f7893111321a6465c879910b2039a0cac00d0fb503ae292893119721a62073cb3b0e061c5c3a08731196202cc07f8253028e0654245848706461c02051c0d3097a009c17182e1033624fc64d894d0d2e1a6425184af122e250449e8525014613b460c816d10761f942ae40a3913a236c0758061101e1c643a38a0b0a4a217411d82ab100e20dc418883b0ede1f143bc8a6b0fca1b3c20c86ff0146094c0d0872c814708ec07380a3091603fc1b782a103aa193a20cc4eb153903ae292836b0866106436788450f3e1f141d080eb0915201e42e88db05562ebc35a84eb0dfe187c396c5ef128d1066325820f8bd225220cdc0d3004e31b4617827f0113226417082e305b208ec15586ad05121a6434b84af1972235c48f8859124214941078837106220ec3b787c514d61f9420784eb09da315465d819b0e5a094c04480b2841f149442c88d705c20b8c11d82ab175e306435a84eb18d21bfc107876f0f8a106455b8cba88331c6c40385250e2a10643104c698c3e31a2044c08908b2121a62ac6ff18aa282a65fc2350d0932f632089fc99771d3c505816f0866158220cc19f0c3e094c37f870314161cc420c80b30112122a65cc4a31249315629481f7081a13ac62a8560996f06c41384cb5874623ba659c35708ed32c622c808f090d32be1a8847695c71a94500420f908a1f8c3a78a0b081a05bc2b0418182861572069c02701a61d6c2738baf106229ac36985290a561b44155823b0ef20a6c107829d106e1dbc3dd84bd0fba2a8c57188db113a1c64505874701fe02bc129846703023282571c7bb15461b4c294852b0da2083c3b784bd047609fc46b889915c532b6057825295c71c64505874701fe02bc1298467032a3282551c4530152119a069c0271952034c3ad4777945a1d221ccc53715450a1e29b8ae315a5034e17082df05c612f415584e7175e20dc418883b0f761cfc3b7877914d61f94656889d10ba236c347823b03ee1c7c50587230eee1d0c39b8287015a2cdc129846d16d6114c650894101a606040cc82a1128e03fc58b816d127a158c1cc80ee995b09fc2738baf10761f944188a6b106e1dbc3dd87ed05c20b8c11d82ab0fba07dc46b88991416298c495819f04a602a4653822f0ea532a66368c9b129931b614082a6881f1574367855b02d2103c18783130e3e07fc3a682d7022605ba0fbc52918d9009e01381f7195132ae2f58abc99531a844b443378156029459d83370df9329e2c985910df932962928c4e994727ac32089ec9943114422986fc993f023c0694c9d831e078264dc283122d326664b81c1093a151c6224c9783820e2c6224c93867e11a2642c33f08ca1a1c52244638e3e282c59d8463068211b219bc451066e1192636c40d0ab531ae0568c61867e11b262fc1b11125313e2268486989311343a9415b82b60c42622c00f001600da620c60907ce183261dc5bd0b72062c635462d8c5a16fa5ecc03b07452f462f185ba842b067c2d741f7804e1a845e84027842a009c0fb896917b2259c348895912be2574269844f0a46208c410876714d6130c26086d30d9e0a543b4869f0c0a25925ecc95912be2574269844f17b2258461d895f12ba148c34b8c6518bd30ee42287bb08ca0cc42f78c8497b3134c227852311be22845ec84670f6e29bc3b18a6b0fc2130c260869718ca1b4c367855b01f21054170829507c6006c3a587ad0b220f225ecc4d3089e148c450886117b230ec369829509861f4434c87bb0952)) (q (ReplayFast.packedGroup 6 0x119a541c6ef1505349e20b85c886d714dc1b584849a4b0ce43804d238dfa3392690c4a70931347e3788aaa9a3b078c32c821f0bb9346e323871e9a330fbc35947118e22122268bc31b078d060629381809a2b1c0c3c082b498270b8c60943eb87d20fac5b84d1395221acc53787690b421192688c6570bb9343e2538cc09a1b176c685c5df0cb20712684c5910b262872683c5870d26160a5a0c7550eae2d02682c4b11555340e2e680c718f134061a08339143533fe3a58830944311343858a21166d18f6028804f0c7933f62448cfb912e173267cc36f0076173467bcadb074133d61b88373141933ce16682cf00a9322e2278c8a87270ca41c9434387ca0d0a61acc350b4d33c62c98a19847a1d4a0ccc199143133be36881b1178533b6158861f0d6933ae2c9823d0ed133a601886ff19c9339e0ae80dc99cb105c0a88a0a99c71bc45314a9b88f211ec09c8a9a9483233452045b38b6616d42024ce1801a003c01a4cdf8a662b4a66ec6510bb92c0e2208b0299b71a9458584ce99b3126c2148ad499af1bbc5314cd5866211da669c331175533461ac8baa996b01f403c8cb4999f0cc44034ccd8a5e274a665c4470b15332611a8310998f113c2614cc5813202fa661c2350d0132ee3be884519753306379869899770a6c2ff86d0995b13c42778c70993f20c4649c763098102ce07d80f501653236386875498d3113449f4c6587520ca41ae4c5589ee11e261cc0ad19251c16382853a986b289c3a4463b8c7218ea2b2cc35010202142b2858a986b02040428588985b00c40168488981b011c3da42a984760aa46564127895613dc6594027804e1c9409386f112a92dde2e4868709092cb62f4869a95f713b415786b6956f1f8c5e0841916752aa63e287bb189e03945b541278e4a049a54ec2ad0d6906d62cc81b50b95284619583f706b923463f2855e907b113c232481986ae1f52403c0a108f91f5625084768e4b32a439280270de224ea392c72504fe247a363c64b06da1b1c569479f934a1e3660089a68f171a944d3473f95aa11ea396c44d09091cae2548a108e4b32a4378802688c71d8c3ef440f8c4a16e2153c2a7129908b62f18b76839f13640e741d39402163c4fb41cf81ea130a0e6c03b073d06f60e185e082a706f413440ff8256026c05f40eb8bce2af2051c6a11409022635088d2804f009c044893512be028c4ac80eb12ba135c09380ff108a210c42487f70fca08b207fc95f12ba148c26b88df1142218414486d30d9e1a5c17182e114c61a644b084a312b6115407f88190d6e1e3415781d281d7022401380a312b2257c49a81cd01d62114421884910961cfc3cf87c50fee2a443f2822d09d613b40e78152852309e448c415392b2237c450886112321a5c34c84a3095e256c4ab803b01ce0a4437f87170e5e0cdc2078a0b018e05ac0a980ef196202d2207c5ef0bd225844b1836f0c9a2aa219bc2e305c2282a148c2ad0d6a187c2f78960845b2a4446f88610d6e1acc15682af039e2464544895b0aba156c0b583ed0dfe237c45086970d3212bc4ab8433141617bc2f4896112c616341b781b70b9903ae0448027014625640e6895f039e1a5c63280ea83a7237c45088610c3e074a107c61f102d074e37f8a0b0bd22b4c4b141cf8a4a2a244ad41cd8112049e4b38733126903b636982e105c61adc359855b03ee0ab41f68a1e8147237c430895f126a0a2427380ed12ba148c22780a312ce049c422884310922a443b387e510321adc26184c103ea0f9c1578291008e1d4c3d683270c020f24204855a824f2574227895f0a46139c46f88a110c20a2436986cf05c60b84531896101fe206435b81f50f1a0abc14686ff0986282c3b187df03ed03fe41b88310ec6130c26080fb052a105461687528147113c29184e71142218414280ff108a210c42487bb15221d9c3f286b70986130415780fb01f20a44051875281ff148c36982e105c6237c4508c350fc22a4419b40ed92be139c49a840f12ce246413c895101da211442188490fda1eec54887e50d6e1acc3ea8a9d054a0ab4157820e81db103c4b389351232257c27388df11421cb441b8839107620f43f687bb0f3e1f940fb80ed157e1b44369895b14c6147c2958ab712c2201c38f80ff0f5e0114055816d08da158c19f843681db139c0fb87bb12aa237c450886105b20b8c1708a0b024e2344531855d055a25840b480ed033a187c1898467045a32840e9872a824f228417188df05c21c8c39b8a0b0e7e1eec3f6827909ce218428f852512b61e2c23182af015605b423381270d0e1a2c6508297193e03bc0e781cd0e491cb649a895f081e259c3ea8a9d0da5103e4af8935050a103c57e895f09ce237c45088610da21b4c2958691104620ac54887e50d6e1acc15682af0e5910d61fa8236881f2a4c19bc2e105c6139c46f88a110c21adc35982ad055e2bec3f18845081d03fe4af852b09ce24d407f88df1142218455b8a0b066e1bfc4b08b17086a255a55bc64d1896258a107c86111be139c2ad83ed0dfe1ec42ae816912aa228418782ef05e21c9c2038a6312c2083c21b472791c2002c007800d0f9903fe4af85290a56237c45088610e4e03fa54ec95f0a4a256c294852b09ce1acc35b82af055a237c45088610f1a1bfc50587270da221143f687bb14c6237c450886112c2) (q (ReplayFast.packedGroup 6 0x1fdc5a646279512018c06f890911f2092c480852511e20dbc46c80670aa21b14041808100ca01240268727017e11f41ae832b0c4e2b04189810f1736133c41284550065189e13a88e480ff047447a88ed0c4e1bc45cf807e8c4f047447a84af11da1bc447e411d8496240444a80770c4e242446e89150dba2f1c27386b3106e20c441d87ed0f7629ac3f28c0f11e22e2c47c8525157e204c5b5855d03ee06041098aa90239303e19f8c0f08c92376313890911da1b9c625462780ce019403188ed0c4e2454586872711ba09fc46c46278c4e23b4125890109ce1bc412589010dba020c0408313062a0b646e3c2a517521b42313c58d11da092c4808085010618fc31389150de21b7434086830c2217d46d388f09b8b139c3594dc381be365a35fc525089a139c35f84849b8316342e54bc78bd22f1a6dfc6130b1e2d442d482a50326095a5adc2691667062c0d646278dca189a41fc08501061844309867f0bc624122b2c4550a5e2cc2125cb3304951466008810e84972d6c28c824b11ea20fc48a8085010602042b28587095a147c48888ed0d22208c4108a9114d61b3c369863f05b21a04188861117f12d6e12588f5107e245436c8565095a2d6a28cc24b11ea13dc28c4dbd8da6368e0a684869a4718fc16c8a368d7f1afc3e14d13889a2efa570c4f10d6d0cee277833b08c9092e41f891504962b845adc6db12212b8612586d90aca021404086c50b0e147c6de86968e27344c1a2424b966615946d1844d11b211fc41f891508be22540428083010201dc42a87130b0e147c5ad86d30d9e18fc10986810d0618446de8911096e348c2f58ae10be2208c410890911ba24145568a910ed22ac41cc8b01041e2e443598d670e16121c0cb8cad00c203141254dbd9b46236444a807710aa12c42f785e911e2241446e89091aaa36ee1b78d030f352d6e6d1808501022ccc38985870a3e159422688450f8a1c2424283651a4612c44788b31121217a45e78b5b165f338c4764713907e2454599808301021344389884315222cbc35b471388be2ccc2b28da308fe1b1425b844d107e24543898d238d222442389c4d1112a0214041807710aa208c4148a6f152228b423384650d661c4c30889090d0a1a04570863f1a461da2389c5c309a21c4c35984650bce2bda1cccab114d60e626d1c8f916ae24443778da29b73211442187bb1522366c2324af786622bda6dacab91a5120fe374883e96b71bec482483f810a02046da85870aca018c033883f1222129c5ad4db78bc61a7c32d4db589f614626d9c25b013229da6d8c16b0ab928be3488a2f0b5536be30985a8981b303421b4dad8f6210da6d5ca2d108e204a6d4c44d1701369e2738da5867e169c51388390d65368e25385649b4309043bb4b9b847208ec5cd88e49b3f0e342ed4d9d866216e26cdc33115ee1aca1c9c3bb07260ef254ac2e9009e0964095812f05460c2c3538217152a095a6ccc96b176e264a6cbc26d1a6a09aa6cac0130181364612d8257026a364215fc2bf058201526c9c25b04ae16ec2de81350802364610380549a07291c5588b77090a122c325868708ae11646814b77948e2ac45bb4d8f894611da6c6c403027201520ddc45b037504a626786a902aa04a40874c338cae150c21747478ece130466386d3082a0524045811704261c643918a0b0e8e1c0465380fd048e1da208dc4c90982052408d8c328b6f1b2423e85b704b9362e0eb860c9b13112425585809b0f127c24b4b5f8c3a2d7a0b8c6f11b0a0c3c0b880549b0b1bc43bdc23506190ac615582b105ce1dec59d411f8832156c2ae8433023e287a406c8e5001a002c007880c9b071b6c4d54d8188921bd42c54d7f8042007c2d74d7d8bba176c1be81c1007135ee02388090c4133ce0b080dc8f932364006800f00161f22520c16101bd00160028a4099c300146794c99800a338231dc0050c752a6e0028a9a992f001464b4c45800a311260dc005193122ce00288b280d700140354871800a21c2034c00500d100d6002803480db00140364037800a00da44fc005113d00e60028038905f00144174be1800a2f82568c00515a12f7e0028bde97b7001460d4a77800a2f6a50bc005142d28ee0028a768f23001451d4055800a015218eca910ed21acc60c831d09d6139c3c84d798a5e1b3a6bbc12d021d35d60f482089ae707e40f04d71826605e26b7c137018135b60d682569ad706b412e4d698a4a156a0ccc34106720662691c689011a1b3c36885c90b960c640c282111a45358e22485eb076d205e52188171ac5359e0638539090d35960ce8d63832e286a579caf308d135862588d1e9abf036c1354ba78de62e9a6aec03b17b234c41cf4d5b82ba037a6acc4b10d29355e1b784550a4212126aac36f067e07326a9c4490769217e01d885e9aa314d43694d4f81b609c26a6c53715a5352e10c83129a9313745df4d47861e19dc1854d3f88aa34fa6a2c1b104d20b646a1c6410da1350619a85910b5534fe29784869a7b110433d485f86d20e7a3e6c0c3004b0b6413540098a5e1b4a003c4550a42121a002c009000e001401287cd0f9209fc42f4d3b89ce2dc269cc44d0ed134de2268488828b050c0a286d29a6b08940e34d33844e071a229c24508a61da2698c40b087134be1998a1a9a5b03246274d2b89ba1ada694c44f09ba) (ReplayFast.packedGroup 6 0x29ac4118a910a4a139c4098c190aba0a0c0fb86d3028a084c46c4d5b89ce2f2a67ac6dd1b890686019800f034123d6019826d0bbe23d42ee4ce781320372672c36d08660e8266ac47908fa12ac1ae4cd1806614142848054996700441368099104d01d6019800d0016003c03a4ca59b0628121f5c8450fc6149440986dd09ce0b946a6864d0ab62f0435b86b314160fac0fa86fe993b00cc1ab8cb30b7216f44338403040a01521eec897091503ce212832d07b9029e37f86fd014e03cc04b4c9581b209c263cc01301bd24060ae890098670e2c2208c3298a304bc01e4c4583ea35ea607c4dd0d6530362f385dc978f19044b2475d8eba2cea5dac23506292e8e019867d0cf608d42238bdf14761b225cec611086219ea21ac4e70a4a2dcc2268845108621243dd87c515221f945b88b6b090a1acc35b8d69068204841b9861f1819008e0198022883b107421a4b8385be09041324b59806615cc0ba8bdb0d012d5e19f8832969b070c2ee4b2f8dba2c32591c2df162f1da442186d6961b2e8c5e54187830e0772582c36f0c8220ca580ca6b0ec61b4c36784c1042610545914acf867e11342c68b310d5e1f0a559c58f10f91b2e19f844d0b1a0dbc35787c30fea2cc436585c88d5f2ab453785a70d5e119252fc36f106529762268b28922b254c1208950922333fc359490d931e067c49c4905809e1472480c09d021d23e6019800b1931066e0cd89c309ba27723f3c033001a003c00587e691eb058451948f1844e012a441c0db0931012e019804a864b1a1c1924725849a1c9228bc5f91105144e28980510a2d0ac615982b091db16346d248e9803e35920ccc01f033123960188cf491c300bc63c48d980f62ed2457c885192922563188cd090ab0c84628483f8b2a2972417c03119c90d0e18d83428e4f087c64e46e7831a35ca313c09d19cd0ee61dc841f0779092e019800d0016003c3d54085806622ba041cb0500c901fe1c088a280cf02746ad40658066002c007800d105d018e0198ab2809700346224049835616fa019c03311e2012448288ed16ae24442f9869700961b9c48a404b91da2d5c488806700ca018c025872711b209d44728049120a00cc4788b1711f2297c47a85f30496240459784e700fe1edc3dd8ab1106e2ebc58088e880972d640248905006623c42f98b1711f223b4586891500fe1edc558804b0092241401988f114be23d458b88f9089a17cc12589010d2e236436c870b11da23945868915189e139c0618db9004a1b4a040c2a50142096203fc0810c2200cc4788049120a16e403f835711e901fe02489050496240404084e70c2236745b840778022069c53b404b84961494480403391da2d3401986f100660124482808501062e0a019c62711c2012c488824b12021b7c44a807700ca018c42a8067122a0204348882310422a44535807f121a186430d883f146e1b3c294852300661aa4474890995f631c241fc0810c7e190441f890880ff24440248905159e242412589010dbe1a4441587e5104229ac4118a910102225403b806500c62154033807f0d9e1934352803309ae2e6e35b855d03ea051408f407f84962404032806300ce01fa313c627169a24540248905010a020c03280670dd61a046db86848dc329bc5b846278496240448886e1049a019403180670e4a23a45cd824d1222092c48086e10e4a23a404086110092241404280830cfe178c48486270c821a9c486462784962404032806300ce189a5cdc63f0c4f2d1c3134b8b8a4a122c52b8abe96fb062c6cb4b7b802202fa5a6c049120a18443178b4c96db29dc6d980111b2d2d360408914965f092c36e890096032b040618ca494971b743594a098a522b4a46ec2ab0d69020646e824b1202244437088950106020403b8855149623a450486a5121a1a444118821152229ac35a86b315f6304c15282ad09d623b437f830b05b21b4420d86491415282612589010dc2019403180671411292e12589010dc2019403180670d52282601984d7141123f62f185dc91bb012459789048f8316346d346fb831a06b237cc6e10d211b16008818b14ed013600a83608093019c0328063009a1c9c0248b7d12211af615e8b52823b193451b82111b81013602489110496240436f8b3500c601940338a4b122a092c480804d09ae00cc3528a4b122a2434309858f023a23d41258901009a1344556804912221b7c58085a70df23352026ca910092244452589150496240436f86b717960a94486804d104229ac47680491222092c48086df01060204032806300ce0c2c16c807f0da5047602489110496240436f8afd11da020c040811d056e0c2c02489110496240436f806500c6019c16c86d30a46189e3548032823b092c52589151202139c47480491222092c48086df112a01dc032806310aa019c026882310562a443f28bcb15f62434076807f8a461a94019404d8092244412589010dbe1a42025c2c700961af45bd404b8f822d4c476404991da2a9c47686f1023a23d425188f900921bec04280830bd21944341404980fe047447a86c511da167c04180810096012402689090b1a2db454488f9173a1bec313801306ba11f405d86a70d3e0b5c18a462792122a2447c88f106de018c06f862704962404041808100ca018c586891506260c5436e82d9056e2afc17e884504da))))) (q (q (q (ReplayFast.packedGroup 6 0x39de10d82291bae0c0c1fd86809c470a0c11282290bc21a8410d806f05a606fc16c833105de39dc028805305aa3a0c71184ce9d07043c04d8d6a9cef0a0c2f086a105a60cc41b0836300260ec41d786810dee388c09485829c471a846528e3d0a3e388a16ac05100a60b52141c3a906520d7a0dfc6a90506336c006822100c606fc2da81909b4b123c1c64cdb82ca057c66d41bf8d4a36942fa8225044236940c883af037e0cc410d82291cf6064c16c8e369b4b06fc1418b0b043608a4037801500220cc41ae805107f6043c2678da51cf617dc10d822905b2147c0c986810de2268c5b78e76837f08a474183a9037d3a0e1418b0b045201bc00a801106ba01441fd8da5021e133c28f81bf071a14f42f486a10326086c11482d90d021b6437b82ef0da622fc42289f7140228143f68da69d03251c4f989f512f2350c5c38bb69cff329471b4e7d804e09dc4ca4e7b8db21a0273cc6f50d0139de2d58e7595421fa26d2cda51caf05940af84ce9b4b0034031822103210a0e35482831cae0ec41d483530d4a01c403982fd05f60b64038801108f239ac6d28e711cea14fc2fa8e729ceb11e473885f51ce61bd46c44e738d4239b2738ce61017a068c02a4da596ce369421384ce9cd704ac0874e5780e21aa403982fd05f60a0c16c8e570b6a0d6473086a11cd639c429f86a50bde39b2738c6a500e201cc17e8e6b002201cc03882fb05b217bc73684410dea161c09483051cdf109c3404e6d9c2a39b401389949cdb1a4401388211322264c5358d429cd701cc03880110d4a07040c88da503ca013c08784cf084a109c5b34e5780e21aa403982fd05f60a0c00a801106ba01441fb83fb021e133c35286a10a3e151c29f842d1b4a17dc16c83310de21a0434c82ff01be11cc13682590362395c727cc31144b39a473587e9148e1b747278a251c9539ae72686dd13d139a636e895e9caf39545018bc913fd39560138953121a393a56fc23b15bd0a0e00a8e5505060f3472b4af395e61a42733c5950b9539966c18944850739542f782829cc72f244e34e619bae095a72fc989089a261a72ec0150022133c087805106b639661d883a9092d0a0e3548e550b6a00542f885e306b601c40088051021e014c03986a105b21a9426781e50a3e151c29f81910362396412b8e150d4a1b4c141884517921c2472dc6911401396603b82d69caf17c41ad4e55802a0d7c2fa8e549c3b38744e24e558d5201c4008801506c20144087835f05a60b6419885eb0d4a1a84267851f0a7e394e70a8e429c9f393c728cb6f0fda1fdc2d58e4a9c9f211436986d70dba328a726cb6f1c8d392e4fa89d313e626d4724c36f107d391e2d585171c8b25940cf894a9c87388c71e4e338d2228044fb8ab31409385670a8e331409385636d86df13e1329670a8ca49c83280c6a189fe9c6b38d471d8e3f8a2e269a71eca0113ee27f45028d43159a145a71bcb6f1c6e38ec5178cbd997a280271dc9f50c8227ca71cc69113f938de36888450fda1c242d5869113ed0a0e14189fe9c6b38543684e338dba27ba718ca010a2e27da717c1771c5b1bdc3404283918e27ac4fe89c712c60a0c4ea4e2b93b614944f84e1f9c3e274a714c9eb0a4a2752713c5cf13720dbc4eb4b6f96de27d42ca89f29c4b276429289ee9c472bf43694e218da62b342d34e1f8a4a27a270ec4e713d1386e2c78a2e98ab0fec1ad4c5189ee362425584490dea31546288582873727fc26e89e085bb0dbc226839b0f461d5216bc05100a60b5a16dc2db05ba282a322c1b70c8a172a665c6f51995386617783129c2f0a946eb86b71c2b1b6c4d44e1396e2119422789ce87eb0d1c1db83f5065d384615786ba9c1f12ac64a4e0d84921d2a705c0d70939316e07a8c5a9c1320dc6ad4c958bce3272433c00b0386325205fc47b10ce02fa703c5e10cae19640064e0581b60bc41384dfb87160bc41778dfa9c07086c3404e0181b212726ffc2f100c60bbc6fec8f904d937ee0068df29bf3099c2f086570cb223e26fbcad10cfd37d61528a669be70e241c5800b007137c6098803c9bdf003c005800d002d37b60e18c97093934c61e5842f07f60cba1d1c39f1a620e8a6f5c05506b211da6f4ca770182013c0d64de7952230126f2c5dd0386020a6f1c41f0719378612d8259104e16cc6eb4d91835236442df4ddf889a209268dc6491a353776320859517011c4622687110d21376e26e84c69bb319dc33582089baf0b141618054973f1bc45cf4dd58946125a13ec91f04fa25b26e9c1fb03c92f263208bc9112532062ee8c810bbd374633a85849b9f0aec15c80549b9b0f0450f4dcb85d209a26e4c52f170105c612d8276806700cc0b84d8d806636326c8c0331b21364e0198d92800b00cc0024ce18066338264cc033193118ee019863a953700cc54d4c978066325a60dc033183522ce01988b2801b00cc006400b8066002a007c033001d2f860198be095a300cc5684bdf80662f7a5edc03317b52c560198b14942f00cc50b4a3b806628ea3c8c0330f2128ce0198a3280ab00cc02a4db783ea34525f2c5eb17c936be2c685a68a0700cc28184ff00a9369e2c78dae832b00cc00781949b4b10a42168b669b3b184c4764d8392ee06e44f542bf80660afa6b9c2031acb04e416a4c19840e081412f42838dbe1a4441587e51042) (ReplayFast.packedGroup 6 0x25a252dca01137627f44a689d912621654320836f14b532ee7278691104620a4410870915221e8453586d1178e38846a18cbb13fd38864dc894b13f6275c757892e9977350c4c8823b055632ec46e462780ca17bc3134dfd940626044ff8bb7129d189e6fe8e3305fa086c11482d100ca0b6419886271cee147c2f885e31cfa14f473c84311c423ae475b4e2184ee388273ece151cf939de7198dfd05fa0b4403285b51cee095a75cc6db140627344ed89ff137a37762268ddc9d6b28044dd89fd129a25fc4ec8931121b165448646279c660bf40398b0b0b6a0b642678e6b04b6178c58584cf066217c456a86271cda1bd452984311d1e3adc36d8997140627344ed89ff137a3ad44b44eb79396265450089bb13fa27644b38eb58476165416e4e8f84ee393a6ccc9911b3224e2313c62709391f9e70a853f001e002c74787e69bfb01942f780650b6a0b4475a81bf1d6e0bbc2f181c71c660bbc16c8e6d0a7e37f275bcdff04ae10b421082ff06061a0275ac2d105de38cc03285b505b215b475a85e30be239b437a8a5307f61104007835a9d6b01942f18cda9d670fdc195835a9d43036401a84bb0652125a66dc0650b6a38cc16881bf0ada0bbc16c85f119b639b422086f50b0e0c140ba8e791b2e109c71fc901099d336e47c8ad5093915b673083f704b639ac26744cd9bae0972168c6a119b638cc17d8073037e086c110822900ca16d471f835106b201ac1688479099a027c248856d0aa10b4605d80b905a2082402a4e3f80ca17bc71982fb044a08a403982d9194a3acc7508e3f0bc22d8c7104ea199b638cc17d821b045201cc7504eb380ca38cc17d822505ee16d472a4eb1816e027a757c36f03993a8629e8e971c5939566d9826c99b738cc3508cda9c9f28044dd89d913fa350c1b78e35970e20fa719c0711616395a66dc2f700ca06fc17d8073044a2c2c2678cdb013a09b266dc2fb00e62c2c2678e6b044a08a42da806b021e0ca4096825d19b538864e58995140227644fe896704761134629c59518a6350a66dc5e105b217bc6528cdb19f324c44b3827f1299336e3488821149b29ac4d38d43134901963548064921b06e467c40658d4201923d3c90d12a515be3d384ce80cb15bc66d8a4d0dea019417e8229043638d42b686991c412f1e5e389629c43336c03282fd00e608a41128e35149a086c29e856f0dea1a041d78e750bed37864fb8a01140a26ec4ec89fd160b184c5824b75930225a413a89328f4f39ac23c4065949a15bc6f08cdb037e0b6419882ef174e019428f853f001e002c3f387a7032a1f4c36d858f0c263882032cde10ade29345d382ef0dea336c6c48a110bee1bd4032858702520c1400586571cf10196333844100c929362b78de119b606fc5ba82fd00e608a410d8e351d2e1a0436c86f1149a11cc7504a4d99b60bf40398551044a08a471984790bee0ea41a48a4d013201aa719c4790bc20ca401c80bb1d392dd62b78de119b606fc16c833116ea147c71983b108e6394c2a8842d084237e42f486f10d020bfc12c8e4f1ca9394e2a38dfe9c67147c7198aa71ca538ce28f85e91bf3385436988450fda1c247194b7599b637e42fa85e90de2284469a8699099e11cc5ba4df999b60b646fc8eaf08f20ec425c4eaf9cd6133c585832b142201b405d8e729bf30bbc6fc8ead076217da756c499092e23e406c8385007137e66f98df9093938fe1d48ea88adf336c17d8e35043608a403982d91c7e15b4543856e9d57269c721c641134915be66d82fb0452086c71a82d900e638fc29e851f044a390a2b6c56d0ade1a02721cca500e60cc47218e758bd63aaa71fc51f06623a5c34086d90dee17a44d589a31cea38fa66dc07119b538d60398b0b1c6a133a755c5e11d530ca41c64b7596ea09b4753c09d01bd3a964148ea38d2226a271acde100de39ac23c83b10436089411480731c6a3a842568e7907f60d7419485e10bed38c636d8e309d433a5c34086d90d260c0c74fc2591d3b009c4ca8e4192720a044a94e359bc201bc73584790762086c112822900e60b641988e99095a127c6528e41065238d2720cca500e60e3471ac5e11c7a1a444118821155a29ac71a8e409d37280c32089fe9d333a5c34086930ded3a5e1d783fb046d3a4e3208da89d231b7474989c29d1f1b6c3ed4de18d523782711c5f51d1d37863508e231d0e0a0c16981bf1d22057c41a83b10bea13340af8e6b05f60bf416c85eb1a6a37f421786650b0237847394e919c460b4c2678e910bea388c16984cf02ca0bec0df8e910a3e3a1c198835f06c6003c02985470a7e10b416c86f10bd21a040d68b6f05fe095c72a8e97184a273274bce93132e26f44ed89ff12d208ec74ac36f1bbd3a4e36e89b313d627a456789d09cab009c72a89969d23059417e82d91d1e018c6fe4e738bd639ca747c51f0a7e3854369884510861c245488691139627dc5008a051ab627ba746c6eb0d0139ae04d8e6a9c47388c350822904363a1c0df85f50d020d8c36c86f10dde014c16a81ad04ae3a2e01389829c470a0c11282290bc2086c74382d90d02388c7458e791ce53a2e19886a10db23a265b18e3c906b0d7c1b1801310693a1e1d783fb06c5388e71182f70506089411485e10d42086c2fb8e85075e39ea742c33105b238f473b8b6f04ae3a04741c193145d)) (q (ReplayFast.packedGroup 6 0x26ec4a68a051262184c01d8aaf10f11996332898e87d70fac4bc4eb786621264744c8bf132a27644f7897f0a4a0b7c6fc46659566264a1f5c97d117621e20f3c1e70bae0ec41a9847904420c0e1358e71017600d20f3ce1506620d841af82d300a217ac72c84cf120209ac71e8691104620a43848aad14de2a445168dfd03ce007c4408e1b1111079e0f385171206230c4bc89f3138a274c1f589e883cf242c465897d13ae27244fd83eb13d9072603283031d1e3adc75d83b107520ebc2f585830b0226a433286771d120d841698053099e04a421781550022002c0e481e704553aee7478a1106ba0d7c1fd82d51d7611cc75fc25914993af64c789930f4e163c2d54ebb899e160c0aa856e9d6f175c1d883af0b0626a475b8e8996c6314623c80bb02523a246284eb786c20b4c02884cf02aa00f275ac94918da258a2ebca1106ba133c02883fb120209c42fb8be70bae17540e18037085e04340054303994a0cc475a83031d3f17ac45f8e3c86073ad474f835d06be014402983fb07fe0b5450884cf0662329474e85f71d7611cc12e8193035a062c008810f00e239d475b83029d77329474e856f00de38bc12b830303263ade44589a7132a386c4c74eb59d3e32940328eb5076217ac4d482211d6e1344348882315223a144d54eb79352329475b8479017a02ec34889ab06623af4585807101be3aea75ec4cf12023aee13881b1104620a45568a2d134e145c44989f29d6f0d841698051099e24041354eb580ca28441ae85f700a2014c1fd83ff099e240413885d5038638ba74fce5914220d741af805107fe0b542678901093211cc74f4e3d932a25fc16f8e3c9d3f329474f4ea1833e25a2747c4f708953a3600881ac9d1301c45854e5b8fda1c2428b8e5a9a2727dc4e289d31c3a344a742c9a31d072f2c4d34e7f8bea0d8a71bc53f085d1eae2f787aa9c67252c4dc8bd9125d388e54b8bb69b87275c29289ec80cb1aa40324d759a262672032c6a500c933ce4b5895304ea24723e9c4f71a6901963e98064972713f402a45779d4212720dfc0c104b901966e1806500261a840df835106960ca42da83ff09a20b6419885e30bde388c27e85771c662e4c679849c972709dc73d457785b2388c27e8055002a004c2688e331aea15ec2bb85791c6e2e4c73bce771cf7272c4ca8a0113b227f44b3844d16e2165411d8c8c9c6f086c16c849d02c20bec11a8cc3062a18fc1528e371ce739dc67c4e6d9262394e13f89669c6f38dc35b8c769c6f20c453586d09aeb005424b8b930db2329411a82ef05e207a4007820908820c042c44b9385b2393c5498b931c5a1adc1528b1d046a0bbc6ba4e338182096a716c9cd1a26276a711c51d1cda380e09b813904b90bf603882fc9b8701946e1850108ea06fc27b85b505b2178c2f7825b1cd9189e268825d054a189a6e1c1bf00ca34d62f8802899b7009c5c9c9871cbe2efa0dfc6a5037d2c761558954949b2d8c4d441bf837e1f4e2658064843708a470141bf8fa617d43e9821b00ca0ffc0df846f06ba00542f48d35154e0bec17b816104d921f64d586dd13410b460138993131e265c30982d08fa706fc43e83af00ca0ffc198850109ee140c23a87d3121b08846eb825890fb01941ff81bf0a0213dc23a835d002a1f9e41382208fa70b6437b8e1506061a040fe81ff04ba0882181c63f0da221143f687090d2227dc5008a05163a21f2110ce151d39086e03283ff18ca06fc23784970a02140c27b833100e601bc11482250442086c74b8303002600542f087d30fce1bc466147e79b860bda3e9c2d91c2a38b471b8cc30326336a181c065037e13dc0398e9707fe140c280833106ba17d411082290fa60bdc18185eb16dd0c0e70a82d90bd6330c71e8e8106063a0c6ec47d3843608a41778e2c85fb01cc17e47ab8bea0d72313c69110462a4435b89aa837f1a840df456d846a3a322b4c9c51a2627da141c7f1144e1c34414869113962dc44ec41bf80ca0ffc1b1844b1d0e0a0c16c8331037e05942b48e23001d15a62fa821b045201cc0b2856d0aa215a4340456d8436089411482d90a7a178470a8e3d0d021bdc17788be837f0cc403283ff05a60a0c743844b06c60ec40df85f5092e005400985eb0ada196c0388dc305f915b600a842f001e05642b686d90b1238522b6c16105b238f42b682f1117d15b66cb82f6837f01941ff83630bea06fa168cb6f0d6620dc41887ed14d6169c71d86d0837f01941ff836307620a0c24b83311d0e08a410d84d1037e27344ed8a05089a39ec5df41bf80ca0ffc1148283044a178410d822106c60cc474382d90d021b640df82ef0dea3a1473941bf8db2134473f86f71d12064c27e80550412385c526883080cb1a943548064802f204400b87d30f9e37743d540658d4201942f780650c4e0d641ab835105a238cc2da81bf0bc615b417e80730452086c035838f0fce243473e853d1cf210c413b8eb4921b375c5c947e79c660bf40398b0b043608a416c83310ade133c239809d04b612747478e6d1cf2296c21886db140626044ed89ff129e26f448689328adb01942f1862706ae0b4471981bf05b20bbc2b6851f0fce1b4c42287091ca60b643488e4e800b001412b4cdb860608222b6c0650bc6189c1ab82d11c6616d416c833119b615b465d8eaf94b639de36d8c6f98de) (ReplayFast.packedGroup 6 0x29ac6cc8e7d0a7619044498a130d9e3b9c73241fb917e296a0b8c0170392178c2f881cb0d4a16d475981fb02e238544558c6d932a28044a689fd12fe19045bbcbb7170e284a455ceb306b601440b88e150fb2147c74b47d98fb225ec13d89488fb314ec38cc6410ff114ee4a5827b12f905c629e84cf1cd605c476141fb8d4a07242f1801703f6085e4ca8a01129a27f44e5897f13b209045db8595089a1dda0fdc8bf002f07242f185f103961a942da8065002e14ec2b78e151d3a07240e5801700ca16d42f885e30a760d6473089a90d4a07242f885e3002e01942da81cb0a7615bc70a869106b216d473085e3105220845168a6b134e26941ac85b51cc2190441f88930d9e0d940d8851f092e12747008473006a07ec0c881e5044601cc10b8e988a7714ec29e8e1516da3a7229dc35b00a23acc72e84cf12021274138838f00e6071a00bc1c90bc617c435285b5002e0d6429d8e150e3239840138995132626144c6899113121a441b785250c822dda38cc9a91c2a1a444108a6b134e390c503453b86b2178c2f885b5066212f44558eaf097a0cc42da85f10bc60d644558cf9066217c42f184bd0b6a0d6445585550d2220a441087a1145a29ac65a8ef519763ad4108c6410b2a20fc44986cf0062084420b81510e321f6429d8853127a31b44ab4ef592960a044b248ab8aaa398465288ab135132de3208a6910a522ae348882910421e845168a6b196a38844d2883f112619046a18031042226641b686cf02a21c641b787d90a75005e0e485e30be21a9403283311d660d6c02880171c2a38e428f8e251c52133c3488901104620a45378a2d196e22aa71ccef51c721a445008ddd9376272c6ee89d89deb208c4108a6f14d61b3c455864113fe27544e38d3b13d522ae50189d713da34ec4e44017839217c41ad83fb1d66178c0e586a50b6a019445582d7149a1bd4529851f0a7e1bd400b8ef384660c3200bc00d0016005a65bc6410b2a32dc2e548ab84b639ac267853f1de232641198e7911e222ac768826e9de30b5412b4eef89323bb6214838e8adf14f424f856f1616109424b4e979d66133c48084bb093138be4c98893132121c628f84ce813b027401a41cb8d4a07240328071161605742f885e3071e1dc477681cb1c5e385445f88709cfb38a47654e2f8dea05cc7748dd38cf20c4a0e5c06f0392178c3528071161605742f8838f0ee216d4776865b0396133c2a08e971c5e1bdc34081ff04ae39f20e5cca500de072c08680690322374c12b8b6310e13bb60388b0b02ba01941354eeb932e263427389869dd31bd4770415d82c60572773c52512e53b96409898c90e326544388e4e82bb05742674ee18a823b842674ee38e123a8a770c1550b0d3b7e4f58853136508364ea870b12590776150829d041a07725bbcb7710411c8609687209dbb25bc598897a9db709044124ed9938e26fc59889ac9daf1e6447f4ed593a2139c4df4af395e6048c5df4ed3848225fa768c09900693b3e27389ea9d9b263c50989789d97264443a897a9d9304340344ec78e0e2372762c44d18693b062138b0a83f7068c0c881fb04b9072635281c89c4705cc6c04df99c2a009a44fc49b0132227a503c99d140e26825c7ce6b04b924565c7891495bb14945e443039bf209aa0e4c6a10391079e16f89708393019419881c90a3e079c18183b1075e17ac56e8be713ee28044a68a0512fe27f4711851697cf3a7c5f34add96de14f428f833115ba3a7c44688cf121e26544fb8a01129a28144fe89d91c62184c32087e9106629ac52387ff06e20dcc36b81b50c120cdc14986fd08b230d274fc6db129e3a3e142893295bb0cc428f8e8f13ee280450289fd0a2e190456e4e8f9d1e150429f853d1d3e0d4c76086f51b0205d402a8ec519853b065b1882d01be09aa74fc5410a7e0d840298e9f0dea3b043408ec591e209a2760c23319313a7e5b18b5b96b62db2181c1c903ce019418188669ceb26f44ff89db0fce214c72dcb870dad382632c82331cf10c0e29e853f0a8217dc1818c99801632640258270860719640e18e7483cf38540e4851f00ca0cc40f383b10bd63534265851f066238241a984791c2a08841818e3d93521a444118821155a29ac36789a71346190428b89fe9c13385428f8331044238f44fb8a01140a27bc4e58e5b1c1138f65b78691104229ac3678e3b145e064c5b64e078a8e152424d80d91bf332640a980349a9b38f45f3c691104620845568a6b1d761994369490d9bc22dbc3488823105220843848aad0f4229ac65a86d30d9e38ec51785a7003e07cc74d85171196264c4eb89fb13da35345e08c7083cf0cc470a851f0bee079c6fc87e70cca289c4148691132a21c616f897e90cf22fc76147e7932e0b7c4c0466587d60b7c33241e786be079c25c85470a921244433827117ce00da0f3c4cb08f2079c11080bb10d62f9c43841e78a8e1524433889f03822f9c24a8e06839307240f383ff089611d4747890c8baf08843f381a30999079e0e480650662079c37a8aaf0bae3a7c76086db1d853a7e7608e9f144e20a43488ec3929a25fc13c89309d8322fc5024e9f917e27dc5598a00955f0ec41d7858083cf0cc470a81e71d3e079c508835d099e01444808aae9d77265c4ff8a0313023ade3208a12955f0cc475b84b9093a0d9445f89f71402))) (q (q (ReplayFast.packedGroup 6 0x35b2512c5e90bea17bc28f8331171e128c5124b8f8db21a625b1c79f004e21143f68ebc956706f4032835f0026005435288ab0d522d8c2f485ef0a3e0cc45594acd804e265a559c79f134e2b345594b638bea17bc3788b6306c6014c0d68a77171d2fa64c98bfd131d2e3e02882d7116f22dc1874b638d32128c239886b104e09ac0138cf291571a841af85410d4a01940de85e90a7a17d42f7851f002a004c35488ab1c820d8c02981ad150e15c453b82d71df22d8a455c015002617a429e85f50bde147c1988e4106c6014c0d6886b14ee09ac509891511552d8e5b78b05140626f44e689ff1d26276a582c9a3133626744d28acf1331293658289c891572dbc4558e470fd21fc4523874b0f463884582844d128227545db8972915726d44e289d31d2a27ca1d7c44d08d21edc5358ab10e961b4c62782631db906f61af832b037a1a84009812900ca0ebc36c8e15194a374c2c343af86be06f435086a50d52019419883af115617c41a383491cb217ac1108e3910cd22ae19586a1002a1a9435484cf00260ca419888ab149a05743b8826b1d112936087804f035a293411048ab86561a8400a86a50d52133c19480130b6a0d442f18577149a01bc0ae81c70ee209c44558216949b35dc5c74577865200541988027132a3bac13b857719b50ebe1af8013065606f40948583076206f41af8013065604a42c186a1075e1a941948065149a05743b88b63096e160c19884731d7e0a946ba8a05140227dc309858f1a6a2d42559c9a3156626aa5f3c94b050a24ba5b1c3311dd22f9c21883fb1bae33e4348882310522ab43d08e331c36251c4da8bd91255160e6e88582949b133c35481291aee39ac5f38ebe875f0d7c19581bd0d52133c0098129065201942da83af093a057452643af80ca0d7c0098015065606f435286a90b6a0d441a785e30d42133c0788129149a01bc082815d03d2071c02a82711426085c1d78b63054a1a44411882910422a443b28a2d14d61ad46cc888b053e2fa45f585ff12f92d8e1048dd916c50ebe1d78be6949b35dc7358be704ba29326a3cdfd134d2f9e37a831116c719e42c343af9bae09da0dec6a10d52147c1af801300ca0cc40de86a51c2a329429f853d0a82003c1198b631a8e0ebc1a485eb1cf223c4435827117ce085a6a3c51f0d4a385429e8b63194a150429f800f04661b6403285f71c1215cc1894b6386960d442f187d99d7228046ee89fc837b1a94354851f06be0cc43ec8b63037a17ac71e86a50fb208841a3801500ca375c6a38827025e22da71ccb6f145e35360c98e60837b0d7c35486a50fb201940de4867934626ac75289a6837b0ca400985f710ce151c2a481bc90cf219c65dc86b04d52d8e1af86a90d4a1f6428f801300ca0cc429f8541001e2d8c1d785eb1c7a150429e853f0a3e1bd4119868111e2037c1388d4c96c70d7c35486a50fb215041948efb0bed1f6628f8065066216d41a58351069e178c71c8cbb13522d8c5b687d8997732ec4ca8e61004d32ee7308cba9c73147c71c8e9d10423a8a74eca6b0f3d38e671c8541001e14f428f801304663bf42b98e7901be23c41388e9d042d3bf637a8e390a82003c11983129d4b184c7528a2710f135d63488823155a26ac4d18d7510f2269a77dc53f037b003c32c81bd10cd3be637a853f062208cc0074ef792b2067c49f4ef1955a145a767cd2d123d2c164e689bf135a2c144e34ecd889a2cc2210c421085a1a0275dc8450b2a3ad63fb88529d5f1b744f68e65112627aa750c9490c82252a74ece790c7e1fe271cc51f0a8e14fc71c4e1b9c3621e43098ea1129d294e37a8a529c8719045c0435f8d520d7a6ddc90b119626e44fd8889125e252c6dd8e209c0f268c6bac613134d32de50289ff13b6280c4de86910b2a32da689c4e713912ff628b870716a128be5fe85ab145e0a0c4e58a0509ce27ba5fecd1313f12dd65168bb686bf1a8400b85e906bd28460ae80de86bf390c00b835f0fa6019419885f50f56284402883ff1aea0b5c5ba869309462b745fe830e95bb1a9443e8e7d004e09a44c68991132626240d88adc96eb2a9c7034a2596ea33cc36e8a2505be25da703c87d1d151536039854c9aeb17d43d58053066235d4378869908e6128c12c825b054a064c59982690d4a381c74cc94f1d2f2604740c2791265381e7038e518dba2514494827912ed381e7288845106e2dbc70385ab16a21fc43d18e209c0f38ec7664d7587fe014c0288a1106620b546ba847304b135d623c80bb1d0235d42a48547071e126c70380dc9d033a0434c4e7d90fa39f2740c6a50db2095c59982691cfb39f450389a7111e19047144bfd916e2ff42674e7d942621143f687f71b32269c28b8e3e9cbb070c1344e43802e0d7c720c4ad150d38fe4bc82df1d0138065998ef09bfb2f244d24d759c7e126269ac7070b4d0d7e00b87d30bea0d7a3e9c5ef002d189e0e489c6899b3b544ed41c99d9e27fa00bc1c9002e13342808d34899b005c0e484cd0fa63852266c01707fe07242da85f1005211d427b8627132a37e426689a88c4f13dc31384cd1977009c720462789a2189c0138691132e208c54881ca83f735d44cd41cb8d6e05c658e8982802f1a840e483310d4a072c2f885e3002e05c40fd856f1c2a31b645f8c6c942737f45c38eba91571a444148821145a) (ReplayFast.packedGroup 6 0x69c6cb87db12020f4464184cf092a284204bc6a50d4206f435489950be231b467c894d137627f450086410b2a281448788cf111a272c38289ef09ce0a2c422884310961fdc54881b50c8a057473386b71b8a2bec1b4836d03620a9415686190e2e09b412c86ff16761c0406180a1141631cc12480f7012d0a2e32085950d9e1b44609852905b20b841af87f51522200414586b68e0b06f44e585b10d4a1aa44ca85f118da33e44d48871137627f437a8a4d037e393c4ec82e306de11341438866837f140429e80770b0e365c0ba80d900aa1f6c1e88128837b16c441785f1037a06fc3824a4d8dea111c33c84411bae37fc18641bf8d4a1a440df864117cd28be6ff826a90e3014c6c841bf8d4a1aa40df882114d61b3c368851f05b209ac1348871119a2b4448085bf0352069c2818055038e284c26783d100d521c64108a6b0da21a943548829145a0b6413481b11c5e0b84367815106be1c164a4828512590d7e13481b10a3e1a9425e88930b9e0d7c48588cb13720d941b689d7092e1c142aa84ba837b1a8435486a5037920be51786a90d4a16c42f881bf10e216fc3198ad10ad220ba438c1a9034e1aa4352882f0a0615a423e80550d22365c41089011da229ac1e888710f3d20be3528eab105d24164c88641132520be3528a4d1276269445688eb10da269c4cd89990b2a1a444118829104228b45358645036a20fc368879f06d220bc65089050df929363548982945f1a8435486a50be206f2509c0bb08f9241612487688f6b165c2e44569817a15a200dc01b0f6a2412399c2810e6524161cf83a107d210e2462ce8f140922ae29c86d690cf155425e89bb13fa280432089d9172a1fec3d187f510020dbc2ca894d121e233c4988a5b00760e841f484390f5e1e9438f8d171b150a2e15682af05163104638453b85b22fb20dfc691105220845168a6b1b3206fc29d827b12f514ee29d8bb7118916c62d88016837f25244a58eb7126d06f625e81bd11be254c4b289631bf215543488829037e20820dec691097a20a44108a2d14d6219c6fc8555191e0a0446d81bd1295219e14089388fa726b427389b28e4326f41b789da85e70bd4179800c8baf29ac5508e291a86370a2bcc83f134d15de57786d08ad3140c23e451d8a020ece2c383b30b09065600581948a0313e45c944b989ee11da1d8c6d30d9e084c76b88cb1112280c4dc89c913da139c5cd8dc4875f12e423b43638c820d8675d88128507193438f421187a21f6a0ffc641167907ee029890483d325144f68bb712ed06fe5168a6b037b08446a1415d93fa20fc5004065802e17a40ae81bf0a02005c1ff8065037906fe00b815d07fe0cc435286a90bc606f423a850309ee38542eb8866837b17ac1b140658bc6005e350801702ba0ffc390815d07fe005c0df8361037a0d8c72c86a90d4a005400983b11d0e1344032833103f607a436c8e150b1213f40b980c101be209c73d826b04ed07a600b815d07fe06fc1b186a516de06f472c86a9066207a428e8221145e064c70141e9866206fc00b86a502ba13441ff8361037a0d8c72c8015002613f40608827075e0a0c726856913a506fe0df815d07fe005c39041bf8d421a9400b86a90fa60d2c00a85b5037a05741ff84d100ca0cc40df81fb03fe385427e805503d2375c73b41ff866213440df81fb002a0ffc2bb84fd00aa07a41528dd7115620dc38486911cf507a611a86f5062208242be81e90446330a0dfc32900260ffc24b81bf14261b6470a84fd0af607fc2bc4a1387fe004c1948497037e13442bb8579054a375c63b86b7152633e22bbc3ff0aee380c28e457989fa15ec2bc8cc900a906fe6528a13037e26aa509cee3106d06fe26881cb1c2e380c0df490d928227544eb89730372399a455c6b7075d07ee65281fb135120d62be83108f5724fc0dc897086bf399c2e7836f13710b462208e36802f005c0ae84f70a0211d423781bd07fe134419885ef0f56319400a8dd50d4a1aa4553882710fa0d7c5b186cd05a11dc62c6885286bf21f456681cb15da281a00bc15d08de06f41ff801706be319424b401782ba13dc2808e1509a20cc41af86a50d52005c1a48de1196e1a444118829152228b43598e4b0c3a184c6e1890c86bf0d441af47218bde39fa265c4cb13e90f765ca836f07b9132e7228b60875f38b450241bd89960576032835f037a1a9435088ab02b90cae0878e6b1aee013c6b5415d8656005435484cf002604a419483310bde17d42f48b6f0e4220d41b18e8700de04140ae8053038e1dc40d682711566293450983af05aa06fc74543af8bde17d42f48b6f149a284c3788add04b606fc05082a5075d29364cb89bd13fe276c4f88981139a0dbc29282411bbd284e7488eaf0dba387c3fa8ef113d90ebe5b78a1317d238fc5268bfd13ae27b429283ae95bb0b5c1874ab38dde3b82390c5e90bde0cac00a86a9099e004c0948329066237541a68ab30e422b74037815d038e09c473e4add8bd217bc267810f1cd635dc0278d6b15b91c863788721061e07fe18981ff00a92ace2568582916f2dbc45b4a259a2627b245bc7ed0fee169c72548ab8d421aa445581bd0bea17bc1af86a5002a004c0328ab3144a0d8c02981ad14ee014443e82d70db222da512c87d002a004c1a685ef171e1b645128699094632ea5c7cdd71b0a)) (q (ReplayFast.packedGroup 6 0x27f42c6890f111a1b6425e821713761a9450086130c8203fc0b986a9132a0d0c4e584f70ade27646f08b9506621fd423e88011cd60eca07fca3113fa1a945008641012e27dc502861304221b6470a8ca5002e085c4dd82a50b1a243c44684bd05a626541a189cb09ee15bc2c389d91bc2111c5ca83311bae1fd423e880101fe0ece30383bf099d0d0e32086130b1a0cfc5ab8e3106da0da43f48a270ffe20e430386090d76075427884ef16d10b4e15c8dcf0a02307210bc2a5140a27f42c6890f111a0d0c4a689cb05a628043098641076626542c189d9042e0f6c0b98301126214744018837146a1aec1df84d1099e3a9c135451d889a16343f687c50fee1d4c43c8a591ace224c124833911c10f6e4a6851d058639b21d9c2b71cd90b4e1a189cb0752373c6eb8797132a259c32e86530caa08ec1ed819513b205cc22683b30e96134449887b71671005e1088ca51c2a28c436c80170a8214fc0ca823305a63b0a526c2330caa2d6200bc2111c2a005c04b86d9068617da00bca310422329470a86d90d4a005c29e853f0a82065411986a9042e0b4e177830c802f025c2fb8a31129a24c47298a310422329470a84490db2025c35286a90b06085c00b83b302ea05cc2c083ab149a0b4c1864a4d8cd208cc11a819500aa0f3421742d38422385422486d9012e28c465286a50d52160c10b80170b020eac1d9817302ea0c14177819502ba015452683cd1525057602982591cc2030404c81a31b2d005e4ec894d09a2140411a83150af605cc01189311ca608d422489cb061a0bbc0ca815d076a005c1698a938cba10ba0aec23506ca10ac0ae8e790fea306453780a116d5160e22484a50b1205cc2528ec30606125a2b7c4f7093e12642c1815709ee127c2b7847694b718dc16486c894631a845184a4d888e01942028e7904360f3432d4a319d3e0842509c011018124264db8c01137123164c6823b12bd20be4d7852513651f5603e807b0ac50dde43788ef1372190436783771c691c165568a9116be0f5203cc07d00f223dc1b783a088270dbc46443d584ee24221d4c44707a90a0e294852b15f6242459d82830da109de30f8a9c84bf04dc12f42118d421c143358277012e27dc4fe85f7097a281435489950d4a284c28f88c506863894013841307520842382c6a100ca09dc04b89f713fa17dc25e8a050d4a284c28f88c513521aa44ca84130e0a37e2209c51f1402104c71287d509a22f2c548882e942727f45008641121e22341bb86cf170e0572462c9cb012e27dc5028a010c2625344fe86a9132a23144b38ec71721231644688cf121e27f450087db12fe1f6619187d88fb7184c2c68bb70fea2ab454884530a2e0b9c5e5833909e2205a1edc6f5089214f425287db07b6162432a8173032921c632583730b9110de21b855a90cf06c41344187841e187c0c347f985d60bb40ca43db8ca610fc1bf83da8ec3187417381878e0e37120a5caad0eca083c38d86ff0ec2282c0a5829f030e0a720d0c00b034117162e284848c532b4c63886d287ab18a403283d486070dfc1bd8dff10b60c0a3d6c1b70c9a37021f9c3f30b4d1e5e22486f50f2e18ac661479780aa05d428e43d58c520f5427c84048f132a44556861d1a3236ba3c0c031005e173213bc6a504ed1c661598ae08df713ac30e86b2897312ac25c448186622e3400b441783f21bea13bc27717cd104e25584f710ce160a173c3410c3a169a13bc277012e17dc173894913e6104c59a8417110a231c483824d155a2a446d3851717962d440ce83ef024a2bf438187810d9e1b4c3238c710569104e4f984bd0d22208c20984178d4227fa209c51f110a231c4838aad152220046d3851717962d440f884d107de04940238b3b0f5a0dd451a8d1b0a7214ac4ea89eb134a129422486f50b010dd62098d1685cf09dc04b85f70c8221c417383750ff10dde367884310022a4442287ed161a369c28b8b51146a0fbc0f8812508220ddc68b43758d42236c42e894f0d22208c4148821155a2a445168a6b1b4e145c5e58b51107e04746a181f107de049467442e78d421c64173837512250b9e59a8b6f072a1a445568ac9105220845168a6b11260b9c41f4375966a0c8e5568a911b7d0b9e6a1864102a2105c40081b9036e00bc03087230f121e5c1738323118a1da2191c41709020c8c1ba48c584920a4c4708321146121c604b884b9096251a433cc5108ed212e142892a851f1124252858084ef1a8463780970bee09dc1478ef48e0b1bd41a1c4f71b110a3e147845f16de0e5425e86410e0a2cd45568a911002391c6d38ac917962d4451a83ef03e204941a1878f0f261e94023805b1a2d20be32087f5108620fc36783650a3e084213bc2771de91f6e37a8449094a14f466185010b0109de13b828f92920a044b1427784ee2dbc32086a9051e1f663fa88431a8a224a147caad1522200438286131c8e369c5e58b510c123bdc3d3828f08c22052382c947050225822d8cbfb107d0d7e0cf8da68423128424b41bf893e11da04bc6a10d4a16c404b8e15194a17c4739835f1d8629344388501037e23345098ad100aa22cc20281a7042106fe28086d9037e1f6428f8a5286bf1b6c462894e851719040dec83710621fdc53580f799de399a04bc6a9037a1a942d88c6d19f226a44388097119a140c50980551166) (q (ReplayFast.packedGroup 6 0x27a436e86990946387c7258b87180103de09180170bde17d407b89f313d627ec4e389b713fe1b74309833f030f356c38388788307005c2f785f513362dbc4d189990306269a07bc123002e17bc5b785f5030e265c5018e9b01ed0a0e6d489da81ef253c74b89f1129e27e44de89cd126603dc618833f16da064c52287e90fe229ac52387a311262f640d8855916fe09a207bc02716da064c52287e914d6291c07b4187802e17bc09184cd030e2204461890313ea263c4a389e91c3a38ec36e8e3f004e06f60de8cf50d6e0a9412c80a10c3233d430d86dd15f62cec14188450f761fdc23381b518e50a0e36e82831801061e00b85ef024617d42668187127a21bc45888ef137226cc4c286130dba33d43ed8027106e25bc3f68b6d0326369a0c3c0170bde048c2fa84cd16de060c4c988891196242c4a589ed0dba009c0c38761125e09e44be8b6d032629143f487f1144e29ac3f2883905060ec20c1c33f0c26190428b8b570fd21fc4513803106da0da452387ff0f4620e44498a350c1233d40c1894510fe26341c88928899b270c4c389c9138a24fc51886dd004e0c8c3fa8843176e224c6778970899704a426589b9136626d43e98a59105e2cba265cb6f0996274c71d8e1f1b51132e19f84cb13ae27b41ed852516e5132e3098641116e297c41b84cd14962742094cb6f138626fc4c3887311e622d44d689c51462149440986dd0d8e210c38284ca8247005c09184f7095a160423b866d00c9048e09489a5002e17bc09485f5097a1f9c2aa8b6f133613d44ed8a031122244c4de89f9089a0dbc74d833f1066172430a86170fea29bc0918b7089eb26644d1899b134e267419f85170fd2291c72441e783ce1e5a094c017025213d43f389d489eb04a400b8ba70aaa17bc27a88e50d3209a42538b0f162206c44ed89d7137e2a4c19f851d1b81239609480170bde2e9c2fa87970fcf129c34c4797935e276c4eb89bf13a62a4c19f890d0a3b2a5c28b44f58252005c2f78ba70aaa2dbc2fa8699094e2c3c58889891282276c4eb8877117226fc54984f5124a0cfc30984070a2e20cc45b87e90fe20da44018a470f4628d40da839197b203fc18dc3e30f5e10e20aec01301b904a600b85ef174e2dbc2fa847f0f2e04a427a899113e627ec4e389b713fe110419f8613089a145c61a8a730fe208ec050870d12c609645b8830109a2341a094c47f002e17bc2fa879703ce13d40948a03139a26f44fc894f12663a6c5ca8adb1aa904a600b840705b217bc5b785f50252057449e886f116223bc4dc89ad130a26d44908613089a147454e8803108a09241238a350c121b5c0eb85390e462394380831b106505762f78b6f06de1f9c22688530fea1fec3ab84890186365c1368011031629dc0ae82d1931e310c4b0415d8d96132a094c44108fe005c2fa863f02ba13e41e68d0702520b4400983908fcf272451887e7152e2e523cbcb6f0f2e26444f989fb138e26dc4ff87d7067e184c2268c3514e608ec050826912c62c7c413479796de079c3cb89cd137a11341b786648f2f2dbc3cb893d137226b44c289b5089a2a7411d826b04d2255c6d98b330586361254ec6130e9620543f487f51b4e2e44449819312ae06c472a479796de0dbc3cb88530fea1fec55687570fce113463384888fcf27244e28da703262db477b479786de2dbc518844d0ccb319c4338cfc83cf2dbc132879715421f9c42987f5145a2ab433281e7089a0cfc54e874883cf079c4c34123824611a227acb6f09ea27544d789db13ae26fc4e98a930c260cfc2d387e9148e243417782f11bdd13d616c847f1bfe1f5c132cb6f0f2e2a8442982650fea265c4e684f513012a8649e89b9135a26144b7844d1b422eda132c8530fea1ff45168775108e1b4436b8265089a1b2c3b48a9d92f209044c74265930e25c43d5824104ca120e24187488f2f28c452c89050c8211341b7894b0f2e25f2549c64113ad132e5b78853145a211c36842fd96fa09b20aec01705fa2e9c22085ef16de17d4518844d1c76296419f86cb099613442c3817506020c1402a8e7902ba18447268c3514e6289c41c8bc704a21ad2265c33f1b3a2d846a684ca94b319044dc4a318c8227223fcca3513451f5e5b7899113f61f5c4ff41d183fa080c1884123824607423ebc9f3138e27544db897b0c260cfc1208ec48f2f09043bb8b4e8cbb31244ec4583840604b402a456f92e2254459b891a87e70fbc1f9456992c216344b145038856109c197806c8a03239c68a44f5848234e21d9c3b3136912e623e882704b6068c28143db944a280a1d9c9f3138a3b344e943439d0a3874512899b1ab6268218ec1750b0d0b4e58e86b4857327e452289cc842f013c2b4421195221ad4127831c83a3011c3eb84f482b704bc098825881ff31cc7068a1c802f1a8400b409782ca056a00bc097146227dc1088e15194a281400b80ff0bee150429f81950a7a147c15289fd0892253410b8a010c2607444ca89310572394c6eb835309710ae649886410c2627642c6890f119e22344e5844d0a3a2cf44018837108a0dcc30486bb0dae0754656422b84761d2a0e8c6410466163415c8dcf056e1fe4280896717221fa452387ff1126181c30481b1077e0744115865d00ca101210bc94d0752375c73640ff802e0a945188a050422329470a809713ee) (ReplayFast.packedGroup 6 0x1c343a386a1039203b44ff4199829e0a9c350851f033226244cb8e5f130e263477586dd123a2cdc51087b712d629ac5588abf0f9a313a0ccc24d0d420d140cc89d10cda276a0cccce30476147c2268433118223fc49489f113d202b462182ab0d1a1d2c3e1870f0f6e313c1298a99167203142788198886708ec378851f0866377c1b7880f137910ce22686dd0ac50d1657a89cc85b7002c00782da864b002c007800d0f9d0b6e0068810854f260c39286a110f9053e07b82a6811f139c15585990b2e163411d844d0d6e2ae441b883110761eec3e287790fca34ec3a38aa30662287438086fd0b821d343c787450326149c1f48325068a12240a78433011e0b6c56f40a3939626540518ac58d42385254ac44515891d1e05784e908cd028e4f789d9089a158c05140ed8dba03b2108c44f0e8d007e00f82108e2b192438a4a0790fa281a417c011105d1e2636d8788949b113c6ed479985822a52076c79901d91d1e00e8746823f1e6408f43d58dba0f52053cca1014d205e6bf88168e2b1b7438a44358dba10d2192c03106491afe36e86be8a0321a428045758aea2932322c5950c892d8e37a8ba28387070c60d456d8c6e15b25acc1c3192d296e3758a5a86eb0f941ba4b518852369259fc3e51a2d2cd61038d8c8ac708ec2738cff175d149e2268b370ab6158c293816e846f1494600420d841a25ea07bc6a101ed06f63428c27046d03de3ed80f714da06f23eec6a51306269443e8b3488a326ac43e8451133506f63ed86970de226ac4d08983134a1f6c34b86d90fba1a944cd8b35134e139c320886d11d622b40de893a966b269c44585950c82350c422896d12761fdc5bc47dd8fb61a5c37887db0d2e1b6425e899b0d4a26ac228c9a51342139c0e58837107220c441d87bb100a29ac3f287dd03ee1e7c4d3852b0b2a19044aa898314d61b4411582e111d622b42288a0b0f0a32840ec8b3e965f069c6c94a9787fe16e207bc0f719c62a5a55ccbaf15722ce258ec91b04fe24da57ac66d13852b2e36e872481ef2b2c07b4aef92da2b9648f827912752b8632087d295bb18cc2dc4acd83fa1a1207bc9ab01ee26920a7c36f089a1dbc3e2875304a63b3424485970b3202a40a78c4c91bb069c51c40f78fb62a5c4cd89a109ce21f4352899d089a36e407b477789ce26744b6844d1b722bd22bcc6f30d2d1476226858d0eed0b7611d851d159a0b742ac8b0e85bb163422687690fea09fc16e893c8a3b26b428e89be87231bbc34e84a7096215e456d8391124225bc13c893c8ed709fc4a045a5815a0aac11d844d0e961edc418876b153223742d282528af325242bc897a95b725e44958279128d2b362c68921124a11343bbc77705b92a5e54b8acb8fb62a72559c275123d2a763778696952f2a5c4d08a97134a2a5c3ed8a9d0d3612a435289ab10fa268c4cd84e7133236744d345839526096412d82d50b052a861018054953b2a5c4d58a97153a2a5c43e86a51d0a20c453580f790fa03da54ec4e713350b76226858d0e92289c19f877105ba169c31f8b9c952f1f6c52a4a93813604ac0604a738d4a264a52ec68b145728ac12c4907933231ac48f48e58b1a0cfc3fe469393221a4c4ff485792c625644b0895b14ba255a417c0d91b2d1ff664684648fb71a8400247d38eee214a3cbc4f7095a11da3b0ccf70b911c1676888268d9b09044b646b18326215a002c6a500091a4e4f5866d8dba009a2bcc2791259156662e851d8d960ec21c8c3910d9613d649f8971099b09e449144838eae1d52143cdd7042d052e2c6836f07620cfc22682870906052c49a823b191a2a620a5c44d067e16346aa879d0f362ab45378c43148e2ac45458b5f0b4e2dc445088df0ee21eb459884f10d621b340a544839232245c11d819f0e96115e3f48a44876324fc6178958872325044b982791249085e19f825904ae02840c98aca8307062c01b412386de2b92032cb87169d00966348940800b005c00286f1134a005c00286f1135600143358065002e1bbc37886930db217bc0c1847709a20094742883114d603de4d38641140d00966ea83651d0a20dc3fb8578800b005c2f78b6f0bea12f409180f7000a26444a489f3118e241c4f589fb136e27fc36e8a891c522754013802512f63b2c120884510861d4c3f68a9108ae11646d38b5f15f623a2012c6130dba2a244ea8907118e2214496832300761e743e187e110862d740738419157e0b6419b83d504d61e1441c80c3078e2014243860b08b2076437e400581ee048c00b85ef16de17d40028a03137a3a6c5448e2b13b639d442983dd145a030c42380250dad043e19187f4800b005c2fa85ef024603dc1c88b6f097a2a2408780051326275c4f685250dba1b1c36e89d70a4a0dbc4a5890b119622244978dbb1a060cf43f48831041e0f5457d8abf167621143e287f709161eb4063871e800b12f400b85f5024617bc07b839116de2a240878641000a21f450388451d6a2672087c9b3105e1b741bb40058c82005c2fa85ef024603dc1c8861316de2a241d884cd0dba25144e88edf14be1fd43fe8a2d06622ab44008775108e369c5c88a35032639a41df882d042e00146c1897705be09045c184830dad001600284ff099e2844087815f04d51336320802706461f643fa877112190ec64c48853145a211c772439193ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171e6f48826810b02144cd45c5870e176a2d2cb19001915665d486ce8a3b10a421685da86ef087410c85dc80c7052c0318a330bb900e601b80390bbd052e2ef88f10bb503de21384250bb5033652c89b680eb012c03a853d0d5203da03ac04b00ea032e25886ef1555028e2ca8608810b2674767896c80eb012c34786ef0d52021407b80a30296147c29f854119c6032c4c48991130e261403a898f0b1a03344828da88573005463a414b8296254a097c12f0629023e0d4825c8097023c15c8b9f0d4a1aa407b851f097a1a842d2804b1d3239441bb43db925209e44a243779d320fac1bb862707b6139c7328bc886ef17141bb89fb1d962bb45e543778b8a156428e83771b3a09e44a545c59c7e263a025c2b9011e1bc435480f70a92151c34c84cb0922012c13645a599c60ae2265c23305de132a2baca31138d0fae4e383eb1391114644488cb1216287a1a1c8811186240c50f42b98d521a843ee84510d4221f404786a901ee15242a3851f0d4a15d45b78b6d032613c4248869b0bea1e7c42288430fda2a441a182b9133115d62f78b2f0d3612446cb44518d5212f435086a508a115c6342867b043a05da2b4c61312c9158e06d88f88ab325e44bb896f11761f02293c90713451476490892f1b3a24aa278c26d00c609aa274c035006e09b2265c313061a04c40bc4457991a2cda1fec6f1101d0fae3d58bc887531eec3a98465048a090c6924391848a1c02192c2f501aa09aa16dc44d0fdd0b4e3188bee8507013c0d4879084cb0dc43da424b8bde103a0f3c4e9039305b42ae408f8d1e1aa404740cb8d4203dc2a0853f03ce1bcc16980cb049603343eb40cb81ee150429f81e7019607220f3c6f3198237fc13485711a963262065c0f70a7e0b4c35086f30a82032c6f781e7019b08cc32a8575062a375c1d483fc819703dc29f82d30d42150428f844d0506099476687c30f961f145378775108a2a7c16d824105be1da436b858d0b2e16642e3864b0c9a240c4618b83019a032c50642db93022b3c4bc42658d421bcc07b853f0a8225bc4de832505be0e4411982650aea0ea4143cdd706290a0e141858d136a25e47668a5710e90a0e2268199130225e4406896f04663b3419f87c3050e36a45568051088e18fc1f58bdb1cf1072637982db046613d46608dff0ae20c4a0a5c14b19c6028a0a5c0f7014614fc28f856912c225644ad89630de61a84169896912ae2b3c6d4864102961a5a051c98319ae26944aa86a1133a07244cd80f70a3e12f437780a30d2e17d43528b6d0326268c4d58b051d3a115c1bb40a3889a25b45a2891e811f028c4e589d913fa27bc22680171c4a2b14047858d13ee1a8450284e7025236e43e185c50d9d023e05189d9011e259c56289ef0d42272c22689fd140a139c0ca8843046e2b8a0ccc24118b104a62738a6f1522366c69d40a3811e028c0948ce30d4a2dba094c12912c61a844ff89eb0dba271c4ea844d0de2338c34b89f30bea26dc10b833f054a2ff435289fa82531bc435080f70a3e04a467186970bea1a9426589bd1d360a0a094c6f10d42273467186970bea1a9409440a3934a260c051808f0b1a03dc2a68bdd12aa1a844cd89a30bde13c40cc826889e316344d185ef10fa26843bb89aa8147260c04780a3133506565378a910ed22ec452e40a381ee1a842a68bdd12aa028c135819504d1066659781c6832b36cc0a7c18b038d028e28f899d089a21f444388450d9a1d4a047c14f010a272c4fe8995011e150429f8195002e0664051858d0b2a27dc50083458dea08cc31286550cf9028e00b823b13b227f432e8803106e1a842a0853f032a147c50282ab089a310c3e18ecd1376210c3fa88cf121e223437a823308922fc4342863f0caa184436b8a010d76182427784f103aa21c4638408f810a26544fe89d9139612f405180170d421654500858d13ee27bc467890f111a281470a8625011d028e04280a2833326a4042c14f0332021429f8541068a147412586f3046624b413a897b19c60bbc5b78575062514762c68ce3072724ac13f8946868b26942ca878a810b021416ec92d04fe2522042c14f033214fc2a0851f010a260c4c380751cbe262412682d3130a0dbc6ef891505de1992042c6a10476053c0cc853f0a3e09341d8808513b611343aa87571d9a26f4169c5f5068902162a0853f0a3e0b4c1268085076208ec16e85ef0bea14741c989d28a3b093428e8559135d14765678433924209fc49e42dd84760d1416e8433072711343aa875719c60eca16ec6f30aaa093416e869c85a7150429f851f049a02141d8823b05a610cc22687550eae3b341c985ef10c50e4e1a283928867338c4e94393889a1da4412884306de1a94484434589621124011839285a70b4c2fa83450476113441285a506de2482169c2d3068b1dac49242d38de608ec226851d0e961da44188843175e1c6467684ef1ac223bc43788b10c510a9e67189c4810b266c4ce8085054e113411d87550eae3b3436c89a30bde35644cc42a793561b645678d0513310216226823b049a26ac3aa874b0eae20c476682d3010a18444cc86ef0bea112457f419983321a84153824d0d250a9e2ca8a730b2a1a8412686a5004e280c36e89ec839316344d14199829e147c0cc88c713d6271c44289d51322113411d8c430ea61d543f08843106e) (ReplayFast.packedGroup 6 0x1b4c16c80dd111e09a442d8b1f0b8d070e37087c281ef17a41bb8a55134217a452a808306ee00dc5a486970db200e407b89ab049a23ac456886d123e268c4b6899b038615740f38aa9106e211452586b701da18746db41c38fbe29ac3f08a910d6e2afc15282d904ae09a4135818b147903de130847f049a268404280f7133e1f143548845111d03a64d18bcb0d4e269a01cc5e906ee29544d085e914aa2cb4251899d0bd2093452a8377006e2cb45a486970db2128c01c81c3161223ac456886d1356247c4cf832508aa15740e4832b0f8a03a469f432b8fa220dc42284c1098603b428743258fc61f7c3e28a6b0da60b6413580c31a7e267a0e1c9a1133e267458480f788aa26ac48f896d08161c2a01ccb2d0bd21a5c36c8b49006e0ddc0418a5501ee070c31f86570cb2194401c8015001e20b4251882708e21aa4508832513461b444218a911d0626aa01cc81f094620b434b86d9007232040e08a1b0d5226ac12b83251b8d070e41684a3103e070c2ee85db03062d441c6825700e2096c3548d7708e2133a0e1c4a3002a176c2ee8329070e070c2a8882d097211c4354832b099d070e41684a300de07145088471097103de59684a3103e17a40e1866501ee367a0e1c083077e2cb42f48b4906ee295431f8651065900de1bb80830bd2295426885d90d362d240e184a3105a15342e286a514220efc01b863f065b128c3fc40378bba176c0e0832d006d1fe650388431002269c3fc89aa9423284472b826a8b8b17a45a4837714aa267c4d084d71355160e4e889db09ae273a2a6c5d90106070c41685e90d36128c06f84f104da195c0e085c5006d070e1bb85d91692240c35485e90d36020c52a85830a9a12442a481c304d9160e2f4837709a217645a489030d5229542c18083099e1a9407b8a5904da07042e3801310c6014c7004a59810617a451e85a5038205841344a3d904e02642e3454d8a9a2f74134826b03821c14009886a946700541948d0c91e326ac26b899e91171b943648637142e18d405e847d1ad600541ae45d98bd2295457745d394aa26aa247c9c30eea1192205c7c5108a28ca1bbc5e915390d6e297872c844b08943eb89be864b222c4c142f99176260217bc9df13ce184c4f142bf9a5211a40bdc9bd067e27e20afc0c1026e1b22041c0830bd22cba06bc8450f8a0212041c5e90106004c62586ef02be035c34d817b18fa35f41c484b282f7312c37780830cbe174a06bc08301ae0e240bd8b2c81af17a406b417b98961bbc2f4808302f6057c25942258fae2fca0bdc37d01ad057e04185e9050622541a880550b7204b605e810d88fa2cd412c4101935613744cd40838bd2020c34b40d79a1631fa041c0d70bd200e4041807100de043408080d5038a17742ef865f071a16e41d3869a821b020c03780710dca035c2f4803905062b4402a85b906aa0fdc1c68bcf0bbe0714192810d0d55020e06b85e900720a0c52a80e3025a020c56880550b720d547548be300e605da096c5dd1a22196400540e398fe195c20540838bd200e406b85d9016e014437285e9050629545408259057e04b46b2809f02be020c07182251cb9057e1c68b5100e603dc26781770d5618945f140d78bd200e457c815f01ae052c00588f107060ddc0bd8ad1016e2cb42498259025a027a0bdc67f0cfa1bbc56c40d78bd22be41418a5500de035c0bb8a3d05ee04040758ad91bed057e2f4803914aa17742ef863f0cb237cc06b826d05ee040456885b902f60cc40af410182023ac217bc5451a4105ee2f485b907062be41418a5515b215c43728b2d01ae128c247835b00a205ec0b3810b0b05057e06b82d905ee0be40b2815f0d461aa424c809f094e21f448180a10da221143dd846d133528f606b85d9038a28f470545d38ca217a42dc8ec10cb2195c194800f0bbe071434d85d3162a036c51ec16504d5174e2e9834b0965043606a810d04d6027c72b80b707fe0152519c8370fa221d443688eb09ae115426184c10a1f1acc35b83e7023236da06ec6a9133d02fe25180bf01ba143a518c4d11b1d143e2518cd91479037625180dd00e2058c56a8dd481bb339c06e84790026143c1ae40bf88f602fc04c8013147a3bb424d4a218352015250dc015141f062c6404a038c5e2ee2484c36906da28320e4c4d90391241e4e289df09a627a2481c19b13ce27c426989cc8b3734242cd862091f333ac11e86210b3b16743b446b18d6211a2431c0f707bd20460b18550901f211436947ef954a003a3f5c69114d229423eec37907691f3e3eb87cf08cd1f5e227844d139d10ee1c0843b076d1f3e0cd84d313cd0fd61be83f48847108c2168588875b02340908a1a843b1f2c2dc8073043a0eb433d47cb8b72309c34283ad875a2b623e0c88f15da072a3bbc77713951ed60d485ba8f5724ec142891e8f1f18cc33f41f983f2078a3c5cc3f14e21faa3bcc031005a34dc45c477793760cfc4fb47759386283c4f4440b8bca052a072c4e7089a208c410882b0e1229bc55887e517822dac3968c4f185a156c2ae840b0282039446c476b89ce072a3a6cb4512611d1e4f589c313663b344e847198bce2b721f7c1a70b7d0fa61f783e90ab51c3e501858f13f11b3601183b68c5b06a4316469d834a16ea349ca0113ee184c5024665865a176a314c38d0295189e07b832d0295)) (q (ReplayFast.packedGroup 6 0x30d43ce88430fd232d43688a8b0b56155c37187a702fe07cc053884e8b970b745b786c1118a1da43fa85cb11262f1c497827f1295231657f88c509a62b7a360cb6f08be1b042e587f514de2d542478465163e2bd2337c6e516860bec33784210d32117c2fa85e90d92296409b84b3105e030252cc2fb0dca0c3c16c8b430cde1b2426884210d3e1a8c44586a10bea17a410e8b0700db2dbc22f806d0d832dbc0668bc7120a38ec19f823b0ff919be3608a5888430bec5a186e50842285c360866f1851108637282fb0d322a8c25386a1168617a43648a3b088e2e4c5528d0710d60bc4210855290d709ac1348b8f10d52e4e183830102e639e4135826901be089c5c7c011038d2a8e2bd8aa285a3142c51d406d85a201b45c787550ffa1c3458f8774971f2bfc462852315bf2b7c4ae42d1962e1b5c462884510861eec23282d1163f117c19f83f11362322c4ab4af592c208ec4c745c7968617d44cc42fb968617d44cc86a1133e117c57a8b1f067e1a8c4458b430bd208743728b8f15de1a645b6882f094e064c2e3818b04da09a406d82fb0d3e2dbc10b8b610b561b0426987f1043624a44a287a308622f625c7caf5163e1a8c5a185e9171e117c4458b430bd208745b6869f16de085c1668b33196629025c7c96d134a26744c182410b1a14bc74a4b1f843a268a16ec2dd12c52bd657a893a9117222c2278b1f0d422cb259ac2c704ad222e44586a1163e25c45c3827916692c7e350888b15ba1a8444586e5044a2cd45a18b870bd220bc0af827f163d0bb617689c0971b278422789c6970f250c227893e966b248c227892694ef014c027851514b5057e583812f02be29da445cb430bea08743728b350d32222c35086e50d32128c62e84550f292cd659a84a30dca1a625bfc9d51792275a59ac6a116692df606388e096f31a64445c2c704b211c44454b6b89462a9a5b4c97308aa25d213acb430bd217d410e869f0d462dbc13a8ae096ab2dbc3b44b51927a25045988948969308744b08979043a09cc4a34b1d963a254259ac99d08aa267a596c943124e09e44ba4b1f92ba113c4ac4ae1923a24944978921125a09045704b1992fa252c13c892e960b01c4037865a95ff24e411d893495eb247c13f895495db252c49e8e491281027e04f806895c727b44ee89b31856270a56fc23b04fe247206ac0d500692b764cd844f133d2b3e4ea852f13c11f2e66689de8433089c10c867c82ef1f2c0bb85ba8e5712a42f683830e5610b43dc44cb80de132a169c5f105a52b163178a9895731d5c4158690861319fc184867a9557252c30989469553326c49a44218d920bfc2104aa584663862551c6c3176a2f7a0c2c5990ed206142e643f187e2248a520c269148209b254fc50716a92a6616388dd8dda1b22404c3651011227e00a88dc82bf09540af48098c7e31f2097c2c7142e19bc0978258843b1b945314177843a07f40bb40999ade004c04c8eef113d188e4048622816f02dc03443a5874a3152539ca9304b129a629786d694b319bc18a42b99a22177c6408ea90571060e00a8011030617542dd46558ca619540054a4d82b2055c1384a118dba2772503c38b0a3a375247cc07100e60bea455c7e30fc21eec54882bf010234aa3e7c6dd0a462e9205cc0b900d11d1e3e287bb044a1d1c3e78ed890b736d460748419b2e01bc0b081c704d105e60ad81788677113c6948465067602ac0528d2e903f135c64f8c04863b1bd418e45978b2e3242406c3011be11fe61c487c9892e150c3dcc49b064a125a3c9ccd11bd51c4e2dd85b903520d6402a46e1817a142423c469b840a06b2176c523138501b64f4852313bd01ae176800a80d301a4036806b001519966e782ed0621188632c86208c87161c2c28449096d188632b800a8bb30cdc4558a0a8b8b156450245ad931209044b9459b817a015208dc243048a1c041e2811a8a9b062c0e2450f8ec620c2280c4d70d0e2a443b38a4b0c021302274c6cf04261b4a25cc4550fa512562278dc883ff14bc0ff440b880211da1f8c33f12410fa61f48464834307dc46c855c801f1ee42e7400b8342002c40682790f9100362578d1e8017003c006800b09d10e362218840865b0fec1ff8586864b12540b1814a842302ac23340f784221b3a074cd0b18f900f62c08589026600f206ec42b077502361e186430c0d00065488a6f089e34ac359846503ea04841f88b3b0e06011c3988793101203a400080b104a203742cd876880030004046871281d329bc227846507e21d9c19f83330c420374058808d01161da43008a4c81bb29bc23283f1154623e450e40399b56214a01bc3770bd2295406e89a1006e148c4cf40378bd229545a489ab01ee1a942f48a55006e1a5c36c803901062cb4254899b1d0a20dc3f687bb134626644d3833f18c2163c30980e881ef0ddc06e85e914aa268429285e914aa2672074c0a10b5a064c12d40dd807217a452a899b0bd20ddc52a89a10bd2295401b8b490d2e1b644d5824d01ba1edc53787bb14d61f8441b8bc10ab6292c35b83ed03ea03a4456886d01da1402074c5e914aa020c01b8b490d2e1b644d587bb106e03a206ec5e914aa03dc4ce85e914aa020c01b8b2d16921a5c36c8039135612a4192846d01ba02844218a910d6e0a9412c432597aa268a06ec6970db21194236844f0142) (ReplayFast.packedGroup 6 0x213e378803700a60b0c11a8e61062a068c0bc8d97174e28f2387c933129e26ac14286930de209fc4b4870f05861dea387c66f05f2253c49982850d2609fc4b4826b018609a40d889ab0de21a5c2fa89bd0d3200dc4ff870f0f9e1f2459984cb056e36cc25189db105f21ac17bc36f000a33f422a82f68cdf19bc555827910591f3e5d38b5a8f931f3c555882d04f21f2445d482d925e184c49547cf929e24cc13c82f90f9309a459982568f4f1bd46eb830f061a05d411a80548ed7127c1c5849686bb0ffc1ae474595a6192c693472b91ea09a2385c5e914a90586134826d02c231e2296c16101bd0ea62568a82816b02d42f483a88a43062c0d544f58bda13d200dc64500350cae253832a88af12b4195c5ef149102d619580b4875329544c1432b99c6260a0a1c5211766355a00dc36f08aa1e743e184890a5a031c00d40b5816a048649c83a912d502d61958989131e00d44cb89910242117c2c6886911ce22a44c18ba7001a263449c891d130a1b74292803b06de00e43638d030c9a1fa439d879b16be083c5ae8093108a2f0455b8abf0e2e1c7c16c81430e5e04f4063826b01de09fc63c80df010e02d2049c7c50fee12142458a5101262df21d4c27912390cae09084a3154e260a090c98300ea262c195898d130e134c090896b1322113c4c7858d07fa261419f8b6103262db43d3432b80ea262c4c889831ac2261c4c789850e56343c4c44121932201d44c5898f130e247409089831a1e26246b0872b1309079e3db84668243263409086dd0e150486130898d09a6148c4c18991089e163443488e71152079c1728cdf09d21c8c01a83a9132e1f8c41b8bc102420cac48a845683cf148c269844f108a210c42483a90ece114c3f28745198e079c25080fc8e5714bc5b984dd0e1700d44cb46e58fe21c345b8412189ba113c126886911ce1adc359861d1b6e048408c84670f6e1d8c663852f0a462624687898c823b1e2408e8a1e8a5714ac0a2855c894314ac6d8400194de000469443ad894232721cbc383094a1f22106c39708c903062c680c0835f06bc4b141ff88fe0832088c01d075902ee2ca81fe811b16540464069817601a2083c10700d1042e085806881b30364034409b813601a2043c08700d1004e00981108023004408840df8022037a070c01101c10406080899e8d83256c4e78925015a216a106c20d1dba121c59880c912410e6e1cd89c68cdf3a044a74109821201a2327cb2f016e0962230c6870d6611842d340e59042039453584e8859f135c3e742b1859e096202ec05d00be193a0c0c6dd0a4a139c69d87b714de1eec53587e1106e1b4c27484190d6e060415845cb80c6344428e82671bd9171e0b280628ac3134c19f8b268aaf12bc573401f8c262dbc4098039108a210c47789570fda22dc5488ced003e369a281cc01107e147c1b28dd484eb09d44b6443f9dce25da1ddc43f077513d63958abc89670c5418681591ae112461c485da884315845d6870a85f7249c4908a3f12550a464cd8b37123d08764f6821d139109d65598954843b24bc4f18c8b12c907a64d5899b134221f43b5406d8786373201acb430bd201b401a82dc82ff09fc4b140358d421b9434c8035094612b45848b430d461a7c10e806d111617d40bf893d124209fc4ab417f8bd22dbc0d7817f03d226220d7c95b178e2e020bfc5e90bea07943ab8b3118ae2d4201ac03500da0ec20afcc2f127d01b6036817f0dca1a643508b43043a06bc163812f0d92095c5518a77166632cc0af417f806a1b940bf86990946266a0bfc6a302fe260a0f4c905170105fe01a899b0d42267c5a185e902fe26920f2c23b0ea905fe10e888b0b8e05fc4ce85650f86268c2c68c4312a905fe372806d11161a845a185e9043a1a6441684ad0d3e29045848b6f036226944ce80c186de33ec59840bf8a5e267a036c035168617a403680bf138e06bc4d240bf80da02fc0d7896d00da02fc0d78b430bea26643518b430bd2087434f888b0d4217d4060817e835f1b945a185f5043a2de20bfcb6f02fe2dbc13c8ae082ff250c4a0893906de14bc76d40c18dca2a2405fc03509e901b6351803511162d0c2fa85e9043a01b44b1897b138e02fc13a406d806a0ec45a4858d122a222c3508b430bea17a410e80bf00da25bc4ba897306de14bc412406d968617a42fa821d017e2d242c68915111601b449e8941122e0dbc5a0406d85222d0c2f485f5043a02fc4458274806b222c5a185f50bd2087417d803500da0304351869f122a2d543fa817f094e29d20c8cc39122d05fe16e8aed16322edc58e40c180da2d0c2f4803511161a842fa821d0d461a7c48a8b6f0ed21d543fa870d165a0b740f484d316922c7c3fe406d96860bec22f86a1043a1b94163812f0d92096412b8699154629dc0d680111add00d617d845f0d4208742108a77006a01b41638b0704ae056c053ce8d018101b601a8421168617a410e869f16de1a8c17d86e508be222c35085f50b9606c41348a4d05b20c046b8806d0d92241c46286110eaa30d4571870d163d00d6350845f05f6108453b8b43043a19bc16381af14760f84351869f0dca2a940f285e916de1a6444585f50d5a1a3c259882f0b9606c4017826904da064470282d9018612442498035001601b418b8d31120e18fc28188c5162e0cc43b4874b0d1a))) (q (q (ReplayFast.packedGroup 6 0x5c52a88ac802f170c017802d0062005c46782811186163452887f50ff62ab43ab821f116a0a3445e84810f2e2304292848a851b00c40178281118629443fd8757005a1154297848c8503005c2f788ce843f11fc3bc407d913a09fc44c407b8502227200bc5c30d1e005c45e8455005e00b40188c2d19fa1d5c2ca882b11961a4434f86db11a501e6121839080b7130c14686d280b300d44f240578b7a0ca451c404389de30f2002c00511b501063178a3b153d00fe2828cca800b171c3ae86f30b4623ac00288e30082338c01f404180f601f42fa84b1173e347c47f88d711ee12bc2928075044a1b74210403f80ae0164020805b007e010c2d188af0686163400288e3037223ac37888ef043e18e434c400591d61bc4356805700b2010402d803f0086168c457869719c62a9c2fa834311de163446f82e90c7223dc03c821f06de1e6c0d88ab104da304406188fb0916147c00246398d5a343c5b5863911fe23cc03a86dd0faa23ec455c44f1155237e02b80590082016c01f80430b4622bc67183430b1a1bc434b85f511de09a413581b1043e2dac4c5421f91ee01e41b78aeb0f3504ae12b825904d209ac0c581c710823b4410f82a30d5204ac0094349869211da3b6c69109a6113c59541d183a206aa3aec03512251bce46f827f11ad168e2d1890f0bd2295447543f78d4e1c9a079c625081e1944352860f07ee03cc5e745c7921e168e14288d68b23279c60889da873712ac6c0415f82be32a2154c58d13a50a9e467888d141908be28e85c682bf08bc720815e845f2b2c3ad41dd99c6267a0afc1dd0de2057c0f4cc4b00e907760af8a910d5a093414481e906ee01d20afca9105561ab40af8add0202267c4cd86bb045e21b445681dc82bf2a4415586ad02be240c15386bb175e1b7461288c110fe113c0ee822e82bf057c3798c4a82bf057c62342a78d5a240c508415f82be08bc153899a845f113c26e839315220aac35d861114de17bc3f985b882bf2a4415586ad02be22144e388c713c20e6c5c686bb03bb184c30e861f14621d943b682ab0476310c67585910b46316c0ee82a90eb9057e155823b0b1a1da40af89c1045e2e1a508ca11175d08be3b68aad033e08bc129415f889e057a518c8d704fe236a50fc34b114d144623a846f0a2118ee2f180168b6f1b242db80bd0c7504d62c982470e9502fe101813500a902164ce80bf010928563e5892b12f234b44e944b189622a3a4f1c355077926e660a89be8be717cc53f498b8d8a28f24b5c6a70169242e3528b08911300d443e486b806e01d2062c0c7018a28320e1c1c30e591f6e2578c948d632ab453786b10b551f663f487f1144e29ac3f28839157e10641ea47bf8bca16e23b0cdff1cba002a31cc4a3094e066c02585e90c7229544d04639894e128c27386ad1206012c385899a8a23096c0d48a9b04b110e62ab8074859b2f841668be1035209745f081a90a2218ec23a85be8093014c31c804887f71b6462543c780aa33442c083fb08ed0d7e48c8279126907962c6833f0f7e079219dc4dd06750cf619f86131c2629c443c43358dba20dc42282e50e290bde26b8455103e1814488401f974e2954553800d0bd2128c5b7817f003e25144a4894b127a25ac4a0417f96de27cc71d89b505ee27a200fcba714aa2a9c25185e916de00342b4801f1196242c44489fb137227b449789d70dba14941b78d030fd220c42d48b910d6a064c5a58964803f13b452a85e9154e128c3788ba70996003400f892d13d6275471486dd02fe0c8c3e188430da60b64134826b10d6071c0c580c30e52001c3ed89e0803f2dbc2b4801f066a274436e87d912b6009c1af80b50fd20ba45238c5f04d10cd6320836f14be00e45ca833d066a24a43fa87fb007620043ab87610c0e159420483c7142a10e200fc641136626bc36e8813003e0c8c42144ed8ad225e44be896d174e1bc4625893712f625dc27686dd131513b64bb897b001a25bc36e84ec9317210c3fa8503046e25ca276c9770b1e22944718aad1522260c2d38b5f0d6625cc21f833509da205c22c8e42803700ec00d4983955a2a442d386b3066228c200dc7f5003525ae320803881bb037432d453188aa14c406384868003137400048838a8a220a48ac42b0cb5241e2718c16920b1aa405a48e7889e0cfc6a448c584ce178245dc5430a8a002a03fc65700fd22de17a826a914718fc45148a982160a8a445c67d184e196a434c6dd105d213e2fe84c0905f01d401b882d8d521f3e01380b48f9308d4668466f8dea188469e866e8e1f042c76486aa8cdf188400582330cf91676121859c8ad31ab401942f98a7236f217bc03913a500ce3878e070cde0be4387882d155609fc2b482850d2618443788697154e312c2fa8b6f10d209a413581b1018600cc3e787c916660bdc26582b716da184c25189fb13ae20bc4dc403380a60b0c019884e85ef1c3c555882d050a1a4c13f866f05f21bc434b85f5136a312c4f985690c2221a413580c304d206c45b78aa70f9e1f2459984cb056e2db4251886b05ee274a2b4c56912c121a617782f100160ba43788c4b10d22a9a387c66f05f218444a7893304fe0a144b489ab0d2600dc37886990e1e37fc17882e910d3213c434825704b639845b682ff087a11c42398e6f080921a60d68b3304da037c25180750d55) (ReplayFast.packedGroup 6 0x2412057c0a9015e2142315c62b0f691a3e1c08026877725142928940870312341c086d90d2e0e0436e86ad161217a42f7807500f224a413c83858d4a007a1c0c6ad1c290bce1c28bf483bb0e041dd405983ba277c02c89dd133e1e545d389c11ac226c419f8d0f044a273c493894306ee27842c68d550d621e72095c3771c822db202cc5550d1e01644f386dd025602d40138927133e07744ef868f00b2279c36e803713c2250c2c6812b016a02044e0855510f600345b589b1139e2c2401d836f0d8e1c6c3ea88310f36083c5af8afb16ba1bf4049880e825702044e0899f001a311c4ae803716d60adc4e782f312ea0ba4095446d8dba1bea040c0811659060635385688103155422f818111d6279c49386dd120607744ef8943133e2e7c38589b113c20cfc13f895d16da064c53287f1144e1c3441c846d01021ada0c0c2610aaa1a3c4e78b09103626c402c81dd13be0cfc22f855510f6279c4818b730302278401b895c903717d452a899e85eb1d7435b42f388fe15540ee89df16122292071c5ef0fb6020c5e8881b01e61aac07185bb0382281c46182f31a9d038e0418bd1103606ac10181fd01c60bd445440e38bde038c4618be291df1a5445748eb8d1e0162158c137056123767338e268083280c02045bb941e16ea079c5e301e51756393860f0baa34ca024c35900922dec23e4463839e118c0e443259476237203eccab179a29842f586570649010631786eb112a178c51d804100f923a61b780ba91c7075c0ea806c91c331e403448df81b2365a420c069108231e23c7c78f0791236e2e78c3691b301a423c48d780e601bc31448d384aa11f23bcc1d90ef1233e50b88cb8d922f84464c23509651e3e3c2863a8813013c3c781fd0f210e8620884090741231e5108e6091872be43108b4d001523061ac8404840b081400a81ac917b15a435948b98d46385244cc26d04d606c444c48b584c61d2a458c6b315f622be30d86190b3522b60e7806c8993132426281bb09b216c2072c6dd0fc60392452c9e10b1a26c41b7892711921f1c5168b4f128522864ad845512b9227660489c685530aa44ea489985b20a9a428c6950b351336266893e902f173c2cd47eb92b625742b28956854f396c6e04079929e1b744a24017802e01e2002c005054d1f660028d7a8003005c0028000818b005c00280c48fab001400b87d88037005c002801a866b005c002833480db001400b806c812700140494787802e00143c3411d800a005c08e4181800a060208dc005002e046a2ecc005002e17623cbc017000a242219dc017000a0cea088c017000a044207bc017000a03da3c0c017000a3402001c017000503fe00b80fe87ab001400b83d48ef3005c0028c5a8ed7005c0028d1a886b001421a475d800a36da391c017000a2c0238fc017000a318a0ddc01703751c6e00280171a05047e00b811e8e2f005c00288e88e2b001400b88168e23001455b4703802e3282380c01718e51bfe00b8ca6866f005c00283368dfb001400b8c7081a7001406946f9802e2362076c01701d91bce00b86fc8d33005c3804695802e287231dc017000a282a31cc017000a1c8a2e7c005002e1c7a030c017000a01822e6c0050e05171e002871a808f001402345b1800a1c5a2d1c0050dfd166e0028b3a8a5b00144704511800a005c38a44b1802e001459043dd81920f72246c9a10a4a2672240c5ef08432b4438942db86de0b6a1cfc38f092d0e5e2f5839684fb09f44d4439d99a2166c66a439193ce27e44e6844f02f62d821a1c26d0a5a09a2146c0351301098e7698994843f284c0decd951da1013602681ac83431a2c2928abf04c6121a072c01709d22f040d040978dbe0392016c0970b11005e00b802c824f06a428885be8113150c3b5407d837a1b2411a8be080f708d45ef402f8c423792015c6df15fa29e200bc899002e231c44e827f006e228200bc017117200b4015802f0b2a163446588c30c4a17bc536869519c605da017c07d005a22843c0802f11861fd4556802b002e22e42e1889d00f6229434c8031151212a40c988b5148a22c203dc279113100c65448b6c805f00ac531802d824e233a015c8ad005a233c01780310dea1bac46088d30056230c5288a2d10521be2015c07b11420a3401588b1011206a410f834306960d543278054868700b446786d90062103c2d888ca843f01ec450802b116222b41698dd6811300ac45888ad00f62284044821e851b00142cf802d119e22b437588d30dea230436c802f10a217c431d88b1117a148c26b86911792208c415870915221f945e086b30d6e153c622421f80f6095c450402b805a233c36c802f005600c434888290f4228b41cf85d10662103c46540899bae18c4610407b805a01ec467402d8de222b200bc089117a115400b802f005600b44288031024e233c10f88d30a5e12343e187c715221d9c3d08a2d14a217342e788c30b2a18fc46586250b720cc414088c10dde19ec2188449073a22c2140c0050dba135c60286b70982130c0fa83e7023235ea10fc127006a233a093c89d050a2262044c089118200c40168525091600bc3e38a2d0ba21a9446540898112087c467802d00621b6c14088b1024e1c4445a4281805e00b40188691105220845168ab10b9a1a1c5dd4127843e233c36d802f0062049c3f588c2843f)) (q (ReplayFast.packedGroup 6 0x17bc54e8030812b032c018401d8042007423540818ec6331a022c8c5093900c60038261091e1b7422f84e70102295467185e900ea016422785230062009c05a80571062035a018c48f08be001c0408a550bd201d402c8523089e17d43788ce30dba1ab427388ab0aba05a45528031029e09a416c86d3108a210c15387bb15221d9c0ca846514961adc260850107ca16840fa80448063123c22f800714aa17a403a80590a4617d437886dd0d5a095c12d8031054a02846958747106d022e36786a7178d020624786dd08be02a4436848f0dba139c227852301020a240458a6b0ec61b4c36784e918261304261841501f60a5431d874b0c0a0c9c39185990de5022e24786dd09ce1edc41886b703960a945154081891e148c227800704c21b7427380570f6e20c435b82a5010228ac4aa4081891e139c22f87b7089e0a4202bca6b0ec61b4c36784e90982130c0a484150f0d001e22f848f000e21a40404007800e21143dd8843089e025424784e708ca17bc2738a9115ee292a003c48f0a46113c04a86dd09ce033400384650662092c671879e800f123c0038095019a148c22786dd08be139c2f286cf0c7e31f42ee836500ae062c04586110fe61efa045c5230dba13a436786d3089e139c602881f0d7e20dc41884150ec6130c0a4863b0e8603a443a84670116045c07e40e98c7e170c291844f10ca25bc4b9849108ca1c8c0438333006e18143798a1912a10336291844f0dba139c3db87bb0ec620dc52586b703ea130c08c84c107ce1b4c36784e900b605242fe8415016a1a9c2284095800e123c36e84e701d201642278523012a0334432896f12f225ec0b8858d11da1edc3dd8bc10d8e187430f8a6b0ec6168c36984e90986052431d40cd891e148c22786dd09ce033442288430f762a443b38a4b117a1adc26084c307ce17e408c81f5008a2e8443789b70b8e16343c18753033208e415a40cd891e148c36e84e710ea02d406687bb106e035a066c48f0dba148c43a80b50d9e139c35380cd174238ea04ac48f01d20164291844f012a001c36e84e70b8600dc07b883710621eec5358763098204fc2b4817105ca21d416786d309d21c8c20a86050c721d4c56b811a82e325bc5d08978827f1a9c3e740f78de217a436e8a4b117a18443288cdd0cf6086420e81c5031e183a074c45f00ea00dc24786dd1059025624786dd08be001c04a80a9905e020204ac0950dba139c2278523134626645d087b714de1eec3b187e1106e130c2ae8a4b0d6e04fc0fa84e910da047a04ac6dd09ce210c54880a9012a0162054c45f0d6e01d4354803702e1025627386dd10862a4445e85f90d6e292c0fa8767108a1eec22785230982130c1f3811917a6011644087d8800f123c36e845f000e01d402c852301d202a41fe8045110e26744d2886d086a268a022c3fd0152123c003845f00ea0164291844f072a1b7427380b501ee20dc418883b14d61d8c3f286cf0da613a44d184c10986269420a81490b1a18ec3a98743012a03f40228115081a157a07bc48f0dba02a427380d78d4e22f2054cce301d2123c003845f00ea016429186dd0152117c06b40a98152223a074c4a91a3e25b42548d1f15c902a6353879e800f001c5cf810f015217b424786dd08be139c01b8027016a1aa402c822501d22f3c2b488bd0d8220dc41887bb0f8a29ac2b7821d0d9e068417b40e986ca060436e86bf0d8102a600385ed091e1b7422f84e71a3e00dc5cf810f004e02d435482251b721b3c31f85db0bba0e9c61d40078bda123c36e84e7000e00dc054810f133a1f0422681290d5236e43e180590d9e301c1ad40a98bda17cc1c180eb01d2177c32f8182800f13d42f68395091e043c2e186dd09ce00dc4ce89a30f821134354805901ee0d6c003836515d22f3c2b488bd103e255442d8837015233c442a448f891e0ff44d0448f93421d6c4af845f125226cc43f8ce3006e27a43ba807513d6251402c819b0b1a00ec227848f16c22ca43db87bd0326065c30e87a10e520e8c42f80b501fe1eba245c2af0df912162918ab510e90bee491892b0b1a0bea108c03502f506460c8893c83ab181c30483c3078a0f040eb81d903aa11643a587b7090a168c26f8210890b0cdc31d8535162d116612482930de61b5c29a863a87231bcc19b86d682f705ec2fa85d281ef1f0c3e28a6f108a2dc4233833901ed0a9e4218767108a1eec26f8467022e130a0bdcc31006e116402c89bd054e27344ff8e990d1e27e40bd844f0b1a1ac43e1856513b62db40c983911206129c5434459986221ac153ce99054e27c45d389aa854f15543ca89ff12661a3c4fc88910f6a21f4553800d129e128c4de872113b638ac01d871b0f362d7467282a70f8e28b452881b1068609fc4b4826d02c21c12153c891129e276c499879513fe1a3c4fc84850b22122c22c80c3018e09ac29682d9054e1a9474d47b58faa276c25187b48fab1a3c4fc879513fe1634499889108fe14943da84af137a1c84363894f00761c6c3cd8b5d0126211455f82d904d6030c24587c7145a219c52847b5954e26aa3cac5e90ba5103620688da8df71f8c3ef87c514d630444048d788d1f338c4d543bb8c622a5a1c0c0551bae04dc12c410f821e0e044178b08821f242c6e1848d0d1e1c2c67183bb1c52007c1c08e1f021e2eda347cb090d1e) (q (ReplayFast.packedGroup 6 0x4040724039851a25b401c8ba7031d00e60c7803912de00344b6403992ee04fc0c7808312f625e449b891b10ca00e44b98b6b12d900e601d86dd0b1a0dbc29280390e361b1c32687e90fbe1cec3cd820f16ba07340498331108a1c4455f85cf094205140a684d1100e03ba09fc18f010625ec49b891b10ca00d44c0881d12de04fc4b9836f032225dc21f871b0f360734198824b06c625f20c8c457031d04fe2f78a8d031d020e4b686f1010600d42f48981150a0642041c1a1039625cc4bb843f036e01bc01a85e9130200dc00e8971004e02d4354897509ae04fc54087db01061bec15c863f0aba30ec0e2818b0ab205a423784730f220a94081813a827f00d44c08037003a25c409f84ec839725dc01a86dd130106de01a8621130200744b883a9010613b40db8037027f0ea409f41b78dba25da041c035130200744b883a912ee17a404187db112a31f447e831f081214845e886110dba00d44c0801d12e22a0425183a9087e020c4bb8027016a1aa44ba8b6909ae301402b88308343084400e83a912e1064600e8970831f25c400e828c81db1f8c41b88451782156c35986b701da0fb43ae41838bf216540e98c7f13f905f603382a282e32f6c32a867b19860eac02a83cf085d036625283830bd62d943fc80d9093505262f883570956112401183bc822f0f0426d84c0820320ac3f2882114d614aa06fc447088237fc3d340d788923604066c56d17bd02a61858671061d0256275861914950216274878680b700f4356887d0e4a02d44cc805b00b2268447886a7007a268429189a5127621b44d38d471806165432081b710862124363855915221f941598c05115e247c25085ce80b700f4356887d0e4a2412021c7f51086140a01ece410063266c00ec6ad08be025404280a90ad200744cc89a3134e163c19f80d7019625543f88a270e1a20e402d807500b22b740808a3f08d6094435d401d803a00c406f8171010a02a404a8555019a016426e803d022e010c0a4833d15b50526490893d161e25bc01b852f1a5a26dc5ba87c6808702a401b8042822f255c4b0833d12c900f602c84dd003a05c404280a90ad200c404a845f0af200f42f48856807b00c40b880a908be045c03982ef02a6009651e8a2e803b117c00e84dd00b21c2c03a401d88be05c4054824d012a009462e803d010a15a436c86ad003a20dc35d82ab016a1aa402c852f0292093c12882bf0f6e1ef46258ab1144e0b7452183b282931ab404280a90ad202540b8824d004a007441b86bb055602d43548059007a1b646258b6f02920b72012c45f089a315c012401d8f76317400e8b39125505c668780308293113c22f82fb0e9602b43db82be82571a643d44085815217e4018808506ee010e01880d71a1e330404a855508be01d402c84dd008626d449589f3128e2c443e5827905b625e4050882701d31b141a1404388be01d402c84dd0062035c68787d7012a33042aa80e910de24844db893d161e04ac3f487f101ee1c34021412b8b1a1374356820f05ce03dc3db82bf08ca028405280ab0f0205f441340f78a5e16345238ab10ec61c6c3d688711ace13041b8878e81d3117c03a805909ba00c468787d7012a0cfc70987b70f7a2ac451380e900b227545678d3f03fe030c17e812a81d30cfc0188d0f007a1b2c2c688e514ca085c0c982b7025616b206bc031007a0254356845f0aaa266443689a31276247c1bb833f007601d44d28add020216345b08b290ffa1abc0c9861d0f3a04ac1d1885f12da005c3d940858062025401e805b05ba02144ab895512c21b2c6878c5c810b025402d82dd072610cc2c6845f00ea0164227833f010a245c0cf8a650fd21d2c11d896a810b117c03a8059089e02b40f2896a80b70fec01ec0310dde298c22f80d700620ddc03a805909ba113c3778095007a021434b8aa71a1e045c07486110ad203dc3e88837108a34ac152814904b2016c6b6414980a608d43d3814905b22f1473c405b854a1bbc3538a13016a05d409b805b062a147c33c8d06822f0ddc08b4085807a00c406b837708be037c2538085022f04ac0a7826d068628f2042c03106ee129c04240df950e00c201ec0310dde0ddc22f807500b2137403780df0c7e19541138229117a09a441b88310fee29ac3678d790a3e24342538a6d1a1e199c01e40df80de01cc22f80d700620ddc03a80590dde025408b8aa71a1e08cc0a486810c2203a40958a2f01be1a6a0a4c57f088e0a1a08bc0310dde1f9c037807301ae117c08b84f101be28f208bc03106ee021604a845f00ea016426e89a313320cfc70987b71562021207bc05909ba113c04a845f0fda1eec3e28a8b08ce119450a83f10b420cfc30f80a501561d4c4b782430f0103a626e844f08be303c42d88370fda1eec3e28465142a0fc419c8341067e0294055893d0e2a26da057c1370b1500763f687bb032209fc0cf801d08be24841f8821508d629146a0861f0c3a164c05740d7815203a41c980e901ae016426e844f006202a404a80f7106e1fb43dd8191022e248459c8c5d1a1e149a08bc19f190903de02c84dd117a2ebc4b540e981ae016426e844f006202a404a855510c225844ab8919126a0cfc01d84650f7a1eec3d0883717b222f46078d2b07da187c1d187b10b460abc4b540d780620336377845f03d1032e19f88788153) (ReplayFast.packedGroup 6 0x12e02c800d000e02d44af89eb13a21a7c22a817b021e057c3e18b30801b003402582211359012e1fe8030801b00c4006804b135e02e65b58030809700c40258557174e26ca025c031001a00d4018870b127a11fc4db817b10de00c402582610aaa001c05a8921017226d400f85f90dba009c02186a50686062c02c8e6104ae115426b83e1054a03dc12540b999c600c2025c031001a00e449e8279124100f638f87e88063001c05a8031007a22240134031806e04540aa803502f600c401e888915de001c087879f108621143fb89a702f2269432080b90096237419181b102fe09b41348161046e364c03388f904b220446b982d507be133a0bcc5ef0646392a0aac557044904561128557006a00f44448115006e00c208ac17b007a043c01b824d022a2694352805909ae21b44ce89991aae1f1407640b9822a016401b89a5108a1f144ce8d571331016e26484d50989015e30488e30c0d010e41388411b2d00c601a817b0062060401a817b003a266c4d28035007a016c126805702f602e43f088430086269c35280591346268466f8007016a135c291893b10da266448f86d30832072407686fd0fda083a05cc007016a05ec01e8aad152202e44d189990b1a2b244d08b5f07aa050e29486c681732a445568007016a05ec05c86a500b2268c5648277022a135c2918a67123e1b4c49d8999108a21243fb87e50f5a047e250811e822b00f44d040e381f20a7a05cc56916de260c4d1405b92aa00d402d817a80af222401ec03d0421001e02b80390d4e02e40038143006a05ec087815501c627544a081b90dba2dfa071c155022a001c0a1803502f6043c071801d00ae00e405c86a7049e25244a5893f10ba003449e891708261f140bc424f81c6015c139803882f3211419a881282ab050c02b83db0071038e0718143822a084400e805700722e9c266411580ae2bba071c0e31112038c003803502f6043c05c86a700ae00e452a85f50dba27444f58ca313da24a41ee89b281c7015c01c80e306be1bc401a817b000e02e43538729056e338c52a819316de15a420b85f502fe16a43f485d705b20c3c151815502f1038e003803502f6043c05c86a700ae00e44ce89a501c610e44cc878d123e21143e2841281c7268405c89a50d4e269c4368007133a00d40bd810f05120164478845501c626646ab81430f862a443b38de70986186408a82f481c700d40bd801d1336268405c89a50d4e269c2fa84af0c82038c64e856883f306340fc4237817a1202003c00704b6268c12d824f046e1a9c003803502f615a405c8b6f04ce09444d3426784b602e44d2425b96d6093e3538007006a05ec2b4801d01721aa42ba89c1059e266c68789c2846f00d40bd801d046e1b64544400783021aa405c86a700ae0cac01a817b000e309417683ea844b00d4018817a830317bc54640b9806e1c2c05c40e58d520162071c5231bce321a05cc05704e9027e201840a81171154241848680af1aa4108805719c6015c11282610d4e007a02bc08b0d5a093c43e809f00b2089414486a700ae02e429180590d5a21f42b48de710861b3c71d89a700b2135c356887d179620c45358c01134902e65b7856913d227b412889ea80af016424685690d5a21f41308267106229ac36780571945022e1278225103a268411285ef151a08942f7809f01162cbc6cb884104b20b04240408b813e016429186ad049e21f402d89630116295c3f5409f849e1ab402c82250302018c2f286a70e1621f401b825b0572070461d835101c618443198ad10172041c4d0809f09ae030c07280bf054a1ae441b87c51a7e26720c0c70b00b2093c0c086ad10fa099c41882610512096c24689a100af135c4ce845500ad099e60289a084b717a4546822484a3260c021424f844a2e9c01e42258d4e0892125c8310d6d089601a817b044a092c00e89c90d52266c6878dcb05da06c43858e628497007411bcc251a1e266a112c03502f600744e486a900b20a2411289bf046e266c52a8d610bd226b447489c6846f05ec00e89b9044a01644818c25003a098402b899b1062338c45e422983622f22110c01d0421087605a899484330f141e08850842b09b43628d9683ff168c6d640b18b621e0439780b0812713a404941e981aa28ba0e5c26b0616036c0bc41c58dbe08da0dbc6e717a106861ac88d30b7d06461a488d882cb198433186f50c6a285c51d850d02ea0c442c3822902ca10b4005418f8dea30741924167889217c433d41578c8a165436d8745176e350c60081510f0d053637a814d1476142c22386350b0e0c1c340414d8dea05140a68a170ce6302a0a6c4470dea2d8c19286791069051637a80cd0d920c7450b406b85d601aa09fc2f10f4d04c630e85a2825b2cd40d48bdf158904366ff830b02f2055c517405980b227944a18285124d03862c68745023902c62348af3016102fe68e82a280c7179c64e84af1c1e0eb41ab85bd158e18bc568810d017e069c0c6818b01c22f9411086a900c616942a58103054604c40b340bf8bce0d5c63a8ac7025a2b42031cb890bce018c0ac8c0d103a0d5c2de8ac71c1e2254568865f0cc604fc23e80bf062a09f209fc139096609f2086c5e70e560d5c38c85e70b7a2b1c0e085210046043405e806907ea0152072c26711e9024e41587e5020207dc3c340838e12))))) (q (q (q (ReplayFast.packedGroup 6 0x58430881cb05fa08741248247053a02de08980b7115e0c5c34a429d8db2095c0d38259049a05c40b088c7053a02d46ca84e714ba3b443dd826b042a03b417885e30b96094214ec1a700d21c4c17386750b65072e12c82e915821e6476888c7069e365416985b9033619dc0e5429b80b6019430886a3043a08ec04882c716a60a5e59a81a9034e2c1c16682b1070236541ff8ed10b72178c10a408181021eda02dc59f0422016c129c6a3043904de5db8074814f094c32c8b4c80b7167c108817b0c22048c2cf821100b6029c09b425385ba0aa400541378c2e163c0b881370bfa067c3a987d104ce134c260419f889e099a09bc17102c202cc13340e384fe01e2059c44f09a61d4c58b87d105c20b8c45684c0814f167c018823b0122117c036c6eb058e096459a86c904ce04dc17b8053014d016e2cf8031016a084437586110246232c05a86a3043a099c0bd86170c2a05c40b082a50d860b1c048823b00b6191c2ff80b30efe1d64036817881670a8414d80f50df901b60cf86470476185c30a858f066a13642cd86fd01c602cc3be405b847602d430b86150b1e058414e82e105c605e40cf80b300da1df43e8805a81671fb43b785ab199e094a036c23b01ea0a5c2e6806d0e621834401876f04a609fc059405b8542180c0ec805a853b1b5c58b884308b61d9414e877905350cf61258b22866b191c32485fd098a03e4195c0f5102d038e2ff80e30ed50ca61b8833903850a6640087670d161a243058299098d0c9e5688bb8830702d406484550a5e05c42698b7103861ff43db836514d6060c31f86d6863f0704395411b8482046a04bc525012d0c2e25e855285fb12f435542fb897a146a17bc4bd0a29004625e8010802712f400942f5897a144a02ccec900b10426084805885db0f5c02c42eb89fe0162082c10500b10b9e1e8805885bb152402c42db8a82016216ac53f00b10b0629e8058857f13f402c42b989f6016215ac4f900b10aae27b80588553151c02c42a7879a016214fc6a500b1046e345811a825f19ac0974291802a16ea146c46d07a90a1e22782a6830f0ab4245411788aa23a205dc4550175031630981868043113c08b401980320312001c021000507762f581dc850312ac1c6427d86520e920acc159101909d6554817884e7133c02c414182821be2133c6a100b1098e33f867b0466043a003c0071979060e003818284b7001c45c4251800e3892127c0071169092e0038262800b001c00241d3800e074a11bc0070c85089600385c48443001c3bb4211800e1a4a0d7c0070cb9066e00383ae8317001c5294181800e37e20bfc0071c2905ee00388d482f3001c4a64171800e27ba0b0c0071119055600384b48247001c5004115800e25fa087c0070ded03de0038a0481d3001c4dd40c9800e2762060c007096d02e600384ba816b001c4e54091800e259a03cc007126101d600389fc80cb001c4fb404b800e17da021cbd708aa024465887550eb2130a01cc06911b20d7423d4037800e25fc4ec874d132900d62208581063a05c2018c0071351007e22183b6803b2f6c33d401b88ca119c0558780801b0b342db4007806200745d3800d000e02d401a8b6b003e0b7c00d8043006e00e403c89410246251201bc01b008600740068007016a007c16f803502f600c45b58ba71252249436e81228037007c00d8037125a09e44a44043803a003400380b5003e0b7c0188b6b006a2e9c02180791282245c4a2836f01922e2a021c687003a003400380b5003e0b7c01a817b00622dac5d380391252249436e836f00ca2afa01cc279003f007c01a817b0062338c1c2801c803f00c400d8aa7003a2e9c01a817b16d6043c01b8ce3049a003400380b500b2007c343845510ee27544e989d10b0632e44a086dd0095007e018801d00362dac01b8059174e00d40bd810f19c6093403a892d129227ac44289d504f2135c36e8039003e03b402185f90f8a0d0c298818b0e46095c4188df480eb00c400e801b16d600dc02c8aa7174e00d40bd810f001a338c1268007016a01d443b89d313a2160c65c894105521b740cc80ed08c600e43f687f70ea6010c1078b5f048e09241a1859b03621a541b48a5080eb0164018801b003a2e9c01a817b16d6043c01b800d19c6159447487c30f8a2a443b3884500ea00e4021834303620304440828113d101d6006836f006200745b58ba7006a05ec0878ce3000e02d41208875104a1b742c689e8803b0884006801d0062006c1268007016a21cc4e18923006a338c01b817b113a271449f8075138e066c02c8c2505da012e36380ed0fda1fdc5af820f0f5a012c418883b14d61f9436981c90df9012e00380b515f60f542d186d30c7621243f284a0803b084400e8923127e012c13c80388097006c01b804b003600c42bc82150bde28f2025c01b0062343c074401b80361c2c018401b80622a9c00d8075006a05ec00380b5095a009c73486dd0e7201e200dc0350036155400380b50cda05ea00dc2210036012c05c89c28097390411083b080370164006804b003603dc4ad896312ca22842978595035d006e02c804b12be27ac4e889ed1252003400380b5006a25140bd815f0035012e1108031009603dc5d3895881ef088401880f7174e271a07bc059044203dc00380b50422057c3e18565001903de0188ba7137d) (ReplayFast.packedGroup 6 0x78e0bc8a9903c5076e45d82ef0466076c19281ef888e05dc13441db8ad61b0c188407b8dea11242f882d30d0a01ec19241c9801a07242f885e300ea05e40ed804700f21bd430881ef02ee037c0f141ef808e07242f885e300ea076c177826883c709fc04841db824603a400688bb0192076c005811705a9076e08b82da8393011c308800d0dea078c0e481db001608cc34285731549078e220842d0cf5076e09180750dea0b6c2a28b050192059c0e5c11701d10726337822f0343058c135414b8bc6052a0c6c18d1bfe110418e88c7032b043c048418d8dea06340058441063a1dec02a418d8dea06060b9830e82ef08cc1138680829701d42f88595029502762f1866e8027004c04e413d801a011c30886bd027a08420a5cb8101d104f604d812781c60242087c27f02f1026e17486f5056e1e64394830f061a09640d481a702e608cc0f182a301ca004c04d410b88820b542c341058416076a059c4491779021600686f50ad2048c0b086110c7e001c2f1866f0cfa19ec09e8235088e1dac02a8113115d01be082827280b7045413c8178808f04540248178801b016c0328611008e038c048800d034e2f4202cc5e3146616e2006c05b008e038c048861100ca00340d48bd0801b016c0428123001a02d4023806f0302184403285e30b720cc4085805904a202ca02cc5e30b722be458582fd014e043c0a1838304fa00a409382dd00b209ca0a1cd0d0296036c517410f8bc62be42dc810f0ae205dc13e87b88217019430885e30b720cc40c0817b04ce113c0858464816703242268b710ffa1edc300876302861304059418182e2139c269826701ed01be00680b502e201bc0c084e70d4603da0c0c05b00ca011c30885e30b720cc400680b508ca1edc12d800d016a02140b880e50a46113c0a18122814f2c4c0538b14828729ac3a585fb0d9d038e071817882171ff43db8601192502ce133817e808f011c10e825b008e08740918075001a02d4042817100de322429180e480df113c072404984f201e2023c179024601d4003800d016a02140b88049008e0454133817f16ed011e0918171010a003405a8075000e05e40248267008d01262ca8161089e148c26987530d1a2c5c05987d105c60b840f981ef198e130407d83c5078614b438e8004808f05e4003800d016a021402d806502e2048c30880f702fe060430c8031009216e402380e906aa0d2c6eb864f118d011e03a859502c2011a024c0750b2a05842f880e9008f050c14584e711621adc0c38d4318a6211438087f70369003602d806502e2048c3088031001a03dc0bf8047043a012403a8007177203a40378179030203245bb811505fa2334081c8c706b20bac1f7847d053a237a037c36100e901262f1821d030223343894047801a00c402d80650c22011c03188950bc62f446e7804100922be40358ad90206042c03788c282072f442f1869d031a169402a81030545042e686812700df01bc08581f90545049e31082631be5012603188950bc6010402485e30b722f4403181271d52286c686412780e6195c2a685dc8093373c5e885e305d2235c14881f90546042c08386210c52015463f841f0811011e00680850246001c072807502fe03dc0b881610a46300c422884310921fdc3f288150b2e11740bc81b50d2a22bc0e4807880830d442dc400d8d4600c402d80650082099c093821d0062016c032808502e2048c3088079008e1b6400686c914760b2c02440478a4619042ca86ad00ca05846018c891086212422a876510021f9406481c9103203a42a7804703ea07bc30684bf054104de08b80c8824f0874018805b17c20b2409386d91191049e03282cd004d01060208074801b00340d08ce0810b02140184047808e188a042c08504960394042811504961a8c02d8065024e05e409180f702e2135c30c861b04720244122824304821a2c0b0861102fe148c07687f7026e1c4c08982190eba130428786b6826f178c09b412780b6021408a82390486092c03c868b00ca05c409181610c2202d435180f70c36139c072817f0a4603b43dd833b08ca03a419888a6816f148c07640ab888a278a042c123053603dc30d826100f21a2c0b881610156134405b8091047608f411f821d01ca05fc29181cb043213043b387e1108612840fb80850da502de055829b00b601940b881230c2205e405b8127119a1c4c1c085e305d605fc03a82fd0a4608a46e540b789a203dc03c868b0d1205c4091816105ea02d40fd80e5070205fc10e82d307760654124824701d2178c3f087f500ea001c25085c90c8a1e5a055c29b01ee01e4345805b00ca05c409181610562024405b82a5056e0b0c6eb82c5043a0b4c124824701d205fc15980b509ce1adc41b87bb08ce1194055833311dd0ace1ac88d311650ac609180f70c3601e4345817102c208ec11e823f043a039412d84d70a46072c10c84c10ece1d643f0884310761b3c2508510839703dc3458907056620c41128763109d02de14d80f700b60194091825904ae069c0e584cb016e0ac476882f70f320bf217bc8c705a60d3c6ca8caf0336036c24987ee85632b0417e40b78c220584072821d0492091c05b88c7053a3b440348a2f042a10f432b85e30cf50a76169834f1b2a0b9c657819b112a0cbc2498d968397016c0328257034e096414d80f70246)) (q (ReplayFast.packedGroup 6 0x88437280ca80230adc151801101c906062f383831a1902be02a8259018202ba0adc15b15a1057e14f812282b311b43838b5e825704ac59f414d904229ac29184d7010503d634c87b28103137c07a808108c9052e13f80311532024209ece5d03e504e61b2836d092e1294074411796660d0c0d6410f8a5e3b3207ec5e3159a2f42056c053009e0bea047c0b50572113c5ef86e909a203640748221011e01e4005862108ca08c43de86810f4210c45ec8178811f036c06c80e9016a134424e807906ca11943de87a1039a05e2042c0b5108a210c3dd8c4308ce02440508ce1011d01ce00680308087178c461400d808e003430881a1008602d40398507042203dc056810f010a03f2087c1490a121414463849f0932361c4418cc5013a1cfa07ec00d008602d40398cd1046a011c28382110a120aac091861101921154297814b0136080c3c840ad801a010c05a807319a2141c108814901d20aac0d086f5024618442208227198601d42158d87026d01ce02180b503420034023861100f202b403982ef1bfe0c041828441153e39e4108842711820632039c00d015a05cc0ba86f5008602d40d08d8901d2048c0398a5b029a099c31083c700ea038e24f813680e7003405681730dea010c05a81a11b121844108809d00e6127c24b8581195e11041c7407381c6003405681730dea01cc779800a80e7032407181230c22003410880ad02e6027403a8595008602d409e821d008e01cc0fb809104ae09640a781a711c209ba071c1230c22003410880ad02e603dc04e80750b2a05d402180b503421bd409e821d1b1203a418380e30b0239e424f863f0192214c3fa815f0122375c16182b281c7048c308800d042202b40b9809d00ea165437a8043016a06846c484410afe0724657839e815b010c05a81a1001a1bd46c48047024618442c38585031e037c220849f042237fc05681c90b2a01d42f18bd105220742056c6f50b0e11046ff844700f20c44119818c8087068400686f5008e04e402180ad0b0e11046ff830e815b04e4308800d0dea010c3648211008e05d40b98079013a038c1778dff060a222c2208e79084e043c04882570b66231a021c1390342003437a80470246134402182b917be142c286823501fa15f40a280ad0619037611d8252815b05cc31080750b2a01e422f82e905de08740568091160e2cd44638a13029e28f413640ad889e02b406e40fd801a010c5ef823502721bd418a40dd8456079a04dc6f50d0a309c2be81da808704e400686f5008e18441088043044e178c3378dff0301010e07b8211027200340238611008603a406e807901fa08d4089810f0122026c17e40fd82f201e422f86f504fe0266048831504ae069c12c857b0131037609180750b2a032407e80dd02b218fc33488530fea0654174821d022e057c15a82bf118e02420cac6f50619056637a8cc3022e044e15a82bf00a903f637a8447088215f46ff8311046a03f402a40dd80ea03241b7844d0246165426886f50d0a19ec119863f10a61fd43fd8a6f0eae2dc42448331018617040a780dd047203f608b82be81bb37fc138404380ea084400686f50246184422485f102ce1a1411980dd0192196c03c863f0c2211242ca80f70c32186c2688161080e10ac36682390662044c15f8b71115e168c29787b70e8229ac55887630dae14c40218cc7066e03f206ec5f10dea112434282330046059c25280dc82730034023861102b2079403c81390586065209cc13905a2015415a80e305d20bf20f2c00d05a2084430881f882b3011c0f7815903ca07ee46182f11abd07960ac800d0dea011c30881e505de0bfc44541f39abe002a0f2c611001a011c071c45f01c607ca0acc1e508be068400680470c22178c0bc8079027a05646ff827f03e71bd404880df16da09a40bb814e82b301e40bc86f508820c742c38159060e09ac73c8901084e09cc13f8091058e0bf20f2c1ef0342003437a86110422019415e82c71476063c10e8091088e05cc0ac858100f2053425280ad0c4203a403a819f03c907be22f81a1001a1bd430881ef088207ec0f9818b0b0e08440ac830714762a540a68aaf084e10120fdc611001a07bc03881fb019204e41138075000e08e411482d1042108e622086f5184e19ec11a842b00aa0ad41ff852f0d9a36a40744229889a17c40748853092a1fd415a8dcf1bae08746218090844f003422086f50c22195c066867b0bc608420fdc12303a6165404e807483df117c0d0800d024618440e481d30b2a01d40f781f98272178c5e883bb154107be2f186f50cde05cc11b41c9819207bc22681c883df003405a81ef058e375c16282c30422141415941ef816a07e410e8611001a032404881ef0a0e334410881f704062f420f7c091016a07e410e8611001a011c0d080c90dea36240f78325042207dc2f18bd10522080c0d541ef9bfe1bd422382d70b0e05340f781730c4107e60068dcf0a0a04f20f7cdff0dea053451d81ef0cb507de0038075001a084407b814902be03a43fa88528393117c06481a1008e003430880e301220b1c06f8dd7042203dc04281c903e71bd42c3818b060e2ef20e4c6f502460ad41ff852f1756052c561867b0466196a0d0c00d008e18440e481a10421076e6ff831083431bd40ed826703e637fc0d0830a83e701e4220842d019a) (ReplayFast.packedGroup 6 0x334410382010d0618840b9802c80c32ac453584550a5e35e41cc82f909d20182004cab114d6115405d80d70011034e37a85eb010a112465f8cd0819b0a7c2b440bb94d601643b58d78812304942d483f303e2034a042c5eb0956388c011862103ba2fc403dc233001501665588a6b08aa00246bc82f906d6084c03040378d220004411402b87760e02013c0fd006e009c096802a806f009c07e802b0d3e18bc03d81db024600dc042822d0bc6296c02c8a1b0355016601380fd005618bc19284470dda1b242f18e090d0a22ec183818e8057009c014805902f2024403c802b00db09e408a4059804e00a40488059109500ae01580fd1532059452d8b3500da1a6c5998342812303f41638507153e296c08b4059804e00a402c88bf01fa00ac0368165153101b607e82c70392037c17788bb02890166014802701fa1a8c133869f058e016445f828504ae00ac497891d10b2249454c858f01761a6c097831f12590166014826703a203f434f86a31296217449f8939122e25042c7852f168a24dc0e480bb1bfe252403f81ef127900ae28680fd03922c1c06f8dff1426365438280cd0cae365a014c1db024d009e014806d004d00a634f8267012200ac351824b043a05c4291803d022a0b7c09180fb01fa009c16386eb0c5e08b43648bab00b2069c19880290302060a07dc69f0122074c0918065012202d40b88179005604540b082670d46134c22785230496087404787530e92192432387d10042073c25884c109860f1407d80f9000a1c5c0d9818881231a8c34f8267005602443178101128a252c49b893f12721b7c291844f04820b7c64481a519a62522080c0910056009c13d80fd0dd60b1c31786c909a21a7c133897712fa25c422786df168e2efc3208331175625ea048c02b0d461a7c1338091128e25144a58937127e24e436f85230b1e113c0cc409184f625dc4be897912e21b7c29184d3089e1a445a3878b0202191c3b587af034100f60488122805703f43758027058e01b4351802b016a05ec0b8821d029e03f4133844f09a61a7c091800d02c22cd40c981d3039201946ff856101d201fc03a8007007a290a0e4c0fd166a0b1c3758269061a08d4599402b804e03f403682c70dd600ac0a7c62f052e1b22036c0fd058e1bac46688ce805703f401386eb166a099c03681f70996053c13482d9005501b607e8b3500da04bc0e441f7928a0a14494409180ea001c2ca8090804f1a8c093802718f6049a013c95f12a61b7c01341f381f603e400241ef81fa0b1c10b408b8a5e022a01bc0fd006e048a0f5c17305e20c4a0f3cd9511bd07966ff813c83c71bfc2d341db8e6609d20eac52f1a7e1f3436b41d1889e307a0e4c31f0d35070632888fc837f13941f441a5889e29e42698b84833b163c30b819c834320ac3f2882314de134c5118436833b06742d440bb8c8214bc05d837306e222640618d3f01161f141238249108a0e420cfc533082213020cac2c1092d054616d800a829715944e8406180c2293a08bca170c6a02f41ce820504b903f63d5803081c70b9c03440dd800e1dc403a40d782a2368a04dc1c10685026634582950985024605a844f0bf201cc0b087490ea62c5c40287d105c6182402b84df0961023e08a833d0439023605a8b2901d102162fc807309a20ae428380b5089e021403a809100ca02342f580e904422c94065408d8bf20244046808500ea023c5ef86370dd21a1411a8030811f2f7c31b850709a2159c2248441031a023c0644091811a021403a8bdf0c6e08b42f181fd0406026c018408d810a01d45ef86370a0e1ba4046822d0bc62eac0d280fd04fa3432046c6a3043a045416f824b010a01d415c8507016a113c5ef86370dd217e4039806503a61d4c3a588450fd2032c07485eb08920e5c33d80c90c7e29a2042c5c3006200de37480750c8217e4039859502c201e401b80e9011a134415c85070a162f7c16880b5046a113c59480650d46087404281d5092a200c064875304760262046c6e914b6023406b8a170c6a0b2c0ba80dd01221a8c125831501be08cc18e88cd117602ba06bca990d7a024411d821c811b01e4046862f03c5023604680d7033e02d206bc08d01d2019432085f900e616540b086a304ce087407184b908ba116c23b80c9066220cc43c836506da1fa424b8a6b148e147c44986d702f20b8c296408d81d2019432085f900e616543e98c3501920cc40df8220806f01d403c86ad0aaa19042ca844902f202340a5862f142e05940328175063a035c1cd851f094a02d4064844d167a0dcc01b8c890ed21b8c3e187f5109a359c3d685ce806f01e40a58a1702ea0e6c05a816501ae1294064844d08920c7428f862f0c6a296c2ca86a3043a00dc11d8091022e39820a5c14b02f1023603a802302f2112437486410bf201cc2ca816109a20ae42838bdf05a2033405a81eb046a18dc582844f00f601940ca857b0392196c10582230412064c52187e914d6291c3ff874b107e06d430380a3011a0c840d041c980ca02d422786410bf201cc2ca8161080e10ac1da8331089621e461a83170fd229ac52387ff0f5a06d405181a188b2094a0cac0b5089e11242fc807302c20c4416c821b0016108c25280c9032a14bc10e86d7162e09241238843050e086414c419580f20ba402d418d80e6048c0748065016a))) (q (q (ReplayFast.packedGroup 6 0x1a444118821152229ac35986b509a20a942c380b9046608d4182812100aa09a41538051038d02e63418d23061902b653e889d0121025616086f5093e0aac05d828f16062b5423b40838db6208c4148821155a2a445168a6b14fa1acc60784e3130e271406989c680fb22fc03e8127010602540ba869110422ac404b814b13d5025e384814d157602da04ac1270d22208c41488210e122ab45168a6b14fa02dc548812713d226340cc813c810701f409380db0b3e066c348882310422a4453581f701fa0a7c04b809501060a1405689488107208c53781c9104229ac548812715f6304c04185250a523b5405c4083904229ac04186cf09ce15d206dc1270d22208c4148a2d104229ac0b2407d80fa22fa05cc6b301b61ada03ec029024e01f405c8041031e07dc34888230e122a4435b82a504b202843b68873016d02e6093869110462ab453e8709016e07da03ec02900fa049c0fb80e101c60a7c03b813311be02e4348882310522a4451681571bfe048413482330362043415286b7144a139c44989c682af0aa45fb40e1824e1a444118829104228b453580e080c70a7c031413d81a627aa090c563145d01fe539827280c715a40938afb117a1ad42738a2509d60ab4609887300c501f60938121131a264413089390d2220a44108093145a29ac0ab40638b361bf40f7402d8dea00b2017c0290bd601f4031809b0046375c017807f07ea07a2084c20105e20c3a037c5e305822c4c09e806f04e604245684045808a07c2015c0290bc604fc01580290bc616e4759889f03f6080412c8a9304e614742a8820382c628ba100c0290bc616e46eb8b1b069e0c2432b81e90c4101be2f185b9027e1bd404e82db02e601bc196805483ff178c09f80f30e4e07020fec4e31c2107e6136826b093a0bc45ac41f18052037c0c582db05aa1d8209ec6f51626218c22383f90b0e05cc337404580520b0437a80df0b0e05cc3108045027a1e9c1538c32808b37ec02241ef8ed61b420f0c02904ae064c5f38da7109507764c2898711ce263a02cc9ad00b226fa0edc029119a194437a80df01363824661882703c2015403483d30c1d063e26e818e827f0a0c014406f82260b6c037411d8bd618843378bf1023a08cc11a80550016100421d40d98dea05cc16d8236818300a437a802d01b20304169813e82ab00a44c98323131d0096014814302aa17ac18f802303ba00920e7c5eb063e2f3c03f802f06fa07a20a1c5eb063e0e0c57c814280c700a42f5831f00c6095c03f81ad03fa04320e2c4d1117905d60e280aa820700dc49140e381c602be081819a80a301c416a851904e5013e0148051009e05d416280ae83932bc443940b38052037c2f8802301660144162864f0f4e0d2c6ff8379076d02ce01480230be2037c37a8ad1118e059c059835504660edc207891480f700a437a80df119a2b4446383590a0a0fbc23e840500d20f2c2df8dff04aa0c3c186817300f5071601488cd064d007e085801e83671084014410b80521bd40288175057e1e9c0858dfe803f00a4011829f0be2037c37a8ad1118e02cc0b382b506aa08cc00f8405084a196a071c02901be23341558ad1118e0d641f7840501c611f2055c5f102aa008c0558029004617c46eb88c70c9e0d2c1de83b9036616e20cdc029119a2b44463835905d62ee40cd40db855a166c3ec81870ed628da042c02901be01dc10a8b6d11be036c0a28625010a19542da8e7905e601ea0d4c0290582037c10a8b6d00ee237c0d48113063a231c48081b785ce09ca099c0290be22cbc01188df06960dec09982d30b720edc1768dd7036719cc08640538052127c370879300a6231a05bc1a7016d010601488cd118e2b44029835907de237c020814502ef0f4c17985d502ed040e01488cd15a2040a0c8c51f031503d601484ab032102960cb885f01ea357200dc44f09ba34a409a80a5003506ae01480df0dea07ac30885690caa1a020cac4a511060c0c0ca41779bfe09a204fc6f50052127c3708883013e37fc177854316063ab41e385050346398204fc02901be127c37082690f4e014c04f83c702ee22ea05bc4d7016d05960d580e1955a29f45488127053e15a45b788bd01c21ad44f989e913ea0abc156874509d605920d5c9911272055e0ab81aa81c300a45488aad024e0c8c4fd89ed01ae03820d5c29f1325069e1268028834b137435988310ec6130a0a5c14b136506860698199855e138c35b40e195222bec60980e0831f135c4e1413386f6308a060c5e30c4237945a68c7f0182002c1c384291bc616042c4867b02662b420c4c0db116d060e18c85d0807f15140b986f5093e00fc2c287c90cc906060b986f508921514252858882ff26444c48985157215920bdc5e301e618941a281b6810b1894042416b915e166c27086b2812f272404b89d681fb261c07e80971311059637e8d42815b252c0e28940812720845358a790a46135c049405f80be05ac0ff855e804f009c056414f804e1c3a0a2c02705f904c601382fa825f009c17a4033804e00ca096c0270449049e013817e823b009c31e40f7804e03da08bc02712650406013894e81fb009c4cb40fb8c3e04c206bc61f0d6a07c42d440d395221b6c13b858d0e8a1e2408e86fd1aa102ee24f8194810b1bd432a867b0cfa110403d402d895617ac224808501a6) (ReplayFast.packedGroup 6 0x760008179006e005410e80290092000402c807700ea01940bc80b5089e13742aa858d004e03a41108079003a2e5c41e8b2904921ef430e87a10149007600080b511ca03a200ac001005200dc03c804d01921154297817900da000403a80650046032437a858d01b6020c00a80e900962e0431f801d000d0136000802900f2027c02d402980b2000401b806502e2049c26b8523009a1a9c014407d8f8a02da02fc7bb016d00a601480368093012408a4029800205e40b8812700ea01e4000805900ee019410e852309ae163402f82cf0d9e156430f861d108a210c42482a5055e1fb43fb87670fca00d42d887ad036a17240c981bb033e29943a8802880bf000403b8059043a148c26b80650c96193402f861f0c3a00a403e86d31086212454887e5023e299a03ec07700b21bf40c3816d1731017e000805900ee193432580650a46135c2c68c051bce20dc41888430fda1d8c60986d31486026407686388053000402c807700ca187c30e807d1086212454887e515f6017c014407d80b201dc30e861f18261b4c206828d0dfa20ec0b688d0809b000402c8123000e2c3201bc0e50002011c03b800100b2087404980b500fa01d4032858d053e048c039800702f20254064844d009a14e429b80370fea210c3d6889304ca17642968785049206bc61a880306ea28d204ac00100b201dc0328079016a15542c68195058203a41108b57019604e41b487e90fe2291c3ff87a3036a28d45ec80ff0635024e072807d0002016410e8095019201e40328075017605e4074803b053e048c039800701ba297c3fa87fb145a20043d180a3146a075c1d08b3f0f0a211c2ec407d8002011c000805900ea0194093829f0246001c05687f5108635146e040778002058202cc00101ed006e02c81b2800301f436d801b000222fc03b87aa8003006c0008289117e1eac130809100f6035c0fb8895015e024c3484077800200ac048803300ee06f456040bf817e053c0838ad1013903d6019807703cd03b60cb81bb0e95006e03e86db0035004e0158091006a0ba45608189082e0a8c008801280371eac000802b00361a444118aad03c100a607d863a8023004401440e187de00a201cc0390051037e0d380ec81b7037c01440d98c5a00a206bc8c700510356327802881a718ac01440cd8f4e00a2034c069005102f637080288163227c01440ad864600a2055c827005102a67308028812f375c014407780ee00a2048c7990051020e466802880b302f4014403584ae00a2019c259005100ae15b802880371a9c000c8bf0f5600a401a802b0dea037c02180330002178c09f80c1009e015456883bb0cf6062c32b82030c41000601980350056010c04d802300fa212c36d80090d22208c4108a6f1522072402c800103ba0a1413b801b127d01660568044801300a40e7811d00e20bc451787a701aa0d1c1be8d62800300d42e186db03ba1a44411882114de2a440e48199000226fc4d689c500b2002413b816a806700a401a802b008601ec466807d0db61a444118aad152200cc031cbdb03b500ce03e803317f20782021c029013e079403886570716150c0218b67147a07e2015c0350122020c03180ab03fe051401485e3027e00ac568863102b60b141c0864f04b202a454982f1045e189c139406380fa020c01a8091024e026c0fb86911046208407e8097152229ac058841b00c502c601482d9147a09aa056c29f0389020e0148035119a020c44a88c68107049c0414091806a049c0fd85e3010707dc03e80290d22208c425809706460a7c5f340358f5600d403ec117050a0402028c65517b61a0201bcaad145200da026c58d167a0dcc1b880370f861fd442184871b8214ec36b4037955a20043b485a70c0e0924123812a806b22fc01a804d0db601443488821156201f40e88037050a25042978b5080fb00a4028804d0db61a444108823006a01f403d884b01060c8c03089d480a31b6c0118035009a01f405980150d22208c4148821155a2a445168a6b14fa040c1428949128e068449c40158052037c255801519a2141416187a71cc209646ff81a308ea1f74034401580521bd46c480f5002a226c1408dd71ce2096201bc6db0d22208c4108a6f1562072401b89c7137e15944d64035917e00a4026807d01be042c36d80350d22208c4108aad152229ac048807f00a22b444638e79056a18fc5ff818a80a300a406f86f5009606ac028409180f6212c03d8a7d08be155414f803316de22f404886b4806b01f402680b3017601fc01a884a80ff00a408586f5046608d405c811300aa08dc06c830700160a9c03f4035834e1b6c05d869110462ab453e882114d62a4453786f50aaa06ac0f586b30d6a134409282a5015a0c3423084ef05b20bbc6ff86d1017200d45b781551d42035c3b48135050a092405840bb80520aac25580f508ee11e41a98e7081730b540a840838db605fc3488823105220845568a91145a29ac53e81a080a31b6c4118821152229ac35a82a50171013645f802900fa1bd406f809f0db60144042802700961a440418611006606ac33d82330ca60482013c0290046027c25281810606354c05d802707fe375c098804d04bd02ee01484a503020c0c0118d530dea0a3c58188bb1bfe054c3d3834711bd0146014809f035203340ca804b0582042c06f86f50db6)) (q (ReplayFast.packedGroup 6 0x460a18002801f01640008005016a001c26e8003039e088441e400b80b200040018005016a001c26e844f0c2201cc32881cf0442002c36c81270086036c064867b198614bc5b881c30f6e0d94558876316ce178469f84c101860efc56085d4801701640008005000601cc0e7822100ca184c05a800709ba170c00580c916e201843db400b8002016403b8005000601cc0e7822101d205e4032861d0c3e184c05a800709ba113c2e1804303ca1a9c0b88407043a288c29187b70f7a29bc3dd80810e2229ac3b187a10fc203ec37e87a510161b54260855d0e9e01741e4816f06420732003c001006200040238001000a000c00386f50216010c06d80c9013601fc01181eb00a200240c684d10089001e02c8001000a001c110812702e2019405a80c502bd001e0028025000500160008031000600142f1801b112a025c0194005800200c40008007000a01e437a800b00b600ac00182e9006a026c18682350359002e0038003005a00140218089093e00fc035800b017a003c01c81df0021003e1c4815d0935001e03b8059000200140038115024e05c403286a7024601cc0e980e50a4630141678de7106e20c4323864910861fb43b182e50da618e408d8753037605e40cb8da6800f0004002803100560ba4560803501ca105c009817c800b0004018800102f201e403680050006010c041809b015601a400380630289001e06d80030556001c1778dff0172195c1c382ed085d001e001804304d603340338c7902c606da002c001006200040bc807900da000402c807702f2049c0b8821d00f2000c2e180050192026c12880ab005e028407480070bf20a7c26b8061016e1f7c3e284f30ab9001e000805900ee019401d812303a602b40ac873d0f3a210c0738abf05b20a34135883701861fb4077819d02da1bf2002c00301060794038865707162d9c0558e6b00d200140a28bdb05e60f641a6860f082e02a2002c2a902ae0bb42388272800700040188001002a01d400b8123001e03240e580590002005400780c90a5e005c0398007059e05c403a81230b2a00140bc8019016a1374227859f072a02cc08a81b900f234b43e187c714de1d9c2ce8453145a119401081830005003e0008059002a005c039800700ea048c2ca800502f2006405a84dd089e003c00e811514f62edc12187f514de2a4440086bb0c12181c0f683c1078a0444694401d8056024407a4019800200c402c8001000a005403a8017024601cc00382cf02e20524029813701d1005e353800f800200c402c8001002e087400a800500ea007c064852f001e048c0398007007a0b3c12581710166072a007c001002a007c064852f000a05e400b80b5089e087403a862500321bd400e802701d2043c1b787c5001e21140d881b90dae2f0c08a4027800a18942f882d3143e034c04b80d500a9007602c80010a5e1374227863f0c9619340b380e9021e0dbc3e187c703861d9c5168333198e06140f94019824e007400c401f8002016403b8015002e02d4227821d000a01d400f812300e6001c2ca82cf02e20214125824f011e1d4c4188535100607f402b401f800200140bc8015002e087400f80270002016403b85f9016a13742cf8171024e148c167801d0d9e04b40fa80e910920abc3ec87e50a9d007e000800502f2005400b801f004f0214024401f80ee016400080750c9a192c002862502f2005400b80b509ba113c10e8171024e148c05b87bb0ee634a423280a10662036420780e1003e04540dc88751706121413c82870281007e01988df02ee025a00ec00100b201dc0b880b509ba17c4207833100be20f200bc00100620164000801f002a001403a8017003a03240918073059e05c40a481ca803f00040038031003b000400286251772005403a8017003a049c00c401d800205e403d80488033000402c8077019214bc22a80e902e201f45984017800200540028041008d005607280010062000400c80c900ea05e414f8123000e165400a80b5089a005c093801d022a092c53d4017800200640648015016a113403a829f024616540038073043a005c0b8801d022a092c16f8c52803b000400c80c9016a113400280750216007c06d80d701d20ad40c88b808033000401880e5000200140bc8019024e00540d48048803303940008015000a05e403a821d053e048c0398007002e05c40d48b770229005e000807700b2165405a84e719ea15dc41c8831100a29ac3048a0903b20a4c19b8703122100560008079000a038c000805a800b0004018800100ea00dc0028179002a02d400b80c90a5e1a9c0918079003204545db88971a59006601580910066087c560401780b2000401b8015016a113c26e807500ca00a400280170d4e01cc00c40178002016403b80b5089e01d40328179051216342248181094a008c353812300e6001c0138115176e29ec3fa8243155a200410785170c120cc419c83b5002e0dfc3af810500150066000808c800b000401b821d002a05e400e805900020324297807500ca02d422784dd0b1a01e4194804b167a0dcc02680050e92022c51681b5003101361708e5b0f59012e000805900ee01d4064852f00ca1374194844f0b1a192c3268005035e1d2c04587fd0fa21fa40638341198e083c195400580b2000429784dd0492091c00c80051a7e03e43e18767198d) (q (ReplayFast.packedGroup 4 0x2740b981088017002400180070bc604fc0028af900860e5c58980b1001600340a2802b00d602fa006c009000e000c353817a8017001400180070bc600241cb80b1008604fc089829f00dd0026000807700b2001405a817109ce000c00385e3024e00240648251089a04a406f8db90f861f843dd84e905f21cb46b481bf041a1032004c00100b2049c00280b502e2139c00180070bc60024227812f0a46002c42d8cf5034a379c050883701e21f843dd855d107a05a41988bab081e2b440a282bb0275002e0008003000e178c09f800d01e60fdc0e040098002016400180070bc611fc00280b509ce05e405380e5053e07ec10e812300e6045416f8cf50aee20dc418863f0c8e19243b98a6b01d623f417280b1036218e40438b830e6e09e40684007800205e40248001006201640008077000a002c05a800709ba0024074800f106e1aec3e882210022098422780650006049c02180c90a5e05e40e184c3098220f41b381190f6e1ef45588a270f4234fc65885af028e078c38b873507c62f6406740098022000c2f5831f024e008c004401180b200040058005016a001c26e86b3106e003c00880e8801f00043dd800f02461fb40058065000a032c05a401180b2000400280b509ba1acc4188a6b106e1f140018011019230440ea83651145) (ReplayFast.packedGroup 0 0x40188001008e002c00486f50006001c2f180050182036c058804f15a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h63 h76 h84 h120 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1950 70),Z2706⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3925,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u28 Z1390 28),Z2181,(R u120 Z2909 120)⟩,⟨⟨Z607,Z4000,Z607,Z607⟩,Z1616,Z2361,Z3321⟩,⟨⟨(R u1 Z798 1),Z4075,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1778,Z2482,Z3602⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R Z2776 u56 56)⟩,⟨⟨Z421,Z3947,Z421,Z421⟩,(R Z1453 u61 61),Z2251,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u6 Z650 6),(R Z4020 u76 76),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u1 Z1653 1),Z2383,Z3384⟩,⟨⟨Z863,(R Z4094 u32 32),Z863,Z863⟩,(R (R Z1824 u44 44) u52 52),Z2547,Z3656⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3881,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1229 57),(R u120 Z2045 120),(R u63 Z2817 63)⟩,⟨⟨(R Z469 u76 76),Z3963,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1513,(R Z2297 u61 61),(R u125 Z3193 125)⟩,⟨⟨(R u7 Z691 7),(R Z4038 u84 84),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1710,Z2412,Z3441⟩,⟨⟨Z939,Z4114,Z939,Z939⟩,Z1860,(R Z2593 u122 122),Z3716⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3907,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,Z2122,(R u120 Z2888 120)⟩,⟨⟨(R Z524 u76 76),Z3984,(R Z524 u76 76),(R Z524 u76 76)⟩,(R u63 Z1549 63),Z2337,Z3276⟩,⟨⟨(R u71 Z729 71),Z4056,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1744,(R Z2460 u44 44),Z3524⟩,⟨⟨(R Z1051 u69 69),Z4134,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1905,(R (R Z2646 u113 113) u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,(R u7 Z1962 7),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3929,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1428,(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z613,Z4004,Z613,Z613⟩,Z1628,Z2368,Z3333⟩,⟨⟨Z814,Z4080,Z814,Z814⟩,Z1786,Z2486,Z3611⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3862,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R u71 Z2002 71),(R u120 Z2782 120)⟩,⟨⟨Z431,Z3951,Z431,Z431⟩,Z1487,Z2257,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z661 70),(R Z4024 u76 76),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u65 Z1670 65),(R u63 Z2390 63),Z3390⟩,⟨⟨Z889,(R Z4099 u32 32),Z889,Z889⟩,Z1828,(R (R Z2563 u52 52) u58 58),Z3665⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3885,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1235 57),(R u120 Z2054 120),(R u63 Z2821 63)⟩,⟨⟨Z484,Z3968,Z484,Z484⟩,Z1522,(R Z2302 u61 61),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z700 7),(R Z4042 u84 84),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1721,Z2421,Z3458⟩,⟨⟨(R Z948 u84 84),Z4118,(R Z948 u84 84),(R Z948 u84 84)⟩,(R Z1875 u5 5),(R (R Z2615 u52 52) u59 59),Z3722⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3911,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R Z2141 u44 44) u58 58),(R u120 Z2892 120)⟩,⟨⟨(R u28 Z533 28),Z3988,(R u28 Z533 28),(R u28 Z533 28)⟩,Z1561,Z2342,(R u120 Z3304 120)⟩,⟨⟨Z739,Z4061,Z739,Z739⟩,Z1749,Z2464,Z3560⟩,⟨⟨(R Z1056 u69 69),Z4140,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1918 6),(R u120 Z2678 120),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z2753⟩,⟨⟨(R u1 Z382 1),Z3935,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1434,Z2203,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z628 u69 69),Z4010,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1637,Z2374,Z3341⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4084,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1796,(R u57 Z2496 57),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u120 Z1193 120),Z2011,(R u120 Z2791 120)⟩,⟨⟨Z442,Z3955,Z442,Z442⟩,Z1499,Z2266,Z3178⟩,⟨⟨(R u70 Z673 70),(R Z4029 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1693,Z2395,Z3417⟩,⟨⟨Z898,Z4104,Z898,Z898⟩,Z1839,Z2579,Z3690⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3895,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1275,(R u57 Z2072 57),(R u120 Z2833 120)⟩,⟨⟨Z496,Z3974,Z496,Z496⟩,Z1529,Z2329,(R u63 (R (R Z3233 u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z706 7),Z4048,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1727,(R Z2433 u127 127),Z3472⟩,⟨⟨Z1004,Z4124,Z1004,Z1004⟩,Z1883,(R Z2620 u59 59),Z3737⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3916,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1374 u89 89) u123 123),Z2156,(R u120 Z2900 120)⟩,⟨⟨Z580,Z3992,Z580,Z580⟩,Z1566,Z2348,(R u120 Z3308 120)⟩,⟨⟨Z768,Z4066,Z768,Z768⟩,Z1760,Z2468,Z3570⟩,⟨⟨(R u6 Z1074 6),Z4145,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1924 6),(R u120 Z2685 120),Z3782⟩⟩⟩,⟨⟨⟨⟨Z35,Z3839,Z35,Z35⟩,(R u71 Z1142 71),(R u7 Z1977 7),Z2761⟩,⟨⟨(R u65 Z396 65),(R Z3943 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1445,(R (R Z2219 u105 105) u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),(R Z4016 u76 76),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u1 Z1644 1),Z2379,Z3376⟩,⟨⟨Z854,(R Z4090 u32 32),Z854,Z854⟩,Z1812,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1220 57),(R Z2035 u56 56),Z2796⟩,⟨⟨Z454,Z3959,Z454,Z454⟩,Z1509,(R Z2274 u76 76),(R Z3182 u61 61)⟩,⟨⟨(R u70 Z679 70),(R Z4034 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1701,(R u63 Z2401 63),Z3427⟩,⟨⟨Z907,Z4108,Z907,Z907⟩,Z1849,(R (R Z2588 u113 113) u122 122),Z3708⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3903 u76 76),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u57 Z2080 57),(R u120 Z2839 120)⟩,⟨⟨Z516,(R Z3980 u76 76),Z516,Z516⟩,Z1534,Z2333,Z3264⟩,⟨⟨(R u71 Z720 71),Z4052,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1736,Z2443,Z3486⟩,⟨⟨Z1022,Z4129,Z1022,Z1022⟩,Z1890,Z2639,Z3754⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3920,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1383 28),(R (R Z2166 u105 105) u122 122),(R u120 Z2904 120)⟩,⟨⟨Z596,Z3996,Z596,Z596⟩,(R Z1583 u127 127),Z2357,Z3317⟩,⟨⟨(R Z787 u76 76),Z4070,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1773,Z2473,Z3589⟩,⟨⟨(R u70 Z1089 70),Z4151,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1941 70),Z2700,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3805,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1951 70),Z2710⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3926,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 Z1391 28),Z2183,(R u120 Z2910 120)⟩,⟨⟨Z609,Z4001,Z609,Z609⟩,Z1617,Z2362,Z3327⟩,⟨⟨(R u1 Z804 1),(R Z4077 u32 32),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1780,Z2483,Z3603⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R u71 Z1994 71),(R Z2779 u56 56)⟩,⟨⟨Z424,Z3948,Z424,Z424⟩,(R Z1475 u89 89),Z2252,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u6 Z651 6),(R Z4021 u76 76),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1655 1),(R u63 Z2385 63),Z3385⟩,⟨⟨Z876,(R Z4095 u32 32),Z876,Z876⟩,(R (R Z1825 u44 44) u52 52),Z2548,Z3658⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3882,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1231 57),Z2048,Z2818⟩,⟨⟨Z474,Z3965,Z474,Z474⟩,Z1518,(R Z2299 u61 61),(R u125 Z3194 125)⟩,⟨⟨(R u7 Z694 7),(R Z4039 u84 84),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1715,Z2413,Z3443⟩,⟨⟨Z942,Z4115,Z942,Z942⟩,Z1866,Z2594,Z3718⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3908,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1334,Z2126,(R u120 Z2889 120)⟩,⟨⟨(R Z525 u76 76),Z3985,(R Z525 u76 76),(R Z525 u76 76)⟩,(R u63 Z1550 63),Z2339,(R (R Z3290 u32 32) u56 56)⟩,⟨⟨(R u71 Z730 71),Z4057,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1745,(R Z2461 u44 44),Z3531⟩,⟨⟨(R Z1053 u69 69),Z4135,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1909 6),(R u120 Z2674 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1110,(R u7 Z1965 7),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3930,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1430,(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4005,Z618,Z618⟩,(R Z1634 u92 92),Z2369,Z3335⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1789,Z2487,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,(R u71 Z2003 71),(R u120 Z2783 120)⟩,⟨⟨Z434,Z3952,Z434,Z434⟩,Z1488,Z2260,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u70 Z664 70),(R Z4025 u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u65 Z1673 65),(R u63 Z2392 63),Z3410⟩,⟨⟨(R Z892 u84 84),(R Z4100 u32 32),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1833,(R (R Z2565 u52 52) u58 58),Z3666⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3886,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1237,Z2059,(R u63 Z2823 63)⟩,⟨⟨Z490,Z3969,Z490,Z490⟩,Z1523,(R u125 Z2305 125),(R u63 Z3219 63)⟩,⟨⟨(R u7 Z701 7),(R Z4043 u84 84),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1722,(R Z2429 u127 127),Z3467⟩,⟨⟨(R Z949 u84 84),Z4120,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1879,(R (R Z2616 u52 52) u59 59),Z3724⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3912,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z2142 u58 58),(R u120 Z2896 120)⟩,⟨⟨(R u28 Z535 28),(R Z3989 u32 32),(R u28 Z535 28),(R u28 Z535 28)⟩,Z1562,Z2343,(R u120 Z3305 120)⟩,⟨⟨Z746,Z4063,Z746,Z746⟩,Z1751,Z2465,Z3563⟩,⟨⟨Z1057,Z4141,Z1057,Z1057⟩,(R u6 Z1920 6),(R u120 Z2679 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u7 Z1973 7),Z2758⟩,⟨⟨(R u1 Z383 1),Z3936,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1439,Z2205,Z3095⟩,⟨⟨Z633,Z4011,Z633,Z633⟩,(R Z1638 u92 92),Z2376,Z3372⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,Z1798,(R u57 Z2497 57),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u120 Z1198 120),Z2016,(R u120 Z2792 120)⟩,⟨⟨Z443,Z3956,Z443,Z443⟩,Z1500,(R Z2271 u76 76),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u70 Z674 70),(R Z4030 u76 76),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1695,(R u63 Z2396 63),Z3422⟩,⟨⟨Z900,Z4105,Z900,Z900⟩,Z1842,Z2580,Z3691⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3896,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1294 u58 58),(R u57 Z2074 57),(R u120 Z2835 120)⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,Z1530,Z2330,(R u63 (R (R Z3234 u59 59) u61 61) 63)⟩,⟨⟨Z709,Z4049,Z709,Z709⟩,Z1730,(R Z2434 u127 127),Z3479⟩,⟨⟨Z1009,Z4125,Z1009,Z1009⟩,Z1884,Z2626,Z3739⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3917,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 Z1377 28),Z2158,(R u120 Z2901 120)⟩,⟨⟨Z586,Z3993,Z586,Z586⟩,Z1571,Z2351,Z3309⟩,⟨⟨Z775,Z4067,Z775,Z775⟩,Z1763,Z2470,Z3575⟩,⟨⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1925 6),Z2687,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3840,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2762⟩,⟨⟨(R u65 Z399 65),(R Z3944 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1450 u61 61),(R (R Z2220 u105 105) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u6 Z642 6),(R Z4017 u76 76),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u1 Z1647 1),Z2380,Z3378⟩,⟨⟨Z856,(R Z4091 u32 32),Z856,Z856⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2505 57),Z3652⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,(R u57 Z1223 57),Z2038,Z2797⟩,⟨⟨Z457,Z3960,Z457,Z457⟩,Z1510,(R Z2275 u76 76),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z682,(R (R Z4035 u32 32) u84 84),Z682,Z682⟩,Z1704,Z2404,Z3432⟩,⟨⟨Z923,Z4110,Z923,Z923⟩,Z1850,(R (R Z2589 u113 113) u122 122),Z3710⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3904 u76 76),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u57 Z2081 57),(R Z2858 u127 127)⟩,⟨⟨Z519,(R Z3981 u84 84),Z519,Z519⟩,Z1545,Z2334,(R u63 Z3265 63)⟩,⟨⟨(R u71 Z721 71),Z4053,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1741,(R Z2456 u44 44),Z3501⟩,⟨⟨(R Z1025 u5 5),Z4130,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1892,(R (R Z2641 u113 113) u123 123),Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3921,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u28 Z1384 28),(R (R Z2167 u105 105) u122 122),(R u120 Z2906 120)⟩,⟨⟨Z599,Z3997,Z599,Z599⟩,(R Z1584 u127 127),Z2358,Z3318⟩,⟨⟨(R Z791 u76 76),Z4071,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1774,Z2474,Z3591⟩,⟨⟨(R u70 Z1091 70),Z4153,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1944 70),Z2701,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1102 70),Z4165,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1952,Z2712⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3927,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u28 Z1395 28),(R (R Z2191 u44 44) u59 59),(R u120 Z2911 120)⟩,⟨⟨Z610,Z4002,Z610,Z610⟩,Z1621,Z2366,Z3328⟩,⟨⟨(R u1 Z806 1),Z4078,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1783,Z2484,Z3606⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),(R u71 Z1997 71),(R u120 Z2780 120)⟩,⟨⟨Z425,Z3949,Z425,Z425⟩,Z1481,Z2254,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u6 Z653 6),(R Z4022 u76 76),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1656 1),(R u63 Z2388 63),Z3386⟩,⟨⟨Z878,(R Z4096 u32 32),Z878,Z878⟩,Z1826,Z2560,Z3661⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3883,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1232 57),(R u120 Z2049 120),Z2819⟩,⟨⟨Z478,Z3966,Z478,Z478⟩,Z1519,(R Z2300 u61 61),Z3198⟩,⟨⟨(R u7 Z695 7),(R Z4040 u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1716,Z2415,Z3445⟩,⟨⟨(R Z945 u84 84),Z4116,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1869,Z2606,Z3719⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3909,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1348 u59 59),(R (R Z2138 u44 44) u58 58),(R u120 Z2890 120)⟩,⟨⟨Z528,Z3986,Z528,Z528⟩,(R u63 Z1553 63),Z2340,(R u120 Z3301 120)⟩,⟨⟨(R u71 Z732 71),Z4058,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1746,Z2462,Z3534⟩,⟨⟨(R Z1054 u69 69),Z4137,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1912 6),Z2675,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1124 7),(R u7 Z1967 7),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3933,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1431,(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z619,Z4006,Z619,Z619⟩,(R Z1635 u92 92),Z2371,Z3337⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1794,(R u57 Z2490 57),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,(R u71 Z2004 71),Z2786⟩,⟨⟨Z437,(R Z3953 u32 32),Z437,Z437⟩,Z1490,Z2261,Z3158⟩,⟨⟨(R u70 Z667 70),(R Z4026 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1679 65),Z2393,Z3413⟩,⟨⟨(R Z894 u84 84),Z4102,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1836,(R Z2566 u58 58),Z3670⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3887,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1269,(R u57 Z2067 57),(R u63 Z2824 63)⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,Z1525,(R u125 Z2318 125),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z703 7),(R Z4045 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1724,(R Z2431 u127 127),Z3469⟩,⟨⟨(R u28 Z959 28),Z4121,(R u28 Z959 28),(R u28 Z959 28)⟩,Z1880,(R (R Z2618 u52 52) u59 59),Z3733⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3913 u32 32),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R Z2143 u44 44) u58 58),(R u120 Z2897 120)⟩,⟨⟨(R u28 Z539 28),(R Z3990 u32 32),(R u28 Z539 28),(R u28 Z539 28)⟩,Z1563,Z2345,Z3306⟩,⟨⟨Z752,(R Z4064 u32 32),Z752,Z752⟩,Z1752,Z2466,Z3564⟩,⟨⟨(R u6 Z1065 6),Z4142,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1921 6),Z2681,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1132,(R u7 Z1974 7),Z2759⟩,⟨⟨(R u1 Z385 1),Z3940,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1440,Z2214,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z635 6),Z4012,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1639 u92 92),Z2377,Z3373⟩,⟨⟨Z847,Z4087,Z847,Z847⟩,Z1799,(R u57 Z2499 57),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u120 Z1204 120),Z2022,(R u120 Z2793 120)⟩,⟨⟨Z446,Z3957,Z446,Z446⟩,(R Z1502 u32 32),(R Z2272 u76 76),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u70 Z676 70),(R Z4032 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1696,(R u63 Z2398 63),Z3424⟩,⟨⟨Z902,Z4106,Z902,Z902⟩,Z1847,Z2583,Z3696⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3900,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1312,(R u57 Z2076 57),(R u120 Z2836 120)⟩,⟨⟨Z512,Z3976,Z512,Z512⟩,Z1531,Z2331,(R u63 (R Z3236 u59 59) 63)⟩,⟨⟨(R u71 Z714 71),(R Z4050 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1731,Z2435,Z3481⟩,⟨⟨Z1013,Z4126,Z1013,Z1013⟩,Z1886,Z2627,Z3746⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3918,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u28 Z1378 28),Z2161,(R u120 Z2902 120)⟩,⟨⟨Z590,Z3994,Z590,Z590⟩,Z1572,Z2353,(R u120 Z3310 120)⟩,⟨⟨Z781,Z4068,Z781,Z781⟩,Z1768,Z2471,Z3579⟩,⟨⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1935 70),(R u120 Z2690 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3841,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z2770⟩,⟨⟨(R u65 Z405 65),(R Z3945 u84 84),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1451 u61 61),(R (R Z2222 u105 105) u123 123),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u6 Z644 6),(R Z4018 u76 76),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u1 Z1649 1),Z2381,Z3380⟩,⟨⟨Z858,(R Z4092 u32 32),Z858,Z858⟩,(R Z1822 u52 52),(R u57 Z2506 57),Z3653⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3879,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u57 Z1225 57),(R u120 Z2040 120),Z2804⟩,⟨⟨Z466,Z3961,Z466,Z466⟩,Z1511,Z2276,(R u125 Z3186 125)⟩,⟨⟨Z686,(R Z4036 u84 84),Z686,Z686⟩,Z1705,Z2409,Z3433⟩,⟨⟨Z935,Z4111,Z935,Z935⟩,Z1851,(R (R Z2591 u113 113) u122 122),Z3712⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3905 u84 84),(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2083 57),(R u120 Z2886 120)⟩,⟨⟨(R Z521 u76 76),(R Z3982 u84 84),(R Z521 u76 76),(R Z521 u76 76)⟩,Z1546,Z2335,(R u63 Z3267 63)⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1742,(R Z2458 u44 44),Z3517⟩,⟨⟨(R Z1027 u5 5),Z4132,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123),Z3757⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3922,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 Z1385 28),(R (R Z2168 u105 105) u122 122),(R u120 Z2907 120)⟩,⟨⟨(R Z601 u5 5),Z3998,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1586 u127 127),Z2359,Z3319⟩,⟨⟨Z792,Z4072,Z792,Z792⟩,Z1775,Z2476,Z3593⟩,⟨⟨(R u70 Z1095 70),Z4155,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1947 70),Z2703,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1103 70),Z1958,(R Z2721 u61 61)⟩,⟨⟨Z368,Z3928,Z368,Z368⟩,(R (R u28 Z1400 28) u32 32),(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z612,Z4003,Z612,Z612⟩,Z1627,Z2367,Z3331⟩,⟨⟨(R u1 Z809 1),Z4079,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1784,Z2485,Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),(R u71 Z2000 71),(R u120 Z2781 120)⟩,⟨⟨Z428,Z3950,Z428,Z428⟩,Z1486,Z2255,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z656,(R Z4023 u76 76),Z656,Z656⟩,(R u1 Z1659 1),Z2389,Z3388⟩,⟨⟨Z880,(R Z4097 u32 32),Z880,Z880⟩,Z1827,(R (R Z2562 u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3884,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1234 57),(R u120 Z2051 120),(R u63 Z2820 63)⟩,⟨⟨Z481,Z3967,Z481,Z481⟩,Z1520,(R Z2301 u61 61),Z3204⟩,⟨⟨(R u7 Z697 7),(R Z4041 u84 84),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1720,Z2419,Z3446⟩,⟨⟨(R Z947 u84 84),Z4117,(R Z947 u84 84),(R Z947 u84 84)⟩,(R Z1874 u5 5),Z2607,Z3721⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3910,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1365,(R (R Z2140 u44 44) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u28 Z530 28),Z3987,(R u28 Z530 28),(R u28 Z530 28)⟩,(R Z1555 u32 32),Z2341,Z3303⟩,⟨⟨Z735,Z4060,Z735,Z735⟩,Z1748,Z2463,Z3540⟩,⟨⟨(R Z1055 u69 69),Z4138,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1915 6),Z2676,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1126 7),(R u7 Z1968 7),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z379 1),Z3934,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1433,Z2201,Z3052⟩,⟨⟨(R Z627 u69 69),Z4009,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1636 u92 92),Z2372,Z3339⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1795,(R u57 Z2493 57),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1164,Z2005,(R u120 Z2790 120)⟩,⟨⟨Z440,(R Z3954 u32 32),Z440,Z440⟩,Z1491,Z2263,Z3172⟩,⟨⟨(R u70 Z670 70),(R Z4027 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2394 63),Z3415⟩,⟨⟨(R Z897 u84 84),Z4103,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1837,(R (R Z2567 u52 52) u58 58),Z3689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3888,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1274,(R u57 Z2070 57),(R Z2829 u56 56)⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,Z1526,(R Z2324 u105 105),(R u63 (R (R Z3232 u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z704 7),(R Z4046 u84 84),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1725,(R Z2432 u127 127),Z3470⟩,⟨⟨(R u28 Z965 28),Z4123,(R u28 Z965 28),(R u28 Z965 28)⟩,Z1881,(R (R Z2619 u52 52) u59 59),Z3735⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3915,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1373 u92 92) u123 123),Z2154,(R u120 Z2898 120)⟩,⟨⟨(R Z549 u44 44),Z3991,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1565,Z2346,(R u120 Z3307 120)⟩,⟨⟨(R Z760 u32 32),Z4065,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1754,Z2467,Z3566⟩,⟨⟨(R u6 Z1067 6),Z4144,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1923 6),(R u120 Z2684 120),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3837,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1139 71),(R u7 Z1976 7),Z2760⟩,⟨⟨Z391,Z3942,Z391,Z391⟩,Z1442,(R (R Z2217 u105 105) u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),(R (R Z4015 u76 76) u84 84),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1640,Z2378,Z3375⟩,⟨⟨Z849,Z4088,Z849,Z849⟩,Z1800,(R u57 Z2502 57),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1210 u84 84),(R Z2034 u56 56),(R u120 Z2794 120)⟩,⟨⟨Z453,Z3958,Z453,Z453⟩,Z1508,(R Z2273 u76 76),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u70 Z677 70),(R Z4033 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1698,(R u63 Z2399 63),Z3425⟩,⟨⟨Z905,Z4107,Z905,Z905⟩,Z1848,Z2586,Z3707⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 Z2078 57),(R u120 Z2838 120)⟩,⟨⟨Z513,(R Z3979 u76 76),Z513,Z513⟩,Z1532,Z2332,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u71 Z717 71),Z4051,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1733,Z2438,Z3483⟩,⟨⟨Z1019,Z4127,Z1019,Z1019⟩,Z1889,Z2630,Z3749⟩⟩,⟨⟨⟨Z315,Z3919,Z315,Z315⟩,(R u28 Z1379 28),(R (R Z2164 u105 105) u122 122),(R u120 Z2903 120)⟩,⟨⟨Z592,Z3995,Z592,Z592⟩,(R Z1582 u127 127),Z2356,(R Z3313 u127 127)⟩,⟨⟨(R Z786 u76 76),Z4069,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1769,Z2472,Z3581⟩,⟨⟨Z1079,Z4150,Z1079,Z1079⟩,(R u70 Z1938 70),(R Z2697 u84 84),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z2771⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3946 u84 84),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1452 u61 61),Z2250,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u6 Z647 6),(R (R Z4019 u32 32) u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u1 Z1650 1),Z2382,Z3382⟩,⟨⟨Z860,(R Z4093 u32 32),Z860,Z860⟩,(R (R Z1823 u44 44) u52 52),Z2541,Z3654⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3880,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1226 57),(R u120 Z2043 120),Z2806⟩,⟨⟨(R Z468 u76 76),Z3962,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1512,Z2294,(R u125 Z3192 125)⟩,⟨⟨(R u7 Z688 7),(R Z4037 u84 84),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1707,Z2410,Z3434⟩,⟨⟨Z937,Z4113,Z937,Z937⟩,Z1852,(R (R Z2592 u113 113) u122 122),Z3713⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3906 u84 84),(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1321 u92 92) u122 122),Z2117,(R u120 Z2887 120)⟩,⟨⟨(R Z522 u76 76),Z3983,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u63 Z1547 63),Z2336,(R u63 Z3270 63)⟩,⟨⟨(R u71 Z726 71),Z4055,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1743,Z2459,Z3521⟩,⟨⟨Z1041,Z4133,Z1041,Z1041⟩,(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123),Z3758⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3923,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1389 28),Z2170,(R u120 Z2908 120)⟩,⟨⟨(R Z602 u5 5),Z3999,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1615,Z2360,Z3320⟩,⟨⟨(R u1 Z795 1),Z4074,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1777,Z2479,Z3595⟩,⟨⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1949 70),Z2704,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
