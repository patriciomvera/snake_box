import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2438192 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3440987) (lf 17314627618) (lf 17314627618)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 1946378261) (lf 119858042454056) (lf 1946378261) (lf 1946378261)) (lf 68723570810909) (lf 136354476007636) (lf 9445818464106941382832)) (node (node (lf 56627600613411) (lf 138553498501216) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 6510338139) (lf 140203773386943)) (node (lf 12684992683) (lf 1663051) (lf 131407277777123) (lf 3227943))) (node (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (lf 135252279705766) (lf 132506252353743) (lf 61030076833839)) (node (node (lf 12684861589) (lf 128654940913716) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 122610245066955) (lf 17114783975)) (node (node (lf 1384489) (lf 139653681234026) (lf 1384489) (lf 1384489)) (lf 1459208065542299714) (lf 140202699612319) (lf 141304224751857)) (node (lf 4228243495) (lf 129207314800843) (lf 132506789404841) (lf 3506485))) (node (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 136901614280873) (lf 14698586323) (lf 131407411994831)) (node (node (lf 15100813469) (lf 116561655005256) (lf 15100813469) (lf 15100813469)) (lf 12819325103) (lf 51133398294557) (lf 1153058410315186392)) (node (lf 8560118009301034123400) (lf 6912794691) (lf 141302345490593) (lf 3260675)) (node (lf 62125695672361) (lf 14027432139) (lf 59930565173291) (lf 3227973))) (node (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 105015911276715) (lf 121510330671253) (lf 1657386792662171696)) (node (node (lf 15235113123) (lf 136353669906516) (lf 15235113123) (lf 15235113123)) (lf 12685090977) (lf 123709890977949) (lf 140754468831420)) (node (lf 837765199746654370) (lf 1477224663142137864) (lf 6913024035) (lf 3211535)) (node (lf 3557187619) (lf 6375989323) (lf 1941613) (lf 3457359)))) (node (node (node (node (lf 13020446866) (lf 3342685) (lf 13020446866) (lf 13020446866)) (lf 103916265447573) (lf 62128917192783) (lf 1135037413930401964)) (node (node (lf 4093911069) (lf 128654135607336) (lf 4093911069) (lf 4093911069)) (lf 12685107357) (lf 52233044189211) (lf 679987)) (node (node (lf 1324114368627269666) (lf 1966192) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13356277955) (lf 8523620447) (lf 1153061708313116862)) (node (lf 15906250925) (lf 50033081278531) (lf 135805324288167) (lf 3457321))) (node (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (lf 3825639465) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 10805829787) (lf 139650057355316) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 999920078253867210) (lf 3080313)) (node (node (lf 10920724719606218145800) (lf 138555109113976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 117111478853827) (lf 1144037465621381278) (lf 17249050865)) (node (lf 11879702695) (lf 1679437) (lf 136905372803273) (lf 3440955))) (node (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 34638710399019) (lf 14698569875) (lf 140203773452495)) (node (node (lf 6644080675) (lf 126457259802696) (lf 6644080675) (lf 6644080675)) (lf 140200551866527) (lf 68725987057749) (lf 1153058409375531192)) (node (lf 58827831877675) (lf 127007083520195) (lf 123709890896033) (lf 3449251)) (node (lf 11879702701) (lf 14027432133) (lf 13355938164705535279146) (lf 3227975))) (node (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844221098) (lf 972894631594852500) (lf 132507192074449)) (node (node (lf 29140078370853) (lf 1785946) (lf 29140078370853) (lf 29140078370853)) (lf 17248493745) (lf 139103053766861) (lf 1153060608667254972)) (node (lf 1417261) (lf 128107668906183) (lf 15772475619) (lf 3326223)) (node (lf 12148170915) (lf 7449862223) (lf 68726792478797) (lf 3375445)))) (node (node (node (node (lf 368669) (lf 3440993) (lf 368669) (lf 368669)) (lf 846777897163571348) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 6241624093) (lf 139649252048936) (lf 6241624093) (lf 6241624093)) (lf 139100906021045) (lf 12765570287955625000986) (lf 2023603)) (node (node (lf 11745435815) (lf 128658296356966) (lf 11745435815) (lf 11745435815)) (lf 15235342531) (lf 69825364451407) (lf 141304359002337)) (node (lf 8707709976289488486564) (lf 12175328519692063703115) (lf 9076870068535266394310) (lf 3309867))) (node (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (lf 1515701) (lf 1080987069898653896) (lf 132507192090831)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 999919527894007962) (lf 25233924152)) (node (lf 101716705222823) (lf 116561655931074) (lf 1585320401457348688) (lf 17249018081)) (node (lf 12819226795) (lf 7315497035) (lf 1117024664621465800) (lf 3162431))) (node (node (node (lf 270357) (lf 3424633) (lf 270357) (lf 270357)) (lf 11584834534455804051498) (lf 51132995510293) (lf 8855513644349823500462)) (node (node (lf 6644129827) (lf 138551887888456) (lf 6644129827) (lf 6644129827)) (lf 12819341489) (lf 68725718556749) (lf 208915598770236)) (node (lf 129204361732267) (lf 126457260597442) (lf 8302034753247350751392) (lf 3383707)) (node (lf 16174686383) (lf 15906480325) (lf 131407411962059) (lf 3457353))) (node (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 680007) (lf 132507057856689)) (node (node (lf 99517413499043) (lf 136354072559706) (lf 99517413499043) (lf 99517413499043)) (lf 1153025970829459616) (lf 123709890928797) (lf 210015244632126)) (node (lf 3288703013) (lf 128106595131529) (lf 15772442787) (lf 3162395)) (node (lf 1466515) (lf 14966989007) (lf 13429788193594314407980) (lf 3539285)))) (node (node (node (node (lf 1417373) (lf 3309923) (lf 1417373) (lf 1417373)) (lf 12819259559) (lf 123709085573325) (lf 62129856897071)) (node (node (lf 14832345243) (lf 119858847760436) (lf 14832345243) (lf 14832345243)) (lf 12685058205) (lf 122610379350219) (lf 135255098540210)) (node (node (lf 127005338427555) (lf 139653412798566) (lf 127005338427555) (lf 127005338427555)) (lf 42336097181763) (lf 123710025195679) (lf 17249067257)) (node (lf 7449485359) (lf 129206375243971) (lf 9076870068535266164902) (lf 3375413))) (node (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (lf 2039993) (lf 5704933443) (lf 132507192058031)) (node (node (lf 6509830173) (lf 131953878499386) (lf 6509830173) (lf 6509830173)) (lf 1564831) (lf 68725987057755) (lf 136905775456441)) (node (lf 128105521225897) (lf 4899528771) (lf 123710025179345) (lf 3187075)) (node (lf 16040583343) (lf 6241755205) (lf 1117024664621220008) (lf 3350935))) (node (node (node (lf 466977) (lf 3539321) (lf 466977) (lf 466977)) (lf 105016045559987) (lf 1531274456545656852) (lf 1974385)) (node (node (lf 11476983971) (lf 1736788) (lf 11476983971) (lf 11476983971)) (lf 17248542905) (lf 105181121531399715726917660) (lf 141304224653533)) (node (lf 102816082649251) (lf 44535120453701) (lf 9445746396616225063072) (lf 3260685)) (node (lf 16174686377) (lf 5436465223) (lf 1071986469458690218) (lf 3293515))) (node (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 98967322140834) (lf 126458870415456) (lf 98967322140834) (lf 98967322140834)) (lf 1597507) (lf 139103053717661) (lf 141304358953183)) (node (lf 7315365933) (lf 8560226109437932765320) (lf 1612349146651181126) (lf 3211553)) (node (lf 33538661834773) (lf 16040714443) (lf 132507057873069) (lf 3473751))))) (node (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (lf 11363464594523139899412) (lf 1712209) (lf 1135039063399416012)) (node (node (lf 4093878299) (lf 123156577386536) (lf 4093878299) (lf 4093878299)) (lf 11658617006051033448476) (lf 136354006204616) (lf 9445818463007429755056)) (node (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 5570650179) (lf 53332690034767) (lf 1153061708850118878)) (node (lf 15906218155) (lf 50032947060803) (lf 128108608643239) (lf 3309863))) (node (node (node (lf 18120032302) (lf 3506535) (lf 18120032302) (lf 18120032302)) (lf 135252682408102) (lf 123709085556937) (lf 69826438324303)) (node (node (lf 14832345237) (lf 131953475846196) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 122610245066907) (lf 2089207)) (node (node (lf 31339370061863) (lf 136355548954736) (lf 31339370061863) (lf 31339370061863)) (lf 1459212463588810818) (lf 1144037465621479630) (lf 141304224751841)) (node (lf 7449468967) (lf 129207314768067) (lf 136904835915977) (lf 3522869))) (node (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (lf 16711622825) (lf 14295916739) (lf 131407411994799)) (node (node (lf 123156108132508) (lf 119860189937736) (lf 123156108132508) (lf 123156108132508)) (lf 12819325087) (lf 68725718605901) (lf 1153058410315186360)) (node (lf 8560118009301034107016) (lf 6912860231) (lf 123709890961617) (lf 3326211)) (node (lf 1369121227842879528) (lf 13758980293) (lf 61030076801099) (lf 3260741))) (node (node (node (lf 155035032059931) (lf 3416479) (lf 155035032059931) (lf 155035032059931)) (lf 105015911276699) (lf 990910679573217476) (lf 1657386792661942320)) (node (node (lf 8338730055520019054755) (lf 138552693194836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17248526521) (lf 121510733455565) (lf 140754468700348)) (node (lf 1053937981860438178) (lf 114912455614661) (lf 7181459523) (lf 3244303)) (node (lf 3959840803) (lf 7449731147) (lf 68727060930667) (lf 3539279)))) (node (node (node (node (lf 4899282953) (lf 3318163) (lf 4899282953) (lf 4899282953)) (lf 101716973625493) (lf 53331750395977) (lf 1135039063399170220)) (node (node (lf 6241394717) (lf 131952670539816) (lf 6241394717) (lf 6241394717)) (lf 16980091067) (lf 51133398278171) (lf 203416228479026)) (node (node (lf 96218610196643) (lf 2031736) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 69825498701903) (lf 1148553160883421374)) (node (lf 12684992677) (lf 58829979639883) (lf 128108608413863) (lf 3162411))) (node (node (node (lf 13825851550) (lf 3244397) (lf 13825851550) (lf 13825851550)) (lf 66524279119913) (lf 1008921229322191048) (lf 110620845065368920025317422)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 174826577149998) (lf 999920078253867162) (lf 25233924152)) (node (node (lf 10920724719606218129416) (lf 139654620758136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111747289283) (lf 1144036915530023070) (lf 17249050849)) (node (lf 12819243183) (lf 5436448843) (lf 136905372803241) (lf 3506491))) (node (node (node (lf 98966516703378) (lf 3252619) (lf 98966516703378) (lf 98966516703378)) (lf 34638710399003) (lf 981901281160872082) (lf 140203773452463)) (node (node (lf 2886000675) (lf 128656283091016) (lf 2886000675) (lf 2886000675)) (lf 17114325167) (lf 53332555767837) (lf 2072701)) (node (lf 58827831894059) (lf 127007486189767) (lf 123709622460577) (lf 3482023)) (node (lf 132503030849709) (lf 14832771277) (lf 13355938164155175485482) (lf 3375433))) (node (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221082) (lf 990909030104334484) (lf 132507192074417)) (node (node (lf 1315075283132653602) (lf 126458467762266) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 17248493729) (lf 139103053766813) (lf 2089087)) (node (lf 3020251173) (lf 119311039013061) (lf 15504007363) (lf 3408153)) (node (lf 12148170899) (lf 100949364644900102929465414) (lf 68726792478765) (lf 3391829)))) (node (node (node (node (lf 630813) (lf 3490145) (lf 630813) (lf 630813)) (lf 828761849185206420) (lf 12396644407632502292552) (lf 62129856929871)) (node (node (lf 10805813403) (lf 102266661453876) (lf 10805813403) (lf 10805813403)) (lf 139100906021037) (lf 12765570287955624935450) (lf 1859795)) (node (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (lf 15235375299) (lf 8523604047) (lf 17249067261)) (node (lf 1433647) (lf 120410416455883) (lf 9076870068535266394278) (lf 3522861))) (node (node (node (lf 12013756563) (lf 3342703) (lf 12013756563) (lf 12013756563)) (lf 12416622761) (lf 1728595) (lf 132507192090799)) (node (node (lf 14966841503) (lf 1523770) (lf 14966841503) (lf 14966841503)) (lf 12819325087) (lf 1810525) (lf 25233924152)) (node (lf 101716168335497) (lf 116561924366530) (lf 1585320401457348640) (lf 17248952545)) (node (lf 16040452267) (lf 5436448837) (lf 1117024664621465768) (lf 3211583))) (node (node (node (lf 172041) (lf 3449251) (lf 172041) (lf 172041)) (lf 11584834534455804051482) (lf 1531274456545771588) (lf 9372026984762365821102)) (node (node (lf 11208532131) (lf 139651399532616) (lf 11208532131) (lf 11208532131)) (lf 12819341473) (lf 68725718556701) (lf 208915598639164)) (node (lf 102815948431523) (lf 126457663258823) (lf 9445746397716005191840) (lf 3178765)) (node (lf 11879686313) (lf 15906611405) (lf 131407411765419) (lf 3490121))) (node (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 778311) (lf 141303419347121)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (lf 1153025970829394080) (lf 139103322218701) (lf 210015244501054)) (node (lf 4094042157) (lf 128107668971721) (lf 1053968771877191842) (lf 3195163)) (node (lf 12550824099) (lf 16040730831) (lf 13429734148749316948012) (lf 3359063)))) (node (node (node (node (lf 1679517) (lf 3359079) (lf 1679517) (lf 1679517)) (lf 104465954128038) (lf 132505178595533) (lf 69826572574799)) (node (node (lf 10805813397) (lf 123157382692916) (lf 10805813397) (lf 10805813397)) (lf 16980091061) (lf 122610379350171) (lf 17114800375)) (node (node (lf 15503515811) (lf 131957099724906) (lf 15503515811) (lf 15503515811)) (lf 46734143692867) (lf 140202833862863) (lf 141304358904033)) (node (lf 3154468903) (lf 129207314784459) (lf 9076870067985174806694) (lf 3391797))) (node (node (node (lf 3557007381) (lf 3457393) (lf 3557007381) (lf 3557007381)) (lf 16711622825) (lf 745555) (lf 140203907735759)) (node (node (lf 158336117121052) (lf 136351925076026) (lf 158336117121052) (lf 158336117121052)) (lf 2089151) (lf 53332555816989) (lf 141303956185305)) (node (lf 6789194545579406164104) (lf 5302198343) (lf 141302345490649) (lf 3195139)) (node (lf 8781505959783715651750) (lf 7315497029) (lf 1925227) (lf 3547567))) (node (node (node (lf 466953) (lf 3187075) (lf 466953) (lf 466953)) (lf 103916399648939) (lf 121510599237829) (lf 62129856946257)) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (lf 17248542897) (lf 123709890978005) (lf 141304224522429)) (node (lf 129204361715875) (lf 1477224663142154308) (lf 1859683) (lf 3293453)) (node (lf 1080961229026328744) (lf 6376005711) (lf 1071986469458493610) (lf 3342667))) (node (node (node (lf 837756402579759250) (lf 98967321215016) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 136903762026697) (lf 9445818464107210014896)) (node (node (lf 98967590576290) (lf 128657893703776) (lf 98967590576290) (lf 98967590576290)) (lf 4765294659) (lf 8265136760400524181660) (lf 141304358953151)) (node (lf 90673421238059478307651620) (lf 8560262138234951729288) (lf 1612349146651181094) (lf 3277089)) (node (lf 33538661720085) (lf 14966972615) (lf 139104127639757) (lf 3490135))))) (node (node (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (lf 11363464596172608667668) (lf 53331750412361) (lf 1135039063399415980)) (node (node (lf 6241361947) (lf 1376296) (lf 6241361947) (lf 6241361947)) (lf 12685107381) (lf 136354476007624) (lf 811091)) (node (node (lf 56628003266595) (lf 1884262) (lf 56628003266595) (lf 56628003266595)) (lf 6644392003) (lf 69825498701915) (lf 1153061708850118846)) (node (lf 11879686309) (lf 58829040083011) (lf 135805726957799) (lf 3408169))) (node (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (lf 135252682358950) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 9298010295745849426076) (lf 122610245001371) (lf 2023655)) (node (node (lf 10920724719606218145828) (lf 138554572243056) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1459212463857246274) (lf 1008928926708908190) (lf 17249050873)) (node (lf 7449600047) (lf 981897982156300482) (lf 136904835915945) (lf 3359035))) (node (node (node (lf 117108525670547) (lf 3473779) (lf 117108525670547) (lf 117108525670547)) (lf 1531963) (lf 14295916691) (lf 140203773485263)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (lf 17114325179) (lf 68725718605853) (lf 1153058410315055288)) (node (lf 1400875) (lf 12027736546106405347394) (lf 123709890961569) (lf 3350935)) (node (lf 1369155862660497452) (lf 14832738507) (lf 13355938164705535475786) (lf 3342661))) (node (node (node (lf 155037179543579) (lf 3441021) (lf 155037179543579) (lf 155037179543579)) (lf 105015911211163) (lf 8117540287063797563540) (lf 1657386792527724592)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 17248526513) (lf 139103053766869) (lf 1153060608667254972)) (node (lf 1053944578930204834) (lf 119310502125765) (lf 7181459491) (lf 3260687)) (node (lf 1482931) (lf 6375989319) (lf 62129722712141) (lf 3211601)))) (node (node (node (node (lf 1376393) (lf 3375457) (lf 1376393) (lf 1376393)) (lf 103915996881045) (lf 62127843418185) (lf 1957999)) (node (node (lf 4093878293) (lf 136350717116456) (lf 4093878293) (lf 4093878293)) (lf 103916399665325) (lf 52232909905947) (lf 2023651)) (node (node (lf 11342766243) (lf 2064508) (lf 11342766243) (lf 11342766243)) (lf 15235326147) (lf 6376087631) (lf 141304359002361)) (node (lf 15906218149) (lf 12175256455500821782594) (lf 131407143526567) (lf 3195179))) (node (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 8120639541) (lf 1080978823360118984) (lf 132507192090855)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 174830805049390) (lf 999920078253801626) (lf 25233924152)) (node (node (lf 97318121824421) (lf 139654889193596) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 1843297) (lf 141303956250849)) (node (lf 16040468655) (lf 5167996997) (lf 132506789159081) (lf 3522875))) (node (node (node (lf 116558702747794) (lf 3375481) (lf 116558702747794) (lf 116558702747794)) (lf 33539064487979) (lf 1744981) (lf 9372026984762366017742)) (node (node (lf 3422871587) (lf 131954818023496) (lf 3422871587) (lf 3422871587)) (lf 17114325151) (lf 68725987057741) (lf 68726792364093)) (node (lf 10994736874783114616866) (lf 127007486173379) (lf 141302345441441) (lf 3514795)) (node (lf 11879702697) (lf 15906513101) (lf 131407546245323) (lf 3408201))) (node (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 990910679573102740) (lf 141303419347177)) (node (node (lf 95119098552483) (lf 128657491050586) (lf 95119098552483) (lf 95119098552483)) (lf 855787295642878112) (lf 123709890928845) (lf 69826438225983)) (node (lf 4094009387) (lf 128107132035269) (lf 15504007331) (lf 3473689)) (node (lf 1532083) (lf 14027448523) (lf 68727060930637) (lf 3424597)))) (node (node (node (node (lf 630829) (lf 3514795) (lf 630829) (lf 630829)) (lf 846776247694688404) (lf 12396716465226540220488) (lf 69826572574823)) (node (node (lf 10537361557) (lf 109963242962996) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 12765570287405265141786) (lf 1859763)) (node (node (lf 15503532199) (lf 136354877866086) (lf 15503532199) (lf 15503532199)) (lf 8338874188302428700867) (lf 123710025195727) (lf 141304358969585)) (node (lf 3288719399) (lf 129206509478091) (lf 8781695141208057757862) (lf 3178801))) (node (node (node (lf 14161240211) (lf 3375473) (lf 14161240211) (lf 14161240211)) (lf 16711622837) (lf 696403) (lf 140203907735783)) (node (node (lf 999903581619609754) (lf 126456320278586) (lf 999903581619609754) (lf 999903581619609754)) (lf 17114325179) (lf 53332555817045) (lf 141303956300009)) (node (lf 128105521160359) (lf 116561924391109) (lf 1585320401457250336) (lf 9482770506747171700960)) (node (lf 12819226791) (lf 6241787981) (lf 1080992019110232232) (lf 3277119))) (node (node (node (lf 466965) (lf 3473785) (lf 466965) (lf 466965)) (lf 11584825526706189451290) (lf 1531274456545771540) (lf 9372026984762097385646)) (node (node (lf 11476967587) (lf 119860995244116) (lf 11476967587) (lf 11476967587)) (lf 17248542909) (lf 105180088500219139439820828) (lf 1711436585126035516)) (node (lf 129204227498147) (lf 126457663250626) (lf 9445746397716005126304) (lf 3195149)) (node (lf 132503030833321) (lf 8707854109071898132676) (lf 129207851638955) (lf 3162443))) (node (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504365) (lf 188022797254726) (lf 141303419314385)) (node (node (lf 810742502202319010) (lf 139652607492186) (lf 810742502202319010) (lf 810742502202319010)) (lf 1153025970560958624) (lf 139103322218653) (lf 1720444884026638398)) (node (lf 7315267629) (lf 8560262142083443769540) (lf 1892455) (lf 3277083)) (node (lf 12550824083) (lf 13893198023) (lf 139104396091627) (lf 3408215)))) (node (node (node (node (lf 1679533) (lf 3408231) (lf 1679533) (lf 1679533)) (lf 1107989974287270054) (lf 123709085573321) (lf 69826572574767)) (node (node (lf 12684894365) (lf 1474612) (lf 12684894365) (lf 12684894365)) (lf 16980091053) (lf 121510733439131) (lf 16712130791)) (node (node (lf 15503581351) (lf 136355146301546) (lf 15503581351) (lf 15503581351)) (lf 46734412128323) (lf 140202833862815) (lf 17249067249)) (node (lf 4228243499) (lf 120410416439491) (lf 136905372803303) (lf 3424565))) (node (node (node (lf 5704491029) (lf 3482023) (lf 5704491029) (lf 5704491029)) (lf 12416622761) (lf 680003) (lf 140203907735727)) (node (node (lf 123705863954589) (lf 138550948364346) (lf 123705863954589) (lf 123705863954589)) (lf 17114325167) (lf 51133398294605) (lf 141303956185273)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 123710025179297) (lf 3219847)) (node (lf 1450033) (lf 7315628109) (lf 61030211084363) (lf 3490115))) (node (node (node (lf 2214764553) (lf 3219847) (lf 2214764553) (lf 2214764553)) (lf 103916399648923) (lf 121510599237781) (lf 62129856946225)) (node (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (lf 17248542881) (lf 123709890977997) (lf 139104127525053)) (node (lf 129205167055019) (lf 1477220814650114056) (lf 7181492323) (lf 3326221)) (node (lf 1466419) (lf 7449747535) (lf 1062978719843958954) (lf 3375437))) (node (node (node (lf 981871590655615122) (lf 109962437656616) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 136904298930377) (lf 8892402629997261095088)) (node (node (lf 98967590600869) (lf 131956428636256) (lf 98967590600869) (lf 98967590600869)) (lf 5033730115) (lf 9298167940976408625308) (lf 141304358887647)) (node (lf 11879686315) (lf 8560262142083443769480) (lf 1612345298024710182) (lf 3227941)) (node (lf 11363464596172608782372) (lf 16040714439) (lf 139104127639725) (lf 3359067))))) (node (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 101716973740197) (lf 62127843434569) (lf 1080994218401956012)) (node (node (lf 2214830101) (lf 126455112319016) (lf 2214830101) (lf 2214830101)) (lf 12685107373) (lf 1794139) (lf 811059)) (node (node (lf 1324083581899038754) (lf 1917034) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 97322144410151951708749891) (lf 6510338127) (lf 1153061708849987774)) (node (lf 12685025453) (lf 58829979623499) (lf 131407277777063) (lf 3424553))) (node (node (node (lf 1695903) (lf 3441003) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 138550545711156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 120410684874907) (lf 2039929)) (node (node (lf 10920724715757726105608) (lf 139654083887216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 112713432342723) (lf 1144037465621479582) (lf 141304224686305)) (node (lf 11879702699) (lf 1053955576194228418) (lf 128108608430249) (lf 3391803))) (node (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (lf 34638710399027) (lf 14698569923) (lf 140203773485231)) (node (node (lf 2885984291) (lf 1638472) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 53332555767885) (lf 1121531562716496056)) (node (lf 32438613270563) (lf 113812943986883) (lf 141302345474257) (lf 3416479)) (node (lf 97318524526761) (lf 15906480331) (lf 13355938164705535475754) (lf 3162439))) (node (node (node (lf 87421711769747) (lf 3473789) (lf 87421711769747) (lf 87421711769747)) (lf 102816351084699) (lf 990910679573217428) (lf 141303419363561)) (node (node (lf 29139809902627) (lf 123159932829786) (lf 29139809902627) (lf 29139809902627)) (lf 12416589985) (lf 121510733455517) (lf 139104060407996)) (node (lf 1053944579064422562) (lf 128106595147973) (lf 13060772241828601151522) (lf 3293455)) (node (lf 12550840499) (lf 7449731143) (lf 62129722712109) (lf 3342673)))) (node (node (node (node (lf 1638537) (lf 3408225) (lf 1638537) (lf 1638537)) (lf 846777897163571364) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 6241361941) (lf 138549740404776) (lf 6241361941) (lf 6241361941)) (lf 103916399665309) (lf 12765570287955625001034) (lf 2023635)) (node (node (lf 127004935774371) (lf 2080894) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 8523604059) (lf 141304359002353)) (node (lf 15906349229) (lf 12175328513094859710530) (lf 131407143297191) (lf 3244331))) (node (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 8120639529) (lf 1080987069898670284) (lf 140203907735787)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 1564859) (lf 990912328639266970) (lf 25233924152)) (node (lf 128104447402149) (lf 112163609419970) (lf 53332690051153) (lf 17249018097)) (node (lf 11745452199) (lf 6241755211) (lf 136904835670185) (lf 3277117))) (node (node (node (lf 116560313417877) (lf 3408249) (lf 116560313417877) (lf 116560313417877)) (lf 33539064487963) (lf 51132995624981) (lf 9372026984762366017710)) (node (node (lf 6644097059) (lf 136352864600136) (lf 6644097059) (lf 6644097059)) (lf 12819341497) (lf 68725987057693) (lf 208915598770268)) (node (lf 102816082665643) (lf 113263121064130) (lf 9445746397716005191888) (lf 3547567)) (node (lf 132503030849705) (lf 14832738501) (lf 130307900137643) (lf 3424585))) (node (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (lf 846779546229620890) (lf 6376022087) (lf 132507057856721)) (node (node (lf 99517145063587) (lf 131956025983066) (lf 99517145063587) (lf 99517145063587)) (lf 1153025970829459632) (lf 139103322218709) (lf 210015244632158)) (node (lf 7315234859) (lf 128107668906181) (lf 15772442819) (lf 3490073)) (node (lf 1466531) (lf 14027448519) (lf 68727060930605) (lf 3490133)))) (node (node (node (node (lf 147339658756124) (lf 3195235) (lf 147339658756124) (lf 147339658756124)) (lf 846777897163456660) (lf 12396716473473078771788) (lf 62129856897103)) (node (node (lf 12684861595) (lf 116560312827956) (lf 12684861595) (lf 12684861595)) (lf 12685058221) (lf 122610379350227) (lf 1728691)) (node (node (lf 11745419427) (lf 138553901154406) (lf 11745419427) (lf 11745419427)) (lf 1613893) (lf 140202833862875) (lf 141304358969569)) (node (lf 4228259887) (lf 120410282221763) (lf 9076843046387410583718) (lf 3309873))) (node (node (node (lf 945853788618653843) (lf 3408241) (lf 945853788618653843) (lf 945853788618653843)) (lf 1515689) (lf 6107603027) (lf 132507192058063)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (lf 1564847) (lf 53332555817037) (lf 136905775456473)) (node (lf 128104984289445) (lf 1630279) (lf 123710025212121) (lf 3162371)) (node (lf 16040452263) (lf 7315529805) (lf 1117020816129196200) (lf 3309887))) (node (node (node (lf 270345) (lf 3506553) (lf 270345) (lf 270345)) (lf 11584834533905444192282) (lf 1531270608053633044) (lf 9372022478413690945710)) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (lf 12819308721) (lf 105181121531399715726983196) (lf 1711436585126035516)) (node (lf 129205167038635) (lf 1646665) (lf 9445746397715736690848) (lf 3244301)) (node (lf 16174686381) (lf 5436465227) (lf 1071986469458690250) (lf 3195211))) (node (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 123709622493385) (lf 141303419314353)) (node (node (lf 94569275629730) (lf 1835104) (lf 94569275629730) (lf 94569275629730)) (lf 1153024871049330848) (lf 139103053717709) (lf 141304358953199)) (node (lf 7315234853) (lf 7969930299079227113608) (lf 61029808365639) (lf 3178785)) (node (lf 1482805) (lf 14966972619) (lf 132507057873101) (lf 3424599)))) (node (node (node (node (lf 13691617436) (lf 3424615) (lf 13691617436) (lf 13691617436)) (lf 135252682408114) (lf 132505178595529) (lf 69826438324327)) (node (node (lf 14832378013) (lf 126455917625396) (lf 14832378013) (lf 14832378013)) (lf 16980091037) (lf 121510733373595) (lf 2040055)) (node (node (lf 1035923583082487970) (lf 138554169589866) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 46734412161093) (lf 140202699612367) (lf 17249067233)) (node (lf 7449468971) (lf 129206509461699) (lf 132506789404873) (lf 3473717))) (node (node (node (lf 5704687637) (lf 3359091) (lf 5704687637) (lf 5704687637)) (lf 16711622837) (lf 6107586627) (lf 140203773485287)) (node (node (lf 15100813471) (lf 139650460008506) (lf 15100813471) (lf 15100813471)) (lf 17114325151) (lf 68725718605909) (lf 136904835801273)) (node (lf 8560118005452542083208) (lf 6912811079) (lf 123710025113761) (lf 3227907)) (node (lf 62125695688745) (lf 100344827939109294114947140) (lf 61030211084331) (lf 3178821))) (node (node (node (lf 1261038684136964104) (lf 3375485) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 103916399583387) (lf 119311307415701) (lf 1657386792662171728)) (node (node (lf 12013887651) (lf 131955623329876) (lf 12013887651) (lf 12013887651)) (lf 12685090993) (lf 139103322218715) (lf 140754468831452)) (node (lf 129205167022243) (lf 1477224663142154248) (lf 6913024067) (lf 3162383)) (node (lf 3959857203) (lf 5302214727) (lf 1071985919098699946) (lf 3457357))) (node (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 123159866671304) (lf 9445818464107209818288)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 1826911) (lf 140204310388959)) (node (lf 11611234469) (lf 8560262142083443753096) (lf 1612349146650951718) (lf 3309861)) (node (lf 11363464596172608782356) (lf 16040845519) (lf 139104396091597) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p2438192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a588c6a30e052c3e3518706961b0cfc3fcc4750ff2208641e88210af12c2e351871314e1204e40a88129613178c3674b0783da1a62582c6a30e151b5e4f686d6960708e417a4b0184e61b4a57fc2790da52bf6162870495f729244064af993de1aba57bc6150ddd2bd632f883590da21bc41a4af38caa175a578c6cf15df294c3774aed94162192575c9eb101d2ba6307855d0af12b9e2f086e095cb0a9c3824ae38c1a1c12570c04704292b7e56a869895bb298c37747c98f92008a3a4cadb0e921aa256dc4110a612b66439881f90a6207a56bc03f15232a4435747f38ad2175a3a8c33f082211d43f98751101a14c256ac003000a15ca428c7f510c621023a4c74910a1277634f8a148fd727743f54ad383ca1a62568c4c90d9d2b3e21a8452959b104428085308fab1844377475f84821b0a39cc7390ebe008a3a9c017071a1f543a949338d1624cc3574acb82362662564c11b0b352b1e08d8596958b137c3714ac3886a1152560c5730d312afe19f8abd8c3e15e255dc61115412ae611a8aac956f104432f4ab58c3e15ea559c22f0d652ac60f28214955f10f439b4aad83ca083a555c7270dbd2aa62f086e6954f10e44a74aa583ca084a551c69b0d31255e4ab802293f700ec0ff473d807e27ea39dc73d0e752a8628486ee953f1d4c00b4a9d85761c1254dc22712bd2a6621a8a97807e115254ac22d0d592a4e19f84749523215c3a68454951f1b3c3a3c8610e8e2a3642786a89063008c3158767101620c23eac85b0fa92a2e18583c306652a2622084aa93e31ca454489d70bfe27c2544c6e30dc213e45174a87846e2a1608a814093af0a7c4eb4a838c7204642c94a81846e087253fc7030e0e0afc4c5460987a6007c27a860894fb0f3c1994a7b94ee18042ff895d003e29e614f86e294ef1b7c370829d12b929d61148a738016017a4aec4eb12b929c615d870694df0a6c1084a4d869616423cdca4d0f3529b631a867894d7079410f4a698b3e164a508c09f07a62842533c1d905dd299634181ad0cf1298e4398a6194121aa23e8c83d0fa1297e4e5884e94bb15a42c84a5b8ea221b437a4a5981fe088252bc7510fe611d252ac6cf14a726f442f4a518c5e2602527c75110da289a526c8630f09292e2848a271347268c23a47f790a61fda524c86f0fe51ed601182ab0eca20bc3da441988320f52523c55d148b0cfc2bc4a438bea137c3724a1787b6285a4efc23d13bd29060f38285041d1da611e81d905d91d1601187450ed128fe1538a26947b09e4129481b903621bc3e54a3b8d2a176251cc2a70f1128de31386ee946b01e41384a3385361b8a3c3c8530f0d28c6157826a945f17fc5084a2d8d460aec4f04935926a1e72515c9350fd927f615789fc945304542c94a278a121bca512c69f1351288e324870294431bbc4de880c8ed7284c3b54a1f836a00aa3a4c749102128762ce86c0943703fc4cc4a198a1614d450bc3dd0ddd285611f86c49427218c3cd4a118c02007a3b7c8150edd283e2d486c0941b0cb42314a0b8d5628263a488508ee3216c3b849c78b5e271a503c6f307d21bc2502c02300ca1d843b9c85d0ee5280e0f6828b04d5280623a83e70ddd27fe30d86ee93fb07b410f49fb886a115a3c4c69f03ca08d410f474b8e961e224fcc32b08c527de2d289f584861b0a4f9c6350e0927c627b86de93df1b4c4f6c84f13d7218c43049e98e8e218436949e78e621b024f2c23f0d85278e28286f293c30794118821e934f269c09349df83b20bda3d1c4410f4527763a389db909e1ab24ecc3a309611e8e26d84aa8e9f1d3c3d149d7853a007a4eac1e5046608823a6c74d0fdd274e39286c493a308043f789cf902a1e824e6c7cd1397218c3f549c9937a1f2a4e3c2410d8d271630a89c38d66270637889bf909a26f6437886c9377264442649b990a2214c41c49b789721b4a19ec33d0af126be4d7886c8f03212c3c049b58e4a26ce11c86c2936309443d2c7510f49269e3c4874b134d26be3a8884d0d5d26b60f28231044126ae38986de935308e436249a790aa1aba3e9c74d0fa526961a1847507d215e24d1c7f710a621ca4d0c23f133f1cbc36147c98ec6212c3e4499d887614341a1847493371abc4b8c9710f3526660f2869f046a08824cbc713132b0a6c370499383be09e40fe499190de206a4c7c297003d25e61e28978931b0bf41d6838d06421f5442d87be93170ff44c1498982be177a4c3c62d0bbd261634e8698930706e401549818d361c54381497f878e060c00f497d8c1e23e24bdc3c7095d25e61e386de92ef1a5c12e84aa92eb053c13649738c761c3c381497190c6213a4b7c83d104124ee49d800092db00e422a496b84d602cc255496980f212aa4b3c6a30d312596162870a92c707b413549618d4215a434c473b8e7600024afc03f03fd2576274801e92b70a544a149598bb2177c0c783c7003d255e3b08955802e1cf43aa49538c1e15ea39bc7390e6e00024a8c56f074617724a7c001002e1cdc42d8752929b07b4134494b8d361c3438249498fe61d444a3c84d0d5125161628268928717f42fd801e92830e8428f84a8927f079c142826a925f1a54348892e868f0d1c49ec39d062924ee011873b10ba1d8249cc761004524de36789358e922192499c83f10de2132498c30d0616175a497c1150b2d) (ReplayFast.packedGroup 6 0x22742e188d897d31b7c3718785853e250a2e1cbe3110a23dc47484b50b861e125f3c3df17cb0c843df87c70e6e15841a24785896a1e144078533016e08e417a822900ae086c0de80ff02512c3e0f7811e90db25e418a83d1079e1b7a3ebc1df0fbe1d3454c45c393962a62043cb0f121e2f8c043890a860b21cc59b8a96810f0c1445888ad115e12d421b86a9139e213c426885713961f8c4de881308aa124424786f30a6214cc043806307ae06943b98938860b0c14442822b0d52213c42b89cb1026170a182c6ad109e215c4e58813060a170e44b889b113212d421b886c860b1ab442689bd0de60aa437788571026292442787e303be236447b88e9087611d425a87fb091e0f9c29883050b860eac1c7c9390fae0e3a5f1cbe30a12143c4734be39206140447a4be182a2176a5efc8ff097223c25eec15f0c092f6e47f89230a6614c405c8bd9881e10244ab4bd780920a641084bd5845e002c0954bd3815a030a5e8c1b3036e038a5e7c1190b352f360af8b950bb12f2e5ca85d69793119c235832909092f1e01483f7178b177c40581609787167c2c84bc187f60d5255ac55d15692efe30785c4977b02c403d485d90ba24225ddc3ff0caa009429445278ae207a434c45238a4e009c2914bb98cce19b42eb4bb7888615bc34c4bb5865a0dda5d9c32906ed2ce62b5859092fb25f447d4a038422085c0f480f690bb178c4834805900a2174367486f88d2028c231486383d6111434c483f89c620fa42ec6d104f2226c25c889890b7076c0c4817d0bb1214e185832b108520f600181eb1079212e57f889c9093164c2cd83690b71211e2578843108b006c03d48438bae202c30540f581aa03d2420c44108d2119c1e7883f8932139c405801e907b011c417c2130422062c07b481988820e8c1cd8499065e118a402c8050d9d205e23d85a30d8d20561d183149017175c0c185de81eb05fc07a4805916212e445747ff8d4a2ce23dcc2af1405005e3dc801680031ee400040239016008a3ecc80b0fb11d6641787588e8720bc3a14741905e1d023e1c82f0f851cfe425873e8efb212c3be456790ba159a3fec85d10091f5e42e87d68f1b21743c647b190b61ec23c5c85b0f151f7642987dc8ff7218c42047e390c61ffa3d3c8630f4d1ef643787bc8f7721bc3fe417b8f7605ea3d6c7bb0f590c1e40a83068fc320543fd4765907a1d923aec83d0eb91a2e424868a8fbf211c34547dd90861a2a3dec83f0d151e4e422868a8acf205c2b347679032159a1f5c7e307d51d963f083ea877f1f741df475d8fbe0efa183c7bd060d05ee3c9817a80471d9c01147598eca008a00bc75d002d1d5e3ab80168e871d6400b40018e8600023a0c74100011cfe39f8000931315c44c44adf80662b7a56bc22d15ad29ee3948a7a9763183c52349f38d4227ca59cc1ef16712eb63528bac96cf1a945b34a838ada2a0a4fbc69d13ed261e2b4898696f705fc5bd4b7d8e4a2df25d7c23f14812d361e18b4c975b07b45b34bab874212a25d4c3a10bb92e9e1458ac4974b120c2a74ba38bea1b825d0c3a10bad2e7e33d83f30d052e761d085690c82175a5cdc3a1080120a641e882890c321843564b99909a26f43ea479d90a61e72412c86310492e5e04982f097171a8438247618d361c123aacb8f0c46008c3b0885d0eaa2e2c2f585e9002d2186430884e94231b8450886e2972b17dc2fc801e9727055c1344b9186be0d8417d8324971f133c5c6c2810da52e2e36886cf050209fc2668016807700ec14081fe9713023c0ff475b802e202c3ad4b878bc61b425c2c4b911a9152e2a58682970719ec1e6868095eb104457a8aa0970302b417a4b7f94a62c2251dca3b04d11f0642587c096fb0a2c3704b7b81aa03ea5bcc0db01b209a241ac8350cc12dde25c86ce90c3218c43086d096eb05fc1344b738c7e1c2a5b8c61f0ddd2dbe0af826896db02a404980c2937726ec3544b6b846e27f25b4c43b11a9256639984290d0118161388269012e2562301c603003a181256fc03515bd1f1e42d87c696cf045410e4b65803600643034b63888213943718a89044712a40c7809712f2007a10dc2230d22086a514c6a514512d864328811099e1b4c0448532958f15b43528ac690431a1c41086f096bf0d3c1f783fd0cf92d7627c84f7003d13ce27984f5003d2d6e17182d504392d66208860f0bc6197a5abc213041e02840264b55879a10aa5a9c5ab0ebd2106420868a96a318f41638704969f025c2574b4d86160e9a5a5c8f108f6230a428c68b10a211d25a4c6350e3a1c0a5a3c1df03f921b622a880d80a214ca3f6c6ef10e621b4429886f0fda20345a2c53300a22b0a59ec70d16792d0e005835e968307941084b3f807e21a43a68ac2967b1a6c3814b3b83da089259cc11b04492cde42987ec926f114c49b87ec9643197c5908836966b18fc3814b3388e60d7a410c82110e92cc638c86c4965f1cbc50a4b2d90ca1f3e42987ce9657011c10845d58baa09c2594c1f100f52c9e30685d89643218c5904b258c2a2b72591c9bf0ddd287634e8a1c95b32b643774b2190c21b3a58fc43b15252c76282874893531a7c39289a8963721d4331883b907a20ea58cc33f08220d6a58bc6a914be114a4e7c50515b91fbe3f789cf03fd2c5630a833f1627268c377444b8006001c22547638ec6)) (q (ReplayFast.packedGroup 6 0x2212205c4cd08151d5615482790d5a213c42689eb142626f457f8b8f0da22d1c26681770a1225543ad86ef127220b43aa4109810e08a4084438583ae1a0a084c487192a017613c81df0f3a07fc01d8b4701ce307c3c382a9193a219c42f886910521e944de8813070a1bbc02e8c83153e09543c58c8f0e71017637782a903be09e42668c630a6614c4011893900ba2f643c18797021231221c2c2a903be09e428586ed0ec624e439f895518920e142f485630b89327613c81df0f3a00ec60f8b4705522bfc36884cd19062a7c3ad8c870e7220b42858c9d04aa1eb443c86ef0eab1d5430d85f2993b1e7401d84cd153e1e2c07385c1087a1f722e0c5c10299325624387a9102221944398c910f3e1d2c28486ef04f21b4457f84cd171e0aa42438755192a285c30d8535193203a40ba8c9b80ae04aa64cc75b192f20b42f94c9585521d6449c877515fe133413c86d1171e077c4aa8c9382de3112648c8651911322e6458c3d10c9323e311814c8213187c0e281090251322e61e8c8a991b238422084669917121c64488598e9e2164356890a991321cc3d48aff099a2e3c15481df04f22d1c60f8c8301ce25543ad825512721e44285814d0eaa1bba643cb47183e3216073894e9907307c640c7430eea019263fc99b185931f60ef827918f6281c43988710f3a27ac3d38c4f183e2bfc12984d118f21dc454f4c7b83be09e43ac87390eea31ec57f86d109a2134c54f89b1983e05bc4d8879898f7077c432885f0f3a1e9463c8252949f293c42f4c79989e01923c9c96f0f2528062898a009347144c4d18a3698ef132463acb3f15fd300e6018864988f08ac0ef8279109e21344f58a130f4e2bfc3688c2d168e313c0ff83bd01ce113c54f87570e7e1ef43b8878b0ac6311a639c14d04a931c62648aff10ca1e740ef827912bd318e2858c62863b1ce418e8938810f021c44e4c3789ca1b7c3718441186d31be5ec853098db1a742cd4c6b9146185444f4c698e7224e46178c6918b62a42634c03d063b2a7c18e873a80a3014450c4087810e23da633c3b908ad021e043890c98cb30bc54b8c5b88721cea57bc50915ed30ee06c8160810f30ec0438c5b121d1fbe3f78ac28ecf07bc0f88008833306640d1812484af1fec22b82ff0ecd07ee356884d137a1bcc28586f1109e284c62787a71396039c0ef82570f4e272c07480e703be131c6178c2b0eb624e43fd86250c52067c3b382ff04a207ec22b425784ae10e422982ff0ff5095e3a0873f0eea1d8c032819f04ad0c7621c831d08a5318e50b853098c3315c0a64c5b910a08a462d8a7718ba29ec4a18c5f921218444834c5b8a12316a62ec4eb14f1316e37788730f3a077c62d827312bd316e37786e30966077c1ac4c598cc2197c0df8bd898af10e462ac5630fb9314e2b881550bb1314601f8202989f077c13b804103fd30ee0438c3b1219313605682f2810307fc04082529897002c09445cb8b8e0ec42e54c498ee61e34623c14d188b019412a436180160d82621c1f1006d30ee61d88d898831f544844c3f90e630f6505890a9877139437186df0882091461bc223053e275c4bc83d1095e30dc2354a05833e2812111c6e30dbe088c25545c397d213a427585c29873250c3704b6387ee2d325a7c4e50dc61b7c0c7844116c62d3c050801f12f212bc61bc02d17792d3e0c7844109ca119c235847b07a20cbc00f830b169d30d621b86ad109e21344e587e3137a114c24786f30dde0eb41f18bfe98671eb443c4c3191f2185447e4c2f8996131c4aa4c2d8456307e0ef8c1e9857039c0748aa68edb1f443b647f1896a10dc0ef8229007e2a5c3f487f10f761d3c248824b03fd2746114803f13a22a5a614c4110c22197a613c563184b10fc3fd4b2396461aaa611c4b70817102c2984c21816e0bca60fc27501d207f260ec12b0252031408447c78f8e1efa60dc91b0822232a1acc43510e621dc59b87f706b21f7252bca57109930664098530982f12d456b4a218c2a288456d4c15814a13ea57dcafb15b5304e01f84b508a930462ae8b0c981f1a7c36049b38d3e26ca606c55d0c3e1fec605c8710ddd30261fe834e980f21cc601ca0915292fce11586f305521bbc34286af109a292423a830107ce2fca600c7fb1519021e5f18523048a021c486888511ee227448788e903be10ec600890b180621cc43a87f70fba20ec5f789070aba158c2b289050d3a11d411c873f102e1b0c463859d067624243b18611082230160df866298071bbc34f823917de1b0c48387d50c3e24242ce8904980310ec0ef88f7110a2fec427884d14261f8c3fd8a49137a11d437986ef07ce0c041548bf38ec62fcc073873e97ff0aa44ab4bfd8d2a087a5fdc22b0d552fe62ce86c297e31a745f84bf783ba087a5fac23905e12fce15486ef07ce1ce45fa84bb096e2a7c13a8bf297eb12441258bf384522d1a5f8c5a30d811f2615486ef07ce1f241a24bef97d213e427b85c39286275c3704087810e0a9c15d85c297db040c080893a97cb23dc3e2c50111d10d66409847506b214c2000c32100021f121acc30107b2114c1ac83b317c9170e2e188b297cf077c3fd45c391b22f8c474843511ee227448784b503be1bcc439887110ee2cdc3fb87dd0fc6204c22984750602123c29883ad06b22f9a043c0870b862fae34d87068b87) (ReplayFast.packedGroup 6 0x1643978a4f0de61bbc48487d50c3631bc3ce87ab8452264c0738c1f04f2077c1548935140a2f645c48c49099a30643d54c6f8552077c114893504f2219457f86d10e7213342f78a9e980f0cdc5efc43508e92f6e20886150cbd205e34e8816971308a44fd8c1f12a9293e48680810e4a0162423cbbd095d1d562b4869903e207bc00483a3108e051e5c484a88103051c3aa888d045223fc44681df010223c45ef8cab15fe0aa4432885f10d21e743dd89bd102632b44c9475591ee08b44d781470eaa289a4e8c4c9194d020664580811916293a3b2c44903e21a621c4c955153e24e439b861b07121d923e4cbfb12511dce2088adb011614d20a3c147180e242a0a3c14711ed148e20685e50cbd12de0f785710d31051e0a385090ee624a412286ef00b21ca44918615122a1f5448e888d0c1a148c4e888f10452248c0ef843b0f9212dc07481c1183e1e7c637874b19351f260ef80b918de27ea25bc43b0de61bbc491861b140a18541548bd912aa12dc5ed8811101e1f3c3fb87dd0fc611d424783010f920eb41b049d18d4a15a44e84c7983e207bc420c3a30011148e39485230d4a15a422084e50d3207c40f780090746177c40584af02c225c408e884910811dce486877311092e2605884ae93a3110427284a915121a641d1803303de00223b9c1470a1201643b98b8913a126c600589b098e304742cd4b8984562a54427884d14922e14377860d0de61f5430d86150a46284c4fd8a05088213940ef8c2b00722e242334c2b942608040738bf38e7610f43fd8bc9860211d25c4ca0512aa0ea422084e508d62f245c447738a12051c02c877300b230ac5f9872911dd2fce54a884f0fc6284c0ef843b17e61fea634c5770f9130ae1158a95109e284c4fd885710262e1437786f30c360aa45ec8a050a62255425b88e88ee708ac377860d03be091422084e509522a2454a884f14261dcc4b8846b06160f0c4e887d50c2a2e26197836506de297648289070d4a29724e8c729121125c604a802d00951fc64eb86e68ee71104272846308ce2a242548039012a00b403d830b078607fc0138273074e095e4a186e683f7077c5c4414791ee01643b981fb028e2204446887f086e305a0a3c6f305521bbc114814711c6238446a8a950e522e14427885711be284c409861b13f628144aa8bd9096e14c20a3c6f30fe2051c47884cb098e095a0fdc505110223540fd88f08ee7016424389d10a121bcc37782a91856223c446887f0e52222c30d89390ee630bc1168a9512e209d40ef86ad168e31e4427816b0f4e0952615c8d90996131c4858257807e08a437982a90dde077c54a8b85109e272c509820101ce31a43ad8a370c4630ac12b4b8984ee2e22637c6ef0c2a1bcc3cc87a114921ef440984750a6a0c0420887c898cb24e43c6c78d029907ee2858c69055207ea4e8c48703be016428486f305522744447888d10fe08b454a803f0e52213c42b888b1426204c62781ff0a6209d45ec49d18de60aa4114814711c6238454a8b850e52213c42b88df1426204c4fd8c6e828f08a437982a90dde077c63889290e52248c30d8a050ee6319413a80e9183e27443cc8c5b0f4a051c12a801100c93196114803f17b6204459b879d18ca31fe073820098e32a5463488571026318a4fdc1df04ee27ea0fdc03f0452077c54a884f142607ec1004c69807e08a40ef8a95170a213c4e58a130402039c6344c0584561ab44b88c4e970b08ac63f4b4b8c3a3012502c2a9127126c650b83e706bd016602c889c93371bcc15486d30d9e14c4631827b02130edc4ab4087878210aa02cc059121d01761c1848e80b30424043805d1336220c44084b90a0a2bfc434881300b214ca4cdc22900b920162648b8480bb04240ef808704f2017444188810972141457f886510d21e74409880d03fd017602e88f68257077c13c84bf19510176084808700ba0204655812b0f321d3c4de886b13621bca095ccab0102077c13c8245140a1bcc43889eb0f4e201457f8253077a320a02ecc71048a0aa44cd86a700ba1e7c3a787d110d6201457f8b8f077a12e434f82390d8a2d2c005812b12aa328a02ec2a903be09e45a38c1f01ce017425c8aff10be21a43dd89bd1026322202ec05d1921266e15481df04f2266c25c8aff10ca217c434879d0f7626f44098b47195b307c0738c89926a0eae2828c630a6224e44aa873b075610fc247499b91e22bb44cd8a0b191132ae25c850515fe294c3794c7198e22362654caff10ca1e744af4ca795da2bfa084c109121d329634f8698994724e4650c40506760d7a084c10911ed327e0ef827915fe1b441de88290f360214047825303fe1e743d4476b83be09e457f86d1077a04ac3cd808b011e00ec3b5805e8f3713543a18806825703a460f81750f3604aa64ec99b03fd324e1de81df04f2135440188090ee2324c00b4109890e077c0438279021214243798c9590e227ac3d38aff171e1b441298251099a05bc6404c8f991e02060ef82790101293e5278487191f077c13c8aff099a142464786f281032e3c432885f0f3a1e940404935971e24d401d4a058a16077c13c89b110be1e944de825304a2281437849b18a16077c13c8aff0da2133441489550eb624e441689b10de2323e43988710f3a1e9c64182529363189430e85f29053077c4d841098212))) (q (q (ReplayFast.packedGroup 6 0x2a7c3f2878b029a00840df8b1b0336312c20945c18c36307c13c86ab109e27ac57f86d103f617b45ff405d949e033c484822900b9159e57f8ca709b3134c2688bfe8707130c2628bfe80bb09e40ef8859183e017418086f310e621c450489eb0f4e1aac57f82530b822382180c4d908760c044398871141227ac3558aff097e2382180c6ef0c36264c0738c1f140a0c0435588e1189e12fc5ff873b15fe0e0c42f83898f76123a180c6ef0c36281430a87d50552077c13c884f10aa27ac3fd8aff0da2159c18081fb0986196c1c444d98552307c13c84d910e621c450489eb0f4e1aac57f86d111c2134c26885e30ea918ae21a8a5689b31bbc30d87d50552264c0738c1f140a136442786ab10fa2382291c7ad10d513660ef827913d61e9c57f81fb1891017613c81df03fe00e43ac805d187e1bca02ecc3f0dde186c3ea82a91326039c60f81df04f200ec26c843b0a46217c3dd876317fe1cfc261805c8a47077c01d861b0552307c57f84c312ad136615488f10d56281442787a71891052621d822b0d56213c42689eb149226f457f84750dde023c261833f067618aa067c885019e293c0a484d90a4624923b6c36706120cba291c7310a4628923acc44109b6119a291c52d08f211f447188d1196200fc2898873185a24e43ac877b0a461e843a6876f153229d404580ba8a4700fc1148c4f171202ec206831f14ea1db41b044d9921232ec23e84790e62144c287852d1966184465e879f0f321e8441d89bd0e9a1dbc61688d9118e24e401f8a990a461ff453a808b09b132f665e887311b232c44634cbd8c2230b446c88c712722e2465888390a4532ce0bd8906996310d401f822903be2cdc3ce87dd08ae08044fd8c1f063e0bfc642488b8fee32c20a4c0cf149e242448681df14ba32cc65e887310ea21e43ce883b197611e448386110292231c46c8523045227ec3ab8c57086a222c3ee4cbd8faa241a65dc731144932ce398817a98d31bbc3ea86151221297639887c388fa2892067c0cf110905ee5f484f51975033e0bd8cb312121f0c06789288f871f0c52e890a98cf09243784c2d8552187630e86f094bb08ac355884f142630b442689bd048a143c52e86110de223a461b8c6711b12976483850f14b9319e5098c4f0a26319a52ec5c311d11f0e485822b0d5621344de87d518d216e411586ab109a26f437786150c1a1f5452488d9086a11d419b8a5c82f732cc0bd890b121a1f0c5274cbb97d230e465cc29d09e532d627786e28f8713fc1ab852d196a08ac355884f03be10d43fd8a13189e143c4e587c2900f184437847c3886a00fc54c845705fe0ee419084d90f86201a65accb511b132de1d98bfe996b11dc277854f084632da238c55d0ff505ee6598471196a24320a4c27501d207040a485e702f532d665a890a996f275c3714cb584521aac427884d137a1bcc37787d50c3631a41148a1313f6307c633c9cb11b200fc54c843518ce2ffa634cbef120d11c6491892508e21bcc4398b3394122fea238c4710f93213c5fd447186ae077c1228bfb109a29244de86ef08e211d43fd830118d111c621a843b11be30dc47740cf8f9223444278855109a284c41d87d1137a033c115812793f6002c60f8513024e1bc430e89391712103459941278dda2ffc206865f07760d82067c7c9109a26f452488550fa21d2c42788d1124a24a437986ef0552186c49c8a130456077c0058b89081a0d7c5f9847101ce1fec06781269967293c395890c99630cfc657c5790d0a11d258dc61d037e2c6a656cca719562a7c26685ed0d9d32ae2678ca984fa1b4a192c3250f821d5a653c27b194717bc3684c9b966e2d164098b44992b2bac36748338e721d8c3ca878110663072644c1770da120ce0e2817504f61b42315c2a90e8a2ffc419827b0c5617ac3684b1b96361bc2640c561020215ea637c30b18330f0c1974a4f949e2272603c97108d50ce619c8474881f103c1dd865e97b30ce43d54bc9807211aa527c059121d24d622084e508cd222e2b2873e8b8312fc26884d31901034606885c090fb077c3c6c27912bd1d563ad879104f2077c49a43ab84f21e643a789bd10d61bbc57f86d10c36134426985ef17fd016602c88f6810324e4308878c80b3020402c8a4f07561d5443f84c915fe219442f88690fee26f4409869f0e5e222c28486ef0faa2b6c3068615111221f444385690b46301c2c84755949e1d546558a2704f2077c64a47558756020402c872f149e142444582390d3e09e43aa8aff10be21a44de88130dde2b6c30a887d102e221a3aac88b05521b2c12284b3099a133c25c88810eaa21c443a89eb10761b442f78bff17b21d6c30d87970386198a3aac44111161bbc3ea860d0c2a22243aa888692bf08a44af49359326320c64447ab887a11d21d5c509149e020402c8c190e5e09e40ef8229126a0eac3d5887310e21e743fb89eb15fe1334643843d17921f723d5c6f30dde1f5430d82a903be08a449a8c6f0f3a307c5ec87ab0972324657f8c8f95d614c2645c4b915fd0eae0ef8229126a23bc25c8cab15fe0aa4432885f10d21e743dd89bd1026264c60f80e70755322612a80e7029930662438a4f04f2077c1148935183221cc438879d13d61e9c4c98c1f15fe323c36880e7099a0aa46418a9f04aa1e2c2e087fb087a321a60cc4870102) (ReplayFast.packedGroup 6 0x2c3ac827703360522246c48d09b212cc4328afe89b308a461e448d885208a4399854f0ab2030405f885909fe08a413c81df03fe00e43ac846d08ce0ca43498433088a14ac00483ff07ee1ffc5e58905181a241a13bc22911e22bb43b5419f82d6293c0cf827712190eae23c8a2484ef09dc14f829d0e5a13cc51786de867308e410f427784ee0a9c396833907561ba219cc72d145e03045fa42778e5a28920cfc16b0cb2077c527819f067209cc13b8929045612340a688e2891b2fec42689bd10aa1f443a5884f14262e1411589fb091909de485827303be08ac5fd884f142607fc01f82730456077c5fd884f142607f4073884d137a2924393824511b230dc47483dd04ed135e28886ee86730ce448644958a2628da246c2a908ee2344005848d067e0cec3b180230f021e5c0e28c1c891b0d7c1ae8a17196d0ce639382a706720eae2a282f303ae13ca13bc2770ddd067e0b58a4f033e242c0ef822b075609cc0a64489884e15621d5c22b03be053448683ab14f60f7628788e887572fec393824b109e1f8c37184b309be23a418cc4370921067e0b5819f125227c4470419f82d6293c0cf88d904560c644f886ab0456077c4278a1303fe00e43ac850f11e50c6613983191219067e0b58a4f033e23640b58a4f13e208ac0ef86ab109e21345098a49137a07fc0fe86ef0072039c3ac827711e50c8e0eb867e86331c9c65a4277887611d45f983e71409067e5998bfb10e61bbc400824b04ea09dc4268a49033e10ec23a849509220f9c1d78bfe833f09d413b82730456077c0cf8a05063200e419188e314f62352191c3230eb223cc19cc7270dc50c664268a491856213a0cfc84d149221543e886ef0cb2188c1ee83e307ce26c423a8433087a067c47188d511ba1c9c521419f909e284c42a822b0a5a067c18c82010072119c191c4ef09b623ca18cc0e70e7e1cdc41587570f7e17c4191875c833f213c50984b309ae200c39b80e7040200e4233416b80ba22120a6c03f1939049e39886c4819f031c0b5814c80ab015410140c98c360cec5894081819203aa02ec0cf149e017418c819f024e08a419c827903be0eac0408339091a1e64244448d95fe12fc52b448990fa0ce21d5c0210a2231f219cc27903be14b419c808107550ce62888a0714a6327a093c19f063214b465d847908fa08a4093851310fa1d3c4358566824f2304287800b0ed62194433885f0f3a1f3c41d89bd024d067e18c8339091211e40cf88de891312240cfc22904f2077c246886510be1e743d289bd1326307c12886f1140e039c0cf876300461cfc3c88c60891b09e457f86d109a2134c414875b105a17cc0ef83010f3a315c64343018f5221cc18044898452237c13c81df0a5a0eac432885f0f3a1e944de899303fe307c12882530de2281c0738039033e1d8c011873f0eb21e44477814d091a31521d5c50f193d0ce618c827903be14b41548cbb08f211f446f88cd12be00fc2898cb10f421ce4432876f0eee2bfc53a84d301750c6613c81df197611e423e848906321bcc43988710f3a1fdc4f587a715fe1b4465382530bda08a404287571326039c641873f097e122c19c88c0863308a40ef8279063221943ce895f11b10c6613c86d10bc617b46538aff0632136457f84bf07551366460875717fe002c3e0861b080e1bbc4e48b90891309e40ef88df119a08a44af84351962002c3cf87990f7a2194439874b14921bcc3778475055215dc1f38832875709e457f86d1194e178c18c85ed055213641d5861b0eaa30cc37743198552077c0fd80850f3e1e643a587a5137a0954377861b0cba319407380cb024901760678a4f00ba16fc244850f0452170432d878710ca217c3ce89bd14ae264c6168a0711c2039c18c89388f0f170458d865b8a1e08a413c81df0f0e21943ce899301ce196c28987fc8f0f1e1c28985668f0f14b44708477119e002c3b5448984521e1c2df827903be2cb428884890103219442f879d0f4a26f44c98c1f04a230b437880e701011226288827903be2bfc65384890986131412989550f5a24e443c8c2c965b16fc2e0827903be23c4596886510be1e7452b81ff11c200e43ac4b2d8b7e2c6e13c81df0a5a327c52b879912bd295e4de8c2d140e31ea3c3c2290b7e17043c3874f10d62bfc6538a5711e214441c14a57896613fc52b851309b1295e4708c8d12e22a223c3c5c104f2143c0ef81ff007223c43ac865b92be23822e0c27903be08ac355884f109a27ac50987a7137a2bfc3688ca703fa30b42f685e301ce07ec0ef8279153e1d543c5848918e516fe13c81df0a5a248c1158bfb170a213c42689eb14261e9c4de8aff0da207ec1de875b105a17cc0cd830184a216fc378419b909e27ac57f82790da20ef4509822b03f61e9c1548bff0a22311c649405d819e09e40ef8a4f0a5a017432d83010de621cc43887870f3a27ac3d38aff0da2329c12882530bda178c114819a860308a42e088591326039c1808477119e002c3fe861b080e0cec37789c906bd1ff61548a0506331d8c13c8477119e2e2439f85ed081a0c643688b2d06c1170611586ab10b221344de86f30b821bba32dc279124608ac5fd8b85109e21344f58a13137a2bfc36886f30dde07ec1de8bff0eb6188c64b41bf855208ac5c28bfb180a311c25f8c34833702144c980e712aa)) (q (ReplayFast.packedGroup 6 0x362e16586470e0934360dc86508c9f06dc015414983ee052202ec12100b905ae375816a80b307dc02c4599812a007a2cac5990b29193632680290c9d0526090814880bb1bac02e416b83ee05aa02cc6eb00b1214e1868852978f0ffc5e34abd8aba2af25e7c56d179d30ee2b88d0c934b18fc4d249b1846e26c20b7c1ed128903460b780d084b706bc61d40df81be096a66ec0d519b92936526802a9b130a2c3714d878abe0d042bc4d8583e61a6265fc29b197d360e28284b90a61360602b85349a4f10443078d269aff1a8c0f682c5043935f60698d109af707945ab80031a21326e28589fe90d3219464d886899a725546694d7980722b0a6bbc50b146d35d62598a8e9ae709e43684d71847a083a6b7c6a10d3135b634f86c69ad7035407b4d6982be17626b3c10d04393596317871d15f9358e42789eb15a1358630b87389abb000c6ae4d5f8e2628ca6aec0d316ad356e15d8a8094d31a8431a8a689ab30a2c3734d258d52349442645c183ca17026a2cd4501ed355e06980f69aab050c0a080d301f5354e21d850f1525354603c8a889a9f131426189549a9b10d458b4d4b89a61b4a6a4c4d1063e114a587c21f161e086a6a3c48f0d9e0e042f085d694e31a8c5384d4581a626626a1c23716cd280652489bd140125a62248968945728ac61e43e9809a08521edc3db07d2197a6a0c3a3095134fe3948a329a7b0c441aa4d3b8dbe0b543734d39844a04d410f4aab8bea2aaa4ddc9bb176134de03c826e9a6b1a543468237043d34ce2428462926f13242f189369a4f349c32f4d31897e1b3a697c50915b134b62648b089a570c341994d2980f212ba693c839103e2ec2692c9bd1541348e186832e9a430c346744d1f845a2d1a63fc1e118fd166634685989a3b1a9434c46e986fa1ba41bf478380461e0c0834d1b855e346404a893e9a3308c41084d1783b219ea68ac69f0b5627d2689c29103ce09a2662c6a1198930664988c189a230884624821e9a1f00140264d0d82be1772684c213041e02846844d0b83ce083c147c28d051e007a684c18f003d18760cb861c9a0f1b3c36985ed04fa2a7a657c69104d609c40528181003d26464c88a49195d341600683789a070f4c052801e887f10fc39f44f599fe13d42798a2f1a030a4c3704cff8dc61b7c14a8a2e99fb10a423b854e880b102c2988533080a02244ab4cfb857e1c1a3fec7130c961ff267cc4290e6615623d6c4410f5a2a2267bc6970d1e088267ac0a1009533ce109803116ad1eae17d87aa99e31a8c2934cef8fd6115a676c0a5013209b2675c04b08d533a61e8832e99cf1c943714ce58a1e1bba671c3c30749096e0c0825a99c3025c03d4cdf94c61bca66ec17f02c1336e0bf821499b30f4c3034cd781360bca66ac09f0185284650882f699a70f6c49c4cd1844e086a4d2c5690d42166a1c8c7110dbd0c1e4d2834107220c1a667c4290b3e0de20bdc72b02f52eb611b82af1759333615d8ccb846e086a65ec5a919792fc623e8bf094bf297c22b4bc588fa2f12664c5ab0d910eae39883aa95db2bb43674cc78ad2190c4a94cc58c7e1c12661c70f0e0933062d08a28997f1ca43704cbd88fa1b0265bc33f196710ec2808474996306a417a4ca385e20bb433b8734993f187c3784c97884219e264ac2a7043d324e28786f2991b1c3c3834c8589922b3a641c6310bad09de2d2827698fb158439f4c7b895231ce1ff85d698cb191428f870a98c31c2c333870698af132454b4c55807e30f2624c1b5023d311e08e8224953b1c7454e494f8636253a61fc4bf0da530f621b84bf08a928763968a1c986b0b1c1344c3389922bfa615c77d01d530761f28578981b05741638270980b03a46424bf58a260cec23a4bf38b4a1b1a3f7c03f0fdd2f1639785a90d91188e31187389723285c2094b8984fe328a5c2c4e5166711042354a678e52299a3d7c4d10d9d0e3610982cf04290bf617e838c85071d0c3d78282965b14842544b1b851609a2589c28504d12b6e0d681da829b08b40a64a5787660ed45674a5381220234561425b84b60582064c5130191290e0e681ba93f7145c38349c98e561b8a4dcc27910c126c608882b70435254e0ae85d890fb15ec2bc8c8102061e1a43cc0b3016209b2435c51b12e51e7e3988a14816f0cfc005803f086a1e7c3cc87a10fa229243a6876f06be2a4c22a8a75080613fc25980b710b3155435d85509067168c39286c28ea310d43a8482d8bea175a415c587043520a62d1834e90330ad438c87069007325456d47fd85961c123e7c5af0d8d1efe3de885e8f5b0fdc25747a58b520dfa3c3c341068624ea3bbc2a10546007a3b5c293052a2d7400f83d10dbd1d7603884ae8eab10a41be46e986120d5232ec26b030209c232dc65f13721aaa2f9c0a90aa107f634381fc8be311043ac84db12e212ac40c84ae8b8308d410e45bf8ad613662b6800884ef045411d813e837f2f5c4c7419f8aba254a0cdc695178905260cf816b149e09dc32c890b0a5a2fec5c2819b037e052213bc19f09b209da2b3c511146d136613c81df04520534485414984f2077c296822911b211dc26c8c1f03fe242c4638bfb0016213c0cd89eb02921daa246c62d0b2509de527816b033e0a9c32c88d9091a09dc26cc22910b109de13c822911b2077c2968c1f03fe242c46380390d56) (ReplayFast.packedGroup 6 0x3b3e28f8e0f09513b3619f8e209d9713fc66f4ec999c21b9a66fccdf121d3b1e4398a091cd53a3e0168e8e926f23844948435126d3b1674b85289cf3243c379887113d6243442e8e789d8721743684ec1804a3afe014852894c7298c74f484586620cd400288449d7b0db41e483349d530f2433f4e9b86ce0c24198497d9d5225f474d8eb51d413aee07881909d7316a433f83c9065d3aa64be8e9b1d6a3aa40154eb791a2247c48b89bb12493ad605980af15113ace060801e9d6311e42944eaf869e2f3a756c85d12193aae36888b304f22272754cea90ae23a72754c0251d36110400380031c8601ec747801b1d4f3a1c1974ea582b2038a751c2c7059200aa750c2c100553a7e37986f11cca18547334e9d837206c42ec4e9b92fa2a2c7448e99856e00aa74bc7330cfd3a2605980af095925f6157897d1d120dbc013844100061eb474784669d2b01644594e93949e22ca748c1ef1cfa0124078801e9d1f025403d4e8d913e226c45488a315ee3a12745c3f90cfd3a2601382af12fa001c001832f003601ec3d64e75949e39d445f4e8786de119a51ec1df14793a1644f88a117622252741c71f0a9d297e52f86a89d0310d446f4e7f91ba157446d4e7d931e397e118820e9ca710d4456497d855e009c0038003054e0c5c1998a8b0662006c00e836f00f639ec4be85a9095a13fc28a83ff1b8e2894392890d10ba394c72f86f310e227ac73cc6cf1cab395446c497d855e009c5458003000e0ccc00d807b1cf60cc41b3801d054e0c5c73c84ad095e14541ff869308661a3c6e38ac91a7625f273dc51f095939e654582a7062e394425684af09fe14542198a7b1cb6337e66f890a9ceb39d473bc81f1ce539d643986f29ce7241c48288c7067e2af2738c2d905ae19fa737c9070c3e241272dc92b125a239472d89029cdb1aa448a4e6b8d52242a728c51f0c763942634c909121e31a4439881f120e24145d888c69cd324b428489009ccf142447c4e65924e142447e4e638ada2612730c913067e233272ec9070aba241249bc937124525f64be8925125a24a448f89010d5226fc55d497d9cba24dc354884f109a272c4de8e5f0de2289c4be4e5f920632144724937923a238449b88fe9cbb237c49188fd1cb7132458b4e59909a26f4634890e8b1315b4078858895eb184457a42dd8a9e0b742a84e578a1223da72ac4c911ed162607185890d31394e3f489bd0de6243a511c6a114453946254844106660cc41e4836708010a5614a801e9c9f0ed43cd4bcb803e0e6c5e542a5803600741524d41888e3502310c1030c4215ea244c733091139361e483cf0ab11e4e2ae87929c97073415b82f49c9307642d081409c8f030c1794e45854218043704e4388821eb45a684ae993b11ac01c8c9c9c8303cc10b4e3f95160de2291c2791ae6148c12940638ee2018a71ec1af0449330e31e8cc29c77003c09d4e398222089271bc2cd005524be2d38349125d38d65e982f29c67045411b8dd09c630ffc0598982935b0ae450f89ac9c5f1df43ab4e2d84e626da715c3a31b912d9e0f2823316cd38a60f282331c35389e00c80f6934f08bc00589a69c4b06140ed4e23823a0b2c10e4dc38a32370a710c43510a1387e1e987251c3e0bcc04f801f030609b41348b6d015207d426f807c9c3f0f4c0c4801f013233b413581a703e6076c2fa81628c4b176c2eb80e102c1188e31286229c3b0afc3824c118c3e304270dc1151ba1386633b866d0321263e14c898e9c2b38542554e1788822a2470ac4a900e20e6c00f4e138d26177c708c80b04b5383e2238e0d88920022705c293172538262d7847b04761b1a703ccf7021a0022702c6a5059636ea66cc29b0d22083c3708a33031a3362419c69d1065380e3928bee9c0303bc1074dff8dc61b7c2ff87769813164c60485969bfb178455b4d4f90e621c441287dd049b09342e34383909e21344f589bd185a353c1c1861b09ad0e0e65383830e72341a6a7c84d137a30b442789eb194e281c39c89391a9e341a6fdc00d06ed056e0ad802a9bf3192c38246758cea154a6fbc289050e007a6fac2951be70a4c00f44f58e4e13d26f8c68f0d26192438583fb0b3537be2878b0c9bdb054c1344deb8c6218cc0154de982f20a0a6f3c435126537961dd87569bc717d42ed4de189ce138c00f4ddf831603ea6eec18d0429376e28f8dd98a4200aa6ebc7051bab193c11249af935e324a6e9c18f031a085a6e8c6a50441373e163826903661c2a6e6c46708d611dc19744f189da13c400f4dcb89c612ba6e4c5dd0bae06cc0b04dc78bae176c2b881b102c1371639285c297e71a745f94af792de21d457b4b318d362cc2664c2430e5e33221cfc007073e058a6e1c39b003e138403584aa9b831a742d285929b7f07d46dec1f3001136ee325870a9b730a9c6494db78c3e22826dac63b0e0536ce2d686829b630afc6d7c2bd0055021e1f680869b5b1ffc0044dab8a7e03045ca867e9b5301d401b4da7823a164a6d2c7fb10e21bd26d1c0d3148603f26d0c9bd0f761bcc377848f034a0f8c4184d9f847208726cec04f006d366e1d1834e9b330f141d34d978f7e1b3a6cac4b10952026403d4d93803213f2402c80511ae12fc4734d91861e0d521e0c3ed078210ba6c7ca8b096212a404c83cf09f91e4e3c98ae89b1b08ec13880d9023d)))) (q (q (q (ReplayFast.packedGroup 6 0x26f473786ee9e7319dc79985ad1e721ccc7938f369e733ccc6c7832d0ece3a4c4c782311e4a11841084f3786de0db42a74f3589523c945454f3398de0cbc1e784a88cef098433b868f18c2376c7078f318d2e1a3c797c11704493cb62728a7c9e57074433f4f2996da0bca793c4db14f93c962548ef51e3f009c5a6467784c23c7c3518c610a42147c792857301c200ac06e863d0e0a19dc0dd4f258d463c8e3b386989e431be456f4f1f8b3e1a8431a8c6f065e0cc4382870b003600746e586770a42147c03d8b29000600ac0b281bb0b061a6278ecf1d0c2a18444884f1d9226187c48d4f1b847e084212ccf0904b13c6628a84009e13079c7844f178b520cba78ac04d042d3c4e1638bc69e23111c1868f0f83da3472786c1570bb93c2e2d6832e9e1307cc07c4f078d2a15c45a042658a3e19145cd426383ce0992130c2af04c50966130825903213c161b88d4d1dbd3c0e24c85d707fe1952780c8bb15fe229277ec20f042e07ac02649ef93de1aa23d6c4470f593bee34c852703d6002277bc6a315a51eb600283a30f592246448895f11513bc6270801e9b5f3a646d786ce9da31aa476f4e9995fe228c58488a09cfb35344714c4384662a9260cc91f11a2245c5d88924959f3b7c52788ad1ca62c5a4bec1e51cf91fae071800886e322b4472816b112d0b063f58ace84c7098c4be82c1016612647788371183224c21b8c97d04c60b0424c8ef101660dc46f08ba908c2126c24b8c42978f147c0154371879e29f46958007178e00aa160c97d04c60f3c3b68a6306e20db477b844109b611842728de106520aec74c82c11df616bc2d1869f1da206e45d487670472312411042c1804e009477e81ef0ae2314c16086989df71cd41538ed10c1a06e40158b9d074216cc25881d3046e2db417b818b030204ec2ee80ff0ab639ac42a884d12de26f42bd86f112312ea60aa802b0ae22ea2768cc531da23bea74ccde108823a6431986311dff0ae40154e7183ca39c274ccb9b18a63a6477ec0af1887310c0044efb973600aa768ce9d1de2002434a849f006d2d0601b800894c70f3c77d833492fb098c1e7876d12fa110426d846108b6378415d8a6309fe02cc5a0852907e20ffc77c82390d3e289416a8ed1065216bc3b382111d253b4669186990432166c6344e77931e08425a0ca6309fe0aec7684a638576098c4be846109b60f3c5318efd0b5e3a4c11f898f1681346673b887294c7098c1e7897d0576118426d82a71dfa346453188b30b4e293c4c78ee9168134664be8efd06520aec13184db08c216b474983cf131e1d9c68c4efd84c60f3c4be8efb888231bc19780050f593be639783229c63242c546ca8d108b3ab44224d3b95aa1eb63d684b092fb098c1e78a8b14fa0cd4002844706de1eb471884b1135225f469d4eed91b235344854ecb8d522b3c4704e3184c60f3c19a8a7d151612cc1538e311df23b2c2d485a3121a3ab47764ef984c63bde5458a7d000a1eb422384b09ddb1b3c42f89bd121e3ad673786f09c6300143d68447096225f628f8db0908b27ac367890c8f5b0264057807a8583161432a4265851e0852131c8451d6a1eb477b82c11dda098c4be8ef918de38c413242c185821eb277bc7ad04c625f46a08ef392d2002260cc3ff005509962eb85db0d2609942574bab88922eac01547ad856e25f41318ef31d6a110477a8ef7000a00ac3d683ff1d1e3a1c60c4ef792fa098c7798eb508823bdc77cc32900113bde63784af00f6006c00c8d231b91371e191801e983330646e3832e9deb110425484ab18de3a3c7434ef395163a24778802b1c1e12a45e383ff1a56371e00e8dc69de306e45f08dc69ddf25a466f84a89ddb00ac1fb8d29889234a2775c98f15c307ac57041bf83ca08c40df820e9dc71b4c26488dd170e237a608c43518213b8613c81df0299148e45d891d124622940ef85e30a453b7e45d892b02d6229273ac98f042936be45b85e311710b7652788be84c7211422082dd12fa390c03c8cdf0952098c16284411a761a7c34c830d001134ee27f8ed099bf0c2c00442dd9a7621144be8daf19be3ad415b82dd1dbe0b7427f82a71cea0dbc756890f0de630a643a883b185139d675a8e749853231c48388f71852242216ec4411dd60b741b78ee085bb3b8c5a683ed05b93bae1538eeb14c608e434f8ee3061631bc00485af03e23442531c90b14c6243a775c441116612a41858c6f0012169c774883d149d3ba61188e929dc711042544db79b6e227a73ac4411dc5337e66f88451d6a0adc73a8edf8a2a00aa73ac84519be1ccc2208cfd1dc139c6118882e99bf36bc4228eb5054e3b7c27f8ee906de117c29483ff07e239c466f85ab0b3a1cbc33f81d705a2280c73a4ee989fe337c773c72f14493b7e2208edf0b523b8663784a89dbf3ad42208ee11dbd3b9624284669d4f0d9c7534ee388ce3b867478e428a7314e429d867e9d4f0c241a74daf908a390c0578ea70a3e36ba76fc46706de121276ec36d079210aa753c8451c8602bc747844109520f0c1858ea69db703e40c84ed99c1a12bc76bc07900112c1e34f8b06908b0abc4224ed58d6a1a62422c97d056e2112769c1e514dd3b461538cde908b2a2c74482a71da23b4c4228e8f0056383c25485151d9608e42d78e9303ca20ba769ca8b1c1e12ba768ca8b0056) (ReplayFast.packedGroup 6 0xdb42f9425b806614e4022825b04c2162427f85151a4a16c42d9802b06de334434686951c7133460158f271e0e2a2c015890b08ce3d3430681b71ed633443554f4d9e0e0e6c7ab85d902a23d32783c5d703661772692c539008a162428a80331e4e3cfc66d85b906de0cb401585690c863d5c2ec81511e9a119a2c4c0451e4e12a477a8a8a84b73c9c28b8f33095212ac1b7836d151615440548ef4808b14e401982610b12336c2d88d251eaa3afc1968f6d004e009405680b10caa096c00480451e0e1a3434a8d389e0f1cd42ec818102fa0bca022c025003e05840228f0684b715c462985d904b6332a7b6c0330a72162466d85b106de34947aa8ebf177614a41d085d70d2a15c40048f6d08c23d2a7b6c467093600da7b5c84d137a3da6377890e9d7f29f41998a8b003600742578147177a000c5dd8ebe9ec7176c01481609eab00cc29c858919b616c41308d2506ce0db41328f550a423d8c6f0849900563d9e3238be09ec700cc29c858919b616c41b7836706da0994692852104c23d5419684671ec6007c130802b0c8e071c0a88f65822206ea7b1c0450056191c7b0cf5700113d562908a7d06662a2c00d801d095e2ef459480031b921a347924f2391c61cf44534d25806614e42c48cdb1e4616c46c7832d06de3d1c25984611bc23d7c4858f55124a245c480892d0c2a34927afc0f318853d7607680e29e8f12a41d084671dea3d1c7adc0250ca93c8e01985390b12336c2d8836d06ce09843518f229eab1aa442789eb109622ca7a8c64702a21762791c2650e16191c79185710ba212c401580750011336e2d38b9d0ad23cfc637832f1e66175c6e58643016200aa2c4c539006609842dc85b306ce3cfc7a884611bc21624431cf5b16e516262d985691d26162400481eb10c616142ec818119b52dce3508b729ea314e401985b90b660dbc1b38f3f065a09847aa8f5b1d2615a42338efb008e01242c28f509eb715a45ce8cc50a421bf44d285d9035e00aa7aac539095600cc2dc85b306de3cfc1308467005a36b279fc569173a29f41998a8b003a17740a3815b1b9114e60198261062e14e4220844914fa0ccc1988ebd1516006c1b78f3f0b4e3d547ac84ff0a2e2d5a7acc4ad0aa202a403d4f3f889211042d98f3f1486146428a802b1c1e04647974f3f895a01ec054855114853c9671c802a9d573ab4354884f13d63aac4864f0b8c96044c2cd4e958e163acc2544b41862e2a2c254851714873c2c7764539806609845a08e9514863c947218ebb01620dbc19785b1003614e2763c0f3041d39666b9889a9487290c18b83311516169c25481471cb2145479f4e5989fe236448689371c621aa42648e5911f92d5e4878f1d1d8e1bba521ce951eb23c945ab851f06de0d3c6ed832f0b62192c089801d0d422f3c0b28a429eb329f454584a90a2e3d567188f0b9caa24325a0c03304c216e41b78b411d2a3aea2c4c1e90b1203c410a4ebb9e4a390c7a084669d670fe45a642158302085274ac4b31c612d5e7928e4308ce14847474b418b6629f41998a8b003612bc0a3853996523ce2019c0330a721a4c34b8441089229f41998331151600742d685d70bba2ee46e4862f0c6203540ad8b410a323cda5a0ce9304622d5a29cc03304c23a5429c83cf14fa11846f08f271e16075c749898f16823acc333823105dd3ace7498f5318a63d540044b41879e263c53e8de103ae3c9c01982611682199c66a82f296830f3c53e8de108c2314c759849f1d76176434a8b409d7705fc4be4eb397c2176c0cd8cdd1ce914e674a80330a72051c1cd8a8b18de3c2c1b78eb30cd6174c7628e931d76119a762c0bf19f13aee0248047131e007c75d80089d6700cc29c814718de0dbc1cd8f0b15163a547a98a8908ce14647498049008e3d4229cce9500663acc78585ad03b2006c00e83c306623ccc2578f4b177a119c0018deb0a723afe2ed8ebf02c1095613c82549d6700cc6f580331e920db41b78e951d8a0cb477a84671e960e84294873319f20c8c7594f578ae2056c2ec4ec586662a2c00e84a90bae176c2b88161005207447624f5583d600da783cf070bb13d4e03580751ea33d1400f4f4f8a122c8a7a6c01f008a00227a5c4a91e8212ba7a4cc6f0b6e18b43f94f47895616640168f4598a600227a1ce8f04293a560198e3d8c5e2a763518a9c8cef2a2c0158e3d0bb500ce130867700661a3c34b8441089229f419983311d7a2a2c1b7859f0b5a3a52797c6970d1e089274ac01b1e86243c74a85190a2a0024797802a9d2b13fc74a821e9e8712b403d80a90aa22784749403394f600ca49ace43126a3d060588e8e9e7b3ce42db8233188604bc10d4f398d4a1a642c18224806719dc1308f3900663cf41b6890b0a32145448784ff00561ccc0e8867f0c1a193c505c6ef043621cc1138a0a9e7b3ce40198f2704c20cbc00d8515169a146479e85b71e7f26c40154f3d8d4a12bc5948c47005500ce79c867704c200cc2cf85ad09fe3cf44878f411d2b3a5445d8231149d3a5674a8f3e9e831d9c749883d0012086c069821308c201245de8e429e7f089c355884d137a1bbc1188db69e7b29f41998a8b095e006c5de80b1000614a4014811f1dd2086a019c4ff18de0cbc198890f0036372c5de80331e7a16dc35282250b06218c7494f3d8b423cee48586a9109a)) (q (ReplayFast.packedGroup 6 0x3a6c5458ebd089200cc13083170b66218c0048af30c9a290c7c48f1900563de40ac810b026e06ea431c317088239ec5214367806635642208333003a1da419885a701fa167c1b78e9b15163af4224803304c20c5c4318af308921a5c34980091e6a0d9c2208a430d2e1a3c28a8f190aa2153c2c382eb0439218e3b484410666007419885a701fa3a6c5458449006609844318b97001137c63998ba49bb33dd446f4b978d2e1a3c3498b971bb22de46f88ea49bb31a5c34786931bb209c407184a30b0e1c2a7c0c8250b8d3de634b86931f013d8e6ac80329e7b0a2400f4f39850e37b26e5c71f0e0d2dd60af82708ed300cc13081e71ec61da41e784611bc20a3c5ba82628ed33de47b184410ed20dbc019845f03ce098479e476980663d8c2208467008e1da42df8f0e8ed300cc7b1844104c2119c02480471e723e4c1e18dcb16da0cb42db8f97050a1da27c9c1e71f253ce613080331ec63e5422081e71e713e562208467008e3e647ca8c6f0b6e003c79981470a2a00240f380ef0056056408581cf04d2082409d4f958882119c023804903ce3e527ccc04700923e5e0f385b11f2b0cb47c9c28f003e09a47c8c15300113d8e53e8f629f1f132446e4b9780ee14845cb4f358ada009c01280771e6a194c13880d90b353d8e199801b006609845458d290012079c14282691a5203547b14f8d80563a945e881a90cfd3e2e25182709f1301dc28c84ac9f033a94085802a9cf7145c7414dd984be05645cb8e7b1bb13a96752802a86cf1a3c29c836700553dee0158159022e038a7b1c1e7050a0fa2579cc3b00111ade2eb8f070ca900ce0198f7b0d6e1a742d18c6f065e0f3c7c386bf18de006c1e78f7304c2087a35bcf8100663dec22082a515e616a478b8c6f003600741e78f870d6e12a42578147177a14a40018adf005218c47c44af39f0200cc7bd8441054a2bcc637832f003600741e78f870d6e3d8a634c90f1cae31a27b1c4a9095e051c5dd8bbd0a52000c7b18ade9f1305842ed4f8788823d2c2334af39f020a9401985af1d263dec19680330b5e08fc4c7883d15e611846f082171e8f03c40044af39ef60dbc22084671e8e1e3235cc6910d722bcc0c582109e8f3dec196836f0882119c024801f008e3e041528f4700122eec6294f8582d622727c1c11d04393e0601983ab1ef700cc199801b151629f4130869f04723dcc10f4f7984c21e22579c6910d72084a3c6c4411e96390c5a680271d1d16067838c7b15e502de05b878c854b00cc130869b1ef60a942d18c6f065e0cc400d83cf08823dcc7a5869908ce16047bc4f7b80661c345a78a7d0dbd0a961308033054a3dec7bfc36f1efb08e45984f7b88821a6c637832f1e66006c1e78dcb0a42147c7a58bbd0056119c56f86471ef31aec3824e4783ca08d4552869901ae20ba152c261006627ec34d83330662006c00e836f0b5216bc38c8a150e0e1c14152852115b6391a4e6c8ab117a22c445a88ad139a22e27bbc25b11b53dd649284c911f9096e12d89169ee71a5c2578147165127ee34d871713f52b3e2598317159e0f3c4be4a47922e2344523891e9ee32f4c5384b19922e24944808b1911a13dbe28a854e9eb312b47ac807a9edb321473686a9123a233c60888e0990b213c42689cb137a1bbc7b5861f122e236c64288f89ed7247c47d8c8511b93d6622484a89eab178c3304d71931e35c2668c44919a13d3645c816b11453cfe45b816b11413cd634781469e6322f445884c91159396e3348e5a86c321543e883608cd310d447246678a322a247a980a90cce19a42aa4f2d8a3212b405485548273328c09c82f298f70e8463d4f2182a207260e481908fd7056c3f54c73874231ca75fc1e51ae1350e67a84669a4b025c5944cdb8742145425447eb8bb2193c3f54cd7895612bc28f8b4c99a300ac7988008972f1c2c75984ac82eb198c0ba865e939b104419f8c85139a0d6a52fc33f0afd24d6015806f1ea2007a3f8c6a31d2919de04b8b968be71bf4179458991f6067c47c43678d2e2f4470740a18142335a022c03f14bd00ce0228f2d06ce1a4c34786970882112436f86e71516002401985dd01b22d6a019c0451e5a0d9c22484411d7a2a2c199801b06620dbc33b858900121a3c01987f10dbe17cc37347f1804a009c13085210e161ffc3284677808a3cb436f872b008a0d9c79684490dbe1b9c33b85f385c6381c2f94677808a0d9c2208a8b1e5a1124199801b00f612b436f8e9b0d2e1a3c01982610a3e1bf429c8d390b6514e60158bcf00110d9e0228f2d06ce009c0a38b4d07361fc21b3c0450a7205ec29c80451e5a00cc13083670b6219dc19687f08cef3cb41998a8b0036007425484af165201ec75f80030a3e00ac6e486470d1a19da1b3c539008a3cb40198261173a3cfc66d85b91dea0d9c43185288a73011479685390e561b7a29cc0451e5a3cd427f803304c214e42d885b306de24d41998a8b003612bc6688e5d121e332c78e86ef01fe21cc40f8a090af639b2668c07b1e421b7a29cc0451e5a00cc13085390dce3aec721809706de2ca46a185b88a7314e40228f2d0662169c2f9c6e705363a4a29cc0451e5a3cd428f86a10ffa00aa022c2610a720114349844106662a2c00e85dd1b92036479745898a323d6212dc4c911f101160228f2704b6146479984ab06de) (ReplayFast.packedGroup 6 0xc2c2238005038e04d425781471d9104e648784ff1e7504d60e380e1061a0c2c130836702722ac409a41658d4237e209ac4470616051c28f802b000e00142578bbd003205940498ce1026a2d0419485b8826b04d40e685f2956304e428b851f1dba0384223830b028e3c94015413981c20c2c22384af038e0c341b38f4b028e09846428005177a024c00c8ce109fe001c09c80f7121e2ac45ab413997321cd409c4b998a2a00ac0e68b98990b098407081c7088e0c2c0a384af000a33845de8093190931c63528c70990b32146518c110b5a3ba2608cca3182216847744c858e6614541798c7b83a200aa608c5b703b22e6611b82ec96af3b447a68b991e7d04d60e682ed026a06ea505c64b18e10f0e373832b1be5071e0e3828b0dce071e070830b061a111c0a383090786147c01581c716820ca42d889498b721fc63508f0a838f0384223830b095e01c418683c30a2e051c28f802b0612098431e81c70d4231c20e3c317038e290a3f5c25d0d31071e31e8329065616dc0e3801e8787038478883c28ed30a1c0e443c991be37646a641c9829e07221e1c3c301c20c2c186836709fe2d5a0e3c1c7029e3d921e1c0e106160c341b38447028e12bc1e18f1100e20f246fb83271e710f2613083c9121e242c0f3826909fe1fac193832b0ed224144638c1111b11fae0f384ff062e007c0a7817f005614543f58329190a1aa23f5cd710b6d0f263f883c88ed3232c4a488dd1222175621a8a928793001c18b85b701f20c9c194801f1c32053c7a4802a87870f0c78880e0878703841858447095e051c186836700e209842ea81e707860c9c00f828f04d2053c0be86b500550f0e0f384ff04c216dc3b4802b039e0f0c134828f1216243c1e48ea50cfd1756070830b088e12bc0a3807104c2175419385ad003e37dc00380f90fd600ac0a781cb03211fae35a817d129917562ea80e10616111c2578147061a0d9c03885b70a521da618b8f6d0d6a0cac0ea801e8d6b0fc41ff867e8bab03841858447095e051c03884ff000e145401585d5064e16b400f80f9029e072c2f8cdf703211756070830b088e12bc03882610b6e073c1e1890b121e073c08881bb0c1a282a1e1c14f03663aa400f4367888e051c63d8f07005503d623c85f081c30d9c019876901c203d44b484a91e66350c54540f581c20f0c07a8367006609845b18d29095e09742ea86df0d6a1af476a87eb00112a8e484890f1ce62bdc47b45d5806603841b383c316c612bc12e81471a5203d43b48f791cc6175428f802b1546035c06e8c3b1b0a3dfc1984d859b0a350e1b78d429b0b16d40e682431c7530ee34d871516a11756019836701ea03841e18b63095e09741398f791cc613fc2ea8977921e3c74377887113d63b0c48645d587860984019876906ce03d40708f7916c612bc12e8071028e34a42d483310e5e17541ff8eb905be2c1c34687eb81ba08722eac04b1d62119a070c3c301ea0d9c019826101c23bbc7ba81f31bd903867bc81f304d2038458343c386ce00cc1e185d512d212a42558e1512ee01dc0c583a1001215c43f545d58786098461d8032878700cc1308b6f1de609840198b6f1ec63b6207ac0f506ce00cc1308d850baa0f0c130803301ea36142ea8ed901ea09840198d850baa3d8a61dc5d506ce0f0a2eacc3b094a2dd21e1c3c31db21a5425285d496df07cc5b74f63894a39441354f3d8c2a2c8a728c1f500110f0e79e83c303da3cf42528e509e7b12bc12f85dc96eb07cc5ba4e5184e2055c79e4d85806603d41b38e1502ae09844a680f500660d9c1438e1481eb3d8c07a47f18b5a3ce207ace5101ea16b43f88d851e73242c4878f2b8d5221544b78e729d4b183456e40f58ed200cc1b38f2b16c612bc03881471ca236147c481f304c20c5c2db836f1e7209a45bc80f502a603847528f8d003d3ce65b184af00e2051c0f98317050e03f400f832d1e721a340f98a430a2a3dea79cca4309120b8410f4f2b80663e240f9836704c23ce2728c03306ce09843b48d851f121fc47288b63095e01c42d881471ab213fc0f98317121a3cac761827304d2054c0ac801f00563e361968f498a2a290a795c85f137a243c74acf1d0ddd394625484ab151601c42d8836f0006012c23347f19f120d9c019826119ae01dc3f88e950b5a31bc728802b0c7a056408581cf03753a563f88f891b0a16dc1b68e951bb63c9631e871d1e553a561b382611d2a1a347a447f180660d9c66b80771f1207cc6c282610b661fc428f86a31e493e2601983671dde3de65b18ed89edb13fc28a8f6d1cb53ce679c8f749e9300cc1b38f489eeb12a425583c31edf01c400f4f4983e6259a79ac07704e13c662cf85a11e913a6e0fa86989b0b0d9c6c280331c1b15a47874ac98ada2b226c2c36700663834721807900121a946c248358faa184441a4d858ada361273dc3fb07fe166a706c36700661da418b833306622a2c00e85a71a52051c25480fd001238345cbc1f3172d383628a8d5914852e5e2b68ea5023200aa58cc2930dcd2bce0a980e286cf11041b3833106de28941b382610d7a2bca577cf1d15dd2bce34b868f043d206e58c881b1831218e2d1833086cf00cc6ac803306ce1104199801d0ed20cc42d680fd06de2a2c75e83171c1a290c7c486970d261ccc7b78f8c86cf0d9c220833106de))) (q (q (ReplayFast.packedGroup 6 0x4e413081350d421c1c3898261026a04e40708b730d421c2c75985870c921c1c6308dbb012612cc16e803307920ca466685b887930c5c1e442dd880229f422082dc87931c7c1e44401888e0b7601580770961038604980e109ca1fc2070c1350272024c1e784b304c203840198005088e0c2c258809900f6007c05482dd1262254478c8585030205f420084db0e69100618b83350b4e278478242dd879e111c18584b10132001403d80a9096619dc26d83291c621684749898f18210386049813904c20b742208de10802127c070440185ba110409a81390126378425984b100f210042ab830d09b1155e7868e3088030b74220813501260f3c2cf8d231e1d0b7604983cf026a04e42598317151634ac19a83330b3e111c6c7897709c2007c786890b03933ab45474135826a0fa435c413581260f3c09a8333088e04e413086b9039227ec6c741c9839204d404983cf066a1ae42d78333088e001c002836f1d7a2a2c09c82611b1e12c4270807b004a02a408f85570d7a086a0e4c13501260f3c19a86b90b5e0b7419984471d7a34ac545876d027209846c784b109c201dc00f8f0d0c9a10040158731034e072235cc093026a1fc224ec697093a197235bc8d7082223022e0c71f14e104d609c82610b8204d438c8bea8cd7348c58341358272024c26d866b09ce110409a8033000a0c2c1868329096201ec01386b718d104d609c8093079e1db426d866b1bc2110413081350c9a31a4070836d065201e424f8077001210040f98153005609a408b8187037504d66f0813502ae2542335c5c10272024c1e78f17000a16a46918c6f09b637842738441096219ac583807b004e009476e86571df119ae2e085a918de110409c84b101260f3c6918f171bc2098449889511e0e18c43358181005602a456d45c1812637842208139079e09842e085b1065200cc0708079001207cc0a985f19bee09a22e0c2610b8204e43518c608b83024c27284b304c217042d88329006604d4718410b82163d7209acde1026a1a542b88ed70cb904d6786849f0269038625880e10cba07d466f45c18126136c6f08441027209842e0830b061a0ca42588f3903ae25445dc81811e5117060498de1079e09840198df703da09ac13480791f2115466fb815716de03e424bc1d70be1116e2d1833485bb16a419a42a59bee09b209cc13907d20b74130813913f61ae404983cf054a13f400c809f014a170419a42a585ba147c753852102721a6c04983cf054a168c6918a0b00550a9635c82dd0126378422d813904c2126c4e682a5065216d411d8b3085bb04e416e83e98e4a29da16ec6b90272024c27f83cf04c225d476082dd066634ac19a84fd000e16bc2d180191e06058c67683e885bb25d404986b90272125c2308de1126e0ca4567869d0b4a2cbc2a88e4705b92cbe4ba80931bc224dc09c830d04c22544639818102fa14a40568adb85e61af41764acf92ea024c6f0893706521ae45dd8acf18d124de049849b04c224da567c093093224c42ed8157006525d635c81390126126427f83cf09663c9c26d830d19460cd478385a3121e3a544228870926f04d401946b98272098435c871517311ae60498139079e16a419a84db1bc2118422d85ab1a46125c5838e930d722cba149c29312e90f2649b8e7d07921aa442789cb13d62c247b541398272024c3f8c4b30cef0c5c77641398cee024c25984e5027238c2123c7f11bb504e633b809309ca2b3c12384db09ce0f3c13081390a3e376c76e8f2482730ca409c85a11d26263c5e98c10959f09840498ab1893637844e6c1ed0cb919de123830d000e024c24c83cf062e24c44a88c731e0e1834651802b0a4219dc4e68dc919ba00640c084fd15621adc19a85a7159d2ac65dc86e0939b148427f84b302ae257472d86ef10e62cdc5048eca92ef39f44944677848e024c24c830d1e0e31cc0158521015a328c4a882611bc213940c0817d0cee1cd639a82f28cef091c0498499061a3c1c639802b12a237840be8181015a09845dc82f2848f024c1308033079e0ccc24d8de1026b0384728865c81c307cc0a9827081270384002844706160c3409a8247012612a233ac78905b917ce23c81c6848f1b9c36f84af028e3b5412e8ce081270384185830d06ce04d413085f3048e024a2e0c5af0d361c641798adb0e09091e2238cd7000a1c6411c8b40812717cc5ab80e106160c341b3813504c2091c01480250a5217041858447000a3af42578731177a2d0404986bf0ab117061238025005214a42238ab0848f13fc18b8ca30cee0fa42d785a51cba25dc4e68e79048e19d21f4c007000a1a7c1f485a3023e170474943e9862e24347568335121e0b7400d801d03ca03dc1f48c2904e61b444328b3718823daa57ac69f0b8119de1858447000a19da16ecead05ba293c79f8f4d11562bd44584677895e3aec5de86bb0d7e19da651c515064f146401541c9800e03e42da8327039132167c788fa834f079c142823f04d2069c17741c99bee072400f4b998d362e625abc26101c20014223830b026a17cc5ab4b998a3e1484382863d00552d5e2d4872f16ae0cd4423c01b108d2d5e7c386bf095e2d0633b8bbc956311e475d4675918e236476689048be7038409a84470aa30c34583413581c20c2c2238135095107366708f42838f19d42a8413581c2) (ReplayFast.packedGroup 6 0x71e254839b003e01ac0378405001102f60198289079e007c05e81c7001102f62d680bd080b15c41e484050055125e003856f1c55071e22487a8817b02f424181c6880b18cc7ab41d5852a13fc009890d1cae22cc0b485bb0cb2136446c86a9109e27ac0ea889d15fe35cc10284d11931075626c81d5080a12cc5808733092e277a2bbc4411a6515464588aff11351366220801d09b61e8c6a086671d1e3732202c0f30032007411e898f080a3c8410b8bab0099125e05f85491bd63a5a239c56f0746202a202c733017e277a14ac4ff052a17e45ca80710d52213c4f5890d0bc21b3c36884b304e6254a1b9c09d0aa90a5600984ff00661aa472b884d137a213c4f5890d080a0a2414a83cf003e25a470a807106e6002214ac40502ae11cc24b84b312d212ac66d800900ee0a5224bc6d304e6125c3b680ed001111ce34b86930bb2177430684a70de20a9c138441783ea00da202c56f07460f24202840086e71a4c0af84d916e90a562b8840500550a2621384168027004c485425980ee197441541998ae207cc5ee40a583ea029200ac627068615e2009c5b71516004c14a8885002a17842fa85f9172a24346f086ed113a08ac355884f13d635cc14488b2802b16dc5458013052a0664272801500460dcc7494199910a004c54585b70aee066444e8a4f045622cc355884d137a11cc4428199113a08ac355884d137a2a2c0098577149e22cc2db829509fe096430686f1054e15440dfcde11c2d066654580130aee23dc4868033120a16dc14a86a9109e213442b8a0913d626f44098e5716c228dc37982a7033222cc4cd84b3099a2ccc40a81bf1d2205a407b428980e20a242e746ed9bc2110435c80491d0d11ce37786f30c1a0a9c14a8df708e62dbc34a81f51082175a2bbc03305ba16da14ac5f70736109419684e307a909666fb84ff0aee096470b81d702ae314c76d42599bee378414a855103ae09622bbc4ff051e079c14a8d411aa23d1470b42959bc2055c14a85da8027241453d801286e737d42fa86e6852b127c137410988e6382c14a40238eee1b9a009c013151616dc46c890d004623dc72a86a9109e213442b8a0916c227ac4de881315a21b4c3778a370a6205e431481088047251c4de8a490dde28dc37983730c5210d4011857708e90dce113873308521bb437786f30c1a0a9c3ed83730182146428a8c7b05e920566558bfe8fb72e546e34199931e079c0cc893e88e709ac0ccc26900e211ca092c1990de2065c0d081248ddb17dc01984168c0b15bc40a437388521ccc1b985f906450dce00f80c106e511ce0ab801e882f17dc1cd84dd07a9004e54585b7120a221400980151cad0c764ae8e14802b137c55540138d5221344de890d002600542ad831d0ac2157c24a893a863b064c31486f1054e0aa445981e7050a24fc68d8077172a0f2401540159cae00543788629140e10a442784ff060e05a41e7873306e63cdc0608b95003e0e6c1ea430793d6272c46c8acf09a23bb4074c3bb0d9d005642a896f0dda21f2009c90d11b22274354884f139627ac00986850abe1584102801511ee395456886d308a61cfc13f8de4802b1aa4343855b10aa25bc27f80e90dda125400a810308e615fa102c2811a9503a637884170c1a22cc39981ed055e18140ab837301822f2a00ac5610abe24ea009c8d90d522134524885512de213c50989eb10ae08ac2dd8487151e1bc45038629086a379c3b1874503c21f6c009873f002a09fc0748307040a1b4a009c9eb13962b3c00984d106392a3e376857906822a3a545ca8b120d0b76220847705b92b6e0bf8d6a8047379c21a847500461e1c3db81e305552b3e49c895514a7134c52986d295172414442822f0c3e3974355885512de2a2a547c22b0d5621544b785790af62c8c1f28bec95172af43108c810f0d114626d8cfc840b11441024a55935a27822c2c8711a9e1612518c9ad043d282e0238b32939b246c47d8c1b0cbd270e2208c0693830a9c4e1483989a6134454f45cb93d620942e58b8687b70f6c1f28839103e2af24bbc0990961105e42789eb141209e46b985e1082d25d645588b5117226ec45b46b98882012435c47a980de12aa1aec7450fce0d7220bc7a910e609443788145164d0d761ae835f0766105a2e5c27b04fa09242e58bfe90f31d1c36845cf92a625d42e783a1054a21e475049759a5212bc34b844704de057c00449539c2a12b434b85cf04dd2546143818304d1253641d8b58926f01c46fb893183da28c2415cde115111fe628f8db48fe30b0c750476d83ea34da39aca550de11ae66f0846a8cef111c33ac4ab095201c41cb801e814b01e44b4865d04d612c46f083cf014a0f1427e466b888237846754373879e0dca326c2af12990d1e1a380088b0b27ac5c34557850e2de457943738aaa0dcc2a944d98bb20a9c30689c088b70f3c70a44058c66254a1e7c4dd1de10f261d08c8285bb136c23142618de61bbc0d284b31bc21b4c0b48404838b19746f041818e721e540e241398c3e1fe2070c39d0055024e00e8d92806704d401981390d3a09840498beb0e161af44154093826a00cc2d18093079e116c273844118de04e425880e1065e001403d80a909b613946f0826105ba25440c0817d15b50b762ce85a50b4619d2070c1350066024c1e7845b0882168c335403381c2)) (q (ReplayFast.packedGroup 6 0x246e013801b09ba0e4c7ac478780f61c5456745c5888213941114431867e1e4a03dc07b12150eb60f1878685fb244c740891b0862228a0a5c3f9074d03b627287e480f72e942d98c4d01da004c03d868f0e26317438187070ca2052c68683f91eb101ee5d285b3189a03b4009807b0e26088c0a5c713186e0484259895d1dda0a744a981690c1a121c4598ae70d52215441d884f104a213472e8907162217142e386610cbe0eb41eb814b05fa070a588ce810dda228a03dcba5189a03b40098b1109561a8c6348adf19c201ec5b286e6962303b40098c810db22c42640c0ed00261c4c53b4c798d4631ce165870a98d31a8c166870a98c3009c002839d00f612c2626c0ed002630a638985c28ca3009c0128650977f1c7c67d4ba18c8a2e82521c3cf1b8612a2218c55d0dd90996218835104c9202e2ae8bbe8f830e8440546f78d4630a2076c0ed14e2004a076c0130e3e03b217fc44719a103b64868ba50b6203b437b86a910aa25bc427860d120a22cc72a89eb06ae1b4c13e827b0d9e242452185ed0eae1f0419082ff05f615e2596c23d1ced1bde62680130d461bda582c599047a0a5c76346f78dee004a076c90d174a03b46268b2d0ca200945824b2d974a03b430180331d5a16cc0098b2d057e1c2c34886a9109e27ac76186cf04e612cc5448b33015225c411e82ed026e083a596cba501da2c167568d75104d1bde6d8870a81db24340098ba50b6631346d880ec8ba7074c17640ed88822c1432386f7005631846a08a89165a01d4035839b0b9a174c004801f01da074c0c882e300b531865828647005637840e984b308821aa442789eb0da609cc11b82ed0152087c63c84b0989b2e942d980130576009c35182370e16016c1fc8e0f09623b3c04c8b291a7131064718a99114d30a615d870a983718f415e870890df12144374c1185920024052c4490149302e2558555015200aa603c9c315112fb60548e8e97bb2a2459980af1d1d2f2e4ae86011a0125de1428e34838b07d40e243c987420f244bb89408ceb0e8433a43c9972a0f225dec6a3059a0b2c3fc802a974b2e440094b998e3a29c25c8c71d14e2147c290802b16b318f454e4b578d46375a5a0c6a303da375a597cad9118d071624d81c4964f321448f4af38d46259256ec6a312e52b6648285d511b12b3e35187f90d461c0c630863d1c6d2af606085548c0b0af43024a61858e066400449df8d46362a413cef50fcb11042558e8f08d51196242846486cf15bc1d183668d73006435c47d98d220842302c6a30e090f9615f85210e110c1e22386048027004c487429194c2209a0b8c4e508821b8c36f82910eee0f441e38f4b166504d613a8171168d004e00985b3026a242448589050c2a0f9418347979cae1bba1f2c90512121854090817b1cba241c3cb889d045a1aac591884f10aa21344b789bd157a0f940cf479785361f9217ec2fd0fb21e5a4adc94309d6256c371446f886a2a3a1f2c3e508de277a555c1570ed92a9e2748df50dc12a3e5f38c0a830f062c0c3813a8cab0fe432a4953847a0a6c272895d09d603cc77e47e58e562b1209ac135121d19d640581be826b004c485813512120ed64828615060f395c56e41358026242c48489050c2a2b7400985b11216243448289090c2a14b41ab84ff0cea227411686ab109e215442689eb107626f4183844109b611dc255897108ca04d42f086cf076a1b42183c22d0d56213c4f58b89109a26f442a883b1396144c46c8307040a2a6430e84d10cc625543f28b908ceb004c2d985b10cea11dc4a982dd0eb23a441948a8b808e002233ac90512121854485890d0d5221344de86f1054e213c4f5823d0a2613fc5038675116630b465383068ceb079411e82851a3619d40528f14876b0244330865f02e618741da8cd294330adc71c4a07888e112470349df8de21fec0d080cd0f05254e19682dc928f057c071493f81360274108467581e603bc1e786751de5004e009890e90fb1c9c5624815818e3112337c3430e710dce3378373145d1f6e0598c4c8f531fc4135475d836209aa376c1df0f7918ce0e886331b55199e4be80f11a2117e60a782688b9f000c026449795aa3a6a130cd1916e1004e53d8012817b22c40ef889a80a71424462401380a602f400985ad1cde2b6473940c5854e332a029c0531215016e0f78d6680a7125c22080bd002616b432c8905118e243402988f70d52213c4268857141227ac4de881316c21bcc51b840b04c2016c4598bff04f61b442f084d880b7243405e80130b5a231c32c849700a623dc354884d137a213c4f588571026098422085ce80a7231c482852d067e1aa44278855109a284c3e8896f137a29244c886f3146e2a4c5ec8629054e0d7434286890ec615f439f80ff018a014c02d821b040208cc44e40579942015c50c45cf8b9e16b42bb45cf826a31bc3ae8b9489b300cc6994497921602f400989050b5a231c46c86a9109a29242ea440589a632a214ac1d9047a1ccc4c782ee817b02f4485428988b2114c0208aa6817b004c2d680bd1e5507563068a44838f03cc75f40bd89fe004c2d680bd0bc219b433785f9172a075448688d9038e1aa46b188f683ab11046f0882b095202546378b32838f0f3c5d240bd852a13fc0ea8497017a11046f081c7105502f614a81d5092e13fc00980bd1cad) (ReplayFast.packedGroup 6 0xbac7b846338dba387a02ec1f700b915062a086328793147c1e441a78562069a1a3ce0f068d1e36230878c8c4315743104a518c8e2982521c51d177d286e3528f8284ab077c12a47ad8f5a35024cfc0b31e2525ce21b8c1292db1a8c711494d846e392a448c6a31ab5222e3508dba90fb08ac63f48598ae22f323fec71d18351fde1188ed28fdb0fec1a747c38d3e38221cfc029073d1efe35087fc84bb0974692430b8616338a3a8c18f1a0504164aa8a9f1272041439b46bf83be13243df8afe820b1864082857a8d77185c49c468b878e181a04ac0950e4a01ec4d9422389be088c36f46898d062e7c215439196020e422e5c69b0e321b0a2e1cf7718e9025604a807b08dd152e398847d181d11be39889b2885b1a7c4f2414383b205040a180d31bbe03ec17b818d0a95025652888f7012a24121e6c92d1cd211ba04ac90d012a243c46c83cb89922dfc72b87ec812b08e434f807b133d0136016809500990e460ee868912da08420c3c68b0e9e2242093c3d307961a0a054c29901461f6203dc07b0152049c2208b4f09ca1aec2338a8908c6025401989430f19049e03d80a9024e1c340c384df04460e420c3c07b030e049c2d780a90e1a1a6c1218334830f0f342da8127015201ec3868beb167a1a6c1f48a7f18ba170c15f8d0d07f20fcc0c3895d0dba062421686bf001a0ddc53e844718c110b606182f6879b02a403d81270e1a2fac34d89731b610cd623f86c4830f1c345f586df16ca061a111cac509be31744eb8979079a3cb47ac412780f602a4093823b044601ec09385af066a196405489051b8a2a8a093c335024e10b2293c7230f8510b632c8373916622741b6c16b121d0cd603d83350b56242219ac07b066a16a44844335815201ec2da8721066a21f426f83730dbd0cd6749812780f6049c05442238e46137c5038222843321cc40f8a1b0af5061e7448f5881930fa4392823f18ba0a6c519895d031a374c064820e824f079411a83e90e4a28cc1e98d09031a2572064c02f009902a60548904816f0bc417b82b703b502a603d80c9024e02dc2d780a914a23a4a054c4db05ba0db442c87a30152209a05bc187024e02dc03d82191212231c4878e5716fe23dc5508af7111621ca10cc44109b627ec4138c6f028d049e093818794a201ea093c07b024e16bc05b8187121a0cd44594187885a049c10c81870a4e0f3a19acead121e3c7448389090b96231a0c3c42d00f6049c2d7821914860cd40c3442d80f62cc40934351856e087a10ccd4100f616bc05b87670ea208ec34f8731140e290c66d842d1432302a0c3c35109661fdc05b807b129a16bc11d869f09c20f3c39881d3144a003c50385451c960bdc17a818705720864086802b0d3231842b9494d94ba16d23fbc0b700f625342d787f6929b3ab448686cf10ce242446388f7129a241a5cdc9250c2a24b25bfc9090c2a243a2a1c0271eb5149e34986970892111c004810d02aa3d721a8c07b024e08ec34f85af096603245bf83cf09c21cc40e986c50a8615140078a07009e392c17a82f70a4e0a9c15c818f030e0d440158ba901fe08645cd80090d3200dc306855b00c215ec40e89cb0f4e31044598a3d11392dfe03d8b318b5e02dc3a8491b87a6182a3a8c90d0ea2243a093c07b047202dc2da807b0d3e1fdc23e81268fef03247494527860e31841a94469847e2cc2064c1e500f61a7c0648441016e246c34c84690c0600cc35c85270ae603744cc452798c236c43c4446983ca1a7c22085270fee2edc2d78f3316fe1aec545846896ff1a7c5fb8bea9237079411a869f0882246c301803316fe11ec704846308d2138c7488d1096ff246c3018033154627ee22084db08f2118a48dc1e5046a1a7c22085270fee2edc2d78f330012208650580471bc203cc55245cb8aba2ec440e896f13d6209443a8b8718ce171a064c90d123602dc03d8b7f0c06397401989fb1166242446c8907121e254c21a873118d216bc4638e73067e207406487930b962082634c5b508fa27724fdc07b0d3627ec38b87030ca234344c583f307f231a412081e5140e1a6469d84a898d316d423e8dfa97ef1c0c32282cd0c9e26625bfc07b16fe246c120869f03ca281c29386990ade0024521897d165a03cc021801e9487006c00e839b09ba290c7ac4b7f97ee01ea48dc90d123601ec4878a518e3229c248dc0b700f61d442d78bf70be51d46463890911b223dc72a8e570ea117ce484890711ee39545bf8aba84c3034c67b40b7920a01ec1308a51121e243403d8261016e17cc2208a510b56246c4594c4d88821fda48dca4f0fef1a7c48d40b780f616a413087f70b56231c46c88b3110a313444e81df016d31362d58bf78d3e08d448d8449088e35ec67b80d30011292e19f8a4a97db16a4573c47f144928c60f28a30923708d448d47f780f616a446388b311ee395472b8ad90fea1fdc4f5881110e62d844cd491b8a4e1e1e0f28d1084c3241448d878700f616a448789071cae098248dc78700f616a448d85f315ce24122f9c44109b61e8c23c85f317da119a588c789114d2b9e46382390d3e39744a98a45103a236421a8bf70ff5246e48d8acf856e3bfa48dc9050f0e246c03d83ab0b5616a411c869f1cba243c46c8907116639cc21a881d08e22f9c0ee889d12fa35f44cc48a99b6e22a24a9ce6f121d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2e1d0864113110b865bd8a1f1316164a0b1c1b90ca5029624f83cb014a01042ce869d0b7e058c31b83fd0b220d3408d800882c701042ce869d0e5e058c0f98a83005601dc13586c305c202d20b1c72f07960294020859d0d3a156c00484470cee024c0b18b7b00560d240e8863904b519de25484ab00ee2dec18780088ab702945e68b95001201c470789d8893f010431980a5177e19dc2ad849f16f12fb676a82ee927b0d3449e4bbf8b7e01022adc55b008218cc5bccb79121d2eee0f389848ab719dc02086330ab62f32319c6330e4a27da33bc04112d22eec33b8bed1b592de62f9890c87df0ff45bc8df707aa0fcc1f785908e4f0fe41fa87268cef010433b844712d236b233bc969008212a42558077181600ac33b8dbf1cc6002233bc09517ee19dc1878287177e09a478486030ed1302e4b48d411c2a0a1c5b7800897ef1c946c4449f973a127c2ad4bed8052009c22380e109512f365aa8bcb998e00aa0dbc5970b2206dc3294bbf8d3a16940898596833306645dec64300552eee02089690b7d2ea62c9811901b23cd401545398d3a31b429c80d91e692e9e7878040893f13a46fa895d09d6250c0ab849e96f7165c3278590958b0fe41fa859087fb164c1fe85969547007426e8e14946b15742e3476d8eba1db46de4a0783ea28d2020caa30d4e29ec02042e78e5a075c1e7855509520b9c56241438b56003c0a142198d1e32bc255409592d205640a78a068083010404a85150a32086444e4b558d0e01dc0528b7500111a1e01280270d0d2cc63918ba6965f0ad43834af78dc60a743458ba8813b074415b809c95df2bbc367440184861cbc2d586c282c7009c0128077001210040b183c5054918ce39286331b11073e0e7811102811d763ae826e95eb266450f878895ab12c46cc84aa8317062c07e495b831e25ea3eec95b0fb9127e24f8f0c813b0bd4177809d01852b1634786c2954f243c5bf8aa095471a9c0648a7b8d3e299611c89fc947328e45134a5192d2281e33b80088d7f1afc01549f595b603dc0c5876c92f7182c48d897a92071484608449f893e09b2428c65d02c5210654c873d098e00023f0c2c90e0d132e26580b9817214ca0fcc1f915851f7e56a87648fbb2a9c36f46bf85921afa374c02b0bab17540fa807918191afe03b8b75004a14846088687874610022eac64702ba29442b783a30bbd156e049891a87971c845e58cfe86a31a7c0f6821f1b1a089210ec6f30dde0a9c3068198843308fc398869f197607944d6821d0a7a32c401540c98192242a0c3c71d030e1fe46ed8db11661061e38e8ac4819324140c380c90fba24340c3889d06a2156c1e540c9920a227406483510ab6025427f83cb125a2e6c10c86ee8797236447b83cb121d156e3978bed136515062d4847e86a3025428f85210e321a6c15d8af506a200aa1c8c2410b5e1b0a1acc9cb13d60e443fd4351836e1c120c3c90b00832bdc02081871166145c28a851909fe0d44015891906b226c40b5435980561cc40e88239056e39742a082f486a31f7434388d9121e156c1a8800f03ee243446382790baa1fd4509895f06b222122adc73108fa156c0b585c3848616bc36443518d0a242458a88c6830f241457b80410a2a146427f8187115a00ac52e88ab067e38840ee8350830f2bdc02085150a32061c26f87230dbe1b8c0c78dc514f631743458f7300560d4634f823906a1061e0ef8af7008213fc46c8187086a1f7c3f085d514ba23422adc5a90ab5061e28a851709fe23642e186e9030e16bc35f46e98e6213fc0c382430d9211f435fc1df086a214419f8e611546234a0c3c27903be07dc0b58669030d170e46c81df086a1f7c3f085d50b8616a446345c38ab610d43ef87e1165d156e23e84291992003437443598b56050e121814319910cd639685a908522992020caf700821f7419a88db116a170c48b43358fba22cc34283350aba1afc46c8bbb1d8215842af86870ab613fc0fb8a4f04860d6447d869f0eca281c34c81ef1082066a1acc1f718ee24b44928b9b162a1bbc4398359166e131c0008f228d7f07dc5be43358aba1a6c28f85210e320cd435f87dd9b8a397219ac335116d1afe34d87190d7e157401582bd0e0a191c48f8b2718e91afe73f83359b1600aa12dc68116aa19ea020caf709fe0cd447c88db116a10d40ef8bbd12322f9c3ee87df101e21c4432874d00821afc12d899b122d1afe6e28a7b12222aec489433595ee0cd445943cd8d3e27d219ac8d9177a2dec27f81f7079a1c9434f833506e50f3621a83cd0d7e23f45518902879b2e6c1e64bbd8a42147c5d04ba9895e2b7c6704ba18e321a6c6d887050c9e08e410d4b7b94f62e8472988ad11623cc45bd88bf152e1fa44de87bd0d3e08e451381dd19292e860fb8b7b16f91afe21a86be96fb1cbc68a8a4e96f7147c290802b0d360af459ec715166318f4382433584760cd44fac5af13e92c0638a8d14887b10f41a0885095ef02544854ac98c8e00aa562cbbd0e0d010602084cb08a92a8e30a8a8e8b0b178c2c24a89994e341a53fc6eb1d3d24d603a893494c31a7c72349a3934603ea319c63316f91c9e3528ac889e71c9c72284f31bfd050e3998142882f01e420b49c38d46089249acba11269268e5bd8da282931bac0a443438686268a36ec4e51385155e0f9855685d7) (ReplayFast.packedGroup 6 0xb3e31f8b730ad237843e08e051c6d091e0b3863f0ad20714350839d0a3e14846ed883f048e0b3c184849e859f18fc2b482cf07460d3c4d28a1f035e331433685d8859f15a41f78bb903623312123c6a10a3e148416781670ad218fc41f8ddb038a0e742208247069e162c00283a3108e156a123c6a112922dea0b3c7eb038a1a84220816709b612a46378bdd1b95059e22d87eb038a1a841ce8441103212cc27281670cea3ccc5318b390c1a18d43b689e105cd059e40c84e50966059c3068635048d0b9e75686a9109e21544f5883b1b5e209a123c39d1d5a0b9a0b3c81909ca3784259845b0fd6071435087030e3a1a8438582a70e060e7422086031c0a0afc16a82d905b6091c015852302ce3654004856d1589059e001883d02cd148e2918ac50d2a3b1c414890a8a4711042588d9500c220842918829921a155e3a38dae85cf20a435482e688b71fac3508b49073a116c25984e509b63ab42ab860d0eda1aa4414c84f10aa27ac41d86cf104f24944808ab711a1155e3f586f688b71fac0e284410956206422d871f0aad206622087eb095231bc1ce8d328aaf1a842ab870708cb02bc015445b804a209a184c4410ad6116c59c8f4b061211923f5c7eb1bb61fb638e85388fd70e7428b84ff0c660e7428b81c508821da43c68ee48d8739644584633896613947568633119e23fc4918803125118ce354884f13d61b3c49289010e922342291c5231251162e22087ed06120c3c7a58b8489b3011c13741c5838a0962123c56b127a00aa0e2c6c3048e1a84220851f0a420b3c26c8de10932162c01582c7038a00222c5c6350ad6267c6ed89f3029e072c33681bb0066162c18a44d98d42148428f85170d86091c015839d08822d4433684d8848f096428f86c3073a16e43f58ea70c66091a3f5c5210a3e00ac1ce851708820b1c6998de109c6126c0a782a48d871b0c12cc1b715e60b140f6864904b200aa3b6cead05cf233c47f892305ce24a2361c5210a3e1a84015864b023a1b0c2c94769873a145c2bb449f8a3e148424f426f83ce098c146817f04dd1b0e2ca856b0fd91b0631a89808d0f0b2c623467783de398a0b3c1671db519d61848f328c87110428f8645074219d4258856f1dad18ce690803284db33d413645578a3e288a29cc2bd02c90e7638c839d0a3e29c21cec39d0d2a128c38c869b00560af4382864f1b3d0e7634d839d088207bc34c439d8d361d94251869b088214e428f8009073a20646ca453989462e82253c69b057608e458744a38e32148415f8bea893f0d3c5bd449d822a08ec6e8445b958a0c3c5bd44198d3a169408a823b1b82165c4c5821a87df190c2ef43cb896212a404c8c608663010434e804f0662148440c4331809e010434e8719056a20640b28bc6859f001c015834f0c962f3a159c2c702c90976325800906922ce20dbc2c7111506a608e8594809f010402785690ada15ac34a82af0472286c0048079034d013e020804f02c7167407cc72f13650296012800903ea069a027c04f014a01dc05980f916ea058a07cc04f014a02cc0208677004a009c329869d000e07cc0db8829175102960278041014a03e42238449035200241e585288353128c2238697008214541678e0e81f3010402780a51b8a03e40d482b304ba00aa173c411164109766e282b30b4a0fdc1ff8b9d0f82177c42d897b055e07b411c825f17d906a634e82d70a5103e60208dc50a2a0acc01540a5808202941578632814b013c02080a50d2e111c22484a300120b3c28a8b78814b010422d8b79008202942d28bbb01f2180c2d1804f0a2a00ac158876904ba00241a781a9140d09761e78041009e145401582b10e62029430180331d5a13fc173830f095e01c400f83d50a7e127c12e82f3121206f44838835121d0b9e15881a9062a035625283970549029602780410d3a0b5c01582e1014a035434b8f8a81ab010422d80410d3a013c16b82e10056029450380d516f60024294830f0e620b9c179853d0d810b9e020869d1bee13743f584ae85af0fec1ff8590859f1a74015815904e20b840dc85a31d5d0ace663864302ba177c25283a312b61db20d4c1af036631b20d3c85104e103560d681a90b2502960d781b30b25013e0528041009e15b42b586950d261cc44fb800900f225a44fa84e1175e3672027c0a500821a7402780d50b3a1cb431b8421158a0b9c34040d58082029402780d51662058c0038ba7059e218c30182af05ae0acc6fb81a685af12741e742cf8e6207cc00380410d3a0ff436186c101a6036423e83310c060fbc16782d7032209bc1e780710566007a1f7c3fd01a62b142ab83cf07dd0ace1c98418834f07cc134826b02a601c42538419003d058e7078b0681ab0f2c1d086410f82383c1e784a8809f0294020869d009e16743968677000e1b0423e834f158d013e0528041009e19dc003873113ee058c2d1834f036e00ac5cb81a7031603520dbc1f3000e000c01282b30ca614e20b1c69d036e1b0423e834e81ab07cc06980d518da058c13446779c1e2e9a24fc9850081066662f890e809f0104052804f16621fc40cc445b83e6398a0cccb550331013e7078041014a2cc4551845b009e127c4b48aab00561d44663455b80120e8c421404f88b600640208bbb0d0e00240278416893f00241d1802b0c86210a052c2af0149)) (q (ReplayFast.packedGroup 6 0x1a646fb8dcf02de089469a8153023d05c606a8258820b05142e440d7888203542558071095225a40258eb315e503561ce80d51215008e0118b650c0e2ca412e40d58a42147c015806101aa1bf408286ff0a42147c220864b02e206cc194832d16c6035c13284ae81af2b7c00481e90d32035c0e6828f02b106ce06a80610dfa0414354884f036612cc42241b382e20e7403080d50dfa192c29086b9018606b43808441166625dc7a583c1042a053c11e82f482e3035403086fd0e0205c40828ab11d5505c606a81b300c21bf4082870102e2281c755417181aa018437e81050a42147c0b88329065a00247558df702b105c606a80610dfa041475580d503661c04599897104d9041627281710dbe1b8c082818f0c0d035606a84e504cb12cc54641138d42044a12ec0230eee377206aca2d01a908561878bc083eb0ee41d985308227169c089825d0ada164a0dfc2cb1c71066e45e86ed114d05f61a4831481ab03541338eaa82cf00140018441166600bc0b3857312cd059e3508686829f16cc68240d58a42147c0158a2d0d460354220814f092e018428f85211bee05640048329126e012a0a7c0d500c20cb400e801b0882125c33540d5858e148428f80610d422e2c06a8167074e37dc0a74167803a268c5cb800903ea01e4503875d035e2d6a06ac44106520d242b5859b062a06bc06a414f9a520564004410588820cb41e386dd095d01861ce890b0882053c03084db020a35043d1816700ea0024678810500c211040a784db1a823ccc6034167820a018422084db02ce06fc0a7416780c2053c26d844112821ba2035cc53088200a41d083cb0012176c0cd804719ba0852030c14f00c218bc0b3839d174a04142208265004e0ab4385868d00d6139c6f084e3172a10ac0be85d880d7350425484ab073601ac5ca8f52855b0b34132c14f00c2110413283c90d1a1c743fc4265861201820dfcd411e661f92030c061037e0cac132802b020a053c22086a30dee079425b8bb71df600242e880750961071632283a11312190a030c1bf038a041422086eb06a60f0c354884f13d61e9c4868325119a231444a88ab195a2bfc3d884b30956018451e8255033a0ab2192c60d089a22cc47b89090d52213c4f58cab10aa25bc3e8883b0822197c2f6833f1b0e0c941ad43c382ce2412132c105029e059c220894107420f2c271826486a7041437b41c5820a053c22084e5095612a40e2806b00ea31bc025c04b166506fe1958105029e06fc1a982b5050e2d545b7864300550d4e27285fd16310cae082814f048f191c37b41c5888213940768d411e65041628b851f02ce0e740828ddb038a248c5d28246838b0e7408288cf0a2e23fc2088167122a053c6ed85d511760cfc0c981c9125213fc220832b06b60c5c69984b31bc212640e2880286571f343e589eb132235846564325994e0c92152c55f087904160a78e3d020907263898bee838b17847b34105945a148428f802b118e13fc28b81c9029e0714133825b0d52213c4f582bd0c8e041415287690966212a152c8530d5221544268a4912de0cfc54986850afa1a8c07f876704490416354885710262134524885512de213c4f588b11172224c205833f13222a4c5ec87730c2e1a145c4810484b71aa442b881310aa1f4448088d1124a0cfc2088d8106bd07261ce851702ce148428f84ff029e110446488f9122600ac3a484110326175425986a904ce22d442788551412245c4f587d116c213346538d33062e0d6c19d8956838b148428f86e882fb05f433e414f838a053c2e041c584b60e740e481671722071212dc1c9029e059c1ce85c50e1e096a12fc44109ca12a4255807104be2bcc1628d131d661b7212dc8cf122a248c48e88ff08221394220833f1762208c3e9835b062e34ca0e4c353054a138c4c784e50656059c0a7807b1bc212cc22081c90ffa1c740eb86890bc20634775825b0c1a18ec01582bf05de089c357884f10aa27ac4b786cf148d096e38e868104b60f941f68d9486a7053c5cc82a509ca059c19584b312ea3adc3a38e9886570e740b3814f054a3784271832b09ca12cc0e4c1c91d6d0cae15a8ba50e3a075c38487070c761a4421589510d050a96220814f09520a9475986f684bf097c4bf86e6861b1c4c2e2414f829e145c290851f0613059c1ce8ba50056091e31e871d03a2096a0acc1f3005605647518268838b247449189290bc6091a0a7c14f0a2e059c1ce826703890a961ce857684cf1c4c61b414f873a145c27f8633073a059c28b814f0df215dc13381c4829f0e740b3899f0a2e053c34a8ddb0ed20c5c186857302b209a413982a51036242c35482e7909e27ac76142a5829e1da469089aa829f0e740b3899f0a2e053c30686fd0ed2099c75682470d52215441d89cd120a24244dd88c684cf1dac371414f873a059c28b814f038b3ab412386a910aa25bc4828909118e2ec4483414f829e390c0388b631a520e740b3851708821a646de83c304ce376c19585e10c0e06240dd80ff038a091e467891d11fe248c6938914838b1aa442a896f120a24240cf8906829f376c1ce85170882059c28f8353029e1a6424b8dbc829f110418a84a5072e0a940a7886f003d059e2208167038a136c28b87a3128235045b980af069e287c4d241c582ce0714220824716e61eb47998b7317ba) (ReplayFast.packedGroup 6 0x1ae48e892911c223fc4918d2d13d601aa025cb59009501ee427885713d6204c368853504e63082025c0a100460af427f809501aa012c47e8dd900f5012e02588fb164e01ee3548061909e215c4e58b4480971aa44278855109a27ac4b7804b00c2157447c8d2d122d01864f58435145a066c696807a809727ac21a80611a5a012c48b40d5814200b438982bd0a42147c351860505fe193c0d6821b14ee31741758af70ea20bca016c713057a0a2c01686e28143242c35480950f7e1fb442789eb1d5a243456888f6812b008c46c407b91361bb445840798c561aba03ac4350d52213c1d687fa80df1a840f2868680d72074025406191f216242ae87fb01fe07744e1404b833e03fc3518b3a806f1adc46f402d92ba126c149402380c2008c01685170e361142016c0231c7a00b45cc8022805b0e74030802300d600b428f8521005600dc02580231bc2072c030863d0d460b2c3ef811d0b2a06ec1b181830cf9012e01b8b6300c20cb4011851f0a4200b4015863d073a01ac721804b00de007c0e5871d0d020dac7c3406b8b3e2e9201bc0230a3e1484015863d073a01ac2738de103961fb401b406b805a147c29081670055012e002802300c234a41d38425078e3c92016c5210a3e00ac0258ddb005a1ae429080c3004601ac6f081cb0e3a0af414b82f280d700b4599844100d63d2c77b802f06260022035c2c703ce1a8c10f8225041206bc134402d8a42147c015802d009701841948009005f1a8c165811703de0892016cddb004618f4030839d088200b42738de10932072c0178037974a1c7415e867b0ea238d2017c5bf02fa29a408c8008805b008c0258b330e3a074415e80a0804700bc28b80610f4611dc011802d0eb1008e0118441005e145c26d8d41026100be0118061088201ec196802f006e02540f580470392035403a80791b5200ac5d5864500d6378203cc06100f60cb40178095004600dc0e480750c8e01e4070407580ea182a01bc02f00c201ec19680230882147c290809503d6011c0158647006e1294037801f17c201d60c7818d15c100be01780950046110406d80750ded036e01780da81c324d47a8882a81ab175407640798d1a31ca017c0230a3e0254290802b0baa13fc03d839d00f200bc48586a9109e27ac5098905116607c4070890911ee227448688851956077c1158d7304f217b41528c86805f147c290802b0c8e018422086a10ad2258441f802f08ce0d941b78590812b008c03d806106521104098407b804601841ce809501aa378427182cf022201ec00281eb008e038c078810b026619140354133885e0d540a7410b808e3d7a078c7511bb9038e220841680f701840888023012a035416784e31bc20e7422080f100f6042c217813306ea117407141339a7a3bda071c30706f2053c00480f30ae207a40aa82130266038a078c4e50046175407840758c8a00ac03a84b10ba2044e351876482230354088839d09ca12cc089413180121a8c25b41139cd6213c4f588b310962432088c023012a035406d84e501d9042e01383a11b2903c601180ed838a1afa06dc2470045035604a80230882350406a8a0b19e2002206acc07012b0e7428f809509c610bc01180611bb6191c41f86950ad234f4070814e812b0254011844101aa036c35c8a0b16663d2c1d1839b0782085400f85210a3e008c030839d029e00ac00481510ae207a408540e18222224200cc01b0032210c30583a31ec1036e6ed86a30046191c06a809508822ccc7a5821507820e8c030839d00f2148428f814f01b600bc0df40db88822ccc4b8804b01b6002206acddb012a035206dc01912f63d5a06ac0230c7e15a43508061073a11042318b3312c23d2c01783a30012044c06d8848812b148428f86e9004501e60e4802380c2110401184db0a2e11dc2548079169a1074741407980460b740304023873a242c030809501aa01e407080ed065a008c1328ead088212a41c086a9109e2094483890910162412076c4410d420794076869880471e3422084e5095612a478f8022812b038403c80d508821a8c37b81e50d3203b404a87df0ca2138c6ca8313029503b637b86a308823814324856b0b1a2b542328224812b0e740768ead00f2018407080d5088212a42558a0b0fca2ccc1c083c1004e035c34886a9109e27ac41280f11d8609cc04a8d91029d025611e8b05041e03bc04a40f1923e2494405891681db038403c80d50882139425580ed01e21a8c06b40f18882139450586a10b7e2b4a070c39d1216038403c8eaa81c3035418640d78ca202bc3854095872e002203cc0d701aa018404a8329065a03846f0846104de098c03c8f4681c30184196828f03ce110477780f11ee9025606b80951bc2138c09880e100f21362098c1e7051a03c60a9894481c3035c0f380951bc20a34070816f073a03540b8806100560d1c004868d062225941f981c7029d038616385f8812b06cc301839d01aa035c0b8806103ce110425484ab14160f0403b8159003a0a3404a80e10012052c1d3815301e225941fa8d0b03221a340a781311eb9025604a8c3482b31104255807709522ccc2cc839314a20a140ac41b381aa097a0b8c1e708821a840db8d6f0ada15ac0b8896512061924015417189ca282c004416f859201dc32e40d781ae138c6f080d5088205c435181ed058a))) (q (q (ReplayFast.packedGroup 6 0x28ac69842cb927e030a164c437187a114c6a4803d129d0b1e31482a90de10afe3998abc857b157c61242ad831a03da152c69719e50a863208bbc826f04dc17b42938e4a2792023c1e502620f441e98047047a0a4c003856d1c0e3472023c047088a11aa149c1e502620f441e380090ad6110c18a834d051f1a944d68b66826308f45eb898f02610a361e8846a84df1214236426d8bee109c33c42678d4a04542d0824c84cb238425f88f084c718e431b802a84bf15542a984290905097635289d484b71cac4eb82f0819315a431b871d0d4203246b283f71cf638444c3425986962f0a126c5690919091e38c89b2843310dc6cb42158e76316c17d845684271bbc0d286f2841316742d2816a83eb10dc6f741398a1e04e20f5c23f13a507a61e8846283bb249c49089191a4e234a0e6c70d047e039c14d84691abe073423e85b4839b07341788beb013e2f4a0e6c2bf057a335417b818903b5072e15086e0838b07d422941c188ee1d520dfc1d90b5a25620ddc43b0a1e2c520dbcb3712e506d615d821a823311ec08c41b388fa16a43aa41b188462ed20d3c7291745067e47284c91259066e6af80e716ca04220c8c6d70d51061e398847d0b85060e30a81730a121a1458a41739a5e29120b8c90f02df0064474416782363742087c693088e1124004810f1811056621a88d682a7143c5ef41518b3a1cb4216414f8cd200640a0414b987a24320a0c43516d104fe2ce869d134104ce36786d30762020c6f441319d8e007a08cc72f141d02e625d80b8822f20144798901096a238a089c039105d04460a0813f03a603ea085c525003214a2084c3d309f5004e00c80128203263c720801e81db03bc086813e81cf0a6c39286e081c306240c782f281931a8459a40198032145c2e040958d462cba03dc5ed0f5d01ae31e8604803301ac2518018805b0c3c1a7402391be00dc590401980f601ac0118041005a0064511802a80f71c64035c019004601ac04a807b01920aec5b940d5994e20e4544407b80f6025401186a305761aa442789eb11b222cc47b890d09922bfc050c9e111390256035802d0032025435182c518ca2d54015409580d600b400c8095058a07b46328e0b021200ac4ae839b00ee12b204ac68f0d221f7418e86fb1c1501ae011807b012a23fc4708929099201ac06488bb021631d4452406b812a01ec016801900460ad4050891500d6061c38e868f0e1218ec073802a8143006415a802d0d421c2c383864901a90256011807b0032121c04a86a3057629c4385871d0c1a028421a8e5d01c21aa407f884f0ff6077411240e19cba1aa4427885513d625bc2bd80e081cf01dc10c8ad5072e12c204ac02d003229c437b864901aa039c04a80ed0202042e15d86a113c1040626480e30aad03c608a8ccc81db00b400c8a7101aa0aec35089e1116202f444d82790299035606a802a81cf01ec48640d585761a840f6807701aa069c08d8b5a81c71a845a440db8ada20ba06ac077059209aa050c8d70142238a03ac5e703821982037c0770ffe069a016c02300de00b4020406f8032008c03d802d00de245406485d5058e1ff4035406f80321ff400c82470046006403d802d01aa121c06d80e7032631e4306807501c622e403786a881c710d4354884f10aa272c4f5883b01da23ec7b588b7195601842078ca701c503b641289eb0aba34b42f18471170e09344584075923e249403a88bc81cf091c0708865141239b206dc8d711c61ff412380a081ab035400c87fc81ab01ec2ea80db01a9038e283895681c323e448989171a5a244206dc8f7120e2424354884f13d634b448640d580f600642ea802d0046121c46b88e30ffa028646e88db11be1aa42f1860f109e21544f58825107625bc5848ee31016198432f8d87099a133c0b983d70ea501ee00c8b0a80df0094014802300de213203ac6a910aa25bc2ae807515d101be17e86a318f20b2c0f28dd480970f0471f402d9c0a00666ed802d0096008c020806f198a1c3434d8b3d0ad2191c2ea85210a3e047463885930b461af41a7811312da0e8c23980191e0e246c7b9406f804601042b4869b0c8e148428f81b503620b844d285df0b46366a025c02d00de1754011804b019213fc03d80a100c21aa2050c4ff005a008c614804b0baa0324037807b086a191c54e8917117a1aa4427825b06ae28b445381df0ff61aa442789cb109a29245ef83410ac2210203dc647153a30a42ea88f9120222c447e86a9109e21344f58a1314922f7c1a08a2d13621b0c2a8889b110617b436684d30456321a037c02d0baa008c02580c91852064c27f88d711b6238c456806f11be1aa44278855109a27ac4b78a49195a19bc23a8685155e15f44d8810110fd01be011802d0baa30a4471804b11ae032415e864709fe1c740e88ba50cf61a042f0840300f61aa2025c023005a30a415e85d509fe012c47f88e11252132408e88691e0207947978960809701bc01685690c8e13fc6388337009501be01685690fda008c61482bd0c8e175427f88d711be238c45686a9109e21344f58a13149232b408e8c71066e11d4557806f1362086c44b887f044e039c4c9406189920182025c62b0d5100b6011802d00821c6429c402d857a147c01180a100962454064802d00d618f438e81d1174a061c5c1867b0d2237dc4a88f6f0f51) (ReplayFast.packedGroup 6 0x102e214847d0e5a11243d28a7d0a9d052611b84191c3501be365835700de1abc16881150d960b44113840b10b901be352885d109a26f437886ef054e0f740378149110a08dc08a840b801e3922037c1ed00dd052635388b30292295444e4403861a3b8448543f18cf62e7c32b430d8d960c3416881f70a5a102c00c869b07e2100c474440b861a07dc2968a4e861b0c3442e440391ee12e444e827903be217420188c702321fbc46c440383be10ec4838905196e11c43fa43f190ba1784527859d0e2a14e431a86c113e619e416683f1005507c60b1885c828721740f8859d028507c61d588d9008223a44828e5d10ba08e45e288c703e2243c4a981f483e31a7c11c88d910ba28b40f88401113a102c4594057920e17a42f586af141223dc5b08a9f10ae204c4268a49137a21742f083d900ae117448784030e3a29b220ac50917ca006448743d9920e17a42f5885d0cb22d8400b8a9f0fce117420a83d9142e32cc0b8445d920e14c425c88e90032243c3118aa087ab1ccc1318c9707a9050e42e87330d3a111c0a18bf1118d050e46c885d02a2227434e83570286102c20dca651165102e44286cb05a210d448385e90bd604ac13c81df11d2257c3f780190f321e74269890f12aa2804502830087ab098c01581d10cf5015e72b88f70d5e213442b8a09137a204c5b0840b00ae318c1ea40579cae1abc1de8857102621344de88550fa2133c02b83d58d5e21344de838d84260d6648385eb12ad0c1e1ac87f485a32214114889d045e242c1138ead0bc21e2415bc2b7057200ac39783071dce1a7c0f284731a8a2ae41c6897d1af60b4420d845d08be3a2c1ea44738d3e04fc0f2801d0ccd11b6399898f05e20bbc06081d7003d11a62cf841f0cf1119638e8635056a2e2a22dc68d17f9115e792825c88a328dc3138c1c888b1aa44f68204867b189c19e40fb893a11140f781e5001e03ea224c47914390f262b483c8888f11e44f342d783ca1a7433b86990ad62a2a0a3c3c91a820e8c16b8146888b106424e435d8a2627fa179c621067e1f343fa899d06b901ae388806a828f051c08542c183b210a42d681bf0d0617d43008a2f0c120afc06083ff0fb6260c179406b8d4601aa01ec4d3007a2a42074c6af109e27ac26880e9058110f612e8706885f1fa442f84550daa238a1b7c36f113d02a61b280a88273157409c442b803216020e6c3650399108e3538148832313240c840d78162035a0eec1dd0025029603980a4883b18fc3f94419925e1d9a03ecdc5009d01b6221807c801301b4004406780ce0022039c073001100d601a8008806300c4004407d888a0022002c00500f9000e001807c882f220425f887e87eb09742e043f38e3e0fbe4ef834687db12f422a43e587ca23d21f4c9131aa623321f2c8ef11d6239c5ed88c287af1c5c34d8beb0e0a191c12e41ab85ee06ac17843cb964a245a1e4c6a50eca12dc004415b8056056c1f743c3886a28021e0c02b0c8229321d9c3d305e20bbc04f8189003d0cae296832a875b357c1e986e087031a3434a822101ba34420d5c1ab1c49022604480910a650b6e637885319d2175a054c0a919b107c66bf82c50e2e2fac3b0851d0a36193a0eec5b505b607c40278603070216bc0198019009e27ec47b8ead03b90e0611d804f03e23ab416d8019070223dc34f86c708f607760ee88c7073b24240c18904870307c423c8d6c85b707c434e85a5070211ec007839d0ebe090416d43a78d2a2cac2df42db950a0b6c5b3439d83e20c3e1c0847b001e169434e830e81f7169411d80fa83e3010434e840103e10e46664814308fd03ee13b80fb15090c3e11d811504ee2a1418780fb830a03ea0f8c391008207c424e4391808216fc2d28019083228a401380250ca5013e02784e909be25741f4872513ae062411c80ab85ee0bbc0558cd4870308ec5f9418b822a1652027c18b08920d941c080410d3a006402783e90e4a2d9437189d712f23dcc34c822393661a742c182390441062e1b2838100821a7400c804f072216fc1f4872513ee2d943718a331ee6062c34c844700120e742d18ae70d32111c1118ca30a2a2f44757439d8e4a26ca1c8c3e906ca0f1c303818f19cd0e061c08725169d0e062728bf686f30b145f5409583da0b1404a870507fe19445ab43758c8a2b221b2c9f106c90dbe4548b0c86cb236411c83650e420dd437086df19720dba1bac5ff0ce2275c508436f889a1c84512854106c901ae435836f00d638da14fc29f145d0dbe661825d19190dae015810b0c7a26021b2c72113650d8e34d871915f90276012809c86b701ac1a343558cfa0b9433c435386261c121a7c22d10f50d1e3518a7114860d1a066c5610ff603342be434d85361cac37241098dc6042437040a98e4a0a6c5f480e7187217f405443478a3600aa1a0c35708fd0cae195850111dd0cae00c8e64864b1b7c60a86e08087010c004425d8a36097218ecbeb0e0a0c56328831387fe042a188c73113c902a6051823f01520e44501425d8a3a00aa088c1110ece38ca088c11504ba168435281150ad6165c1a48007022a168411b800f02210c3e003856d18110c363978d1486132bac56643078d3a2fe217fc5d907f2177217ecafb196d04be0f282410536083c097899885d7185467242e191ca235c46a80371b050b7634f8786859f)) (q (ReplayFast.packedGroup 6 0x1c5c00c8239014a16ac0e7808a814b0d94447887f082e1f5c3c4887a81431c5c61d808a813b0594045c25d17d5022638b83790566097203fcf851165018e34f83ab01f20464200859d00be39744828953118e243c0b988f680bf16743978239013a129a005c00b103a0bca013c57d034615e200ac01110ba0054485872f004e017c44e806308f223dc18688b304721a7c68a82af013a2c3a031c01512163b9c42e405f802a242c11f885d0e5e178434f8d15056e29aa013c063118e236400a890b00be08fc008804111d210dc25f80271cba0c1c56c4063802a242c02f885d0e5e16a4216405f802a242c02f80151216018c487869b113a2364008885d0e5e14b420188b306c630ec15a8b2f0c760dac058835080c7227446c80151216004402088e9086e12fc01380a5120e0c145b84027802a242c0088027121e018c02083dc80c700544858063075623da031c0270a12243a013c0151216009c02fc14311ed009e00c87c4802b017c487802711ee02940088e5d015e395c3548855109a28244b789bd16c200541c6405f804e23dc0088e5d015e006447486a90a0212e4427885713d6204c36981790fc610ec04487fb09222a7c1278062804f21742f0808b00be10a422b85e110ba0044399805f08521b2c04782d10d6221344de800d011613fc353890f0dde183474b86790646074400988e9004e236427884770ab23b14060802b003e0fec5da405f8116217446386a9109a2924050807f03b2022c27f88c70d52213452480a1137a243c37982a70dde183403f885d0e66178474b853f00bd028627f80a500322c7c474408b90ba022c399835a811f1ccc0ec81808117217439986a7014a004472e85e10d96243c050888505a21ac44278855109a27ac4b789bd08a201fc46384290116075c19186830c1a004c378857b11d2040c04784c519521ed2045c85d014201fc46380110d960b44358885512de397448780a5109a26f422888850e66022c047c0a5015e0d6431089068117217404584f119f901fe00886cb05a21ac442a896f1cba243c052884d137a11443a5888510ba1ccc35380af0bc20d5c00585b7011e06f40eb8bd50252040c03f81d50cf101fe0bb8427003e01fc4ab408f8d6221544b780111cba243c052884d137a114442b876f10ba1ccc05785e10d0619ec1f88427032606e41ac808f113a08c423640a182a602820c0c4291b65054e153890f00221aa442689bd1d69028642e81d9121e1ccc35380a50022397405785e10142089c11682ef113a09cc4c78285084e22cc34180130b5a23a446386a9109e215442689eb12de26f4369833d058e13141ac40a190ba243c05280111cba028421488c70d6621544b78abf120d04962628b8c814b004448240a190ba076448787330d4e00442f08e970d06183400980b311d1009e21b84bf015e217436589bd0f761bbc109848f0c1a0f8c0df835905a2009a037c43b1265017e11b82f480af1c6c5a8825d0e05009e2628af90106124c248830307c616f41c7401183e2242c09286cb0bc22174013835700ae01bc16888850142243c008889d0d56215c3b7884d137a21543e880af0016023c1ac833b142e0d7a008c5e110ba009c1ab805700de221436580a1121e0b4435588570ede21543e8874b109a04940578659046202941ac801100be03940c08bd4824b1b2c2f0885d004e0d5c02b806f05a22214050890f03e2242c0a986ab10aa213442b874b137a1dbc09280e5011e2274118805f8016017a045c8d9086a00f202fc1e5041e2a94139803915f2022c02f408f85022be4045808f14e9054e05786ab10aa21343a589bd024a05dc54f89070c461bc40cb81a1189501be2d08cc103b201bc2b58b5e815f17a448340a5937a0cec50b8b428143015c54e885c80df16840c5405783e2217431a890f04c618e431b860d004e01bc48540278d4a21742f088c70b3e052402b80270c6e11a412c841f0cfa02841ea86cb12160b4442e88f70d5e21344de80a50e3a243a052ca27054e0ba422d40a190ba015c31b88c70bc21cbc2344057918e052442e859f0d4a015c2b5834916722dec31a80a1027e029452788b303da0b0c19c40a5801a06ca050c6cb10ba0d24352859f167218d4487890b0c1a052416886b1001a213c42689cb137a2a8437888f7054e333c0e0831711b21cf4050405790ba231c2cf815300ae098c0d4802a80af052400686cb05a221742cf80af113a0294166890b00ae333c0e0831711b210d401f8cee80af1b2c0a482d110ba167c47b841500ad0b3642e81b311660c3447b40a590ba167c56382c3014902ce35889bf19c902be11886cb10ba04fc485859f158e1d9c0a482d10d4a087c15380b3059a02bc48789af11d2383c56a4153866e231c365814905a20c9c47b815312161ac44268857141226f45248813196623a400c890f1cae0f620a9c8f70d4a217409f889d02320c34459885d11b20cc421a8c5711d21fa4524815308ca243a193c149001a1d9c42e85e10852102c193890b066a11f4396844900561e940568e4d06650c9e27f885d08520cdc365814905a2167c35285e108ba19e438d86b1121e21344de8a490de611d4153843b044a23a408e8326881721742148149001a1d9c2cf85e10816242c22e87330cf11176365814905a21a9442e860d0c6a163c48789c10449) (ReplayFast.packedGroup 6 0x1cc0348399003d03e62d68d16815f100447e40578e36015c5a8863b015d03ae047829f05810346004801e819f16a407c40c78652118a050c61d0385021601987c8810308f4520406583a6007a02cc01f09e2283202ac361156500ce0a28033121d00ee23b8cf8806701940198059024202144f582790da601640908d73077a01540bb87a71426077c116803b0e861d5c3ba877d102a03aa032c52d00aa019450989eb04f2077c0198d730da60ef40bb8081084608ac0fd86ab19322824180408580aa27ac6b9817704f21b4c1de82510141020602a89eb1ae605dc13c86d3077a284c0ef822d029a00ec3cd82510ead015650981df04f20152032ca1304f2077c032805580aa2d1a032c0650f4e27ac13c81450cb22e1c5c486d31ae60ef4262875b0f22033c245877f03be1fec040805d121d0196032844d13d609e40a286d31ae60ef45c48a1303ee00cc04281210456293c0fd852d0f35021601982b313d609e43698b89170e1e9c04240338066242a032c9eb0066031c0a288e101aa1e2c3b882051256099413c86d31ae61e9c50981df00ca080c22782b70ff6034412940c784ca27ac0a28659171209e45c386d30f4e0acc16488e500ba0216032808504aa033c0638c2b0f1d01964f58d7304f21b4c1de8b89170e1e9c3a1875b0eea1e4403242c9856627ac13c8b870f4e081406a87710f16019603280ce856f27ac1028064856709e45098d1e81a30aa40688c4484cb27ac13c8033028a19643698d73077a2e245098487187e131413288e50eae017468f825193d609e436984c51ae60ef43d381df04a20aca067c27903be094c12a819d019d0ace15987fa828b077c019814500320adc17482c901171a8438f8165011619246d842e9828a0adc38f803307de2472161c71f0d4218fc0454145856e1c7c1a3827913d60b0c7618029056e08b438f86471b161a3c509827903be07fc01f80190f4e27ac13c81df1ae61b4c2f084b3028a0c2c64e88d885af1c6c31782cc85a3236425f88e88593245416488f0859b1a8c04542c9887611c215bc01913d60ada128c48b087e031c12a41458bb6175c0a2868d15ca0942161c9eb1ae638f400a4033806627ac1498089056f23dc64588e8856705dc717808085270064019c033121d09de4ef84a6806700cc1d58276806723dc4f582790da612cc6b983bd0bc22e3c4db82930cb209dc50981df002a16ec474872f193205dc1018039166600cc4d9429391ee0a4c13b8905121201643e18183118d0a4e4f582790da612cc6b985e104ee23dc4db88e91d8611041b383c884ef27ac13b88d9186623da13bc8d90566010450982b704f2077c13b85a5052509de398827903be1b2423e8c5112be003c072827711090ade13c81df15350ace47488d913963152149c95f1109093e3958bee84830c843e3834483fb1024281853083b70a6c0dcc1e51cbd02a64f582048127001c2b881b880971d9c652403194ba00c42d181da8063076c018890f015208fc0fe869d03ca27940068241049e13fc56589e11ce22b3c16a804d13320d2c1078d570096024c256424f921e3ab462f8f6910ea21dc41d88130be6223c49288e3123e2404265807518b109064878ead18be2f8c08b8af1121907f602081fc815308fc1498725015107f65f18ead022e2bbc48641f191de141447e41e38082383c4c241db8f12079434f823f044234446ae80d308f62ae416a8a14806315a4018418b987e062c61e4031846a079456580308383313402041b98bb217741fc83a4835318340dc8c5f03821a740d489b51259036e34a856d0ad62a2c06d41cf98be18340dc890e839b08fc2e5419b8d9e039e2668956809f1c34044804f039a09040cd8d5f01ce06ce5ae8751031202aa0d4c1990c1a06a415d894a835306a4483890d0366231c0cc890911d202240e788f683ab11e43cf41cf89720c2458441c1838224143078906836706cc2d181c19e3a249c30681b98d360aec38c87048367241c2d1860f1209044e0f282351596044a0d4c0190331068e16b8a60832f3a4454541939736245a0c5c03904e604aa0c0c1810eba12ac25783f70055060603b896a82e709fc64481fc82cb1a8438f85390879054e39c862309ad050e30d8511164504ae0f28f1a825329644d341198a022032057c25d0fc200aa052c4070c260cec1c5850d07d502862628756811302247be409d8c321aea01ac0351581022e381860504b900c64c2882f054a00c47138d0e81130aec38b869b07ae022c044870501422fac328851b1681022e1eb86eb08f2053c23e80191166022c0578789013a241408c812911423a1444b80a5112904a608c86cb03be09e409488cb118215742f184bf007e1ef42174129867e1e4c48341199132230c0ef8118814b029440e411991d610c44764103817e0bc417a829703b502be045865911660f5c3758479029e11f404e80af0206306448f881d08e2077c58841038e2e252c5f5825d0a7a06b458140af920a027638b809c8117022c48440a5897e272c4f5847103c60b2413d85eb0da9022e1eb8907014a22cc23e84790032022c47580af0f12227a057c8db06ca245c0fb812b04520e4444340a58e2e27ca045c55d0a5a11e423e808b11661bac0a78019014a1e2444e40a58aba077c3fd88e90016231a045c8b308fa003c3758479029e)))) (q (q (q (ReplayFast.packedGroup 6 0x1084567846c81f70bb433982f0816f084c3da402d958a00b2014c0290d2a04ac05b8731044502de09a844d025602244878041118e23a407d87f507ba2b6203fc2a714d500a634f812b00fe00a42268089121e242421a8103066202dc4598c5f120e278415386f110e216144f585650ac61cdc06a410380fe04ac21a8029121204d4463873103ee1b2c2268089121e23a41ee82d1037624144fb8103100221944398319091e30fc649824b0265040e4748b370226052a05bc731008227dc198869f047e02dc55681ab0182079478d85cf03c502de14b898f05320f3c1cd8f730d3202dc7ac80251d12040a07dc07f139627ac0c5402980521a7c095807f0e5a2d4c0a8823501862662014c02500522bd403fc89d00fe23a425f8b3f11d212fc0a0407f80fe04ac22680410b3a11ba03fc12b0112243c22680fb03020cc403f418191d212fc21b80fb02560224487889d1f0a0f740c040fb889a1b2c07d88e9113a12fc01f814b166e21940a0caff0281060654c81ad0fd104d6095869f026a1134095808908fa060453d818706e5073e1b688b283031a7c4e38030826b1cb465e412b826a04ac22682391efa11fc2d185ca826b04ac226818108fe08e438c85cb079a16a409a41819efa04ae0c0869f080204ac0dbca4f028106b64de87bb0de61bbc109848f07c61ed20c0c8f702560604226804111d222740d681b710c906b634f8c330835060647b84c9121e02e409581810d3e299403f4181921e08ec08a821b175a22cc2d281150d3e0a9c56783fd109615a442f81cf14b504ae47b84c9030221cc4388b3713d61b4c1398d790255060647b8a39121d056e5108904828329ec459412f84fa2ffa05bce0f0ad2145428c84a102b5029653d890d00fa23a421d88b3075624343918181016e022403e88e906ca05ec0e7890f113a070c46383dd120e23640ef803f027224144fb8885045202941008c1f189e06b42b18c05097a17941c3838903e102963cc87a10e9e26f452486ed0e9a029437a84750aca085450240b7811201f4474817b121e1c8c1b2869f03aa1e7c188823f0282231c4838139025e076c48280b715961514156834c83e312f418f840d070e0efa0d6c50f03be1bb47108da50fd20cec1f68bfe8303149c486407380e609aa07dc0fb0081005e20980170fcd05fe34f847b0f9d05d62d185a90b5e055638c813584ee0aec38c808904a1030e069811e817302e400c8be48173395c48740a191661bac5274093865623f202ec5090a0205c2024c69f0671004e7018bef049e004c02e86d9128617ec024826f065e110c772405d80260a6c3738b5d00ba05fc0ed405d80260a6c3738b5d0392093c4f8805d0d2a17642ee854307f200ac74e8f21035a081c66a82ec80bb004c4f8824f03920a6c373809309f22d7402e87f7151615bc2ec85dd0a860fe4061802b1e4206b410582ec80bb0a6c373809303922fbc4f882d914de2a2c2b785d90bba3a7432a40139c06093c4f882b700260a2c02e80a111fe248c467891511e2185428286ef144221d4259883b1bfa3562050c013056e093c4f886a9109a26f40508b5d017230c437882a703da382a05cc9f11c06093c0e482b700260a2c02e86a9109a26f442b8813014212cc5ae8169017223a458e82f28173233447e891303e223bc0aa8c230ace02e43148956814327c412782b700260a2c354885510762134524805d039235642f083e505820fa202ec4e504ae01c40f68180802727c4484824f17de072470182b713e2004c02e82c102e9017600788ff1246233c48a88f10a0a104430a8a210dde12cc43a883b156e198c2f081bd0dce0a7417185b11aaa3b7a009c2b7001e380c12789f109ca004c37385e112161aa442a883b0142017416488a2814322ac45c88b117b622d202ec6a9109e21344de88551076284c484822d00ba23dc6168c9b0e721e5405086610cca185420888c8814304d4050417591ce230c47588f1113222bc2088615152a08b402e8b2310aa21344e2850b107626f4154873902ea198c3ca80a080272fbc36d878513ae0b8c70189f10882004c1cd82e5070210aa160c24f056e072416042e5853a0b941718d5485e723144648615139d0ba64e788f68593226c44a8c6b156d0b06482848717c62c9215bc1c9121d055649188fd11de273c493409389ee2d742728155012509561a5841f06f908d611a869f02a209546bd42b38d3e2b8a151cbef01120d9415d8250853f079c589429180520094085426581460a8c1084139867e04e212ac4790e5a2772129c1ef0441094634f831c83af03bc62141d39516119a0cec5690339068e0d18acb00d9067632085de832b0a6c4e4417d8ad605f2055ca2f0dca2d740eb80aa824726ac37084f713ad041e08d82208197032c2ae861507b61bbc4398871103e20942bc83df1015032e14881950ec61e0449c8615101628d40ce886510ce207c504883b156a1aac33080cb0246041a0cec6d10d9e02440b683af12a906562ae8615032a21d4403861d033a074c7aa41958c2a20ec4b78661032a2ad2101c0910f3507ee00a86ce83a73e0441b4181888206020e5c43b1131070e4848365121900460088aec816f0a6c05b81770395062621b84b5152105de17b8189016d051600a8b76810712e45bb86d3091e12440bc83b101063262034c15f02ae) (ReplayFast.packedGroup 6 0x120201ac007125100c60038484805f001c2d8402d800e16e2012c02d0b2100661488624800b1c7416b862f0d42038c0648e1d0215000e16281ed0d4600640018025044a00bc0d7811d04d209c401a80970009000e0f586a303da0b1410f8227044a006447480030d32037408f858d15e609742328ead00521abc486884f03e623da014c0071215000e00386a303da0b1410f8227044a03fc00c88e90052047c06c800304e2035c058805715e618344858e5d0d62213c42a89eb12de15ec48b814511f100a616287ff00da001c16286a303da087c113801902ca045c48580111219000e134800304e1008e0f68072801718d416640078016008c0d189050062002c01181ab121e00a434f81d5000e23dc0c1890880631a7c005823f006e243c03f8030806f15d400c88e9006e243402084b90d3e002c01181d5017200a400382fd1211010634f800b0046075447b403780160734014804f004500c600380290d3e002c01181d5006223f405c8b148063292c00340298052002c09f872f0d3e2d4c01181c100c500a6474843b0046002c11f813f0052243c474869f03aa0d9448680b90e5e2d4c32c803111f212e403182dd0b76094c0698da11572217c71640318052243c474869f0016008c0ea8365121a02e400386591aa604e43fa89eb0fc6020c47b40298016008c397869f16a626840ea805e8047008c00383570d3e002c46c8029026a2432011c20b0149002e53d8023014a00c4014808900921cc400589f706e1008e011800706ae00c423f89a88047008c48780490062002c003835714f622cc34f890d0052225c46f803711ae00cc407887101720b841b882090faa324408788dd096615a40a340238e320064005823905763314159802300822432011c0490062001c1ab86cb004501260188365043500c6005830f0016058c018890880831a7c0204031800e29ec459803108f2012448680a10172243c00c88e911ee104425c8c8f10950126018847900161a7c0db8239008326d415d894b0b0e06d2018ca7b113a3df40e7400b80623b9c00580410d3e00c4200801914f622cc23c8a4e80630124018800b0082001c1ab80f48063002c05c80310032243c1ce80068063002c00c807d121a243c53d88b31862226c01886ee8093002c0248041000e0d5c34f81dd088d01260058019009201f4486890f14f622cc44d80b9052621c474a4049801601f44868019121e001c1ab8a7b116614b402e8e951d1a00c61498870801700c446c809f121e1c6415188e90016243425c852d0172001c04f890f015e012417e804a815f091c580805e813f027c0038357001614b437583651c063a3436581a911d2141453d88b31cba10ec547409f8dd6002c2968a7b116624345be800b11d2001c02481830097001c53d88b3196e081c451404991d2002c25c800714f622cc44f89130066203c566400b91d2001c024800b0112243c025889f1142072c287855d06dd002e4748049000e29ec44d88f9017a23ec21d833f0f26001c53d88b30d3e23f4057836511062434019800a809300c4024804b0756225a025c03100960eac46d404b91d202244878a7b1166029401987f51aa6001a024c03111d2001c53d88b311ae226c47c8e030876243405c80330fea2a4a018c029014a23dc018844d005224340a880a50682001a018c031005224341b28154806323a425a890f0a0a00a4003815b0385001e0bf8007118200a448689a9014a11fa003c007047205d42e5400782fe088c0188a7b1166001c2a58a4e800f04540188215008216a410d89a906d2027c06780491892001c22580dd0095027e36580a504721a5434b876710da275c19281090dc6027c0bb40cf84721a7c11040318446033c01842238d3e16bc4da821a822b045409f8e290061045611c8833121a00a42d1854b11ae243c53d88b30d3e225c5278033022a10644388a3f1501086e486820b805223620bfc17f04160eac462420b88f608e4105421594f622cc3988719149d082e34f86c50e6223da0bfc8c70a5a11ec11c869f14f622cc0bf88171efa289452781e505ba087c12980d305aa2ae2027ce03009d081e01987f4834738a40d141ab803210ec47441518d3e090c4e94137826e06aa011cead022e00a401140fd8ae203f40a841f393d62dda0f8c5711ad107be15a8b72818b289c08a80c48283084c0a0419184fe17bc0c841eb8d462daa051c0a30fed055e2f5827b10c1000e04b8002820f1a940f78106829721344de885512de18541ae833f148a15fc2b0878280ab080c72783b900a9031e03680c7029503465b78a3b0bae258c034c15d02ae01a40158395073e03420f4c5c70b92158c1d783e10ea5019639589d704b60bbc06080648317062c05d41e394a606020cac1d9047a0bba0c6c72b02f626540ca818d0c11030e11881e5159e0bb416580251462086c35280c283a72a940dd826108cd06b60f2813109da040c39984890a9e06b416981bb021a086a0ddc06d13f2052a0d6c1e502620764177820f159e03bc35a806d03d10356616873901a90236046828283171d043bd41878d46323456e8db083031abc4268a0101d2255a0a8c1f3128d052e03681d28283215c4098c630f6904d623f81ea82672044432887316c214c436786d313360edc6f4412b8d460d4c5384113845e312a081c231084e)) (q (ReplayFast.packedGroup 6 0x13cc112820903be01fa051c009015a24140048087015a1bac4a980a2815b08dc0ec85a10161028e0148087001201bc05180c5015e02b2062c009046e0764058c7290162275c2ff81270dbd02c63948a1080df1ca4037408780121ca42fa80870c1a02c40b2408782f617d405c81d90e5219fc07c8087105a378c34686950ae2069c50c829d02c102e611b828b055e299a058c02902f60ba2056c5ad139e2312051c9cf11f502564f88009801200a203fc4371cba1fec4278a95113901d605f82b905e901be0b28601145e047c53c400980b60634004805b00fe357c0b7806f01460512037c00900b608c44cb80b91abd016e004889d0e261bac03781ad00ea02b472e80951166077c02d814f1265016e004889d015a1c4c03a8095016222cc0ef806f1cba06b40918cb509de09cc4eb83d100b6276a058c0ad00121c4c03a86a305761c143288313161502b6004889d02de1bac1f981c9029e01de47b8c1711b101d6004889d00de06b404586af10ae204c42789cb02de23dc21d811911b2002458586a30e260aec38283ff0f7e00ac0378cc5113a06b405880d30ffe02b4091806d01c22d7430386e307a209cc64e81df116501be004806f13620fd2037cb0b0d461c4c15d870501e20c54389823705762c2c351870513be0dd45f480ad00fa087c69a82f101be17741e289d680b7284c3fd81ff08662f2202bc06f02dd002648789090012016c03a8907110a08bc0d886b2801300240ed829b00b601d44428057045e241472b8f3c80eb016c0048e290769015e11881e500ae2b3c0618a1b1c49015e2b48adb05fe0674156400980b6002447b889d11b22a5401f822d109e215442681891396284c41d874b137a01dc45980570332241c3ea880719361ed430e81a1018a22140e1866300ea21f4089852f152e0a2421c800080ef2a54426884f139600fc0ef814d04ea055202bc28b055e1ee40f68b6f1c162c6c0ae805700ed031611b828b055e1ee45b6807105da174c00f81bd022e2aa4330407780ee01c409780d90056250c00f856f0bae0ffc0d9400980b6227454a884d137a00240d789068013016c0628a4f11661ee44b88008818b016c44e8a95109a26f447b80c5120a18543cb40c58d5221344de80c48027058c235400983da1ee4157828b16de382c0368b5d1c1a095c235801306520022084c13d026a01dc01540b381ae05f203ccc6f02c5016e0bd890f00b6063c0c686a9113a21344de884f1cba1cac46c8229086a2f9c0848d891165016e487805b031a06aa02dc17b00b5019628788df016626bc03c81a507ce20c202dc05b033202ca02dc18d0356016a020c22f0081016e0c686af109a26f40bd8909113a0424352872b0332241c37887d5054e13fc6c48235046e019402d86df078e05da0c6c18d03b5062e0c580a4831f1aa40c7824f109a26f40f9423582d622ca0c7c72b09de362412780d702ca32d40c7868b13ae058c14641fd857a31f43fd41c5896a07f4229850119662b343d581c50481046625a811908a9071626381c4845737fc722811e8367045c0d9422992a63392112c8dd11b602bc460421b80ee045409a401794ae005a0a8c1510435088e3da8c9282a7143c0a94221822a00aa10dc0170cc506a606c81a88433078439f42158d6221345248d5282fb038c0be40b7816e324a105c0dd027e07360e680771bd508264508895015e227a103c163027214ec23341f3921e0664672419d8e4e06720f8c1bb003d07ae20e863f00490776347806d03af0434129417d865205f209ec0ed027104ee09d813d0b5a003a0eac1e51c022a2a0e7c4bf0431073603881cd10b204ba0e6c0e30ade175a0e5c0ed0fe1070e263840f08b1008e663856903e2175c07680e301ba1fc40158df7004506de2b48641036d070627f8138836f03b42eb41b581da043c09c41b381ba04e20d8c84d137a06be72b87d4835b07dc1158040835708b444e4177821205da0d4c12f0269054e109815283470404085801e800f045405f800683071084087855482ef036409c411f823e05da001c003116505fe282813282ef045c00f41758c461bc20b2c6e10dbe045c4eb416382723d0409f415f8b9e075a005c71b0015056e27f84bf086e27ac3f18d4682ab26f421a8509158628041098c2f1271054633083b70cc501862848060812b1a8c04a40b989de02e2065c5e30195048e389812280ff1c4c03f4147890e14aa0a2c48709f504fe25788e8827312a44744135895623a2097ced711d104ae27188e8823f13ac474407180e223a203bc07711d104761cb88e8822f13a447441158a3223a2087c51511d1042e27088e88213137c474410189ba23a207ac4db11d103b61d088e881d70e4c47440e3874623a206ec39b11d1036670788e881af110447440d38d4627f449882e3056a2dac0f6822504e203640d7811f0f723314001404383ca010a067c27b025d032615d812a817b08f40d640b98db206ca057c43b0271016623b8058814b08bc53940a18ad20f0204fc59f04a9025e31b8468811308cc076407f85360eb203ec751076501ce39580ea80d31a946d340638c6e096202fc23d0201017623b81b080af057c0344041869e0102027c4b111d100d649283cb0069010e00f80431cea2cb407b4007800e097a025c0071a6501260038df08083001c4464037800e) (ReplayFast.packedGroup 6 0x400480f50e66243448786ab109e2154019896f116601444a98e7300222c8a028c0d7004e01440e5813e8083002447b890d121e19640058905113a000472b86af1e9e213c4268e6f0c3e27ac3f18033137a22cc379821d054e01b4020805180a2009c6fb896280a304ac2fb820a807313fc027402183da17c2008c4ff19f9002e004800b004218fc2b4816f121a004447b84b9113a2be4576827304f2178445982b501a10086004800b02de243400888f70972227460181fa8023022c005c90f001600f444e86b1109e00cc5d688b2801700f4010800b0cb22274000816b0d62213c42a884d13d620ec4de8b89002200e444288f711662e3c64d8051118e10445a5819b0bda255a028c8f70d6221344de80b303da395c10986f3043a0a9c097826b04e6039c57c40398022002c35881b1120d004601e80010042035c005889d089a14b407a8039001215a429686b1109e27ac5c4865902d622cc10d81ed054200442f08aed0da2080c1d488430c1603b43f8895080730024358884f13d62e2432c8001089a3ab476181fb0502393c0cc865a804300f400580211139008e2f684c315d90086358884f006621344de81430a1e02da005c00b121d00460db8bca8017002c44e802102220042010c0090072002a008c6b1109e00cc035400b80120004008889d121a24244428021149e22cc005800911ee243472b86af10c2213c426885704fe0a044f58a13137a204c3678213099a008c54f8aaf10fa01444ab40239402255a005c5e100160052010c009110a243406b844d0a5a03d401088c70d56021442788b313d6008c57686d104fe0a0402a40238bc200540118cc70542045408440118d62019c44e884f00660044088806b975a22e2034c9bd0876143c6728a01042620c2033c009124a0444008403982222492008c89d0002243c0088009121224342ba86b115da213c42684b30972130c26289eb11ee1b44010827f118e00e454f40118002002448680150d62213c4f5884d0fc616ec00888f70a0a010621d80828023002448680150b76178448485750082004446340458282278a020c7330b3e0084214838509e100e64de8153002100862cf84771d8a0034131809f18f62562008ca49137a10ec6498ce517ea06944184001805223640048001002200844868e5511ee227448489050d520644222884f139627ac369807b03f21d5c020816f0071010621b81fc807321344de8aa6802323640008021113a08b4004890d1caa23dc48486ad13a2213c45989eb01522e2403d81fb0ad20044487817103de18fc0ad40118012243442789eb0da609cc0fd884d137a326c4ab82130a0a0042010c8d900120004010816f0e3e243404583ef0006397475681ce80430024000889d0072008448688c71212243c48286a916fe11144278855109a27ac019896f137a2e2403d86f10eb61edc15586f1007f068452f40218012000401c889d0a5a0d5c0d586b1109e2154426890d1212243c48289eb107626f40198205171201ec5bf89c512aa1ecc15580210c3a054201cc52d00722274004890d0d52213c01988b3175a010201cc89d000208b44878009121224341ab852d0d5e213c4f58033040a2e244598bad110a005e35788551076213c4e5884d086a0f0c00b8b4b030100461578e0d16de0362000c02911b206ac00480010cb222744868e550d5a213c4f580a90da607ec367827f0b7603a464c400b8c5a008a000c02900022362001c009113a077c0014001800200f40b784bf086e2b5c44e40018016227448780010021009e0388b9503990046004890d118e1aa442a896f109e241421a833f06860334354884f139610d46a4833f10aa25bc50989eb088a08b4022831b0e6e24ec54f8173004d0006005889d121e00241ab890d120a00442af8561086a08b402280e9000100460048435121a30040f086a9109a29244278033116621544b789cb088a24141a1822d007e2b5c02280e9187a12cc00082f905f61eac6c380270afa13fc737895701fe1e0c0d48169024203f2005c00b005214b400882670072227446c80418012243435488570ede213c50989cb088a2214463803f0e7a21f418d818a8073099c006862d0ad21ccc352859f0852018c5e1824d04da01a43408679159e0d2408d80a10bc22e543b3833300ce02fc1bf80b5043e14dc08a82df014e00e401e82cf11b100f6004890c80230024296803d001e016c4868041113a004446c80150d52215c3b7804110c20a0413f84d112aa22144638779007e02ec052405b83b21684543403d913a243c46c81490082241c004814906ae016c486888501d22fec01f843510c200f44dc884f109a0b3c139827f1166272c4128a01153e07b415782690e7a2634311810480b7002400a890c801301cc0c68029001227c402d4009801201cc0bd802900de01ac442890700e613d40358041113a236445981df007e10dc56b86af098212f44278a13184e30141004073801201cc0f2823100ed01fe1188063146101de03b8729045634fc65f826507a6051203bc29b0e522f5c055407380e600a400489f1113a10ec03b407380de0022035c00900fe01cc035890e80ff01cc00481d9046e243c394818705762e040644073801202b44828087001202b43758953012a00a40438009015a028c039806f044a397405c81f51156))) (q (q (ReplayFast.packedGroup 6 0x40f28a19002218c4312400b800201bc0f2898f0016038c0768011159e1f6417681c7127e173c021401194aa0002003c84d137a213c4f58015000e2b446bb88da801700044c7884d137a282400881630fb2002a008c06b0966004404c80390265002e00580008007000c354400d800207940ee813102560034018804b00f2074a006c00103ca04c409581dd03b20cb42358017041a04ec086800d1515005e00081dd03ca04c4095832d08d60754006c11d02c5001e00a8cab03f61b440198c85099a09ec003400b810a2782002c0050079001e54f8bff02e90016000800b001a00140388273000e07947198016801b00340058005002a001c4308273002f1a9400081e5046206e407288c702522212006c00b001e016c0034005802e001c2b4800b000a1ac442789eb003200b4010800d0d420b0c0f585e100ad0086002800b003200b40038569001a1a8431f82c303d6164c01280511c2600841e9804a801b001400386b1109a005c2dd857500f6003200cc005000e1ac442b8813109a292442789cb002e16ec2ba8019087622cc01b82c311b223dc0e28908806f018c01d4019800e000402386a503ca0a3c50c81310c8200741ca85db00e60582002c007000a196400b85bb0aea1abc4268069121d005e00c800b0d62213c4f58007002e178436886cf04e612cc01b802d000215a435281e50462059c06c82ad042e058c2e68024806f01fc0034023809a017a00cc0070d5e213c42689eb137a005c00085f7131e2e542f0816f03ca08c448786cf0966041c06c8211010a026c07d40178032001a006c069124d002e0228037002e002c03285e10d622bb425f800d0045019600b80370016000400b80070bc21a9411881490d622bb442784b313d61b441398107055a036410b816301da295200bc03700ca01b4357884f13d6005c01184bf03f5008e47280871159005e003803700ca01b4357884f13d621344de89cb06ae00540fd8ec300fe22cc13d80230a5a2424487827b01221abc42689bd109e209400b86110faa201c12481e8802f237400b888880db001c00086a503ca08c4083806d0d3238cc06d406f8002036407782a480cb001c0068019006e1abc2dd80070aea01ec01dc065124d006600086a5036e2952006c001000e052400682310d4a00dc358806f007611dc0458107003239c427884ed1516118414b897d06920ddc2a38549026d022e0008477046207940b380191ce22a2c230834906f500ee504890f00760e0c00f88fc80df035c03740878706237a011c90f004632146168abb010d01ee45980638706243a01bc037000e1ccc0a4807b002a2184139800103ca08c40b386a5041e29541568096806f001c0318001006e1a9403f800d013e295203fce29000101ee00086a50ad201fa031c0070002167c0318273131e218421285e1002a18b41aa40638002079411881670d4a38a41d381b900c603dc0c280c280e7000411981d680e30b9c3584007800e01165168000806b013409a402b80021ccc118801b0182042c2368183159d007e0358070800f001c01e4019800211dc0634007800208c4482890f1166006446c86af00c2011421a884f109a23dc1a189eb137a1014163818101aa05a413d81571212068c36889070206178403a81d1000e11b400f8acf021e0afa003c7330346037431280071bd5006645980190002243c4828215118e00ac23b850f046207945eb86b1164601cc3068e6f16fe2e543998103064613c401a402b80d6143c47b84b90d5e28240994019800208c40f28bd71166243c48280d7003203d4358884f109a27ac4de82c7092a1d14404807b011600ac484408b800203d406b80cb164a241c27f804101c603740cb8dcc80f70a9c042807a80570004296844d046200ac2368aed0da20ea413e84d4803301ac487890511ee395c7a786af0c1a189c3148e6f16fe28245ca8b61026612cc266895702d2007c06e80190271021e46b815903c500ae000801501ae03d40da823100ea11b40e880dd005604540204085854e2b3c37984ff0279020e0358c3f011a30f203dcc9f120d01d600081030e6608c403a85e1002a37ac33f4077800203cc07784f103e101ce1c18001017a2422038c4b902fd00ee45f803b116101be00081e5096e2edc5458e7080d707dc0004067850e2e4a02ec2a70e69015e5bb86cf097e235a029c21b036a00aa01fc84d137a29fc42a896f0dde399c0498053007e052a000c029113a08b40004045886e12fc07486af135e0d0c42780cf13d1000e4568061000500ee42689bd0a0a12e4022403588ee10a401d8ec519fa0304006814707f62e545d9873308ee33f4214803b1d8a2f040608deb001a01746e34001800200a2004c00900690156004819280a3002416d40338012067a011c0091bb1008600488428023002427e400b8012180a001c00911790006004800b121a2274482800312121aac427885513d625bc5c4800102de008c092875712aa027421d8d87043207f2000c89d0016000c0008009120a24244878b7f1e9e23dc48686ab109a26f437784ff0196241c4e282a7109e00cc45982eb01ae03d4020810901ba05740104003802238f40058e5d0006015a020c0d701ea04e2008c6ab109e0024486889d00660044487850f001624143558b23109a189c31489bd04450046020800b113a) (ReplayFast.packedGroup 4 0x13a002c03d121e000400181e50262001c2768005044e2f5c0ee801d00b200bc459800f011206ec354885512de231c739884d1492001411381dd0b7600446a9838300d1004600081e5026213b406e8041040e003429e894c800f0004714806b0002001c001800f03ca243c09088f7005e1aa40448a09007e00c428480550266018425988d9037604c2003c06b00020794001890f000a089c47b86a9109a28244de80070a123a54004813300c212cc46c81dd02620cb406e8012800f141400f80088007000c002807f000d000e01e80030015003608782208007000c006890f0002076403a87330d52213c42689eb137a1b441398db903290036001890f0002001411381d900ea040c3998017001a1aa442789eb0d9e1b442598273009200640ca400d8e6606fc047860d001a12cc02e807c801b00040df860d011e01bc399800d078e006c0ca8acf021e004200dc06f04e61b4442f89bd03821bba006c00100560a540068019821e2b3a00bc00103b201d40f2852d089a04c435483a9109e27ac36786d1040609ec4594011805600340758138801b000401a805e8007000c3548a0911ee007c487400b800e0012001c0050006001e1178884800723dc487800103b20014113800d00061aa4003800b003600742fb80dd00221a340af8dc88023)) (q (ReplayFast.packedGroup 3 0x340d180070fe2019a005c6a9109e27ac25f800b0d9d007600e816d120a243c4838e6f14690006158815d0001002e21b84bf0006091435489ef162e213c0bc83bb0015006e0018013001e006c0108011055e24c4665812d05de0bb45b6854d00ed000614f800080430204000401f8372000200ec06b0505006e5eb8000803308c4000401784220002009c1e7000100461428000801f08cc000400b939627ac04140098002000c14280271261000e0008a2d0005001648788f711b2142403080088007002c0008e29000622cc00288d9007a1aa4427884d121e26f44f583c301aa2422003c001036a03b408581010046) (ReplayFast.packedGroup 2 0x5200f400086a5000600644fe40018002000c008864d15b6007a000c01b0002000c0098011001e034c02680168003006c46c8001002a000c12286a910f2213c4f5882503f6134c268801c8003000c000801b11b2003c00986a9001601bc004800500a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438192 : (runProg 6 (evenMask 217) (s2438192,get4 s2438192 0) p2438192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h32 h43 h44 h50 h52 h58 h59 h61 h64 h91 h96 h114 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2438192 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3737,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R Z1293 u58 58),Z2005,Z2794⟩,⟨⟨(R u6 Z638 6),Z4039,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1500,(R (R Z2272 u76 76) u107 107),Z2910⟩,⟨⟨Z902,Z4145,Z902,Z902⟩,(R u1 Z1656 1),(R u43 Z2383 43),Z3257⟩,⟨(R u70 Z1091 70),Z1852,Z2621,Z3501⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3789,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u91 (R Z1372 u75 75) 91),Z2045,Z2819⟩,⟨⟨(R u70 Z676 70),Z4058,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,Z2313,(R u121 Z3036 121)⟩,⟨⟨Z951,Z4161,Z951,Z951⟩,(R (R Z1716 u2 2) u50 50),Z2424,Z3301⟩,⟨(R u7 Z1127 7),Z1892,Z2680,Z3569⟩⟩,⟨⟨⟨Z440,Z3835,Z440,Z440⟩,Z1416,(R u121 Z2096 121),Z2844⟩,⟨⟨(R u96 Z781 96),Z4102,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u91 Z1571 91),Z2336,(R Z3099 u122 122)⟩,⟨Z1002,(R u43 Z1760 43),Z2471,Z3323⟩,⟨Z1176,(R u70 Z1935 70),Z2707,Z3635⟩⟩,⟨⟨⟨Z580,Z3874,Z580,Z580⟩,Z1465,Z2161,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4120,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1625 96),Z2359,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z1051 u69 69),(R (R Z1825 u44 44) u52 52),(R u57 Z2503 57),Z3384⟩,⟨(R u57 Z1225 57),(R u7 Z1973 7),Z2753,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3749,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1307,Z2019,(R Z2804 u114 114)⟩,⟨⟨(R u6 Z647 6),Z4043,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1510 96),Z2280,(R u57 Z2928 57)⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4149 u50 50) u114 114),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1670 65),(R u43 Z2388 43),(R Z3261 u125 125)⟩,⟨(R u70 Z1099 70),Z1863,Z2629,Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3806,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u12 Z1389 12),Z2054,Z2824⟩,⟨⟨(R u71 Z714 71),Z4062,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,(R Z2323 u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4165,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1721,(R Z2433 u107 107),(R u96 Z3305 96)⟩,⟨(R u71 Z1142 71),Z1905,Z2690,Z3593⟩⟩,⟨⟨⟨Z466,Z3841,Z466,Z466⟩,Z1430,(R u121 Z2109 121),Z2849⟩,⟨⟨(R u1 Z802 1),Z4107,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1576,Z2341,(R Z3104 u122 122)⟩,⟨Z1013,Z1775,Z2476,Z3333⟩,⟨(R u96 Z1191 96),(R u70 Z1944 70),(R Z2724 u61 61),Z3645⟩⟩,⟨⟨⟨Z609,Z3878,Z609,Z609⟩,(R Z1476 u125 125),(R Z2167 u122 122),Z2891⟩,⟨⟨Z856,(R (R Z4133 u50 50) u114 114),Z856,Z856⟩,(R u96 Z1631 96),Z2363,(R Z3210 u122 122)⟩,⟨Z1057,Z1833,(R u121 Z2525 121),Z3390⟩,⟨(R u121 Z1251 121),(R u7 Z1978 7),Z2761,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3760,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1318 u122 122),Z2028,Z2808⟩,⟨⟨(R u6 Z653 6),Z4047,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1514,(R Z2299 u61 61),(R u121 Z2938 121)⟩,⟨⟨(R u91 Z929 91),Z4153,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1682 65),Z2396,Z3293⟩,⟨Z1105,(R Z1876 u5 5),Z2641,Z3524⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3824,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u96 (R u91 Z1402 91) 96),(R Z2063 u72 72),Z2835⟩,⟨⟨(R u71 Z727 71),Z4082,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1562 96),(R Z2328 u125 125),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨Z982,(R (R Z1743 u66 66) u114 114),(R (R Z2456 u44 44) u64 64),(R u96 Z3309 96)⟩,⟨(R u71 Z1150 71),(R u6 Z1915 6),(R Z2694 u114 114),Z3606⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3860,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1450 u61 61),Z2135,Z2855⟩,⟨⟨(R u1 Z811 1),Z4111,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1615 96),Z2346,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z1034,(R (R Z1796 u67 67) u107 107),Z2483,Z3341⟩,⟨(R u96 Z1198 96),(R u70 Z1950 70),Z2738,Z3656⟩⟩,⟨⟨⟨Z616,Z3882,Z616,Z616⟩,(R Z1480 u125 125),(R u43 (R u11 Z2185 11) 43),Z2898⟩,⟨⟨Z876,Z4137,Z876,Z876⟩,(R u96 Z1636 96),Z2368,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z1069 6),Z1841,(R u121 Z2532 121),Z3441⟩,⟨(R u121 (R u91 Z1258 91) 121),(R u71 Z1993 71),(R Z2775 u50 50),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3773,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u91 Z1359 91),Z2039,Z2813⟩,⟨⟨(R u70 Z668 70),Z4054,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1519 96),Z2304,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z937,Z4157,Z937,Z937⟩,Z1694,Z2412,(R u96 Z3297 96)⟩,⟨(R u7 Z1120 7),Z1884,Z2645,Z3563⟩⟩,⟨⟨⟨Z421,Z3828,Z421,Z421⟩,(R u96 (R u91 Z1408 91) 96),(R u57 Z2072 57),Z2839⟩,⟨⟨(R u12 Z752 12),Z4086,(R u12 Z752 12),(R u12 Z752 12)⟩,(R u96 (R u91 Z1566 91) 96),Z2332,Z3087⟩,⟨Z995,(R u43 Z1748 43),Z2466,Z3318⟩,⟨(R u71 Z1156 71),(R u6 Z1923 6),(R Z2699 u114 114),Z3613⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3864,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1455,(R (R Z2143 u44 44) u58 58),Z2859⟩,⟨⟨(R u65 Z830 65),(R (R Z4116 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1620 96),Z2353,Z3198⟩,⟨Z1041,Z1800,Z2487,Z3376⟩,⟨(R u96 Z1207 96),(R u7 Z1965 7),(R Z2748 u125 125),Z3668⟩⟩,⟨⟨⟨Z625,Z3886,Z625,Z625⟩,Z1488,Z2261,Z2906⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4141,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1640,Z2374,Z3243⟩,⟨(R u6 Z1077 6),Z1848,(R (R Z2615 u52 52) u59 59),Z3470⟩,⟨Z1275,(R u71 Z2000 71),Z2783,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1294 u58 58),Z2011,(R Z2800 u114 114)⟩,⟨⟨(R u6 Z641 6),Z4040,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1502 u32 32),(R (R Z2273 u76 76) u107 107),Z2911⟩,⟨⟨Z905,Z4146,Z905,Z905⟩,(R u1 Z1658 1),Z2384,(R Z3258 u125 125)⟩,⟨(R u70 Z1093 70),Z1857,Z2624,Z3505⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3791,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R u91 (R Z1373 u75 75) 91),Z2048,Z2820⟩,⟨⟨(R u70 Z677 70),Z4059,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,Z2315,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z956,Z4162,Z956,Z956⟩,(R (R Z1717 u2 2) u50 50),(R Z2429 u107 107),Z3302⟩,⟨(R u7 Z1129 7),Z1895,Z2681,Z3570⟩⟩,⟨⟨⟨Z453,Z3837,Z453,Z453⟩,(R u96 Z1419 96),(R u121 Z2098 121),Z2845⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4104,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,(R u91 Z1572 91),Z2337,(R Z3100 u122 122)⟩,⟨Z1003,(R u43 Z1763 43),Z2472,Z3327⟩,⟨(R (R Z1184 u8 8) u32 32),(R u70 Z1938 70),Z2712,Z3637⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3875,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1466,(R Z2164 u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z840,Z4121,Z840,Z840⟩,(R u96 Z1626 96),Z2360,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z1053 u69 69),Z1826,(R u57 Z2505 57),Z3385⟩,⟨(R u57 Z1234 57),(R u7 Z1974 7),Z2755,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3756,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1309,Z2022,(R Z2805 u114 114)⟩,⟨⟨(R u6 Z648 6),Z4044,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1511 96),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z925,(R (R Z4150 u50 50) u114 114),Z925,Z925⟩,(R u65 Z1673 65),Z2390,(R Z3263 u125 125)⟩,⟨(R u70 Z1100 70),Z1866,Z2630,Z3517⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3813,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1390,(R Z2059 u72 72),Z2829⟩,⟨⟨(R u71 Z720 71),Z4078,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),(R Z2325 u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z977 u52 52),Z4166,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1724,(R Z2434 u107 107),(R u96 Z3306 96)⟩,⟨(R u71 Z1144 71),(R u6 Z1909 6),Z2691,Z3595⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3854,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1431,(R Z2112 u107 107),Z2850⟩,⟨⟨(R u1 Z804 1),Z4108,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1578 91),Z2342,Z3158⟩,⟨Z1019,Z1778,Z2479,Z3335⟩,⟨Z1193,(R u70 Z1946 70),(R Z2726 u61 61),Z3652⟩⟩,⟨⟨⟨Z610,Z3879,Z610,Z610⟩,(R Z1477 u125 125),(R Z2168 u122 122),Z2892⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4134,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R u96 Z1632 96),Z2365,Z3211⟩,⟨(R u6 Z1063 6),Z1836,(R u121 Z2528 121),Z3433⟩,⟨(R u121 Z1252 121),Z1979,Z2762,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3762,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1319 u122 122),(R Z2033 u8 8),Z2809⟩,⟨⟨(R u70 Z661 70),Z4049,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1516,(R Z2300 u61 61),(R u121 Z2942 121)⟩,⟨⟨Z931,Z4154,Z931,Z931⟩,(R u65 Z1685 65),(R u43 Z2399 43),(R u96 Z3294 96)⟩,⟨Z1110,Z1880,Z2642,Z3534⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3825,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1403 91),Z2064,Z2836⟩,⟨⟨(R u71 Z732 71),(R (R Z4083 u50 50) u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1563 96),Z2329,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z985,(R (R Z1744 u66 66) u114 114),(R (R Z2458 u44 44) u64 64),(R u96 Z3310 96)⟩,⟨(R u71 Z1152 71),(R u6 Z1918 6),(R Z2695 u114 114),Z3608⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3861,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1451 u61 61),(R (R Z2138 u44 44) u58 58),Z2856⟩,⟨⟨(R u65 Z821 65),Z4112,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1616 96),Z2348,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z1035,(R (R Z1797 u67 67) u107 107),Z2484,Z3372⟩,⟨(R u96 Z1200 96),(R u70 Z1951 70),Z2742,Z3658⟩⟩,⟨⟨⟨Z618,Z3883,Z618,Z618⟩,Z1481,(R u43 (R u11 Z2188 11) 43),Z2900⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,(R u96 Z1637 96),Z2369,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z1071 6),Z1842,(R Z2537 u114 114),Z3443⟩,⟨(R u121 Z1260 121),(R u71 Z1994 71),(R Z2776 u50 50),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3784,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u91 (R Z1369 u75 75) 91),Z2040,Z2814⟩,⟨⟨(R u70 Z670 70),Z4055,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1520 96),Z2306,(R u121 Z3026 121)⟩,⟨⟨(R u91 Z939 91),Z4158,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1695,Z2416,Z3298⟩,⟨(R u7 Z1122 7),Z1886,Z2646,Z3564⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3829,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u91 Z1410 91),(R u57 (R u43 Z2076 43) 57),Z2840⟩,⟨⟨(R (R (R Z763 u8 8) u15 15) u32 32),Z4087,(R (R (R Z763 u8 8) u15 15) u32 32),(R (R (R Z763 u8 8) u15 15) u32 32)⟩,(R u96 (R u91 Z1567 91) 96),Z2333,Z3095⟩,⟨Z998,(R u43 Z1751 43),Z2467,Z3319⟩,⟨Z1158,(R u6 Z1924 6),Z2700,Z3620⟩⟩,⟨⟨⟨(R u12 (R u11 Z535 11) 12),Z3866,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,Z1459,Z2154,Z2862⟩,⟨⟨(R u65 Z832 65),Z4117,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1622 96),Z2356,Z3200⟩,⟨Z1043,(R (R Z1820 u44 44) u52 52),Z2488,Z3378⟩,⟨(R Z1212 u72 72),(R u7 Z1967 7),(R Z2750 u125 125),Z3670⟩⟩,⟨⟨⟨(R Z627 u69 69),Z4032,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,Z2263,Z2907⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4142,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u1 Z1644 1),Z2377,Z3244⟩,⟨Z1079,Z1849,(R (R Z2616 u52 52) u59 59),Z3472⟩,⟨Z1286,(R u71 Z2002 71),Z2787,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1295 u58 58),Z2016,(R Z2801 u114 114)⟩,⟨⟨(R u6 Z642 6),(R (R Z4041 u50 50) u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1508 96),(R (R Z2274 u76 76) u107 107),(R u57 Z2926 57)⟩,⟨⟨Z911,(R (R Z4147 u50 50) u114 114),Z911,Z911⟩,(R u1 Z1659 1),Z2385,(R Z3259 u125 125)⟩,⟨(R u70 Z1095 70),Z1858,Z2625,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3803,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 (R Z1374 u75 75) 91),Z2049,Z2821⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1532,Z2317,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z973 u52 52),Z4163,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1718 u2 2) u50 50),(R Z2430 u107 107),(R u96 Z3303 96)⟩,⟨(R u7 Z1130 7),(R Z1900 u69 69),Z2682,Z3589⟩⟩,⟨⟨⟨Z454,Z3839,Z454,Z454⟩,Z1428,(R u121 Z2100 121),Z2846⟩,⟨⟨(R u1 Z795 1),Z4105,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1573 91),Z2339,(R Z3101 u122 122)⟩,⟨Z1004,(R Z1769 u3 3),Z2474,Z3328⟩,⟨(R (R Z1187 u8 8) u32 32),(R u70 Z1940 70),(R Z2721 u61 61),Z3641⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3876,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1468,Z2165,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z845,Z4122,Z845,Z845⟩,(R u96 Z1628 96),Z2361,(R Z3208 u125 125)⟩,⟨(R Z1055 u69 69),Z1827,(R u57 Z2506 57),Z3386⟩,⟨(R u121 (R u91 Z1246 91) 121),(R u7 Z1976 7),Z2756,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3758,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1312,Z2023,Z2806⟩,⟨⟨(R u6 Z650 6),Z4045,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1512,Z2289,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z926 91),(R (R Z4151 u50 50) u114 114),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1676 65),(R u43 Z2393 43),Z3291⟩,⟨(R u70 Z1102 70),(R Z1874 u5 5),Z2633,Z3519⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u12 Z1391 12),(R Z2060 u72 72),Z2833⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R (R Z1559 u15 15) u27 27) u32 32),(R Z2326 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z978,Z4167,Z978,Z978⟩,Z1730,Z2435,Z3307⟩,⟨(R u71 Z1146 71),(R u6 Z1912 6),Z2692,Z3596⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3858,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1433,Z2117,Z2853⟩,⟨⟨(R u1 Z806 1),Z4109,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1579 91),Z2343,Z3178⟩,⟨(R Z1027 u5 5),Z1784,Z2480,Z3337⟩,⟨(R u96 Z1194 96),(R u70 Z1947 70),Z2729,Z3653⟩⟩,⟨⟨⟨Z612,Z3880,Z612,Z612⟩,(R Z1478 u125 125),(R Z2169 u122 122),Z2896⟩,⟨⟨Z872,Z4135,Z872,Z872⟩,(R u96 Z1634 96),Z2366,Z3231⟩,⟨(R u6 Z1065 6),Z1837,(R u121 Z2529 121),Z3436⟩,⟨(R u121 (R u91 Z1255 91) 121),(R u71 Z1988 71),Z2767,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3763,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1320 u122 122),(R Z2034 u8 8),Z2811⟩,⟨⟨(R u70 Z664 70),Z4051,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,(R Z2302 u61 61),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z933 91),Z4155,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1687,Z2410,Z3295⟩,⟨(R u7 Z1116 7),Z1881,Z2643,Z3545⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3826,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1405 91),(R u57 (R u43 Z2067 43) 57),Z2837⟩,⟨⟨(R Z735 u75 75),Z4084,(R Z735 u75 75),(R Z735 u75 75)⟩,(R u96 Z1564 96),Z2330,Z3083⟩,⟨Z986,(R (R Z1745 u66 66) u114 114),(R (R Z2460 u44 44) u64 64),Z3311⟩,⟨(R u71 Z1153 71),(R u6 Z1920 6),(R Z2696 u114 114),Z3610⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3862,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R Z1453 u61 61),(R (R Z2140 u44 44) u58 58),Z2857⟩,⟨⟨(R u65 Z824 65),Z4114,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1617 96),Z2351,(R (R Z3183 u58 58) u61 61)⟩,⟨Z1037,(R (R Z1798 u67 67) u107 107),Z2485,Z3373⟩,⟨Z1202,Z1952,Z2745,Z3661⟩⟩,⟨⟨⟨Z619,Z3884,Z619,Z619⟩,Z1486,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2902⟩,⟨⟨(R Z892 u66 66),Z4139,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u96 Z1638 96),Z2371,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u6 Z1073 6),Z1846,Z2594,Z3446⟩,⟨(R u121 Z1261 121),(R u71 Z1997 71),Z2781,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3786,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u91 Z1370 91),Z2042,Z2815⟩,⟨⟨(R u70 Z673 70),(R (R Z4056 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1522 96),Z2309,(R u121 Z3027 121)⟩,⟨⟨(R u91 Z942 91),Z4159,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1698,Z2418,(R u96 Z3299 96)⟩,⟨(R u7 Z1124 7),Z1889,Z2678,Z3566⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3830,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u96 Z1412 96),(R u57 (R u43 Z2078 43) 57),Z2841⟩,⟨⟨Z769,Z4088,Z769,Z769⟩,(R u96 Z1569 96),Z2334,Z3096⟩,⟨Z999,Z1752,Z2468,Z3320⟩,⟨Z1163,(R u6 Z1925 6),Z2703,Z3629⟩⟩,⟨⟨⟨(R u12 Z538 12),Z3868,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1460,Z2156,Z2863⟩,⟨⟨(R u65 Z834 65),Z4118,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1623 96),Z2357,Z3204⟩,⟨Z1045,(R (R Z1823 u44 44) u52 52),(R u57 Z2499 57),Z3380⟩,⟨Z1216,(R u7 Z1968 7),(R Z2751 u125 125),Z3671⟩⟩,⟨⟨⟨(R Z628 u69 69),Z4036,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1491,Z2266,Z2908⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4143,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u1 Z1647 1),Z2381,Z3245⟩,⟨(R u70 Z1086 70),Z1850,(R (R Z2618 u52 52) u59 59),Z3491⟩,⟨(R Z1291 u58 58),(R u71 Z2003 71),Z2788,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1297,Z2017,(R Z2802 u114 114)⟩,⟨⟨(R u6 Z644 6),Z4042,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1509 96),Z2276,(R u57 Z2927 57)⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4148 u50 50) u114 114),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1661,(R u43 Z2387 43),(R Z3260 u125 125)⟩,⟨(R u70 Z1097 70),Z1860,Z2627,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3805,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,Z2051,Z2823⟩,⟨⟨Z682,Z4061,Z682,Z682⟩,Z1534,Z2320,Z3052⟩,⟨⟨(R Z975 u52 52),Z4164,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1720,(R Z2431 u107 107),Z3304⟩,⟨(R u71 Z1139 71),(R Z1901 u69 69),Z2683,Z3591⟩⟩,⟨⟨⟨Z457,Z3840,Z457,Z457⟩,Z1429,(R u121 Z2107 121),Z2847⟩,⟨⟨(R u1 Z798 1),(R (R Z4106 u50 50) u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,Z2340,(R Z3102 u122 122)⟩,⟨Z1009,Z1773,Z2475,Z3331⟩,⟨Z1190,(R u70 Z1941 70),(R Z2722 u61 61),Z3642⟩⟩,⟨⟨⟨Z607,Z3877,Z607,Z607⟩,Z1471,(R Z2166 u122 122),Z2890⟩,⟨⟨Z847,Z4132,Z847,Z847⟩,(R u96 Z1630 96),Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z1056 u69 69),Z1828,(R Z2511 u50 50),Z3388⟩,⟨(R u121 Z1249 121),(R u7 Z1977 7),Z2757,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3759,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1317 u122 122),Z2025,Z2807⟩,⟨⟨(R u6 Z651 6),Z4046,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1513,(R Z2297 u61 61),(R u121 Z2937 121)⟩,⟨⟨Z928,(R (R Z4152 u50 50) u114 114),Z928,Z928⟩,(R u65 Z1679 65),(R u43 Z2394 43),Z3292⟩,⟨(R u70 Z1103 70),(R Z1875 u5 5),Z2639,Z3521⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3823,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u12 Z1395 12),(R Z2061 u72 72),Z2834⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 (R u91 Z1561 91) 96),(R Z2327 u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z981,(R (R Z1742 u66 66) u114 114),Z2437,(R u96 Z3308 96)⟩,⟨(R u71 Z1148 71),(R u6 Z1914 6),Z2693,Z3602⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3859,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1434,Z2124,Z2854⟩,⟨⟨(R u1 Z808 1),Z4110,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1614 96),Z2345,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z1032,(R (R Z1794 u67 67) u107 107),Z2482,Z3339⟩,⟨Z1196,(R u70 Z1949 70),Z2736,Z3654⟩⟩,⟨⟨⟨Z613,Z3881,Z613,Z613⟩,(R Z1479 u125 125),(R u43 Z2181 43),Z2897⟩,⟨⟨Z873,Z4136,Z873,Z873⟩,(R u96 Z1635 96),Z2367,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z1067 6),Z1839,(R u121 Z2531 121),Z3437⟩,⟨(R u121 (R u91 Z1257 91) 121),(R u71 Z1991 71),Z2768,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3767,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1321 u122 122),(R Z2035 u8 8),Z2812⟩,⟨⟨(R u70 Z667 70),Z4052,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1518 96),Z2303,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z935 91),Z4156,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1693,Z2411,Z3296⟩,⟨(R u7 Z1118 7),Z1883,Z2644,Z3550⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3827,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u96 (R u91 Z1406 91) 96),(R u57 Z2070 57),Z2838⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,(R u96 (R u91 Z1565 91) 96),Z2331,Z3086⟩,⟨Z990,Z1746,Z2462,Z3317⟩,⟨(R u71 Z1155 71),(R u6 Z1921 6),(R Z2697 u114 114),Z3611⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3863,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R Z1454 u61 61),(R (R Z2141 u44 44) u58 58),Z2858⟩,⟨⟨(R u65 Z828 65),Z4115,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1618 96),Z2352,(R (R Z3184 u58 58) u64 64)⟩,⟨Z1039,Z1799,Z2486,Z3375⟩,⟨(R u96 Z1204 96),(R u7 Z1962 7),(R Z2747 u125 125),Z3663⟩⟩,⟨⟨⟨Z622,Z3885,Z622,Z622⟩,Z1487,Z2260,Z2903⟩,⟨⟨(R (R Z894 u66 66) u114 114),(R (R Z4140 u50 50) u114 114),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u96 Z1639 96),Z2372,Z3242⟩,⟨(R u6 Z1076 6),Z1847,Z2606,Z3469⟩,⟨Z1269,(R u71 Z1999 71),Z2782,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3787,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u91 (R Z1371 u75 75) 91),Z2043,Z2817⟩,⟨⟨(R u70 Z674 70),Z4057,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1523 96),Z2311,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z947 u67 67),Z4160,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1704,Z2422,(R u96 Z3300 96)⟩,⟨(R u7 Z1126 7),Z1890,Z2679,Z3568⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3833,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u96 Z1414 96),(R u57 Z2081 57),Z2843⟩,⟨⟨(R u96 Z775 96),Z4089,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1570 96),Z2335,Z3098⟩,⟨Z1001,(R u43 Z1754 43),Z2470,Z3321⟩,⟨Z1170,Z1926,Z2704,Z3632⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3873,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1462,Z2158,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4119,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1624 96),Z2358,(R (R Z3205 u122 122) u125 125)⟩,⟨Z1048,(R (R Z1824 u44 44) u52 52),(R u57 Z2502 57),Z3382⟩,⟨(R u57 Z1223 57),(R u7 Z1971 7),(R Z2752 u125 125),Z3675⟩⟩,⟨⟨⟨Z633,Z4037,Z633,Z633⟩,Z1499,(R (R Z2271 u76 76) u107 107),Z2909⟩,⟨⟨Z898,Z4144,Z898,Z898⟩,(R u1 Z1650 1),Z2382,Z3254⟩,⟨(R u70 Z1089 70),Z1851,(R (R Z2619 u52 52) u59 59),Z3495⟩,⟨(R Z1292 u58 58),(R u71 Z2004 71),Z2793,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438192 ok2438192)
