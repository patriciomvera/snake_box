import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1720498) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 12080021509) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472891) (lf 12617996332616565440534)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 12214255633) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238511067168) (lf 139103322218701)) (node (node (lf 10134659209) (lf 3244331) (lf 10134659209) (lf 10134659209)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 6375596059) (lf 3539287) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542185) (lf 16913465468) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 1711436586065690684) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 15301640197) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401632412) (lf 16711885015)) (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 12913153249393488019486)) (node (node (lf 972878685320429716) (lf 3506487) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550824083) (lf 125357211287616) (lf 12550824083) (lf 12550824083)) (lf 58829174317131) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 3342691) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280873) (lf 15101206735) (lf 1135037413930598604))) (node (node (node (lf 1368199) (lf 69827243663455) (lf 1368199) (lf 1368199)) (node (lf 3825541157) (lf 12080021511) (lf 3825541157) (lf 3825541157)) (lf 69823216705583) (lf 121510733439131)) (node (node (lf 46732801122323) (lf 3490067) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 14631108648) (lf 7449468971) (lf 7449468971)) (lf 14161633475) (lf 140202699579599)) (node (node (lf 120409073868947) (lf 3522881) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 3422871587) (lf 3539313) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 14430134419) (lf 61030076833839))) (node (node (node (lf 1679517) (lf 140203706269886) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 15301640199) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866551) (lf 68725718556749)) (node (node (lf 47830836371475) (lf 3293473) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 15369674949) (lf 12986944727638820388896)) (node (node (lf 12684861595) (lf 3490127) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091763) (lf 128657893703776) (lf 105015777091763) (lf 105015777091763)) (lf 15906513101) (lf 109412288176133265261412394)) (node (node (lf 55528894308389) (lf 3506557) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 121510599237829) (lf 1144045712428351662)))) (node (node (node (node (lf 548899) (lf 140754200232120) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 12482723845) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021037) (lf 999917878962176150)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 12885426193) (lf 1417261) (lf 1417261)) (lf 141300197744829) (lf 8265136760400524181660)) (node (node (lf 14563942551) (lf 3211569) (lf 14563942551) (lf 14563942551)) (node (lf 3691405347) (lf 14631256122) (lf 3691405347) (lf 3691405347)) (lf 14564253893) (lf 6913024035)) (node (node (lf 10805829787) (lf 3277151) (lf 10805829787) (lf 10805829787)) (lf 12416639157) (lf 14966972619) (lf 7315693645))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 15704342533) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244535) (lf 136904298930389)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 2031633) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 140202833862875)) (node (node (lf 1269787) (lf 3227961) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 138551351017536) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 129757741613220)) (node (node (lf 12953329823) (lf 3424615) (lf 12953329823) (lf 12953329823)) (lf 16711688377) (lf 5839167571) (lf 1135037413527748780))) (node (node (node (lf 237585) (lf 1720444884831944766) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 12482723847) (lf 92919941079177) (lf 92919941079177)) (lf 96114251527134608588390430) (lf 120410684874907)) (node (node (lf 10537312403) (lf 3227925) (lf 10537312403) (lf 10537312403)) (node (lf 91277957943850287122169894) (lf 128654135607336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 55531042021443) (lf 9371954918371161194654)) (node (node (lf 2214830107) (lf 3227973) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 16644751446) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 843817)) (node (node (lf 87650737709102135901454371) (lf 3473779) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 102816351084699) (lf 1744981) (lf 69826438291503))) (node (node (node (lf 385041) (lf 141304358969569) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 15704342535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833759) (lf 123709890978005)) (node (node (lf 10256777031044682629126) (lf 3227941) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288703017) (lf 139650057355316) (lf 3288703017) (lf 3288703017)) (lf 47834057990211) (lf 141302345490593)) (node (node (lf 14832378013) (lf 3227987) (lf 14832378013) (lf 14832378013)) (node (lf 105015642841239) (lf 126459138850916) (lf 105015642841239) (lf 105015642841239)) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 95119098552483) (lf 3408255) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 972894631594852500) (lf 909361)))) (node (node (node (node (lf 1597573) (lf 8523849851) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 14227767301) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472885) (lf 1777753)) (node (node (lf 401425) (lf 3326211) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 1826911)) (node (node (lf 12416458901) (lf 3424565) (lf 12416458901) (lf 12416458901)) (node (lf 12282405043) (lf 128655343566906) (lf 12282405043) (lf 12282405043)) (lf 118761216065732) (lf 1876069)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (lf 136902151184567) (lf 16040845519) (lf 68726792429613))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356211759) (lf 16711885013)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 3506491) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 123159530176596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314784459) (lf 6913024071)) (node (node (lf 123708011454621) (lf 3391851) (lf 123708011454621) (lf 123708011454621)) (lf 94905178124558541550665770) (lf 5839151123) (lf 7449960527))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 828759099802173604) (lf 14227767303) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117051) (lf 990912328639266970)) (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (lf 13758931139) (lf 1843297)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (node (lf 34638441930775) (lf 15302606948) (lf 34638441930775) (lf 34638441930775)) (lf 7315628109) (lf 61030211084387)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 51133264076821) (lf 140203773485263))) (node (node (node (lf 385055) (lf 141304224751809) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 16912449543) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 121510733455565)) (node (node (lf 12282224791) (lf 3227943) (lf 12282224791) (lf 12282224791)) (node (lf 106114751783081) (lf 117659958689846) (lf 106114751783081) (lf 106114751783081)) (lf 12027736546106338197510) (lf 9445746397716005191888)) (node (node (lf 8117414157133615939732) (lf 3424597) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552530070) (lf 139653278580836) (lf 855785096552530070) (lf 855785096552530070)) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 52232775720983) (lf 1007715)))) (node (node (node (node (lf 1335443) (lf 8523833403) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1785861) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971869) (lf 14564384981)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 141300197728417) (lf 69825498701903)) (node (node (lf 12416458889) (lf 3359031) (lf 12416458889) (lf 12416458889)) (node (lf 12550856883) (lf 116561118134336) (lf 12550856883) (lf 12550856883)) (lf 118761216065672) (lf 59930162520101)) (node (node (lf 14966841503) (lf 3539297) (lf 14966841503) (lf 14966841503)) (lf 106115288703145) (lf 6510223439) (lf 139104127639757))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1105937) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 2040025)) (node (node (lf 14161207443) (lf 3293455) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 102265856147496) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 16644735060) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (lf 94905178124557991190806554) (lf 14295916739) (lf 7449927727))) (node (node (node (lf 1417361) (lf 140754603065566) (lf 1417361) (lf 1417361)) (node (lf 828759099802157192) (lf 1785863) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200686117039) (lf 68725987057749)) (node (node (lf 14295670933) (lf 3277083) (lf 14295670933) (lf 14295670933)) (node (lf 12819226791) (lf 117659824472116) (lf 12819226791) (lf 12819226791)) (lf 125907840311491) (lf 12986944728738600517712)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 16913219708) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738507) (lf 61030076801067)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 12544200348022960848916) (lf 1144045712696983758))) (node (node (node (lf 1302673) (lf 1157564759124410560) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 11274616849) (lf 102816082649251) (lf 102816082649251)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 118209782145171) (lf 3424553) (lf 118209782145171) (lf 118209782145171)) (node (lf 864788446912512144) (lf 126456051843126) (lf 864788446912512144) (lf 864788446912512144)) (lf 14430101703) (lf 9445746397715736690848)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 7315742821)) (node (node (lf 125906229502117) (lf 1089553) (lf 125906229502117) (lf 125906229502117)) (lf 95507501207548606221221916) (lf 103366625961301253300994070) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 141303956054201) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 12080685108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665325) (lf 119311441748167)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 12215001142) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208974138999439392) (lf 139103322218653)) (node (node (lf 12416376981) (lf 3260715) (lf 12416376981) (lf 12416376981)) (node (lf 3557187619) (lf 105565599039546) (lf 3557187619) (lf 3557187619)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (node (lf 1405158271937331240) (lf 17047683198) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 14966989007) (lf 68726792478797))) (node (node (node (lf 73733) (lf 1711436586065559612) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 15301910628) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 1777879)) (node (node (lf 5570207763) (lf 3293449) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 12913288357932668928030)) (node (node (lf 972878684649324680) (lf 3522871) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6863008549520194945170) (lf 126456722931776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829040083011) (lf 15839568068)) (node (node (lf 10625612834976808796176) (lf 3391845) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 16711622837) (lf 15101206733) (lf 1135037413930598572))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 12080701492) (lf 3825606697) (lf 3825606697)) (lf 69823216705567) (lf 121510733373595)) (node (node (lf 46732801187861) (lf 3522835) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 945866985711370435) (lf 140202699579551)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (lf 6241755211) (lf 130857387475110)) (node (node (lf 6644097059) (lf 3359091) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 14698569923) (lf 69826438324303))) (node (node (node (lf 1679533) (lf 141304359002361) (lf 1679533) (lf 1679533)) (node (lf 58827026554915) (lf 15301927012) (lf 58827026554915) (lf 58827026554915)) (lf 140200551866543) (lf 68725718556701)) (node (node (lf 47832446984211) (lf 3391779) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416622121) (lf 128654940913716) (lf 35737416622121) (lf 35737416622121)) (lf 125908377247941) (lf 141302345490653)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (node (lf 101717107957911) (lf 16644833376) (lf 101717107957911) (lf 101717107957911)) (lf 14832738501) (lf 109412288176132714901618730)) (node (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 121510330671253) (lf 909421)))) (node (node (node (node (lf 9518817198302440767492) (lf 16711876792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 972895731106496662)) (node (node (lf 927837191354318982) (lf 3260675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 12886089792) (lf 3288703019) (lf 3288703019)) (lf 106115691389105) (lf 9298167940976811278492)) (node (node (lf 12416376969) (lf 3244337) (lf 12416376969) (lf 12416376969)) (node (lf 3691405331) (lf 123157785346106) (lf 3691405331) (lf 3691405331)) (lf 13356277897) (lf 7181459523)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 16040714443) (lf 8389501005))) (node (node (node (lf 1122437) (lf 141304224653533) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 15704563818) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244527) (lf 15101272277)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 2031761) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 32437673631771) (lf 3359035) (lf 32437673631771) (lf 32437673631771)) (node (lf 29140480991253) (lf 139650862661696) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 129757741613220)) (node (node (lf 15100813471) (lf 3457383) (lf 15100813471) (lf 15100813471)) (lf 16711622825) (lf 5704933443) (lf 1957999))) (node (node (node (lf 368657) (lf 14093884496544365527102) (lf 368657) (lf 368657)) (node (lf 97318121824393) (lf 12483354682) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405495) (lf 999920078253867210)) (node (node (lf 12147925139) (lf 3277077) (lf 12147925139) (lf 12147925139)) (node (lf 11879702699) (lf 16644374568) (lf 11879702699) (lf 11879702699)) (lf 55531042086981) (lf 9371954918371161129118)) (node (node (lf 1946378261) (lf 3342661) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 138552827412566) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315529805) (lf 827433)) (node (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (lf 7010609527555859234970) (lf 48933972369429) (lf 140203773485287))) (node (node (node (lf 647185) (lf 141304358969537) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 15704580202) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7084410014100092207262) (lf 123709890977997)) (node (node (lf 10671546515) (lf 3309861) (lf 10671546515) (lf 10671546515)) (node (lf 4362477613) (lf 102266795671606) (lf 4362477613) (lf 4362477613)) (lf 56630687883331) (lf 141302345474265)) (node (node (lf 12684861589) (lf 3277139) (lf 12684861589) (lf 12684861589)) (node (lf 100617327796375) (lf 128658162139236) (lf 100617327796375) (lf 100617327796375)) (lf 1695823) (lf 131407411765419)) (node (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 990909030104334484) (lf 893009)))) (node (node (node (node (lf 1204359) (lf 8389615723) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 14228168788) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472877) (lf 53332287348821)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 141300197728441) (lf 53332690001999)) (node (node (lf 14563942549) (lf 3473717) (lf 14563942549) (lf 14563942549)) (node (lf 12550840499) (lf 16644522042) (lf 12550840499) (lf 12550840499)) (lf 972891882010476680) (lf 6778806341)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (lf 12416639145) (lf 8781650092566125297862) (lf 139104127639781))) (node (node (node (lf 1105927) (lf 140754468831452) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 16912523388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356211743) (lf 16711950553)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 140202833862863)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 125358553464916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416439491) (lf 6912794663)) (node (node (lf 15101075617) (lf 3441003) (lf 15101075617) (lf 15101075617)) (lf 94905178124558541550665754) (lf 12470386349580669698066) (lf 7449960495))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 792726454291169416) (lf 14228185172) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691372719) (lf 999919527894007962)) (node (node (lf 117110136283283) (lf 3162395) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 14295802051) (lf 53332690051161)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 15436824678) (lf 34638307581975) (lf 34638307581975)) (lf 100344827939109294114947140) (lf 61030211084331)) (node (node (lf 12013854883) (lf 3187075) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 12544200349672429731908) (lf 140203773485231))) (node (node (node (lf 647199) (lf 141304224555201) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 16912539772) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 139103053766869)) (node (node (lf 14429708439) (lf 3309863) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 14631223350) (lf 106114751766697) (lf 106114751766697)) (lf 13893165251) (lf 8302034753247350751392)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (node (lf 828762948696850582) (lf 128658296356966) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449747535) (lf 129758144315562)) (node (node (lf 99517413531813) (lf 57349) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 52232641470535) (lf 1007699)))) (node (node (node (node (lf 1597587) (lf 8255266875) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 1785989) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 15101272279)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 141300197630113) (lf 69825498701855)) (node (node (lf 14564139169) (lf 3408183) (lf 14564139169) (lf 14564139169)) (node (lf 12282388643) (lf 117660629778496) (lf 12282388643) (lf 12282388643)) (lf 118761216049288) (lf 55531981545509)) (node (node (lf 8191210140627843104918) (lf 3162467) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953526453) (lf 6510223437) (lf 139104127639725))) (node (node (node (lf 581639) (lf 139104060407996) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 1187975) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148527) (lf 122610379350219)) (node (node (lf 12013756563) (lf 3326223) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 3375425) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (lf 981897982156300482) (lf 15973802182)) (node (node (lf 2885984291) (lf 3441009) (lf 2885984291) (lf 2885984291)) (lf 105016045559979) (lf 14295916691) (lf 8523735119))) (node (node (node (lf 1679505) (lf 140754603065534) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 1785991) (lf 1400875) (lf 1400875)) (lf 140200686117023) (lf 53332555767837)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 14631206964) (lf 16040452263) (lf 16040452263)) (lf 125908377182403) (lf 12986944728738600517664)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 17047437438) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480331) (lf 109412288176133265261609034)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026797) (lf 12544200349672429617172) (lf 1144045712696983726))) (node (node (node (lf 1433745) (lf 1157564759124213952) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 11275477032) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779568176) (lf 123709890928845)) (node (node (lf 118209782210711) (lf 3457321) (lf 118209782210711) (lf 118209782210711)) (node (lf 864788446778294416) (lf 128655075131446) (lf 864788446778294416) (lf 864788446778294416)) (lf 15503843527) (lf 9445746396616225063072)) (node (node (lf 6375612447) (lf 3424599) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 16644915306) (lf 35737953558581) (lf 35737953558581)) (lf 7449862223) (lf 8389501035)) (node (node (lf 6641602578041397330052) (lf 1187973) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187765) (lf 12617996333166656897046) (lf 679987))))) (node (node (node (node (node (lf 286739) (lf 17181909208) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 12214255621) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 122609976533143)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 12482723857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421881) (lf 139103053717709)) (node (node (lf 14563860629) (lf 3309867) (lf 14563860629) (lf 14563860629)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 139654889193596) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 68726792478765))) (node (node (node (lf 172037) (lf 14020088513050138345532) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 15435874309) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808193998979228) (lf 16711885015)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 15704342545) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 123710025195735)) (node (node (lf 972878685320429704) (lf 3178809) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (lf 1486230763086635074) (lf 15839568036)) (node (node (lf 10625756950164884652048) (lf 3424613) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12953526441) (lf 1008921229322190992) (lf 1067481769849749676))) (node (node (node (lf 1188959098322862084) (lf 1720444884832075870) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 89462576903014139050622984) (lf 12214255623) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672815) (lf 122610245066955)) (node (node (lf 10182836931262867980292) (lf 3178773) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 9371954918371161194702)) (node (node (lf 981871590655615122) (lf 3391811) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 126458199326806) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497035) (lf 843877)) (node (node (lf 3422904355) (lf 3391859) (lf 3422904355) (lf 3422904355)) (lf 105015911276699) (lf 14698569875) (lf 69826438324271))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 15435874311) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866527) (lf 12839366271999003951132)) (node (node (lf 47832447049751) (lf 3178789) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362477615) (lf 16644472884) (lf 4362477615) (lf 4362477615)) (lf 8412670172895966150788) (lf 141302345490649)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (lf 15906480325) (lf 131407546245323)) (node (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 990910679573217476) (lf 7449976913)))) (node (node (node (node (lf 1204357) (lf 140754200232120) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 12885426181) (lf 56628540153895) (lf 56628540153895)) (lf 106115557138605) (lf 999917878962077846)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 141300197744825) (lf 9298154428528259072156)) (node (node (lf 14564139159) (lf 3375413) (lf 14564139159) (lf 14564139159)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 14027382921) (lf 7181459491)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (lf 106115288719529) (lf 14966972615) (lf 8389500973))) (node (node (node (lf 1220741) (lf 141304224653501) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 2031621) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244511) (lf 16711885013)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 123710025162959)) (node (node (lf 1270031589472165906) (lf 3391803) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538930286629) (lf 117661971955796) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 1892455)) (node (node (lf 12953329821) (lf 3178857) (lf 12953329821) (lf 12953329821)) (lf 1531963) (lf 5704933395) (lf 7449960551))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 101716168319113) (lf 12885426183) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405487) (lf 999920078253867162)) (node (node (lf 14295408787) (lf 3211543) (lf 14295408787) (lf 14295408787)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 11953868503918561476612) (lf 9371954918370892693662)) (node (node (lf 4093878299) (lf 3162439) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 139652339056726) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 197918938923048)) (node (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (lf 855787295844221098) (lf 51132995625029) (lf 131407411994831))) (node (node (node (lf 253959) (lf 141304358772929) (lf 253959) (lf 253959)) (node (lf 10994736881380318609451) (lf 2031623) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9371810785588751483038) (lf 139103322218715)) (node (node (lf 12282159251) (lf 3162407) (lf 12282159251) (lf 12282159251)) (node (lf 4362477609) (lf 105565330604086) (lf 4362477609) (lf 4362477609)) (lf 56630687948871) (lf 141302345474209)) (node (node (lf 14832345237) (lf 3375445) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 16644866148) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 130857723322570)) (node (node (lf 125905424130211) (lf 3473791) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977629) (lf 990910679573102740) (lf 892977)))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 14362001413) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472861) (lf 14564384981)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 1785873) (lf 4094042157) (lf 4094042157)) (lf 106115557105825) (lf 69825498701911)) (node (node (lf 12416360585) (lf 3506485) (lf 12416360585) (lf 12416360585)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (lf 114362498449544) (lf 6778806309)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 1712209) (lf 130307900350669))) (node (node (node (lf 73735) (lf 140754468831420) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 17046683653) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956087) (lf 1843417)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 102814874558611) (lf 3277117) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 126458065109076) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 8265006124671624773776) (lf 3457387) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 94905178124558541550600218) (lf 14430150867) (lf 8523735143))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828755251310133384) (lf 14362001415) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691372703) (lf 1810525)) (node (node (lf 12147990677) (lf 3195163) (lf 12147990677) (lf 12147990677)) (node (lf 12819226795) (lf 105565196386356) (lf 12819226795) (lf 12819226795)) (lf 15369543875) (lf 53332555735073)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (node (lf 93694038668630720082395158) (lf 15705260138) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14027432139) (lf 59930565173291)) (node (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 12544200349672429731860) (lf 140203773452495))) (node (node (node (lf 647215) (lf 141303956119745) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 17046683655) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260897) (lf 121510733455517)) (node (node (lf 14429905047) (lf 3326247) (lf 14429905047) (lf 14429905047)) (node (lf 797232803100295312) (lf 123157516910646) (lf 797232803100295312) (lf 797232803100295312)) (lf 14430036163) (lf 9445746397716005191840)) (node (node (lf 2214846491) (lf 3539285) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 16644882534) (lf 855785096552431766) (lf 855785096552431766)) (lf 5302214727) (lf 130857655943338)) (node (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 52232641470487) (lf 1007667)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 15033171973) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 136904298930391)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 7121298999747529801888) (lf 69825364418639)) (node (node (lf 828750302433935496) (lf 3424567) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12282388627) (lf 14631305280) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 7315693605)) (node (node (lf 1318945) (lf 3195235) (lf 1318945) (lf 1318945)) (lf 136902151184565) (lf 12396644407632502292496) (lf 139104127590605))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 11274616839) (lf 2751782949) (lf 2751782949)) (lf 34638576148511) (lf 122610379350171)) (node (node (lf 7748434236364146507923) (lf 3358995) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 3408193) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (lf 1053955576194228418) (lf 15973802150)) (node (node (lf 6644080675) (lf 3457393) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 14698602707) (lf 8523735087))) (node (node (node (lf 1679493) (lf 140754602934462) (lf 1679493) (lf 1679493)) (node (lf 32438747504683) (lf 15033171975) (lf 32438747504683) (lf 32438747504683)) (lf 105015911309487) (lf 68725987057741)) (node (node (lf 7822230220957683957892) (lf 3211553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 123157382692916) (lf 16040583343) (lf 16040583343)) (lf 14295867589) (lf 12986944728738600452128)) (node (node (lf 10805813403) (lf 3391821) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 125359358771296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 109412288176133265261609002)) (node (node (lf 55528894275619) (lf 3441021) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 119311307530389) (lf 1076488969238724782))) (node (node (node (lf 1695889) (lf 1157564758855778496) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 12080021521) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238779568160) (lf 139103322218709)) (node (node (lf 7896026205551422750854) (lf 3162411) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 16644489270) (lf 1466419) (lf 1466419)) (lf 15503909063) (lf 6913040483)) (node (node (lf 2080595991) (lf 3473751) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 138554169589866) (lf 31339772813353) (lf 31339772813353)) (lf 100949364644900102929465414) (lf 7315742797)) (node (node (lf 8412490009117514285188) (lf 11274616837) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187757) (lf 12617969311018801217558) (lf 1666398938913718322))))) (node (node (node (node (node (lf 548883) (lf 17181909176) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 12214902838) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021045) (lf 999917878962176198)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 12483436602) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421873) (lf 139103053717661)) (node (node (lf 10805764233) (lf 3457327) (lf 10805764233) (lf 10805764233)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (lf 14027382981) (lf 6913024067)) (node (node (lf 6375858207) (lf 3211615) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 13893198023) (lf 8389501029))) (node (node (node (lf 303109) (lf 14020088513050138345532) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 15436128358) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 15101272277)) (node (node (lf 3422740499) (lf 3195149) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 123710025195727)) (node (node (lf 972878685320413320) (lf 3211577) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33538661834789) (lf 16644571200) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 15369535652)) (node (node (lf 123705863954589) (lf 3408231) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184553) (lf 1728595) (lf 1135037413930401964))) (node (node (node (lf 1384585) (lf 1720444884832075838) (lf 1384585) (lf 1384585)) (node (lf 97318121824421) (lf 12214919222) (lf 97318121824421) (lf 97318121824421)) (lf 69823216672799) (lf 122610245066907)) (node (node (lf 10182981046450943836164) (lf 3195157) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 46734412128323) (lf 8265145767599913156766)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 128657222615126) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 6913040425)) (node (node (lf 6644129827) (lf 3424627) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 8043744303020015894674) (lf 69826438291535))) (node (node (node (lf 253969) (lf 141304359002305) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 15436144742) (lf 58827831861283) (lf 58827831861283)) (lf 140200551833775) (lf 12839492374438441746460)) (node (node (lf 10256632915856606773254) (lf 3195173) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737416605737) (lf 138550545711156) (lf 35737416605737) (lf 35737416605737)) (lf 1630279) (lf 141302345490641)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (lf 15906611405) (lf 131407546245291)) (node (node (lf 88255274414894044026257412) (lf 3383707) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860077) (lf 990910679573217428) (lf 7449976881)))) (node (node (node (node (lf 1335429) (lf 140754200232120) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 12885991488) (lf 30239724199971) (lf 30239724199971)) (lf 106115557138589) (lf 999917328870719638)) (node (node (lf 270353) (lf 3293443) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 141300197744817) (lf 9298167940976408625308)) (node (node (lf 10805747849) (lf 3391797) (lf 10805747849) (lf 10805747849)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 14564253833) (lf 106993846205060452603936802)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (lf 12953526455) (lf 16040714439) (lf 68726792429645))) (node (node (node (lf 1351813) (lf 141304224522429) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 2031749) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956091) (lf 1777877)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 140202833862871)) (node (node (lf 1270046982769180699) (lf 3440955) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33538930286613) (lf 14631469140) (lf 33538930286613) (lf 33538930286613)) (lf 129206375243971) (lf 7449927779)) (node (node (lf 15100813469) (lf 3211625) (lf 15100813469) (lf 15100813469)) (lf 33539064487979) (lf 5839151171) (lf 8523735147))) (node (node (node (lf 368669) (lf 14093884496544365527102) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 12886007872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405471) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3227927) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 139649252048936) (lf 12819243183) (lf 12819243183)) (lf 11953940561512599404548) (lf 9371950412022486253726)) (node (node (lf 6241361947) (lf 3211591) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 15034171488) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 1925227)) (node (node (lf 12013838499) (lf 3252619) (lf 12013838499) (lf 12013838499)) (lf 855787295844221082) (lf 51132995624981) (lf 131407411994799))) (node (node (node (lf 647175) (lf 141304224751841) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 2031751) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 123709890977949)) (node (node (lf 14429642899) (lf 3211559) (lf 14429642899) (lf 14429642899)) (node (lf 91880723694654925561987088) (lf 116560447045686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12027664488512300269574) (lf 141302345375905)) (node (node (lf 14832607389) (lf 3391829) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552530086) (lf 138553766936676) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436465223) (lf 130857723322538)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311925) (lf 1761367) (lf 1657385143260282928)))) (node (node (node (node (lf 1597575) (lf 8523833451) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 14362386518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971885) (lf 136903762043093)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 1786001) (lf 7315267629) (lf 7315267629)) (lf 141300197728433) (lf 53332690001951)) (node (node (lf 14564139157) (lf 3522869) (lf 14564139157) (lf 14564139157)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (lf 118760544960648) (lf 59930162520133)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (lf 16711622839) (lf 5436465229) (lf 130307900350637))) (node (node (node (lf 188423) (lf 140754468700348) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 17046741118) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956079) (lf 16711950553)) (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 100066832859176) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 122610245099727)) (node (node (lf 120407060603027) (lf 3309887) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 128657088397396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 94905178115550791936065562) (lf 14698586323) (lf 7449927759))) (node (node (node (lf 1286289) (lf 140203773386943) (lf 1286289) (lf 1286289)) (node (lf 828759099802173576) (lf 14362402902) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200686117047) (lf 53332555767885)) (node (node (lf 14295474325) (lf 3244315) (lf 14295474325) (lf 14295474325)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 117111747289283) (lf 53332287299617)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 2031834) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980293) (lf 67627280850987)) (node (node (lf 801734203301724323) (lf 3375485) (lf 801734203301724323) (lf 801734203301724323)) (lf 1548349) (lf 12544182333624451366932) (lf 140203773452463))) (node (node (node (lf 9961593105864873607174) (lf 1157564759124410592) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 17046757502) (lf 129205167038635) (lf 129205167038635)) (lf 35738356162593) (lf 139103053766861)) (node (node (lf 100615985488019) (lf 3408169) (lf 100615985488019) (lf 100615985488019)) (node (lf 864788446912544912) (lf 125356540198966) (lf 864788446912544912) (lf 864788446912544912)) (lf 15503777987) (lf 9445746397716005126304)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (node (lf 855784546461073558) (lf 138553901154406) (lf 855784546461073558) (lf 855784546461073558)) (lf 6375989319) (lf 1941613)) (node (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 12617996333166656897094) (lf 811091)))) (node (node (node (node (lf 873787397950718084) (lf 1711436586065690716) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 15033475168) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 15101272279)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 69825364418591)) (node (node (lf 972865490509791368) (lf 3473719) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824099) (lf 123158187999296) (lf 12550824099) (lf 12550824099)) (lf 43435877294147) (lf 13134568224772871192612)) (node (node (lf 53330676293663) (lf 3309923) (lf 53330676293663) (lf 53330676293663)) (lf 12416622761) (lf 14027448525) (lf 139104127590573))) (node (node (node (lf 1237127) (lf 2089087) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 11275395112) (lf 3288670245) (lf 3288670245)) (lf 69823216705591) (lf 121510733439179)) (node (node (lf 1220629) (lf 3391763) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 117659019165736) (lf 4228243499) (lf 4228243499)) (lf 14161600707) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 3440961) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 14631485526) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 15503769766)) (node (node (lf 2886000675) (lf 3482023) (lf 2886000675) (lf 2886000675)) (lf 103916399648939) (lf 14430134467) (lf 69826438324327))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 15033491552) (lf 32438613270563) (lf 32438613270563)) (lf 105015911309471) (lf 68725987057693)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15369609413) (lf 12986944728738332016672)) (node (node (lf 10537361557) (lf 3440973) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579116744491030) (lf 126458870415456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832771277) (lf 109411845445267746617638954)) (node (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 121510330785941) (lf 1144045712696787118))) (node (node (node (lf 1302663) (lf 1157563659344150720) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 12080783412) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779502624) (lf 123709890928797)) (node (node (lf 10805764245) (lf 3195179) (lf 10805764245) (lf 10805764245)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 4228112411) (lf 3490135) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558569) (lf 139653681234026) (lf 35737953558569) (lf 35737953558569)) (lf 14027448523) (lf 7315742765)) (node (node (lf 8412526037914533249156) (lf 11275378728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187741) (lf 12617996333166656798742) (lf 1728691))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19642ed4c7b93b6276263cc61d18ef21d44024c758c2e2022639c86b100d31c61ce880698df18844024c6d804e009417f833506ae31ae5e7890c98d321a44024c678d221822632c6bb0c1d318e3d5873c98bb16dc62e4c618a72194a62fc871100d3176334864c922f227448b4c5b913e27944234c598826019262bc89b12e531264358871189131564b98c53932e2452628c9db12dd313e1d0880a989b279c4f24c4b8d72183a624ca35102228c2623c31d0636007a478c9cf11e131164388c438722201a620c3b11257227c4954c3f90ce20ca61ec027004a0cd261dc391101130e627e8c26986f138428d488780ee221c4594c359106234c0964c338f2620d2618c62d1009221e44388d5025930be4bd8c2d93a227aa615c8b512a3273c4a84c2989ce1cfa613c5b50c2a182a612c31107160dca611c4fd0e7d308646c8903936e240a60fc30107ca0cc260ec56300c9306e3c5878d00a930662068064981b15646064c178b6a185c3044c15856e09a24aac4ad0a821494267895513a6251a5e3c58f178d304e3eb858f0115302613f877497ff1bfc3bc875c97971bfc3c0875a978f0b740454bc5840a075a1ddc3bb16c2204c5b2881716ce2f145e38bcb17fe2f141dd8b61102e2d9c4098b65169e2a6c52f8a1f081610240328c130c9e14a4604886098270eec5b08bcb17fe205c5b383bd10c12fde13c83d497970eec5b0881316ca205c5b38a9b169e2ffc52f8bf708c62f2a608c7ad16bd301e2ad865097ff0eec5b0881716ce297c54d8b4f17fe2fdc3eb8b5f10262d945e28851106e102c50f840900ca20cc3ce8c06981f0e5c1b74bff978a0eec5b0881716ce204c5b28b4f1536297c5ff88531812162c32783bd106d30362ad883298031ffc1e0864c97ff0eec5b0881716ce204c6008b64978b0eec5b0881716ce204c5b28b4f1536297c50f86770cf201942048bff181230345e2885c981b2fdc31e8c0b84de0f42604c46508c6022a5e2c3bb16c2204c5b28817178a2d9a5ffcbff0642297c50f831f003e1ffc1dd8b61169e204c5b2881716ce1af42998653078a30065e2885c97ff0eec5b0881316ca2d3c33b8a9b143e19e4032840917fe30241e74bff97fe0eec5b0881316ca2d3c33b8a9b143e19e40328409102e2d9c52f846317ee30041e98c098c822002603c74516b9301607280e3180526ae4df89aa980708441098baf975e002a600c273078e2fa43294bff969e18fc4004bdd817e17521ddcbdd07762d9a5f8c4c50e452f8e23286c310c12f7e2dd880097bb2fc45b28bdd17be09f413f82771536297c50f8be3169e14e429b853117d2007c045806502820c8433c8bfc87772a6c5ef8bdd04ee287c5f88b6517fe102c0328559178a0eea5ffcbf116ca2f7c5ee876910762f7c5ee8bf117fe2d925f8cbdd17be09f413f82771536297c50f881116ce2d3c29c85370a622fa400f808b00ca2fc40a0832108ca05bc1e74bff84ee2a6c50f855900ca19e45a74bfd879e06643264bf197ba2f7c13e827f1536297c50f881116ce2d3c29c8bf7003e20e60a0864c87772f7c5ee876b0ed209f45f88b6510720eec5f1885b16cd2fc654d8a5f10222d9c5a78bf710b12f765ef827f14be287c5ee8be9169d2fbe5f8897697bb2f7c13e82771536297c50f8bef17ba2d9c4088b65169e04fc09c808b177e01943b686770b22192a5eecbef17be09f413b8a9b14be287c5a7813f02722fdc5ee80650c962fee2b3876c97df2fbc3298b4e97f318443038b8897df2f7c13e827f04ee2d3c54d8a5f143e19445fb8b6710222d945f7867900c92fde35f86bd01152fd644a890f06652fce44380c1110a002a5f8c89f12d92f4600581e317a12fbe33b865117d317142e1801e97cf19dc0324bdf94be2a6c5f38b6717de2f743ba8bdf143e2fa45a785370116118c5f583d497df2f9c5b38bdf14be287c23283d50ffe0c7c190801f17d22d3c35f865297db102c5df4be797be2a6c52f8a1f10222d945a78be70a722f8c1e98beb863e0c8400f4be390222d942058be297cf1dcc5df840b0cf20f4c3ff865097bf2a6c52f8a1f17be05845a7813f17c22f745b3881117c62d945df877297c31dbc3ba82b10ab601925efcbe1143e297c5f3831f003e2d3c54d8a5f143e04fc09c8bd50a722efc3ba8b6510222f7a5f3ca1f14be2a6c1e6819117ce1dbc3ba855b17d2007c5a781390a6e019404582af05b2075a5f4c539169d2f9e0c88a9b14be287c16e808b0fa2162c5b3877310222d945a78139177d2f960ec81d697c72a6c50f881116ca2d3c204853100c92f860a08b4e97bf2d9c5eec7d30fa2022a5edc8b317b3015444388a697af22040054bd58a721dca5e9c00b17a3015444089d311492f3e4f38918979b218c42c4bcb96c62f26431885a978f20dc5e2c86316c52f0e4aa89d312c52f0618f8800977f1e6c3cc8064977b14dc35e864a97770c4c1fd83ce977310fc4234bb78f0e2ed61f78820976713f43034bb189e614cc2614baf80ee22144ea88b2975b221c5d5c8b300ed2ea644b89dc974f0e4c0924ba589fa2e8e10f873e974303d43054b9f89fa2e76112873e973707b45ccc4e10e4d2e5e0238254972b0c444004b9381b217a25c8c1f70e4d2e3e27085e4971b2db45c5c74516e92e2659c8b490c262d8a5c3c02d015e057c0a1807900c9) (q (ReplayFast.packedGroup 6 0x35146cc86890d22195403e80790dc61b2c31d863d1556185c5598aaf102236d440583a7073a12342498a7f1b72279444f89d71046207c1f287770f0e2a1c54f83cf1b121c926dcca8300f628ec42288491af21eac3da843f154e2a8c543873d181208ba6dbc7e10ed936d65418ab3102201ec03c8a8b08de33d44f2889f13ae208c1eb83ef07be29fc64f8a869b6703640934db199fa208a6d7c81f1b5b33f44224dab95561a2430b880b0d1235145598d99155e20442da86910caa0e441c58a8b14fe0fbc41189d7113e2794424842f150e36a618c88009b4f1b6c4118da598f626426ccc68900fa01e4339867d0d95362e18d88009b030bfc1984d4386320f32069c0d3069511d623a86da8d13016c02b8d811a861abc35c86889a87016c02b8d430d1236042de8d8b1b322a0c5558da38c4236866ce8aa310160e543a48a7a9af3205c6bc4d9995661a446cc8aab1566206454386210136025428c8a3b13f613d45f588009b3f1d1454f4c2b985601da6cccd99154613f404d80950c4614626cec09b012a366e27e86210a3136666cc8ce5155536666cc8a7f07462aaa6ccc37905fe2aac310880510e22a2c6ca820d1ac1350e6a18d809b2f0e5c5414d95886a33d41ab8d9393d636464e8891c935327444d44d8f817e17626c6c0f50249362e6c0805b00ae1a3c352868c9b03359c6c04d8980b227ec0e781fa9b0f25e44ed89c49b0b0ea44034d7d9afa17da6c0cd811555360e1eb88229b033604371880497df2fbc6b84d8180fa01e402d80570d9a1a3c6bfc863100935f627385189af716a42e94c6b98d60d6269ac099012a0e5469a4d798f5e21126bbc5c5028535d61c88a829ae70f5c41d4d718b5217526b7c22b0e8535b6115873e9ad719b441b49418a7a194a44ec89d128135a634a88449acb16a432c8d650ba9359e31c8aaa9acb33344134d63874629fa6b0c3ab14f5357e18383589abb109c21f84a308022a1a6adc3571ab308ec23d4d578b5e220a6aac42906b1354e2d585ad17a5354618a8317003d353e4098781104130b61ab8c2d1239353600588ef110b27544424bdb97b601da6a5c2ff06b115163b1875d0a8a14926a4c3a104b1351e1ec847c9a8b1ae454b4bd78d221932452c8a500a92eb65d688a69107220c5eb4d438d4a2a5a6a0c9e118ae175269fc3ef1045320e2de8c829a7b02a4096484b885e212a5e1cbc30a49107e25d855709c9107620f805f08390d9e0e58367069134ee2db864c9a73204441189d7113e27945dc4d37871a34d6112825698b3105462c4d338ac215743914d3184521cfa697c2290e7934b627e8b8c9a5334a4695c6810f3a20ca694cc81106620d43418c589a4f303429d4d258e9213f45ba4d238ac61392690cb430e8a2d1268fcd1b0f3a1e7c5f380651a3b105441b4d1b906620d42098be78cf22f9a68cc45710b9345e1d281b30249345620883469a2713ec39d4d1185e2095a687c21b04a9343610e83729a1713e43064d0989c2341e3bb87229a0b011c0924cfb86262002670c4e70e85332627085ec990f1cf42148c6d840a0d5a624c43f1989243e15680649137011c0914895840a1cf21a9ccfb199228b41a987f50fe600a4013802511ee280419a8915113620144b9889491ef0e8c403435386a6338244ac6110c62321a1a9ca2d1992312450687f5004e00941d183970756280450289fd066a2434487889f112a279447b893d06a628d44088435146231b44378205041a2874512873f0e7a1eac426869509fa2852681c3791011340667e881e99ff0de46754cfd989a275a664ccc919f70de4670cceb1459316e3da8c5a999328b46708ced140231bc50a8807004e00941cb8a0505fe0cd448a889b12e620143088631199133e63bb87ee99c328b431c880b19da28040138025072e0ea41d58a05141a27f417f8335121a243c44f889513ca23dc49e8353146a10d46368847040a08343d5873d14490d4e013802305da09141a9886319c211ea67bc69519eb10d44244cf3985e17da678c9d112f52fbe5f785f699df279c4bb4ced874633ae31c880a99d30e8c4074ce78746202a672c6251015338e2db880099c30fbc5184cdf87be0eca65ac571196931f6014802518f922ee18983fb0689224e03b88931175223645b888d13121a8266ec3e5076532be2de8cae92df25bc4ed899099b70de44054cd9880e20ea66bc14107a9335620888368f8f1f1c42248f993a223e2669c395101533465d48822999f13843914ba997522442666cba912e1332e1bc8806999332245084c8f8896323a663c2250e79331634a884899871f5442c4cc189fa1cea65fc845197b31344c74cbb85b2022a65cccb1127932de36f8cb58ae62112659c39d101132c64ed890e995f1a9430449a393b6268a616cc2d108d32b627e860c99571efc39b4ca989ba179248cc91913ce24ea469c9d311a5329e3088804994b06642374ca3909215ec4234ca187ae20da64fc313079d23564ea88d499330c6464c4c9d8c5a202a649cc931219326e29c8650993310041e74c978bee15e44224c958f762112649c89f13ca2122648c407079d323e18c8370991300a40128c88991b07dc3924c8b89c60192644c5a90bad321e2eb8a10990b0c441c5837091f70f7c4114899913223ea641c6b70a6e194a640c79f00c931fe1d3880698fb) (ReplayFast.packedGroup 6 0x27ec02d84e50136025431c851a86c3075419d8a9b13b22a5c344848d00ae27ec51d805b0caa2abc34785b71002225c5f58c471bd218b4405836115661a541d48db4912f016402d85390ca637a43d4868c83ab276419d8a9b152e1a2403d805913f628ec32a8897155e19cc3c98a8f0e461c942d48613098a174c4b689e712ee27940ea87ab0f962acc34a85f7108a135427388190e7e2a1c0e58beb1245075639e8d6303a9225e19d805700b620741ae868e86c32a5c4ec805700b60cec34785b71002123403d80790f962164430889710d60d84235435d8c5a30da19dc9d9152e1a24246809b012e02544fd805b0caa19b43348aaf151e16a46a88ab3102218cc28c851b09ee1be426284e510ea2a2c405833b06f227744e889710bb202fc08f839701be0d74541433b93f628ec40f8d3f0eee29fc19d87249aff207c6becccd0ba535864e889709aa321a469ac7cb10b1276631c8805154e18e46a88aaf0ef6204c3448a97091a195469a8a8f0cd2202c6be889710d62a1c54583df104a27644ed893d1ac238046cb4d7d95362abc3bd881315661a546808d789a6b2a9c31c8d51155e1dec02d80590f4e204c54b807b00ae27ec51d807d0caa1724347881f10d221d44eb8ab30fbe2a2c4f387af13ca211c21a842f15062a1c69a831914f61d2c54f872510021cf46b1c1cb17d135463448a9701360254336867315362a3c40285a90c26218c55987af102e1a5442289eb13a225ec6be49a593a2269219dc33b03e2248e5f48800923b1d2c53d468995262aac3128689155635fc5498aab1b422acc2468a9715262aac34485bd0c122a0c48e8a8b086a3544415880b15662a0c06f85bd00f601644fd8a3b00fa0de46b183591246250c4f88d9d15461f843da81d5108e205c5534d6395060bfc6b14d51900a2aaa48ec87110091a263448aab1526015c02d86170c3a1a3a344cdf315062abc5498aab152e16f4246805900ae195430480df1aa236cc53f8dfb0d122a1c21188151b7e27744e8891d1bfe2acc6fa8e01884e10a442e886b151537d617f8df506b22a2c1bc886b101137fe5438dbf13ba274448e881515060bfc04c809700f601e441f843f08e237d41ac8a8b06f21272344c655152e2a0c2468a930b7a182406f86070132025c4fd8a3b17d612f425c86530bd20f041e281030d1212745598a8b102237f621a8df49bf72a5c5498df98b7a20026d9cd511b662aaa6fbc2ed090135462468a9315562a5c2de860901be181c6f98a83155e026c04b805700b6195434786f910d221d45598a8b102210d46fa8a7f1aa2211c4f489db13b223ec67d8a869aa316f43da8aa30a0235426fac2ff1a7e0dec6f74df395262aac6f9861d1b4137ce5498aab00ae016c34786171b41374630a8dd09be303d43044def93ba36441ac4dd99286248a0eac8010eda1dbc29c81d51bb137b640b88468d131234344885c9bd707dc1274de980f2015c6f3c0bb028537963c9868c988f27ec51d8c469aa327ec51d8d511001378e1d2849c9aeb078419a4d5d8132025c2138d5d1aea12926aec099012e35726b0c37908f60bb46b04de1843e1cf26efc7ab108d0d764eb89e713ca27744e8891d086a0d7442382051bbb1eac3da873d1545376e27385f6937b26fc4de4dd997d60a026ebc3171001314e2da860692e725cc62983329bab13142e94dd3885e211a2e3c019003a171a602c359180a0d5a45ac8b500ed26564cb8994912f225c54b4dd18b6a2eca44bc8971b9321a45554d6790261dec40f4897955e1a242308a8308a22a2c24686551476016c02b89fb0d1e16dc40082fd17d60c4c1e28a7f0ca60fbc1bd853909762a9c409882313ba225c4888333017e17a43188aaa9283006c0a089408d13123402d80570d122aac431886b10d22abc4308a8b0d161a3c6e48aa70ef616dc32a8a3b13f6200417e831917d60c4c5418a7f06f60fbc41489dd112e244419980bf1ace134c2f44dc98b6e2abc24686551476016c02c89fb1b920f3417e831917d60c4c541868d14fe0dec3bb87a907de136c41489dd112e24446e7c3311b9b07643934dc9947627ec3b388010d1a2faa671c4d50e451a363ff853917aa0f24329468980b2015c4178689062610944358aaa8d1320bc34486eb1b72200402d80570d1a026c04a8a3b00b227ec5f485c30c820f540e6827f0f4e1c94272851a8d1320bc02d80570d1e338c345448d891a2a0c55586891b7718b444f4dab8c22227e1cb880a891b37245458689155636ec5578dab091a2a4c3488655012e025403e80791b9a1b8c42886c70b6e18ec44f86111b6629fc1f782ff06f6373c4ee889712220cc419980bf0bd2049c27083ab153e078453d489f913e36ce04b8095074618c46d9489f95162abc04d8097012a29fc1f782ff06f6373c4eb89dd113e225c4bb8911066602fc3168519023e139c06f85fe9b9f208c41488130eee1db45534dcd955630c43444dcb8b4e20026e4cdab155621ac3448dc78752371631688089b871ddc3924dc190d6026404b8457072212926dfc81507ca208a6decdbd153d23ee40a88fa9b7b026c04a84e10c5e146a6ddc48d0d1201f403c86730cfa1b1a6dcc669152d36ae246868900fa01e436686690d9d123624686891b322aaa61bc09b012a30da6ccc6171009351641181e113c6245c198448d9b56))) (q (ReplayFast.packedGroup 6 0x272e529801e9393293c00f49c7948e007a4e2ca73003d270e52f801e937f29bc00f49b794ee007a4d0ca6b003d267e521801e933b299c00f499b94c6007a4cbca3f003d262e525801e92ff296c00f496b9476007a4b4ca39003d0206040801e80ff01fc00f40438086007a020c041003d00f601e801e806700cc00f493993ea007a041c083003d00fe01f801e80ab24e402a400b9272002a47ac93911e901de4c58076911f262c44748e193162382451c98b114522ae4db88aa912326dc448488b936e222a45fc9cf117d22264e788889253273c49448e9939e23a2467c9cf119d23264e788c89143273c450470f93aa1c3a4abc9d512ad23fe4ea88fe91cf275447348c793aa231a471c9d311c523f64e988fc91db274c476495d93a225724a2c9db1389154e4ed8552896f276c25b41c993b60722055c9db015524b64ed892c9287279c4a248af93ce22ba45cc943117124ce4a189328afb265c2be48b7932e22da4b0c99712fd0b264df82c88ffb27343fe495f93961ff24aec9c70ff925164e187fc920f27243fe470f933a1c3a471c99b0e1d230e4d0870e9183267c38745b392d616ca45fc9690b6515f64b0857c8aa725742a948bd92be154a25bc945096d0b2648382c88393238c0e440ab917e02aa45cc8c3015522de46080aa915f22f40554077917201da455c8b700ed01564578054915322a402a489191560152005c8910015223e447800a9117222c00548899112002a601c039180525062e289409103009c440436786360d9a425c8191095312640c8c4899571c14655480d87562032705c0431c15387e18d8e1e9beb0eac7204c91871e37d2609c31319212ee60218c1281d300dc07441a3811e068a0d2c08f0349031e01280c692ab20645dc42ef81220bba0f3c02703cd079601381e481cf00dc07342178072085a10ac0390429086601c821889df00ec27744f1807613c2267c029099d16760148954899b00a4266404581261672011c0230089031601280c49d3320445da4bcb90262f2a724c2a11c9139364388e4c9d2f026474b4d238062348a282c0430a09169604d85a481bb00b406e42f581320bd217cc09905f10bee04c82fa982b0a2c60a4bc780862f1a11ac041046908be020822e81fb00fc07e42f781320bda101c02f040506d604b81b4846701041194237808208da118c0410461139601884e4840300bc10041fd805e07f20ffc02f03fd07ee01781fa9c9700b47254c378aae30da20fc031083d220637e87070e12002c0f2888113a6239274bc29f05ed3a5618c8e269d2705bc3478e9180c61092747c5370c953a3628187429d1714dc3b64e89835a129a743c5370f9a1db2742c0470a313a0e29b85929d0316f430349b5937e26d273fc55b0c9d39f602381269cf71d9c3924e798f2a1caa73bc331122327444884e6583ea1c92459c8b3167126c64ed89b091670e9c67548a79022399c3e18077116627544538e650f0a1e0c02a4e75808e095a739c4d5098539c626f872a9cdf06cc24e4e6d83260f3a735cbbf1069306e13b83cc975b20443dd87bd1836398c5d68e64916322c403b4c1b9022398c7338c1a9cd30a9414146af8d5e2172733c65f07ee208a732c821103e0fdc1fa865d00a90b1616382c506ad398e2238e618d36212260dcbad1835397e0ac8332911b223403b48ad80aa262c4564e5d82da1bca72dc8131cb31dec4104e5798f625e272ac6251011394e6bc8cfd1acd39464088820910b22140054949939e2522727c27d079939362008834901b18e44064e4b815e057c06e4e49839a0802723c047023939160e981d10799390e273873a9c83011c31c81249c7f011c28d4e3d89ee1cea71dc5a30de538e60ec82589c6f1efc4224e3584fe0f32719c4f50c0d38c635c88609c5f20443c388209c5b135428b4e2b89be1c8a3d1c3d5079a05845f047a18f42018c3d14e2990262ffa4a6c9d31299389e112836e9c4b0c1c21f83b29c472ee44238e21885e2bb270fc22b06ed3876030805f0f49386e2db8673106e34ec70cc64b0562058460680649c2f13ec39f4e1593ba264c32f882302a61b6a709c4471c231a7c4244e0f95862d9c5858e0d85da10bc23d4e0b88be2f1a704c6870d0a0192703c6810d060192702c6930dbe15bc2fb4e03892612241b74e0180c2018c20d4dff833211b26fdc6131af537d622a80f106e137ce58883df164937a601887269b6b0dfc1838db388520d5a4e2c9c50ff936860f687249977010465d4d9f94b6022a6cbc46910b9361e18082ff15d535a62da86170bcd358e537808a9aa3193432784c10a79311e37e86ff16e522c64e988b0986f12ec29e4c0f8ffa361c2fb4beb8b6e2d625f4c02d006217aa4f2c86110b2114443f49d980ee039c45b89b711a11a261808330867711841bb41d583aa2a8c6cf86390d1207542f7809b012a28ec03e833a92ef204c3c0881e912f20446b443619022207a19dc51b0a32135428241d593b212341b081d510c634d20eac9d9152e0d8444b87ff13f628ec5f4863f0c8225c454381d50ce6016c2e184e506762a6c3448a8f0c2616a45598695103225dc62488491506109c4bdc22b181d25de04d809513d627444bd85f709ce14524b8c27f0ee620c41e94897952e0d8433981d513b2123440088970a72194c6f4868d1056248e31c8804912f) (q (ReplayFast.packedGroup 6 0x19cc41985b717d2390477e86911556386a77ec3ad109210bc77e8673106e20cc15885b717d22a2c20d8e1902c205ac32885eb0b1230dc3c98ee79d622c82720c673106e0f5c2db8be913d638344888b270d122aac68f81e116d92f5e20a8c59181a15943288e410bd5284e78d8a1316762e145eb86951b322d2a5ebcb3b159a2f5c7738f2497af0df45eb4ee7967638346e38b289c1b27c444e89e9125a27ac4888301085e0f647864bd79dea2bfa509c3ad14262acc7ad8b3c94270c045eb8a8f14262af45468a511dce1a4434d86990d2a2cb42de8e190cee2f9c787874b1666347c3cf8b19085e0f647b08e0d108e24fc49e8911125a0ccc1d983b10142052c7b1c2c1110d3d861ec830113d627a44f88911125a22747afc333076611ec23e80a102920b8c06388c911693c3e1bc8e549c1b284c547883507ae31647068b189c3320dc4198e190c993b9e5098a8f06021d2c5998d1f163210bc1ec83811e1e21226aec0a11e15324e76b86770cf23b9a5ebc301075a16dc339883710660ac47ad805b1aba35a46498b8717ad37a62c48c369abb19cc41b883305620f5c1d68057152637a420d8d3b1aba04a46628f5d9e9a0eca7adc673106e20cc15885b717d2386c7ac816b00ca30343288e41815e39027acc5b70ce63d5e31685e699270ac41eb8be90c2e35a42f28809017e05ac2b28379083601941998d5d19253d563d789549e9b24cc4f84ec583c23b1278dcf4d1e353d4e32d865717b13ca61808f289ea30c744004f4f8f6a25526a9c1db03be354a7a6cc6f16ad3d2e0e687289e9313143934f478b5616b44414f4581ea04827a1c23b0d853d065508a6517b53cfe4fa839716013cf62da86191be13cee45889469e7307645cc4f2f87b23cba79bc1d90e493cd66e88c39198216440cb86ca9e671c9c3918f31855e07ea797cf1115953cb6176847a9e5703d41b84f2987c23c9e0ef83309a4f1e4c6938e091065349e3cf8835055a0a8c394876f0ee6136c2c58d269dcb184c2d489eb13de35846788ee512b93c964248c11085e2bfc791cc4316513c6e5ab8b5b1e362b6a790c84918223c7e2178ad11e3b310c56a4f1b9d6a2b046ad88069e33175c19a8ebb898a37326adc37906020eb41cb83a915e62c7475d8e9b07b227ac4f889111b2222746ad86889e2f22744f84f15982210fc1be820d1b261b0a789cef315e13c46176838108f53c3e4f589e913e22444496889d1e1b0ccc1d9847d029202840ba8f0b825a031c46488d69e1310fc1ac4f078e0a1efc4a28f0593d22112781c62f0a213c0647e88830e1609aa721ce430bed3bf66bc8efc9dff110c2208bda9dfb28bc5558ee916f53bee0638ef99116232a77bcc4316393bd63188ef3872e2022778c3e111513bbe46488a89ddb00ec22088450af230ae61584f09dd7024c04786de9dd33b5c34386851dcf2efc62c88349b3f2a5c6cf4ee5932a17dc76a86d89dc70bb44e94ee1899e002c4a54ed5896a15bc2ea85d30182151c76a4edf8602251276ec3a910113b6e44488d69db30e5c4034ed7906620dc20a8bbe9dab133c4a3894d11061c242784ed388822762768c8cf11693b3e6088ecd928a27a2763c7030e021bf401d8d7101823b1a765c1a31122237a764c03b0aea3b1e278800b12a53b161808c511962251419a86890e021c0c06180c107c2220c4528ec38cae132c2e94ec191b6068a75fc42f192627e275ec8d51755231e5d588c701893aee75c8d6493f30f644fc4eb990322c2275bc8191ac93ad65ad8b4f0d2a2cfa361c30706ad1b0636086c3002d160e2c1858d0a313ace21483df08f53ac63a58aba9d5f09fc3d14ead8b3616645ed4eab81b6103c1a34ea989c61ca2753c2d705b6075a752c2290e853a8e57e8b1318222e0a750c81510262c4274fc043007e182a74ec58d0a0938864098b549acb38846b24e9b885e10fc5764e21909230447104e97982235e457d4e498f5a1d6a720c193028537a603e80790d9935965818cf515d534a60178de8993300444fd8a52982310fc42446c9810a1b32362c6c9010e1b125efc08300fe1b3253bc81510222c5a539c5b9100129be269851294d730445b04a678e962db2531c3151001297e1a3834d062a07f252dc77b0f0e2daa52bca2f15560192529c5b709b614e42f5876d13b619443ca8b86949f2b2c5898ae5144e2db2525c78716a1291e57b89ff15a1290e01884db143d28fe2f4816d0bc928ee18b8bde93f7123433889fa947303e41b84a33902a2c22513c3e5102a1e1c4ff8ba91041287e191803f00820dd250bc04300821d0a505c76d13b61ea2503c72913ab07344ea4a03872e2b424ffc1e1183d27ee31d867513b601924fcc301070227de0f0833093eb10a41bf847a93cf14e426149db8eda0a943ba49d5854207ea4e9c30708520dfc106835713a3246423d4971863e25c24e7c6131ac927364398d28803f285c00f49cb9426272a4e4ca0f1391271e50389c6938b28cc4e249c3943e270a4dfca2f137d26de51b89b6934328ac4d0499f9406267a4ceca271339266e511899a932f27fc4cb498b9416262a4bfca1b12fd25ae2258c9892d327ec4b5493993f225a201ec02b007900ce4fb80328043008449c408b805e392201ac2cb1d2d008e04680350045005e00b808a802b005404540138026022a00fca57003d) (ReplayFast.packedGroup 6 0x3f4454888ab175623647e44fd18b7a18946f84fcb949a395452a4fc19ac23e94424869b0d22211c1608cc512220c043448f671e523f3c0ed88d711b23f0448185bd0c4a09ac63386091ede03d452288889f371a6434d8691159619646df89dd122217241f28fcb0c222e242de8a6d15522eac46a8fcf06fa3e6a7e7c3011ece0ccc7e6c0c102593f2e32c8dbf13ba24446b0830107ca31f45368aa9175623547d28fc9825a030c7e3c3370baa076c7d74fa58b5a03042ea4925875a038453b843f085e3e944928b1f1f7f310c57a4c978d3a325a2bcc5790bed3b6634e8cf30f8d24962178441087e110c1f286591b7e27744eb89e11ac224446788c4d132a3b6455b8fbf1f8628f453c8f87116224941c14fbf885e2aec21f8ab7147a27f453c844108860c043448f67066603047df8fc38c223bca7dfcc4d1f8607740f18fb89db33efc76c8e9a9f7f10fc7df86131f8b18447894fbf8cb236fc4ee8d6107ca31f44eb8c4d13c226547c389dd19e224446b0843f06023f0c0f0833701823efc34a85a90bf63bac01b8ed29f873efc34a85a90bf61b642fb8943006e3b527b9cf131ee63a6a789ce551e253f0652a8a911f713efe6218fbd9caa2bc27d2cacb16c610bc220843f0886109c40e83ad0cb236fc4eb89e1189a26547de837914da2aa45938afd1f4a3e542b9c6db108a1b640ce85730942129445882a911b6108c0a381a29f7b19646df89e1132a275c62689dd122235842178441087e110c213830107ca0eb43448f671e5230f419981db018229b45548afd1f723eee593838f1f493ee67cb8f878d323e1a7cbc8b11f2e2eaa070c0e11f712f5e3398833106e16dc5eb8e189f73248c5724fb78f6a2b827dac7af15c53ece41b88350f3e2f9a7d8c2ad0e493c7e21f8f1e9f2f22947cb888494271c0c380888485cf1a543c440e181c2248c5b140e1942603841738b849f5f16ac2d688849e4722c45d588b5111222947a98f969e3707441404ed388863b4a173cacd05ce2e041be8aff07023c8a173c819159a2e0478d8b29085e31bc5a58cc513d627a44f8892d113a154c1734fad921a32c46268cc510922d2c34885bd0c4a182463380f515fd3c6e6c28b8098cf246c4f483591092037c6334ef19032184c6628ec513d1008e011824481c3284c78d80e110323bc27d5c1d91f471e4c39240e181c23bc27c9c5a916993e2e595842916013bc64918b8292e725cc6b84e4191ae236444488910cae3e5a070c92301c22b2a68dc0f51f5103867208379124617241d6837d07022bf45558b271a3603843088b891f4a16f407a845308aa182430586b709ea00547d540e195fa3e540708fa3169130ae2de8f830456183c35b8f6481c321244f4892d13d633c46b08f99155229b45558a2f145a0c042d485fb12ba17dc37f87030e022dec7c58c2b00e605f40708ec70766222432d86571de13e2e03a8f931d8d30ae7cc89eb12ba1c0437e8aa914da2aac57e8f8b1856114c22a856b1ac53eae00989be9f473e642de80f51f463ea631184fd0c153e0e11585031ec9346e57e8301075a109c22184411f063e947c58845155628bc68e8d1b177e3e9e3d78b7a9f4b28bc2e48611171216f407a8fa49f1727bc4ca89eb19e227a457e8f831f322aa45368aab145e3e2c5a485a90bee251437f86fd0e022dec615856f0db23e4e32a8ed69f173e645558a2f01ea3e4c1b883750d761adc18d8f65045a2e2a7c1caab145e1a4434a8b490b7a38647c18d1a9c83248c7c58e4115953e961b8860b06360c7427a8a1e9c832aac5178e409f2b1a4434a8f949f471d1c5ba4fa186b22bf27cfc3b3025219327cec6230c0d3e665178aab1a3e2db27c5c9231f162c9a7cbc5ab098e174a7c5c92315963e2c34d86990d2a10bc7c288471f2e1a447cc4f9787b23b461808a6d15523b444868bcf12560d6407480a507653b461808f67066603045368aa901d23e5c48d40e986b20b1476880e89f3737c457e4f999f2a2bf27cbc92d07663d8c1d84f9596923e4e2de8f9181ea3e3e31186089f1b13143944f8b9f0a21247c4c42f164d3e1e65a86d89f0b2c9c11fc9eb122227c444e842f07b211ec11f86889f0720c45f382ab093d368e5418da315253e063098d70941f283c5df8f7a9eff1c945904f7d8f6a2c8a610c12d184209aa7bdc7af16493de61d4849e9a3b19e468e4f7787b23cb272ac3a91ca93c0632b85cf114a3c044ae4f75847e1fba7b9cb1b1ee3189477942e792223d9c1808c3d1b2210bc1ec847b0d120ccc1d983b105c60b9c11d81db018204b436188d711b2240c1358f6f11123b645224f6f8b561c2c4ae4f6d977e3dae13a876e8a3f10bc28f88488f1316a42fd455387b2067c23e451f93d624447b389e9125a0c0421783d91c360ecc1d88689066602840dd812d11ae236447488891122079426486570a3e1e242cd85529ed316a44ae4f6786020f8c75ec0c30665386e4f8889d13d224b44f58911060210bc1ec83b307620ccc23d80a1025a0adc75e4a139e360eb4509881915662e1459e8f5b1705284e78d8a131c362e027b2c017002601027b0c33302960eca7afc7270e46072c7984f2591aa23fc13583b71e1f02840964f0d8f2e1ca270dcb831c362ce277ec301085e0f647af4e1b8b6e19cc5f48acb1c360e045558b271c83347c5334e1b9596)))) (q (q (ReplayFast.packedGroup 6 0x1ddc3d588a717b22dec1488791076e2db4094812d14a634ec328809d0ede16244df81d104f60dd4078801481470864653842f087e028c5448c431501028e3a9891107ca0c04199842f087e028c4f089951146230c32f81510db61a4434a88c10c623dca461c0a313c226544eb8c4d12223ca41808c3d085e110422188c30d323e1c65a865d1d961b7a461c91106023ca461e88ab1756237c5ec81a30cba3ab437040a387ca244434481db06020ccc7948c3d085e11042218dbf1cce208432e88cf114a2f6444888fd11ba232c0d180c70002028c458895d0d321d541db8931126626544f88cb68eab1d541354753885e1d4c451ca4d1b8e29423a9c753121a27746df865d0caa0f944108e6713d624bc217844108861d644618449108a228c4898dc71419244e6df865d07ca2084733844108860c045ec88a705221e441db812d0152001400389430e5e1c3a451c42f14222c644518e551659230e2178441087e110c18083e50d221a6434a8bab1182230c5068e55142923065778fd116591d4e4ee8dbf0cba19541f288211cce27ac497844108860c0461e86891e520ccc46088cf03b6229405f8a51076e23f46b4826b14aa1d4c44b421995520f94180821913ba244419980bf13fe27844ca89d7189a24ac67889131f7f184459c8b6d0b6e34f627085e892270f941808333087e2bf4489865f02a23e5436d491396720f9434481db06020ccc7948d3d0caa19744894d3d887e2bf4536844108860c041f28f8717563c946bc8c998d221a5479e8b4884330c041f28dbf1cce195432e8aa9043224446788333017e244c3088937967224962db85e692272aa41808c3d1e52224446583e5066602fc5ec844108862ce453685b717561a642f38b39018e028c04f86190bf62d2247ac4e10bd523863b789d50e49230e5ec8291076e04a469d48c193d624bc6df865d1cce1104221830107ca1a2479488cf03b62f6445683b71756241434c826b114e211210cc21914da28b42f78dbf0cba19541f288211cce0eb44518611171216dc5c78a4e917f1a2479481db17a5228e34a892f085e110422183010eb211245ec8f29052224341db8cef025a1b4e2d880a50bf508665a48a2d14da08622d9c4db0bc908664f5892f1b7e19741f288211cce110422183010b6622fc3698845114e08641db829111c108664228441087e110c18083e5119e244c4868899128623840ef8791052e24940968005000e24dc3e388c11186228c47a8219004524de03b88b51182228439a8022924b235c46c88a111e222ac3e3802303860862470cbd90f762eaa467c3011e520ccc44880a111b204b245fc43f15fa110c220842f1cce1d642de89eb125e0f9441087771b7e19742138301075a03d4467884508921eac4538bd905221e441db812d013a2ce45178b2716f62db430c8f3d071e1dbc64c8e9f03a20dd22d9cdbf0cba0f944108e67087e16cc4708afc8b6727ac4978dbf0cba0f944108e670882110c18086d3108a229c45f83b7052222b4448890504d6001400485b2917f110421f8443015204b446b88d9114223c445f88ab112200243e381df1e520a5c10c89131132008a470c92f085e110422183010eb2233c2248bd9052234f41db444993d6264c46e84491755233e3488f3d16711d664f5899311b2234c45588db0d32112665a81a30dbd061e18080e107ca0eb453b875916ce28d453a8ab1159e19646df89dd13ae27846b08cf112562654492837d07022e0c5958e55169a184c2d48dfb1ae23e944ae84af0186061c1d983b1038e222446b812d0d2e05d436d41878c2611240c381790db511263098d71018637ec2578fa50b520c0422482bf076e04b446b88d3119e222446d80e70e06068c2fe8ed50dc11126224893711c201dc7dec1a31c09249632c8dbf13ba24446b083e50d1227fc5c181d916e231bc5a689039e9237ea3acc30101c20f941d68a77124a240c50e8a9915862d8c3ac80711f7a0e0458f8e55168216a434f8fc910913ef618083e51f7e21244f589e9122233c463d892d066636fc1d985cf0ba205f42fd8fbc9f7f1a7c7decc6f16811d665b18ac31f7e1d6454c8a1d06020f947e78fbd108d3f3e18083e505820ec449789331222278c34489ff104207646e18b5c9f7f2d8c7df8ac29f9327ac4f4895d18f624b46df8821076219843318755038e0a44456890504d53efe52e8a1d15323f143acc381163e0df47df404f860227744eb891112ba24ac1d983b1038e1d64135804f03be04b406083369f8b0c041f28f9b19463ef64f589e9122231ec4968f671e5236fc1d986611f9e234c4524f9b86020f9445588b111b2340c6df88210cc2198c4528c419e520a44620890c9a070c044ee89d7122224ac7e783b292070c041f286591b7e27744eb8911125631341d983b1108e212466282c10d221a6c34c8f9b1f7a18444818a79147a22ac46c8d031f9d240e4ee83e512060df41c08fc515da3f067e88b1a92070b0448883010d123ca41998fcf03b6172c46c895d12061d641354fbd8cb236fc4eb8c4d10921a6434d884707ca0c0449583b105820ecc4f0899513ba24446b08c7b18fa3e947de8a79147a22ac5d588d9025a030c19b85d503763eba7decd6110921a6434d8691108e0b04662891106023f041be83811f923ef45764fcb81860cda7e4cfa51f96) (q (ReplayFast.packedGroup 6 0x153c0728eca9ab7061c55a8add0ae62b441bf8ad5087e2b946628e5515b115ce57286591e3e356c4f48c7b0ae5356e662884915b21a447e8418795ba2b9478f818713ae31ec6268cc510922b6434885bd1fa21894568830718cd061e56e818715c9309e53f8013002e00544cf457391f63c720c3c65911f62b541d481870c2220220c3c65910460fa41f388fb103e3c7c53e8a01030e2b6434a85a9198a27ac4f78d6119e226546fd85fb0db6153c44888df02ee068a0c3c8fb1caa2b52051c0a316b6028c5608187014603841be8573184e2d3a653cc7b1b7d309e1d68a7715e62d5c6e28ca71882309a2b9c0a3169e061c1c0837d06f2028c07085731ab6371677a8af29ab7028c5ab45738882110c21383ad14ee20745ab8c411b7e275c4f08c4d132a296454a8af3163a329c7e18572994f3dc475a4c418cb22cba0c3c0a31582028c5a780a3075a038453b8ca716ae061c62089d7189a33146378b3e988318c454a8a591432332c6208d5b1011329e21f842f16ae3bdc5794c759dd63e1c36d88b102a23b020c3c30107ca061c50c8a59152a2cbc32c8dbf13ae24ac62683b1108e212465182c10d363e6a613cdbf19fa21220c3cb57165e0c041f286591b7e27744888c3d0d123d9c794833303b6030432c8dbf13c226544eb8c4d13ba3584220844314b22a546538fb88147061c0518acf167a309c1be8b011dea2e0a613c18701462cf42db8ab1146a2d9c18080e107ca0eb453b8c2719962e0c63a890d122e2f3c49589e307660ec46df88210522197444888d902fa0d6477a8b0082fb05f4052812c98eb2cf45c183ad14ee332c18083e5066631d44ee89d71b2224ac1d980a1167a031c3188ef3118a2c04469835902fa04b263ac3e506020ccc05f8dbf0caa3d5a613c18701462e0c59e86311de62c042148edd16551d4e0bf88ce8147061c1d680e114ee028c5618b310ea6221c1c08b631b8e2c7a443ca99143a297418083e513fe27744eb89111256313419983b3108e2124651814b01423f3c0c0888693ff0c041f28dbf1042154461385ff029e05641d98333122224ba3a9c42f163e10fc57a8c4316c517fe33288911305028e0c3830101c20f941d68a77014617fc55e8a7913fa1d4c4ff884913d627a44888c7b125a36fc733882107660ec432e8291115223244748c74993300544cb4c75852231d4063833703761c7263ac00501420cdc38ec71d03c927fe1bc8695157e31d4565475393fa29e418083e519961d4c42489eb13d2244463d892d0d120ccc6df83b307620a340dd80a10cba22a4456889111d2241446c81e5025a353c49bc07104d51d4e34a8abf1b322b2a2ffc30107ca0eb453b893713fe0de41be8381193221244f589e9122233c449683b3076231ec18083e5075a29dc6df8e671042195432e82911b8a16dc57e8a2d14da2aa459388a91122232446c8753169217fc3088b8f16da0784785c3370142031a3a9caab145e16dc79e87531ddf1aec35b84531ac532de00a89be99333714635cc9915f927fe49b85b706020f946658cb71e160006665830107ca36fc41086550cba309c000884913d627a44f78911125a265461e8333076602fc05085e70c223bac4ff40019b7e195418083e50d2a3bbc1a9800115022a4430b8d6918ce02fc5fa435386a630f46358a0480031a6c1f28821184e36fc32e8ccb060231044488001006e291446c8359025a246c49683b29ddf1a543488eef1ec23cf45484f618d2a1a446658c411e7a2952665c30107ca332a65bc30107ca3c2c18083e51b7e208432e8c2715523d845168cb69e1727744eb89111256313419983b31092028434d8f0a9ec321244f589e9122224b461e83330766224405088cb018d3bbe79e8a14996f29b46204937967224dc1be8381196e2bba2ffc6d3018e04b419b817d03b617fc2fd84b3111124de18083e5126e2bbc5298ccb9cce27744eb891112563d82529ca8d14220c041f28a53109227ac4f489111b2231ec49683591b7e0ecc0be865d119d294e5288a8d14220c0434a8c41165a31ec2de862518cd24de52986111996331449b4ccb9c1a30ec58c4cb798862c62620c6990d360c041f28dbf104219746138bd917561ef442389eb13d2244449688cf0765309e1808c4094a72a34508830107ca24dc34a8cc513d627a44888cf118f63ca41998dbf1cce228c32e89ff9dde031a49bc34f11822cb43488e551092383458c40a3887e10bc0518ab71576310c565493193c2265436d47538c321d4a10cc8e11589028e0c383ad01c229dc0518ccb0431244e05f83369147027c2d885fa843303841d68a77030e0c041f282191146277448889130e22299a489cb3916da3efc27080bf1b9a0cda451c611167216dc1f28dbf104219545c7878716d9086607083ad14ee061c0518b39087e2bf464c842f164e2aa453683790882110c213830107ca207410c89111226275c4f08c4d132a15cc32a88a292270eb453b837916720864488830107ca36fc32a8b39114718bc45148c383be0cda451c937017e1d6612083368ea703d41b88c2706ea0c6c18e85e509720102224cb390b6e2aac5178b6d126e294c06b80cd0bca1dbc4df84e304ea019210cc43f15fa32642db8aa914da2aac516842f0882110c213830107ca0eb449789dd13d638542248dbf104221143ac86550cba) (ReplayFast.packedGroup 6 0x2c8c1028c231636184c2d48ef11e113c7677e8e9a9e2312d42784efd872e33aa5c3c81906022e1c348869b0d2a3bf421783d907020bb4423847b0f7a1ebc49f893d122224b479483330d120ecc1d880a10296076c6104efd90322c6c7e88e230f6a3bf25c3c819170e212277ecb1b16463bbe2de8be98c422eca5c3c819085e3a6c5c386910d2a2c6c2de86210c0e13f43a48b22970f21143d587b516461cf439d822b09ee3d444e44187830e2d6407480a317d227c444e8b871aeb10bc6b9c3d91e212fa6074881906022fa421783d907020bb4424847b0d223ad449f8c171b223cf406f835915e52fa605180e9170f21c458e4a1f885e21224a7c5810b49061e07485c9030e253c5c38ea3143d225644a8356970f2ab453885b70b9220641808849198a328c348869b1696185c60b80df1e7a2bfc1be835918ce3eb45e7892d12763bf450fcb29141f0ea464e494f830e16dc07485c91032028c4388673141e211c751894e941f19cc05180e910e216dc2e4881906020eb43d58dbb143e27ac751891115162bb4318837d0bce02fc06b8333141e35ca50fc5b70ce62fa442486910c62192c69d85e70bca155c25d80d7019a2e1c0a18059010e01fc7b68c36847f1a4434a823e91870c041f088c2830f028c074842f087e287c59481871939287e21788710b6e19cc4a7c74b16421b163168b8e847f3f445a541df9f72192a0c3c39110e22bfa074c0a301d2207443b40e996c603a41d686c51596061c1bc837d07022bf459381df0d2a2d5c5a4823f1ee5077e0ef8f7284bf1ca44ea877283bf20645ab872d164e0eb411f8b8916922ce44f58d6103be196c0618d70847f2aac5178fbb1dde287a0efcb39155229b45168acb13de26544f4892d13d633c44888301169216a42fb8789128a12d44a788d502fa08fc1f081df076e0cdc12f8bf2847f3d4c66f418796ae03a44f586c515963644180823f0d221a545a48f85030e2bf46ba843f1e3a0d5a7c2c0e90d8a2b2c59c89eb1f0a08fc34a8b490d222aa45368a2d075a3ef457e8f731f7703d41c785bd155628bc7dd8a1f0c1e32441b984531f053ef634c869b12223d9c7948d911ac20c0421f8357040e08245d58f531f4a3e5a7ddc0f5063a0c6c3078501137d08fe11f8f739a4a2b2a762c59b0db108fe4f58d91060208fc6ba8b88847f2ce4565872d103208fc4f589111ece3ca45548a6d145a36444f483011aea2d242d48ec51e1135d62de8d749e1327ac67889e90b5217dc77289451ea612d44a7c8dd129e3c242784f518b8a3d42362c6c516ad35d67d48d1b1ae93cc65bd86ff16d93c264f7899513d633c40398fbc99bf1b6c36c817719bd35d606f8f0915f91b165c085b701d227ac48883010ce62b2c3628afd06fa18bc2f38b8f017e35d45b64ea390320e047064d258e922dd2362c5b71596299c27088010e4e1c8c18d8f3081d32d8c0748d2517020eb440c8ea3108a1ed45ba8d7916f628bc3d586c516ae16dc33988010c960c7418d8539142d1b167b986c50b6a3eea7b9c5b710020c7418d8f73142d3eee400831d06363e5450b4fb9832619427cac5010e753dce29c877513b60a047b8c22d0e793d8e0d188ab11bd3d8618e831b0a722722790c22d0e8534960748d2515953c7e496893c9e3b08345ba4d258d221a545a48d250c2a314a77bcb1b1e7a3a6a72ac3011ca93b465768f3d163503a60748b6298570c0419983b3076203040c08f6281d32d5c0748ed118562b2a72fc793107530ae6158b389cab0f8c72f4c2b903221143d58849085e1104221842718220c041d6865b170228b45368aa915fa3eec6bc87bb0f6a2dec5d58b7511aa3d4c61583e103be2d242d48ef7066e03040968ed30bf625e44968945076e284c12d8e549def206442287b51092110c4868cef128617dc25a8eec9da33b445654ef58aa22f62768ced116713b7647f826a9da33e5455486950d321a6c40c8a2d14da2bf421f837d12aa3b441f08f530f7a2eaa615caab145e0eb4213842f143e0e3c59340e990320eb46158ea315962ce455486950d321a6c3488819060228b45368afd169210fc1be89551da216f41ec83e307c21ed43de8b7511623ab446d81a301d218445d940e98dc2264c6b08d911f4a03a272ac76f0f262db2615cf9516722064424842f084e0eb47dd8aa9103221143d58849085e11042218427069e0eb45c08a2f155629b4593838f1af21eec3da8b7b11622dd446d8e551ac233c47d28ed3143e1e245a44a1f8b7a03d41b883751c3e0c741168a1f185614046324e55860224bc4c986db0346051c1f18149177e36661db8d5b84b61dba66fc1a311ba166c5ec41878c222e24070c5bd1be1028e05180e1075a29dc574818715ae2b746ad8d9913d627a46c88c7b125a395476e8ad1060e10fc779863119bd3bce1f3882105220ec266fc43f0cbe197453e8a01114a234c407830706f20ea41ac8ad502fa337a76ecef515ad3b0622184411755395663d88fb1b8e2b526ccc0a301c20eb453b8ae9030e2b5c6ad8add1e421a546cc8ad89b8b0c1c7844d5b81462b922a5c8490882110c411881f0db23e1c1f3854b17b515ce3178b8e830f2b6c572818715ba196453e8a01156a15cc568837f15aa356c4f589e913de35846788c7b132a208c40f83e707d2395456c86950c2616a46fd85fb0db6))) (q (ReplayFast.packedGroup 6 0x24f47c248c19df61844567887116560e041ec830111820cca79fcf85159d3bee567887116560bb41ec8efb196224f479f8c9c9df72b3c4388b2b07020f6434481d91df61c927cdc89d13313bee4388b2b07b20c045678381066602fc2e482ed156628dc415879d0f261e7c6b48b7f00ca2d340a388f50b4e3bec49d8f859e7e33aa77dc3d906020e041998cef1146206c34481db14ea28d44a1870b1df53c560ed8d531e8e166c46d86e102f6068a776c5cf1dda1c344a14f0b88e62ac453a8a3519be1b6c36c819d0b36188c44888df034605e41ac8b01071e03d409080bf066a354c2ea4f019dda1b642cd88a51e8e220c38589429ddb195c2e788a912863b7638588889da316d430a85e49c3700045c14c758c32179a460c0bf16b6221e2db86730bcd03a64f48c7b13fd000600080a301d223045b283e515862a6452e8819060231d44438b311c36212465188471da2275c49583b30302013a768c7af16c21eac1f2881910421ddc3c388e116b93a8e0c08f9a9c372cc41f28a99143a0c044f589e9122231ec4968dbf10420ecc1d88ef30cc2198c3bb8787112222b45ae8b8791b2241439281d9066e03042e7812d12ba01c43aac1c70ea9221e5c385c91032221a707c9110665376e4f48c7b125a36fc4108ef307661e2c6d5c14f0bfd31d605180e90002230443d843f15ea0e4463a42e98886110445889630cc2198c77f878d05d2332e02287ee98eb33ac0744c17887e19843318eff118617440608ed30f1108fe456890507ca0c0411f4bad87ca20644868917189a278c4228dbf10421eec33086630f1a3bfa460cac31532297440c8301075a21c458f842f07b20e04707893f127a24ec488892d189a3ca434483b3076221240c3cca3108e076c0c082c117561ebc76e400181d220640c3800111822af432c8dbf13ba275c6788c4d175a33144238abf0f561ed46608ac6975b206421f8ab7175a1a4434a8ac11fa22afa5d6c8450f561ed45638cc1157e3c5439d49138b52376a460c001030e03a44608912970f0de464e491390322b042db8a3d13fa29e418089131092331465188470d221a6c55f87bd0f6a185c6298c17116a2b1c28080df11e2200405b8997036e0c6c10b8ab706be2eb4529cc7b1235244e56085b713fa29e41f2830113d627a44888c7b125a36fc733882107660ec477986550cba1ddc3bd87870252096c4548891115a2b2447488d9120a1dbc69d86510b16244c09680050142079419b491382e601c4366826b1ad206ec48948c181d2000421f842f156e2aec1c88c9c8003061c074800118ea20641f28301170e1a4434d86990d2a230432c8dbf13ba275c63d8d91189a211c529804f152a2a4470d85bd0c4a0df46334a53806e00e452c8a5506be3f44522404f8602275c49583b105820ecc4ee89111d7e01dc4558bab120a236402785ad1f5e04b40ed8fca91832e1c34a869110322cbc460837d1996294a5c3c3e510320c0442489eb13d227bc4888c7b125a265475f8dbf1cce20841d98ef3170e197432c8777115223243c38b330e4a07647854ba9975236fa49bc8ad119e241449b4c7587ca20641808443088210bc7b68b191d3628345448a4d0cb236fc4ee89d713c235844888c4d132a36ac7c38ec11f8e31d434886951f822c7270dca9515023f4454848c191822cba6aecba906652e1e54686591c351d4e7608f251ede221211fcc1f0ea608fa000c18707ca03a440c83010b922e1c75186910d361a547768ef71da2332c00089dd13ae244449583331aba0eca768c38106fa3b4277bc5b50b6e3ad2776c42f1ded3a8e2e488191dda21244f48ea318f62c7431885b719b60002776cdbb1d35290e2d785f6940f16dc5788b471686200418e831b003e290c5038bd49d7f009401383369c37024c04786dc9c1b2064424844318223bb47698600985736fc6d286d8970f283c07442e381263ab211fc3b703b609aa0c3c0e910320c040518187159a29e451e8871157610bc1ec823f157a0b8c34886990d2a2b0455f85bd0c4a3f443048ab701be0dec6338359196224b46ec8f67185627c442342e390e22aec51e89fd14f20b8c1bd851f9dfa2ada171c30107b22064217884913d224b41d889f1113a27ac48886890aa60a3428f423f81d2061c56683ad047e1a4434a8ac1157e16dc3398617182e19342f3818f016a035c0a1423f830e028c0748acd10e22aec217881910922b04318830110320f6421789e9125a0ecc09485c90b6e19cc70686510bce17941bd84bb019a2adc6c58996830f03a440c83010146061c5c38a71155a2cec7b68b29085e0f641c082e30d361a6434a8b5916963eb42de823f0c4a3d9c57f8e1b12aa319c4968c2a85c70e0421783d914622ab4538881906023afc42489eb13d227c44888d91125a22747948f670d120ccc1d983b108f6076c05082e304763c043618ee515fe2d2c1cb8ce49edb0ea46754f1d81be1e2278ac4e71e13184c778c5a90bed2e1e40c830110e22e1c58e842f07b20e04176847b127e24f449d8911125a313419986891e520ecc42488471946052c0ed81810f7a1ebc52c8a951e4a2eaa5c3cb8713e222746ba89eb1b220c0458c8ef10d221a5458d85bd1fa218943048e9b15da037c1be83589de33c7467f89eb12223d9c7948a4d151228346c8881906023bf45768f1506ae) (q (ReplayFast.packedGroup 6 0xc6c18e860b09ea0102387c44107ca20641808d99187a3ca438789e918f624b46df8821155239543acc78b1f9d1c3e40c88450f6a1eac5a48cc116e91126051818707ca206418086d1145a2aa4224884913d627a46788c7b125a36fc4108cff07620ecc3bb878b0f0e1dec12d814f114a2dec46988fd0bfe05f43b785a90c021dcc2c5895d096a071c471826b0e5a0ad43f04449955229b451683e510320eb4387890d122e2eb462689e3108a35e46df88210f562dec32a87770f0e11245ab470f8886305c5548a6d145a0df41f2881906023d1459c870f13d627a46788c7b1b7e33fc3318661112223443ac80e78b5203042e880e68e1f16a440c8301108a35e43da87bb0e1e030476988c313ba33c44ae8601096a3832461c8191b7e33fc7ea470f9d820f9440c830111860cdc0ed81e11faa36fc4ee8d6112ba1764257870e9fab198c3308efe9e8b0f9440c8301075a2d5c2e48fc70b6e19a405f80d70bca0cdc0ec81e116da138c52b8f4513d231ec6e188209e8b2db44228d790f562dec3cb8448982f0f9440c83011b3230f41998f291e8a305c42489eb13d233c463d892d1b7e0ecc5548b390cc619842e785d1114a17ec469817c982f11047948301187a0f9440c8c1713d231ec4968dbf10422aa459c86630cc23f3e3bd823e982f29b45548819108a1eec6bc84410886307c0ed8f2906020f941998c3d1d823f3c4bc8b391ece305c7928dbf1fa724cc4f14fcf86020f941998c7b125a36fc72a8f249b330f9440c8301121a245c4958c4d13c621244228d791b7e208467f87ab0f762dec3bb878b145a29b45548eff029e36627a2c3e506020ccc05f8fc716ad39061c78f44830f028c72081871f862b327decc5712bd061e72088190602028c7de8fbb1f8629c45568b29085e0f641c081869f9710bc7bb4fc98562106a7e3c5b70cd2179a7dece4101463ef47e18f0b16513f0e3198fbe9f831a0c41b4f0b87023c2a7dfc86f10093ef672080a31f7721d476bc633100939067208aca88273b5c34184129f5b02fc2eb4187830e3dda7c4c81908823cbe3de884699031e746404a2b805e2d545158d1e805f3cbc3c9802f00621ca2780cf89012e026c24686fa9c8339047808b809f3306cc37a44139dae39ac2098e069f13025c04d86f89f0b00ec01b85fc9e2b1c144a24e419c822e0453387111e293d0e022805512cd3cfe18083e31f953cbe619841513993c567cc8b569e1720642178f771e2e2122720c0a31c8221e4780cf891e0232c449e8eac9e130e045934f019f122064780884713e222747564f018f561ebc5938b7b13f223045b64187927e24f449d8911125a313479486890766061c1d84efb8c4e3bb633485b7171d2ece30d8bb29d5b3cbc5934e4190e62e0270dc1031015340e67f8477114a19743c5881e88ef197c1f488228147028c23b881d10f63db46814cff87ce274e3c6882088ef11dc5748add156a028c5738d0310e2274c348869515b62b642de86210c0e13f4501c74915c1274e56a8add19fe274a073c0e70bf5274e2178819109227c444e8ab505da12040cf847b07b60f744f689bd13d633c44e98e1b15ae20643a48ae119d6280c1838d95040a1cfc61184e71e122b6270dc2ed103229f45208a010e962b7c64e8ccf14061ddc1838d950fde082475649d3956a274c3a58ade9a0711dc5724a37841a1b0a4e9c7ab0f5e2b8c460c79311c111de00088c1170633fc23b48f59b4a1b7223bcacf08ee289c5b8447797060f941d68a7708ee245c4f18dbf104219545b38659167a2d6c2db8777156628dc31888f50bca033406b84db09c626dc032893183de1c92492c26b076111de5678b8307ca2d9c60f8925167a19646df89dd13c6364444e84770c262d3467283a9072e274c59544778cb236fc4f0899513ba36441808acf1ece307c0ec8ab114ea28d423b86911f763ef478a4477946a2b3c60f81db0cb236fc4ee8d611ece2ac47948a7507ca0c0419980c11c82278c44e89e1132a33c46c883ad14ee24c470d819f1e7e11dc6814e1b956228d45958f0b19be1e245a64d5381be08f41ad49d396023cfc2148f42926324c46df49259e72307a47ac655124a2d6a460c001159e028c5c28e1b1aa62b3c4388b2b05da0f6477d8b6711822b3c4388b2b05da0e041ec8301066602fc47a86111e7e24fc6c88eed167a184c5a68ce5072e2c0421489d31f0a1b0a776cef71a7923d6567887116560e041ec868903b20c0419980bf16ce23043488ab114ea28d447a8b3d1f5a24fc49d8d911f7a3c046b08301066603047b3868903b23ca440d8eed1f713ef62d385a9169a2d6c3128fd10c122c0406f8d549f5b2b3c1768f3e91eb3bdc47a86731d6a185c69e48c1959e23046a9c74b16e12306567887116560bb41ec8efb11822cf4567887116560bb41c083d90602354c3098f3f169a24fc6728d91072e2c04214835713a63e161028c2316f1354e567887116560e041ec868903b2230459e8d531e033e8c5bf4d53959e0e047b383d906020ccc3448d5303b607640608f2905da206c7d68f85156229d451a8f0113263eee6b08fb99e92174a7d6c81b159e0e041ec8301066603047b38f29156229d451a8eed1f0b24ec79f4d53959e0bb41ec8ab114ea28d42e78d530b361b647cd8f3e91832b3c4388b2b05da0f644608efb9962) (ReplayFast.packedGroup 6 0x3840ed88491f12211c65187ab0f5e2b2410c89dd13ae244449583b1076606040de421987ca206441087770f0e08620edc9fd14f20f9418089eb13d2244463d892d1b7e208467f83b10766198433187770f0e22444568b87158906f65d588d511fe03a419b8f3f1f9903a60dd828d04d5038655e89fd14f20f9440c83010da2038442488470d2203a44eb892b076604a462e8ac081d30f9440c87e3104103861f283011bb501ce21f842f156e2aec4718aca80df0cdc7e683b6809f06f40f24003830e028c027823f01c218dc66d844901d20d4c1f28819060201bc0ed80e906a6000c49d890d1f9601ca001cdbf0cc6206467f8661115a24141f288210ef60c044958c4d11a20ec47c4800304d501ce0748dbf0cc6206467f8a2706a61984448898907ca20843bb806f06021b4460f833303b2173c2e88073119e28bc35083b3007600dc4978cf10bf901ce40c81810d3e06141d9892f1b220d641748f7e80df2064039806f00ea3f12074c353089203a21a9c30106a630f41a78cb114ae24f47e54449944e0f9440c8a9d100a21d45448fcb127e24f44888c7b183e2084121c1d91b8503a61f2881906021b44074893703b727744eb89e3122236444958c4d113a307c79483b107663e244238fcb03b606043d7826b120a01dc01b8359149d03a640c80e91945038631b823f08921b443a988c313ba277c4de89d712563134217843f149e1c3c121878d0f160c041f289111d7e1a44070869d1c19038621f842f05d23a6c58e80e116350ba643a8f128487210c40c8243196a110c2208893131a22d418083e512223afc42182e91d82358440c86a10b5225746cc85470eb217647b7870d13ff0304444475980a6305a3a9c843085e110421f83e510320c0452b8a4f0e1e230c4ee89df13ae24444de892b189a3d9c60f83331e52076c06087530eb23dd23a9c4410886206465a8752918710bc21f870f149e295c34883e5103236fc41088c30caa1dec34e89ff10ea3e624ffc42f1d362c9458e8b1b0b7a20047b0864a8893336c11f842f087e0f941808a27140e27fc4ee8911066602fc7e38b1d08922bca4ffc43f085e281c3878a4f14ae110434883e510320c043688dbf104233fc32a87770f161dec2ff8e55029e243449583b713fe1a7476088ff04d606dc0e389430b4e179c2f280cd175a2c8426d89c8975b21d46e34a079632112457749ff885e10fc21383ad13fe3cf463b8e9a93ff2c6c59f8af10722281a49bc81913fd08fe31b823e91c721d4621423f87ca20641808f0b047e21244f589e9122231ec4968ebf1b7e208467f83b107661e2c3c3877b029e2eb444888ad114a24dc46c890506fa293c61d8e4104d63d1c038895d025a001c3a488e29c8324440ed81c7066e173c4ae4c3b9e16053c5d686d10bfd2eb663b8a88926f244418083e5183e076c0a78ebf126d08fe66d8441087e110c78583e510320c04527870f047e27744eb89111256313460f83331e5221146bc81db0f762eac47f826b076e052c792470f95121124540423f90320f94410877b0f1636fc67f8f0b087e295c52784410e1e3bfc3dd884513d627a4488892d047d295e50284491419293e526844914891c3e40c8e55121a31343f18844889321d461d424185520bd2027c1870146112431a870f149e0df457e8aa914da1a441f2881906022d5c0708b490d3e1a7412089d7125631341d988470252013c62e8b3884832d5c5548a6d145a0f9440c83011b7e208467f878b0f0e2db45d6866311222f6446c8bab1f1209044f589e9122224b419b8fcd0765293e3878aa914da28b41f2830116ae293c4ee89d7122223441998b39017e3f1a527caa914da28b41f2881906021b446df882113fe1e2c33188d1127624347568333017e06cc51781810d3e06141d98b49125e39046c88fa0945f0f9440c83011f8a233c7ae8f8891a30f9440c8301125631341d98f8919463a8a387c8d10e1e2774488870f13ae24ac4ef89bd13ba10bc59381b3087e2bf44218aa914da28b434883e510320c045ab80e116921a745278a2f0b52250c52b82430f161e34706ceff04823cfa52bc5a914da2aa47608b571ac211042218a2d10320c0436885950de619bc3358a57051236642a38c170bb22fce7b7870d17e5366622084431162258c0224c1791aa0c0402885470bb20304792812d038e0eda121c2430fdd293e5548a6d145a1b441748a2f975a299a387c3e5103236fc4108cff0f0e2d5c5b6843f15fa2aa45368a2d0d222eb47ea869d0e1d23461f2881906020eb452788d1121a245c49589e31b7e208467f878b0ef62d5c32a843f15fa11045548a6d145e28b43488819175a198c7ea88a50d3a23f45a485bd195e181c325864d01f212f4094803f076e06dc1354bad9dda2ce2468c3e5183e076c46889d712560c0419980bf1e5210bc593843f15fa11042218aa914da28b440c8b571f8e2ce47b380c1036639045a4869d0b523b044a18f250e162212468cf29087e2bf45548a6d145a1a441f288191b7e208472a878b1dfe1a745ab870f81c22d22224c0a30c6a061c1f288190602028c224870f109227ac4f4891118f624b46df882119fe0ec41d9878b0ef623441be8b4915fa03d46578b5691a3053c18083e51d7e307c0ed8aa9126d1c3e213843f0e1e0de45178b4915fa03d41b883750ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac822504986260d14202c403080a0192823c31506920d14392872702d61594822c2b100c9410e18f8321138d410640f88230f160fa4452503f8ace05bc032503d862632d281dc15d028940e65df8419106d40de111873ca06b116c42e503390ce40c63eb845910b540be54180150026005c4e342bb908e328c0bd82bb175540b625e873aa0571cf439d84f70456010a703c5b71c0e34ea4b7c613018640944b78d70a0530bfc1bd8356a04f166c32b9010a04b068432d86da9917146c6458516a0471eb45715021956a2b845688ad51dc62b4a51bcb45146e2c1a60ec2eb17b5290e2558a42801b003460e4c19801a306261dc00d187508fe006823e987b003461e41bd801a06f2640c00d1901370e0068dc29cd700347354ee9801a3ba2487c00d121d0ba600682e89c33003470c4fb3801a3eca649c00d19253e0e0068f829ecb00347b24bd7801a2f5a693c00d1a4d3abe0068eae810300340404bdf801a2f7a4fdc00d13f501fe006807e807f003401f4083801a020a020c00d00813a7e0068e9e808700340214a17801a285a704c00d1c111e8e00687a29a3f003468f49cd801a273262cc00d18b12f9e0068be680cb00340324be1801a2f825dfc00d177d2fb60068bec891b1ffc328848d0ca5407e0b7816307a1407626e901b8c5e179280cc62f023d405e2ab853a9a3b0aa417b4cb382c2050a4bfc2a10501200e006880283fb07f443889be83fb0034208808112fe07f41cc82f5055620d20fec00d12fe1044040896919aa20d40fe82ab0ace0bd403287a502da07dc1a6497f882220dc00684111a3a129c4b4897f1cd620d464085670f4a0abc1a68113196626fa68ec39d137d25fe68e897e9bd70e646f541fd83fa26fa401c7ab0f6a285c4ce41fd801a25a45df84190f3607f4431901a83fb00340208969177e10643cd8793010200f480b82f72032200c1a2825703f9200e4cd83a1100540660068969177e405c4e483a32031406e41b8be712fd406600680410f36020423982f712d22efc20c8793133600f480c833d049e200a80cc00d008200f412b8a5ea02f003420c807f008200fc04089bf184a0e74438883702d205b42508347062611c2209c00d082540560df8216a0271a7c21c884ca0231a5436c475390ca20ca265c3ef1051132626584c90ea5403e2fe85770bf5104e4398412a01b0e342258e94a0170e341ba4ba99752307a792c7cf1e4940263e5885aa00f1a743e350058f7e37b2801c4f90a2940063d5876e9fff10e45ed4ffd8b5217f27fdc64b1ff316443b64ff78fa21af4430417b82f205ec4244ff5859e0bda7f9c38f01ea323a7f8c61f195d3fbe16c82309fdb11ec4108feb98f624f2737c38f1cdd3fa640a88208587204c41142b985860ae20e0c1c103720cc215cc2b908f53f9e18585ad12892f4e04f8bd29e2b204c78a4fe587460d22793c3eb1e4d3f8e23183cc9a9b353410b4fe187d60cc4149c29308f53f7e11187409173030445c4fdd8cb236fa7edc27d07a9356647481e486ab0bfc1bd89dd13c624446c8889d066235641aa4fd984fa1dd27ebc2dd08dd3f5613e846307a93f3e31b8c689f9b0fbc21a82ff06f627ac4f88fcb9222364444e833106ae08ec7e2c3ef08f510ce17f837b086603941ac4ebd87da3af26a3c37b0852351a4c1c7af1bd9199e44889830ccd3e8626488889e273c4c4244f7f85ae0f527bacd5d10411f0e3e188b09ec3111c1ac81851091274e1fa89d29ebb16dc2f54f5b90e236127a2c661103d12161a48485069512b62568524926b03942fd43f9912224d41fc4d03902a340a2a9c42d0aa5398640c84431cc1054e240815308f53d0e43288588a93151c2a48d7a82af055c23e815502a235c20abc15b02ae35c2015c2f105bd0046354885c801f08842298374801b0044007800d005626fa79dcf3b099d3cf630f86089e4b09f43b74f1399462232785c43506ad374e40c8dd28e2f31ec40f8c51128a1c5c2e94eed902234fa769c19903260f4275fc7010e06220a694c62514470eac40448038e96265a015c00f001a004401583ab132e34a43a58a2280bb0bb44fa403190ea18dc659402b805600b631b880a805733ac0168803006200ac02e8ead8a2e253c28d4eab87de1b846d288289d471144435885c9cab132c2648bd2805b2014086811b0059390617689969c1b250c4eb4e078b121942016c02d005637be31c811e9bb706442354dc38f2e1e540324d99874632d606c8346991712fc2c08504988713ac2768bae987b105c20c8064983b20d4419841708323072487c83510661c940b7890e987710242058e0900ca15944194c199eb619cc41b88330812102c2b28064952f0ab454b4c178e922b3a5fac1390ca12f4625c8504970f1d1c5674a9782c2109252bc35917ea246a527c3cf05460f52517c74516f1286e1ef8ee2940f0af40df826893fb327c1e982d51cd1262621a82ff1bde3a6249bc821103e0fcc1f885491e85238e3fc833091a311841e648cf902a0eec58548c39536005400989c28eb31c0c181895c8ea707745e8470f87ea1e4441046a187160dba224c39b11750d4e1ac82c306b50ba62f385e902de322a11fceab18310866023851683b7137476841bd802a005c01f418789c61c8a070c66d152e286c70340738146061c0018073147a29e41f288190602) (q (ReplayFast.packedGroup 6 0x2540ec8725068229fc5458057155e01f403d807908e62014431882d08de028c3ef8a8720ce1cf204ac057155e2a2c04a89eb14fe2a6c48e8a9f06ba354c31c9085075629ec3a48aa31b3a20145498863156610d434a836b109a2a9c1a088e0812b01f403d80791aa6309c0ea82ff15160dec04b809512223644413833507ae02fc31c811f106e037c431907106b1015e545807d00f601e46a98c27123a2a7c53f8a9b00ae0fbc3bb8dbd0e4a1c8c54781d9098a19646e78a8306f60bfc413890d122a24445e78c5713ba208c55587f30bb2174c05f83689b9f3bf45554a8b95562a2c1d48dce9bbb100441b4dcf99d62aaa6e5c7f1108937060ec8f8c9b7b24746678a9e917f1c2c45f4da38d2617da6c4c43f0d85360632c8dfa9aa733b45554d4983e21c9a4b4c3ef104f0dec6c0448d93aa0f321b5c6951af10d0648e8a9f0eee1e4c1a04355862203d41c483728683015c557405b873a33aa02bcaab00ae016c1a0891d153e07c403d807900fa425a1a0c0591fca0d04675405987460d1202bcdbd00ae0de455586392109015e555805900fa01ec03c8c271b7a2a3c53f8a9b0cb2015c30886131526421424683a913ba132c545405980fa01ec03c8c271b7a2a3c53f8a9b0cb220746b0805880af2aac03e807b00f2309c6de8a8f14fe2a6c32c881d00ae01664ee84cb15160d84559886b075241a202bc355150e2aac02d8dbd151e29fc54d8659122233c42468a931ae237ec05f84c520ea2004549807d00f601e46138a8f103a29fc54d8097012a016402b90950b8a209c1b5811d01be0b9c5598dc108c21094722836e904f247454f83a9072e2a2c54183ef05fe373a246c5ef1b222444555807d00f601e46138dbd012e02546d1862505fe42141d583a914f62a2c1f78331066602fc6a9811e86ab2aac03e807b00f2309c02d8dbd151e29fc54d8659102a0f94180882713ba35844888d91066602fc1b48dcb06a90da653f8a9b012e02543088613023e049c5498da301be0eac6ce835b14f608345514355983e076453f8a9b0cb224747dc8a9e80b7016c5554099902a0f947ba405b80b602c405b8097012a37ba02dca7f153636f4547865901320c4c5438815103e278c44e89d7189a0c44541805b00f60c541178a7b01362a2c1ce880710d62acc6ee895481370f7c02e409980fa01ec03c8c271b7a2a3c53f8a9b0cb2207404c8a8b099627746b0809a8133015c06e8099012e025402c83a9023a0dac1b483190846127204dcdbd00ae037402d8d8900fa01ec03c8c2714f62a3c53f8a9b0cb2247454f8097012a3bf41b583a915160fbc265809b023e18944818a9281372a0c48e8a9f0136025403c80df021a03f41aa8429150e0c7c4b484d509ea144a1b5c05701ba025c04a80792159016e6de8a7f00b6015c40e868f0132025c04a8d49217603744b4848d217e2a2c1d3825706d642f285fc07d00f601e46a48c2707de2ed44ee891107560bf404c8097012a096412b81d906620dec541836b86d6047285ec0571a92037404b809500f20eac856d085215a0472246c07d00f601e43ff8811102620545598aa71b3e2a1c29c848d0c960f243ba8851101942ee48e8a9f013202540f681d304a5352648e8a9f013202546a447c78d321f1a85cc39f069135260fb8d48a16f0f944104dbd923a36f285ac321100142ce21a9028a163074c1174dc790d6371a857cfeb00b942b631280fca15718bc2f350a981b217aa853c27f0edd312e2de8c4aa0d3026404b805900ae41a425350a5843a0dba851c01901b9357e2148d5ea1430bfc1ad509f863e0f3284ecdb1108d426e32c83609caf1a542d486590bee395c1b0509987120d1248ecaab1dfa2472832c639189d1a8618886a085cf184c173491da0ca247284bcd9f100242562e285c312d141ee12c825703960802832caab20ee41941d58625189e4212832c3ab0c72419283bc62d1b930eac4054db98162200253fc09b012e41ec5578dc9151e36e483b86270de61a44555886910ea0d745598a8b153e204484a8a8319ea27a43a58c7b14f62edc6278a7ea12b37245478aab06ba2a7c48e8dc9151e18a4669509383e21c92848c3ef211f0bfc199508d8fc21dba780c019028536e66e48db9151d372631a8dc915163c0443a8aaaa11720444b68d61189a277442287e306c142261f990878cc6208a6e4caab012e18dc83d8aaf0b92372455981d501361bcc3488ce7102201ec03c807d184e42141cb83ab150629ec7e68cf4a10b025c04a8057024e049405680dc983b0b9460e4dc99b9241da841c5c3100123863d587af11c22a9a840c38d1c4d15e62bd8578992f33bc6268c969073171441c507f93d627a46b08c7b20ba174a83ec81507be208283dd07710de2aaa83cc5390c9541de31a8f00a0eb01ec03c807d1b3d1f9e3f3847ea0e70a5c23d5071886a2aca837c14107a535fe3bd8d7ea0db19646b3506b82821942834c4a508a2108a833ce45045d419604b809500f2417a831c4450f7a2132830c5b90b65390e2d48e429a0f2044683505f824e049405680fca0bb1314683cd07103d416e28c8bd10a3541663ca84d90eda163c2615057882a2efa82ac395100d414e2038313079941463bc875aa09f27c444e847a9fdf0dcc7f78370a09b10a418389f51e3f3c7c1d8504b84fe1dca822c349068a) (ReplayFast.packedGroup 6 0x183a8adc25704aa0a9c17b4ec986220e1c764515980ca138c2f251578c5644042f3515583e20d228a9c7d50fae06f28a8c87f10b143ae23088608e6b1aac875428d83720af41468734997f32fc36e514f859a0bd27bcc8711ef2159c1558065203e0b2c17a514d874e127c25082f302d201923e1c7c50f853bd61c78c8e881f03541a3440d881e103403248ed91da19325e9c5b71a7623b632581390a62019211dc3ef057211ec1988fe104761cd610b88ed03c90aee40884350e6a1c1c5e9429787de204449f89dd13d63f1423e8e991a7e0a5c15d81551de9452e3ba89db11c145262e185c51339451e23d8cb90661314e30b8c529837102460d514590362c228a1c83510661a1461e4bd387de0dec17f884713d627a44f889111b2231ec44e835706b234fc5da8fe1066607040ac855117a545060d5846901e2066a89fc1ed0e4d44f60f58344875f27ac4f489b112ba0ebc3ae513b84f6005289bc67d0ea53aa63eb885a8bbf177c20b84191d51177e3ff834b226e177c640883aa2730f4c0c88144a26f1ffc06d834aa26b0ffc1fe8064a26720ec898c40b08120192897c837106644b62058c809d5301946408ea8a25730243b78bed0562156c3d4507388960dba14cc29d20e50a4e14c8292840f0dfc18482071e1543de1e390f6a0af0334855405780ae415a81fc057207d412602b9048a08f015c823441380ae104a006c0570019306602b8c189877015c61d4c3d80ae30f2640c057190128ae02b8a2a9b87015c6e14e6b80ae39aa774c0571dd100be02b802e921f015c48742e980ae0ba270cc0571c313ece02b8fb29927015c6494f8380ae3e0a5ebc05717ad349e02b8d269d5f015c757401580ae0052009c0570025005e02b80168d83015c3604e0980ae3822705c0571c151e8e02b87a29a3f015c68f49cd80ae273262cc05718b12f9e02b8be69773015c5dc4bc780ae2f1a032c05700c92f8602b8be0977f015c5df4bed80ae2fb2894c5ab0b5a300a893c4fb0e8136361c98d8ca24b0b9416087eea247015c33a867100c908fe1c480d9047d04ae454812b116944861568200a23f0e4c795511d855e0d2a65bc057002e32da6b1c0570d7a1afc6b1511b80ae38243d3504580ae07dc64687270aca4112202c057080908fe02b8cb5069208fc156911982de108288bc2b1055e0d3288acfeb20f9444e32c8976a22318e4288510f884e2182886c057177e1dba885c057081610241de806517ce14c43274c9980ae005c64c4d5380ae0dcc39f8d530e7944262de86531896192c883c1631ec9441623183cd05ae2182736c1991cd9440e39f873b05b608ba880c0570cf619fc03250ff8ce2194287ec4351099271687d85c50b86271440889b6a1f72d6c4088b5885031dcc3b682d7050143e63a28b0ca1ef0b5414050f580ae19dc33c8c3d1cd540e602b9039106543ce0b68346a1e3015c4388c92a1df015c2708b8f0e461c9c51f8567055e0192876c587097a14ea29ac01d0a6a0a0a875c0570a62019433781330c9943a607c8376a1cf07b475350e58fae2182871c61b0de93d960c78f64a1c31dec57150df82720f4a86ec2770edd436e023905e9df33be406248ed91da239286cc3f105d611ea86bc45b08b2309a86ac1950179434e1d58e7ca1a327a44aa50cf887e0c1c1af50cd81d601fa865c13d1c3e01fa864c3a7218f1d2c55a4daf902236ba862c6bf184d430e6e98cfd20f9430610f8254a17f187430350bd887e213e4a289e9109d395e3098e56a177071413550b7a0fa42b667e8a1e87230e441b7509795a60c1c56850958ab214f2842c37b1aa941d62d490719c1a207a834cb0d0e8a2c3a82ccb0d03c22ae2523ca47156d41461bd8381156d408656a8ad307be4082811c19508d53f96329864b02c6050a7dcc05f0d1d3dde3c38b0c9ecb02d40a14f6380ae21746a98858837b015c00981bc9e83408c5704c4198822d3a793c0ef01ba049a78dcef30ca6192c0b18f078abe1a3a779c57f0aaa169276ac41f0ca6192c0b185630d1d3b26110836e913706d40b2889a9d6f05ac2124c058b52184c60787fd09da13ac6ec8c049d2f27e465c8f769c4b116c2328b2907b22c52711c7d310b5373e16e87dc9b7b015c00a8017002627126cec5170a3215742724d7f859e095a6a9c195178d344e5a18747157d33fe023825899bf0b6c03dc05700f532ee620881e98871d2c5634c118fee3b52001c239000501ce41f807280030c940004a39863a28e23edc05702be01923ecc7d901121f6a559ceeb19bd000e41f8002955f204c6bf44c9804e1322555c03b188501ce1928072954f20547794001907e0002551c8171e0d2a7e40c8e968a4f149c82c498986f6262254dc08f1ec52a4e5128f40951f0eb475b4a8b9032388a543c6ff20a1287e40c8a1e95070e047934477902a11da53fc81519fd12c62588ec894f7205485b49c9903230424bfc8191c4924763e58742801f0e3400748d1863223423aac2910ea923861698f1a8b0307344bf43698a2e160428d435d80ae0054009801713390d0602b80150026005c4e441d59a26025e02b8013002e005450b4095959608945ba407d80ae32ea03dc0151ec901e659d8b8505ce2d2a02bcdcf1556354c48e8a9f06ba18e484283ab14f6015c3a48aa280af354c48e8a9f06ba18e484283ab1506))) (q (ReplayFast.packedGroup 6 0x46ec5c152e1962e2e14595922520f94b7e593877b20f94b760c7864e9f273e4c59e52db81ae179a7fdc5371ff53fe629b8ff8a5b30c441c38344a5af05846f34f6b8b7a021c7b586bb0c994b5629b86a70c954b4e32686510d7a30da968c3b102fe04b2135c3b707660afc135529d902a4a72967cb07165a36fa966c3ef16054b2e5838af1163628de2148a36a593089c1bb52c7860e303a962c7ff1d4e480a961cb1315962dd45938a1b15f92cb65a0865916594aee95d8aeea3ef47dc56252c1860e2bf2752c0971d4a285a95fc0e315554af6056803ea57710a458c52b98cb22d7a951d2a316654ade3b682d70ee54ad63da8b0f13922be28d2c01306ba00548d252b3a53602027b5c0850fc23daa958c0850fc14abe4148823102a3dda138c7d304e21dba956c13d00fd460e18e9182a5571e1c53d52a984420e4c1b752a78e8a2bda952d21315c94a8e3a28b34a543162c61b529f960610d4575529d87ca0eda94dd13b0edd4a6613a87729ed704cc09e8f6b00c94a5e076803ea52b192c0c986509ed73dac03f5293a3c20d2a84bcd87212d4a461c4836ea5132d1c5b0928919894a3e21f8aeea51b4674443819383264782945cb0d085e2c82944cb11085e2c92943c1e115cd4a160098142a4af021c61b4977a4ae208c4bb8df2a5071ed43d78b72a50309dc3b9527f9ba230e435b81bca49f0664927527d90020c8418f8e9ea4f7020423752798d723a045e388589d031ae4740524b8626492a93bd1e904ee1dbc3b985370fc149d63bd8afaa4e718ec3b685910fc140868108ae690af18ec42b876ca4e32c4c6df8ae4a49b170c926526f9002298c18b807ea49b006c29c924c9a3f21c468f526d8cde0192935c1990d6e01f400b82dd0e85489e9339227103d49a618a83171d3d499e6df8d6715c5499659c8b1316f62d245ba8ae50b5235ec38283011f79498e0b6816f069548661c392189f8310347e0526185ba21628e9c31123a5497e5828b3d00e62b5a92ec8671a3d121618b8484a4b70f64929525987ca0f7c56a5257961a23ec5905255881a0d1a929cb1515fe2ca45bb8ee31599494618d831d010549369268652a49f021c0c88c370ca549360b181910285492e202834a9d1f17147478012a493064403f85c50c99491e41c921b0c954916009858920d717148355243838208ea8facb1316f62e048fa8ae481a7103418b80d28913122415952298b5248a2920cacf0e922de291fca0300e62c3c91ec7491571280e5018ab4a4770c048c352398c4a181a91bcb17170a2ba49128a7aa46b1f7c04b4fb59f6a2ba2919cb1316f62b94180877b230d48c65898b8300e62b9251bcaf1146e2afa917c40d069548b65898ae506020eca915cb15170a01cc57352298ef62d1a913c77b162148963bd8b7ea4470c041ec83b2a443028c58b521f964a4014591521d811211aa90dcc370976020a90cc3110691416682c8ad2a42f16dc32791e10bcd48561cf8346a4272bf41bd8b26a4230c4468a520f8d7a4836325920b8b8617140415209a412206440b8b10a4132c5c40d8b7ea3c302bc8f052079d422c5440d8b7ca35b2e2459c8b81169216a48d65205816a478409352038b861714040520194b620828ffcb1515ce2ca44fc8acca3fb01840318420a3f72c841f78adea3f306640c88d3aa3ef0bb459051f58ef629ea8f6ca5b23da2dba8f9c31f05b247c613c81d6a3df118c2328014a3db1de45be51cb8e8e2af28dfd1bf239547ae53b8819162947a616e82d50edd472e8e58b84a3cf06640c8864ea3cb11a42338014a3c7028c83451e182be050a8efc0a3162933761808cdca3bb1d0c0e98800a3b72b1c5878b231ae62b828ecc123024a059406e51d7966e1c1459a515188ae45428eacc591075474e20691d1870a0d128e7cb070b522c128d9d1b31665473635e864ea397204440b8b7ca3930e6c65a513d874244f28e3cb6f16ee1d1c56651c5970a2d2c34a8b64a36b46d45a151c396be1a545a24a2f945e2dc2623cc4716d61c145b451c196ce2cf43098b4ca37b46f45a651bf9022204c5bf51bd96ce360459e51ad96f62ce48d68b62a3772d2434a8b62a3730bcc15951b7907620cc200887ca36b1a545ae51b38cb22d728d8c39f068946be3a58abca35b196455751ab976a207c58c91a98cb22c7a8d3c40b00c9300e6018356a34b1d144cd50df880a437a8d1c2d908dd46860c780b501f9467e2db8b5aa0f3170c83c4fc183ee0e641a649cd90e63f044e649b7802a26da8cec5b71c0e30dc328519b8ce616dc7d988330f2632040b0816b1c0e194461b85eaa333134428a85550985103e032840d081d465e0f590c0a32b1f2c430519390020c5418b8042a32307cc1a6518f883e14528c6c4690d6a21828c5c0f11c3d46260c9831907aa39b41518282a30f0f9453d91859fa60eca8c1c31b00fd30fe61f8837082a32028c0c0f5071e0dd28bfc22106e945e63729178a2fb13dc5ce517b872645d28bcc6e30bc945de178824ea24f1f54893517588d245ce0788374a2e31404021516f87de11f28b6ccdf0e7d45ae22583ce936f004c00b89b6a2d316440cc82dd00292f9612d8be4a2cf115403e8311070a114c0de8372a2cb1f3c3e681bca2c723a445451618a720a028afc311070e389a8aec0130085007e00b8013002a007a7c1c22d1f06) (q (ReplayFast.packedGroup 6 0xc1c4a2542b802a005c4cd53878c7a4e1a991d32316f950a6903897725d246cc991878120fa2c648898b1ea84f0e94252542588c63abc0404fe9a4b23fa27fdc5391ff54e5e02f9396a84720a4410881525d1217e22d86bf10bd279e2e189e6a8432d2c5968b1b11f62c1aa0fc6bf2491507623291ef002e004c4e540ef81de00fa87bc85521ee194a559cab30f11132606084c8a83705dc0d24bd79bba2f5a94ac6730b6e20dc4198407187a15942ad8f5da52a3d72a0ccbbf0cf2505e5f68836a82b16a478254139de616942c2876ca8230b4c0e882369e0b206476f8f04a81f05040414edf90323b7a80dc5b72035503633b8832a15716dc855540b8d2a43f2a04c5312261501e06b8fc6a80b2efc41d5403903210bc1ec83012001500631a839f01aa06bc73e53ff8b4a144a87ad0f5207145de4ed8bd28437086c8bb424f8116093a934c27f03ad38ce7199268a7fb19ac2d186f0a66f0c7c99b53fb800a0c340dd83b1076e10b409653f9863e0f4a9fbc2d5079d4fd61808942a7e714743274d778c9635dc32748c3802e230a71bc8171c6d4fc65f3863b25014fbe585830115b94fb6049808f0dc1429618d90a4a7d72b4c50f8ad4a7d344d49c45187884e1ddc8c3478f8cba1e3c1b047918b6e17921f3c79107ce39429f3c81f14f64ba28b0c01d22c14f960f591b0a7c7169c32641e983d209d415953e1874a06cc25353df8a72276a9eecb0f11f62c8a9c7c53120954356190938f21aa004a86fc31321be01929edcc3d106d4f662de814106424e3c64183d50d7609f40094eaf863e3aba9ebc321271d15de21b8576a1770ed485d83b297a7448c5e953958a724e529eac08f0122120264cc0131931469e9c48c1b234d4f4e61e883aa7130f3c1e6813927114e363c883f11ca14e2613b8064a10f2f9c4764fff87ee421a2f9c5b70c4e4e222bbd0891ffd12ce2bb85f3096613ba1d7c9e9075e4e329e8c4f500854f3e29891d4a79b4f340fc8be71cbd4f36156879303e230f42988280a7972f9c41d53c9810e1aac6a853c7936a27b29e2c6630cc222929e1c65302c6370a5c9c62f17254f0606a834c972716dc5c953bf8b7a2e529dec5c51bad4eee8a48dd713394e5e2db80db272d400649789eb0762211c12d9000a7730f9418083b0a76f0f9469c516ba26a45aa9dac8ed0c9e1ffc3b483d2a7674ec44088b7715fe2ca43da90fca763212442287b5265d4ebe9418846a75b0ff415283cca2d70c648b55349a6922e0a9d5d1231a754ea629e906aa70b4e1490753a7878a14cc32943bf855a49dc1df8e5ea74b10245f353a388be117400a53a1827e0052837c32120dd4e7e66c81f917cd4e762e289bea73714e4261876d0b1e4c6a9cccd01108d4e5e89185eaa72b13d42615391a7221d6a9c9c5c30c9a192c09c852d00c94e4632a851d0c954e3e0a08839149e0f3c329912324da05bc2ac868e97632ec4041538d98f63962207c39b081d32de0098cb6a7171ffc1ea50438632410a727d1e91c9d49b6335926ca71319a42f25387949e448a9c2c53301054e0e29980169f73018c7dc5381993e0f4c16a8282a6ff0ab4212537d8b86005c09f8652a6f7187c3035379964e0fbc57253779d363e2a9bacb8316264bec59353738ffe1904527537181021f729b7c74915854db6202831300b14dae55e820d15dd4da65bf8ae31dda2c929adc91112d10efe94082770c8614dc9ad8a4f077e0f429b3c043007e18329b2c65326b6293c190921aa6c70a8c3b95361a26a0f429afc2d705a61d0a9aec6bd0d7e3aa400b4c0b8812302a9adc31f04e60f529acc74b15994d5e35b86bb002d4d562c887dea6a71a9c3558016a6a32bd432c8aeea6474c8c5b0534f879a0b2c24f5347908a1efc9a3529399664a4a9a6cb390b522d229a5cd79268d4d2657e8435164d4d1e5928cf515f53fee2e181df1ff64adc00b53459d3e2f7a846c3c90ee538d618f8e34877f0c841df808121194d0e1e18772a64f0c7c99353418b522a8a99fd28310894cf657d843516494cee09f83d4a6730c7c8f8822900294cde13981d6a66b0c7c99853338e962ada943d28715994cc6040808300fe48d2997cb23086a2be2996c81316464cae1f78e58a64b1ffc992532984e60192993c27f07a9472618983fb2391046e089811b22a94c9600a821b23e14c8e32c8b36a64304fc355864ea63f480c14151f1a3e2005298ed04b01064c6e3b692b70fc14c660519317961a4c563a58ab88d93022436453138102020c03f91a4a6234c045c2530f80e62b7a986c22d06dd4c2e8428abaa6132adc6b98aeca60f364c1af53058b6e4a548ce8c372607021c8f04db7a56e3fec6db5301962e2de45678b2b14362c0297fcac51642286c57b52fd8fa6005295cd22f16692cb65968b4aa4b7496c594522fa5722dda008c8690021426620b909881a7034c9178315137d42b685688faa5f723ec67e8dd2a5f329dc4119259162e2b4c7768b029b6b08346da52f7904649645698d3f16054b3692c92cd15a54bd618b89bea5e703c40de4df39046207c3bd8df2a1330c4484c52f18b7a1a9432552ef9032287c7be884486eb01ec0de8374953f2a7c6bc8b10a5db2c440398ae2a5d702d401f4f8b9f162c5a632c5bd18c94ba658a8b0b0cb22c12973cb0f085e2c8a96ec19725b94b9621a8b02a5c7) (ReplayFast.packedGroup 6 0x3bf41d5948115f1478e3828e0ca30f36444ae870528f942ee95b8d658b021dca5e8cced17a1344e689864c97a32f4485d8a7716164ba45838b1725f21a544eb8c4d1dfa359285dcbd1119e028a5e8cbd11d7733ac1d5923c97a33bf440a880f1aee18e4405837921762f441d183ab022a04648109227230e169c8f18ba91d7635f28f1c659143535f66be92f6a30f408491390bb230e478a913d09724b22054913891b18f632c497b85d10665489e96586131435461e400945b212e496420e881524a6489c0948de7026e058c1918bbd002a073c3e98725230e2182913c64d0ca6195429b92f70a0a27742888d611b2213149135253a8b6517c39287270eee370c2629423026605c44ee86551ac23644913cd7b2595478e84b8815244e246ca3e92cb14361c143bd9074a17734cc2d285851ed52f4628c851b17a2163c7b5d21d10c135dea4988cf875633aa407d0f3119e203c63c88cf101e2e1c2de9069102a478c5108b69153a2ccc59083df16e2527c94592fb2186374c32a86630cc21ddc52d877b0f1a27a483c92d51aee22b44968f6b2886193448282b5025242ea5c3c5bd0c3a182485f88691ec5203e4678fbb119e4a8c9298b430c6616a45b48b0d16420f7c40a8a9d1442233c407886916e2527c945884721864bec4f589e90f161e34331892d112222b446c890523962e1c57b51cb9b220c1c4bf895d076205f43aa8213219d203e5b491cb101d494e83491e3919e18cc3a28b23113e1e1c83e89e3113a18cc57c809b1b922b1a5c3c80b072a0e2c5c34dab89ce16542884c67954e36ac1d948cf919e0ea46338c73119d470e5948b1507b20eac1cb9252919f233c879cb6f0e8a2dda467cced119d344e3298fb90ab24464879868e919f33ac68988cf0b7a33ac6898fd10c4a0eac30480df2615344e1bc8b0f16d22b8451383ab158d233e8e18d13119e2d72689cd1323970eac1cb92fe9a27470c37e83ab072e425c8348787102a41d468951c396660eac8e548cf919e2c7c9f78b4115ba1bf42d48e0d176d319e67591e32992319c8e154c987460eac5c354c796ba1d145af51e3873a0e9c8f15415970a2d2c8e2941498cf16f41bc8b7716f24ae497393dd14ee31ec7e886250746425c6338af8a98b257414b54c39b224212707ce0f052d470e95c91c2a98316a4a5fca1f297b3b7c4f454bb8c4a37225eec2fd0ff62f741a351c3961e2ddc5bc91c3215a2c8aa5ccb3b160a2cf469c8aeea96f2d0c3a58abea96b2b7c3bc8ae2a967431c56f54b19f66503461e54af81462c3aa56c74b159d52ae3a58ac2a953028c98a4fbd9f7a174aa53c2ed228d27464e89028a94b077415b530ba6164bfa92dd25b16294c2e810909720d21e1c7f489dd1b221d1c9858ab6a947004c4cd530f86fa289a5c3d0f9261e2e1c5b8530f8e8a4c3aa50c7b51709527e3da8b708ddb18dc09086ed10114ac604392b0a93b159c3d4511783f2445c39452ffa5fe2c329ffc04301064ffaa4dd2830f5a2dfaa4cc5b70cd218a42f2549782c6379a50dcac315ea286c58f5495874600b26bbc06100c614c433594631aed50ae009942aa9272af45778a1b1631524643d88f6a91f072c020528fa51e2c123dfcb4d0f7e2d1aa46cb370f7e2cf2a45c7d1285d522615382ad094538662db86731c3150363ce940c90bf51ac42f548786fa2b92657d2f1195e441e32591070ca54a665f3863f0f364a62956d079255a19329f9c81b06021ff44838933136a488c724812927e5132606184c894af038c0608a56a8f33d0ca3c947b196e06d429b8653072603b48f08e46a90b4634960895ca85f116422d8cb6a0eb196483a5185860e20541ef907d085246128c6d151231a50bc4304f699ed22d22a41c79f03de1ca2a40c42923b551fe2c5853ca8fb2dcc5928afb1b6a2b2290ccc8110761ca4156841a9b9f07dc90c4cb390ca19b47a1946b28fe17146b5885d196651f46e7547f8cda219470c547d8b16193a9b8c5c50b86482c9b8521d810e4872a3dc46710c151e62348860a8ef021c00d85330286194aa3ace5f0c9a0ab4a39c16100c930863b28752856f11ec23e82b702ea3082649c867192551c69e985310ed951be56f86fd15c1276e5f3863f13b551b62c7858b0986020aa35c087010a1f7268cc86d1a3151a60f681d6a8cf23740d2546590da40d2a2bcdc30eca19bca2b4caf8dd632ba745c7d11d15518e93687350c95515e099864ea44f26c463d920728ae489aa30c707099d515e32a92b92646192c3bd9456a8bf200493781cf00fe07ec09e8fb90c995176234885d10fe51743ff8c90a8bb20048c1945ba0f23ee49e1545985422f529e1c53920f24f0c8b054578a3a3922a2ac1f100fd39263828e48a8a719d48918dc31e1a0a843b754518a6e276a8a8d15110c14e469c8881ea89f05746bb544d8a6e282aa25cbe105461082a24d447024a417c23381bca88f062c0ca8124a88b193437981af1ec9510e00980150f0e266aa20c39903d60d3292ac39924a92fee2988bfaa87f1f74430543d871a460c1b7543b85e6127291dc815247550e603085671aed50c6a188b74a86f119403f93d78b8a4f5aa1ac18902ba4a12a19c5590ca54ee640a93b8847f0c4411f51778a6e45daa18cdb515f9356e1ef881518f624b483e83b10eee356aa17c467196d4fd640d93f4a85b)))) (q (q (ReplayFast.packedGroup 6 0x1aa47a147918ce61e42823c3852421150618a91548a6b022429a44ad8a8212b2017c873005d40fe1e092d6a07720fc8f55017831240ea7eec4bb202d3a3e158903e978b0c0432c88151c1a36fa1b1c3a519fd068e36c86e10d2e068a076c5990db1014e04780910905002e005807916c62b945938f4d00a603b41b149158186196c4b940ed95ca0de478492131596011c48a8bc50b8a0c74076837106e611a4233807d1d1e1f4433c9478978b26fc2e190790a7219e45f38653220e2efc06e947704e250d47234915a14a0874233915a895f1a5c0cf86da86c70f641808b3916922dd45c687930e4a1c8c0ec84c509aa137c198891518ae37ec32a94750b8a26fc0f681758e922b2a029c079171a01e47a68ae500a6484c7848acb06f20c0459c8b7b10362dd43828f6913662c9c5a485a902ea1ddc6408e490cf214749f9864b084e443c852937082eb1c940f681f517ce20ec700841b02c23544905864c80a701e459c8b490b522b941808b7b10362dd4382890713564fd44868f69136624fc3d68b63164e0f647a68aa9145a154c1998689018207645c687250eee3204724875d0cf2147412d826504ce4fcc3258aab221e1ffc39b8bc526e1002e03c8b1300f20d8c3a78b89145a29b45ba8b3916c62d245728b8126f216a41808fdd0cb220544ee89d713c235f46b08f69125626542578fa50baa1bf4384888f1116002c061890511b2252c26780530a8e09ac370817502590d8e9038b3916c60d8c5724f4d971228b45368b7516722d8c5a48ae5164e2e0c97185a906020f6440c842f143e27ac4f489ef19e22574496899505ce1c1c384922d204a05f43698eda9e831a5471b4e9b814209aa738ce0d25ed0d8e1808b7516922e045bd85a923c63f7203cc0791f8633b41b188cf1fe939663c993cd0e4938ce2178dd31e9a488a6c9c82d1ce230f26abc55b0f4931e60fc8724970f161c28c480f8e8a2c821b1c0790647218c491407980f216f46ab861d064638cc400432380f2355c30e880b0b7a1824191836310010c8e03c85bd1aae187430480df101e202c63c8b87217e364c40080b70646073c39387250a0e1e5c93694449b27425c1bc83ab262248ac9768d930ef62c0c569898915d5364e9418d9315163d0486189eb298649d26abc0791aae39641ce83a71d363fd6a5780a324793a6e4358c6e9b273a6c576921f1b26371272cce590746355a72ccd5706f201e42de880f0c422014304860701be13e427a887b220e396440082fd06c602dc9b381cf03a61c9c392850b0eee1e5c3b28861084e3fd4129902124b6408482392b927ba3fac8ed5047a08e2c0c5758ab907de083417689d0a08f3fa44ee89e31b2222741ac93089cb330dc63e853c9c8328c40fb825904aa0bc411b4d5799ca01e263fc2670a8931f62ad872297a307dc96c4ab38b62355a518c1f1208d11de53f86590c261a5463e8477156501e65e8805b00f11efe2b1872280f33bf45e88fbb212e2f4440787110f7e2c545bb8a3114e22ab459d8b6516962b9c57f85a90c2631fc5c291c52942477ca0a8c49154647ac1d3870913d63b945be8cf10caa01e42fb80df01ca038c5558639008e37d415a91d903523a3a63fc86b18fe340e3a48acc8f7f203c9f78a770f7e2c145858b071cb22c5a3dfd3ef0f7e2d145968af115b22d343da93b68f7f203c9f78a770f7e2cd45af8e5916f11efe407871127de1efc53b8bd11c82340c2d48e59143a2a6457a8add21a71ed421f884713d224b463d89eb07ca34e4331866125fd396630985a90cb21a5483f92b5112d340e53b8a11151a2cc456b8aef251e0f9462487b5297227ac4f486550cbe31ec4968a7b1a0625fc46988fd02524f8c8e54e4181462d9c59e91c115d219646df89dd1ac246f46b884c5017e1c8c6e181ad0c72434a3dfca77212e1efc7208b0e8f7f39643df8b449cb339645128a65166a4ae48c38b5e9cb348945988b3d15ae2cdca46889707ca33f472c52258b524894941944313d231ec78a932324cd510e44b895515e948965b3922516fe1c1483a53ef97a236164358d84a44f1d2455f518795c22de457c86951dca3122720cb0b160e473c58b8b110d2a2a8a3dfcb2d15e22b645a687bf276d2f465e88e41162a2ddc59492271f9e2e14a508dd313d636448c38aff25970e2c01651879b6a4a2c5664a238c6e288a720cbd126022f449138e41161e4a2c91e4e4197a2489c7208b232516413e3a48aba9c83203c5e892271f9e29dc8c3928b26223a6c7208af9158e0c1c04d893d1276356c6268dde9c8339047cfc379005939061ef904f1f3e17142e187b51d360f7c6e990c313e21ddc44e872508f607c4720504f9d360c1c55b87b505da413c6e94f9f9d361ed41ef8f9ea51718cc6275187a5164b2c8c38f9324524c2e3da90c2a30f4b2c53b930b2506374c86189eb0eee49d41838c8d230d4c2e5808b7f25c20c1c8f14ce98c6e33a2913cbd1244e4c0631b889ea5ff274c53d88a511a623f48e552fb8e4a07644134f9f9ba64bec4f48655125a3e7a91fd23f25f3494c039523fa4a64c02913d227247e2f44929c6371b913d065748f4124a62b8a965cb7916e64a0c929528b966a2cf459b948d24a71dec861523fa47e4c42913cfcf17a333b45e88ae72387470c6754bd197a24ae49ee89e3113a33b45918b0f19d6) (q (ReplayFast.packedGroup 6 0x28dea5e92ee943724cc19191c293971e4c487498d802a272a4c3cb29169653045c249339d76039c49992cf163627746c88efd19d62bc41bc83ab146d24ce2d48bc512533bf467583ab143524062b085a4885b005418d91e52591039e77e8d7680df16bc2758c0e801701e45ba800b01ce01bc58986fd16da1c145158b8107ca2dec38487070fe211cc1808b49167216a45368aa9145a0c942168b8324621ed400190d312021ddc53d89dd13ae244462690071f12211c2218ec1116a221449480c107060cca480c9010b522aa451690d315fa41e40d9838d0c6a011c3798e7d1a2e168407892bd037a4a6c18d90e69203241c936442d90da06cc216872f8c6a1bd2216c86d0cde49b46e18e8b285e5224392406f81ce002c03c842d16da273403c80e700162c4c1808b49167216a45ba8b81102a0f944a187fd12ba275c48689330e5e24045c188210eee01ba480cb13060216a440a894313ae0f94480490785e607d41b1490190da2c4c40a88210eee3a2ca17885c8e5f0c948fa406f93d62c4c1f28815060229b45548a2d064a20849388fff200e40043308eff1d82110c14d829111aa01ba073c00b00f22dd419280e70cda1cbc37e870516da2dec3c98fa31cbe41e43a98e01246251d40f6939c8e5f002c073866d00f22c9c589830116922ce42d48b75085a2db43978b7b0f261d4c5c18edf0f6a1cc64f48dd28e5f2c4c5ba874f10361eb4659895d170627ac6e9442d80f22e2a135c63503561bd20c2d079137e171495640e780f22dd4073870516f61bf45b687090e0e2c4c5c08815164e002c5a48b390b520614308842d04d6051c06186632112370c4ee8d61122217646e08f3e885b1bf45b6830105121e341758a7f24da27744ef8911137a2a0c5658047085a1654379851b035e1c7626f8064885b1cbc3f7426b97020f641808a6d155228b41358b830f6a430c6e9878b13d62444466426b96f62db45c0881507b20c045368a2d085a198469f89dd13ae24446c8892b0af624042b8826b210a04a457e91410d4614dc745864f0cde370a351d18d0fa632da2bdc8e90e3a22222b8c8d7120205f4135442d96f62e0440a83d9060229b45548a2d119a2244452890d1222236447e8883179e24ac4ee826b013a208447d812902fa1ddc32a90851d1641e457e89bf231a450497e418580f22dd4589881500161b445a48b390b5229b45548a2d030a030c3318d412111061638487070e0a1bf440a85a9085a1e341758a7f13ba277c4eb8cf1137a24ac39885fd0bee15c498581848ae315ec2b887ee830b06143518987131a2354449817d0856488a216c81507b20c044838661119a10b4486842f18b5241e40a83d9060216a469f89dd13ae3584678892b1f4a222446b890104d605f409681810bf510b640a83d9060216a44668891114a243448888d911fa220c4958cef13ba09ac0be86d3201e10b2466c8a51152220c474871d81820ccc19b838103c9039e03c8b131702205459383d906022d2459c85a9155228b44a187fd13ae2434499882111f6422407385510ba20ccc19b83810536224445488d911d24fec38e40e780f22ce45898b81102a0c045a485a9128a25e448389ab0ffa24cc4a189d712ba0f6400586d116ea29b45548a2d064a208447d90890eee154492d8bb713a647d45ec8891114a22a446688d911fa2524a0180e7085a13b42bd900f0e6e05f48de81bf04d510b61ec8815104223ec2a8830123aa0604216922281cf0c042d4894512f21ff4499894312da303c3c484eb02fa133c91185d7085a10a407351d58d46261c4c68bd9112610ac553400b80f22ce45898b7516920c945c493050dfa1c145b68b7b001611cc4a3925d0f263e8c051872309be07d45f391d4928f2d8c5368a2d170219641f287090e0e1bf43f885a9104627744f08d61132a36049888fa51106236c4a381a30a8e133a982c07916722c4c982800aa623030c32d85d4a60b2d8c5a485a916ea4b5e5e28b8125ae4bfe92e8b8ca5af2e0c97188a78f6a3c12005c07916260c9400547c58f8a229a1d7c77b075d410653f9040a4d70c8499a51a58ce646927bcc1991ef120c64188e4ca1d3140493548b9860a22e2695c31d21d1349e8cd8d26939b21cc4e68d2b18b14ad63e5886910b21aa4359885b033201f43a1809705aa1dd48f4855b21d9300e1ac80e501c6300a2a5ceeb0a9515de4088576875f206c1d750019032400249bc093126d43261ce90c8a083205482050d582824352919cea124650aee01c82ba982300ec60849d186f6274294ec81d28454a3e01e93fe9be73a846f949779d4225da946c6291f7d3b662768ed8922b184c48a4e33903238ca933c6732035496e409932aa49b11349a7524986264e02902c18f240946969468790a313005c8d2512b84fe44aa7bcc085231120c64188f7892df196c4b750278c26409a4fec31313f9000e1928002a48b1aaca2b522588aa50f25d8d20b1761487e2f19304a423066492451f1863e47c28f5c01d2205442635c910881330c0404c508585fe421245cc5ad1171478e3159406a3bf1f4ca1251db8d6a51928e5c72d293547062e19394a37b0c0494e5187a48a20e208dc31502354556926907899bb205466e513d862a44f28a0c6b52281415e2dd9056a237159c88d50ff8b6e43fa515c8731455443e1d693769e87) (ReplayFast.packedGroup 6 0xe8403c86c903ee28c411b825105ee0aac646456f8b521a44574909710323b349f5442d885a218c47b8749101a2ad2216c0790d7e1af4216856f15ce36f42338ec91a0515be03c86bd0d7e10b42b78ad9003e119c76492268adf01e435f86bd0d2215bc44088c308ce3b249b74881871616a440a86590c2615ec1a08467190a037c2fd897910af314463d89451b062f722bdc6130cb216a440a88fb13ba27846b08cf112ba26546448d811ae23e14521830f061a409477c456f8b5220545008a7d15ba2b5461392590cb2184c15a88231ce227744f0830f061a33c44ca85f7095e2aaa2a5c39519d510b62168ae70e924194566442d885a33b4810442d885a419456c442d902a16a48328add212e19647384271902a41f48d4881e80df002c6768ad680170c94005869101ce2ce45a48a2d15522dd458985a9060201bc35586a70d5232dc5c1881904e210b437e870516da28ac5c083e50f6a434c039884515fa0bc4007838d13d627a411080df04a224446788c7b0bf6076493885d1066d10b65a48b750d522e0c2d48691114d09c6073800b00de1aa45c18b1316722d242d48b750d2209c437e87050e0e1c245b68b7b085a19b43c98ffb10663a7437286e71d0a01ca216cb83164e10bc1ec830114da2aa45168b81216e42b450f85510cc627ac4f4891118f624b455388cc84e32e0ca5f8b2680df039c5898b7516922ce40058b8900de1bf43828b6d16f609c4239842d0d92251c3c98ff9263649cc9e7442d96da2d8c2d48b13145a1a44192925d170219649388c2b10ae2772138c0e716ea01bc3828b7b0dfa2db45c48b1306022ce45a485a914da2aa4516800b0d220c945938f4d07b21af435f8d630fa60ad42a58793253609c48b089bf013a3d4457e921308523b8c216893b121a3f8444088268a972d8c5898933170101be0738b6316262ce45a485a916ea4b5c0738b8916c62ce45a485a916262dd45548a2d00161a441928b271e9a0f645e286bd0d7e358c5c082b50a9601bc40d8b7b0fa61e4c94d827122c226fc04e8f5115fa10a4216890d1f56209a216cbcf19de10cc81485f704222aaa037c0e716c62ce45a485a916262f142a5871100162dd41928f4d1702358c35f86bd17120c04348895f12c21e2406f8a1100de2dec3c9842d1ea209c48b089be80df1a4459c8b4916ea2c4c5b18a11171216a4180895f12c21e2406f8c0f09da250c4868f691366264c0378aa9145a2c9c536896f056a2f145c083250e9e1eb42bd856f10aa05d450dc39322fd2846593830114da2aa45168afd242610a4602457b96c62e245368aa91692499436c84af0b363cea2b7c3d90602195432b88330eee1d7413082671199152e5c680e780161a4407386a90a961fc43fc856f161e1bf438287070e123eec5868b11130e2c5458b8b05150a28245248b030f6a21144f589e9122231ec2bd49878cda21bc3c988328af70fbc74c90891a7e274c2a888cc8adf3eec7e186a90d5618cc2b78073101a1ba477e83ab21b515be5c28efd247d0aee15d8f0a8a97002c07386a90d22152c59a8b45161e2de42d48edf13d23eec50f8b228a97002c07386a90d22152c8e78b171f8640ec19287b5108a27ac4ae9301212d152e0738fc30016039c35486911f760c04368854b0ade2a445a68a1514aa2c6c5a58819215a10bc1ec86610cc6287c4f589e91222257463d892d0b5a16ac2e78aa707620cdc45481bb111115be2d48301064a261c1f288151286275c4868fe90eee28dc595878716e23bf497d8b008a970c0458c8a8d14222cf459d83d9103242b421790b7143e15444f48c7b125a319a073c00b0d22152c3f887f70ff2039c5328b5f166a28945a28b0f0c2615bc2b88b2307b20c8c5bc92e7143e25bc4f589e919e224b417385f707660ec425a86d302fa071c76d456f81ce2d1459a8691064a15bc6c28b8b295d15be5bb922f16be184c5878a250fee1fc45918d3f13ba30ac4998d6119e217dc2b78ec681cf1fe43f886910dfa039c50d85710af629245838a09160a2c2c58b92e91dca1ed44224a1b81ce1fdc34883251a8215ec5838b0b16062c5c3098d7692531e4c7d185810edd15ee6c380e79b0a039a2b8cd1f21e2311a073c32301cd0a4e3c987d323d2216a073c0e70d223aec38487070e0a1bf43fc87f11252285452a8b41163650841ec89dd13ae278c77e89111b2224ac44e8af1104e42146a3842906f60a4c0d0857b0ae124a68e186fd125224ce3fb87f1064a184c32c92f71afa30ac4ee802910af35846788c110bed039e35f86bd0dfa2c148eb8b33131a1f4c0738b3b10c6215a2a5c00b0d2224cc5328b5f166a28945a28b0f0c2616a4180900114362de440c8edf12ba257c4c889e913ba315c9889141245e152c5bb5141a1e20dac5b94a1ba00221ac5a28b35161e2d7c50d8dc116ee347c5b45001968a2cd42d48b0f0d222c8c80094bf16f140065a28b0f166a16a45af8bc506462dda42bc79310b6215c4194dc18e96203456349339eda24ca6c3c32518b535065c5925e943716a45e2498d8026005c4c6493380161a444998a1b160e473c5828b0b1606184c6a08b171aef3bf43da8a851412361c575843506f643f44f58d9119e210cc1ab83590bee084c10892be9a830c8c58a4a1b80160c9450d8c5b81462e2e31c80470b061b340cb818d1be9))) (q (q (ReplayFast.packedGroup 6 0x30464318b439f66152ea069130878f284460883c700b64a8c68f8b7116d22c845ae91b5293e319c5a1854b13d60dac87e884d16d62bdc2138319072a306c8d390a521060dc41b78be70a62266c96e8ce88a972d0c30985a9153a28845b48d9119e217dc27684eb1856152c57b4d1f8e8a344e4678c4299d308848c34c2b85fe10d41bd8c0298230f1c6158b691822319e3a48ac4985730ac1e34c5b8e8a2c8a615c74518863046431880c945720cc9d28834878f0f1c508cadf0e8a2b821e3c3c7142243ca500ceed19fa225a1e3c3c721e520a62328c04878f016c951882916862c845ae91b30b52184c1f783c714b62dac2658813155e277450089ce878f0f1c5154a0196d6204c92d89df13c226d44ca84af140128ae5158c0528562d065a0832102823f52602c13f264e3012515c46323de119400b94a2940333c45b48a9d1442311c500895d00ea1a4c1818a2a90534a8c3a28a6515422d145af8b232572184c1f78787105227746b089111b0235c42648827113f18e444f8af8980b021435f8bc5286d2f76231846506812f1629c937c96831f4c13e91df152314e43ba43c78d7a3fdc29b87d11812482c90786531f7252741e38770946f118ca0e4a2b8bee228c5554a11a98e21ec5178811254619645088b69164246d4a4f8dad1dd928463a28dc094032dac52d899f8b3a39224a3cfb9293924ce1908e6d149e3adc05e49259d5e420c4cf48f79092211421387ab1d5d231e40882ff086a0deca62488189920cc2351cefd16011a86042813f0c9a194c2ac8e931f721a3c1e9816d21aa15ec29e801d050515ee29c827f00fd15be7dd80790d521aac2b78b0f15a6473c58b90690af640ec965869116061ed442289eb0c66364457583a319d21ba482f86a1008e1fe455c820d06fe3c2a350c95d05fa411491e456fa92a15ba2bdc86f296115c640a8819170915be03c86a90d4e1aac3488a0114fa2b8456b8ad5184e2ba415a8819085e15bc3fc87050e1251bc571898715ce3edc1ef90ad216e212c3c686610cc627a4452892d11fa24922b7c0790d522ba456c869115ae16a40378efd15a101be40c83071d9d016e037805b00162b945c6847788ee2dd225ac65918a231ec82e8d8088ef1d241cd83b584ba2b2a1b3c85d2916216212ec1f70e4e28c482284d525e901be02d8b6300162b945898b7516922ce4593806f25c6097437e870506ce2db45bd8e59170109765728b49164e2e0c9718b75167216a440c8b89085e287c4f489eb19e217dc5b182e713de265481289f1113a35842bd8b8104ba21f4a58425d89d624b459c85a914da2aa45168b6d1d862514187830d1106222445288d707b605f41da828b04ba11fc0cf8aaa852707dc518842080df016c5938b6300162b945898b7516922ce403786fd0e0a2db45bd8e5917020a4c32c8f51172a23ec2e189dd137e35840f88f491b010a4e5ba86fd16da2c9c5b18b1316722e0432c88fb13ba35846c88d81286213145c88aca80df016c0058ae500de2e045ba829308ee05d4a5881f71b264b6223bcd25159610b60fb839f1462011c210c25904aa0b3411b429380b62e32037c00b00b62ce45898b89164e2d245b18ae516ea207440a857b0cb223ec34889dd1ac23da46c08d71060e131405f8afd0e8a2db41c48a3100de2e54905945d0d4501be17e8bdd1462445c8fe842122320584689920b1aa1016e005806f00b60a4c2b887f70fe201e45708ad915ae2b74a378ae70e0a184c32c8ae320fe10b45748fb7112d10b635e86bf10d6435c7118c2685270a4c6768ae08527016c14943919ac21752149c47300f21a445698ad915ae2b742d4829315d220643da884513d627a44f78c7b132a0e4468f887115be52a44a29055212d0e466788d6115ae11dc573429380f22b4c56c8ad715ba16a435e86bf10d6435c613885b19be1f4c571881b05260e4468f8adf219231ca1c8cad715ce250c32c89d71acd0a4e17e8391212d01be03c8691001601bc3fb829314ca2d7c59a8a2515422d145878b2315c2184c21686c916f237fc50f89eb13d227bc4f88d9119e224b44ca889d05ce17dc813902501be12d46428af901c615bc5b48881158e081c02e888907b622a22b7c7031d7e222445288d707b605f44bf442d95c21a4435e86bf06ba0ad42168b5f0c262c8c5508a65245e2ddc9ee89dd13c2358467889951ae21e2481284af0db2027c2cc88c68527002c118806f00160a4c6768c5b00f10a4e03c86910d7a1afc6768292885b218c87a94b1188d0d9e30987090e0e1bf43fb87f107be196441189dd13c2358467889951b0232246b88f850f121b6404f85491dc10a4e3828a0114fa2b6456b8add15aa51bc5718c27056a0d9c573886305250d9e30987090fee1fc41ef8659104627744f08d6119e226546b887890bee12bc04f8aaa80df01e4348800b00de2d7c59a8b45161e2c8c57085a906ce1b245bc8dff1032287c4f589e919e20b9c06f8c85285a2be21b3cb3516be2c8c58780790d222d14570857b16ee218c47b406f801601bc118cced15a501be005806f0ade01e421686c91bfe24cc051838b0d4232141188367020a202a499c42d171601e2453c9eb19e20b9a2b7c00b00de10b403c86910ade2b645a68b1b15e220649d889eb1b2236d455f88811a4115be005807900de10b4676856e9103) (ReplayFast.packedGroup 6 0xac44b94d0d8e8e207443d8d2900a5267640e909b13ae31349d9499b81ea34323a3c3c700a6361c3a391c6932f0c647e880f5072e3cac35b93a31fdd1d1e6c185bd100235dc190831f132e26743a3899a9b0f52ec0294d83a83228aa6bec03f00820dca6bbc5391aee2efc4158bf49aef3fec9f8868c878f0f1c43d8c6f00a50f1e3db879322620f1c41d4d47877e4a02681c4d90e4533e66ae882296ef4a8ca63861316d22de45bb92b90f0e35c4666909a9063114443584011bba19dc8a6883098cf340c5bb4c118a6e482c3284bef8a8e3b823dbcbef0f6d301e09c8dc28f6f1e5429887b724164c6a5f7c795271d014e7b6805297bb35844ae85d306160c247d045fd86ba50ac3a38c9880a7014c2fe8b5f968a310c5b44b458e8a319a550c4612149014e832805294d752b45b84a25a6b22dba50ed1af1665280630989ffa9562d724fed283109926664228811133127162d48bee9387032c07580bc93332ca46bb8afe92e71ea4a4e8c0692df170c29c8db727364adc9398ed4924b1afca1b47e3932e1d244ce45fd80b6014c18985fd10021f8c0f8889e8fcf01843f3489f8e4a1c9c2b2936c8fcf017c3d347e38b8a170c4cb874927751ee618981f124d11ede3ca8531256e4c6c6db92730a4e194c0a0931c8bfb0e84822454f86261014824834703f20354032438b862652c42038c11099e0e2c28f882b273e016228fc40719b232043ce879f0272437c60989fd04f211bc0cc80871aa10e2e267840706260e2c5188345273e320409c89fc899f1e4c9cf872480a7014c5a28749119e2afa1e3cbe704ee4a0493b83bf8c860f42029c05300b60f1c6748ae1077e30445bb8b5f25722c8c1f784cf16e60b0c4ee8d611b0213144888efd1a8e2be2267cb41099e11941ae86bd0fa2514429b88590eea30248a490f6838f1a4c34b88b51126256c25687610eb6071c76e44cf96823fdc602835c877f2d7c3098b230b52016c5bc83bf099e2ddc95c88111a7e275c6268c97198a0b1c61544cf8f564a0c3c9876d0ede14c413b8d82877f2de45af83bf16ee4ae450043bf96f2227c34a896f0c262a845328a250b52502c21a82ff06f627ac4f689ef13e235844888d9119e226f44ca889d086640a41ac85f7204e3f8407188a9077e083c1728889067612ac6fd43bf9542289445485f714ca2a4c17184e91c0a1b64444833b08f207021ddcfa51dca290c1818ee08677195423d848107ae1b5467c883a80a733a41e3805b0a3e0efc0298add0f6a2d9c58f8b6507de2a6452e8a1d07761eac6be87b90f6e29ac8d589dd13ae24446c8833b15ea0c642308f5121063abc4e1433b8b520bfc1bd843312860ccc45a87070e1227fa029c05b078e147c1df805306762f743d68b2486773df4595405380b60f1c28f83bf19d227140298d86830701ec00b81bd205e410c19d405380b61eac38887ad0306014c5718b41099e1af486244cf9682218442c8465184e514429b8dcc80a71edc3dc86590c261eac1f7837b1b8235846c88cf1099e024c04780531f361b82267c5a90c263e142198d8105fe0fbc32c837b12e603040128915116a2524267869110c2109c81482111f2e1e3486c8feb0995133e3098a43099e153c60d41838f5a016c3d5818315c62b4418c84611ea224920c1c6590c2616a46e08d61191236047d284c50306024c04787e31d55060e6e08cf11f0a1edc3dc81830bf617f434b8aab036e233c799418387de27640cf84af030626444cc8c7b113a1f9c2654dc193ba1f8c2654db581c617f24e2cce900b60f1c28f83bf138930ae40886950cb2184c2d48eed13ba275c4f08d6119e231344ca8fa51f0a0b9c67a84af1dd627624e2c7b90f6e1ed4a508ae907de27146b089111b0213146a386a2938b19641f78ab114ea28d4309899313ba12bc4e284cb17560bfc1bd878d0f1624545ec43bf98220efc8e5451f99d20f1c02d8c2b13ba27ac28f8b1f1b6a2ca432c889716562f746b38b2497bb37045ee86bd0fa2514429b88591b9b30243ba920b21ed37065a08ff7180a0d026dacb1f18222cac1b58b25077f1e4c6088fa30e46135426f83bf1b0744c49e5451f985627ac4ee83c70a3e2b7402d83bb1b062d9c6088b651afa2ed26c1c05b0776211c21a8efd15e9305e52782828a3f233c28f87491569147e02d83c7182e30444678c2b13ba33a428f8d030cb2132c3bb8c548a3f233c28f49c5970a2c041f7865909960c6416188230eee2dfc40089c5209614dc32493a3264d305e4678c2b13d6147ca058c168a3f1d2428f443188620b942404c5587de1c9439184c503b2360462a88269aef2e148e290fc985730ac467904e985733c467485a9078e35dc6158add15d2184c34a82e70bee037c27387491b6a2ad2615c7491b061d246748d7719e236446b085a90c2632244678acf14f21a542fb84ed09d630ac28f4db58756011c31c8df50432146444d84df010e16926bbcd770e9236b64678ab49aef016c1e38c111aee361e3a488cf159935de1e38ce91aee1d246c1c8cf158535f63bb877b16c22d047458829118535de1f789111ac236042628749119e3bf455b8d479b9a209a463c13907a90aee17f837b0576231a6a0c6bf08ca2172692c2ff12b933a66748b349a3f2af41c08aef26d60bfc7854ce98e92233c55e4c1b8b36197436c8da50995)) (q (ReplayFast.packedGroup 6 0x78456342358eee47a2106c6910b5228bc408842708de021c3f08e9f0caa49b413b820d0dde0d847db8f7d13ba278c17f8dfd133a0fbc6b089111b2222747ba8331006e17c46bd88c727aa1322106c7770edd00b67638233084e014c319854b1aae319c1068811005a34749d7865513d627a42aa8d9118f611bc68f8b7301120b5411a882107ae41bc810801d23e6141468081ef027201942d184df0a2108d693a90e10ef648a45148a69154a0aec592420d96f22cac5808ae9159e0fbc176820d13a100b62138811046a0b7416a91e90eea1ddc3cb8dc30a7249b409c8d0107ae3e84728869113ba275c4f188ed1222313444e9203108e00b48f98fb71efa0de40ec8e82846b20443db842708de08d404386ab027e2f8c3f0857b0eee1e5c9369463180e4ed490887ff0ed20f5c01681d71ca20de40ec89dd13ae278c4888c4d113a211c7db8f7d1d07209c7e282ed156d355e0298ec7078608ca2aac6ab0316155268ed3af13d231ec9b4877b06c134066ff906f063e0202570c0850112480c0f693248af71aac93b926d0af50f0e31980470756511c23780890785288e51791ed2506471c377c811108e27a463d8e5123f6316c1f794b2878f0bfc76642339a0202140448ec7078e014c11992a315f20f0c8e38a2f101e204469085a914421a443778d1c94432be48e3880f276627ac6c888c70f0e1d147d08b2307de2b82463cb2116d228845308a9d05762b7a377c27d10224f5c3778e35079a4c4c29c90790d1a1dd432a87770f564e62377d3d704fa1bbc9368e8f26e62f547fc46efa7ae41e46008081118e3a9c75743c38c66011c51183ab20b61bbc82f42339a02022476383c700a618cc437866d106e20cc6c1880d081244c43ec8d5705f6168c2b283c305be08cc00e85050a21340676383c700a617f49518af9200208d48e38a2f101e348440885a91a02347662393af13d6257417f94b29a030be468e91890d4e4f5c680831f1c6a09fc46381d69a0316843538811262607fc27990791d063b2432a926d0f5609dc15988470eee3402800d25300a517f643786f1101a17f27fccbc101012dce570932d16e53f566d08eba9a531f9c6944ebb976213540414d1d8d563a021e3c0530a9618cc68e8fd5078e02247fc8ebb00360c840a08dff149e0f54212806124da14f41e14ebba0420c7c13c83cd07aa231c09c8eba9ff3022413e8ff905b640048108cd78642335a800d0011c69408679984d501013fe613e87a306423fe2800c31f118e47c27fcc27d1d5e1dd479984bb01010f1e1e389228a9719b42a543c79dfa08d4319886f1faa3fe435393d7078e14dc603866f1e7649b21e3d021078e40ec26a84df0e424004041503b8e4e3ccc4ea909e878f1c8c39284d513aa0f1c1e65021a0421c9c39187e726fd408626a84df078e020c463872520034cdc3d348c793aa231c9bf4ff9984e26dc1ae8dbd205e32641a09051102210d417f8ff5841a3fbe3da8c2c9fab1aac09f8e8103561554936937326ca3aaa68ecefd00a618cc0238a23075621bc68e808520be1ba49eb80fd23b134768ad823703da391468e8258878709e41e1931f0ca139fe20283bd1d1e39fa68fcb351632347c56b4fd187ae3e86408884919fa39422bdc13f10724c849e4857b0edd17f635386ab0bf93e6e408909c9f2f0aa41e64f85855e08027b1d26d27253d362b7938b0c993d26042808905ae337c1ea83cd04a604e49bf456f907209e413793930101039e073856e9e7709dc6e187729dd721bc6c1454b90de152c41b4ee39d561c8c2ad80649dbb20449cc4c07a0f220e498e8c070c9d3b3e93688ec9d9314e483c926d1d1e4a02407d32f086a203a763d30100a53aee694872482f705ec23e4eab8e4e0abc3914555827e15549904e9f97c604fc41c91e70c9a48442bd87ff22560f4a57cd2a715f13a065f1813f27ae4c9c03f4be3810a021c5e245558de615549e446f190de19b46b58a2b2262158431b86f080a7014c2de838b0d7201e43108e810c1213e427a8f6310c62f8c0de846327ae2f043074c0588a221725f1c08717c61194602946a87173db41c54bdb9442298454e8bda9d0b159c3d3460f808600fc3074e71846e095a1bac46d06e9388e11082569c0b13547994dffa7ee0f4a6e6c0fb037937069a3932f109136de0ec82529b0f19645944d4b8a32145c2ae85a487170e2c6c38ced1fe932161ac8dc525c93096612807d1909343603d915a997b0a0c1e8438b80a618941c54c838ca64254326438b8716310e43d880487170e2c6c38b5e93fb1d14621499d86f60dfc55a499786f6352a4b7caf70ef22bea36fc6df197a38da3f1c9fd265e27f471b933c8717014c312838a878f0c8418f87e28717014c1e38d87071616f4400831f064225bc35b89970cf232046718e9e932f16f44008321063e3a7c1c584d9190204e43288c371e6525be2de8e9f0c0e1d1e25c8f3289b31c8c41d84d922611a8633c8be7190239921e3c0530b7a33ec1e392a3078e1d1c40e80530c421a844b793130b7a2f024b9c2ad040525be02986211a1a0f1c3a3881d298e16f44b784f50eee181c4cb89728d430c843504973945e1a444ce46a18b7a4f640a08c830d421aec4b980128d43050464185bd0c1220e43508e93128e393c0de4d7785a2095a694c2b1084925ce13e91e920de) (ReplayFast.packedGroup 6 0x80c7dd81ff063e01e4016824d105e4ce4042813f0fbe0f4c0e8873c905f0c7c0e581cd0e7a25bc1e6424d805a080c0ff8079158e18cc40586f1105e0e8c8f683d706f20c7c00c91bf049a25cc99c80850fbe279c39e902b084e08146b78d831042278c44e8c7d0f5e2b82126c31f043e1cf43ef82d11d4e25bc1268f48905f080c319801d00321bc401685f11a521c9439181ef26fe141c93681670de50b368b890be83ff01e410186f1005a30045638cfb128245c40218a2f097212f4337926d26fa194c06e808517620b3475582030de21e84016873d05a249b41378c0119f620bc1e682b3063207fc8d086ed87561bb2417c085105d0b36137808519f60b341118f330f4207fc159882fa07e200203cc02d04061bc403c8a2304fe0c7c4178bb108be113c09f83d307ae351c3d58d571bba39fc9c784049bbb00b45d8818b032a109c319880b06f237d46b78d839b062ba46ee8ade9b07360ca568ddd9022211c4f48c7b1c5d360e5908b7115ee2b144088d009adf2bfc5668ae716de2ca494382ff294d355e01686f114462ec40c592450c66412c39287230c7e072c37985070e7d351e13f831f0de2288c5d8813f07a6062c604873b0e7a44ac31f81cb0e4e18cc691c5070de5288e7408a22905f2f0403cc2030de200b460080791d9e348c5d893d7105e13943cb8539002e1f3c5054d23805a30045f190b500fd25060a0894110712d965b28b3a9a3f3a4c6a88d1d80c23a425b2cb650c262d2a680cfcd108d316e7dc868f050605bc83742039eda080a19fc5370f9a3022101c20318b600b419f8089010e11bc1158e1699e7162c2c38d6e98b7080c19f920b0d1a20049d38082928350cc4a0433f84060cfc62d4c7d96563cb45674c5b805a2ec422785fc9803170c2e284e497631bbc03e8bc70e7915566ff90d4867f080c0168555063e20045d8896f0e7a01f4227813f067d25be16e87de867f00b41018555063e37e44008bb12746109c102821f03a20f4c1eb8407226219dc029864f0a3a0cfc5958ae916022dcc567433f867e25bc57086ff0f5e205c6004ae195c22bea603c7af102e1de437f8c018eb64f1c6f64bb1863e442c94c827f10760f4c09c8bbe8aab1554346c5c52169155627285c3100228bc1e286790ca61a342aa4a2f8c96193409f86ef097a010a4bdc4fb2221227e27b8ac684073db41014555897a2b1a272c04100861cfa1dfc8711bb9080e01683bf09ca16f42aa889f27ae251c76a82031d0e2f047dc933122e2130c2ac868f203e4d7c141460f802e0054307489f805a13942aa85bd113e140c91c489f8cee23b46fc8941063e45c456345558b7a20e4400831f22e248e2272c2030112021c1df802d09f607542c284e50aaa4f5c44f801d1a46444244fd20b1daa2ec22aac4e5005a080c04480871c2e155c33c8be70aaa06d49b9889f0ca646846fa44e5840600b4044808703aa16143e68e17040a155c27d83bf107228bc325926b0106169c4bd8e4517460f5c88884e50aca300466c9490980329ac19f933315c21bfc40b8c0105fe431a600c9451d62246c4ce8f0a95c33004571433f95ee0cfc570496fa96a25bc17f8ae10ef23006592933d15922dce17689d095c32c848da8b6b133a205c6ca4a2f8112021c2e193830c950cfe56f82ff15ed080e10193d7077e00b419f8947105e2b1c27b926b266220044f386411efe1f7a417d3d71d023c9400b8807802a010c417433f84064f5c43d802d145e201c56384f724d64cc440089e70fbe4b147a6856f02720f3419f937e958f1cfc39d82db0fbd28be9eb802d1d0241e4417804314473abc3e78014905f45b47524203905e00b41018be711da4dcc6d4880124d6288627b91ea8f6f1ebc59b4203905e0efc01688390f361edc3ff85c32662279c3ef856f258a0f3420490530405279e39e822903a24cec04b48c79de61452417c02d118e2f9c9b9880111da49ac27b882f0e7e088c9be48ed8cee44c45f38679177e09dc6a348c7805a20e43cd87b70b864cc410f873d0fbe0b4411947e18d2a1f823dbc8010c9619343db926a8f371e6c3ff91a70f3214c441d93430c9d1e6e400908718021e6c41d489f872a3a52417cbe7097a190c39d8c0b0fbd1f86679940a8d1b2efc34647b7897a04fc377c73f19be1cea1dfc3bf0bfb21ec49145f1913e07c4998457b89ee13544f343bf805a0efc04380891c2e155c27d81d50b0a15ec2aa91111072137c75d91311c8915ee350821f2419155e2c585870e75155633b8be722624dcc6d490668a9740ec8968722877f00b42aa854b099e0efa2a5c2d517ce3aac9b984d524d6200216ac0530272320439182d510750efe6c187931f46152c41789d5077e1dca2aac6a10a96014c09f8139246a320457087231782491a2a5c7931cbe0f0e39182d589be44c2029c64f1aa2155c63e402d80a63f3c01642358b162f04329814128d908ce1d58e7481cf316c8fd407980c619ac476402d80a600b435280790b7a42fc27a90b51782010a016c05301ce014c7dd8ced00590836382875c805b014c11984271d8e00b41e1820d144621bc3368837106617f42049131077a156c101865123e6480a106c05304663b1c1e1802d084e3bac57c92a318ce28bc69088110b52288410682350dde3edc7be8bb505fe0fbc4ee89111b22257441388c70dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8a289cf4d0a25279680d8eab22451696232813f149d144e76486731ed6059428985e1171a05942db8a2f13ca4a843ea86532742347a289cec91ed616dc31785e91cfe18bc3398671224605942db89e50faa16942898465027e35043298c8310fe12f45379361226a06a408a829f0939144e5178bb9002a326c2894ec98b6e3dac32581652036491c61b92a10b0e3b227b5cf6b1e9b16dc3f8c62f21dd1d863f887609c3b4f4c70e87a51bce3d327b5c16516da358c3a58acb171a1f5c0b290371ac53ac63398833106e3ac415887a49e9b4f4c61e911c9e9312f474e454d8a9a151c36c4eeb89ee130a700ce0110753b268ee8b8c9d8f124c24c905e9d6313749334829905232da752ca7f1fd64362751c38906e13a7e3158f989d2f50c41cf8aca9d2732040328fb11075234618c8e0311a13a46231885c9d071dec8c24e81873e411273fc165171938be4198837252a38747e44c3b987620da3f8c7f10ebd389e3e58859232a0594891867328a2347443f8e1988b6025a6fec557186e1c8c3f38ee29bc7155c61b4ddd90c235745d84dc7810e35ba68ec7d721ca2f1642c845910fd25de4328e1890d332c463d897723fe2dba42ac6bd0d7e025a3c0c1a91bc50d965bd8b6d0f022e020b2c62d1a3a16dc0b287cb10021cec39e84f709f6074c02080b1016e17a42f3850b13f6465403e818b023d059642a8d1d193a371c6ee81650faa3574893836510c105966ee8d1d0b6e18b4402885510d232746e38bc509a6487c6418cbd1bfa04f400981650fae439403e8def0e8137f631685b7193a2f1490f84d3190632f461b85111fca20040e981890e7e37be285811e9bbb34742db862d100a21544348c9d1b8e1af435f8851012e2f142698ddd010220040e9873c9bbb18b42db8c9d178a487c0b288010dde02dc2859018978b18b42db85e50bd219c42d281150a3521563168d1d100a21a42db8bc1178a21545178d1f0faa449c8758dc9045d347e2db89410a231444269803d1a3d14462db85e50ce24a3c2d284f70a2121565e285b71a3a2f0431688050d7a1afc42a8851012e2e2c1908141270e46742f24d5795fe26746ab4abb95764c3c56a4cbda20e14f464180611ec92f1668e85b710021f2c5e08b41064232f450b8d47178936c683b8f329b07068423e4d778626492c20182a107a535be4308191190640b43294d5d8faa3daa6abcb29159a2dbc58a8e9715cd351e35e86bf002d132e1f784cb05fe0dec6ae4d1d8b6e2f7c68e4d1f8086352a68ec62d1b922d7a65ec6bd0fa245da64dc013002e00f20b2c1b502ca05a42f34c7d87de45bc9dc8cdd034206ec05082b698b7343466f8d7698334874235807d1afd305e3188ce697bf18b48774b479fd2132c569491986b224648b74ae198321e424d0c6bd1985263643586bf206925ee3e7903692671f34a2649259aa6389a44fc7770e4647b2418c7cf0ee9004601682031062021c35f8465027e350475191950022218c44f831f079e33b468f489f827e119435f8085010e24942f885c30626193468f8fb9197920c644f8203005a21ac22888311d46216c754801126ba402434886b90d7a454c00f88c3131a0054009803d134236f430986591ace27744f08d61132a35c436d80bf033a37ba44fc20312f61af4499802d13ce2b8400d83210282004c6ff846316823aa44318ced113d27165a393231389279e18f801523de1f5c4f34ae1840625ec35e802d15c22e2e3eb8e3d01012b8600b84e492f724cc101802d145e25ec0168203145e00642e281411072004c32987d50a6e14a45e68c5a945f118c872497b805a25ec101801514471f540ea497b840600b44b9c4e512e62ec4872801692e71f5427f873a92673f3c101489f9a3a3a4c9d4482f9b22265a378c08500fe0c842f846ed902236c442242039eda080a346c29f05050cfe594843515fd080e03c802d04060cfc18f88010c8e20bc0428199264e1f7c4f3433f805a0cfc34680790dda170c2de93311dd62f7a376c33f0d1a080c03c86ed027e066403f86f111da326a378c33f04061bb4016868d113e01fa376c02d10021a3403c84e50dda1bbc437866d097a35ac81f8650867f080c03c802d067e1ffc32386f1105e02140cc83d5264e07443ef873c905f005413c8bb107a91bc619f8c0100590cfe5e0833e8ddb1b348b886ee867f0cfc1018079005a1bb437886cd0dde2ec49ec91708de31bb419f802d19f601e409f8199105e139429c81df1d260f3c18c802d09ee00b437891ea905f065c0cc89328de31aec5c546ed867e080c03c802d158e1bb404286c9059a2ec466b91708ddb00b41018079246a04fc0cc84f724d617c660b83d4867f00b410180790d561bbc5d885f1067e1f3c13e877519ae14e402145f18d564d4c00984e4867f00b410180790d562ec43779235059a335c27b8042859b0b4c16b873c840701e401681ff8b1a164439d407984063eec03c4119a6e649b203cc33f059a0c7c00e8019005a080c03c81ff0112021c3788e170456072c0e8846f07aa391432081190be234a439241198c6613ec2d0880b1b3a0464379433f97820b32195c5a112f50b36101802d00f2482c67d8089010e385c2ab864b0ca6050472582cd065636a4117432b844a03f4376424d934a1c7c195895c83ff0cfc29b87cd28a2482c936864a80f3) (q (ReplayFast.packedGroup 6 0x1ae43488b4b16522c5457f8acd060e10a41bf863b09ce3bc44c08dd9112918ee0a1802d0d7e1af437745f9816e027c0a1802d0fa63dc40a1809f005a02dc116900910d62c644bd8abd16822c144318b3b07be1f4c57792bb060e136602e83919ab624f2116c143005a1afc35e8bb0813f02dc5a086b90286016c0a180b709b2324c22c84730d722e243e98b41056a1a445368aa916c62d2459c8b810cb20e441a7822d1e42139c31d89dd13c2358467889951ae217e436c86db013e05dc2cc89d88c7749c42a6c31125210e465a08b13102a050c59c86590d722d242d48a6d056a1a4457e854d12f226443c486d90db603942cc8a9b1c2a05441c8454d96821f4c35f86bd18f6231c93844d982861ae405b8b4109b2016a0f0cc8916162c5497490251b0212bc36c854d05c607843c6929c89b302dc35f86bd09b221fc5d8900889b302dc3e9897b059a2b2c3b7879314cd02de0a180b709b200b4435903089b302dc35c8691028613645ba805b0c7621565bd8b8110262ce45a48b63171246b43bd906d13ba277c67889b51de239243a284ed0b39191e24f84a5226a10341588167084518ee43384590802191c41b44d98d722d240a180b720661ae45c486bf0d7a1a4431d920709b22dec5b18b810ef6196440f89dd19e22152485c7d71a5e2e2a31dc143016e40cc35c8b8908b21afc35e86910c7613645bd8b6317021dec4098659103e27746b08cf11ae202fc4f38b8b0642050478e80bc90ab3bc427386ee89b3050c59c41e18cb2409425788b107e2229205dc65925ed02de35c84d9028600b405b801119da02ec0f08b6a817702ec3478691119e27ec3eb8f7112391a3e58688cf262902ee42a8b04816f050c01687d70d7e1af439d890b17621cf475482230452218c79992030a1614244008b8b09be02dc05d80b125a6047c0b4868e83c32c445928ae303c2233c56441e185da0c041ec81e10702289c8a38b7d084e218c75449fb940252da4f2cb0b0c262c1a2fcc5a90bf1247684b8ee712ee52dc214881b0b52247437f873d15be47dc10283d913a125de9998af6923b10a44ce8c0f0ffa139c6ec8c6d0e81242e0a1890b0059215658c87d715ae0f6439e8205045a088c57792bb16e62af226cc6b90286136448e885500b5247626c890b8fae1afc35e88c78e7a08a4377920309ee464a42ac463062618ec40044d982861ae45c4869110aa28b45368b7b16c62b945a48b2716ea2ce42d487050e8a13643bd865924b6204c83a8c1b155e2774182830319e2290c77044d996ea1d245658b8d0d72050c02d84630c762e0432380470d72050c02d8bc10d7a231c26a84d91202320428a81391e921942463c6b90286016c74e89bf028241ac96988c690ab1f5c42a8ae516262c9c1ec873d040a08b41118afd159610a45b9485588c61afc35e89e717160b3466b464797ce18f4605463b8ffe191c5fb92028be702140448bb1232917862518111093d16c65898e97164d144e1129126890b3b24329424b88ca21820b2c04704a5050e24286a918ba189c0a180af1f8d050e12584850d52317477d89770b6e19a45de90790286059428991f9232a12140b28efb1719144e03d8015008624745c64143810a1f4c2898142890b059424284e10bc2092c2d8848509c205945c686bd0d7e004c3e985b7100227ec05885e70a121cea2d8c165090a13842d885e1971a092c2db8e27232a2ef48fc8bb08b63059424284e10496134c5c687cb10aa34bc50b4485a036448c755901b049612140b28e271719161e5e28860828702145a08142890b092c35e86bf090a406c31d85870b62351c03d80150026010c48e8e7e8b63092c3e989fa8b0f448c33a94531b863c343e98d648a27018402f8a0b0f5214e49594485849605945a08d62887b34bc04b4287a3363ac2125c5b7049619a435486270c960a1c61b85a10b0e1bcc28c810f1f8d0a1e2f9824b82ca0a1c2708f6b0a26092c5c685b7172a059427084dd087a347490f84d30b6e16c433a85e112163bcc32192a1186e347c76488611aba449c90d8519090a0924117490b8b6e194c485813d14c601fa485c5b70ca63f949428de7003235748939255045d16c66f1864a89130c5c1a3443da43e16dc339864d0c96495c70e42879726092e2898f6b02ca16dc21e84e109a62db448587450e962e3468e824b22a202543ea8cb7197a493c8c18376849705947b5843d09c22db457284c516f61de437f8513121647d44ee89a5171a37445a48d1d0e962b2c38f81e303b2275c49589df137a1e845c08b130602206c5b184dd09a616dc57e895d0b6216bc21d81290c9a194c9d58ec91906178477992a11a3e14643a08cc31aba2184143824b0911242e21e86730a26487c855443d93ca05945c6816516da2dec80d86730a2647d43a58acb13be26d437f920723da3dac2db872d1a3a10f48a880950f561f543ad8cb70a3a11a4883885d201621fa21ec1651ed637445a48b6d15ca2dec80d86730a2647d43a589d71256277c4de86ff16262e045b191ed22460a242db8afd27ea16c42d7843b0252194c7648ef31e0510ee5898ae516f62aa45368a2d246646f48c28427087610f4133886111121eac48588b505de16643f74ec98b0e12f46414d1f803a14f4a3f858723b934161798362993751ac0c8886094df0e94682456f8ade) (ReplayFast.packedGroup 6 0x16c0038262850b0a145c6426395ca101c1898b750e922e341428aca800f31442b5814300b62dd45938b4916722d8c5548a6d145a2e2404e809f0e922e345658235008e109c13189811bb210cc00342638e8a16a4628931105fe32c44638007123e24846c88995127e3f84131821304221ccc6da8f2284c732c47f089ab137a16a4382894518a21eb439b84eb05120b94164833b0eae44941318fa517de35ea144c5a918a24c444d88cb10f5a1c145d582e317b23d4c3be8fa51af61b843f78aab0b3a11e43af81bb0661001e2d48c5126220bfc6589029180608141098211000e3c8c14483eb05ee36dc198424b8fba092c65b42b389da152a142c1f7236108d6430858b047a19545f38d7b26e6131411a423d9072193c7ea816582723202011c09f0046219c42e8cc3285d008e0118165013e0274159823d050a0be45118cb685f33d44234918b05f10d2e1ec8301103610ac1328f1f1ae50be670289be85670acc5b641e78622079a159c09d0e962b2c112851322f632da142cb9d198e163c21d8bb8847b008c7a88165013e02745ca85c3047a482c03f85a4847b0c4411581f103ae426414241e781e23a8a0e3c22522f5055e01d80371ffa2952011c09f013a05946ae81570b4a2c9c57e802324260dfc57281c71595008e5bd81651626206c5938afd08520c1c0a18b3916c62aa4536809f013a35740ab85a5171208f419294b1038e0be456582ed0046079c4dd89b913823644496889d1b660d6423d8481040a037c1eb819d0e7a214c0cd812902660ee4640825b10762f9c0fc82b283cf2c4c0f3873f09ee464c3ff8c0103e2075c392879f0509079e56582ed15fa10a4102822f03a6072c361891b1b22314449f847b06760f5c1a580bf01aa15e42ed402385da10a404f809d0b4a05cc38887ab0f661ec439e88b5040a08bc45088e90d8606dc48f8d91113224fc23d83db03ce008a11ecb13164e10a41838ae508760f6456582ed13a208f48a346b99162220c071900e8d274c2456845a5802600544b9457999023e320e3c6a1191a071c029443b8d42014c0998c811c023a4a0e3c1331901055e0a18165013e35743968b89013a28b45368aa916c632dc59c8b4916f62c9c57e8b6d162605cc2d483070dfe1de4214881b0ffa257c4ae8dd918ae25844d98ec302ae0de4909837f15ca2b2c16e80470f56465c8ad875d0eb6081413282670a3a0d7c60080e303be12c432a8ef1038e35ea0abc3070b52206c4ae89b312be258462b87fd113a376421483590876038c3ae875b04ca099c25881570a971a4c778443b860e10a42d482c50af2055a16ecdc71bc230020b2c09f013a05941a790eb08c20c643ea8183027e462c2f842d590a607520b2c16508ca027416e816508ca02740ea4165813e21843ea843b02ca0b549b98be682cb10ec2e187ff013e218404e82dd027e1bc42d283d505ee07340e881650a1f299c565443b813e21843ea894108762f0467d86b909ca13542a5443b813e21843ea8143013a0b7409f865319063b2442a91ea85bb1f5465b422d8c4a182204ec143013a00b404f801104590b465948aed060e41d458d422d810a1f5c44a90e4813b0214044809f028608b45b18b49167216f438b8b8105ba1164872885d10c22dd43e98cdf05ae2dec409906d0ef6277c4da8e490a3a02744688d2b1fc902762de845910c21f4c5bd877b102643945ba8143167241b44ef89b51c92147432981290f5608344eb892b137a27741688089010a337c57e87491596161c58991091fca441c1838261013a18247b7850f087637ac5c645878b7a201c044894101020c7c8738b8c85bb1c5c04f891305ba161a489c87f10b91c5e1168b490e2e1f4c71889130f2647a2489c09f0e2e17cc5c647178e2e027c1168b490b7a02244038cbd1f1d215602386bc900f13d47ce422d856a050c2f78807045a2dd402d8b410d2d0c2e5c08b7b10261c142d48659155229b45168b6d06ca444c83a89dd06160c246788bdd118e22d45558da28d2f2e045bd881316722d8c5548a6d0bde21548d6906d0ef61a4c34b89df112626d44ad84ad1c91242e0fa8064918f1a5c49a489588b2119c6ee4807828617bc116871700b5055e644815717551c5e1168089013e2d045ba8b8d0e921ae456546bd9de6463a35cc6a105a918ee7238aca82af055c9ea8c1d17b20f6c23d45f987b62f62116c09f01db439404280891761027e0a186bd0d7e027c6a38013002a010c07686ef005903b604f8d62816f004c403409f8d72050c05b8b410fa6027c016822d201221ac431897b0bf218ec07689e516ca242c16685c50ede375c3bb8fe913c622740f0861316362bc404d8abe83c3078458f463b828600b43e98f7081db17e405b809f028600b44bd822d2012218c4358b41056a1afc35e86b90d2218ec0768717163650845788abf07be42ba38bc63b02861a4435c86bd0d7e0ad405b8b41013e00b4116900910d6218c2fc80ed102a16a444a8b1f15da196418386ef09ce3bc44bc8717096a2c8244ac143005a25ec3e981e10cb223ec4ee89e11ac233c44ca8d810db213142ca891322210e4601b89d883c32bd4561830708520e4404d40ed961629245428b03160e4ba437784e71de225e46788c5118f6264c07681e08c7717e405b809f028600b44bd822d2012218c43587d31682))) (q (ReplayFast.packedGroup 6 0x41341028be4898f2cec5828aef157a0f7c04d8feb104912de10f81ed227e1c940eb8565054a1e9a257c09f000e050c016809d05aa115c21585c50b860f846fe88610e7a479ca478fb91d0a1c9222bc1d517721bba215c143000e00b41f082d51bfa027c32586531f723a1409987bf00c90b760a18011005a26844358d5c85ab050c003802d013e3bbc0038923000e0b540a1802d05ba214c2158c0123160f84003814308ae233c26389fe88af001c6768143000e00441f091ed0856169c22b82d5131a12dc903909719d6233c1bc8869296e289498b893d1be60f7ca5989dd13ae3dd45d48911125627fc523842920ea026c7528c7d0dfe2b12215c2dd10a60f8400382d502860044016809f1daa3c6c21584ae898f233c50e8659144910ae043842b197a432c64144af800e027c0a183e11e363b5416a898d010e0044016842b190604a48f684af096f12dc58c44afa3da233c5129317230a25da215c4f722210b760038143005a0b544c6808707c2004404f886108560b7421384690322169c3ff85c30b8a1cf4102948f095e19549748d5123fa01647738a2512ee50a452984ac895f47b422b84af096f481c58f8b2516062c8437f82d0895f33b4434891b127a11e434984ad933a1b0a23ccaeb20522b4a22bd20716762cdc5828aef16660c1c37f907088a3267448d86c28857021c0a18d6f00590b5616a842b000e050c016809f19862ec216ac42b000e050c016809d05a910ae0038143005a027404f80b710c10f861918007813e001c2de8f9d000e13e404f809d000e16f40c1825181e63e3a0f1c39f04a106162de81950322121462541838026183a011c6531d9203cc63240078286001c011805b0f960f840038023013e050c02d9195084e1f2c5898b4916722d8c5c4809d196e0d4c215819503162bf4593830703062e046ad8659123623ec39e89dd040a35846d98d7106f20dfc05f863a830710ac1a99195196e06440c59155084e1f2c58981431672060c28e853103c611440c28ae488a349bc61e89db28e22efc06a8170830b2bf41838b27169216a490983d9122a115c52b818483c724a45b6418587b232c4198833318a22aa45368a2d1d8627e4565845103c607742648655114a06144418ebf043e338425b4457860e246c643445198a232c444085d2887729fc9e29040885746543e58e1887d74a4c8e643e18a6e51441dbc77511c21cf21a9d1950f9611a404b4183a3ce276c3294023800e027404f8143004620a43e885371812482c90786531f7204e45fd80648047008c65b84650305008e3e8802310b1060e476879a804714dc604920b241e421c41582770ee1001e0a18b89013a027c003802308e62d8c59c818300b62c4c39691ad098a0edc8a887d5196e0d4c648838f063645d404a82250e963ccc5b643b7970219645a48b7b20da27744f0899513ae24ac678877b102616a45368a2d15fa0c1c46390750dfe2db40d18ae506171c8c6fe87271d563a140f88c010c95068e6b085a92622068a0c1c0070286060c5ba8b8116f62d2459c8b63235a1a5c836807513be26d43a2830a8307001c04f802308a22e045bd88131692050c59c8b63013a218442e91ad0faa1dec2628cb7030604fc57e8bbb15ca0bfc83a86ff076e2db21edce7506c6072c11b435388ae079a0d1cd611f4a4fb47b7870d0592220c2cd88db0345060e1a78353030502de3ea8017016d0ede02987231d563a121a9c457063204fc11e85f10456380a17cc8a9114a222435c80e306a50b264418889114a235c13083e1056704b41db424b810e288a011c007013e050c011805b0566092c57e42b382862e240118b39000e2d8c5a482c912f22dd41598b7b1702196417c871120da27744ef8d61136a0c2c6bd42858e4e0a1467d430b90261dec4cf42f996f61c145c088130b5219645368a2d16da0c2c88987c113ba277c6b08bdd136a35ec4ac84ad1795008e04f809d02862e240038b6316922c9c5c08b7b10262ce432c8913084e0be4192802316260f7c47d89dd13ae35844958d7107b611a465b87d522a10f6e5368a2d15fa0c1c1d983b11ede052c05082671df10be604f80071226109c396814317122d245b18b2716722e0432c809d05922644257893d12362dec40985a9155229b45168ae51a7e27744eb8d61122224ac9888fa500462c4c17b8469277232dc132826704c215ac79142f786022c9c57e921327ea36cc21486ff0e1a08ea164cb8116f6204c0a18b390cb2314463d8d7b103e13143bb872306c90a265ca8727050b07c4905426386223a02125c461122508f609f8465079d008e003887f013e330c04e8d410b49001e01192ff0046027404f8143000e2dd402d90eb0496162c3a48b8d047a2b2a11ac2a10505001e011814300b62bf4593809d013e092c003837924260dfc5728acb0626101c90a80cb068a07cc0f58be72709001e04f809d0046050c02d824b16922dd457e8b7b1712001c48d893d12f21d24565823515ca0c4c2038284846b2dec5ba874915962d8c0a18b390b52231c04f809d049615ac5938aa914da28b417f823512ea358448b8ebd171a098c213902918063f8410982e317563d4c5ec877d098e148c45e426390c2162c11ec6a1047908d62d488c70ad6027c9888b8d046a109c8148997042608440718f2305d60fac23d40078286) (q (ReplayFast.packedGroup 6 0x3c544ae9071137226cc4ee86630cc2083472d907d080624dc1f8920b0fde22940db88fd182901661258053813a001c3548cb700a601640c286ae80b3027465b80531a822c4c02c8afd060e0464903814316722d242d48b7b027a2dd4382895d13ba2e0442f92de827b050c59c8b490b52027465b805300b235045898afd060e04649038b8116f6001c354872d10ba476c59383df0ef620844ee89d713c624446c8895d113a1bfc17b805d16da2b945658e8117221ffc9274053813a32dc5bd80070d5221b44328b2717021dec029822d030a04a464d818f027a04fc6258b1322e2461470f8afc80a72dec00388651702204c3bd814310da2c9c59c809d0d522d242d48053162641f44ee81c716ea1f743829484838f001c4368b2710ca2e045bd877b0286014c589907d13be26f44ee89d707be2ce45a485a91026027465b8173155229b451686a908ae46343d581c715960bb43f781e7060224449fa8f6f0e1a0c2a0f3c46903ce2b92185cf091d7a0c2c199834b0b2e03045d744578e5a001c4368b2710ca2e045bd877b028641f44f1889d13ae27746c8891116722d242d4881315fa0bdc183809b15ca2574565839f0dfe08f612e8b6c80a7050c59c8b490b52014c04e8cb708ca001c354943e80a7001c4328b81013a32dc5bd823d13be26d44ee86a908ca04fc40988610f56014c5b686ff1c52257412d82fd07a9114642c842b8b0a162c04380070d524734a2786f684e309c435744039026001c354939087c3118442e409f89f2027a185c30127ea0ccc06088be8607021c00386a91aba2e541888f51241607c467983ea85bb1e2c7a2424b813a092a16dc1a509010b465b5874b159108f609f80070d52396c6b383d70caa08f43ff864c84e3187c93c41d1800e1aa442e866d1e86162c8e683bd1ad5046600386a910ba19b40c891e7181a4f22029c0070d5221940298dfd0232194a04ec0070d52027416d82d105aa050c13881d11d422ce45bd8b4916ea002c57e8b130b521c1457283071286275c3bd87491cb641f456583d7164e0bc41cc8459093d0b6e233885c85ab4984357427183a209c45c042d18fae2162138c0070d523d0c3eb8cb283a3027400386a91d21027604280070d5221b4432809d0b7a2dec5c08b2710261dec116812903a22c4c83e918513be2bf44da846728f6439416d8b751a56392428e8fe4845b16f400386a90c9a1214375860683a3001c04e86a908c628bc7188b750e92161c56540ed8606079419c409f8b7a001c354937a813b050c04e809f01da07440f0c00b15c9074600386a928f60b6c233854c81db027c233809d06324aa47b9409f813a050c003886510da2ce45bd8b4915fa2dd45c08b270b52204c382877b013e2c4c1838e0d20f9027e04e8b7516f6001c3d6886517021dec382881310da2c9c57e814316721aa423193d701da068c04f910513ba277c7b489b50e920bfc3ad8acb15ca147420284030cd63d8c325808103d64b120d1cb750e0a204c17e83131ed22b944ee925a81db118c00386a910c1027e00386a91ace396c32a83d70add027600386a901d902660d4942680b31afc6cb40078286027c04e8007005a00440d191950f962164435873b01320d4c81180590b7a08b204cc14309f600b202cc143000e00b40d187cb00b21cf404f885910d60f84008809d05aa08bc0e881cb0ede1c9c3bb84c501322c6458d8b1f16522c0c6c08ccd04e102660038ced000e01640a1802d03461f2c39d8011013e465439e809d05aa08bc0e587270a12202c1bc84c503a21dbc6e18777216220048a5863f0b4e2164435846b0316376c102842707c210740b880bf05ba0b441858b2d25d249640f088150132273c56b430b8bb22c1440a84c685bb109c57f8acd15ce0bb471289d085ab233c00342d192da35845e789dd1fd211e202cc143000e004404e809f005a068c8ca87cb10b221ac1f0823b08d6376c8aa84270e7a081416891e70c9a507c29887ff043e07440e5876f0eee1ea415880590022425c16e8d5705aa4ba49a88d5b08a10b765948b0315da2aec59042d59aae33ac1bc82d513ba2d1a16ac9111b2211e42568a4685a33ee44a388e10edd08ee8ca835308d214dc74394391265068e04f8007028600b41f0801105aa37f40d185bd1002192c329842b292d068e0038efd0286001c01682d500220f84903809f013a0b7422b898d08561ffc60084b7034619549918053025208ec58c8d87163d08ee97485131d064d420d1c143000e00b41f0809f05aa027416e845708561ffc60084b70b4e263400881a30eee227c39284c503b207c411d8b1916362c7c5948b250c262aba11dd2070a2649d497b90e126b627720d1c09f000e050c016809d05aa0b7422b842b0b4e26340b9801107c2481c11d8b19163629345068b1f16522c945818aed05a2184c1388307155e12d44ee89d7098a2644495830b03462b5211dc143000e00b41f0809f05aa027416e845708561ffc60084b7095e1eac0db81730e220044903872d098e144c40f89dd13be278c6b089111b2226f444e852319da425c1ef823b15e22bd45228a0515f62adc568838105da3ca41a5891505c61fba11dc429133a026c55a823b2051148e5858b0715d636042628727061607644b48ad28a272c5457f8acd060e10a4676837f05da2b9c1ec89d1228e) (ReplayFast.packedGroup 6 0x16a4778895d061212c202ec5b716da2dec0038b83102e1ebc3488d7913d226c4543851d0ce6077c287805d0d6e34b430a8c3924fe34c444380ad0a2101762db8b7b000e2e0c40b87af13622a1c28e867303be1b2436693550b1a1d0410f867324ce134c82b808280b321cc3368bd680a71a44003805300b22dec5c18b8116ea1f8c4f589e913e224b444e87491596017435286a71df618d4023905b0dce2d0ca5881e080bb24440038b83102e2c9c9a48afd14da28b443e8b6323362d0c7d994b116722c4c1eb909715ca25fc1d892131ece0ccc1988553014204b40dd8f6f1db501665c680539702014c3968691000e016404e9209145a29b459c8b7b17062bf49a48b2716262a7c18389eb13d227c44888d91125a227402e887d0dd21b9436886a50d4e1aac5a48cb70b520ad404f835901c6039418387af185a3dbc037870d111e222c47988df042e04f6176811b82a60b6a08cc6b709fa2b1a07dc39f04b9027e5938afd06f20dfc82f80471595017657e8307164e001c9a487111f6652c41eb8ae5076201749098331051a40a204ec05300b21a4400383ad168621f437186a50d4e1aac28f8a2d14da2aa459c8b7b17062bf49a48b27169232dc5728d79102e1ebc2d482b524260bfc4f589e913e225746168f6f122236444d8889d0e1a3f8475e89970866038c4478885111224145d588a9140e1df4290876080b3001c2db919b0ce621f43729179234a138c8ce81391d25014e5c080530d22001c02c86a50d4e1aac5b68a670a1e027459c8b7b17062bf45a48cb70dfe1de46bc88170f5e16a411189e9128a26c417f875d15ca096c1cf80471afe414a02cc691000e01645338b6d013b48243968a2d14da2ce45bd8b8315fa4d2458986ff0ef22a7c3d7830700de27ac4f485a70b5236444d88b490eba09941338faf11de085c1af80df1f510166003887d0e5a1a445158059106e0f5c2038b7b16da299c37f8a2d14da2ce45c18afd164e2b949528d79102e0bfc4f589e913e236547f389111ede22740e082b91a990166003863d17ce3a3c15283d31da60f44935846f21d21b22029c0531702001c8d280590dca21f202cc6731c5d014e0298b810cd2016461d862b0f21016635586a70cd216dc00391790dca37a48ce8fc720d6134c26e926b22621f6c41d82a5055e0f3499c927a80a72e04003887d050d001e0038fcf000e1aa40a1805300b2021c04487d10a6e046c430885910da068c235809d001604f4572409d80a6016408d8b13000e1f447a18b810d52022442c886d164e06144f1889d10c2021c23584270476331ca288acb24da35cc1818ae480b3016400386a900a634d40c1814306ce216442e87d3196e119423481c700162e04572823d25850166003886503a2050c02986a900b2463404e809f01f632dc0058ae5171a491408c405983c632dc0c580f300b1062e003886503a22e0443681e725861aa40f18cb716262bf41838b270852050c029800b15ca08f44308d5b22aa376c0c5891b0b62092c326941f0ffe07ac1a290b902d6512a125c6eb008e512211ecb8d248a32320f3c00710ca0744589886d164e2e0457e8053060e10a43e58d5b127a026c565891b03c61aa48ca8ddb22aa32dc39e8205043e40a46008a1715ca0c5c4e141e3800e21940e88b1315fa0c1c4368b2708522e040a180530d5202143e988611ab601f4167891b127a026c56581e703c6016406f8d5506f2011c60c41e380162b940f1822d83ee2e320f3c00700a61aa42f941d180a62d044144183800e1aa42de86af05aa060c0ca8ff0838f001c3368f431842479a0d1c0070d5216f46574185a0fa1ddc74541758b4238fa09ecb8d0236001c35487d11fee45549288537010e2e54745945105121714390926d07d5046e29b87d1000e1aa4604920b1d9e194c9ef940e81f7001c354809f0b7a016407d818282332e542e185c528aa1c9204fc7d328f502768ca846706a501667f8800680a7014c02c8087000e09c45bd805300b202745c0877b1026050c4d08b750ad62ce45548a2d000e1aa45a485a9013e34641f08b2710b22c4c005811920fa10ac57282fd13ba277c32a926d1ac226d43a48e4915961d141c381f30b3a363c1a4409f95fa050c59c8b490b52014c02c89a116f602745c0877b10262dd438280070d52027c589830720e21954228409f80b2001c354809f180a2c9a04fc05300b226845ba8175145a2aa40a18b3916f6014c02c809d170226845a48b7502320bfc57281a30ef6204c00386a9013e277c4da8b8d1c9207dc28e85a12362101433593fd241e046c37b409f8286014c02c809d16f62ce45c089a1034604f204ec9a1000e1aa40e88cb280b3016404f805280b301645ba8175030a2bf40a1805916ea02740058ae50e8a0e1c11e409d945a2aa40a18b3916f6014c003886d164e21945c08b4900b22dd408c88130ef61eb40c28afd013a277c4da820d04b60bf4354846127ae1d145b68ebb043a51a204ec00710ca2e045bd877b10da2c9c0298087013a496c6b3907d15ca19545898387230e2a849c2418580b22dd40ba8a2d1552050c59c8b7b00a6001c4368b2710ca2e045a4805916ea046417f8ae5060e2c4c17e874516da07dc8d8840509be0a1209ec087013a359c72d865507ae461c9f2938482331eb438285a910261dec2b580070da2)))) (q (q (ReplayFast.packedGroup 6 0x241c0bb804702be03fc1d2828512de071c28a84c509be01940208257090e0414619844f116636f4461801f136e19646c086952115010603d80b90081071e0bb83a5008e1ce45e38257089e0bcc0824177998e2e7422a8bc6820b03fc406804702be0e941428471035206540cc8191023a02fc03f80c900ca044c26f87231dc6370c2b3864f1d6a04144f48a9f170503fe02383a5050a02d4247849104ae0d8c03d9447032a116c31c86350c5e047443b80ff0402044c05c948f02bf13dc26a8514822701946408e2a81ff017c075c0dd016636e205cc3a5019205da05ac0eb0c5e18e40fe821b038e019431180b503a2011c1d282850c6a02e418b80cb02ee004c11d8e4709f608f435e84c50aca03fc12b811307f623840af87712359057e02381d10436071c03283a5050a02e40658177002608f426280eb0c6a18e40fe862f0c461f348d64113874a02e4065848881ff12541a340b98436071c03281d1074a011c8cb80eb0c7203fc05c84f7137d03fe26889be8173086c0e3806503a20e940239197050a03ac31c80b5137e02e40af80eb022602fc10d81c700ca011c0e885150ac21654317863517221af40fe83a5050a18e405c8eeb046e170c39d873f0f5603fc1a18247093a129c22d887681ff03ac308862f03fa18d40e381d1074a011c8cb862306c622ec1a282e105020f5c8f687ef137626e46b08c7b01fe078c59d41fd8436071c03281d1074a011c8cb8285045a08cc06581fd09ee134428a42378ffe130a119c411016a0e940238d151c8e510418b81a9017207f2116c4110abe158441d40b989a2005c27980b8843702d41d280d5035a391a0e8c3a5008e08cc0e841e1862241120e8c1d101d5060e1d283da81d702d40238d1703c2352c05a8a6f008e0e9409180cb1a2e060c06c80eb045a07840d4821b046e010c27b84bf097a092c80b8017001e0bc4273819d017e416c21082571c8216540f98343067a01f466f82d300ca0f2c2b08771171a311c9038c731d6a3484a638af9254616a45bb8613138a1b7c9638b168497192c783905a846f183427a936683c308b405a8d0b046e060c02384fb0a32167c0f04237811202d453781a9074a011c11b8cd3101a3b1c24d913d1ce108de02383a5171a08ce1318e40845b011c2c180b514de06a402383a50246032c68b818b04364f4402383a5016a29bc0d4821b1a2e062c1168232843707ac10d80148467011c1d280b50246032c06c804118460d547208d9c845b062c2df860a83171b1c00386cc81d7062c05a8047074a048c06580eb03fa29bc0d484f3002e0bc427b822d00fa37ac1198b8c845b02d45378047074a048c06580eb03fa06a4279801705e213dc20885e110e208b402383a5016a048c06580eb03fa29bc0d484f3002e0bc41b1418b808e0e9405a81230196060c07581fd0316078603281c783e634120c5c4d10a2d060e1d280d502f306b473e410598a22cbc07fc0fd0346175207ec5a9167d03ae0f58315082246c205ac0fd016a0e9402380eb01e2390407f40fd81d602d41d2804701fa071c07fcc4f171903f607580b5074a011c06c80cb01aa03fc0bc92bd020a145c27984f5037a03f41788e2282f300740f58a311a1e00540bc84f91b39041695e84d1081a0194179818a81d702d41d28047050a03ac0de84fb030614640658585198e330407e40eb874a011c8cb80b501d606540d4807f1cfa13dc06a85190a2e1574206943b00c902d61d280470c7207848cb80b5010e0974138840c816b011c1d281e1050a08dc08281090c4618d431c81bd09f602d4206828704960d32143c40d1a6e03f418b8d1510ee129a05ac1e1008e02d411e428584463442138c0eb00fe13dc8cc85c316ad097608281e1074a011c8cb8109069a06140de80eb032a01fc24e84f70497091c39f423d89f602e62cf8514816b04140f0823b074a011c8cb862f0c7213442b1803f017202d420f865116ad08ee7e084df172108de31c81e7800e2d5a0f1cc41255d078602383a5020a071c0e8c6391719071e6e78e40834731045ac418b830a095c24e836d046d0616044808505e2095c03e849c83070e940238e7d0a32145c0d6855d081a46440324179807e03f40f5821d04a905de075815f8352391a0a1c01116b504661f784351dda0a5c7e589e281f7364414b40ad83a61ffc70b873d0f9e1d940ef8014813f370c39481f903e20a042ac806480b351648b040538d22001c029805916f62e0c5c087af1af227344f589a9015a027c5c486bb0d6e32dc04e8b750e0a1d2408c8aca813f2ce40038b830d222dec6bc89eb19e2273457e80fb000e2e0c3488b7b1af227ac4d489cd0f5e205c17f809f16ea1c143a48f6915961aec35b8cb702330bc43118047074a352c12b84e7040a1cda07dcae508ee1a44003809d0d922d249aa8ef109ce1d041cd80fb146208ba04fc00717061a445bd8d7913d633c44e6809d0d92027c5a440ad970227343178673000e1e4444391a5233a46dc0af8c80813f4d54721409d800e046202ec17902ee0d6202cc0530d22001c5bd8b8315fa2e045b688171af21bfc4f5805d0d4a19b443980591692335459c85a91a4a2b9202ecb7b000e2e0c3d78b6d102e1a446bc89e913622a1c4f586ff15fa2e34396805d16723f9c04e86bb0d6e34b4377409d967233c45168b491712) (q (ReplayFast.packedGroup 6 0x3de58b830115d100fe07b803e8d8745145aa46bf95a22bdc4fb8ab686830d0441946218c4213f45f4859106c51af63108c6f09fa21ec428860d01e6454a35cc00715811ad626d87288987159c74784c28d6718d437946af86321274357829f07991abe18c914f06dd1aa60d986350df51a861cf93c08d2f004456d4693914e0daa01ec03d13951a0e85d85571fb919ee18a863d862e01fa307c60f082e1064640863c8c1f2194307463b81aa18ea31ec0e10ea518ee1c48346813f010c3c99039186600340b7809e8c1f20d441b879f01c1033e067807e8c0b1e7c63c45f38d6617ca2fcc5c717810bd62c8818a83a307441a242cf8942129c16782f48ac7158c008853b0b16233c4ea876e8ac71dcc46789d4807b1e644198c0d0ac600f2260c01d09820a022f9c6b5002d0c86190807e8bc30e4c8b945db8cea4b6a2e9cfdd0b161dba2e0cb7120ee0c948cf85b08b6709fc39185851fba412a2d8cbc110023ccc19084db00fd169600e8019291e1c922c7c0191ada40ac2c787de8b3715ac400459790de20ca2c6c6fd0e06085a138c08704e1161e18983d28b0b1dbc2c587728af31f34746456f8ede1dd42ad853a878f0f1c67a456b8b8216fc03f455d88ba3f6a236c087011211b2237c3d3079a064423745598b8e20022a9c011165d130e1e793ad02c60192068c6290986179c2d980d100fd153620083cc8a9741e441c807e81cf0fbc073423b9c9608ea291c5c318c1148613f93f88a3f456c0428c5a8a2716ec2dc8b9b00fd14469ba8b80845308a4753873c89cb140430386ad06c7182c1b18606898744048ac44bfa2ca1db4792852b002d12de0ff86ee8913156c8768488895f113c1e644ad8f9a1f3c00b449b889e005a24ac73d1c2e1f7a248c5c5091f170c03f40818ece1cf203fc07f0101020e4f58c488103020c040801689131d9439d44878266194223cd135089e128a23bc1b30c6a29ba235c87318b212820eac7cd03a911a65a68007167d119e5c086ed17051196436903088c70a7c17a446187123caa22dccc109fa1eac39f82051859115e0e5822e88a30364215c62b08410a4e1cf804703ee3a0451882930e4e0c5c26a84e48743011c6f880f51b1a063444d4395a2463d721bbc0370072428452242c7908a0b1c42440ff81fe3204341840b106d0dd63c9835d90661c8c1a0c563121d09c6044846e84bf19cc101407b8626101c1d1903d068a0d1c00880d5019601ec150806504be20d42b3883684bf0c4c20383a3068e032c1a2903d0022035403d81cd06ee0a84032886f10e2218c12f835d06ea3ad41ca808505062efc297876d0f5609c40f1884c84e3101c1d1903d10de09c44f58d610626101c1d1834701aa40f400880cb00f60d140e682a110e2218c12f8395010a0a0c5df8cd90caa21bc1ba80bf06810e5618981451bfe11bc64f43778106020403f801286eb0c4c1d18347019640f4008862506ea020c03f86cb26cd0dd618985bf100101ee189840700f50d7643183a3080e40f40a1425f8746101c1898345068e032c06a825f0a9e07c46408d031af90d065978f81167d097e20383a3207a00440decb510e96233c560407ba272414a021c313080e20d441b8c3319021e7c0b1926303e2492201ec79304bd00ce2038bd080432a6c36d4017996e004e0de8021184e309400a8013002e010c0198c9922060d72019c021184e10ac00b8015002600f41d08d0c804311444db842b0682115c4618017002a004c49c803d004200cc0de839510de36f403d8375205e02e405f83ab0c6e048a03dc451136e115c461839510de36f4408842b068200540098017037a01ec64c807305da0e044c58377086a3f34401884686ef20444e3904306ee200c21388471e2e3f121cac4571dae230a1aec74906b90dd6228842b072a0dd2215c42b08ae31dc461442b802e005400984e50855115e0098015002e13943688015002e004c021803d1a9610ae316842a86eb005c00a80131afa0c641ba40b9886a0dec17f80b888a3001c6cf442b805a367a210c67d0bcd100e02f827722190fae3cb90dc87c316bc385894487bb17a42b18d6887b7037c348822c8797186c656436d8cf638ea1b3cb3d0cb22e121b1c605032e1bba1a9c4fd1b3633042c28ac686974454759433d973a14041128e17198e34ac272831b1c3e439c6e6430b8622103a181ce8f02de158c25d936300c90bde2dc84db0bd63a3c39442db952a001c55842d58d2a2c040038af285a718a47e342a59656001c58e428d87ba17e2144c22b0e790a1e2db921b268a01fc923921684e300445a7425d8d2a33146178ef084973e4c00380fc848f0f4c1e681911fad08063d58200847b3e2c887929e81fb03f4597423b949e3adc1e74233831206d2116ccf5086a20bc4f5421b96562ba4580909117090806545929f108d07f640b8b5483c72c7421a8af283a307e403241c789c218b42f680bf0e4e057e0ec8338820b050c58b40ff906a20cc20480e081d71c344a240b987de383a04bc19703150106483871c803f011c1d282850082184431786230c6a007a020c519288e13dc8ae401f816a007c02383a5050a025c03d8195035204740c8819901fe2034075804102da13dc35e864f16ad025e12b825505e6080200fc01f08b62ec200fc90702ee011c1d28285003e025c2278104803f) (ReplayFast.packedGroup 6 0x370a177cf511b1601fa156c1770679082e40582ad100903463c9800b00f2034409bc007026e07564918f6d10f504de003923081a303443c9813703aa233c5c041d5800e07544678b8283ab1ddc3c98079000e0edc00593e713ae313411c872d119e2c4c2bd80470416272457e8393012a25ec0ea922522b5082e003869125c616f412881a792f6075209bc8cf15c904866638225008e385c28f40d1800e1e4c00580790f2e370c068802d00b62ce45c08b8316262dd45b1923115ca16f43da865907ca14443768f9b1a720e94348842715fa28e479593c32302074c03f40d1a246033e06b90aa815b28e4852807e80170e54005401582de16dc51d8a6300fd002e067837901a202b400a807916ea002c57287490769033e06880ad16722d243bb87931b86051c0038079015a005406881a700721e5c93686d1076e1e542d48b81170628b45548b1316ea002c3da8ae521862c9c0d8840d026e033c42289eb13d227b46788c7b137a0b7453f8bd912122594105804509da3b64300861101be03541cd812084171fbc3a482ee819f2aa4516800717061a4434f869d20f222c421d89d7189a255457e8311070a033a09bc20b04262b2c57e81f723a503463cb926d1b8616f497886a501a2193429c813700fd069e00a80ad16ea02b403c8b13000e02b45c187770f26001c03c83b7015a2e040d387970f2a1ed4861843d108e27a463d8a7b164e0c2c572443d815a001c00a87770f2601e41db86d117021ed48618dc3034e1e5c9368795084e110c2208a6d15522c9c21e89d7189a211434890790a0e22342f7800b15ca0c441c2840d019f28c406783468a0f1e5c93687b50f26001c0568079076e21143489079200e1d245a48acb01a20e3451c807e887b208453d83d715ca1076188863a834f0edc5898b8315fa0c1c21f81a6876f15c453b8b14834f3fbc5c140d1815a1e5c9368079000e370c3c985bd0d4a19340ae90e310f216f4352864d000e298c79e861f0c0e1bcc2869205074a48c200ac0d1002a14dc3b2843d002a1d94068879724da370c0d386ab0e7a072c393873b04f7141c28486f2802b03443cb807904f60edc06887cd248a005213dc27b10610e568f18dc282df16dc29c84db072903463cb926d01a201fc83c93530a7205ba068c79724da171496a8dc3026e02b4328876500f2034218bd0b7164d034609b926d0b8a19343558017000e17144009037062e48c2056c79724da01e46e18793015a171409b864d1bae200476b80b110ea1ba420e8170815b1e5c93680ad00fe170c83c853926a60344016816f859a20c2056c16f0f2e49b403c8dc30f2a1f6c09982d3005a02b440086490a461f348a58e1682df1e5c9368dc302de16dc01685550c9e14dc3b2873d0e7634bc31981cb002a1c9c0d38d228aab1aac35386450a47004c243d13b106105be3cb926d1b86194496a87350eca005c69791e3005901e603c8523002101e60038b8300f205bc35586a71b8604e43cb926d002e121c3c986910aaa2e02243c6ff240619420b7c00700f21a446e187950eee149c2918b6317062ce484d881113ae313438b83190d2204e442488f7084e121c9c4816f18211c5e0038b831092211421393490f6a4fa45ba857b06411bfe9939169181115563bb85390ed20c841ea83d3084e3f42291cdc302721e5c29145278f262e02291c5b72246194429c848f86422002243c1390632157400b8e6d08be05bc1ea8769090e41ac24740799b8604e400387970f261ddc9d580790a464c9c290842707ae05bc32685bd0aaa149c5c045559b8604e4291852102de001c3c98797275601e43ca913510f2059c397452797064b8c7d045239b8604e429183210f2e1e4c2a5852700fe3a3c0b685c50aa9149e2a5920b0a6e194c0b1814100ca149c03f4321863e0c820afc3d702bd1ace0d986b283ab075400b46f78ace128424f81690556019214ec29d1d9518861bf862081f703ec81446878d0e10245f68e0910651a1e41b86871cd51bc666784e11056320406b85ec8dcf283c43d46c98832297a35ec631013a19cc44380d72809008634a896d18a235846268c971322385470982c7004118861f782ff1a890e9e6688330872f0a5c1f78e76868700742809102864731bc6608c6910c61af216ac1991761039e40780e71f410b4661b857f008e2e1a156c3a710f5097e57a82d515e1080e3108cc0836b0c54364409d9f8606d4003820303fa3db46768ceb119e0de41cb823d212e027498c925f01461c445858b0315a62ae45048a49160e4884976825f0f5e27b44f882ed0d2a3b944de889d067502760da802d0b7a02745f4425f93064a220dac1b504bd0a1e0b582ad0686106a0dac1b5243e3d6212fc6310f2106d6318832310de19cc1df85b70bca467409c813f036a1b9c12f82871bea2d7a143ce1b110d097e33985b70bca467409f832310de05040038bc1248e0a1c25c84b683fb07f40039209002218c40fe8007237e482412f80110b6e17948ce81390dce3724168881714d51b9e2718c8122650c8e008863115c107f60fe83230dcd1bae3a58b508dcf38845ac46e58e922b020fec1fd16b5046617f838102311b8617f8435228d180e2b58ba30c06202a36fc93d1ae91b3654b83d48d930c4418b9171220502ee5948a77163202ec58f46c78d02316205ec0bd00fd))) (q (ReplayFast.packedGroup 6 0x283c003801119da48821a4c15d0ea62d6c6c28b1c82bb1d4c35c875f069a0d243d582ed1dfa17f40038ced02ba2b745b08af520a21d2c3bd834b16ba046439e87570f3208ce2fc822e82bb33b477e85fd000e1d7c40e86eb02ba1ddc3bd91ed24ea438462a8b3682bb0d3477e85fd000e1bac1a48ced0c7211cc3d5874b16a2131c39d873d1ebe4684725850b023e057411944c78ebe07f42fe8007197627746b08c41103a0d341a487ab16a21cec39e8f5f09f613dc2628dfb098e28dc3cc85f9064217c2375c3490f561bac3abc7570e791e660448085031628ba2fec75f08e620742fe475f8ea61dc43af479196b61dc6003809d17091d7e5ac83490ea61eac39d84fb16b62f3416a8bc88eaf18b487784e1026a072c39346b98d722b3a1a6c3490f5633021a4c753069a001c5a98753069a001c1a44753907e1d5c3a987b7193a18c440283a90ebe21ea3a9c7af0b92233c31c8771064a1d4c9764771907e339c7da475f9f763dec3d7875716fa2a945148a69250620fc3d594950e7a4c047da820515f64cf407d475380221d4a3abc09d0ea71ebc5aa4741813a2d6a1a6d1cb16f10d263d68b5485ef0bdc6ff864d0ca2162400b42f7827e2ff2174c7ff0bc907e617b81f905d217a41a384db0cf50bde1a482f706990a9634a82a4800b031c0028e9a85ef0bdc33d44559f52188c22a47358146004408c409f8f0e41f201ec09f00791cce12d83d28e5f20fc051471d80e62b5221cc9dd13d6398c3e2417b887205ea38bc0cd02451b968808e9e8be717cc42c46e1827e2eea33fc6ad0d62005a324c4fd1ada15ac68d46038d761adc00b430981460462075c30901d5141e229860a8993114c30584558c0e03cc25b4453974615aa20dc45308aa005a126d16707690066126818f00310936975818f028908c66a9836e82331b841188119162a3d6c1268b0306f6046458a82ff069e106c312880510c62c5c11e82030b7a3ae422d424d8c72141c582841b02322c547e189e5069e473c5838b0316160c9440588050756218c58b8b09013a4c5c7d188c10f561f3c3f084571851046617f83250a0e2c1433f8a85149220743248119161a3ddc7b68b03259a0dec5db874b09960e9c4ee8ab90992180c8e787150499180e1d5841b0c06080a08ccf6d103a192417f83250a0e2c1433f8b03259a0dec41183a713ba07646b08727098a046430886251af62c1a08cc5070cfe20743248325259a208c4ee8d61160a2c0c20d8a09150a29246e48ab902321b9458b8b0b1bf60c8c58346ff9d564402310c51321dd141e6dd90771572305c569867f15d6425c1be8f6d1606141c58a86490c424b345868f39074d141e7b68b031862218c58b85070de330c431886f08a0f2bac83b8ab905da305c56990590a0e0f5c35e8b088dcb19fc5048a85149204646348b168d1f18c42f2467f8d1e19fc5828b090b6e2ae433f8b050caa1b143a58b0c8d1f19fc83b8b0483f7072c0fd467f8caa172433f86d125d22c24372868e8dd316f410146e5863a027472f8fa31cb20f5c4678ad303b22c0c0038b1715720bb428386e19dfa2baa33fcced161619fc7dd8b028cff18cc7df8b150b2e4c0433f46c38d3a3252360c4fd0b7a1a94303467f9612001c58b847315a6106c5048a8514922bac11e909706f603ec1cb820503b21cf43d588471f9a2ae41d58b9688372c3c91e8b090756327401642a98c6213941d586bd110e0a1c20d82a919fd165e32485970b87170c3614649962a0edc0038a328b2f19242cb8b1710ca2c4c41992b50d022c3c4e590f88b2f192475c866d0b2e2c4a324cb130f262c34437874b101a2ae231ec0dd100118ee0fa80e08bbf177c0f8813487971ac407983ca8c1b02fc05e45db8872384221bc7bd086e211a2e2c1772101170e003920887430e4c31183a0860b0c1406083348b7f23cc10b45bb94f63f4c9dc457b8c2a43ba2b8c1f909be103a2aec62b0bce418406645558c3e37c2293c13510010b2640d82c881f70dec07d452385fe2462286c83f13310976309825c8a0f0dec37040d18b7e034218dc31b133514062489246862b37941904081862a0202272c5b70bb511862df84e4887b0c642ae43b5862211821cac98701390e2e8be80dc863b43c404e41358b720c7206ec31b01b901fe09a807e827704ec03f40f981f201fa064c0c900fd0336066807e8197032c03f4141828201fa058c0b100fd02ce059807e863b16ec03f40af815e01fa06ec31d00fd006e00d80dc828b006c0a24019803205121b3c4f90c46183219fc0d70cfe332219ec047174d0c5e02d851317bd0c2e0058b5a82df2b047fa8b5281b70cfc5c240d18d82181a067c0d70c62047a040c1f103ad016e00580158dca2d4a005c797000e01e400580cf00b6020400a838a8103016c06793bd01020e74518833c8103016c0038793001617f202dc0cf01a20c4402d8b950b8a170c03f81f1045602040eb405b8016033c06893bf00b5034606885bd019e4ef4531807f09aa4702069c36716cd034606980cf0016016e03c8dc301a2016a069c527000e033c00580791b861e5c3ca877706162e0c5898b6315fa46ec4e489e918f6426c59c816f272e036c39080d3062d0cf62bd807e861716f41858539278614049ab935f10610c2e6fc8a630c7903462709396819f03443cb9123019e) (q (ReplayFast.packedGroup 6 0x336c1df40bb98f64aac63d8a7b0eee0f940388025075a02ec5908b1d1cb6016459240bb941e01c67b68025107e31ec40e8325075a02ec9558cb118f60f945908a7b0eee1c940ec8f9f0d11009663d8eed125a10bc66e814f1d3215449dc8301154e0df4658881507ca0c2c01280a1115a22a445289051192234c06385cf025a01c43aa8944877701c4096430b86660cdc1c08027037622b45db830a86fb0eec5468c7b07962a041dd8a8d155232c463d8a7b0eee1e1c54e83bf06fa41dc53c43cb902a0f9453d88231cb62a543bb8655154a16dc7fd863c877f3cdc60f43bb98f636fc32c8a9905b64be4554404f8e32013a1dbc00714b100c64678030872b3c9400b4371892214046f48650869b0e2c2e243498e463aac3d3433b8b6a43ba186c703061a250a185c8eb03c90b3ea0b8832848f4c349798370847b19a409f86ab1a75016639280590c6202c62db80071002073c05888871885075624881410ca2502417b41d3a1f600441db416f9eda042a0a8c00b212611720a1c5a309be146a085cced021605bc0a181d502a216840ff855709f61f342c9415182863bf4085815102de074c39e8f5f0062091c08c922b212e08f4039871d24b22ad426c8ad0848f00442fc8fdd1fb208ba0e9c1431dfa042c0b7815103aa074c27b8ceb06f218e43d587cf002e06ac1238011059e123a123c031023248ac38e9259048d0b3e2e380b31e6643346f741d3a2061cfc39d86ef03a61694922855882a305bc637887b198213f41e587cd22d9050e085816f00b600b409bc30b0e49042e0188ced026e3f0c0a1832b059e042c5018ac11dfa07f40a8833a8217042c672433b99ca0de458c8ad715de10d417f874908b62cd2167c1371f863ad40188ced06561d4c0fe81431dfa4d2c4f689f1137a22741678349069a2c645778abd15ae10d41be82ed06750d36560815115b50d26561834916610b3e7e18ced026e0cac1678b2f15860d260a88adc86573e8c3c9830b93aa1c8c2e98772859f3bf431c81371f863ad40a1803103fa4d2c4f589ef1ac233c44ca8b2f167e37ec30984c50db236ac778416993de26544f58cf11ac237ec3098c89204e0eea0a1c14310e2393420083bf0f3e32040b483a9059d050e67681191f86028a09bcced072a1cd207bcfa30f2642ec3918fdd09be13540448581065500c6535803106161c9409b80f700f64f345ad40f7959e29ac018813706ea21c459582ed06161c940ec872309aa137c0a1834915d2158c1a6811901ee0f648a38efd047904de535814300620d2409b8b5a88bb1244400430b94d60c2c018434986920d4e3c98cce869b0e047ad8b2a86970c44510867a83f303640fc41c7819a179a01ec86f0079050e3198a6b100a071c77e86331f7e2e1443a8b2b07de202c1bc8acf05da2c040a182ff023208f41a58243228d050e53587110b82050a195c76f0ee6162c29d4247885e374c03989f1156a2274796421b879a082e22f845d002d080e04480850d9d071e6768ae882df05bc2e481c702de172401881051dfa3db4101927515e62bb400890c30231080e018816f0b92041477e81fd119e33b4123877b0406004408c90c30e39080e58e824b15b5071e31c8b59002233b46e4922a82df00c40828efd0c7205bc0e38fbb04062ca406d8b7d1676305c64e84e11bda2b9c1d589f1159a319c44e8ccf21de1d5c393832b1aea082a101c16f038e3eec01881051dfa07f41018c17193a0eac10d824795f62c9499e8ae31a022b2210dcc9d07563bec31c8fbb1dfa2bcc3bd84e1182e00c4082821b00e6046412590ef199e3ccc39387ff1a520734827846f048e34bc591424b886a496c67e8dec8437138460b8031020a2b5450190c3199e43bc3ab87270656082e08c8d290ffe25bc2464203820a3bf40fe8aef166e2c643bd8435218637b408c89e918f62ed46768696838f0d24598416f8da20d2459781378c720044676820b026d054611c809d006204140fe892310e22d3c58e8efd07022bcc0f182ff185a05bc102873f08b6139c12e8b3e821713f41a98ac7021607fc1b340318e8207547dd81c704062d340ea86d119da2ba45c2803113c622744ee8d9112222dfc0fe8b2b07de0d3456782ed07021a8c77e848304360bfc21981510496519a1a6d25303a9071e0ea8ced15d22e145bf877b0062277448881fd0c5231dc59583ef038e334c58082ff06f63dd405f850a838f2e143148c7716560fbc5678a6b0702138437f81c684070d342da88cf040649021a6c1d516b61874360802c806300c459e834d251a00c459e834d0c522dfc5c2846915d2496c63b8b2a88d300c460b8b3c869b00c43a08b3d06931b9c618403196b600c45b38b7f20da1dc2018c0310f2105760ce86fa806320742e48b5b00224b840189236820b1d4c0ae8fcf0ebe207426386b9069205747e7875303fa0d345bf87b30f621d7c23484c7165617f4574810525162b3a082c9e3113a05747e787530d721d7c23484c71656026c08246b98ea605747e781fd069a2dfc3d987b10ebe11a42638b2b0bfa2ba43148ce68bfb3f3c5a6877b156229d492d83ef05fe0dec4ee8f751b2202fc2198bab0496142e1698b5a849728d453a824b167a2fcc4ae44c79f760572234c15d1f9e1d4c9808b008693050c970415d869a1d4c23488cf02ba1d4c1a480071656) (ReplayFast.packedGroup 6 0x4c72a40b9805a004c05c42c9802600b416442f9805a004c17c443b802610ea1c8c0130721131e0168ab2895f00b400988cc891b00b477044698026434a15dc02d00260aea231c0130ccd0fe600983f888bb00b40098576852f004c016829688b700b475f4459805a004c3e1412b802600b40954457802644a222ac02d1f5d0f2e0168f46877f004c7a943bb805a284a1dbc02d00263b021cec013005a3bfa1c3c02d15350b8e01682e2870300b4447437d805a222a1bbc02d11090d76016888886b700b44414347805a004c5d5432b805a004c45a431d802600b4458431b805a004c449430b805a004c4554077805a004c03b42ef802622b202ac01300a90ba600988a885b7004c5ec42cb80262292159c02d1dc90a9658f82a516350aa608c831d221e2b441549308853b4b04589429997062c4c5ba8b6d15fa1bf403741558cf6055200cc0190c15055e077860882ab032c1a340b18596118a036c3b1077205340be402d805a29b201dc5a50e7d00e627e8453176500de27e8623099100b601b802d14aa01b467780b114ba00e41748a5080730acc64e8379016229740368cef179e00b452a8039006e00ec34a86010ff60d6c6dd8a4481633f3c3198fbf14ea29c40588bad149a055416d8a6082ab02c477d8a5881633f3c53a863300da2f3c01c8a5919da3eec0088a41149a29248598a4519a601ca036c0b1149a3eec1db8a5d0162293453a806d14820e746388c9d02aa2942036c02d14aa297453a86950162293401d8a0f14a2184c77889811bb201b462f8c4506f20dda036c01314a225b40168a550b52184c9888a750d2a02c44c789d700da27cc01d8a7103a619646c08e572022208c36d8547053905560168a550d2a00ec3098ef119e227ac0588a4d131e21c453886591cae225c3f29010816300b452a8039006e00ec77e8a45016229746768a4105fe0dec1ad89211b2225844f583b714ea1a5467b87f30c0102c677e8a45005a1b447e786331f7e29d453882ef002610d4486893b13ae00e401b89f321663bb474c82ff06f60fbc058892102aa0a642a8833312c217fc2e8815685df33b452042e985ce0aca16dc78705b61d2c51e42db806e334c6278a4513122902016ca59005a1ba453242d587260c6a15fc6151a7900b60168a6c85670edc53a402d805a1d2451e402d805a52ec52a402d805a2962006c1f7001a1caa016ca6d0e5a00b42db82b30c5219a43a28b8f14c10ace0038a7514ba1a54159897d19e226ac4f5803900761ed46e587368567001c53a8a5d0d2a1cb40168037007618043f987fb1b7629145078a75007200dc5268cf5086a4c1a122c311044a457c1c38d52839f28cc5ac413184fe09dc09d81310a5e01920a8c1a9219a29ba07bc49704ae096410f9120818f1ce428f408b81163e143b740b186f6148a009caa90026233c53c40998ad6024e27e8454812321941ae408f808e0e940d9847720be065c0ca86e505e60262046c07f00c901ae112838b124901a60d9838d0c6a11dc0238e7d120e03c40a1806502d605b40c280170b42160c3594067902e2122026c1f70079012e06e84d305d1012618c9072807b0c4420891d08027019c034804b00d6012402680130e922a4a009c04b009a019c034806b009200f411c8013155202340b74013802613846678eab22362aa436285b71529004e00982390e962a741a581511529023641f82da802701ac0348067009a0124025803d00261c940058a94802701ac0348067009a01240258013007b1d2c5ed4013847227540ec803d155a29f4048808d011e004c54483ef0702120c554893f127a23e448880c7048a25a41988a85040a2a0417e873d1c2e1cfc10d8e0b0d99004e53e823913aa02c401e8aad0122024c5548f330e463d7c0e787770e7a385c3d587cb0f9e00c400987ef137231ec0638e51150a0f5c25740b18e422aa411c8a95000e090c5ea80b10b6e05ba058c48f00e62a1201ec74b153a0dd401e8a8910e22aa201ec74b153a08e4239803d155101ee7d180f7099e4f3201ec3750f263e8c01e886300f60cac4ea82b317aa02c4085407b8f261c8c7d1807b1cb21a0a159c7931f460cac4ea876f17aa1f3c15981cb08ae124417742b38f261c8c284873e85371d1c8f5424380622e0a0ffc2f300c902a603291011951013e29c8320804f18ac30f934c800b31ec0638a7b0eee1e1c40a83e51046009c2e4855113a6396c1be892d19620c045168b6d0e4a076419b8159112222b446589050009009e63d837d018e28b40ff8b39087623f446988151ffe2e0c1f2882314f624b465883010006009c19b85cf01820a6c4a282b30765009e0138c7b14f61e1c40a83e5104615444e98e5b06fa24b41808891115a013c46c88eb120a25140f28243015206ec968429b98f620547ff83e5104629ec49683010b9e03044a2812d02fe0a6a159c44108861d54159429ba77233741dd8754848720541f28301076646f415f80e883ff031c0f3414f94da28b45d740d390b611642f940c780e231ec53d80c71495013e14d9163009d031e038802518f6001c9558b7080e3031c003802500e2329c40e86310c6e034a063cc7b1b7e00940388b5b1f9e207431881a2817707fc16a4071996231ec405837914f6090c60f402580e202ec5d68071017618a40128cb118f629ec3c387771642))))) (q (q (q (ReplayFast.packedGroup 6 0x1c580874b15ee01c42128118801718c44028fc315e619cc00542a98bce179406b84e31d25002e31885b70bce001c1d583a907460de404e86bd03be0f5c7fd80cd1782425c154800b19721afa25bc00700222c040008aea891307dc6408c3d0d41121617481b91ab1005600a8b5688f3320406b8116874344c472f863b1f450a9e1d28e8881fb0e8416a856a80e7233c07e8073168903f60398d1316d101ce153907700e501c603886de80e70a9c7e7803100e6046407e84258aae526207ec0fd054d103621a80fa854f05bc67441d386ba2562092c1ab01e2049200dc01b01dd05be2e482a71f9e05bc40e85c9054e3f3c3198ced081a04640e98031084a4b3423c8adf15aa10bc4058379034636b223cc2a71f9e18cc2068dc9062d10967dd82a6862f04640398030854f0a9c18b440d8b920c8a096c12d11aa0d1a18bc5c90062233c6768323062d0ef64b6890d1e310dee7e180848647004400a4085810a005400882a7119e33b4915413b82760f3a0ccc199034908263de82091859066618588de810b41dc042407d833201f2042ca25054e02140b7c8cf02dd02163168084853f18b414f42418482128218bc72f02310bde7b6801512462074003887a80b30e042df400b80160162153c0070029013e2db8673280a04e45fa804f05ed09fe06b817884ab374427e86bb096d05e61d28178831f06240c781248443011c1c9821d002e0884119806509ba146c2af85e4845f03c419e421d808e0e4c117806506d2134c119821d252e1c5a119c255054e095a117c4dd0b3e146a0e7c583012e062c0c68124837b0e4c73e41a38f0e0bb47f641378f760d1a00ac1bd002a3db458e410b888a3cba07ec015141e2c7200ac01519da2b6a02dceab0e46146c02d8d330f4d016e391851b0a2e1e544a74015919e248c07e803110c611cc00a8fcf021607f40e783250c723bf409b805b06461f2c3cc82330e79042e49180fd0062218c00a81cf03fa0c9446785b1026a16e42d9827f062e122411787cb0add005607e803102162cfc3128dc908e60c8c00a410b9dfa2bcc49180fd0062218c5ac83ef1f9e042c4ee8911104e07641bd8b9903450dee49180fd0062218c5ac83ef1dfa2bcc08589dd1222209c0ec8d611f9e2d3c1bd8903165d0dee49180fd0062218c5ac83ef1dfa2bcc08589dd12223ce4413410b924603f4018886316b20fbc7e78823176a34240d140fd821620fc239892310f603f42398923021620fc43d8b5914321eac3da8b53292a1cf49808adb040a2bcc0f180fa81fb03f4560810b16b220fc87d8473292a4c0456d8af303c6340207ec0fd15b6313c085883f08e6248c31b887a81fb41dc597810b16b220fc87d8dc92976184431b8b3f01fa2d3c0d18eb51a7e275c6268c97058e30aa085c8cf107e11cc378810a817734d405d9008846f08dc190437198b246e21b2c95106550a962708c8b21dd07e631883a303f10a7e2708c9d0d8a322c08a85ec84bf16d463a423d873e46420fcc0d903f2150409a422f8f9a1dd20efc82b25b62efa0c8c5eb09c6103208bc5ed0bd23824a418134820b255c1a340db8f56331a042cbeb21dd01e60a0837080cf04147d34053832205841de8f00804716dc67d81df0ab2007409f8023103a19cc04e8d3b1ef2014a011c1df022e156400e8079047a04fc04285b7000e008c14f80db0d2206647bc85f105fa097c11789e918f6019c1b885e480cf46fc32a857709a6019a117c007006246fc6e0850d119e08ba12fc631004508be1178c6281b7021409f81df00460a7c0038117047a01e42ac801d010e16dc69d8653090a195461b8da90a4e0bf40338631000e46fc2bb89d7189a296c01885b70bd202fc06d825f054a13ec67b84cb15b9036e00380311b82233c881406780622df48e28ae701b62ca457f8b6f00ce0dec31889eb0bd2244405f83351b924a1a14fc5b70c061214629402383be04fc04285b7053e180c01141df8ab216dc5f1853903be448c13b928105623b4a14fc559003a04fc042829f0632117c2f8429f800e045c11e80791706079c5c0836526924de47d041178352113c09f81171a7619c49b093ab053e160404385b70ca630dc1fe819b093a043608681030bd1045e2c0844f0dc2156400e813f0b6e063423c81df06e214b42f585e5084a44d49b0829f022e127223cc18d089e04fc11e8673224619c41fe9361053e11e40c6849d0752001c43b4581889e156409f85b70a72077c87f912304ee4d822bbca5b103d158e06680bc8ab316dc24745519702353c5b640798b6e123c2a8807917aa3fec13b91228aa3136c00e8551027e02142f883131d564eac212c01d010a16dc891828303be17ac769852d226205ac89a84248aaf16dc26d848e8aa304fc0cc93ab0aa23aac09f8199275606542db924f09b601e419089310179154609f81991a764eac2f18eaa8a8f0eb4589840b0812044a29dc49102821942291c2b31091079e0f392e28a3f2b2ca438afc85ef16dc17b444983e211220d0c1a1033e30d4165437d86fa23621f6c3ed1b050aee1bd82971b220aea285c35b0595142618e82ca89f728545a580b915b1053e89a849e8027004c0a7416980263b2a016c02d02d1136601680131e2510e60168013087103ee016801301f50e5e009802d072d00860168020851b004c14644cf805a) (q (ReplayFast.packedGroup 6 0x2c14182ab034609040fe8819151e0f641168d9513d227c4496889d062e0ec41f6847b014a0a2c0df82b6878b03d450d438d86de0e141c680a28783272400289e88017002c95243ab8016147a0f3c00b03cd0ea60058550853b002c14e40138016004a013c00b004d0a6600582988747002c79843a1801614421c8c00b08cd0e260058bf886f7002c287436580163da21a4c00b26910c8e0059378863f002c9094317801648b218ac00b23e90c2600592308607002c8db40958016025217bc00b1e110bd60058c6a85a7002c53342c7801621e215fc00b15950aae0058b62853f002c516424180162c9a11bc00b10f908d60058b7a83fb002c57e41f9801621da0f1c00b169107360058b88838f002c59c41a380162b920cfc00b16e906260058b6c82df002c5c64145a71200520a0c5a90cb2208c6d389dd13ae067c6b08cf1189a325c2ea85fb114633d409dc2c70721046638a88e2821b1c0438182f881df168c28a40d5864204ea046c76f011a1db205ec0c90179001e00a800701a2204412140d180162e0204ec62f0549021612084a480173db40054079800a27a444b40738ce60052012c05f01aa1b22005c8cf05260094676800b061100c687a8014804b494c00581191f9e00c41bd816f00e62c6455e8ced15ae009436f4073a0ee18a440583a300e60dec7e78031001604649668c9d06f20c5c40a8ab515aa2b7c21781a280e70dec60b805b00e6280a011c9eb0872225a005c09d010a002c50780ee801703440058023209e2c8a027c1cd0469002e467802313fa002c00cc2930485002e00c804f001603bc00c8d0914b5002e0e3800b086a01e4011801903fa4eba03cc16f0aa627a463d8e5106c20f5c00c81fd176a01e41898d9880f319540118079053e2b7a03cc079119e008c5af407980f20c8a077c16f0aa501e603c801d09b607e46d840798b6a2f0403c40e78cea005203cc0ef00f20c842da856280f316d403c80af057d01e62da8bc0809f013c04240238032013c011801506463f3c00c85b70cd252645e0850100f21a9c25c8ac681a341dc191409d8032013e04e801480330c8c1018bc100320b04086401980322f040684019821a29cc1e083c902821eac02781c70eee006480f8567177e019415580e703c6008c1698875031205120f1c0850caa008c7e782d30062078c76e40e7809e043453983c90032407c5df85e30046526400a402385ee021200cc68f0eee29cc26d8237177e00644028a0f062602145e08141038e002c1818fcf00620054011854b25aa005c34887cf01cd00665e08019028218a400a802305ea152a181c87b0527001c00a423782821d940b2cbf5002904360a0804f091e04343b383d105623a3c34784d700ca05ac7ab410d9782123c068c015062a2f5200cc1410b6a08dc00c848f0b6a185c51f805f097612e495b860b0c0e139406b915701a203cc2c886ca803316d424785b5178208dc00c806502ca043429790ff002904360578a730a5e423200cc2370b6a2f0430b804f04ee00642f28d6905260c8425d92808033013c2da8617046e0064204827700c60c7c527832125022f5418184bd0d16182c303810d0dc6202218fc04f0b6a185c11b8019078229cc93e401984ee0f341e8832125022f5425e8018846f16d45e081410eca149c24784d309ea08da0a0c04f1d5e050418a801481cf039c508431584fa09dc0118bd32246005c2c48e070a760f248414141809e3abc00a814115220c820a0ca7302820f52149ca73015e0f52027c04f078a0a4c53982c182820052149cbc1040716dc00a404f809e00520b2c61707b9013e2db8bc1009e194429c8164809f16dc5e0804f010a19a417b41c79b760c8a0b2c1350c62071a008c6910da244bc101801502ca004404e8ef7062a20020b2c69103ce151c2de883b02ca1932101c20310c62c9a141c1191625086e72787730ede11bc2c5821a842b08540df80090a8907461c48311187a10740e8425389f2005a0e9c1d30a49091e80a806c845f0d9425941898312128a110c38506220dba101c867187d07fe13b80e083f709f43d140fb87de03ec17f924283c30e843c98e2a82630e3c18c8246811b09f413b8131002e14ac29a808c83ab1a44359416390e63164235849f036207fa0a5c5a318b1034e226849a819f1e2c284407f80fe033a05bc86d01a611948ed80b6825b168c354411d9f120c7421d41178c5e09fc08b8047044208742dc85b51a960d342824117835208ba08ac1e1052502861ec8301127e24f4488892d06660ec491182c1030202840a5812c82230e94064811c821f087c0f680710916094a081c31f24d1016e02d87f0819f0f44166828280b713847558727199e144c0ea85b703f6275439e87ab00b618bc08b85ed2202446c2b3868b0f961ffc3bb865522023a3c0b18ef701460f4c58b8daf1629016e2ee84e1199e11e42ee84e10b6e033c02d811519d62d5a067cccf04063f3c64e810f022a044408180cf1b85080e2db8b56821f177428984e11d561c9c0ea81fb0e7a385c2da85b70fbe0d241018143021e0db20eac4e11a9204d2038c1ed2181013e3438673009e0c840ea404f8ce6013c4168ffa801701c4318800b101501c66758af315de05bc1d5837b074612dc568400b87562adc1d48aed07462b44318880500162bfc579800710f6) (ReplayFast.packedGroup 6 0x104416c403b80760732000c2150256061c0e38235102e20fc2a9877700020a0c29780d101b2126c6d4880106860c82110c817189a250c3a888448003000410ac553031220fc3bb852f01a21c8c10a8237068108563bb8553025614bc068821503121c943918e651b4200f411083a5008e0a12110c235130627ac41f8189044207f46c88495040a09241af80df06e313540898111835a0442148c4910a5108861128494842b062473287231b4201fe213834d09aa044c0fe8415087e01fc14141a185560a7c0f181e70a4504ae2a981890eee04ac0d082c3107e08dc11f41a18eee154c0c483c902560b0c200883b0277144c27d8e6500c904ae2a98189007a061c1e49283033e071c11a8283042a07f40d082c3102e1c144aa89e91fce24b44f5895d1ede364421f82ab053e1dfc3be822112fe0ec4132826707960d7409d812b0cb605241c64221887e205c3bb83d71076144c27d806503ea0dc412d83b9029a04ec46983cb00da084486741a1850607f43828817107e0aac14f87770482088454589eb13d23dbc4968fe705b206841eb82371069068621f881712fe0ec4132829104ce1df41ae81a102560e3634c8599197d08561418553031200f40c383c9046a067c3829283038e205c155829f042a09046e9842f13d627a44f8895d125a22742d6838d07620ecc148877d03421fb423f438d87ae0f645e881a285b31ddc16c422181a219641d042158506154c0c4803d030e0f2411a92830586071c0cf8777107e093424d85ef08e60d3c11c8705102e0aac14f877f0efa08542d685ab044238dc4f589e9122226a449689b1009a068c1c182670ec60e74213844308820e242ba8cab040a0e3467180dc873b126c2a384bb07ba106c1e243898636004c4ad8c7e84431c1440b86910d361a64110900513d224b44d885410a8d088634c869b0e0a205c14f842708820edc1ce831b0026255c4a982670a8a26cc48889a909de32ac10281b904423cfc0d142158e0a205c4ae8945154626cc4f589a70d221a6c34c90051f120edc18d807712ae0efc4a988f3042a32ac27384ef071212ac7de423f847e44ba126c1e303ce4d020c3c2c3049a154c0c4877700e620ec0c38c58849b14bc0688073107e1ddc126442d80b6067a1f7c3d707de20ec06843b58b36079a1b3c5130a950d561608014861f068c21c82be8077026427e803a85fb002c216837e85b31954126c237106500f62a9852f052600f412642a189362002126c0d103121ddc12681a3046e010c29c8282849b03443bb8301050608dc181823f906a13ec898413b8efe1df416540d983ce078c1558243060635e432a802c807b154c0c4823501b208fc141829d007a034418081a3038e04ec0e682d901ea09341ee836682770a4c12182ab0cb20c040d1838f060e0c3c3fd87f905fa1fd442b82a112f2264473085371f0e04ec1da82d909360f741aa8c91084e3e0c802819e82771fec3fa81e303ce04ec2fd403d853a0a0c18081a3071e1044823803d03a207c40aa84910a0213ec0c9423f847e07f417f81a30aa606241cd83fb0eee11240aa8d030a9d08fe06c81c70aa60aac11a87771fe6079c11f82c38a5e0342150c7fb0ff21fd44f589e91ac231ec42b85d505860ca40d1423f8526090c7f981e30fea0624200883b0caa13ec0e88d79032300b40d140d9847e154c0c482fd04060a84141829d06020e3c0d18cb501b20642150c2032392068c17f8da903f908fe17e855303121ddc0398515047e47240d182a105fe07f211fc283053a08fc18081a28aaf1d240cf42a188961454073913522d601941e682a104e61ad416045538e2214c22a8c44b079a0124926849f1c8a1a322a5c4fb00c9013e2c38dff009d151e1dc8763025214741e8454184ca099c009453b906a20cc27d8c5888ab09044fc8b9f057d0f8e1f182ca87070a7c22a83cb124e0b2c1c18f668a6f037c07a85368a730c040d18835187a13ec419453785ce078a0c9c5290326005229acde9186e4c0c2934533834607f4005908e8a6308d43bc81888a5f1dec11a437f83fa0dfc15f452d846a067c9418705109d08c6115823085b30d5416c83b4821b1fdc0864469902211a214dc01d053511e62258478811b429c046452b80be3cea00ac651002914a632580148a4f193400a451f8a66005228ac6710029144e33c80148a23190c00a41338266005209cc139002904fe09f80148a1f191400a450d8c820052282c63f00291406296801489f719dc00a44f58d560052272c6a700291376352801489b719bc00a44d78cda0052267c66b0029132e3348014897b14dc00a44bb8d6e005225cc529002912de29c8014894714c400a44918922005224dc5bd0029123e40e8007176d123640e80071ccd122e40e80071a7d04363fc810c85930c0416442bb886a0aea011c813004508262228208811f18bc04740f7892603da23cc38f0d5d095612a8f34843b18bc10e40a98c4e02a21b8c06306e10a9602d82a4805300a426741758c6a05d2235c0631aed119e014848c8263106c098427f8c5e09fa232c5b50af510ee74786f6867f18bc19f436d8c4e0db221cc39f0229076e34281da86e71e5c63c421989aa086203ed11f00fa0dca212c64f00290f76301801487a3194c00a437381ea0e4c1b943c9833e0ade3a482be85172064424422da12e))) (q (ReplayFast.packedGroup 6 0x1a440f381610203126c29340278022034414980070486068c02f87770756002c1bc81b30202005c17881d513d2009c24e842702c5009e1bc800b0eee068c0088007052603440fe81b300be040400b83ab05e207544f48243004e0a0c21f8162804f0a4c00882430eee03441eb8e5113c2275c4ee8e8f06f2002c0d1800703fa06cc02f8101002e0eac17881d513d20ad417f83ff226a370c2b0855b046a260c6bc8351088e1a4437986110c56187c01381c703c6325c4ae8f6f0e1a10940098129018222da0eacc7b000a208414183d7089a12720b1c8470f561ed481b819e820307f40d1800b036600440688293000e090c17f805f0eee0eac11c817302c604041eb8e5113ba275c6c88c4d03aa1e546e1913502c20a0c21f85bb05163e247a78ca30d220cac0cd88f101be40541af41d585260044121877701a204041eb8e5113ae31341588e8f001608d43d38d790ac20752080c00b075607f402f81a30526090c008800701a2058c0d98379287604046e182351d0a0ecc4f48c7b030e0c521d9cf550743061c141410180160de40fe81a303660eac02f82930486004400380d102c61ddc3f382a713d204044aa828309b6061a153c2a7034504063da819f020227a4153cc7b000a0d841418655030d04063d58101087e210c14188f71c7a0352080c8490d22136c099852702e2066c248810100e1058e0b982ff0eee109c0698283000a0f9453d923b0b7627a44ee898319463e24488823506160d1c6e188d911fe051c074810f9e1e0cda008c05f0756002c64084150022043c43993e105e2005c0ca8476821f1e4c149805f0022090c0058c81035a10544808427046a205c0fe81a305fe0eac0058379008e0b640c281c7002e03cc0f181e70b5214b4087801e80230a4c1218793046a205c00581fd034632040d68067082a1e7417f829f00be1c441d5823908e60de40b184a1093a0aac41582f1002e0b640e3801113d627a46788f6f01e6078c12682e70b521d3407180eb06b626b2079c0f30549004640b8f55108a004414142a58c4629ba02fc29300bd021e17982b127c1017e38881fd0756002c1bc824300be1b440d182ff008e0a940e382a70f26320411a81ad102e021c415808903c6079c0e6836b0b521a4c01689eb13d203ac06f80e30cae35847b78e4708ce3eb2044c04709f2188c73e85190b06392c2bf8424810f06b420a8089010e1c44250842708e244bc32a816d0342188c73e42a7808e241c3688777000e03440fc86592136275c62682a70f4e02742b0856520050a9e6e181ad054e21244e4842705060ffc25042a78da21a440f38623093612f473e816d0a51060e213843b0a5105d602385a10c6a39f42c18e5c80bf0aac02f800b0756241c1d580650aca05d20abc5a905fe35e472989eb13d2198c6788f6f18f603ac3c489d301c6142a02fc2ab00161ddc030805f02ae0b844e687a70306002c1d582ab139a034400381fd0366090c30f86ad054e067c3da83a1084e10fc14191351c6a0e321d0c8471dba27b432a89bd0de616543f742a78a0613220abc3ab0016055c4398415054d055e030805f0f4e002c1d58157030718d400581b3010e0eac1bc90da82af022435681830f9a055a1cec0650272149a0abc61f1f2a1cf410f856b02ad0e361108491068712f41a0c4e50a510cee251852886731eac88642a58c5e0cec152401ba146006a17dc4bd0ed90b7e43980e10df5044602384d50222010216cc4650121089e11b8836813b08d406881e71ca5024602d8047013900ee18c83d5027e0b0400b913f044e0bec16f40018eee000401d85310a5e034404887230e4a137c26a80dd05b20ce42488800867336840f8830885b344c4161c4d710750a4626b8290851b0b042934249800a1cc2110c4cf09b6019210acedf034500f6112900a8077000401d803c836b034c2504187827e13d40a4c3cf0ffe149a01ec53103fa00f40d182ff00160a4c1a48241046a090c40b8149038e000414f87770e2206d406884d707de019c4c1877f0efa30b44f589111ede3af40c341b583460bfc1208817053e1e143c18323052e103405c89111ede070406184ae807b1ddc000803d0586057e26b8cd8807b00f414e82830b8605240e381fd046a0a7c120842902be068c00583d90a621c443bf877d0526090c0338983185a27ac4888f6f1ece061e0e084ae82bf14c40fe8283048210a400086d1046a1ddc29780d10efa183c121898313d627c46c8889d191a07f4141824108520a7414f82bf06fe0bb464289f502a6120414688dd2835052601e8531000208d43bb852f01a244dc33e82430692260c4f589110c5604ac27193d30a621ddc01e852f01a2000433e8235226e090c1a4898313d624440fe82411b2218ac09584e313e222744f4892d102e1df43bf87110346002c8598203084202fc41d81a3053e0f5c898847d08f60c5c19c82ed02921212095c5ed0bca02fc2ef87291076068c005815e807b000401dc7770a5e0344439853a800300642a981890eee00040d1803b21260b6201dc553007a08d40c381c7025600040d182490eee062401d8215044206d40f34221836a1ddc5f8822085b3154c01e8235030e071c095800103461ddc0c4803b03121ddc39184c504920ed42cd822183c616a46bd822112d9092641f82ab0eee195432c80d11076) (q (ReplayFast.packedGroup 6 0x71c32c82ab05e206cc31a8477039e481408081e28167053432a80210d22007c06880070756011c00881fd00160de40c4816f0f0e00dc0f381b30c6a11dc0da86f51cfa417c8d080f70a4e50ec0c384c101660a0c10f82a7087e1cf44f48dde829b0084348801f01a2001c0d1829f03fa0eac11c800b06f2063c0c4816f0f0e00dc1b081e303ce275c34e869f036618d423b8c4d1cfa037c8d0810b017e0d1c19588f1029a071c26582030a4d053646a836113ba36444888d6113ae0bfc2d490710bb20eec2c6871b115e433c19b814d025d063e010801f002207f41d5800b06f2333c0e3818f006e017c0f3418f999e241c38880d1107e001c02381a3053e0de40cf87b5276e0a0c0c78847084e0bc40fc81e70c46065c0d6804100ca0da4251931a832f12841ff82a4831f0bfc4f589e9135231ec4e98fff05ba208c16582e9065e25344a4818f09661fdc1e582110e6d00863a7801f01a220fc00381fd03460bfc14f80110756002c1bc80210bde00dc311816f033e1c4431087b5038e21144f589e9135231ec00289d31ffe0b7416582e911fa25344a482fb055619641c8832f065a063c3fb85ab079608440e4873704da01d4277418f9ac22574a3085d88043007c06883ab008e07f4005837903c600840d9863508ee417c0ca8197031e195413586f30b46073c0c4816f0f0e03dca1d8065054e27a44e480710505073e31a801f01a2068c14f801103fa0eac005837900be18840cf81c70b5211a417d418f80420eac1bc800b003e03440d1801103fa063c3c3818900be067c3da8350831f007c06881fd0022002c1b08daf13ae1eac3da8c4d0532067a010c01f01a20eac02381fd0022002c1bc80210c5e02440c4816f0f0e0a140e7818f06c236bc4eb87ab189a0a6606a89c90505063e32a820303aa149c0c7801680430aac0f1801f01a2001c0d181fd001611cc0e381cd0b52196401085d526220cbc6d3882319fa08620a5c5a9049e078a00fc00b0022052c62c883b00e60a4c12181c707560e1c00f824f806e05ba00fc00b0756052c289806505e620fc1c38c5900220384023837903c6079c2d4835f03d2007c14c824f071b16141b6401f808e0a140ea9413002e007c3c043878016052c62c83ab0022241c032851310750d7e0fe81a305fe08d41d18d79102e3b32127d411049d0a9631180471e4e0a920a5c06300c2044c005835f09f6018c1d58011008e0de483d84971075038643980e10d8e052c354436d84ee4a04069851126c10d7e008853b00150d469db82fb85e20a0a0f6c1ed043e040a178c1b305a2034c17883fd28750bc60d9822105be128c89a807100c90b7e95b904b002e124427a852885a312f4295904b0719035679290a70eda12f425b84a301a6005c89a80d4826f042c73181371089033e16886dd197e26444c787bd0f7631ec62689d306c2398c06742d1891a197c47a42198216398c42287bb070d07563e682fa82eb05d43b641b5808e00dc31a944720bd017e0d9863500bd038643993e1107a0bcc070417589460192047d05f032e06541b68065011e03dca1d41478b6a18647328e090551006e0d986351cfa11dc00d8175004d043e35685030af2181c10f856a81d3121c00b408b81ca038c00940118526004202bc8b906ed00461d5801100160de402b8635010e104c074816e810f06cc04387a080af002c1d581fd00220624121808b06f205bc01b8147021e205c40c823505062efc02b81ad030b144c038410f875600440b7803703ce078c155824303fa068c17f818900160de40878c51128a0e8c3898bbf00ae06b413f81c7039a35ec2eb8655017e391c8d08170828f078c02385a70b52071c039827f0c5e17945df81cf05a214a2087c97913d235e4662823506a22efc173827f038d022e155804703460bfc14f877706f2001c06887a102de00dc0f181e7028e41d40e3862f030627a44228c49198a1eac14184271d5e022c12c82f30f5215840874183a0ea268c63d89450e1e20843c7848d0b5e0154196894b02c7133438f414783ce078c3a282ab05fe0a7c1bc87f70e021c0c389814718a231ec6c0870f06c220843c7848d038e0ba432a832f0c5e080c1ae81cf0a4e038c09480aa828f1fdc4bc89e90d86398c662906306560d444a88f110c01043e2b2851a81d300dc02381b30c6a11dc82f9447032e03a4747943b293903a637a86f301ee168ca1d87a8810f21cc04387a50ac20b7a038c1390a4205c424880c9096e005202fc0471cfa29bc03892bd09ee0862013c623008e0a940798127002e006c0b5818480230a4c12181fd03460bfc02f87770756002c1bc8011000e034401382ab03f2043c0d481ad002e370c1788235028e275c6268e631af203a434881e70c8e10ec24d855b0a51051e068800710420c541eb80d3093d043e0088293004e07e406880070346017c3bb800b06f2043c4f48c7b000a208414183d70369043e0088293004e07e415580d1000e090c0fe81a305fe017c1d5800b06f2398c0b182f1002e03a421d84a1021e10fc14183ff226a370c2ad82351af21a440f3849b0305043e4c18849046a1a440f38dc3093604cc29340e98eee109c0698983108e328c14182350f7a0c2c1a383e514f648ec2dd8dc311b223fc4ee80e9028e24440874163800e129c2528e8f0562109c06988490846) (ReplayFast.packedGroup 6 0x7f44ae8c850e06097a08dc0390f6a067c3d5824109ae046c10d81a3044e106420e81d3a8020dfa08dc7bd0f7609040e9831d11b60a0c21787b50f56012c0e385a90312076c368826d04d624ec3f4811a84db067c6638309172a0a24248426b83fa0a741418bcf061a250c642825f8e02022a117c1c3042d089e5df817500c64f4a03ec5a904820a7c1a481fd132e40a43a583c701c601f20dac31f05ee06d210dc31f05ee331c15f41b582420afa099c4a30ad103e601c81b502dd00e601c861b02de0dec27e84c881df00dc1bd4039848605bc01c85c3009609040e3806703120e8c0f182830b52374c3a589eb057e2574090829c807303bc01c816e81e704cc4f4403986f613f430d8039174a1ac433f84610a0e3f7c19092eb01f20b5c7eb83d481df03bc025816f046a090c0e381890746078c0d188170e960afc0ff89eb01e507fe2d4895d05fe04840fe40f3857e090c4c18121069103be0b7815f06f6101c189839f242a011c1a29197009e0abc06587db09ee134407740e98626101c66c81ff0435014e14184d703aa0b0c9e983d70832105c25180f3050203a412d84f5209a10940fe8f6500a6387a0dac4d7036a089c27a84e5080605d400b840b027209f46ff8775096e0c8206bc49b01ae12dc31e42278f9e1f3410084f5002d08466e988470326165a0dac4d70402100c0da42018f9e1f3400b813f084a128c3b2913283b720642cb41d38d3e176c50f859682eb2efc0ba41b589ae06d425184b72262019403981cf827214820dacc090521064e3c982d109ae0b0c16f84a3226104ce4d881331c9106365c88c8d0aca12220a4c491172904ce28e80d789ba135c24d8528815f32044168139029102a66d484910632135c07f8c81105a04e41e793a309ca33cc2124097837e057a039c4910519012e14980a9009601cc11b8d2680e7080404b80730c32073a04bc24304820804141842f036a068c1ec8235102e02a4155804b03c633144f4892d062e04a4039820303a617ac06b921880970a4c025407d8e020162025c2430406025c30a81b503460904100828307b210bc40c818900e6073c2f380bf032612f40578691109227ac48889f90a660afc025807c815f01cc76884d30c2a179c0e781db0a4e04a48f080af0fb604cc71982750671025e0da81a30482080414183d9085e206405481e70146287c4f589e9122224b418b81290c5e06d40d1824105060f6403981cf002a149c2f384bd0316025c05f818d067a14ca0c1c4b70305080610180a900e64074898822683bf04e41e740a9840602a2090c393024102a6054867d0c4e012c40041bf82723202095c45f033502a6149862b0cfa02a42da825f03b63b4406b84d3019a04ac33e825f1da2134c06680d703b601942da862b03be2efc13a876f09ba374429392b123c104ae0e78065064244c413983cd09ba09c429e8528815304ac10181b50346090c120862b0cfa10ac0ef80bf01ae0a0ca0280a910320f641518533221a0804486412b836a068c0fe82ff03c6090c1a482410c56004433e823500ce205c4c18c2d13d624446c8899701c606fc270833f190204aa0dfc235102e260c4f483e113620a7c0c4874b17fe0af40df874500b1077e343901d03be44ca100cc4d040106d614981b4839f080c0e785e683a700546f48526839f080c0c985350bc9072e28f834083931d2c15f41b786fe09020dac20300e6114411b90a9228615949ed412d83fa0a0c14e90bc815b02b44398681025902b614982ab0486205c0d481c7033e1d3c0008705053e14fc05689eb13d233c44d88e49036a169c24d8491128a078c0f381cd036e1a4c76c85f7014e13ac0e941b589f606d40d18411039220ea0dac4fb033e1d3c00082930486205c05689e91362392428e801502524a0c10689eb122206a40e387050a7e11cc0da8283060607263ce816e836b24b414f826104ce3b7c001838307960f8c4bf40ad85260aac121881709f61d3c0cf8f411af24ebc0f18691084e126c294814d0ab61404181883b050610442498f55014602b40fe41a98d0a080c80e418f8e9e090c033836b1e0a27ac141895d0e960bfc15f900d03f9060e2698eea829b20cc41b82b10a52149c6069472829712f42944101803a0c84225822b071e0dba04cc4fd0e7e072c04c40f389461dca06ac3fb03aa3c940698017027e327a059c7ab00ce1ed406a819e804f001486840118022006200fc1a901e5004600f80d1000e07f40d182ff053e0eac0058379002200040338027031205bc1d1803703c602cc0e3808f0556225c0c189e8811f18bc13f8037008e06cc047847681670eac00f802702de00dc0f18011074600040688007008e07f40d182ff00160de40a5907506be257483882ab0d22277432a81b30c6a06d437a831520be03dc0c340278022019c0008235003e034400383ab008e07f40058379120e0b640e380b31ca635e432c89e9055631ec0d986350286009c18a905f226a113c15340b3920e011c0d1829f0166078c0f385a9036618d40a1805f044239f482f8065033e511c0b58469074102ce0d182ff053e00dc311819f01120aac0d98e7d004205b415240898e0a41b432c869b0d32277476e907108ae26a4222822f1955009e0d98221004302240134011803e03441d580470022002c1bc80210d22053432a80b3199e)))) (q (q (ReplayFast.packedGroup 6 0x25600e8243046e00340cf80430346012c0e382ab00fa00343a7801d046e090c32480af045901f66c8819f03c616a412e875909ce01f43a1874b012903760cf825f0021032600e8243046e00343d580430482028406440439032010c14140c9801a090c3d5824119ea07f4064842701af10bc1418319080605d420581de8193212412140a183461eec4208843015e0a0c1ec80a10fd211ea057c2cf014f144c27d91311cd5024e10c86da8087100c0ba8513059d00c6006801d046e00c2006c01d046e090c02581c70126067c053800d0e920afc07e8093033e000400e82410486019c11b8235014e010c3a482bf102e27a44d8820d13de26544f589110096071c388870505560a7c0fe8fe7015e01ec141829d025a099c13083cb11ca079406285cb08720bf419a81a2818b409416586571d8902be40b86990d3601ec141829d04ca3dbc1c440439ba60322006c2350e0a205c15581e303ce09347a085a9008627a4141829d001a0852053c16f0127031432480c5015e27c444e89ed137a0074121806700020aac1208349012600dc15f81b705da120436b87ee81270d2400e82ab0486019c05380af13d627b44de80c513e222746b080010096071c12080d7057e06dc17684810fde1b5404c80930e4e169c6ea40d7806e031605789ef132a27ac67889111ac227a405387110e5a00741218235102e019c000804b038e0aac1208237039a078c0f385a90d26409c81285f701be139c06281fd173a2b1c02180f908da0d2c75140438e2244bc0218655032103162d489b1102e0a7c07180eb09621d6c3fc870b06ee0d74233835b135e0ba42eb88c50e9a2a0c06240c980f60a0a053c72d003a090c11a881700ce000402583a3031202bc4f589e919e226c43ad875d0e960afc01b8817038e0aac14f81cd03c6079c2d486930bee251405381c5096102be11a801d0556090c033836b015219240f140a9869237b204bc49b012501ee897823f0a263202035c4dd09361552029c4d7093613740a6403386f2004482281b6804b04fc27a8526803b00741208243004a035c035819f0066014c1414033885e02a2006c00d056d00961218241003a00941a481fd012e067c3da807b0346004417f8749057e02a43c982111f4600cc4f581d907ae39da03dc025015e1e4c074807a815f025c0cf834904860074054c001046a205c0798982812f00e400e406b8c36118406e803a8073186c27e803880a7126c6d4403b89fa35b42cd4033907618ec392401d804a00740198379007601ac3c9807b061236847d1872303ea135431a804702264a5c0648122801b373c0fb8bd102d6364c640800c809f18140e88061022500ee019802500761e4c0f080e9057e0bdc0d1403b80660de400e80250486000411a806700a61f640cf804f03460bdc15f8635008e050c8988817063200ec16189e9190226c409c87330419013e18c8407068a025c0274033803a0094120824300660a0c03580a9033e1ed46e989eb12221e4c14184d70586031c1eb8c3d015e068a035c24304820a0c217804b038e078c2d48235130627a4035819f0e0a1d2476f830e80d701ac07cc121061100ce01281930486007401280530fb208d4025824100ce014c0cf8705102e000418c81e3038e1c4440e803b13d627a44f88d6106ca26c444e8e49041a1d2412d82bf0066068c07c8611008e050c89882c3037e0f4a07cc5a9053e1b4476c859d1af6175c2a180bf01860ca431a81bd08c606741758482815f3eac34440a989ae1e4c06382c30e463e8c74984d52176059c06e88010922143c13d8d6c80d70c440a481f10452163a01dc05309ae03fc99f93af0d22109c05782c3081244c42d184df0ad2140425c80731e9600ea029c0a900d50076012801d002210e40db401d804a1b4402582410486071c0f1834903fa0074141829d03b6014c11a80250f26090c0ed824109ae0b0c0638c3d03460c246d08fa31d26124431a8047050e059c0b0811f07b6149a063c5a309be04ca029c5a9053e260c02989eb13d227c40d18d911ede03ac44e8d5f01ca038c1ad843911b604f415f401d804a064c0fe83490096071c1218241053e0094368823500a600740d14053930627c444e85a9102e27a407589eb1b22244417f8433132e42cc1f0895d1d7a038c1ad83810e0a236c4798053034a37dc10b406b87860b0a00ec4d70626101c302809702be304c9248dff0f3a3294138801d0a7a109202cc305077500e624d84dd0c0d009601c80250c3605bc1bd84fd021e114c1b14025848600e402580f903b609040e381e3050616a40128dd313d601641bc80c706f601ac0b740c786f20624120804b053a00441bf895d03a618d402386fd177e067c08d876f0ee6107c28b8585018d046e01a825704b207cc470405981f200940f1804b038e16a40c481db0da201641bd812102dd016612082831ba627c444e89eb1b2210bc14f829d03fa30b44ae8c8503861bf438080e307762374029874b00b1014e172843102a6506a012c1e30312090407c81db00721eac3da87bb0f7a067c08d89eb044e0de410d81a304d6331c15f82ed004a2efc029426b8436068c1bc8d910096071c2d482830482076c14e81fd06fe074c4ae8047221a1c0c38080350116095c10290ce844f078c02581c70b520624113825f998e0dea113cd91053a) (q (ReplayFast.packedGroup 6 0x78c08c81fe809b001c0c4837b008627a401789dd1222246c14f803903c616a4361834d03fa0bfc7b0810b12ba0d1c38a8058805f003400380d1053e3ffc24792ab005e09041418039201a078c0fe8e130d86042c1a34043801a001c068829f18f632c40028fff0e1e123c16e828304820b2c01c900d03c607f42d482ff128a116c38a8304807b001c0bd402f800e1c3c16e82da805300340038243055603440f3814103c5008618082ff05063fcc0fe401f800e0fdc33180c319f1007629484b700e5001e003800d801a00744e68028803b00740148021057e00343a4819f0c0a0d2c0898061081d0076014801d00420afc3a4842c803b0a4c014802f0042007411a82430052068c00f81fd0022013401082bf0aae007c014802105420a6c190401f803e013c014401f852600a4010801f061100be010805e80530dec010c019005200840068043005e08d401e81fd031a068c00889cd009b0bfc40b81e3038e16a441f8711053e0aac0f381cd06d61a4c4f589e9189a0acc07280e31ede24b407583bd0cae196c05f82c9050601ec06c403d805e08d402181c7005200840f1800d009a067c0bb803d139a037c34982aa809b00bc11a8705001a00a402681a3005e019c01081e30086071c2d4883f139a079c0578f05050500be014800d005e008415587930086071c0f1806d03fa014c17380df1b420444391406d80521e4c053404385b200a60c48029001a0d3400c8189008601b40008235074601bc155802103c600341b589eb134a0e9402381a90c5e09fc7568065098a0bcc71c871e80df00840f381e3001a00640e385a9055620fc40b818f016a068a036c043001a01b477480b5008e06a4317827f01ee3ab45df806509a60bcc0f48151034d01b602180bb048607f401081e705561cb40c481e3053e00340e385a900a60b9c07180b50346004417f807505062064624843f00de27ac4f487030e020eec6c8892d06ba23bc6c488d700060af4036405380420aac0f1807519e2020c14140438c6a010a010c021031a093a010c021001a21cc029402185260034007824f019208d40d1800d0022035c03f83a5015a188c4838065035a05e40b6802080ff07f417f8243046a205c033800d174a308c1028099185a1c9c392879f00fd035e2da824f019218640a382a90f3e446a064c0d70192017e02f830881af0dec064c0d7006e05bc3c9800d0192241c1b340d786a609540b740bb801a219c05d407b80f600342008c81105606b409c8170819300341d2853b1076105424c82a4818b126c7c840af801a25ac09c8c8102760c0a02fc793001a017c1b384fb0145029e0068907008e3684391837109aa4a5a00fc00d12d60c6400f8139027e320418183670a2214341378273002e0b042798e7281470db425e852a814302d41bd401f801a112c2a6400f81ea028400f800f04a5028616a86230ad62e8204ac49b07ba01f2043c8191e9e36246e28307087e091a03ec14b0a4e04fc00b407580ea017e006840100be50140e7849080eb003428984fb177e019413b838c80bf0034200883b280a059425b84bd0ed20c84069854c8097080c0c14043801a0384209808680630e9402f4003800608bc6c4400d8526003200ec0a3050500561188490801b003400e823706ea0052014c745033d00560b7801d001a08dc1ba800d003a08dc121807d1032010c14187cf095a04fc01480c9002900a624882cf0a0a25c200ac01d04860a7c12082ab031202544f58cf100fa1fcc0068237008612b402581cd03c6071c4f78995014240946b0881905060b9c06f8015069224444f8889d0062068c3fa80111fc203144a681fd01c636448598ef1027e1cb40538075041e0ae4278802907ae12a42eb852106421832053c01d01420904155804b038e02544f78995053e0734006824300fa20641418237008627ac67881e305ce037c00a8349122227c444e803103461fd40088fe1018a36440fe90b31de21fcc0c48d611d864094256817305c60c7436c84e90caa0be465081c080fb028404a89eb122200c40c4801d001a1d3c11b807d015e029a064c3dd04a1029e0d1824104860a0c2178455045901f6050809513e222744f7899513d633c46c8891113d200c40d181890096071c00e82ab0482003412181cd03c640942d482e7204e1d6406f807d014e0d2421780150505029e256817301be16a449681a3053e029c00a828324463b7c369817d0e020df200ac4ad0f9a04fc10583191c3e0052053c1a3053e07f400882ff078e3f84086407d801a090412180d7003a003402581c700621cb406e80a1012a27c444e89eb034606241558241048601f4172847b09020f5c1ec819d0506100c0c281748143003400e823704861a440f3849b04a212b4021801d0556079c064809513e222744f4892d13d6244401881a303121cb402581c7048200343a7823701ba02bc1f6828301420c041ec92230a663f8419883b10182529204ac00d012a090400e82370486029c426884b084e0d241418319108a010c3e787cd002e04fc9938015879e0f5424891310ed613ec00a40a7801a025400e823704861a4406488471032010c14180a70401032600e82430482003411b842f015e0a0a050cb9f061102560c4801d0482003411b82430f561ed43de803101ba028406489eb012a035e21380d70691) (ReplayFast.packedGroup 6 0x23c6bc8e5313d627a433186611b2231ec07a8e5b05960ba41eb88d3012207f417f807101d603942e8835d01c602ac1ac817f025d024606d802b13aa0b340808e690e55022e00d805b009900c6006801b0062013202bc5a905fe0a7c047834711aa009409789dd13c6039406c870d0116015a038ce530cc2033a01cc00d0072006a031c2430346023c1848283004e0d340fe4003809a006c0068003012244d403182d100c2034c051818680c7024489a87971b8608840d880708007018c0f1801b0e5a090c0d1808f06120a0c11c8301000a246c4f480f31f12053403b830b11e6236404c81fd0782371400180870bea03644974099998e05dc11285e10959018e026801b001a1b4412181a3011e17bc031830905060ab404c81fc809b0dec006804d00350246267879509460b4416f401b8346090c01181c70036067c0b7800d011e0244297823501ae031c15b40d7833e1c140f185a9053e023c17f801f1e2a044407e8aa313d22774330869f0d3a042c07a82ca818f01a40fe40918346090c01181c700360244141819f02de003408982b68183133c3ca80c68123078c0cf829f011e0c0400283e513d203cc7c4814d023a2774488811106661c1c38480c10025018e26e808900c614ac3cb84b7097a034c087401b833e006c15b40898936137411080f10739006e011801b0019010e25b85288047067c15b802185b205ba006c02100461c4404982ab0486068c14f808f08e602240e3865901220c2406b81e303ce0034016889701ba07f417f8137003e00946d28042805b078c0478243005a068a06ec44b06321eac3d180b106320e3c77a8c9101de1e5425f40d7812e008204ecff306110246155808f0112071c32c802100461c4412181a3053e11cc04881e303ce073403c81fd05fe057c00f80dd088a111c0ab809d02920fd41714091806e0082044c02100b6008a03cc08f201a331c14187ab00f100860cf8021056d01761218d07011d010632a82030ae50086121819f0f6a008c38882ab0346023c01081e303ce225c0168091038d00b632c802c80430e94155808f029e071c32c8243033e1ed404980230346003c48381fd004e0a0c010853f0f16019476e81ad084e065a010c08f053e068c12182ab0046067c0a781c70042003c0fe87b5004e0a0c483801f074a1964049847300ba275c62680af015a035c21382db032e1e341fa81ad011204f40328041046a076473c405d803e19643da80f5004a426c16587eb01ae27ac6c8805d02d203fc34c831d042611141ab405d8d36017404e40d781ae001c0a08346829f0b64011414b871e06cc647813108f2012489a822b099e4a5c24881ca828f06e410b412b989a02b2087c3fd06da38d4039402581ea047c08782da802f00941a1801682270e940d982f10f2e370c11083ff00e1006e1d2801a81e71a7c221828a81e3126c19d40ef8896053a073ccc7173a0e4c7058e9481b7137c26a913522d600ac09c9329058102ce21e801709ea06ac078812a8147028c1104099800a27a448d8301087e009c07b82c5028d00f6047800513d224f41f283010482007c2178dd3007a11f407087c9033101f6101855c805300a40e3404f81ce1454032402b8896350a011c189004609040d1808f091e275c626874b057e05bc121802f04aa079c05d80af01b607f2011c2430556068c0c4808f053e00bc2e480ef03ce078c0b7837b0f0e0584141900d03fa00ac11a83a3001a0dac0a980230cba197c4f485af134a31ec0a580f300aa0b2c4a5804f02c500ae0b7808f03121e1c0f382430056080c0258321013227a463d806d06c20f5c32a807d1cda062c25684bd18120d5204cc04b064202640578113084e1eac3d181350166012c3b484c306a9058604783e507823e840fe842707164202077c0ef02dd00ae11187cf089a09f4015410b88b20c7422280ac800f001c0854157800e086209bc007026d02260038088819f001c0ab409d800e033a006c00d0139057e00381a082a7001c0c740eb800e03aa0a8c0070411053600386c2829700341d44149800e369a016c0070059051e00384d88283001c3e3413d800e0e9a09dc0070bb504ce0038436825b003411d4123801a0e4208fc00705b9046e00687e68233001c25a4113800e23da088c00706c9043e0038ffe821b001c90040ff800e32fa07ec00720e103e6003904c81ef001c7b040f5800e274a079c0070e1d03a60038bb481cb001c7b740e1800e328a06ec00705650366003895c81af001c73140d1800e384a064c007198902ee0038cf4815f001c42240ad800e211a053c00d058d02660038848812700340fc408f801a0342041c007076101fe0038bfe80f700343d44075800e207a037c0070eb901b6003882080c307541ca405f804a069a02cc43501f5014e25b8774809f001c0ee8715064e131c4a2404d805e0e9413f8477008e023c14280f1043a005a017c16f034600bc0da8011069a0dea017c293001a071c0688189005e013412083230e960afc01b8029839a00a2026c00d000e090c0c480d10f0e00bc0e382ab0cb2207c4f0899513ae31340d1847306f60d340fe82ff003e00dc021c00d000e03440e382ab0cb2079c0e68092805f00bc00881a306f60d340da402f85260034003837b0486071c0d1818901a2010c4f4802f13ba244402683230072))) (q (q (ReplayFast.packedGroup 6 0x24ac185807701062364479825b010e014c0348032801f0034007824300360d24024800d00ba003c013803d038e1244120803703fa090c02380230096275c4f08c4d132a02ec01486910c6a00742678221012208cca2391a28097023c00680270922017484d80750556195402f403d801a012c06682c1007a01640274049811e003400d8241001e00dc0c4805d05060a7404f83df218642dc4eb87ab03ce24ac041825b008e008c026877500a62f843b78049094601ac044807a80bb023c3bb878700ba062202bc72d001900960128056801b05bc0cf800d056d00a604781c70556196412181e303ce00a40e68475019100f61a48203048601cc160803c80e7023c10183d700823e84348808d00e50266047829f0cc2198c16d409592c6332a01ec0311bfe00f465285268117065405e405183da1244045400b801612441158050812301040188144811b14542808528804f00c4013821f24d1000e06a8002811733ec0014089847a000a042c54f000502060aa800280fb0dcc00140798696000a038c081000501ae065800280d319ec00140638b0e000a02ecc8d00050166235800280af045400140518f72000a026d4010005001600283f88093465c0014043881e000a020c405000500fe5188002807b327c001403b870a000a01cc311000500d61a2800280630c4c001402f87f6000a016c1f10005009e0f58002804b0e640014023873e000a010c39b0005007e1318002803702d400140198006002c248822b03e21cf473d8080802b000c1c280151729005e00187230ae21c92008c0a10005003e1228002801b10e4001400b972a000a002c32500070a4c0d18003000a0bdc15f80110036090a002c019011e000c19182410346002c41f8005001a003c00d82bf06120bb402d8029003e27a44f88c7b113a03a47e284830eee14bc213819d00c213d400b401f800609040478323000a20fc007800b001a006c02d8029038e0afc176830903c6068c14f813b029a04cc1a3802513c622747e28483084e067400181a3053e023c1208133027605341a3802513be26f44ee8d610636259c3688319107e029c005801f015e1a4400b852f0fde165402286f90c22152200bc319002e12b409f819b264e0f5401f84910ed61354775401f8f56005c033400f801a1c4400281e3107e000c12081a3053e023c005872d03fa0d2405c82971222364407d8433127a24ec63d8c4d01d2122c07a814d0266003a00bc3eb03f63abc1108491002d006e0058cc70f56006c07382828037000c12081a30492023a006c00503c6000c12081a3053e023c005872d03120b4c247837b13ba275c4888c4d02760534099832b11e200340fe840d028e25a2006c0030242002a002c83f000609040d1829f011e002c396800503fa0d242068297040a24446c8899701be0034388873d00b21eac095893a801b002c61c802e800b002c00682bf000a0a0c18c803a801f1e2c0ac8508800b000c12081a3011e001436f400d973e002e1498003001a023c14f81a304820c8c0cf824302de1ed4007800b03fa0d2417f82bb0172103412580271f360e5c2e78205046a0a0c32a81d9038e040c03e400f8486067c3da816f000609040d1800d00360de417b82bf0042003c0f180470c6a050c092801f13ae31346e980ad0506109c18c812d024e06bc03281f504b200d47cb401f811e000c12081c70646068c14f806d004a1ddc297801f13d2001414182d10166316c04640218346000c00d82f700420afa00dc243033e1ed4047874502de000c191824103460a7c00686d10046071c01e82830632006c0f18749056e00b44ee89df13ae278c48889bd189a22740999013015a053400f8427063a04b446d8963006214fc02881a5008e0e4c31a8483024e0b840d7890b04b100c602280310f1a0bac3f7403191ce0b6c75e80c301d900b6121800d0da2067c0d18003038e00f414187b5011e0904191816f053e01b407a811f004a1ddc29787ed0fd6007c168931b13de27c428e889d1f8a1174276869d0af9007e0999013029a0d1a00dc3190f6a006c4eb8c4d015a109c88f82b68037023c00183230482068c036848b0a5e195426e849b00861374044809500e60fac0f78ea6801f01ac006c0030486023c14f81a304820c8c0cf816f0f6a00340fe8349057602e47cd85a7017e173c32a81c718ea003a006c243033e1ed4155816f011e000c1918241001a071c014865902461a44062400d869e067c3da82ab011e000c19182f50019003e3da808f00060c8c0f3800d80821bb2001c00d001e02dc007800d000600441a6814b0611003e006819f02de000c0088069056d0036149800f0006004400682ab06f2068c12180930036078c03c830908960c640248c8f02624c341159297010a13fc08481071c59006e007800d00060044156809c801f062401780030022045c0e4400d8526067c155808f048605bc3da8745001a071c00781e303ce00b444b400f8006004400d800f0611006e0018ff30021003612187b505560034047824303c6225c4f48c7b09c2010402e400d800600447f982d90611000e149808b038e00c415f803903c6003400d82430006019c03183ad046a068c047804d0d3e1a740a581fd05fe054400f8056809b00e40f1808b038e16a4018801b009a090c001806700c60eb411a81a3053e) (ReplayFast.packedGroup 4 0xf5c1f9825b05de0154237890512960ad4134800901d606ec38f85cd0999004e001808f053e0004005800d0746062400781fd0486019c7aa843f13d20ebc76e8c0718f626c42a1810d07ce01fc1f480550596099c4c284c7079619940f181c70da20952007c003001a004c00780391b521244016822b03ae09e424a401386f60034090800d000600ec007844b005e403401c802b0aa202c47378092801f000c000808f0506090c033800f001a00e400a400fa1860902005c00304690006000800385260034001800f0062006c00580130f2a370c0208091027237fc2908063194a12443b483d0802700340078061027e00c400d872300fa1c9426f84d500ca00b404884910115000e006800f0062006c00187950f2e010a007c293011e0a7c141801b001e0afc121801903fa0a7421f801d048206dc1ef82ed0136054407c893f127a24ec12d8d9118f624b462682071abe3c2c4bf80e101ee037c1028129014a04740388013038e04d425480690ac5007600e800d0036003c060807d00f2010a00ec2ab003207f41218283001a023c00d805b012e071c0f18c49023227a200cc00d0032006e1bd800f852600340078051011e003c00d824105060f7c00f829d069207f4121805d047201b48619185216e27744eb87ab0f7a1eec0c08d91189a)) (q (ReplayFast.packedGroup 3 0x96c3b0806f0e16001c29f802101090016001808f053e002c0008011038e003401882a103c60eb4239824300ce396c6b3906d023e056c002828f052a004c3b0806f0e16001c4f689bd0fde15b45e18044800f003c0fe8243000e053406881050a49004e001800b0002003c0fe824300ce26d44d889ed13720534068810b01290036047800b00060034004800f048607f41418f5513d231ec72d83d7004a01e40108017006a00fc08d8721092202047718eea8023003402d80098006023c14f800b0002003c0fe824300ce06241d18013050600c40088241069202a476e8c0713d627a42a189a518f626c49c6810d00fe) (ReplayFast.packedGroup 2 0x149800b011e015c0018001000a09041218067001e0d2405489e918f6396c1f88edd0022071c04c89af0cb20aac8618283006227c444e89ed137a195405380090e2200cc3a682ed0fde120431a859502b9001600180010016002400680310542078c017824300ce00144ef89d7136a31346f68427079a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h45 h52 h56 h58 h59 h60 h64 h76 h100 h113 h120 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z3907,Z896,Z896⟩,Z1511,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3985,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1612 u64 64),Z2369⟩,⟨⟨(R u76 Z555 76),Z3521,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u57 Z1223 57),Z4076,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z701 7),Z3724,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1386,(R Z4165 u60 60),Z1386,Z1386⟩,(R u71 Z1991 71),Z2758⟩⟩,⟨⟨⟨Z35,(R (R Z3180 u58 58) u64 64),Z35,Z35⟩,⟨Z929,Z3925,Z929,Z929⟩,Z1531,(R u100 Z2257 100)⟩,⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,(R Z2404 u45 45)⟩,⟨⟨(R u76 Z576 76),Z3578,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1261 121),Z4095,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1855,Z2586⟩,⟨⟨Z755,Z3774,Z755,Z755⟩,Z1416,(R u100 Z2042 100),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3225,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z966 52),Z3947,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1549,Z2309⟩,⟨⟨Z431,Z3408,Z431,Z431⟩,⟨(R u7 Z1126 7),(R Z4039 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1684 65),Z2425⟩,⟨⟨Z625,Z3619,Z625,Z625⟩,⟨Z1307,Z4124,Z1307,Z1307⟩,(R u6 Z1912 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3832,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,(R u121 Z2106 121),Z2819⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3263 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3965,Z1013,Z1013⟩,Z1573,Z2346⟩,⟨⟨Z487,Z3473,Z487,Z487⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,(R u100 Z1733 100),(R Z2461 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3686,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1349,Z4142,Z1349,Z1349⟩,(R u70 Z1947 70),Z2724⟩,⟨⟨Z860,Z3878,Z860,Z860⟩,Z1486,Z2154,(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3101 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z3911,Z903,Z903⟩,Z1516,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3989,Z1057,Z1057⟩,Z1617,Z2377⟩,⟨⟨(R u76 Z560 76),Z3546,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u57 Z1231 57),(R Z4081 u45 45),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1827 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z714 71),Z3754,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u76 Z1404 76),(R u71 Z1999 71),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3929,Z937,Z937⟩,Z1535,Z2261⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),(R Z4009 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,Z2411⟩,⟨⟨Z580,Z3583,Z580,Z580⟩,⟨Z1275,Z4100,Z1275,Z1275⟩,Z1880,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z771 76),Z3787,(R u76 Z771 76),(R u76 Z771 76)⟩,(R u76 Z1420 76),(R u57 Z2067 57),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3234 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,Z3951,Z980,Z980⟩,Z1559,Z2320⟩,⟨⟨(R u76 Z448 76),Z3415,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1132,Z4043,Z1132,Z1132⟩,Z1701,Z2431⟩,⟨⟨(R u6 Z635 6),Z3635,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u122 122),(R Z4129 u60 60),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z814,Z3839,Z814,Z814⟩,Z1471,Z2117,Z2824⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3296,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3969,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1579,Z2356⟩,⟨⟨(R Z496 u12 12),Z3491,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u56 Z1176 56),Z4062,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1757,Z2471⟩,⟨⟨(R u70 Z674 70),Z3701,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1360,Z4147,Z1360,Z1360⟩,Z1952,Z2736⟩,⟨⟨Z872,Z3882,Z872,Z872⟩,Z1491,(R Z2167 u122 122),(R u56 (R u52 Z2866 52) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3106 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z3917,Z913,Z913⟩,Z1520,Z2223⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3327,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,Z2382⟩,⟨⟨(R u76 Z565 76),Z3566,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R u121 Z1246 121),Z4085,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R u100 Z1846 100) u116 116),Z2541⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1408,(R u71 Z2004 71),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3935,Z947,Z947⟩,Z1539,(R u76 Z2265 76)⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),Z2415⟩,⟨⟨Z609,Z3595,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4115,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1886,(R u52 Z2597 52)⟩,⟨⟨Z781,Z3803,Z781,Z781⟩,Z1450,(R u57 Z2080 57),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z999 u116 116),Z3957,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1564,(R Z2327 u125 125)⟩,⟨⟨Z454,Z3427,Z454,Z454⟩,⟨(R u71 Z1146 71),Z4048,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1720 100),Z2435⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1328,(R Z4133 u45 45),Z1328,Z1328⟩,(R u6 Z1925 6),Z2701⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),Z2130,Z2846⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3303,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z3975,Z1034,Z1034⟩,Z1586,Z2360⟩,⟨⟨(R u76 Z506 76),Z3501,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1194,Z4067,Z1194,Z1194⟩,(R Z1769 u36 36),Z2482⟩,⟨⟨Z682,Z3710,Z682,Z682⟩,⟨(R Z1371 u123 123),Z4152,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨Z880,Z3886,Z880,Z880⟩,Z1496,Z2177,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3118 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z3921 u45 45),Z924,Z924⟩,Z1526,(R u76 Z2253 76)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1629,Z2390⟩,⟨⟨(R u76 Z570 76),Z3572,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R u121 Z1255 121),Z4091,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R u100 Z1850 100) u116 116),Z2548⟩,⟨⟨(R u71 Z732 71),Z3764,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1412,(R u56 Z2019 56),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3941,Z951,Z951⟩,Z1544,(R u100 (R u76 Z2269 76) 100)⟩,⟨⟨(R u65 Z409 65),Z3388,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z4034,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),Z2420⟩,⟨⟨Z616,Z3613,Z616,Z616⟩,⟨(R Z1295 u58 58),(R Z4120 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1895,Z2639⟩,⟨⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1454,(R u121 Z2098 121),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3258 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1003 u116 116),(R Z3961 u45 45),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1569,Z2341⟩,⟨⟨(R u76 Z463 76),Z3446,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u71 Z1153 71),Z4053,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1725,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),(R Z4138 u45 45),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1940 70),Z2713⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,Z1482,(R Z2142 u58 58),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3312 u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z3981,Z1041,Z1041⟩,Z1601,Z2365⟩,⟨⟨Z516,Z3510,Z516,Z516⟩,⟨(R Z1214 u120 120),Z4071,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u100 Z1777 100),Z2486⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4157,Z1375,Z1375⟩,(R u7 Z1977 7),(R u56 Z2754 56)⟩,⟨⟨Z889,Z3901,Z889,Z889⟩,Z1502,Z2192,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3097,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z897,Z3908,Z897,Z897⟩,Z1512,Z2198⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3986,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1613 u64 64),Z2371⟩,⟨⟨(R u76 Z556 76),Z3522,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u57 Z1225 57),Z4077,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1400 u12 12) u60 60),(R Z4166 u60 60),(R (R Z1400 u12 12) u60 60),(R (R Z1400 u12 12) u60 60)⟩,(R u71 Z1993 71),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3181 u58 58) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3926,Z931,Z931⟩,Z1532,(R u100 (R u76 Z2258 76) 100)⟩,⟨⟨(R u1 Z377 1),Z3357,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,(R Z2406 u45 45)⟩,⟨⟨(R u76 Z577 76),Z3579,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1263,Z4096,Z1263,Z1263⟩,Z1858,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z760 u12 12),Z3776,(R Z760 u12 12),(R Z760 u12 12)⟩,(R u76 Z1417 76),(R u100 Z2048 100),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z969 52),Z3948,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1550,Z2311⟩,⟨⟨Z440,Z3410,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1687 u113 113),Z2427⟩,⟨⟨(R Z627 u69 69),Z3620,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4125,Z1312,Z1312⟩,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z808 1),Z3833,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R u121 Z2107 121),Z2820⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3291,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1017,Z3966,Z1017,Z1017⟩,Z1575,Z2348⟩,⟨⟨Z490,Z3479,Z490,Z490⟩,⟨Z1168,Z4058,Z1168,Z1168⟩,Z1736,Z2464⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1351,(R Z4144 u60 60),Z1351,Z1351⟩,(R u70 Z1949 70),Z2726⟩,⟨⟨Z863,Z3879,Z863,Z863⟩,Z1487,Z2161,(R u56 (R u52 Z2860 52) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3102 u116 116) u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3912,Z905,Z905⟩,Z1517,(R Z2220 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3323,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3990,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1618,Z2379⟩,⟨⟨(R u76 Z561 76),Z3547,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R u57 Z1232 57),Z4082,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1829 100),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u71 Z2000 71),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3198,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3930,Z939,Z939⟩,Z1536,(R u76 Z2262 76)⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R u70 Z1099 70),(R Z4010 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨Z583,Z3589,Z583,Z583⟩,⟨Z1277,Z4101,Z1277,Z1277⟩,Z1881,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u76 Z772 76),Z3789,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u76 Z1421 76),(R u57 Z2072 57),Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3235 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z983,Z3952,Z983,Z983⟩,Z1561,(R Z2323 u125 125)⟩,⟨⟨(R u76 Z450 76),Z3417,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1139 71),(R Z4045 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1710,Z2432⟩,⟨⟨(R u6 Z638 6),Z3641,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z4130,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1921 6),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1475,Z2121,Z2843⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3297,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z3970,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1581,Z2357⟩,⟨⟨(R u76 Z501 76),Z3495,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u56 Z1178 56),Z4063,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1760,Z2473⟩,⟨⟨(R u70 Z676 70),Z3703,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1362,Z4148,Z1362,Z1362⟩,Z1958,Z2742⟩,⟨⟨Z873,Z3883,Z873,Z873⟩,Z1492,(R Z2168 u122 122),(R u56 (R u52 Z2871 52) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3110 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z3918,Z916,Z916⟩,Z1522,Z2224⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3328,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1626,Z2387⟩,⟨⟨(R u76 Z566 76),Z3568,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R u121 Z1249 121),(R Z4087 u60 60),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1847 100),(R u52 Z2544 52)⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u76 Z1409 76),Z2005,Z2784⟩⟩,⟨⟨⟨Z88,(R (R Z3205 u122 122) u125 125),Z88,Z88⟩,⟨Z948,Z3936,Z948,Z948⟩,Z1540,(R u100 Z2266 100)⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,(R u1 Z1655 1),Z2416⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨(R Z1292 u58 58),Z4116,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1889,(R u52 Z2604 52)⟩,⟨⟨(R u76 Z784 76),Z3805,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1451,(R Z2086 u45 45),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1000 u116 116),Z3958,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1565,(R Z2328 u125 125)⟩,⟨⟨Z457,Z3441,Z457,Z457⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1721 100),Z2436⟩,⟨⟨(R u6 Z647 6),Z3651,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,(R Z4134 u45 45),Z1339,Z1339⟩,Z1926,Z2704⟩,⟨⟨(R u65 Z832 65),Z3866,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),(R Z2138 u58 58),Z2847⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3306,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z3976,Z1035,Z1035⟩,Z1587,Z2361⟩,⟨⟨(R u76 Z507 76),Z3505,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1200,(R Z4068 u45 45),Z1200,Z1200⟩,(R u100 Z1773 100),Z2483⟩,⟨⟨Z686,Z3713,Z686,Z686⟩,⟨(R Z1372 u123 123),Z4153,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1968 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z882,Z3895,Z882,Z882⟩,Z1497,Z2181,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3123 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,(R Z3922 u45 45),Z925,Z925⟩,Z1528,(R u100 Z2254 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1633,Z2392⟩,⟨⟨(R u76 Z572 76),Z3574,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R u121 Z1257 121),Z4092,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R u100 Z1851 100) u116 116),Z2551⟩,⟨⟨Z735,Z3765,Z735,Z735⟩,(R u76 Z1413 76),(R u56 Z2025 56),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3942,Z952,Z952⟩,Z1545,Z2304⟩,⟨⟨(R u65 Z411 65),Z3390,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),Z2421⟩,⟨⟨Z618,Z3614,Z618,Z618⟩,⟨Z1297,Z4121,Z1297,Z1297⟩,(R Z1900 u69 69),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3828,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1456,(R u121 Z2100 121),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3259 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,(R Z3962 u45 45),Z1004,Z1004⟩,Z1570,Z2342⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,⟨(R u71 Z1155 71),(R Z4054 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1727,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),(R Z4139 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1941 70),Z2721⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,Z1483,(R Z2143 u58 58),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3314 u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z3982,Z1043,Z1043⟩,(R Z1609 u64 64),Z2366⟩,⟨⟨Z519,Z3512,Z519,Z519⟩,⟨(R Z1215 u120 120),Z4072,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u100 Z1778 100),Z2487⟩,⟨⟨(R u7 Z695 7),Z3719,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,(R Z4159 u60 60),Z1376,Z1376⟩,(R u7 Z1978 7),(R u56 Z2755 56)⟩,⟨⟨Z892,Z3902,Z892,Z892⟩,Z1508,(R Z2193 u59 59),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3909,Z898,Z898⟩,Z1513,Z2214⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z3987,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1614,Z2372⟩,⟨⟨(R u76 Z557 76),Z3524,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1402,Z4167,Z1402,Z1402⟩,(R u71 Z1994 71),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3182 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3927,Z933,Z933⟩,Z1533,(R u76 Z2259 76)⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4005,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,Z2409⟩,⟨⟨(R u76 Z578 76),Z3581,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1269,Z4097,Z1269,Z1269⟩,(R (R Z1874 u5 5) u45 45),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z761 u12 12),Z3778,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u76 Z1418 76),(R Z2061 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z3232 u59 59) u64 64),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z972,Z3949,Z972,Z972⟩,Z1552,Z2313⟩,⟨⟨(R Z442 u12 12),Z3412,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,Z2429⟩,⟨⟨(R Z628 u69 69),Z3623,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z4126,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1915 6),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u1 Z809 1),Z3835,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1466,(R u121 Z2109 121),Z2821⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z3967,Z1019,Z1019⟩,Z1576,(R Z2351 u45 45)⟩,⟨⟨Z493,Z3488,Z493,Z493⟩,⟨(R u56 Z1172 56),(R Z4060 u60 60),(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1744,Z2467⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z4145,Z1353,Z1353⟩,(R u70 Z1950 70),Z2729⟩,⟨⟨Z868,Z3880,Z868,Z868⟩,Z1488,(R Z2164 u122 122),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3103 u116 116) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3913,Z907,Z907⟩,Z1518,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3324,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1620,Z2380⟩,⟨⟨(R u76 Z563 76),Z3563,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1832 100),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1406,(R u71 Z2002 71),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3199,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,(R Z3933 u60 60),Z942,Z942⟩,Z1537,(R u100 Z2263 100)⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2413⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3591,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1280,Z4113,Z1280,Z1280⟩,Z1883,Z2594⟩,⟨⟨(R u76 Z777 76),Z3793,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1428,(R u57 Z2074 57),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z991,Z3953,Z991,Z991⟩,Z1562,(R Z2325 u125 125)⟩,⟨⟨(R u76 Z451 76),Z3424,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1715 u36 36),Z2433⟩,⟨⟨(R u6 Z641 6),Z3642,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4131,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),(R (R u52 (R Z2671 u36 36) 52) u60 60)⟩,⟨⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1476 u125 125),Z2122,Z2844⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3300,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1028 u5 5),(R Z3973 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1584,Z2358⟩,⟨⟨(R u76 Z503 76),Z3498,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u56 Z1181 56),Z4064,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1763,Z2477⟩,⟨⟨(R u70 Z677 70),Z3707,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,(R Z4150 u60 60),Z1365,Z1365⟩,(R u7 Z1962 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z875,Z3884,Z875,Z875⟩,Z1493,(R Z2169 u122 122),(R u56 (R u52 Z2872 52) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3919,Z919,Z919⟩,Z1523,(R u100 Z2251 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),(R Z3997 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1627,Z2388⟩,⟨⟨(R u76 Z567 76),Z3569,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R u121 Z1251 121),Z4088,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R u100 Z1848 100) u116 116),(R u52 Z2545 52)⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,Z2011,Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z3937,Z949,Z949⟩,Z1541,(R u100 (R u76 Z2267 76) 100)⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4032,Z1110,Z1110⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨Z612,Z3602,Z612,Z612⟩,⟨(R Z1293 u58 58),Z4117,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1890,Z2607⟩,⟨⟨Z789,Z3806,Z789,Z789⟩,Z1452,(R u121 Z2093 121),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1001 u116 116),Z3959,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1566,Z2329⟩,⟨⟨(R u76 Z459 76),Z3443,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u71 Z1150 71),Z4050,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1722 100),Z2450⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1343,(R Z4135 u45 45),Z1343,Z1343⟩,(R u70 Z1935 70),Z2707⟩,⟨⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),(R Z2140 u58 58),Z2849⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3309,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z3977,Z1037,Z1037⟩,Z1590,Z2362⟩,⟨⟨(R u76 Z510 76),Z3506,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1212 u120 120),Z4069,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u100 Z1774 100),Z2484⟩,⟨⟨(R u7 Z688 7),Z3715,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),(R Z4155 u60 60),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1971 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z884,Z3896,Z884,Z884⟩,Z1499,Z2183,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3923,Z926,Z926⟩,Z1529,Z2255⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1634,Z2399⟩,⟨⟨(R u76 Z574 76),Z3575,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1258 121),(R Z4093 u45 45),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,(R u52 Z2554 52)⟩,⟨⟨Z739,Z3767,Z739,Z739⟩,Z1414,(R Z2033 u36 36),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z955 52),Z3945,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1546,Z2306⟩,⟨⟨Z417,Z3401,Z417,Z417⟩,⟨(R u7 Z1122 7),Z4037,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z619,Z3615,Z619,Z619⟩,⟨Z1303,Z4122,Z1303,Z1303⟩,(R Z1901 u69 69),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3829,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,(R u121 Z2102 121),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3260 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1006,Z3963,Z1006,Z1006⟩,Z1571,Z2343⟩,⟨⟨Z472,Z3470,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4055,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1730 100),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3672,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z4140,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),Z2722⟩,⟨⟨Z854,Z3876,Z854,Z854⟩,Z1484,Z2147,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3315 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z3983,Z1045,Z1045⟩,(R Z1610 u64 64),Z2367⟩,⟨⟨Z526,Z3517,Z526,Z526⟩,⟨Z1216,(R Z4074 u60 60),Z1216,Z1216⟩,(R u100 Z1780 100),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z697 7),Z3721,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,Z4160,Z1377,Z1377⟩,Z1979,(R u56 Z2756 56)⟩,⟨⟨Z894,Z3905,Z894,Z894⟩,Z1509,(R Z2194 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3910,Z900,Z900⟩,Z1514,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z3988,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1615,Z2374⟩,⟨⟨(R u76 Z558 76),Z3540,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R u57 Z1229 57),Z4080,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1826 100),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z706 7),Z3752,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,(R u71 Z1997 71),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3928,Z935,Z935⟩,Z1534,(R u100 Z2260 100)⟩,⟨⟨(R u1 Z382 1),Z3373,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,Z2410⟩,⟨⟨(R u76 Z579 76),Z3582,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1274,(R Z4099 u60 60),Z1274,Z1274⟩,Z1879,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z769,Z3786,Z769,Z769⟩,Z1419,Z2064,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z3233 u59 59) u64 64),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z978,Z3950,Z978,Z978⟩,Z1553,Z2315⟩,⟨⟨(R Z443 u12 12),Z3413,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1698,Z2430⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,⟨(R Z1318 u122 122),Z4127,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),(R u52 Z2651 52)⟩,⟨⟨(R u1 Z811 1),Z3837,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,Z2112,Z2823⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3294,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3968,Z1022,Z1022⟩,Z1578,(R Z2353 u45 45)⟩,⟨⟨(R Z495 u12 12),Z3489,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1174,Z4061,Z1174,Z1174⟩,Z1746,Z2469⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1356,Z4146,Z1356,Z1356⟩,(R u70 Z1951 70),Z2730⟩,⟨⟨Z870,Z3881,Z870,Z870⟩,Z1490,(R Z2166 u122 122),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3104 u116 116) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z3914,Z909,Z909⟩,Z1519,(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3325,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1622,Z2381⟩,⟨⟨(R u76 Z564 76),Z3564,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1834 100),Z2511⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u76 Z1407 76),(R u71 Z2003 71),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3200,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,(R Z3934 u60 60),Z945,Z945⟩,Z1538,(R u100 (R u76 Z2264 76) 100)⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),Z2414⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3593,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1281,(R Z4114 u45 45),Z1281,Z1281⟩,Z1884,(R u52 Z2595 52)⟩,⟨⟨(R u76 Z778 76),Z3794,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1433,(R u57 Z2078 57),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3237 u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3954,Z998,Z998⟩,Z1563,(R Z2326 u125 125)⟩,⟨⟨Z453,Z3425,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4047,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1716 u36 36),Z2434⟩,⟨⟨(R u6 Z642 6),Z3644,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,(R Z4132 u45 45),Z1322,Z1322⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨(R u65 Z826 65),Z3854,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1477 u125 125),Z2124,Z2845⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3302,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,(R Z3974 u60 60),Z1032,Z1032⟩,Z1585,Z2359⟩,⟨⟨(R u76 Z504 76),Z3500,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1184,Z4066,Z1184,Z1184⟩,(R Z1768 u36 36),Z2481⟩,⟨⟨(R u70 Z679 70),Z3708,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1370 u123 123),Z4151,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1965 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,Z1494,Z2170,(R (R u56 Z2883 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3116 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3920,Z921,Z921⟩,Z1525,Z2252⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),(R Z3998 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1628,Z2389⟩,⟨⟨(R u76 Z569 76),Z3570,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R u121 Z1252 121),Z4089,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R u100 Z1849 100) u116 116),Z2547⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u76 Z1411 76),(R u56 Z2014 56),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z3938,Z950,Z950⟩,Z1543,(R u76 Z2268 76)⟩,⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),Z4033,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,Z2419⟩,⟨⟨Z613,Z3611,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4118,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,Z1453,(R u121 Z2096 121),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3257,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1002 u116 116),Z3960,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1567,Z2340⟩,⟨⟨(R u76 Z460 76),Z3445,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1724,Z2453⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),(R (R Z4137 u45 45) u60 60),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1938 70),Z2709⟩,⟨⟨(R Z840 u113 113),Z3873,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1481,(R Z2141 u58 58),Z2850⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3311 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z3978,Z1039,Z1039⟩,Z1595,Z2363⟩,⟨⟨Z512,Z3509,Z512,Z512⟩,⟨(R Z1213 u120 120),Z4070,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u100 Z1775 100),Z2485⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1374 u123 123),Z4156,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1976 7),Z2753⟩,⟨⟨Z886,Z3897,Z886,Z886⟩,Z1500,(R Z2191 u59 59),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3179 u58 58) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3924,Z928,Z928⟩,Z1530,(R u76 Z2256 76)⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,Z2401⟩,⟨⟨(R u76 Z575 76),Z3577,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1260 121),Z4094,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1853,(R Z2566 u58 58)⟩,⟨⟨Z749,Z3773,Z749,Z749⟩,(R u76 Z1415 76),(R u100 Z2038 100),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z964 52),Z3946,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1547,Z2307⟩,⟨⟨Z421,Z3403,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4038,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1681 65),Z2424⟩,⟨⟨Z622,Z3616,Z622,Z622⟩,⟨Z1306,(R Z4123 u45 45),Z1306,Z1306⟩,Z1905,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3830,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1459,(R u121 Z2104 121),Z2817⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3262 u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z3964,Z1009,Z1009⟩,Z1572,Z2345⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,⟨Z1158,Z4056,Z1158,Z1158⟩,(R u100 Z1731 100),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3674,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1348 u59 59),Z4141,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1946 70),Z2723⟩,⟨⟨Z856,Z3877,Z856,Z856⟩,Z1485,Z2150,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3316 u120 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z3984,Z1048,Z1048⟩,(R Z1611 u64 64),Z2368⟩,⟨⟨(R u76 Z554 76),Z3519,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1220 57),Z4075,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z700 7),Z3722,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1380,Z4161,Z1380,Z1380⟩,(R u71 Z1988 71),(R u56 Z2757 56)⟩,⟨⟨Z895,Z3906,Z895,Z895⟩,Z1510,(R Z2195 u59 59),(R u121 Z2944 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
