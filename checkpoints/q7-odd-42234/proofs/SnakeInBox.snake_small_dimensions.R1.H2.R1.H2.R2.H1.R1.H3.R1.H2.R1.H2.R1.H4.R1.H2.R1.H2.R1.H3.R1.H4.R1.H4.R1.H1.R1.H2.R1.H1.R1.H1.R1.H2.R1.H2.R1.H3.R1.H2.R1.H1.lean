import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523726910) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 109963645616186) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 139103053766861)) (node (node (lf 647199) (lf 3162407) (lf 647199) (lf 647199)) (lf 129205167038635) (lf 8486466154191170060422) (lf 141302345474265)) (node (node (lf 100615582834835) (lf 14362001413) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 15906513101) (lf 16712016041)) (node (node (lf 14832378013) (lf 14630920282) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 47834259308566) (lf 140203773485263))) (node (node (node (lf 1089541) (lf 17249067233) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 136352864600136) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 401425) (lf 3195205) (lf 401425) (lf 401425)) (lf 4094009381) (lf 114912455614601) (lf 13060772241828601151522)) (node (node (lf 252219172996677640) (lf 17046683653) (lf 252219172996677640) (lf 252219172996677640)) (lf 846777897163456660) (lf 14027448519) (lf 130307900137643)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 104466222637210) (lf 119311441666201) (lf 15906513073))) (node (node (node (lf 1368199) (lf 3227913) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 58829979639883) (lf 495453140528414790)) (node (node (lf 50031738707987) (lf 14362001415) (lf 50031738707987) (lf 50031738707987)) (lf 104465886920854) (lf 123709085573321) (lf 130307900350669)) (node (node (lf 6509830169) (lf 117659019165736) (lf 6509830169) (lf 6509830169)) (lf 8389107765) (lf 423388948615282714) (lf 2040037))) (node (node (node (lf 630829) (lf 3162391) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 139653412798566) (lf 97318121808009) (lf 97318121808009)) (lf 56630687948871) (lf 9371950412022486253726)) (node (node (lf 99516339658901) (lf 139269) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 6107586579) (lf 69826438291535)) (node (node (lf 3422871587) (lf 126455917625396) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 6241869901) (lf 8389492796)))) (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 15302344762) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298414) (lf 1135030266232520908)) (node (node (lf 1433745) (lf 3162411) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 44535120453701) (lf 141302345441441)) (node (node (lf 118209782161559) (lf 15033171973) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 1867921) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 122610110881943) (lf 9372022478413690945710))) (node (node (node (lf 565253) (lf 1157564759124410592) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 123159664394326) (lf 100616656707747) (lf 100616656707747)) (lf 6644359235) (lf 69825364451415)) (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 119307817394325) (lf 10200743943) (lf 119307817394325) (lf 119307817394325)) (lf 279253966913945638) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 136904298930329) (lf 17248690353))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 128657893703776) (lf 57727649128485) (lf 57727649128485)) (lf 8412634141899923931268) (lf 140202833862863)) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 12175328519692063703115) (lf 495452590436827174)) (node (node (lf 102815008792731) (lf 15033171975) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 14027432137) (lf 16980484325)) (node (node (lf 123705863954585) (lf 126455112319016) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 122610379350219) (lf 1876149))) (node (node (node (lf 1679505) (lf 3326231) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113812943986883) (lf 53332622934096)) (node (node (lf 1237015) (lf 10200743941) (lf 1237015) (lf 1237015)) (lf 3288719401) (lf 5436448837) (lf 128108608659625)) (node (node (lf 2214830101) (lf 11274616849) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 6174687300) (lf 16040943847)) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (lf 8523341879) (lf 68725718605853) (lf 17249050845)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 138550948364346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228358177) (lf 1135030266232406172)) (node (node (lf 1695879) (lf 3309867) (lf 1695879) (lf 1695879)) (lf 1053944579064422562) (lf 468414498119122952) (lf 9445746397716005126304)) (node (node (lf 6715326495144419672198) (lf 15435874309) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 270246767524986916) (lf 6376005711) (lf 59930565173291)) (node (node (lf 4228128799) (lf 15704662122) (lf 4228128799) (lf 4228128799)) (lf 279256166205571098) (lf 122060287959190) (lf 17248936169))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 136353804124246) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 7969930299079227113608) (lf 15369543845)) (node (node (lf 7969714099905612644488) (lf 12080021511) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253416822489110) (lf 16040845519) (lf 68726792478797)) (node (node (lf 14966579351) (lf 128653061865496) (lf 14966579351) (lf 14966579351)) (lf 8389107771) (lf 1117012018962432152) (lf 1153052362329948336))) (node (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174995301750308872) (lf 15436906598) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1630279) (lf 122610245099679)) (node (node (lf 29139004497941) (lf 3309935) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 129206375243971) (lf 130857454854310)) (node (node (lf 120409073885339) (lf 15435874311) (lf 120409073885339) (lf 120409073885339)) (lf 8120639543) (lf 712787) (lf 16980484269)) (node (node (lf 1008894837821472912) (lf 139649252048936) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139100906021021) (lf 122060556427466) (lf 17249018073))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (lf 1400875) (lf 127007486189767) (lf 123710025212121)) (node (node (lf 47830836387863) (lf 12080021509) (lf 47830836387863) (lf 47830836387863)) (lf 11879702697) (lf 7315497029) (lf 136904835915977)) (node (node (lf 6241361941) (lf 12214255633) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 6174572564) (lf 17114718439)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 68725987057741) (lf 16980484317)))) (node (node (node (node (lf 1335443) (lf 17249067261) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 123158724870216) (lf 30239724216359) (lf 30239724216359)) (lf 34088618950688) (lf 69825498701915)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 119310502125765) (lf 6913024067)) (node (node (lf 18143619768341) (lf 16643981317) (lf 18143619768341) (lf 18143619768341)) (lf 270246767524872212) (lf 6375989319) (lf 495455339820105770)) (node (node (lf 6375596059) (lf 16912621692) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 123709622509769) (lf 17248936113))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 15302606938) (lf 127005875364007) (lf 127005875364007)) (lf 5167947843) (lf 105785658223678075989245982)) (node (node (lf 3422740499) (lf 3277149) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 8560262142083443753096) (lf 61029808365639)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168998) (lf 53331750412361) (lf 16980484331)) (node (node (lf 2214846489) (lf 98967321215016) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 52233044189259) (lf 811059))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (node (lf 101716705222823) (lf 17047519358) (lf 101716705222823) (lf 101716705222823)) (lf 56630151028807) (lf 140202699579551)) (node (node (lf 83417800140907063963435012) (lf 57349) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 129207314800843) (lf 130857387475110)) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 6107619411) (lf 61030076833871)) (node (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (lf 1135011022429847708) (lf 122060489179290) (lf 1153058409375531192))) (node (node (node (lf 385041) (lf 3277089) (lf 385041) (lf 385041)) (lf 102816082665643) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 84022336846697872777953286) (lf 12482723845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 14832738507) (lf 15638241481)) (node (node (lf 12684861595) (lf 13422960712) (lf 12684861595) (lf 12684861595)) (lf 833265998702641304) (lf 47834326425623) (lf 17114718383)) (node (node (lf 10773096719422698307588) (lf 128655075131446) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 105015911309487) (lf 105181121531399715726917660) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286727) (lf 8523595838) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 117660227125306) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 139103053766813)) (node (node (lf 647215) (lf 3211559) (lf 647215) (lf 647215)) (lf 102816082649251) (lf 8486466157489772093574) (lf 123709890961569)) (node (node (lf 118207768879251) (lf 14362386518) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 14832738501) (lf 15638012073)) (node (node (lf 12684861589) (lf 15033171985) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 51682885550102) (lf 140203773485231))) (node (node (node (lf 73733) (lf 17249050873) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 138551887888456) (lf 56628540203047) (lf 56628540203047)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 663569) (lf 3227973) (lf 663569) (lf 663569)) (lf 7315234853) (lf 128107668906183) (lf 15906709733)) (node (node (lf 119307280507029) (lf 17046741118) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 14966989007) (lf 131407411765419)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 136903762043033) (lf 17248886993))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 139652607492186) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 58829979607107) (lf 495453140528414758)) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 14027448521) (lf 130307900350637)) (node (node (lf 87046200935750735069642768) (lf 119858042454056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107757) (lf 423388948615217178) (lf 2039989))) (node (node (node (lf 9887797121271134814212) (lf 3211543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 136355146301546) (lf 128104447385737) (lf 128104447385737)) (lf 98530627489893313900199942) (lf 1843297)) (node (node (lf 810731505810817156) (lf 1187845) (lf 810731505810817156) (lf 810731505810817156)) (lf 16040583343) (lf 1679437) (lf 66527500509225)) (node (node (lf 2214830107) (lf 17046757502) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 6241804357) (lf 69826438291503)) (node (node (lf 6644097059) (lf 128654940913716) (lf 6644097059) (lf 6644097059)) (lf 8523341883) (lf 8389369947) (lf 8389361724)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 126456320278586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196298398) (lf 1008927827197264028)) (node (node (lf 1695889) (lf 3195179) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 44535120453641) (lf 9445746397716005191888)) (node (node (lf 118208171532435) (lf 15033475168) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834789) (lf 1695823) (lf 61030211084387)) (node (node (lf 1302559) (lf 15435874321) (lf 1302559) (lf 1302559)) (lf 2287666513556575436826) (lf 119311441649815) (lf 16040960233))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 15302574166) (lf 127004935774371) (lf 127004935774371)) (lf 3615931174303144902723) (lf 52232909938719)) (node (node (lf 1712273) (lf 3342663) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 128106595131529) (lf 15906676933)) (node (node (lf 119309428007061) (lf 10201653272) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913945622) (lf 16040714443) (lf 129758144315562)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 136903761928345) (lf 1153052362330144976))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750325284) (lf 136354475212896) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1026930679425286276) (lf 140202833862815)) (node (node (lf 1677893651) (lf 3342701) (lf 1677893651) (lf 1677893651)) (lf 4228243495) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 120407194837147) (lf 15033491552) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 15101206733) (lf 15906676941)) (node (node (lf 123705863938201) (lf 128654135607336) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 122610379350171) (lf 138555109966004))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 139654620758136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118210990497987) (lf 53332622934048)) (node (node (lf 30238247673875) (lf 10201636888) (lf 30238247673875) (lf 30238247673875)) (lf 3288703017) (lf 6241787981) (lf 16712016103)) (node (node (lf 4093911069) (lf 11275477032) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 6174687252) (lf 17114718443)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 6510321741) (lf 17249050813)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 4094042145) (lf 1826911)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 468418346611163144) (lf 9445746397715736690848)) (node (node (lf 7895918115861830975622) (lf 15436128358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 270246767524986900) (lf 7449747535) (lf 61030076801099)) (node (node (lf 6375612447) (lf 16643981329) (lf 6375612447) (lf 6375612447)) (lf 270248416591036442) (lf 118761685827734) (lf 16040927441))) (node (node (node (lf 1105927) (lf 3227907) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 138552827412566) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 12080701492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 8781650092566125297862) (lf 68726792478765)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 1117015867454455960) (lf 1153052362061512880))) (node (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 15705342058) (lf 97318121824421) (lf 97318121824421)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 1946361877) (lf 3252619) (lf 1946361877) (lf 1946361877)) (lf 11879702695) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 745555) (lf 9298226494919463764140)) (node (node (lf 1008894837687255184) (lf 100067638165556) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 851282596235411612) (lf 999920078253801626) (lf 17249018041))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (lf 58826892337187) (lf 127008023060679) (lf 123710025212113)) (node (node (lf 47832447000599) (lf 12080685108) (lf 47832447000599) (lf 47832447000599)) (lf 11879686313) (lf 7315628109) (lf 136904835915945)) (node (node (lf 6241624093) (lf 12215001142) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 1761367) (lf 16040911055)) (node (node (lf 29139809902627) (lf 123157516910646) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 68725987057693) (lf 16980484285)))) (node (node (node (node (lf 1597587) (lf 141304359002337) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 15302459464) (lf 56628003282983) (lf 56628003282983)) (lf 32989107322912) (lf 53332690034719)) (node (node (lf 1187857) (lf 3195187) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 128106595147973) (lf 6913024035)) (node (node (lf 252219172996694036) (lf 16644087928) (lf 252219172996694036) (lf 252219172996694036)) (lf 12685090997) (lf 7449731143) (lf 486447590205374506)) (node (node (lf 4228112407) (lf 17046683665) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 136904298930391) (lf 17248919785))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 126458467762266) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5167980613) (lf 123710025195735)) (node (node (lf 5570224147) (lf 3162463) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 1663051) (lf 61029808365607)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 104465954168982) (lf 53331750395977) (lf 15906726093)) (node (node (lf 6509830175) (lf 100066832859176) (lf 6509830175) (lf 6509830175)) (lf 68723570860061) (lf 52233044189211) (lf 679987))) (node (node (node (lf 630801) (lf 3178773) (lf 630801) (lf 630801)) (node (lf 97318121824393) (lf 128658296356966) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 8265145767599913156766)) (node (node (lf 86321931657363) (lf 1105925) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 129207314768067) (lf 1908841)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 5839151171) (lf 61030076833839)) (node (node (lf 3422855203) (lf 119858847760436) (lf 3422855203) (lf 3422855203)) (lf 1135011022027194524) (lf 1810525) (lf 2072701))) (node (node (node (lf 647185) (lf 3326241) (lf 647185) (lf 647185)) (lf 129204361732267) (lf 127008023109831) (lf 123710025179297)) (node (node (lf 84023517438318590189256710) (lf 12483338298) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 15906480331) (lf 15638241449)) (node (node (lf 14832345243) (lf 14362001425) (lf 14832345243) (lf 14832345243)) (lf 1116994424628740264) (lf 52232641372183) (lf 140203773485287)) (node (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 123709890977997) (lf 2089087))))) (node (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 119859250413626) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 139103322218701)) (node (node (lf 9961593105864873607174) (lf 3227943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 8486466157489704943750) (lf 141302345474257)) (node (node (lf 100615985504407) (lf 14630469637) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 15906480325) (lf 136904835670185)) (node (node (lf 14832345237) (lf 15033573472) (lf 14832345237) (lf 14832345237)) (lf 34638710399027) (lf 423386199232135190) (lf 140203773452495))) (node (node (node (lf 172037) (lf 17249050849) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 139651399532616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 119310502125705) (lf 15638241477)) (node (node (lf 101715631349911) (lf 1187847) (lf 101715631349911) (lf 101715631349911)) (lf 30239992635415) (lf 16040730831) (lf 130857723322570)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 136904298930377) (lf 17248886961))) (node (node (node (lf 1122313) (lf 3195149) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 15302656096) (lf 26940786663433) (lf 26940786663433)) (lf 125907840344261) (lf 140202833862871)) (node (node (lf 84672462880915) (lf 3309923) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 12175256455500821782594) (lf 468430992672604198)) (node (node (lf 10404368998033204142098) (lf 14630469639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655861) (lf 15101206735) (lf 139104127639757)) (node (node (lf 88521357631641) (lf 123156577386536) (lf 88521357631641) (lf 88521357631641)) (lf 8389107741) (lf 414381199000682522) (lf 2072805))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 138554169589866) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 810733704834072708) (lf 1089553) (lf 810733704834072708) (lf 810733704834072708)) (lf 8781505959783715651750) (lf 5167996997) (lf 15638257893)) (node (node (lf 1946378261) (lf 10200743953) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 6241804309) (lf 13503516619794991923246)) (node (node (lf 6644129827) (lf 136351522422836) (lf 6644129827) (lf 6644129827)) (lf 4228309039) (lf 6241869853) (lf 68726725247036)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 128655343566906) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 1135030266232520860)) (node (node (lf 1302663) (lf 3244331) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 468418346611163204) (lf 8302034753247350751392)) (node (node (lf 118209782145171) (lf 1867781) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834773) (lf 5436465227) (lf 61030211084331)) (node (node (lf 2214846491) (lf 15436226662) (lf 2214846491) (lf 2214846491)) (lf 279256166205636650) (lf 122609976533143) (lf 17248936173))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 128107668971721) (lf 15906676901)) (node (node (lf 101715631349897) (lf 11274616839) (lf 101715631349897) (lf 101715631349897)) (lf 252231819058266134) (lf 14966972615) (lf 130857655943338)) (node (node (lf 14966579355) (lf 15302066200) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 1117015867454570696) (lf 1153052362330144944))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174991453258285064) (lf 138553498501216) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1026932878448541828) (lf 122610245099727)) (node (node (lf 1946329107) (lf 3162479) (lf 1946329107) (lf 1946329107)) (lf 7449468967) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 1867783) (lf 102814874558611) (lf 102814874558611)) (lf 3825655849) (lf 15101206729) (lf 15906676909)) (node (node (lf 725166411895472272) (lf 136350717116456) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665309) (lf 121510733373595) (lf 2039929))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 139654889193596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520195) (lf 53332622835744)) (node (node (lf 47830433718291) (lf 11274616837) (lf 47830433718291) (lf 47830433718291)) (lf 11215841098488869093392) (lf 7315529805) (lf 15638257865)) (node (node (lf 6241394717) (lf 12080021521) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 5503483924) (lf 16040943823)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 8389402717) (lf 141304224653533)))) (node (node (node (node (lf 1335431) (lf 1153061708313116862) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 117661166649416) (lf 30239321546787) (lf 30239321546787)) (lf 34088887451696) (lf 53332690034775)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (lf 3288703019) (lf 468418346611146760) (lf 9445746396616225063072)) (node (node (lf 7896026205551422750854) (lf 15704342533) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 252230719546621972) (lf 6375989323) (lf 61030076801067)) (node (node (lf 2080595991) (lf 16644186232) (lf 2080595991) (lf 2080595991)) (lf 279255615845777434) (lf 999917878962077846) (lf 16040927409))) (node (node (node (lf 73735) (lf 3260675) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 139652339056726) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 5570207763) (lf 3211601) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 12214255623) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 1712209) (lf 1639370194860736556)) (node (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 1794139) (lf 1153051262549885104))) (node (node (node (lf 7379454313395251101828) (lf 3260687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 16644866168) (lf 101716168335525) (lf 101716168335525)) (lf 56629748359235) (lf 140202699612319)) (node (node (lf 3556974613) (lf 3187075) (lf 3556974613) (lf 3556974613)) (lf 12819243183) (lf 120410416439491) (lf 127558852591782)) (node (node (lf 120407194820755) (lf 15704342535) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 680003) (lf 1957999)) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 122060556427418) (lf 16712016089))) (node (node (node (lf 918828892453732484) (lf 3211553) (lf 918828892453732484) (lf 918828892453732484)) (lf 10994520702001000833058) (lf 118211393151171) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 12214255621) (lf 47832446984211) (lf 47832446984211)) (lf 797232803100295312) (lf 14027432139) (lf 128108608430249)) (node (node (lf 10805813403) (lf 12482723857) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 52232641470535) (lf 16040911023)) (node (node (lf 29140078338083) (lf 15302311990) (lf 29140078338083) (lf 29140078338083)) (lf 69823216672815) (lf 8389369933) (lf 16980353213)))) (node (node (node (node (lf 1597603) (lf 17249067257) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 126457259802696) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 53332690001999)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (lf 4094042157) (lf 110514274869385) (lf 7181459523)) (node (node (lf 252215324504653832) (lf 16912449541) (lf 252215324504653832) (lf 252215324504653832)) (lf 12416622757) (lf 7449862223) (lf 495454789460115498)) (node (node (lf 6375596055) (lf 17046839422) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 123709622509721) (lf 15906709713))) (node (node (node (lf 1122439) (lf 3178761) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 128657491050586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11953832472922519257092) (lf 123710025195727)) (node (node (lf 3422773267) (lf 3244383) (lf 3422773267) (lf 3422773267)) (lf 1433647) (lf 50032947060803) (lf 56631493189671)) (node (node (lf 50031738724379) (lf 13422362631) (lf 50031738724379) (lf 50031738724379)) (lf 101167352037526) (lf 12396576851988690042896) (lf 15906726061)) (node (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 51133398278171) (lf 6577340466))) (node (node (node (lf 630789) (lf 3227925) (lf 630789) (lf 630789)) (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 47834057990211) (lf 9371954918371161129118)) (node (node (lf 99516071190675) (lf 1089543) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 5839151123) (lf 69826438324303)) (node (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 6510321755) (lf 68726792364093))) (node (node (node (lf 385031) (lf 3178789) (lf 385031) (lf 385031)) (lf 102815948431523) (lf 7896134315035445444742) (lf 141302345490641)) (node (node (lf 84023517546408279781031942) (lf 13422362629) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187603) (lf 14027432133) (lf 128108474212521)) (node (node (lf 10805813397) (lf 14362484822) (lf 10805813397) (lf 10805813397)) (lf 1116994424628740248) (lf 51682885648454) (lf 131407411994831)) (node (node (lf 99517145063587) (lf 138550679928886) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 139103322218715) (lf 69826438225983))))) (node (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 123157785346106) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 139103322218653)) (node (node (lf 1302673) (lf 3309863) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 1646665) (lf 141302345474209)) (node (node (lf 118208171548823) (lf 14630821978) (lf 118208171548823) (lf 118208171548823)) (lf 92484965266054652776169490) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 14832607389) (lf 1867793) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 122610110881991) (lf 140203773452463))) (node (node (node (lf 303109) (lf 17249018081) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 119861129461846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570617411) (lf 52232909938767)) (node (node (lf 1319057) (lf 3162439) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 128107132035269) (lf 15638241445)) (node (node (lf 119309428007063) (lf 1105937) (lf 119309428007063) (lf 119309428007063)) (lf 34638307581975) (lf 13893198023) (lf 130857723322538)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 123709622395033) (lf 15638077617))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 126458870415456) (lf 57727649128487) (lf 57727649128487)) (lf 918844288368394372) (lf 123710025162911)) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 12175328513094859710530) (lf 495453140528185382)) (node (node (lf 87421711769747) (lf 14630838362) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813353) (lf 123709085556937) (lf 139104127639725)) (node (node (lf 123705863954589) (lf 15302197288) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810925) (lf 423388398255423514) (lf 2072757))) (node (node (node (lf 1417361) (lf 3277079) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 139653681234026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217821735768159698950) (lf 53332689952801)) (node (node (lf 810733705035423876) (lf 1187973) (lf 810733705035423876) (lf 810733705035423876)) (lf 1450033) (lf 7315497035) (lf 128108608659657)) (node (node (lf 6241361947) (lf 10201735192) (lf 6241361947) (lf 6241361947)) (lf 8120639513) (lf 6241689621) (lf 13503584176538181550126)) (node (node (lf 3615787041520735256611) (lf 138550545711156) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4228309023) (lf 68725718605901) (lf 17249050861)))) (node (node (node (node (lf 1335429) (lf 140754603065534) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 136351925076026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019320927797406) (lf 1135028616763637916)) (node (node (lf 1433735) (lf 3260715) (lf 1433735) (lf 1433735)) (lf 1053944579064430763) (lf 360328107062231048) (lf 9445746397716005191840)) (node (node (lf 118209782210711) (lf 1867909) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 5436465223) (lf 59930565173323)) (node (node (lf 2214846487) (lf 15704342545) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 122060287959238) (lf 16040960177))) (node (node (node (lf 1351813) (lf 3195139) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 128657222615126) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 11275395112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913847318) (lf 16040714439) (lf 1941613)) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 1117015867454570648) (lf 1071986469257216176))) (node (node (node (lf 110512261243017) (lf 3162383) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325256) (lf 139653010145376) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1026932878649892996) (lf 140202699612375)) (node (node (lf 3556941843) (lf 3285391) (lf 3556941843) (lf 3556941843)) (lf 7449600047) (lf 120410282221763) (lf 130857454854342)) (node (node (lf 120407060603027) (lf 1867911) (lf 120407060603027) (lf 120407060603027)) (lf 3825655833) (lf 8265082710607389065360) (lf 16980484301)) (node (node (lf 1008894837821505680) (lf 138549740404776) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021037) (lf 122610245001371) (lf 17249018089))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (lf 8560118009301034107016) (lf 118211393167559) (lf 53332488618016)) (node (node (lf 30238650343447) (lf 11275378728) (lf 30238650343447) (lf 30238650343447)) (lf 11879702701) (lf 6241755205) (lf 15638257833)) (node (node (lf 4093878293) (lf 12080783412) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 50583038361620) (lf 16040943791)) (node (node (lf 93469629776035) (lf 117659958689846) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 6510321693) (lf 141304224522429)))) (node (node (node (node (lf 1597575) (lf 140203706269886) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 119860189937736) (lf 56627600613411) (lf 56627600613411)) (lf 34088887451680) (lf 53332690034767)) (node (node (lf 1695919) (lf 3260721) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 114912455614661) (lf 7181492323)) (node (node (lf 1253401) (lf 15704563818) (lf 1253401) (lf 1253401)) (lf 270245118056103956) (lf 7449731147) (lf 495455339820105802)) (node (node (lf 4228112411) (lf 16912449553) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 122060220711062) (lf 17248936145))) (node (node (node (lf 188423) (lf 3293443) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 123159932829786) (lf 127005875298467) (lf 127005875298467)) (lf 4899512387) (lf 105785658228184424664121374)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 8560262142083443769480) (lf 61029942616103)) (node (node (lf 7969822190145161576584) (lf 12214919222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 44535523156041) (lf 15906726117)) (node (node (lf 1318945) (lf 139648178307096) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 52233044189267) (lf 811091))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 16913301628) (lf 92919941079177) (lf 92919941079177)) (lf 47834058006599) (lf 140202699579599)) (node (node (lf 3557007381) (lf 3219847) (lf 3557007381) (lf 3557007381)) (lf 16040468655) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 120409073901723) (lf 15704580202) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 679955) (lf 69826438324327)) (node (node (lf 2617548835) (lf 109963242962996) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 120960977551514) (lf 16711884985))) (node (node (node (lf 253969) (lf 3244321) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 47832447049751) (lf 12214902838) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 13758980293) (lf 16712016101)) (node (node (lf 10537361557) (lf 12483436602) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 52232641470487) (lf 17114718415)) (node (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 8389369885) (lf 139104127525053)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724199971) (lf 128656283091016) (lf 30239724199971) (lf 30239724199971)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 270353) (lf 3178821) (lf 270353) (lf 270353)) (lf 7315267629) (lf 119311039013063) (lf 7181459491)) (node (node (lf 252219172996694024) (lf 16912523388) (lf 252219172996694024) (lf 252219172996694024)) (lf 12685058213) (lf 14027448523) (lf 131407546245323)) (node (node (lf 6375858207) (lf 92369177608216) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 136903762043081) (lf 17248919729))) (node (node (node (lf 1237127) (lf 3211529) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 136354072559706) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 58829979623499) (lf 61029808136231)) (node (node (lf 50031738740763) (lf 13422878792) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 12396644407632502292496) (lf 139104127639781)) (node (node (lf 6509830173) (lf 109962437656616) (lf 6509830173) (lf 6509830173)) (lf 4094074909) (lf 423388948615282762) (lf 2072825))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 138553901154406) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 9371954918370892693662)) (node (node (lf 99516339626131) (lf 1106053) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 1053955576194228418) (lf 66527500754985)) (node (node (lf 981886983952621714) (lf 16912539772) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119913) (lf 6107586627) (lf 69826438324271)) (node (node (lf 2886000675) (lf 15302295604) (lf 2886000675) (lf 2886000675)) (lf 4228341815) (lf 68725987057755) (lf 8389492828))) (node (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 8486430125394151096454) (lf 123709890961617)) (node (node (lf 87421443301523) (lf 13422862408) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 14832771277) (lf 16712016073)) (node (node (lf 12684894365) (lf 14630469649) (lf 12684894365) (lf 12684894365)) (lf 1116994424628641944) (lf 51682885648406) (lf 131407411994799)) (node (node (lf 125905424130211) (lf 139650191573046) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 123709890977949) (lf 8523726942))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e561d487e297230edc3f14b878aa22e12418c5ed0fbd1f464cc8b910fa22654418897d0b3216744bc896713121f244b7836101aa2e1a5c9c82113392e1e3e4896f13222e4c39983c117020c4c2fb87bb172a15b2418cb910fa220c44bc85a712ce15445c3899513320c241b080d50f9615ac2b68b930fba10d4397831903e21be4359483197221f444ca85730cf2198c5c589911332238c04d808b0112021c034806700ca121c4c487c90b6225bc08b8b930e6620844ce83db07820d6c5c085e30bee26042ea85d109be006c00e873100c6056c1468845073e20c41ee88751006105c31981c2972b2494471809b087610dc2b3806306320c4c42181db05fa20b25c9c7c9150a25ba549c7550ffd20b64168a9297232e2c05580a70d22184c4cc80a900d2019c5c185e3130218fc4ce87ff0eaa1ec43d986a30ea52e3e3e4896e971b116c2be4b8b9332176c5c14b8992ce15445c28b8792de1f244c44b8581aa15aa5c1c9890f9225bc5c0c3c10fc52dfe06a831296fb02143b2885711822342456c8d511590f5e21784f708990f561eb806f07a92dee118826c96f308d436a4b778eea08d43684b5b88f62d6a5bac503088d2dce23c8b710d9e165c3ba8773021e02625b8c01d08f21b3c36a877504752dbe522859b14552db6281844c96d71dd43d94b69808e048224fc591093e165a551c60315452d9e295851f0f6520563bc881496cb169c3494b6388e21b3a5b0c54d0d292d7e239859296bb1bb43684b018c26123a575c34b16012b362a6868a80bb2b3402e8aeb06b623c2594c64308de165202ecb2900ba23c25adc7730d9d2d6637786d0969f084c36c4b2d88a21b62594cb2d0f8e247457f800111d216745944b2d8f8e247457f80e9165a2ca259bc3e910012cd610986d096532c244844acd959a24645948343068a23d457f800111d203a447188db0b462cd2566c919159a2bfe58b890095f31dac5614acd8f8623c400088e901d2009c01285a3159a2cdc57f4acd800223a43e188f1004e00941b98afe91fb187c24748e1804e009418c486187822b9a247c3e910050d5622d86c080032c5c000405d804e009418a87bb15f100060008acd12320d9c48080e9005200940118121036e07044848571165a2b3c2ed8599120a23f431d8b5a80032b3448c8367004a008c000892102420704410890880032b3448c836706aa2404074805d11c200a4012802300022364090818f038203f44848861105a22cc59685990cf223f42cb8451091e14fc289c5110a250d560748acd123203bc5ac83549177235445d435586aa24040148025004604840db81c112122d3c4908645165a16642b888fd0bb62d6e2cb869108a214d42474b4f804600941aa812103822be43dd8acf169d2c26014802516112d6656680ef12320d540148025004604840e089090ada2b3c3dd8b4f104224825a7c8e111b20fa440088030652147431a82cd10b3230c41dc08510762162585c3b7071d2b3658b890101d22d3c5858343166e2b3447a4b4f92022d3c585c59b1616242257fcaff11e92d3e0748b4f12012d5e1d483a0969f2d3c596890896ab10b423f47d38fa60cea5a9c7610ffd2d462288596969f009401181c102412d360ac83a696971d2c03a4b498c26200a5a3c7370f5d2b361a48acc951b1d3c5464b4584621b425a1c3fd07412d0630f8802967f195c59ec78510192cee23986ce96731d8c4004b3791c6236c59ac5910b260cf419d81b30a5a2cce16f80989663188c33685138a261ffa597c5990b212cb65678905165718ec2c84b2991e21f0c48c4b278eae1b22435c8d510d52c960d9840e9647166c2c84b21900614744004b1f8c8a204258ec085028a2144436c8d710d92c6e2be851b0ffd2c663148802962f00a40128b12962b192455e4b138aa215b2588c3b10fc52c3e3268b0d89b21762585c029004a1efc48e8b098bda15c2583c771101d2c1623c8596960708c419e4b01804e009457fc2f706292bf630c880295f719442cb4af9805200942b64af787560e3257ac37106792bce26d85d895e31dc44064aef86d60cf2576cadd11e12bae3e4890c95d3193c2cb4ae78bbe1f8a572c4590d812b8e1ee8340910b234c4424ae18dda1dc436b4adf85f22b76013802506292b6e3dd856c95b311842be851d0d812b5e228857c95ab11cc36a48a991a622a2569c6970f792b462ac862708c215f2567c029004a154c2b64acd8f8623c2447c8cf111d2b2e2a987bc958b14bc5624ac985121cb2563c7690e592b161718098958720744064ac18a56174255fc81910212af640c8abb8eee203255cc0f701ea2ade110822314fb29f40054ab58802196440b4ab390322032558c819101d2abe1d081b30ba92ab60ac85d4955703cc1954aa9843a0ca2553c819154b1dac4074aa38c0201d2550c3ff074d2a7e393872d057213ec03a4a9d8e721c9a54dc76b0e4d2a6603181c3108a235c43a4a9790a22a56031883110892a4e415800a9523136c3954a8f8016018c41588d510851d1e3a3884e951b1d4403a474791aa22ca3a2c7470e8a01d2545c4d91513194c2e84a8787de2002542c3c10fc12a0e239858e950313542194a7f873a175253ec085105e235c4284a7b90a2021253cc42f0e4929de1b7813694eb04242c94a7384621b52538c365137529be1a8835b13a5) (ReplayFast.packedGroup 6 0x2dce00b8b7296e3005c5b84ab9806e2ae255bc039156d312e0218c4a9827005c609482b804e20aa5d4c35917512c9e34b8b268e0b0ddc3824c498086312207dc03701f50bb605082ec8387027c0e141f9804e07e207ec03701f903e601b80f8844f00e4113422580720892231c03b08c5119e01d846688cb00ec232443d805210f2025c0230095012601180488a7f028c29f453d814614f2026c0230099036601280d8988302ac6204b478dca2d1a5aac04316a92dd60188b7496db00c45b644858086121223ec04308f9120602184808907010c241447f808611fa225c0310895015601e80548a9f02ac2a740e3805a038a072c02d01c90bd605482f4839b029c0e641d1814e0742028c03d00a1074e05381d280a700f40294ac580862b12088c03f0221044e01f8112847f010411f423b808208ea08ac03f0229111e018844681cf00b40734211805e08420e7c0a7039d08f6020823c889b00c4226444980621122227c031089d083e017820e841700bc105420d805e0832104c02f041131e60168c78985713dc61543d780620f5a660c59b0b1d21f60fe8203051920ae34c869b001607e441588d510f932fe0e08359082d32f60c38611197701cc1ed4cb989b2174265bc47b0db132d622d8c8a996713643be87249963013c25b4caf89b214ca656c349155532ae1fa88009927013c09c485184a61b42422cc970eba021442888d7108a324c399873100c532a613c82e4994f06b41d04ca58e761cf403a4ca385020e7a427c84f010932862668724993f0ab41464c9d8c7e204262bc45b18ad326e22d87f699330a8c1884c978be632561e487e299271f843ef83c9078e17c40314c91859e0b341944c8f87ee189440140d181a20f241894c8d82e20c4a425c0631182212a645c629191315642be4c87830a1a32280c7ad0a021eca417c82f0015321636380e9190711443ff86130b2d320607484510b29228e46988a298ff0b0c160832898fb0a1c1cf4c6d83e231b263dc3a9073d228646b88a08e0b1c142d587d898f303040bb80e498ef013c0974c7583da0e7a639c4510d9d31c63aa881698df088434d86c298db1cbc3594c6b8eae1ffa3a3c747010931a630c87fe98cf0a241cf4c658c261ffa631c64f102d31860ba83a098af315c3604c5f8e6e317639c87ca98b7177c3ef4c5989ae10ca62bc7b70b0131561d3839f02f22a7a5a5c74d1695229e46a88a698a708c419c440b846e0d02204c40b01261022628c45b0b0530862f98c210fc5313e1fb8c4d8c66200a625c47d0a4214bc3d74c4987f62b12303c2dd05191816302860700e9311e2ee861917a10f4e038807307a531160d9840c98870ec45064c418a02153a61fc34d187b0bfc61dc3df06512cce0208b3298731de41ff880e986f0bc43bc87b2986b10144084c3385f20bdc4f54c31880a19644084c2f92b60262616c1af0b2d213e46a884e985710bc26f48cd91aa23325e4c08501f2215446788668fa320645e487d098530be41884c2781d21602612c3fd06812fae05580a508a2116c5f54c238ed21b3a5a3c0ab01521da45a34b998ef620325c5cb99171530860b5866a983f1a5c3ab8bd6969f1d545a74c1d85ee0d2c1954c1b87ba200260cc451182f03a42cb4c158036030c5df4c13803611e4088859698231d543934c0f81860e82606c1c10cdd302e40c8af0981308ac3684c078eaa2002602c8210d25300e41389948fd30f741f187e8980315645c64bff80ca01a45cc860e97fb0f8c4004327864e1b1a5fdc32b15720ca2429c85301092fe622d858097ef1d543b88be5131a1b741aa4bf58d3e1ef25f9c7390fa12fc62ac861517952fbe37d896a97db006c0ac8bbe97d712c44bc4be981d20caa5f3c55917952f963b8876b131a1a5c4c84be38df226225efc3dd10052f6e39787de8fef1a5c360467185ee0c42330c4110cd5182e03480650cc219c4322864f0c1519c6338861300d201944ce87f70c1617245ef8bdb015202ac39c8be195261ec25edcbdb0e721e443924bdb95262f6a5efc991133a1ffc3aa8757131a2f6c5eec6e513112f6e05580a90f661fb43d74bd981aa0c525ebc21d0d852f5617b87bc8fef2674330863b1302154c33a86710c26176c05580a90b821ffc401813b0eaa0f741f1897707421fdc3d84bd3821204da338c66100d20194308863b0c1d198630985db0116021c338899d0cbe19842fe85cb1332200c3f183dd07c60ea43f4c3a112ed19c603480650ce2184431f860e8ce319c45e987d10fd22f225e7c551171919c64be85db014e02943388bcf178a031c098896701aa1f1c4b74bd392fa2f3c30985db130a029c0528bd112ce04c40638bc497a307043354bcf8c2603a44be8bcd8aa215fa5e5c0f30afd2f2605580a90ed61ce43d84bc78aa215a25e2c5510ad52f0e11b86d8978308dc36a4bbf89be17625dec4df0bad2eee3ab86c09773187c3ff4bb785fe0caa5dac45b0d892ece3ab86c29763156c4164baf87be0caa5d6c5550aae2a3a5d5c2ff0f792ea60de80d1023520be46b882e952f2a5c0424ba781e616025d2c2a10536106a5d1c2f706552e8638e871909ce13125cfc757166d2e760dd83e708312c4e06a8b1297370eac20b47d18fa22e663e28988972f0d6c17c83ab0621210e42180629707184c34847d18fa226144cc85ed1705)) (q (ReplayFast.packedGroup 6 0x369600a88c09b47005446f4aeb95d623d267fc5f119fd02ee2c1857d017603e26d0c0af0aba15fa6cfc75714b9367629c866c9b371c4413b4d99804a008c000811c9b2f30a41d98d9583e62a3a6c9c55d016e15fa6c5cd171b1636466be8a4e9b1f06443354d8d8f8229626c5cd1707c635f46c34d8990d6210a6c3c2f9076e1f841c688010e5e1c3413887550e4e29226c2c7c114892c6e3188b1a8a37146c2be4d838c622d4a6c0c7c1138d35fe1af82f9076e2e443f08d251852352418984f303e6033c2b28843108e20cc3de886b10aa1a740a28277072535f62f68b909aa7188c6a94d5f909e357c53d4d179a2e34ea6bdc0d3024135e63768b3a9aef35cc2b44d75909e29ec6938d751ae615aa6bac0d30196357e4218439105d34ae23986d89a2f34ac68b8a4d0f7e357a6b5c7571491357e4e28a4f14960f8c1ab8a45172e07cc4c189091292200440187490c2614741d58d5f0326105a68bcd2b1a2e35ac5364d738aaa155c4174d71909e29ec42988331086349c21c4d6f83da0a2a6b5c9cf06ae273c2da8d6b1adb347c5344d6b932e25741f18d69861e2e5a68bcd2b1a2e34b265fc3ab197d359e2a88a349aa30f7c4ff4d179aa2345a6b2c10916bd358e30f8bcc9aa30d5c6a84d61975a08dc2cb864d1a892d7e2d08b5e975b08dc23d8d448d4304ec2ea430f9006188c31288011a9207cc01382f91ac207dc0f9802705f217ac6938bad109629ec3de875f0ec60b243508423071a0c3c2b64d5f9a920be42da8d5f0bb635866ad8d610aaa15a421187bc9ac320d4419887110a6051416483949abf1fe42ea8d59875235626aec84f10a629ec4218d27087220cc6adc557019e15aa21cc555087215a26acc13b071d35462da83e310020eac4a986230c4a0be43e2894d130e35426abc2f90626033c4ac899319b70cac6488cdb01f535564b28929071e2c741c64d538a2619a26a8cd4906260e3c1c680cf1639353e13f87269a9b0eac6a5c1bb082d352617c83b51a8f035c1894d45802e004c0204d43808e093a6a0c71909ce1c7269fc04709292c761648b1c9a7b14a46154d3b93ce34e63e289de9a6f22cc29e4d2b9a5634d669a8a4c98cb1d546324d358f8a2912699c75f100134c621a856c9a5734ac697ca6d1a5b1f1452c4d2b92a618646914d298f8a28e2693c5ef0bd62a52692c35f07670be41d94d2394721f145204d218c32254a68fc7c114ad2eb60f981f7175934762ee85531709346e2aa8557105934664e78d178f8a271a68ac5611065344e20f84669a23262c4a88a969a1f1b8c50d4d0d808e342e0e0811e9a1312243344d0782121642682c69d1a07157c3de4d018436085c53e4cff8a7619a267ec7490f5533ee084833a87670ecc67cc1f7062133de29a866899eb17742b54cf390ba21ba678c3ef065533be297847c99db1b943674ceb87e60fc454b4ce9823219aa673c0e9067505060a08a8e99cb2174423476591a21d92671c0a3013e19b2670c6eb0d9d337e5228a2b0c2a28e24c0c981002e004c00a889c913f10f400588a4885310a4287856b0ad2033c24484e9113d337617c87bc99af335c0a148a7831e02dc0b18142913f10f444f88a7105a1a6c2324cdb90ca214a66cc9db0c2a276266bc86d14f533562a9857e99a70d941ad89b899a333441a9835f13a533464dc834b1375333e17f8328999b292c2ef8a3e9997195c32c80169993148c29684b6998f0f7c1d88414998b0a2462a4cc386d2011c1284bb385ba0b840f74235846a1b624b1cca50e49257e37686ce92b714b424249578d2e2eca4a5c94b12a70f8c401494f835a056a4a5c48f13d5251e1f788029287282c4fb82ff07de0e3249fc7910f361c9249dc1b1022901560528054926f29142ef8a389267043419d492f854e1c9a495c07102b5249e02180410db115e63de86c50af20cb248dc1eb1235247e26d8432855b1c94156872c92370aa4104401f9206007a48bc8f71265241e48f892e91df242c49548df9236249a46dc92311b5235e48b88d691ab23fc46a48d391e6234a467c8eb119d231e48988c6918b243c46248c191de2302457c8fb115d2276483889c8133239c04c489b91ca226a01ec02b007900ce46e8032912f008444b405580560152028c02b00a1014e0158052809702740254049813a0122026c09d0099012e01a804a809300d4024404d806a013204cc8df0131005e00b8098802b005404c40138026026200fc943003d24ce49b801e925f257c00f492b9296007a493c95b003d236e4b1801e91af255c00f48d5927e007a469c933003d233e495801e918f254c00f48c5929e007a460c92f003d22be49d801e913b251c00f489b924e007a047c08f003d0236046801e8087010c00f40418082007a01ec03d003d00ce019801e912f236c00f40918122007a01fc03f003d018e44e806280172274005487b913a21ea434c89d10d102164608084906f230441b4849919e212241cc8cf107120d646788349117233c44b483391a620ca43fc8d310fd2196469886490bb234c42e484191a62102183c8d7060d222646b88c69103235c457485791ae222a42ac8d51111213646a88808d432314350430791360c1a042c8570109212642a808480c721340314847908e018a41cc84900c5002e41c800a906f20dc0054835906a002a419c8330015) (ReplayFast.packedGroup 6 0xefc6a344eb8022003c00684eb07823a02489c8ff00221b6c36e89130ee21b3c23e8e6f8c9236c6410880c89d70c4c18880cf11ca237401084eb105e07cc0fa80491b6113ae4728021086e114c5e3848d092213ac73780489d0718c422b857c9c8b0034007801111ee0d141f48e5105ee0cac07b8e451d0339844834e4591ee0fa417b834511ca237401083c110022a145c08311164232442fa8e449b632a547298db097370d141ef8b9a81330b7404c8781051939fe44982ec91f70044007800d11ee15cc73e88eb05ee0d14184806d00d600b4015890f0f8a241c1ed83c11cfe04c4074811503520cac0d783a111f539fe73e88eb11ee0d14036806b0022003c00681b70392105c1ee83df07d222bc49183a1073e057431f881710220b74343828d1972026273ec8f7001a0044007834505ee398473989069cf7200c59088588a4b149404c4e7981aa048273bc2f7068a39ca73ac2dd074d39ce1e08b7e9ce31dd416c86d09cdf07dc54a4e6d8eba213a1fbc3f7065606744014e6b8162050a734c39f05b20a32733c3f701de0caa732c031005e1bec3594e6382760e82730c7c5121d397e47683469cbb10842624e5b81ee15fa72cc1570bb21c8c1d34e578c962042703c0d51c0d35361f08d4c9cab206c4064e5389d213ac5e3453791d6242c47288dd005a00ac01081b7038604c443988750b4e213c54a853711fd3946727841702da05a45e24e4f82e605bc5e24e4d8b421642725c72711ad39261db87e091f70f7c47d4e4798fe0bb2722c2a3152d390e1fa8c911001390614387269c7f0fa41944e3d8ed235e271dc7730da138e6016802b039206bc0974e37836e105a719c7791c6538d636786d50eea08ea719c777013138c61678a969c5f15445e547438356101a33dc1d3039a19ec0d288108e831d0c3a080749c5b087434c832d1c5703d44194e2980e201bc3a94e278dc21b12712c45b174d388e37f84b89c43117c2308a7c9c3f1cdc3d54e1d81aa15b270dc42d0909386607989b69c2f0e8415583a6858f0b1c0ef82749c2b0cac6ff83e7109d384e3dc83109c230ff41cf4e0f930a005400988ee9c1b17542ec818709f201d2705c03b152a3802704c0ef156d381e1db83129c0b195c3c288169c0706a40884e018a32067c53d4dff86560b2c1964dfd8ab6114c2c04dfb84620dc413540c981920bf418944b58dfa013c25a4df9802a005c01f4df78c5a2d4a6fac7690da137ce2ad882e9be318b43ff4def8c5228aa6f6c42d088d0a5e2a985c084ef0e340ec829704ed37ae0ee81f89bd3035408e470d871a1c344004de78bb62e426f2c86b0329378e1ac8b7e9bc3126c216844890b3216431a4ddf8862149c23e4ddd8c8e190c6a24ddb814e02ac6eccb8b0d21375e21d848c8c17375c05380ab0c161a526ebc0a701561a4a6eac03b006e1602025c83d009522fe4248a7b117e18d42a98a951b9310ec2f08568950716645414003800627746d68dc89ba71b043db857c9ba317cc1dd87e29b9f0a8c3f04dcd87721f826e5c7330fc137260018d3a9b8f0d8c6e2c1c10831370e23d85969b7f16846834d918d36085c3614003800636446df4dc19082211a6dfc00314b2000c3e28a6c9b7b154c2b44dbb88a636e26cdc0af01f5208e161824e8007000c4118d849ad335a40e141e583ca366a411cd7d10450d761ae8b7e9b73156c2be4d17826a04dc0be81ce9047000c68b88231a3d36de2a8857c9b5735241a3459f8b3e2a0a6c3c52709bd35fe6db85d08007000c6bf8d7d149535fe0018db9129224244c189c51b5616d46c383f307e235fa6dccd7d000536de0d685d69ad3212443c4d5784721b62689c233067132360238b3b8926344c24a4b1d843a333a476c2f911d9000e0018d3495bf1b9c59d434785f20c4c1c7838d019e066458e40038006254c30c894512fe270c51f83e315bd000e001834712a523b61da8c8c8fdb13cc54a43478c26176c17c85d502760f8c187c3ab071d000e001895305f21894311861f061e25a4476892d139a26ec66883ef150e356c66d8ccf192203545c28a7b062a075c6b9430f868e16d4124830f13f60fbc65f430f8c4618943f683f1061d0d1e124861f0c4618942da8d6913f60fbc1a38a870756355a6b4c2f907c62b7c01b8039066224d256fc35f1ad1000e56f80029aab0d8406a83ab06252b7e1f18cbe861f03541ae86230c4a0be43f6807d061e0c523f6c0d506ba0be46928adf062a07cc6ba8037006a0472001c003139a254c49688ed12d20be4312862307c6200466983ab1ab62e5c6a4838d03b20a5c1648d5e8007000c4a9466784e21c9a001cd1707c6200400182498146027c33740038eaa187c30982f900060ed46db838d071e29a44d98a3104e204ec08485d50bb2165c3f686010862149c39384de8007188c31285b505f2000c6ad83ab1aa9000e30f86230c4a0be41d58357082a105c1c6838f05d20bac33385b51ab60514438888f109230a401d8003006a00e44a0824904ee124c4ab893d1aca25426dbc35f1a9136be1dc87e105320e326c5c3f307e229ea68bcd8b1b5e345a678c2ff19e136d627a854e9b670ec40e084169b6310ec24a496f92de004c00b801511a536be4ee8dad8bda2c422ddc38f0b76200a6d5ca370bc62e420cac195016e05126d4c19b0322047a6d3c86d0289))) (q (q (ReplayFast.packedGroup 6 0x160e49280ab0152026c471845b171a160c6e987b70aba156c3aa87570ec2200c362899103361cdc6808bef0f5d2fae2b98beb1e071ad405580a501161b6c36e8eff12f12fae30f8985010e022404586291302029c30980ab0d1a15442fe89990bb618c431989250136238c2b4843517d615ac3ef87e302de13c41528a9514f61d8c36382cb10013c0629e866c9dff12dc70d84b89dfb021444382249df70ec44f54ef993d6284c60f8a0c9def0cf4744833a9deb0a243954ef387960f3403a4ef187fe1e0c40b4eef886e159c18c83130546076c17e8a8e9ddb19440aa85d49dd7141c0c380749a2b157c68a4ee98ee6190c2994cd78b8e16fc0cb816719ad3b9e3778ee5845e1b42771ccff0cd219ac29c816b152d3b864b980150026005c48b4edf8cca105a76ec8011642003c1628a7a9db7284461d89fc9db31bbc11d4ed78da21b3c236823700853b5673e830110653b4e03188cb0e692d3e1f78a87169e0ca2467c967002a005c00988ce9da30bdc1a283289c1b06fc2f7866a9b73107c6dc400d801a38326eec00d1bb937e60068df88e8300343a04bad801a2eb26a2c00d1a8935860068d60998b0034662408f801a023a4b1c00d12c50236006808c807f003401f4091801a0242020c00d0081010e0068042924f00344934b4b801a2d2a302c00d0c0931560068c54994b00346524a8d801a2a32551c00d154501d60068074953f003454f4745801a1d12767c6290ffd3b3627b84dc9d970b9c1344ec982f2056a763c2a905151f961e087e49d8b153437684b29d87160428c857e9d8306dc3484ebf801a010401f82f705f2245c61288ae921f043c19d400d801a243a720c77f1c8139863bd880e9a7f011c69f8e6109213af60d481129d771bbc5a24eb988b63ade2ac86150af93ad632885909d6711fc2cb4eb181e218ac5e64db18c7e36c2757c11f048a1062756c3c50bd21f8a755c2d9074d3aa608783409d4f035418c4e339c6608f2752c15b0ba938ce1708e329d37156474d4ea38eae2002750c53505ce1eba74fc2fb10593a7617384149d3718a42bf411b8382046a74cc5130a7d3a4e1f58e0a9d1b20f40244e8b8bda39cc3dd8b849ccb20844084e4b87da2a5a6fdc5590c2a15fa485c55117f1240e2f68bc691ff13643b6872491cb1bcc6fd45378aa21ef2018c1090b3a164a017c5510b0100ae2e880218a621c92008c7810ca6205a007c1910326200a006c011001e00343e087c5120e1f24469802b11ca00c4010802f1d1a231c749890b120615441e08e8b0d66399436d86f9118223fc22d8b8d0b0206740748e991c960d0419e83dd0702105420b8e51022e0bac17485370386123443a843b1529392e008800d001e231c109823d05c21b1416c86971c953a66008800f001a1f1448387c9005a234a74bc3fd1d2b205c3c888109217242c749c011001e00343e088df0f920d6c4694e8581aa2fa2485c011001a003c3e289070f92234c0158031005e0f0474586b31cca1be446088ff150a2e0427985f70bda178c485889d1d22233c06a835d01920c643dd8e85086e15b2748c1090b3a2caa747c3fd102d3a2e006800f00221f1448387c91d16234a746c011001e00343e289070f92234c018802f0dca1acc745c72f15093a2616f823c9d030ce41a08109070138e62ed87de85830b2c16048f383c2075c18842c185821052015c02b1c7223ca73ec3030aae1ef2730c50f0a7d14460e08bd10cde144429e4e45886e2a3a71cc7c9121d38de2f687e2970706dc5c14cf981e60cba63fc5e30fc52fa62a985e30ad52ebe1de8cf892470ef4188829b8536105236bc22f0dad244e3b8881691ef0efc0df841691d72e04483452585ee0d145d74457850e0e9a015ce6100550266423887f03f101b628c86c080d7075c0fc402b8056242c008800f001a241c016c5ed170100ae036806b061214941ed8c7f12460034008800f08ae007c3228e7d11d600ac48988f700da0044007800d07ba0f7c457839f0132205a015c59d005a00ac0e481070261244e47b82f7068a003400780110a4a241c73e88eb08ae007c5f483c10b3a00b4015891298ff003400780110a4a241c1e08e7d11d6115c00f859d11ee0bdc1a2802d00560fa419580e912251496292892318fe184c24788f698ff23dc292892307d20bdc1a28be918fd38ce16c872698ff39f4475800d0022003c22b801f0b3a1642473c2e3081d149673e88eb001a00440078457003e1674322881b101a20441718c7f11ce049408385250d25239e2ce88e7005a00ac098859503922b1263fce7d11d638e47194aa1850e2a8222bc4570f82243a489ce37026123ee2f18b8090ef086419444eb8782105222bc8f70ae6198c73e88eb05ee0d14008800f001a237c47d85a711fe391449189131a8e237422b83e518fe10640e1887510ee210427548dd85ee0d141f380f70655115e47b834505ee0044007800d11be15cc73e88eb11f6169c72289231226351c47f855111ca2374740883f14f6115c2be85810a2203d42468493087610dc024890f1d0a0c441e08e878f8a241a742c8e511ba00846cac1f71b293a0647b834505ee0044007800d11be15cc73e88eb11f6169c72289231226351c47f855111ca237401084eb107a210442784570afa160428880f5091a10ec21b8847105e0ef40fa83109a8f) (ReplayFast.packedGroup 6 0x19432c8ccb002a004c7708041007e0d025a7c2ff169d10a63db842897e70d845bf460d869e2fca304c60900e21832745c7b91da9388601d8e209a0300e46804e0785f2381a739c3671ce534464888d109c370d647394baf86ae2eba661c6e319852eee34b8bba9c2b1dd47734e0180763802701c77b0db1079614c81e49adf0b646b741b98a4e06e26edc1eb1d8d37660618e029b3b019400a8013002e231a5b1cb6316653516238895e99e7030c75e4b3380ca004c00b8015124d26264e6823114b926160328b328ce300546a2460b94da358c519408b886a1aca044c2ff15a5021e1a2867080cb01944c289890112021c04587c50f92182a656c7e30cd60a940078ee2980710bc2234bf78e661cc454b4beb87fa0ce25f2c10906da0cf25f1c0d919e6050a5eec62316a50a761f48ed084970a8414e824a976f1b943684b9383d6082a5c5c2890e4d2d761ef8bb6968f173c1d042c3882e106c16182ec933b0bdc196499981de047a4cac77116b926460748b02931b0bdc656497d9c46386c25b4979853e0a9420d497389e613b4337496b853a0bb2492c6231b39238e31287e987da200a3e8c3591d15182e4cc802d12dd160e30c848e837310c423f40ab82da105a054c3c105ee0c4a04dc803033615fa032c7d1133206e4032859d0b4e25f44bc8551014e019c04d40a7878a02962fb87e2813706e4032859d12fa1544054899d0fa22664305899516362e4c08b8663124a026c47180a5015620e454a884f10f23bbc74981c310022634162841906ca0d444b580a712e502ae1e1892501362c6c3f0884f0e660fac4c4899110022d1c3b1898c814b06e403285a712f216744be80a9133a182c4ca8b930fa2266408b86630136238c41e88731166210c0e1806906ca0d444b5804912e602944c680a78dde160a052c6dd08b63a64249406987861f8414f841a80cf17d421d856880cb02a44ce860b132a1f444cc81b90156029c0528089010e019c032808b00d225f45c58f0f0d1a260430985e30aa62f74247880312e604241b6813107b631e43f44bdd814e02945ee8138972702a44ce83ed0c1626545c988028c1706e42d488270c152e4e054899d03720224043808b0c6618bc4be8b8b1302167478740a9904202a25c7c351065d02a65c78beb171e2e4c05480ab0f621a8c4c44b938372182c2d389791bb6116c5c786db0eaa2f943604b8f9bb606e430585a9132a169c4bc80ab01522fdc3d949678dba1b020dcc1b90156029c4b386131bb1259e5c9899d03722e3c2a889670fa2266405580a7179625cc5f186910bb620441fe8f0897c72e4c4ce87d113320224043808b0c7e3c144c0829718fe04ec1d48b431e112e4e0dc860b171e15cc05580a9014e2e2c34886130ffe1d543d98b9317c616c25c9c6f713112e260f683a6837306e46014977869e0bdc5f941b992ce0d9c3e88999171217d42f185f7171e15444b38663124a026c471897712e603cc5e585811d862e4c1e180631086211c4618e150f723b5422f81b900fe0f9431b832f059a20020dcc09b124a238c4218e150602212c4438a951c1629ec19781b91d5e089a5c9c0f31d862f2c3e889990cc61f8404d88e317260a7c0318a9511863b5c31b81b907ce105a76bc92501360fa476e84169727249404d841507ca0fa41f3883b118618da4bbcb8f0aa22e4c4108b8f0fa226644b387cd010e02240458b890bc626042ed85510ae6249404d899d00d23c4433c85b11e2a3bbc7498a7b1002263416287550dda105476b83b1155a25da78ac9670fa226645c485f50bee026c044808711c6022c54a83c30fc20a8c4c487c91d4e25ba788c0f10c6615fa5c9cb1b1725146e28e851a9ddf249404d83eb07da29ea5c4cb89171d3a4e492809b1b0629ec718c3eb16712e3e4be8b8f132a209c7494b8f9312259c5c5897d0fa2266449280ab014e026c044808711c6022c5c785990d1a184c322863b133a26042f185530ad6034c2b48c7f0fbe0a5c2df87ff100613947184b8f92f2259c78887d113322e3c492809b11c60f0456d8b81150a10ec2fb8eee9c630a940cb85171c613c4e1d887e09e23259c1b08b8e97ff0f0c20a47d1904a1f425f9c3e915552f8626d85d08fa31f445f9860a94e71ba453947d197c21f443054be1933a2ffc05580a70d22184c0548be09e1f02ac0538f0f0d192ffe2fe8bfe9e1f18ec034897c95b70d845bf80d515b53c3614f841484bb0d0412e833a9e1705641d24f09962225da782c089010e022c2f685e3130a18fc4c04f0382b2175a749c59b0c15376e4be86451bb52fbe2f18b8497bb031c2b5458381520294118836f04d901a62c1898d17ba26242c1898d00d22fbc639c7ff0eaa1544639857c80d301a407485db014e0294044808701162f1406381310f92259c5c3896e80d33c0c2a8806912f2026c044808711c6022c3ff86290c3e2fbc2c08981130a176c2fe8569133210ec3ef87e310020a947278e929e073c0c2c18f049e0f04e409b80bf02293c163aa8551131a31cc2c04f038b062fae5ee898c80d3160c4c686ed17d602ac0528069096e12e4216844c97df02ac05386130c3e1a344c24beb8b06263405580a50dce12dc25c8451086a154405580a70afa184c30f89850d1a176c2b445838ae602ac0528f0317d626242c189790aa215f422886f9096d)) (q (ReplayFast.packedGroup 6 0x2d6c293852113b217443d58f7310511f9e62e872f1a723ce40b089e9159a3cb41ee8d39100618644ed861310021d543e58c5d0e5e34ac4ec86630fce06bc0d585970bb217540dc843109f2184426f8b75030a1c9c7a188d3051207ac4ea86b30dd2000a62ecacd106234ea566c16113d20f747968acd13b63d8c69c89e70f9620043ef87550bb63dbc0d589851ece31727b1cd390e5e3176796816113d20f74401861310021d543e58acd13b627743f38f39035e06ac62e85d50b2e3dcc4ec4f399e5a05844f483dd10021d543e5896f130a0b6c39389e31d462edc4f04c5d80ca024c0d585d90baa06e421885ff16ea17ec37284df00ea1acc39382811bb52b364ee87e713ae05844f483dd12da23c44988b190aa62c84400880313b218bc62e8f630b3a268479c8d3913ce2fa463f8067159a034c1528a7b00c63dc279ccf351a7531760b089e907ba200c3178b210fce275c4b688f112620af453d8d3b159b154c2f18be918fe019c3ef82a5119b05bc54a47e7919a31744ec8f691a5627740b089e907ba2c644ed8f2d1ee63dbc0d5896f130a0b6c7ba87cb1e721f9c5a48acc9e7305844f483dd1ed63ce27bac16113d20f747b3872713c63a8c4f086e70da13d9e7b386a30da227827b7cf6f0ba93dce032816113d20f7458c89db12da23c449885db0bfe17f42fd8bc700ea279c14988010fbe2c8440187e309e218cc727884300c6213c7b8c8cb0ebe1cd27b7c16113d23db61ee8b48919b23347b4c16113d20f7460348cd82c227a41ee8c5d13b22c644ed8f2d119a279c3e588030c263da43978f670d461f7c4f086d10bb62a744c24f699e5a05844f483dd119a200c30987cb18ba276469589dd0b4e2c644ed8f6913c63a8c4f086e70a9a1b443d589850d022a727b4c0651a5627740b089e907ba2c644ed87270e4a0b6c26d84d312de06bc0d585d50bfe039c03a80c504fe234a466cc5d13b234ac4ee816113d20f7458c89db0bfa3da47b589e30e4e0b6c4b788cd15393dae75189e10dda153441287aa9ed301940b089e907ba31744ec8b1913b634ac4ee85fd0fce200c30985d50a9a2a340ba86909ea305441d24d2b82c227a41ee8b4098bb34ac62e85a1134234ac2cc816113d20f744b781b3035e165c24f84730946278460381611e5a27941b389dd1ea21f147b388290f553d460b089e907ba3a8c4f18f2d0f961ce43d782e71b8934ae62e896f03663d4262ec16113d20f7417182df05b634ac4f08ea313c61c9c62e8f6782c227a41ee8ea30e6e278a62ec16113d20f7475189e31e5a31727b2c2d50f5d3d8e4b78f591ea306bc2c84f4f8e0612da7a5c75713c53cde0d98a9d83561752466c1b31e6d05860b089d507fa2a744e9416182c2233432989db13be1f144f38de5876231fa5f1c5dd17a12a761918161119a194c4ed865713b2156432489dd012e06cc3098407070615fc5e580f501ee38342ee856b17c60a5a466c161101606cc4b782db07fe275446689e30e4e1cbc7a88161036625bc16d880b119a2a744f148cd9a7605840d9896f07fe275410f89d305fe0f741d88f13071a1c447a587bc8a231cbc78941619a72058210fc405080625ba0b0c9e707ba3cb44f2896d11e20584171876b0ee21ddc4f189e112de100420289d513a60ec417f835115a62c447898daf071e0cac2798167108616f46f2416193ce0f74406882113ba05842008405043d05864f3880d104214440b0896e8a2327741ee840307fe087e4e989d505fe0ec4588838f0bb6177c09d8f4e82c3142c406882113ba279c3fd83dd1e5a27944b688f11262277c2f68b1113aa0ff44e9835102c2278c05387e30fbe0a943988843108e2a5443588ad119a22d47b185110f6e1eec2aa8d1b0652131410f81df04421d9c38e451190ba15a42b58f65000e10dc28880d89ecb3a2c194832b0f7a02bc0f1882c9ec7154c5f48e6b09861c3c74587bc9cd717142df81991cd505860328b1113aa25b447887370e4e1c9414082890976136426684d700ea234c4ed87df02c202b42a98c7f0b8a16fc2b482a50332050c2788d889ec3192455d4f5f8e061ed27aec2ef0f613d6e2a88baa9eb3190c323896e9eaf042c0464f55835e03124bec97d00ca09940284f5387e22ce27a8cf1313cd3d3e2ea89da8fab147c6da40ff81fe02323e7c7d50f9e1a2a7a6c2a705e902f605e81429e9715442a989d90c9e276a7a4c6eb1e7d3d1e5fe89d49e8b08ac1354f43821605540624f4184721b4279fc1b30da21b3c29689849e7b0ad41cf45858c66200c0cd85849e77254c4ea4f398e4e278a79bc63d12dd3cd62f187de9e67200c3ff85bf059e145c5be4f31891e27a2797c4db08f9388e71184b7085a2db2796c7c30f82277a795c9d505fe274a794c4f909bd3c9e30a86689e4b17642e8817b02b53c8e03786109e43030c0ad4f1f80ca2044763880c9b670d3c1ef8db29e3b01940098df88fa3278452387d1135d3c6e2f685e3146d3c661eb85d90ba205ec28186109e2f08b419c411b81aa0d6408d4f15839e07440be804f02693156032828718a93c460c183da9e0b100c7824f0f8cae3c263c0880c9e0b1e0c4074eef88de163a773c7bf1a3d3b5e0328015002e004c4834ed5903e2c7c032859b0c8a1644406858f1d8f06bc5624ebd85c219c2757c10f0b2119c603286709d27) (q (ReplayFast.packedGroup 6 0x289283cca6d14ca255c52f4b0b85f22c2a83bc6970d853e267c489c4a0eb154450150738df2111a838ca531456294450d906f88b62eea836ca631d462972835d0691001367e6cf8a62a0d3294c3ab8a50a0cf208434550658dfe1bdc22550638d4a418a829ca6d20a6293a802ca6b14da27a46699004a0c70f5c831505ba0b6297a831c3dd0ba2184c32990619006296282fc2f520bb20a43d8505b948e1984516505994da28cc30f8a4ca0af413c515505594a61a5c52850538bda15a2828ca310c3e292a827c61f148941362f68a44a0970bdc55443d187a201d2824c4fd088d411e55b8328a08b01d42698962a0871c9c39d8ca520833bcc7a8503f835e06a41d3503d833a047a81dc21b0eb61b0a7fcc0151ff140e60848596a06f1ec43d582d1054e1bec17a5035978e15a42a98a26a06707f47a24b658a9a2d92818c77b102d40be2c7859108f6041c78e41418dd21b4209ec13d02813f5e2398fd6a05b0b7c11d502b8cb2195c33850298c8a302a809c10107013f3e202864b102d201e0d683a7194e0aac1464805900e195c7e78809100a3a4c804c239068240242c682349fcf100c7c64fcf900e195c32c8771101e100c59948079f9e201c5784fcf80323fdc7e78403080a3fa27e7cff7102e1b3479c4807900e205c7e7840b201a165a403c403080a201c7f38fe9166602448099027866e1b62812c1090b3a165458f880d080a2b12811c86b028540863bc881695631de4558501f845a0d0280ec403080a005a80dc22d067d40663248e54a02f0ff455f500b9fee196480550158452401a809c01708ea332a56ac23115a94046202900f820a0cfa5acc77116b1403623c80429f9f043c7e7500b9fee195c0095009a00e0d0479c8fcf1ffa00fa803c4051d5140161e08416a00711ec62483f907f62cca800cebd0da93ffe36c87730eea00527fec4790db13fee16a87b09ff3004c00b88da853710dc416425185360bac1284d7b837a35ea7fbc10d0b2d3fd63778ec69fe71dcc3ba8f1c9fe31ecc3d582b305e93fbe43f88469fdb136c7bb4feb86d6314a7f4c47908f6004c0214fe7846e00547f2c785196d3f8e0bf81cc9fc3005c0098015003d3f7e1b58b029fbb1ddc75e4fdb96220e3c2ed86a0823b0da4023811c849b0da4023824c9fb31b4411c8b629faf1bd43694fd588063ba27e9c52108f93f4617a8c4a9f9f1e143c38f1c9f9b01542d681349997332c2cb468980aa04d409786890b593da63208f689f971dbc7e4c2f10f5d39b63af8e6c9baf394c6eb4fc79872203c3bb8f1c8cc3187c2f687e30cc22d027e2c5e30b893f0e3d2879b057533d62a98cf49f83084c10e8be513e93efe2ea85d102a2134c03a47ed87d21aec400416d878213ac20b8a8517020a7c76e816d0fd93ef61b9837100a1328e1e78ca29f77206c58f4fb986ce0d444d14f278bba3c9a677c6d119de1b527dbc3b107c62c447898417082a179c2f482a1152a3b722ddc3b705f216ec5c84285850a00527dac6d90da21b9c23e4fb38f0e203a7d8c7a30d1d3ebe3738b629f5b0f441e780749f5712fc54b4fa986ca2702786c80116422df2150c2a51e190a6e150829a842b0d3418082151c7d3e9e3b6876f00253bae4e386df14a101960328eea801b01940064ddd80ca37726fcc0651bf11d060328740975b01945d64d6180ca3582662c0651989258e0328962802b019400a401380ca004a00bc065002d332e0328cca969701945a54c4980ca3122302c0650c0932960328ca496e701945b94a8d80ca2a32551c06515450146032805080a701940294ac580ca2b1203ac06500e92a7e0328a9e9f4b3e8c52b87bf14a93e8e3e287c114d13e867968f9f93ca1f2452a4f9d8aaa155c55b4f9b80ca0e7c1d0828102a201d27ccc6ed0ee611c43694f9780ca19c40098017002a010c3694f958ee22654367847113092f4e1b78bd29f270dbc67d4f9186b203227c7c821163d368e03280171b4530be03286530caa30ba5d7c82f152a0bec5d74f8d901e3af41a04f8b9c4e1ee41964f8993e608745234ef380ca3bca7c3c18707b11d1603287450e4d3e162c785970b4204426d2c065002e3692763c065067a1b5476386d09f0714ac7c0c5d915d217447bfc17b1a553df605f81109ef70ffc1cf82dd102d329e0d98ca69ef33a2c4234c479472296462389ac9eef1cac39282dd05153dd603280150026005c4574bfb87be0d445fd4f7385b60a2a713c21d1c4d3dc6293843109b93dbe2ff85d49ed7007426b828c9ed3019426980751ecf17fc0a585d49ec71bcc3684ad58dea2b5279cc10d06813c860ff8bb29dd31e1c40b4d2b83523c82566cd391599317623d85451dd12b363f3816113d20f744f388030c262b3439787df0bb631744f18ea313c234ac23d852713b2174458c89da9a573cb40b089e907ba200462e89e31d46278456687550d9e1a8c3e54c5d93ce05844f48acd0e5e1f7c2ed83dd1006184c3f38c5d1972276a62ec9e7159a1cbc79a4acd82c227a41ee89e71006184c40087550fce25b44788acd13c61c9426c852713b62c6430c89d913ba163c2cc859d13ae26842a98f3518fe2fa40698067054a3b4a566cf2d02c227a41ee87e71d46278456689db163227645ad86e50f952b3679687cb1e5a05844f483dd10023a8c4f088030c261d543f386e50d9e) (ReplayFast.packedGroup 6 0x45ee4fa83e920d543ce1f489f48897438c87984a90d4a112a8b2ca6d14be28cc532906f144543ce352844b0dda1a9424d91651e06231477a90f30ba245e6309917794b245d683487fea2e71d5c5dc516d802a42445d982d30f6145ae00a8233212143ce35284350f8e45ac84090f3220145ae21a849b22ca3c0c352844b0e0642548b5906722b23c0c36d916ca2e341b48b7c3e913f545b682a890d130e29444e38a59118a28ac529910b20d207543ff85370c6602cc81d8e21177545ae77a88c4a2d3055c32085d2a123424400a50678c7e419a8b3c76b2089459635283d6a2c708e419c449b8936458c37f844aa2c71bdc24d50bfa17e28ca89ad13514bd327640f8c9ca2c328645148a471936292261fc21d187d457e3f183b1170227528aec3b1078227528adc1051e39456631d85d0a2af299c53089d1144a27fc51a86972275448e50689cb224627e28aaca63139a297460f89faa2a31ffc8a8875714be28b44818a46a2a329945178903149143f687e8a64a193004c864492b90064544495515385f22b4a8a8c7572291453e506895714154536061803e9aa335445094bb594ce298434b8bb4a29728442f68a06a0a7359c829514987c6282a8a3c1b1228d41468288a6aa28f06a42e9402b89b200aa891c2ff06a6448a8a2c28503dd008626c8020a2870d6c4f4514189b218f42e8449b8d4a126a89fc5d50bae194c6154d978d32365a5d7cbaf14f544f61bd812ea277116c713513984660d0289bc06f029e023c1454ce399c6260a85fc5ed1451422e84589d4846b2ccc11a89269c5f42fc4a98a3513fe38bc4db50bfa17e27aa05fc0bf007d44d62f68a46a2671c9416e872aa2630d2c1b089a2962728cc4f38b13136944be3c1912d84f61c9a883c155011942ce883822d06720d041b790b2a257205c2e891298a5630aa893c3e913d544961db8392a2470fbc5545121850a1c9a88ecd7f09a6024c88f85d503621904062911d20bd447e0a58155223a01d2809c3410672404c01f51198ba244642eb511d9a9e0232795ca3314be2e345114c3398663caa88dc7c7213d44660d680c096db1f1c001449b89362db488bca590c2644568819060a15f42bc3ff51138ffe2962888c2390681442e2b68551145542ae881880296db2db4855510387c6282287fc3e3142124ae1f18a0c893705dc24d8b6d1d2a2ac41eb86550ca624aa24dc44b0952129c8859103093643cc38190fea21f194c32a90d8a21b004c0ad510b8c7e20845b6868aa1ff43e4884843521fd44265088a69139e27f41a983df1639440e0bb8e950caa194c8818ab1220f19c4882cf1d0681440e22584a9093643cc21a8b6d07ae174431f910194ae43fe515904d178d43f671b8a48a1f31bb422550f18c7a14ca84ec2db05aa0aea0bbc6a502ed420e1ff8653002d418e140872a82ef05dc281844f0dda4274878842f085a425487c83dd20c617641ce8a91210543ee2998016a0c74274878842f085a425483190f987fe100400b865321ef1ddc29944498df61c0c224508793fe27a417b9086a1eb193c8798ac5101932be3298781195d43ce327858ea1e305dc871d0e316d943be0d78f1c901717244058724a1db0d4c55450d58036136c86a435d93a227a41ae89b6a1d717fc03a50e98aa228ca873c7550db1434606a836121a143965e38a32a13b1a9484e50e38df22dd2870c00321bf41d42b450dd835e06ac062808c963b28444fe8a5f163a273a86dcb1114113fee1718ffaa1b3005c00a90a6a1af1b6482a509d82ee2db484a83d707ba435c84e817716da0f5c00d90d5a1aa176286bc01b21aa17640d988091016194c7fd8016a1ab05ec0d5815aa1a70a0454d50cd8026433265cccb90025434617c8312a19f0b8c39241778d4a05da866cb4911b542e655690b90ba1432e00985291e05432600f88d5179e231a863cea314160be41db870d1c91431653289fd14be307c4e750c38b2e163c2d18dd8a18328cc52f8bcf14453be65058ef91379300e27b8c029b33366447450bfa0ea280c5e589a4861f0be418750bd942627a44db8a6b05f239ca85dc097080d42e6615842f01213d2e7a589e0a16f0d2c189467993ce28cc4c689b48cef19dc33c87b0a16b10b423e50b38186044a858ca65215f1d5c52f50ad894e13f42a750638c26418a83fcbcf1461418e1ee906082ef418c0bb907f07ba4274855c3d70ba141fe1eb907f151242a600b90a780262312852c35b068a27ea495c5d7002e004c495844ca1470be429b50a19432291c5e78a28a13f000c504417787ae427c2e840c1818205da84fc2d505c642543d883dd101242763099060a13728945309099979e28d284bc44b089e006c4955095894e13f4227509389fa1ec21ecc07100e60f62840c49b085a112a83ec3c113bd41ce2a787b0a0c7418c00e907d21021aa4849801502ae06cc2e98c2b09a641ca849c2df21230a0c0f7508f87fe100400a5081a0fa418c00e83d70896174437681b3002a0ffc840508d87321fe2840c3dd1dea420a83ed0810df241f2845ca0f17e62692844c2e305b61c9a843c9d114d627a41af89d114c22aa44ff507d803a11341eb807120f942168368a6aa10741ac52c5081803a111c03884f720fb41f483fc1b30356174a83ec01902b6175a83dc405080600520bbc17702b52ed651a8a61176a))))) (q (q (q (ReplayFast.packedGroup 6 0x25c3f18a79047a1e9c2538815868219d6074802e81cb176c7ae87e314f20ea43d380e4894f29e43f1915720ca129c8c1918081cb385c1cf81590b9a055c1548433073e09f413c80e511ae231c04888d51182404c34b845b1c4e3b82254c7c90df217ec2ff80750bb612a40dc87e314f219d43d3c3dd094e1a065c089e88ceb19d463d87e28cff2eec8c084a68ceb17640ac827d04f2010c23a839a895317ec2ff80750df600842c785970d0219fc2ce84a9035e3fec2078f1d021a0cdc3539185150200fa254c3810bb6385c0ac85cd1bb20ce4219803f172a31d2253d06510010e6e00b81570bb10086253839b0a060084376844e894f1b9401041778b1e16746094021804205dc74a86a50736140c01086750f4e17f46f0844f0952163c2ed844f0e0610d425347a78d4a0f5c1cd8503004219d455190630bfa113c2548de10b1e296482b91748ceb1a941cd8503089a006c22784a9212a0f5c0108f190bb217fc3d3867502b60684602467582ee0e6c28186a5089a008478c8de10f4e0f5c2ec81570cea208440a80168f4f0e6c28186a50042113c2548de10bb610d43d3858f20a5437e5e38a2a8f4f0e6c28186a5089e1c0c86f83d7089a008478c85ff00ea418c2ec8157003a12a484a8de10bb605dc21a8a5921c23bcc1cf82a901ca1e9c3c88693039a45ec1b68338a1c3438487250e387822792870cb8113bd437e1cd85030d4a008422784a91bc2163a072c0e5047942b61f18d50a12f015489e5093938228b451789ef043a41da829d0e51622437a654c16f108529e65c089e28f4f17640ab87a714f232a400b4f5d97022762717d0770d8e116c50f4a798a8a43c23d3c7a705de43ea46dc76b14f119d63bb88130f4614ca339d09311b512ae50089bf143a30fc4f64449949a10fe5888a0681cb0b6421f4021804203941cd85030d4a113c376917881cb0e6c07285fd154611243298655103242b400b87791eb9129e3e390e081cb0e6c28180e50c22061c2e5861302ee129c32786a514b20e8488a44a7894e03961cd85030bfe01d433986750892425c17787b10eaa1a9431f861322250086224801d00360e6c2e486130a0605dc21a8a79152200848998755212e43f400b86550362069c8298f7700de18447bb806f0ed21f143e3844f01ca12a42558703026208f41a08e2ea0a71954309828115461ffc8294449a1c60e6e224839b085e174287ec64d0ca2005a84bc63d0c82005a77ac5ed13e5253e2f68a48873711242178ef507361bfc37b801b129d41b60018a10929f113c038894f0bad3bd61cd86eb0dee1124217802b1afe3bd48bc4fb18c2645d277ac6530936005a734c53714550e6e224842f0736174227ecfb10d190e6e224842f00360e6c27e85d71afe00ac76487f90d4a425c30988190dda45da549ca0f07c641b227ec4fd1525310e62190fc95270e6c3529116925724ac3ff439b889210bc1cd8d7f02ee2a4c3298ab1002d2a4e224913f00e610bc1cd86a5212a00ac6bf842d003a05dc54986ef1cd23bd43ba86d905a61fac3d84ef58fd63bd2734c7f90f2239a436c513f8d4a113c3768a92a1271ffc401875723010e6e1cd84fd8c9e18fc253c6a5086a440221fc2d305750e6e224842f005635fc2eb861302ee129c3c887a5087e1b9427e839b105218f400b82e50472424a27ec43f0dda1b943c8842d003a05dc1cf844f00e60a3416c86d88887123c4fa443f82a2184c22186a50f9610fc779444382ee110c52c839f0886184c27e843f887e20a431d911d94a2286c87ccbcf145513f6309843509fa01d2832cf4b0eae0f0452f46a9943e296c5e78a2e89fb09e400b864d0c7a4542221c4350d52110c8c88075002e09e47e144a7889210bc01585d702a235fc216817715261bbc83284a71de60f2c27e8ef50eea1ec416986d8a127424c52c4a7186a229c2849d0f320c13bd600b82f5168d129e1cf8ef505a2129a77ac01d1dea0a32832c6a50f953bd600b8b47054e0e7a5d9c279073d2d1e29185310f612a4e224842f00561a948bc48db891e27e2253c27905ba424c03a402b9afe00ac89980168937207461c444b8eb62a5a224d0650936112c46d84a7089213dc88744a791b605dc24d844b17662d1c35290f90e0e129c5494b479dea173c8be4a93a21e13dc7d68a9320d62312549d10f0b9e0e9c14082870e4601d40c188c5223a432a46dc44b093605dc6338bb30896126c0bb88db0ed62d1c39248db8c26236c27b8f9a91b73c0c3928a9311b5443e2eb839b0e5541ae32a81591542432a5d9c6a50896126c7df82810baa055c2e884d902ee0e7c55682b5118a33145d980149a7b1dac40b444b9a7a184c87c844b0d4a45da69ed0f90896126c69e86a502ee1b6c8c6827d073e0ad452c917520d6084c8c2506ba0aa296483587fd0d86294285cc55115a5112e24d913f02ae34f4352844b02ee42e4329910f15620052887d13f02a2443c141839f07b601cc22650b982ee44aa69ed0f9093642e43098d3d1e06231c46b919318d6236a8c9c49b0d4a42e469e8f03011e443a8c8c6130c9a18f48a89052a31f2e343db86c4a31b17442ea84f702a201d28c5c3e913f146263098ff9091e3b8287cc6e521f137ce53d855d1be5461e29685310db1461613e81eea307326c8bf518187d227da8bfca1d173e27b28bec289074d) (ReplayFast.packedGroup 6 0x274c60f89b8918f231c351c6a314b5231e89186a387c6431a005c6a300151a9e8b78a6a894f231c511423f88020ff41ff80131b45039626f8f02803f1be437d800b094e1a9c3e4801f07ba0ffc1fe8401047e401407288df0ca629fc0f7401f80421b6c74a86530caa007c50c801521220a0c63a83a702a20f6a50cc6530c9e120c82983a90c7e193c329861307b601c40a8818302fe0e9c2eb828d09be0b6400d8a19068203a45e681d583aa28ca50cc6131276425c3e8c6a90fa228647b78db7217d414e1cf83a1051a05642e786898866023a00fc63f0c9e194c24186550c2601cc70b854f02b231e42e78433003e09f40f7916b22da0e7c109837b12761a241d486a90fa21a5c3628a199f1207543f1845b118f17b450c401f803e234c46b88c71d7e42e2802d0cb1559237e46f80171dc236746d28f1d11ae2354021869715d244ec00f4da387ba0ffc20080e491bf237c54440e59dc236746d18da501ca25ba253c6fb0016176c35387c9094e372c65e900507ba0ff45668b810f4d412e3298abaa00b0e842e58e94894f01cc066863f10423a544068c3907ba0ff420087930eee45b45f68017094d3e26511845b14653dbe3f18a5f139e288c4fe86971c4d002e3e2800a89fb056427e8aac9e7b17542e88151099e01d272cc159155a385c1d085d91b96061c27c86109b1f385c00683a0895b1a44256868e8fa31f4452f400b8df61be400588ff1a22363c7fc8a61144a39643098651213139663e488ff1a223fe40ab8f3d1cb217541d08e17030e411279ec3dd07f6421a6c7cd8f00161be437d86131a223cf41408289047a3dbc3208651194e43041d48d1111fe1f8c3ff85db0eaa443c269854f20bd3dbe47f8d111e7a0a2400b8f1d219a0f741a091889e7b31943934e818026368a6c7c7c90016344447f86f90df61b6c6c78e810316055c2ea85d90bb6134c26d8f3d123a265c52f89cf1446279c51990e508b62f142a8802f1ab610dc0638f2b1d0603a468080c520b21b1c4838f691ebb1d546a74f3d8bb61f8c1d48f9b1e472e045664e819b3a19c400a80171e3a004c7f088c111aa116c2a88b8d0c3e383c74087550e4e3b8e1408eb39b963efa740c8010d8e0f7410e8de18682245a63ed08918f9372e2fd90ea9b1f1be460288ff1a221a040ab85d90372163c2cb81070b6534468448a78995b3cf41044c0591fe30141ee908910021a043aa81af0e4a31ee0dc8596980b29e434081571cb23dbc70b904494f31dbc62a4681802e3c74759400b8d021be451286fb14ce002c53086132132298436d89d10d2e40ec53689611242266c309863b149e17b43f187df0cd61ccc0dd8ee28d031f2453c800b0c261be434087ff10061aa452f8a1d13c228b4167875d0aa22f34033819b180a17dc6888c0f878e372a602cbc50fc6035c1e38d108d031a043ff4a798df2002c309863b0f9229e25fbc3c70fc52ed63998a8e94f31ffc4018ce3059e3d2c53c875712a2244452f8a47108a44d46c74a7990061ffc1678ce312aa24545328a1f149217b4656883091bf1354048467f89aa005a066c0731e45002e36d86fb0df2033400587c922ca19fc41bc275149d19fe5da916520b6075433f87fd0d031d5c354467f977245820ead0bf1eb9002e06686f90df61b6c00585d1097606e43e483830b2e163c2d9810903aa293c5368275805a27a20ead1710cfe460486286730ffa067c8c5869722fe2eec4ab871d0e2e00ec22c84551f120b2c0ef829904ea2c24448808511be20da005c0cd0df21bec01086db0f92176c005868114d9002e2ed8829001607541ee867f14d22e044f2467f99a630120eaccbd07420e7c0bd861100e613fc81b82dd051a31d4740400ba2aa32f42ed8cd3218a30143398a790fc61f7c1ee91810ffa067c34b917f0cfe1cc44ab803b08a2116422a8f890596165c5848c0f0b6a0e841cf85cd04e210cc38e803f098a0754458883b0016237e73e897089fb176427c8ef307420e9416d828c819b033437c86fb11be1f2436d8bb507ba13f25dad08519a630144cd892112c2298453389d1176a28945368a3513d2359c80280a70d2e2b6410d8a8500ce2e340c9884f0542210a27ec4fd18f624644ac899314ba29a453189e5210a28c41f683eb1b06029c5fb8a8489fb1b6c8ab8bb5042613f263dc6db19a6301463d84fd0426378452f8a5b13c228b454287330e62029c2a883ed07d62c6c6884de192ae28bc35487fd1c5d13f619c83410702049c09284fc98f7334c602867323021ff48498e2f2306287c4fc87ed06a930164008f4b180a3a8c4c58951122205b452f4c05931e255448a816d14c9237e3e480cd0baa055c37c915903722ab437d86db0b2e163c074859d0702044435388df04260ce41ce83f903de3c7426a803e91bf237c52e8a6b12ae298a46fcc0513a228944f488df136d301660289e312ae2782602cc0512ae287c4e588df136130164e48a1d135e237e06a811c8f4f297c4e78a6913fa03944f344a9856a0f6a253c8d3122e231c46f88c101cb0d4c82540cd8bf617fc03a82930bb6198c37c86fb0db6039448e895d132e297c53289cf14da288c34b8757215e45942b98bbb20763644751845508b238041f6882f1ae622fc066856a81cb1b6c01086fb0df217ec2ff80750bb612a43e48f5d01ca11442408483003a)) (q (ReplayFast.packedGroup 6 0x19a4152876309da2aa2444c9c70cc6153460f894d130e1c241b289530ffe28243b08763014e200c1ee83ed14f6213c44488731f360ea477987e10fc6277c2fa873503ee25e418c80d50385307e39d80210661304629e866e91bf0f143f148cd8fbe176c7df48a39de63e6a2bac28100e90f263ee856a86631cec26985fb0a1102ae1e280ab0fc50c7601d80390d89017e309800b060e1c1c52889c700be068488d821b8e72085c14083cf15223c2c4628c6711fe34441d281ab0029085e5518fbe83431ce42fe88250a9a1fe4256868b02fe169c2ea81a10399017e52b87cb129a261c48686db042e1edc718805f148a4134311862510621f8c2b4856b14f60a9427888cc80bf38c434d86990f6e16d410d805f0c26142c5908d830a3a14641ee8a2b0d8e1664109821d13ea163c79c8b2b067211ac021810f063a451210dc7b90c26062c007819f0c6606744008a2b0eaa1aec2cc833113ea0d9420b858f07622cac237846b1412043401f82852085017e331894d130e2434243885910a621242ba88a3106621e402f8061087a15b406581c306ca01a210bc94d130e243438484870db60f24522904d20ae187c311862510621f8c152821b0ec602144298a7b119222a439a821709e235da10dc94d130e24346c886c304363f046ba89ac87930d942da86db090e24344c3894d0cc60f2440087631642237c58e857497ff134c2844b1d85d62ffa46fc8010ec62c84331894d130e184c2da8a2b10b2166400788df083227d4748858f135a11443628245032515d64a68987121a15d450cc5f5178e13c43ef43c98ffa067c6c886c30d82086c28c8e0110b222846b98e2108be1ef40598bc5143215b2052c3c901492aa60318a95116e29ec29e800f0cd92a4e1548b9294ff029c7254307860e002c52948df843a1b14640832e8aeb18cc53d8a95084f17dc72787e2842f002410b84630d890c1e005830714a10e1628c8575084e118a183c8df0f8e002c4e388df0e0e1b6c2da8309090e295c4a68987121a1d5c82a87ff177640ec60f8d911d461464700819f114235cc42987bd115229fc1838e21070a38dc42c4a7f94ae001c05984630ae62f148858a198bea10f246fc00b14a6002c46f8a50937f169c4cfc1a102ea07324c5c54d0b321a2a46fc00b0e0e1b6c46f4943858e1c7246fcea307ba2eec228895704261d5c3ff861320aa45ec46f858f067216841c048df8eae24344c389c713be28ac29b85510ffe0bf458d863312ae2eec22f8d00902b271c5eb89f48d4303a408f44a386ca0d9c4cf449194161d5c50643f38c821752005c7c500150fc63508b0a8203040401f435d8b2e128c2c8432782f6176205ac45b064e315a005c00b016a1f245368a130df2289437d89d114d629844b08921133627a400182f9076e0d7c1f883131a920d740678e911ace1ef40338d9687e327444f4835f142629844ff821d1aa2333a05ac7c901690ece0a785d4816b002c05a873707660fc453443bb907622dc1dd43f193ca283c17c83b707c60ed61c6880104e230421d9c00b016a1cdc47f86f90df61b6c1d94193833a064a1d9c5b50922237c4a183b31316254452f89c913c20edc5c883e306be20044018b211cbd0ece19185b5076624b44b489cf137e26e44e083b717220be46c183b50eaa1c9c13889bb07261ff46c5816718a221b40ca43b588b620041aa86c707e20fcc34d8efc87672ff43aa87610ec61c9c13883e31006286440a82f906be0ecc4dd8aed071a0e544ae8997144628cc1da819908b6375c54b481593ae2b344ec845b102928660f68e3293770edc17c838c928716d45fe87550e4e09c44dd8a5f13c20edc4a149bb97fa33443b08a19125a25a44e789b913760edc1f78dab128d28666688c3307c62aa41c689d3076e2c7246fc8f9127225d45088a01141626f44ea8a0306be116c46f90750afa1ff40b648df86be360c22d835518ae1ffc36387b90d32067468080af07820c4a411c69b1c5912462da8573092225744cb8a5f1422273c51189e720da0f8c1af8663163a3a444da80471002200c590876310b2003c81e44918922208c4f08a0b076e0be40018e91118f2fcc4d748238922208c001863b17fa1d5439284db03723fdc2cb810f224200fa411c9d510461d54393872509b606e4463863b22962e02463cff70b2e22bc0878284904727544de835f14021ffc40088232296457a411c19f12ea24e42b985b50cc63a444d280470d462164289845909251a8e10d882289231a8c2488a0a8d473344001863b17fa1d5439281b90b1e165c2ce80e91bb233c42ea8de713a512466198cd10ae624e44ba89bd13d6087455483f7065a0fd40748c850eaa1d84392884909b606e4433859315f6165c890863b115e16cc056811701f5064e0c9811e8777124424984e90a7d0ee61098338816b1f2405a438787720eec1c38d4119d502d600586fb0df21b6c05a8a6114d6284c5368a6713a227a417c83b706be0c4c5698565172102d605a8a5f1422286453240b5952602d44ea8f4b17f902d646385b5016a2e4435188df139628663ab8bfc91bf0edc1f1835f1d4620044018b2111da263c4aa8346816b23e44ba8a01141626f4506914f0eae431c5dd87ff1936114428c84550c26067c5018d0105fa165c56980e9021202d408e89a4918f3be446389e313c2) (q (ReplayFast.packedGroup 6 0x20348259083214d017e02f908700161f1c3b5837f1c9e01c40378f5d0e4e3dbc40580df226e202c2ea80c50c26193c0749005979a3d467a88a329edf2e5432a911f0ba93d4685f8b111405393e1bf805f210e002c8b387c70ed6353c47f8725225e136c4058e4f002619542ea480b920e22bc4758b1086ff017c005876b06fe01c40378151114635cc55084010e4a0a2480284db11890dfe005876b22ce0a04821405f8f8e421c2ed800b00be1c1c1bf880b1c1f436c52b480b819a4244038817b030e3e6c6b98aa11686100414488ff10161a0400b88cf1b3a004c7708fe101e6242c46a4df997a2383a1bfc0cd06ea0dfc7ae9091030a061c0c0832103fa098c09c812f0b5a162e081803e86ff0dd4066909100e205ec0c2818703023e6c6d18aa10802098c09c812f11fe202c2d6858b1ede37e202fd087019a002c3b587031ea2017c84a8185030e23fc393872517261724190837f1d2a41ec7b9405f8e060334005805f212a01c40bd81871b462d0c1bf5095819a459c0054f518e06421c06685db00161dac7a8872722ce2e4c0c2818706420db486d91089ea3002c843909100e205ec0c281871ea2307c7cd880b11fe36ac6f388c4a12303348b35087801636c63b58db0a10b063c0e150658f76351a831c9d506c226927a8c2891ea1417e0ac8090a0bb0d6c4f043b587c60eac17c83b4a0b7169c1ba80e10396324a829c35b134141062cc858ea07b269458889b49aeb1ec46da87288417155c06c405f841607ac6ba400b80be002c52c4c1190862a5442788b5037630427d8c27d04023f0a633c28107490a6616887b08343068414c4c1f9ea205445ffc2db074123365e78a208b6314dc5184299983e1ce403a82990ff106863a887f9079e01bc2ea8d2b05562f840d088ff0e4e11fc3c9876f0b2e1a44345910d039216c214cc1790ba9086e00b8e0e833f2154163405f8016086c7d8821b033e017c381800b0db623345ff86db0706294c50d906914a2261c82a85b512ae2eec6358ea30596146422a8e0110ae22042e88ba109760b1c14c8716919b16d455185fd052623345ffd0692079233682a8383130e29448348a1b14a6291440090770d8231ac31182cb08aa380442b8881058e2e8210dc8cd033e002c10d90ab0e7200848208c6700e201cc5ff87932089410655185c920c53fb67d687f8843723340cf800b043642aa466c00b119a2952640c1c101b12336005819f0c26017c38188cd20ae17f43e38c1f13be319c6408a08919b294430988cd1fda184c10d8a090f8e277c640d10319013fb6309821b14123fb481ed10310013fb65518293148a1894311894d130e09043fe8763010a226417687c713be3efe1d5835b0829369650182f913b1334650382f913b932062ea8c0582760c3a466c7390bfa20948a087f917c2175423f81790b2e301469544c58aba1ef20cfc4c5033e002c8ba40a38372163a04ec0a3013a25ec22d8492898b002c52a819f0016017c38184c514a2233450d8a571412277c1db82f917e626b45c88947179e41344fa8e91145523363818a1b14ae1ffc401875507ba33145e78a2b1902231426d82ad0e4a1cb414390fd11991316262819f001642aa60fc54b183d13160cf805f070e1ffc401875507ba369445143878e7a33420fdc5db1621067e0fd800b20aa017c38186db0b6a24344c3894d14a241a450d8a5314ae255c5dd8c9b1d460b2c28c8455033e380442c8857110217b441887e30e661cc41c384c512853e9e55680730796080c15d827d04f217542e881570cfe33c604884de83f7184c00581fb0e5e1e6c3ce873d194a295c6788f6790622912678cdcb0d220cc60ba85d483f733c40fd86130016295c7ae83310767413486d433180420cc46e580751ece0ecc4624f679ece2e5647f8b9500293dbe08185b30b1d3d7600e8fec9eab072c2d84b958ede44820fdccf10c26002c52b8b95001607ec52b4d778bea3b4a5caca09172a2f847aa8bfd1eba23125cac5db21b507ee0668be100be0bcc039870303f617542e8815509b23e9c6bb41fb83f6452c4758d4f0eaa2ff20fdcb951b2e07ec13f82ba9eab17548a0815500263e9c8964efd8bb6457a77ccb111415397e5888a009c9f055447f910c9b2f2c444574cf18c26002c678873d14ae233639788cc99e3002c52b805f0c2633c44ef8d971c9741345c04d9794ae36ac5c085db155a17548a088c502ae3502678ca570c2636ac6688cf1209a415c3f183a91f7e365c1448287118a05642ec8b0f1bce134c477c18500e923ae2f688ee91a723ac4694de79cb23d540094dab89b623fc688839a9b4b01c48224da380ea3bcc0c283209b2f35cc1cf84d307ba301c3944d8b82a217626bbc54f20b935d66b984d30e5535ce82080749a83344400a4cf199a23aca198c54b066133461e582f30502080c15d4c8582a21752640c1591cb22c3c1d38651050e004a63ec16d14ff0fac53f405f80be002c52a488987f60fe474043d19622283a183c09f0142106202fc00b14a2017c00583070e0e222439c802115520f42633cfad0e721fe43c88f9b11fe24fc63e821b1e6e448426d90cb11890f4640183dd07a2440a62bc0131b492aa639c84d30a92180428443d19f36328c1e8488980be002c1838707090e24344c3894d14ae2224522904d184220c43f187ff16a6) (ReplayFast.packedGroup 6 0x38344a6890d21be356c3358669031e13a45d7431f8016092c14d86550ca60a443a88c39101e00541bf429b8016092c1488e950802412c3a8880c80bf193c3f3805e8497008482a800b0db62064410824b0c26193c671911d090e1c0c5298a57121a253452889c7148a4404515904d2076154405386690fc61f7c56c84e9054a3042142c01b09bd092e00588190f222084148802120aa1b6c747829b090e1c0c142831f14a624344c3894d14a2271c52b8a451456413440a89f506ca40ec10e85510fc61f7c28d824b014e1e563988c10863f3a3c55a8c6306ba0ffc78e846f1f0a006455680cd09f90a6e00582910f223a3c3cd87a50042415436d870705360a147d3831f0cf7294450d8a2b13ea116c2a8890b08971b1419287bc863f2ad463185d50ba20ffc1ce8681099635ca142c28500150aee4a78a648537002c40c879110420a4401090550db6176c529829b121a261c4a68a511436295c522910114562c343f180a708760d54310861d0fbe0a94225429b98c63a3c1ee890d130e25345288a1b14ae27d43f180a706a239f43ef82a50e62210c14d87bb1a360884194429b8f7a15a4180829a85230084005831f0cf60a4431f85fd10150a46005867b00420aec38182910ca6195432790550f8e2824528879505f239a23cac9b912de30fc558840313a50a46005831f0cf62af415d87e70042202c55187c705261c0c36d9055101a3a543aa87790f2a0f741488cd311f224e45058975141a281c5018f7520ea26f44ea8e5103162b6481d8d911ab91f9e7ae835d20963a543bc90ee8577002c18f867b0042415402f82bb0c261f9c3e38a9f161b43e45284a9f942a428c4eb47e79416280c500907517191d463bc90d88577002c18f87070cf600844058aa305e62824148c80b15461f1c3a8904b101a3a543bc86030c022a8c54f81ab0bb2137c00e82910fea0aec3f381f1172d2a7e8868017177d202e825880d1d2a1e2c3bc87f90f8e0f4c2e88f370cfe137a02fc64f1eba412c74a877900be1a0233dc31f0016083431f8a9f0e060cc42ed90db221212b6825880a8663153431f84ad20ce169c198867a953f295c005820d0c7e436c2ed85d500160c7c1068a9f21b6176c31f904b101a3a543c987790356419c34880131eaa056a554c13b2096203474a877907ba06ac4b78b0b1ee92a7e31f8b1f1eba017c87a904b0ef2166434048f38ef2234e201880e9017203474a879d8ef217262028ed6890b0be41ad83ab1a9a1ef44798df280bf193c0d781ab00be176218fc00b10322084106c3b314ad017e1ae8c7a8043008439e800b063e017c31f8eb280bf002c010879b063e32940a88aa10ed61ce4397805f101a194c32a820d20d6005c76b896f002a23ac3f2420d8caa194c2ed8cbd0b920e8456483ff2106083218fc0210e721cbc02f8a5705573c4c131ca8513a908fe8af8a568343004c00b8262804308fc010870300161dac18f84850342412c406880f0caa2e543ce87f90e4e0aac7b9479d9546180417990728343002c31f85fd03411216005876b063e3d7411f80210e06017c4698f51094e2a7430986530caa1e745ca915f0bb600ac405801305e21ec46ba854f04f6121254ec76b1019234e005876b063e18fc406479d979e297a015c4db00550c7e005805f050b20643e5423f80421c0c005823f154e20643b583ff08022e541bf420d8026234a010c05f00161dac1068021047e2a8c55387271e6e2e547b9423f80be1f2a010c05f041a1c1c010800b047e20645548aa31fd908fe02f820d001608fc8b3815100160c7c142906b0caa194c3b58727050e12c600b88c4863f2e54200917c847f002c3b58dcb197a0c7c825823f101d0c7e005831f090b01c48b3431f801601d40a8828510123e6a142c00b1d2a2c3411f420d80161dac0378d4f041a2064825880d101e195414285c90ff20aac54f4285a19e42a2106c00b1b620a143b58d4f041a0f5418f904b101a203c32a909d002e1206009880a863f002c6d880cd050a0f543b58d4f041a3f0c13d831f0ca61954854431f97c23a544058a9d19710a16869800a84c7365c48341878026005c18f405f80161f1c843876b00be1e6c7ae873b0e7a32943ce872f030e1c0c2d68485050a295c3f083a904c600740fe8481195e203c4068655130a4512131c4b11eba3d44407880d1ee6184c32a8bcd01d2098c0e881890b9e1cb2131c37504c604d2258c0df2232136c40544a79446129c72f42858e7a1e6c3b5880f101a412c32a85c90e5a0a147b9426384c60c82242c7030ed605444518d7315420a241bfc4011eba203482586132106432218fcfe11b3a2f3c46a418780161f1c843876b00be1e6c7ae873b0e7a32943ce872f0e0e0dfc0c384b1003a113472791090fc20ea418f80510b5e121218fc0e1063e2e4a727c80f209641ea5c9c32106da393c6fc9108863f2e4c39684d9063e203c406907b0c26173c8848189036e37e4335843e9bf33c4c8a544b19eba37e402885af1ede1134242c4b1151612126fccdf91edf136c3968f73101d061e3b5818717261cb42e4880c9ebb193c4064df981c2202c0a780c50baa03a408186132009061e3e3876b0bb606140c383211c9e0db4782880f101a412c81e901d080a184c6fc4e4f8fbe44221bfc73b0e7a32943b58151114635cc55082890802)))) (q (q (ReplayFast.packedGroup 6 0x5de23c81769f0b1e1c80448078126201a749c6571d253e0e10e8f8a864f194c1934c858c0632127c0c64f1f013dfe3768f949ac308e46b04f7985f244927b7d0d517c13dae3229024975b08e45d64ecd870642b272ac63f1ca9397604b8f6a9a97139472e442f885e3b32032c2b900c90f861f08d4a813f027c050841a9ebb18847adc1bb0cd53d56535905112a53bc63ad822320ed087e55e821f157d16c617c85b091ff1cdc47f4ea585f2386c1d58bf314d13a5e82a87bc95f31efc57c4db190d6051257cc7c115f12ec64f48a6d142636c44db455d8aba2ec2727c5a91be70ddc3ec4caf868a0d3c4d04b7f9182205a5b2c8270a9a2dfc3ec4af995f2295a4bec8270b4a1f645b2897c95f337cc727882700be2be42cd8591195e15345bfcb650d261a2c0c081a303992be65048df31d2e0dcc72783431e5a2be45bf4e97941229446f989f507be0bfc74b8377187e271a74bc34314562aac4d64e2398661ef25b2c8270a9a2d94345812d1c4525f6413854d0d261a2c0c08dcb039a0254049897d0f6a1ecc39e87889be728247278e9700be209c3ec85a915f23cb4486894d130e26b46f98a5896ff0be45bf4af9904e327457c8ac32096100c20288cc9d2f393c02f88270fb216a42d2866314a22dbc4fa89ad143615447124e6987be39a26f9c3e31be52dfe1d88add16fe26dc494896507c605b2734c2ff069e2aaa72fc4051fc1393e1d98ee6919b004c00b8f25119a01c427c8ea49c5b0d140b64df386b205b22e4c5c914bd36c617c8e1a9b57457c5084d75997e279a6a0c6e1138d017e00f87bf00bd1bde5088a6d149a26d44f390ff197d008601089b480bf007c37b805f15f2296400f86f71a82295a6a7ccdd13cd350600f86f70e0224344a68987138e1f0c4ef910306ae05b265cc1e90081305660a859080bf007c65c805f0e0235043e1906c9a83007c37b83b29973007c37b805f0dfe1b6c6578bae977f2efc3de4caf8b362cac60ac58f0372272a5fdca350eae28ba5dfc2f91e592ebe8388a5897273d2c4f44b0d943e1d5c5124aa9a0d22962255c5fb0996174202fc01f103a20343bc904b00be204437b84ab080a41ec80e90a689571bdc3aa90550e021bfc36d8aa909562942554c755212512ae1aa84aa85231f1c1484a9f957a3a02545c6971eb5272e2e88f7f0bb127261ef8cbe938327244e586971382428c4dc48cd8a56137a460c09521751f464b78b971ee91e76297852b086602423c5c52f1f0512b60618c150bb213e42ea437f89b20ab218fc79d102105fe17f8bfa827328445198f5b13f900865198b8713cd007e00580210df2007c52e8a210272184c327907e8273002c01081390f8a007c0bf837f0f161f143b58737063d0dfe010801f001604e4825817f80161f143cd879102fe230418fcef11b561c9c74082890d0105fe3cd87c511fe230209cc021003e297400581390df2193c5188613119904e601087c5003e283c01086fb139a002c0bf904b027205820bfc01f14d2283c00588211b5a292a0b0c31f14b904e609c8e95080a3a0209cc4031d29007e01086fb0df2015400581610f8a12b430986530caa193c31f85ad153e2a2c00f874b169605441bf818707fe0e841d48ef302fe060c3e8837b0271061e00a8186953f1be439b87a51a82061a545c7c5118112b6010816100163a5c37c86fb0db612b4460878b803e1e2c40648c18f36007a256c76b0e6e3bc46d5872711fe0a2425686811fc2004c6ce8ee1113600cc46a88c1112e116c10e83530aa200bc5c6819d1c4e1b1c3dc869b1c5a324428e88528d03100472c808c895b2ad4340416180421f1400581610c7e008437c864f0c2643043e484ac8b9344d477c44ad894e3d448af8bcf2269058601087c50016058474a424b8bda457a0b0c0210df6002c36d816100be2a742e48a5f142229944e78a33095a1a5c12589fc8b93002c0b080210f92172240ac4f90bb117265548efd0ba90fc64b783b71ee9058601086fb00161b6c3cd88210f2217240b0891d12ba265c52f8a1114ca273c52691090d2e40ec20284031dae142c1f8880b8f92279a1f8c365172e34946a68d4903e635720b0c00b004220841ee87c902c2457c2ed83f1229517261ee88ff21121c9c13887c902c2202c2e4910890172e044dd914a8fcf0ffc55845cb8b96385a3d2cd11194a0544550432789b215e41938a8a8f2b0f2c7d84021804229523a8c739211119ee40c8a9c8af3329447f44b19b5a29a2198c779101d0c7e61f89fa85370ec4789838d0e5e199a148cc330a6d092e1a9821d05fe15e2010c02120aa002c36d82910496017c14d87c7063e18fc74b84b1121a261c4a68a51145627d452b8537014e19ec3818331138e176c6e5821d0fbe0a4c362873108be3de218fc00b0522092c14d87c700be008482a86db063e1c0c25887510c26194c32a8ce306fe24344a68a51138e28ac4fa8815220240ec2a88bcd0eb236e456980f71d16214a3a8c4b1063e1c0c24386db00160a6c148802120aa3a5c3e3890d130e253452889c7148a205452b903b0bda1d643f187df014e0a943ca44b18042294a1bfc3fd1f8e3e3214dc00b0496017c148802120aa1b6c14d86130ca6195431f8ce3063e1c0c5298a51138e291451589df207615445e68ad90afa117c1bf85db1872432c00a84b086ff) (ReplayFast.packedGroup 6 0x20543df87c3104e0ea415880650f5a1dd400b839b02ae10c46c786d507f608ec87587e30cf12c363b48eb315e70a0439e8726902b4034660479d82b220545564235825a1bac11a8af316ee1e7404a8e3b046e103a57cc07119752bd64f98ed113b92bce09686eb0f3a1dcc13286cf0bb211dc82f479d8f7e08d409686eb0f3a1c124bec52b0a4e2f0a493c27d0749205640a8bec8f9f27f477a90ae8f3b1f0c7aa470586f2261456286d0846b04b4375870516b608d2382c7bf1cb204b43758235012a025c3b98e3b16c61b3c23b8091045607b463a83a702a21bac87e8c4b0f860ae211ac12d0dd608d45bb80150d1f055c6c742358f7e396409686eb046a1c0437f868f08620e6c2ec877502a21b4430882d30a0e13fc3d747018082010c36a46ff8ba217540ab83790862010a11ace59046a1da4652892702a22bca347c7bf019a04b437586d50d9e1dd475e828d02ae1f0c65e83a28b9711dc5404579802e005486a444f93be0bdc4fa42359cb2420c7208017002a010c800823487e728ac52c90571b6d0de636a8ebd0d9d099629585270d9d04b6725812d103e18fc64e8af907fe10043e0904b21b1061e6578fa6825b392c3e68f2d025a410c31d8af8825b392c096863b0b3616443e081870dfe2d920c3c12d1c9618ec2cd87c11e5a1efc85485db1702295a096c7c10f861efc725882707e618f4320844f030e169437f854d0fb23bfc87c826506f204b45b085cb1b95099637f90f9221609920c3c44f1c960fcc30987c1030e29643398bdf14f1113e72583f30c7a209c22785a50dfe15343ec8fbd1dfd113e72583f30c26061c865909b0f8245d21f9c7c10af20fcc8bd8a5887e7392c3e0844f1e5a1c041f98ee70d1e176c5c0468f8a8a025c41385d10f9e14ac7f845cd961a2872227c6ff12f90fce3df8f2d0f82392c1f987010e0a0fe472c8d8f104e120c3ce9113133e33cc3eb86930d1e0d042a585cd0466113c21980408f3b1c043df8f2d0af2392c1f9870507f20dcc6898ef7067203a410987c11a8238bc515890b14a11c1600b8ed71e3a00547fc86710026315c44b803311360d041ab83dd02d91c0672583f3104e1f04380870521d625f4872854516ce05644cf8cf30d222bd42fd8dcb0452113c179879d0f652d9e2ea85d91b960bcc5b351139b1e33cc19d50e59e3a43922bcc7c10f7e392c2bc8eb305021cf468887270eaa296486c910f9836420a875c8270e02393a382c3711e2d099637f870504ca43ac3d987b505ba443671482b9073d43e647390f9081d442e37f870504ca43ac3b787b2a20328d44ff89e9131a26da33cca6d13fa0fa433c4d419a82286a172c27105c935066a08a509c5f287450a8b0d1c5d061e309863d0c82061a87ec2f5054e0ac41cf50fb976601d279ecdcb1e7943e616a87b2a1e31cdc68850eb9fc23fe477088cf12ee25ba3a0c2810e821caa872c37115ea261419d50e1801e105a841d08302ae39648be808ca107024c04a908287e7055c1fd8e171b960fca54bc91512aa263c54b50df921a25344c38a96a1ab010c01f8596a1a7279c4fe82f713ce27f44da8bd986922f62853c10906e6429a37bc3b30ded4336178822d04d9429e8538cfa97ff2ffc1d24e4b8f821efc52b8e4b1e59432e1fc8a78a1931ed43d582d705e9431e0878f1ca18b41343f150c3a1861762860c2f707820d143de8fc30fc539de4fa89ad1cee277a85dc8b70a7942e610981f104d142be4fe8b8113a542b61f4832a9357281c4d5906713b93ca62ec8f290ba91a8635085969e2f0fe478b434d868a0d344dc4ba3868a2e8a855cdd90bb1084615a8210a153163c0dc85d085730ae41ed47ef8fde3eb42698f02a14f261419e4a93807e010419e487d90fa2a4a84ed04b1dad30963388f1d184a3b8284cce17051942561f28e20a12719542008810a1230bdc1f483451db91a062008680a10f2f2c34087a521b11a060ab917d0d012f2e1ff8bca8d03024c32a86812107136c1cd507f994e385c78880c4a0e7200c3ff83dd0eaa3312716c3e91c59362e21a8bc68af313646c58578a04b0bdc29b4f558126055c2ea85d909f232f40668611074a06146f38c2f09be00741464c2f89b60a240464bcba11e100485443b597960ed45078a4b13ca1f1c2584bcb876a3cb22d8c9ad179627d21dad043076a16c431f8a0f0c26254c53545b1a08629742d8869714c6295450783b51eaa30bc812873f21122a9a812ca4b204a29a2835c8dd1da215f41108e208b63410c2d847518ea22ac2821c3b52086184c31f8d8d0f8242aa6f9c7011be52d862d28b60a08f1f0482350678756378a823cde31359410e3df87c114ae4094522503b8f66310662087aca04b17b4184915ea013004c00b80150f822312802c403066320741984fc38aca0c4a46ac013002e005446a4fa786b2268a7cac73721110ed657c8a5d1f2a1a5c5318a55141e3e9c39b8fc3076a29aa658c5a70a9a32c27e2c843108e20b443f80cf06260c5c1ab81f89f87208454e4fb18a9a169c8334fa795f2283c52a87c5149635f45344f9595f216c62d88a0e8bdf035c2f7856a9f1b035c2b548458ebe211205ac6dd01693e162018f84849b1b8c12648078366201a7c5c5531f893b7619580f701ea411a242c03909090d1e28e83469bcf05646f340a181423b72214c03b0851)) (q (ReplayFast.packedGroup 6 0xaf434b87bd01721a243a385ed12061f8c88c85ed1c1a3d7442783c310851d1e05c80e9057a284409c83050806388419d80f106da26d2344ca07149a10fc7898305014e17d45da45cf8a7a019407285510573172415c8a49141a278c6be8a6485731a5c6a7824b057114f603280e50ef20af430988190f8e1544469853d122a263c52d8a0d13c627e45e683df01ea41aa29ec6130c9e019407283b510321f1c2a886550ca6338c24287c51b6e117c2308bcd01d215446ea8b170a7a27540bf8fe713a514f634b8cdd141112164f08a0b05f21f1474b448394960a16534802d1f3d03963f3864f01ca079e85f8a33170227643e48a2a81cb1f9c032861301ca1f2415e8db714ae29442308a45209a029c48187e31eba44641e190de81cb184c03287e70aa2075424382bd162e36dc5e68dd519c60a1407285ed120619a433591190a1e14f40c7874681cb01943f38613162e36dc2a88dd519c60a145e680e908a2075424382bd14ca279c52f86971c1a118422f8a57090603944fe80f501ee2ae40f340e58ca60ffc89c80e50682023c16c844116ce0e9a241c45f08c20bf417d8e21105a3d740dd88b30bd63c02142c551148e29244ee8a4d08be2a1456980a50e661cc417e82fb151d07560ea864f00ca184c3e4911c84e7445452841d58c9e019415e861304e60ed41428689090a075415d91350bda154434b82b999a21ef2142c065003e1de4329881920760b5455842738fce193c0ea87e70c26193c03290a107fe193c32984830c26154479585ed12061f8c21a85cf0752307a032c64f0caa194c30980650dca2ddc38283791562114413987c91976039446e427380ca1f24329864f0caa019437283790ef21c1455884510c260ae446e406584e61f1c142913b16ee32ec032820c91bb36dc7a840658ef20ffc0ac8b4d07420b4477985490f5e019427d8f02850b09cc3e3820d07fe2ac432786131456291450d8a570aa217b42b48d091b6d09ce32a86530c9e184c139913b16ee32ec0728779050a277c5228d7d14ae3dfc5584285850a11444af4285a0ea15f450140e580360ffc0ac8ab101ca2ffa139c27311ba0a142018ab104190a165048c3306f60a1452a89df1aaa26b2142c0550c9e16b432a86531e0e073c0ba817d00e206047e685d7050a24ea46ec3ff15621f2a139c6ef1dc907d61178f6283cf079c7108a7b04e6394a0f3c4611c1a237407a8e2114f6079c0fa8e539a4e2a54729866885cb0b9c17246d78dea1b5a8a7c093012e1c1481851178f3e445a89fd03d21b635d288fd11f0bb144f60278268a2771bb400f5139880644e289bc36f009e4332897c09509b23c92133c37d04cd44968528a6f13c9448e201901ea23f149c2188f28a23701c4267808d02b5446627784e90cd1353e6a78a10a1f701442594c1f983e43ea5f0cbe10ba21754269814b194a447a88bc2d10e4d1a861b6833a8917114424586a084070bcc101826e890b457c52f891d132e29345198a2314ca279c50886970dba116c64d86c50eb6121287cd0f913cd445636e8a1aa11f1de41ff88168d13297c48e8997149a28cc5118a651422279c22d86dd0d2e374c36284858eb212122e7c07315f2194c32a908f07fe2ffc0ac83a1073e173c344828c856f0bcc13782b70f5d423e00a8283211e0e7a7fbd03d22be35d65268d75142119fe327809708f62dfc7fb867ea2270554794510d8ef6443426d847d1c06261416c8e610f361c9a886ce59127e0b6c730510b902e442c20182311f2e149c369510b9dca101a880ce6913f93b963c38ee4a1f30c3c50845cb8b96005a15cce7104f20e9c1cf815105722be4872c54f0f5d432e23684ae9a57272c26f8f2900e234aa857c1c11359426e40b81ab1e52176421886ce96ff1e145bf497d8ee22b0a33fcf250cfe25f4678509983822692679ccf3068141fe2018816a0bf194c32a8016a087194c59e4d738dd635ca7decbed04ca17627d3c77f1dc93d5611883711e7b3b1c6294ee784ca10c41bc4ebd89b63c9272cc77f0e59363e11a8d8f103a424a725c1571c5f10045b04d8f846a04b4375881d0936412c6b9c7711f2d33061ff8fb299771e1c047846d0d9d32be1ff8ee8977b1e1423b86ce96cb08e436940e595f232f40724aa3954632f25b0c09316190ace5bb8014846b08d409686eb0f7e2fb4159801d16ee005432081570366329c8be87c3197a2be45de42b3825a08d43758bed0f7e1f0c5b2876918462bcc8228151056619045b0870109b635fc65e8ca6993b0fa44fe42b38e0a0acc7cb4b65825a08d45b2809302ae06cc5864b658dd61f0c5f687bf0e0a2d9438080131ce22d325b2c6eb17da1c1400d801716ca1dd47388279104e1f0488687ac97db14b429886ce96cf173c2194b658cbe40341bc4b61836206cc83f4b0da1320e9a159c77f050e1cb45a684db008509e616b82d30da108d611a812d04f21bac41387730a8a09943d987ab0566372c2e84201840235ca4c6ca2b13ea26344d646ff88f6330213cc235025a1bac5868279003a2ddc00a867982ae3ca213cc235025a1bac586879d0e023cf433c8279073610c437f42798dd6024c13c8705073d1bfe33c812d0dd608d4586879d102a1f0c36783790daa1d543ba815707420f741fd823b21d620048804679825a1bac11a8b0d0f3a1bfc2ed87011e7a) (q (ReplayFast.packedGroup 6 0xff43bb868f1849079e10f85b503ce0aec7a885c9057e310c7a8820d0b920afc19888eb052217b45888938857f28445328a8b13f90aee0f3821f003e01843fd85b5057624044bd8941145242fc51989ef145e28b41a886971cfa1f8c05387df07520f0c3978731108e018c421886511860afc7f0850b0eee10e4427863907ca088c5e880fb065d10e60dd8b9d1d4219ba15fc15708020e8215dc1e7043e0aec15f89fd06633bd45c087c913a50afe10f81e7057616d40ea8439090a0a4401687c913c50a461a885ed049215442b5875112062c5c3f180a717021f7c1e187310662211c0318a950c3a21744588a7b1a960f9414882bf0d2e1f244f0448594921f24329443994ca297c310880a857727d4528905506a22c5c0ea8a57090a1b745298a45130e41343f18439014e1f7c1e182ba890b2c5c2a88ad9148a1d4452985ed15a63bc43f18e7d014e0c044c383c31abd0eb67258157003a3ca215dc731108e088c1f2875b0e15079e10f806100ca079c5bf8771102e101c10686e52135079e10f81e7043e07541d682bb14ca2e044f187c914a50eb60328771102e0f741d68bb704261f245668ed10f9d0eb658b80650ee2205c1ee85b5148a295c2f68903014e1f8c5e28f5d0fbe2e044fa8bcb130e0f0c39883510a16018c41c884721be22c442f8d4b05220afc3dc869d0d3e38ac6ff42bf9cfa1c7406c82bf1b890a461a886a1058a0c0c6408418843f0a440308065075a087c55f8abd1cbd0eb655f8abd080a41ec80e801311ad087e1d6829100ca2af4242869700ca01842a890170f8e087c55f840519ba3dd2242c06100ca127c24242a985520a323f3c81921262a7a148c3ad052228bc4fc87c713c60bdc3e290550a6d0a4614887c514550a461d687e7090a1a5c14844858aa21f1c24248eb948e2a2c50347e780ca1f1455f8abd17951c2e364832908be3a2a24fc81921262af46ce446188c2127a350c70b0a6d194e52389f313ba188634b9024828308c40a045cf820a1a8224fc61d1b6d075601d8037005e2502061c22b1c7501860328061025a1e1c561406180c2194c5258a690bda019481083ff07a101860ea878300c223ac3298f5118c63e5403288eb0ca607543c180611ea2318c406862100be0b5404980970fce295c789872f172a433c3d785cf1b6a127c061893b83f617523f3c0650f06318c406862100be28448a58bdb140e0b540498097172a433c3d785cf1b6a14d424f866f02064262310d14f0f3642220eac8eb0ca601940308f510ef241fc63183dd0c4208342e4805f05aa0b7c15e893b03aa1f9c47580650c42017c3bc80610ca63d4463182d520fe0f7415e85c912760b7c10681d505fe081e1d88fda83ab017c049809713fa442417f8351065603a4574859103aa11fc25285a104da09a4103837c9277281c47c893912ea28448a58a0d13d6029c3ef869706a239f439787310e661ebc41c884b108614d443388910cde19a40dd81c1109e03ec3ac851512860cba310c06111d6194c7a8877918c60b7c5db820c8b9f024c75e808e83ab006c0ea406180ca15cc2e78061211e0ed2030c5cf0ca601942da88eb0c421de483f85c900c20e2c2f688dd8f92457a1c5c551140e27cc17f83df15a60a6c52440618aa215cc15e8997123a25745268a1113fa0bfc1a883df1cd230ec19587511ca2088407a8e2111ba1874427884900c221c44218195832a0e2a310c8eb0ca6083221cc3310a6e18743108303060229ec41787e3014e10e41e18c1091d7019484747518c42396a2e7c6530ae6024c04b80651dd232bc3c382df0b9e3ed4106465380ca1de455943ad80ca302a1c5c3ad082a0a541c540619092217c03085eb0ad6357c06c81d7172d193e1d68a948b9f006c36c81d588623c92032c6530caa01940ea8d730259075632a865300ca005482f80130436193c7f0861303aa173c76b88eb1b3a00540098043007a007c3a8491f8ed6387a3d2c7c912dd1d462a88bcf0ad2235421a8cf70965173e03285ce8de325bc5778c568b9f194c32a84e98f8a43620eac06503a90cc62a88bd1170215ac61089030fc6368433480d909d20f0c67241d58caa194c0bfc77116650196032817f03aa0cc229ec0371791075609687830caa194c32782df05b61c14701872d0de23cba0bfc64f0ea201943d28f510c26193c15e80650f4a07541da875102fe0c8c2e4853d11ba00ec2288461179a03a489c8ce30806173c48f8dad1276263e3e48a56927703a419182bd13ce1a247528d4d1791247e89c8403149a3c4c39791231c660d0229eca0722962f444ba893911ba11845e28bcd1eba14f20bfcf51057a247c2e488dd0076118422f8b1719c605fa48fca07127225d45058a1122962374230845b12063d74334883b223242ea0bfc17f116727f43f3cef516211d463a880648d130d0c80d8cd28b9f15440568da1011e15b421a891e8a7b36845e441d580ca075422887510f4a193c30988dc83ab1e0c32a86530c9e308c4af910c81cb0d4466740658ef201940968f49066101963278065003e075407283b50a7a3d445018a2d0ef220643e388d313b227bc61983ab07be2fcc87689a71382013c5cb8ed105e242e229ec0650c9e0394309853d0d12173a3a3c7c907651a2646e85c9179a338c3448a49141a36b4532468988be118458b803b0aa2) (ReplayFast.packedGroup 6 0x3431f88110bfa3cda106cb350651073e006863f02aa1de44064195963e0b8c406415b8f0e20320aac8210019019632a8c34801b0194006812792fa04b2091d10113690186218847c80bf004c7948f250026446c26f400d801a017c5078a4b0962019433d8065157a00340ca806100ca3a0414d8abe80bf0034525805f050903962f680cd97023e8202fc00d00c201943f3400d832a018403280e502aa00343c58c6302460c9c093805f02b603345748f812016042419b84cb0a3e135467882bf039e07bc14782a704031d343d741cf8d6207fc87d40cd80ca1e2c193812700be0254030846f0a4e11d42908f250ba217644e580cd16ea053c5a587af0d660bd412f82530679056e0068065032a03943c58c6302460554193812700be0f7404a80611e32073c5748f812016042419984cb0a3e0afc259805102b617542ed80cd1f0e18443a981850f5e0984190913e82b7014409d80c11d92056c71487af04c20c840f3c3b321f1073e3c58c63064e049c04a846f0a4e0afc79285d10bb2272c00c80cd1f0e03040a787cb039e2f941b68321025e095c7444127812a11ec33f84cb1f01048e032819501ca079c006c0e500ca0034008c7771d1d0036072800d11fe0654006801115d203a40aa80e502460f743e48acd183a1f3a008c15501ca0654030806508de14bc293847b08ea14842e885d9003e03345ba8151041a2d2c35987af03fe0bd2006c0e5032a00343c084d9161e0044564815102b20e740488ca51521048e3bb8c62801b0654032800d0b1e2ba40aa8f1901ca025403087cb1502083400c8111024e048c10084cb0ba213fc87b42019de60c8443e8200801b003482a815501ca0654030806508a211bc297852708ea148463185d10bb2007c0668151073a083430885070f5e0bd43e581fd03de084c52891150d8900360ca815500ca3c64072809500c2381423d87852086172c574858f041a00647ff81e902221b3c3e5812702461e54190839900190836030806501222ab4066828d09fa2a8c78541e78f162304631415581ca019455e40e5832a0184032829102aa03942028d3c81cb0554072821f00ca01840ca829103ce1a0469e83dd1ede06bc0d58ae90baa11fc3e485db041a3fda15fc5b3182903960aa876b03ce06540328061052205543408a09032a0194030829102aa079c69e81af0b221a047b7821f15d211fc1068fb9035617542ed903d0bb2134c308818507ba129402f8485057e2c4488480e503fa35d2072c0e50382084c7658418857f3dbc7a190d4843f05540328061032a0a440f3868120621dec15f83dd035e06940d58d790b2217642ea85b309a6176c3088185043e1f2470742b99622295a10fc483212e084c5ac420d820e39320f3c0650cf605560328061032a0a4410f829b18c620440f3837f00be1e34106810f15d2164415c838b019a0eb423584991e521acc0aa8cb906810eb65aa847f0b661f24359801d1f2608221c5c10f15d20a6c776912b1afe1acc2188cb9200d0ae60ca806500c20a44106810f15d211442c8829b18c60dfc0f38755043e415415c846b1e52055402190151dd61b042e442b9a0aa28242d985cf0572291c52f8d7d13c10ae688a86c0841b0654032806105220a6c631881106fe1e5c3c6821f00be079c1068f8115f6163c89480e9020e06a42d98fb90baa12cc2ed8045207a047c15c86b30f9207c48af90d28573436c0e08a4c841b01940ca806105220a6c0f3881118c60dfc10f878d00be1d5410682b908d634ac794859102aa12642d080430d661f240ff8c332212457c2f689aa8573114410685c90f920ae43db8967094d0dfe0ca806500c20a44489829b835e06ac88f8ae88523004c2bc421f832a0184032879d075a15e20f3c065157d065603281e7052206541da877b101a087c0f3829100ca06541da903107ba1dec5078061057e27ec17f867b053629a20cac29103ce01940ca832789b21e0489785d9029e258a10fc4d9158e0dfc49f8d6f0da10656032806103ce11840f38439043e0a4403285b51ea20c9c2e48d3d032a0e2c2f687c91e4506565268a1113fa0d440ca438b8ed60e2a193c1e70522087c21c806520620c9c1ee82130f92120a21cc06500c2079c21c8461843e0a4469e8f6f20f610142404439843e0a442da84391ea217245228a09032a0d4445941958aa22c5c45981d508c21d4417f83df18760c1c728832b0446088453d80f510da06546b84439843e0a440f3806100ca40c43bd880d07ba3dbc21c86d104262824072c0e51165121652689f305fe0a6a241cc3314de3b6c57a83290bda2c444f544398ef61bb4377879b08fa1c9c701833183da08ea193d0310ef63dbc7da42bfa0621dec2028b328523079c19382910802087c03081e70436100476b802d12de1f24843429180ca34f40f3421f80ca19ec0f3c21f0906087c14881e71ea10aee202901d00262a4a0f3c55105760a440f3821f0e8e0ae215dc21f03ce28cc1488551131e0ae20f3c21f0522079c030806505760cc43b8881707ba10147cb8bbd0872176c2f6914b057e27141d883650fc21cbc52284151f5e0b9c62586ce887323741d943318dca0eca15dc21f0522079c03080650ee20aec40b83dd080a3b5c52b87c91f7a04ec87c42bf902e10148858a8885771b9452b429183ce0c8c03080651d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13947e241a1802e004c00a878b115e0bfc0328ff9001a26048048e8106a21c3c2a984e91136225c01987bd0ad206842e085bf0e86108c66784bb09ca36740f18697027a436412b82930e7e3dda3c5c0651ff2005c00a80130f163afc3cb478b802e1e2c00a80130f2f1e94462478b8f162e0476b478b8f1601947fc800d1302005c3cb8257001a206439c876b101e1c9c392839709ba13e43fc47978aa62b4a387c017002a004c38789070f8a2312387c0651ff200344c08553002e0054009889b112e00cc5f48569014e365c58887df0fc6309415284f11086211c43588ad1cd6108428a8e8b098e1c3c3de44e980ca3fe40068981002e0054009889b112e00cc1ee84e91dae154c2f18c7f014e365c3ef856907520f0c61284f10742210c1f283e70276213c14b85151f151e563e3896e8f171d0c6ce478590563672032c017002a004c78e86710f0e01923c0c4f310860a8c753455f8ab218a466b857d084a131a032c017002a004c019889711364024740855f1dae15843fd824100ca0634207456186b605b2032d0091d02157c76b88010f2a36743b18b2110061e1400b80150026226c44b80330f163b841a88561115e0bfc1d88fb707ee105c1c788590f2e01922b0d0091d02005c00a80131136225c019855f1dae1e2c770835102da25bc40186130ac2095c3c2821b070e1e0458c8eb311391e5e55580f30f760c0c1808e210b011e2e2af8ed7002e0054009889b112e00cc78e8671067e0d0c1b5816d12dd15862b08ea30f2a36722b0c017002a004c78e86710f0d157e2af8f1d002e005433880130f16301c3c2821b20123a043fd87951b3a3a8c12b87390f8e25bc1ad879b13022c643c0455f8f0a086c8048e810ff6005c00a80131136225c019835107d21e5c6ce8ea304ae1ce43e3896f05ee3b4460e88010eaa1d8435b86bb0d7e1e6c4c0855f16320fdc225856119b51e6e41285fd00161fe43d683a91d391e5e1f48795802a005c00980430ce21bbc60386d28f0b1e1400b801500263c74338848f10061e2e57189168f0f0f741f48de08f0b184c30f829185223f823c0cfe10ea3200c3a6c61305211d162a68f4e8e87005400b8013008619c436a86e911891c2e196832f06060c0484a470180de0a043a2455b8ab61a743de46f1802e005400988031682184c86a8fe08d63439c3ff46a18b3211cc2ca46398bda29b2081d03b0c723fc201fc10702060acc01f469f890209e43ba8c408d1f16340d883788d03034c2b5467f96be35e40838ff28cf71eec1b083128cbf29cc23c82310dd238ec0a08f390e02102c79090c68abf0bdc3de8c1d065215842af8e088cb725fc006899a8cab154c63f87df0ad20a940b784f1108620e4031885f114a232c32d865f01b20c3432a837f0f79197e003843c8cb7154c2b484f1086e1cd432a80d9016602c43de870f1f1519562b484f11ab60d3c4164653800e02c47c582970c9f1454263463f8c3e18544ff800d13e118e62a7807305e9188652c800d14710ebe1d7864e8c23308c3b48f710e49172e7cc8f1c8b9328a451985df144d15e6122832e8a0f154451444ff9ace003415f44fd9df627f2258c3a5073e06ac473448588fa3f4c04b8484894f35447669126894b152c864449f87d227c2242c7731fe1120e7668cce890309e45b544618c8e2c8a0e2c105038a0384097445d9c2e3c441d0443993d227fc0548a6c883b2ff48938800876b115422c8a7c875b107c23143999e3629042ee8a4c8717341c19e833b0c8e190c4c2437f8d3a1cd21a7c2fb17ea1cd219bc6f31ea90cce218832784ca137a192c46d088212ca183c65b001a197a15fc5530aa2289a0fec1fd045209aa14dcc5304623b1a10fc591020e0a42103c2271106221c41780850ab6187422e857c824f178c5c3405f8322063c195400d801a18fc093805e839f0d3c4d941558e7a24bc3d6405f801a18fc02f81551539063678e86710de1058e2fa8a9480bf0554825805e80cb06340b18d6880bf017c0e7800d0c7e3a040aa806505362c7a032c05f039e3a040aa9093141e01944fd82ff14621544531821f15a6297202fc155209605540e7800d0c7e017c58f829b0521017e02f832502aa073c15f8257141a019410389f8857f017c1928155039e003431f821f057e0194466880c857f0afc50189ef040f0bfc1ef800d0c7e081a15fc00d0c7e20441ee8743057e27ac006863f12750afe2a88351162e375418382bf001a18fc79485d5083a176c7458ad31df1087e0aa821e864b05540e7800d0c7e424c1308325163e20341488ac521ea14ac574859d21550c961928155039e424c8258256864b073c02f8155043e424c825800d1b3a3f8461280170026005434b85511136225c019853705ee0c0c05382bf10ba3a2c22f858101e60c9446780d90d8a2f1436e85db1f62235215fc0a7050a1f843ef83c30bea211a142c7310e66211a130c3fd1021095e00b8013002a235a09cc1c30831017e0e7800d0c7e055402f8b1f101a0a6c1488ac50a5643d43c58ae90bb216741fe8dd880bf0554825815500be095c0e7821f14ca297c34b8ed700ca04e212bc1cf02aa017c849909c843f003431f8af080bf087c0e7800d0c7e095c58a8017002a017a12bc21f001a18fc40885fd04ae005c6428a8d211a3ca212bc00d0c7e17f45608e54843f) (ReplayFast.packedGroup 6 0x30b2046c08d0122023c00540438e3e1b3a020c041149e010c397873914da18e43ef4043808613a44ff86ef0ed229ac3d587ad05ce0d4427b8a6d034a042c07041a593fe331c50940e18ed21bbc02187ad05e601d427b8a6d09d227fc535835105e20b9c3d58041149e1c9428f87d50016052407083a1079a09d2070c3dd035e069420a8419078207044f489b706ea038463b44f78ed21bbc02187ad05e20bcc3d587270e4a13d428f8075001637d43678d6f1ee23eb46538c84808713a44ff86ef0ed229ac27b87390e4e1c9470a8df50d9e0994109822b0862010c00585b100e635bc0a987eb0f8e27a417b835107420f7419445b18dde13dc39c87690e4e1c946fa86cf04563854132800b0b62084c27489ff14d60d4403a8701187a284a2d8c431008601c403781471ee235bc30187ef155d13de0208828838f1da439d87af021713d439240418dde1da453581c70082042c39d854b0f5d042e53581c7104a010453686ef1c2a13dc3978e39104a1bbc0208e1509ee1cbc39e8ca50ed21b3c2d8800b2282042a2d8c5b10216052c2eb44f78ed21ebc342867d0a8a002c5f08610821729b479a8a42808320943d4879f05e20bcc3b485bb00ea0104650800a80831da437786d105e61da42dd9045148601d417384e913fe0d4453686ef0456096c6638725142613dc268804102a61b3c02080950ce2042c06280c717d119c62288a3508fa156425c85a71c3216022ddc2f30dde1da403885bb0ce21c922ddc2f1001632cc03886ef0c21071e27489ff0dde1da453585bb05ce0bcc17883510d4601d40e3800b081e15143d5872f0e7229b46638a130de21c3c5f686908e1f072c7f1899f07411bc671c8a6c838f1da437781c70da11a8e39d854b0f55071e27485bb05e20bcc377876904560964129825b038e1ce430287270e4a1eac3fc8d6f09ea3eb20e3ca6b05ce27fc1a8821314da331c50986a30e5e1cec65287a1038e1c3c4f486f10fca28d42ed8ddd0d211c3e0e383cd1b46329c34846f193fe27a421c899d018e03a4079812f136d1a8e3b487250f5613d4338c5b1184516ee37787690f5a1cdc52c45b19ed23dc22bdcd6f1be913a611886ef1be913962f18a3e89671dd425944c99bba165a259c7730015115632b865908e61b5c0054267a27a099a215ca0305fe27ba211c36d19f50fc63b88d78841b1d5410642cf8b4e013c3a2429183d208ea12bc04f1a0e04245e981a71e29086e01b8039133a24d20f1c7ff059e200a0cac00b0c923c220bfc9ff1d9e27ba032c405001500f62d88a2a802f230440785311021005604b840e802719140ca400b80263fe4005817f1b39004e0098671002a005c78e800b1b3a019401e418d8bea02d639887de80cb1d54599403d8f0e2002005c017002600540c689170ce2002c1ee9104806744642b4400b80d63fe44018801016a1d347f0800b0d7214da005c6b500d640240098015002e3fe4401880116421bc405a874d1fc22c6444e800b0ec6226c019863314f6086c01e889700ca23542a68eff0b4e14dc01788cf0d361a64076882e80cb01ac7fc90091d02019462b86df10021d8c5908017002a004c019889b10061bc43a68fe10c66212443c884f112e058c1b28e511bae070c42182eb083102d60358ff91006184c1488015002e004c8048e8100ca315c36f806b1ff2200405a86bf0f761ee40c686f104361d8c3aa8b2110063a8c35a8043113600f444b8033163218cc017889d14f6212405c800b1102219c68080f902c623542a684b31fe210d44128bc708563b5c2fa84c882c7011c1dd40b5a0123a043dc806518ae1b7c1b2806b1ff21b1400b8013002a1bc410d88010ec62c8440186b50086226c01e88970066078c7f08e511632116c22f8633113a235405a8a7b001615344b784b30f8e10d476b8bc7163a058a0f1c06b0ea23fe20c6d0091d02019462b83650dbe01ac7fc8015002e004c021889b112e00cc78e821d07d208541978e3f0f721eec181848f031a200436286130af606743b18fe114f621242ca882f10ce115420f80fb11aa166410d85691b8e0bac69341a1a0123a044b780a500ca315c1af8017002a004c44d8033115e0fc41f185bb10020d1c401418d96a61d8428c86c6816b1ee417d82fd1066340442987630d8501ae00b80150026231400b801500263a1c00a8017002600344c085e31b2e005400b8013001a260463f8be902de178c3ef82a5112e226c2a9856909e2212c464884310d6211c0198383184a39ac2108e8b15a61cd2025c21d06a61b7c36187b9065a0ca40cd86990d8e364405a80f301ea3884416804b0d4501960328ff9002a005c009800d130206842f189070f2a4024740818d06a201947fc800d130206842f285e109d2090400b80150026226c44b8ebf1da2248c423887f03c601ac18a41e380ca3fe400689810342179400b80150026225c44d85e109d24024740818d06a23afc4918a95112a21d460e85dd048203548428e47083106360328ff9001a26042a990091d0213a41208017002a004c0198f1d0ce2245c61288af031a2bbc1ad8ebf07561ef43e8831312461d0c0678784834301947fc800d1302154c8048e8109d2090400b80150026226c44b80331e3a19c438781a1122e3094457818d15de0d6c75f83ab0ad6035c3de85690fa2248c2df842303ba)) (q (ReplayFast.packedGroup 6 0x83610688e8920f156447c8975127228243e487c513aa28442f1856b01aa1952106c32314121f243e289d5186628445c085e3140a003432e8a0f06a20c8c50984a7041a1072474ca03120e284446b882511d1241e50188d711d2241c4108a12920f235c32e8a0f120e286414788eb12f2029c33188f912ea24e41f58a7f078628243f087e30f9209b44ea497991f225d449c816d11c9066e0cd880292cf0f7432f493f8a521e5a0f4c1e9041124ee086810f056524ce4f584a71da11af63dc86bd065924be3818c3692271fac3b58739154e42243f384068ca708c41a044c78a3a0b1442740818aa617042df86530286020426346818bee1a020d0c9d50526303c50688ff06a60682474c65d141e235c33188f912ea24e44748a13120e28243e287c9142227541e087e1170217dc14789130ac10636053818d108629fc7368800922f23744ea87c5142623e44ba893914222e042b08a85014e360c489c8eb07d609b2483c35b11c9240e7f582311fe923ae1f68c4c91d3235c4f588f30c92204440684050eee3dd232ec7c1141108be1b9822f0b46042467d812d0b26341c29681b30cb91ac6309858d0d61239e312800f0cd5235e46a88d711c9195632a8be891cb275446ec7c91411235e0168a0691ab2844411c7c5141120561b785a104ad201617e80cf062906560ca8f050fb3192440847d78b3216c20a3c14701891e662ce8d06891312242b443479a920d1a3c2c7db1bf1120e19184828f0733444d547458646201239fc3590e7d1a263448a6e8dff1dec5b146f785ae445a379c15316c105663b48962829b1dec392408d829a02320a3c1470119054e0a9808c821b043404640db81b6023206ec0dd0119038e0ac808c815b02b4046401b8036038a0aec01b02b9057e00d815e803300640ae411180320442089c0190225045600c8114849b273c1268a228d0f17747ad463f8aa6372231cc04f14ed167e5208a4d0c2a28ca27bcc9d14d912b60f789d288ff05248be41959e0a10140ca438b903e204440787830c910dde31c8a4e86a7372c3a2414f829e023219bc5910b2e166423f428f8aa22c6a136c5f5078231f4427897910e61e040e1426b86c22a14636873e84bf110486542538b322ca207bc35300963e0c71380f70f6e1ee4411851b1922214a0b5c16b02e619aa11ac109071508be1b985a31a0e29d411a8933045d08d62d18a7508f6341c0d990a6845f40342c6840a841f06cc38241f5948e35ac52741ef87d227a20f3c9f3030f18fc4f740c38a8612da060c12d0de6061c0fa8b45001a08d409686f3018607bc00580c10f861efc0068fbd0276079a060c6f306ee16a4727863d04ca3ef42e889cb01821a1c09941ef818643ac00680c3041e08d43df800d14b2252c1d9905883cf129c0f34187818604b400682350eaa12cc0c381ee841f168c0838eb483df107452c418786ee041458140c3825a061c11780c30b3e3f5c32884b2818704b43e18187066e1bcc06182f1041e030c029825304be0bc4006823505e60a3c11781ee8187014c11787c3025a061c379826d04d6007406182b30ca2003411a87d71a561642135c12d04d6166c31d8b2b102a1bfc256426b801a08d43df86f6845f04b43e18187066e1bcc115822f041d094e09687c3030e0cdc37982f104a609ac115820f825a003411a87bf11aa2d6c806820f09ed094e0068235025a1f0c0c386f30f7e094c7b187990fb2083e2cd86f6830f1f0c09686f3001a08d43df88d700a6061c1b8823111ca2dec3c282af041d061e4ef84a714b2295c61981871c3624a44b288e902d9235e3df87c311ae04b4379800d046a1bdc2d288270a9a1f6419b88dd0eaa107246ec6d104b21eca46bc00d046a2ec246ac01911aa002c7f48bed11ad235632888d491af099486148d58036025488948cf88f21b3a0adc811167a056c466c4010015232e322880c918b3c6c5c048b3970a26b2457c657157522b65c289b4914f26d44fe89e7149a2724508489d82920e9a44dc61918d5225e50289a51a3a2752260c4c11f55220e16d8d5700c2396215dd07b057521f6130837307fa0cec0d88fc690bf154c51c482b812a024c3c447eb962a1fac47980648fdf0f8c50240c5818a02323f5cab10c922afa3f3c80f036620323e8cdef14711f3e7b0800a8f5303a46fd47a58b4e1a523d0c69b0f7a0784362479f9e1e3c14618800a8f3b276466c861f0f3700344f4479783660c1a3cac2af05e91e4e17a87ae8c971ddc00540df81be023224bc49720911926324864b00151e4629681b100151e2e11886ef1e791e1e1b7900e8f0b007467747518f261e4434a81a70d151d363b6876f00151d167b48d7e802b025400a42678e06099a1e6c2ff05ee28441e689e68e5b1df465b44fb8e4e1cb427d84dc8e8720344078c390366002a39fc3c11d4d115e1fc84568e7b025404b840c8e3f0f74629470f874a0e7c0d5840e8e03362445346f188020ffc005468f8cb2002a22ec2f717b1034e63c845c8197154c5f4856900ce034c0658e44842f0a241d2418591fe1cdc8788af30e4a1c9c0059045185e2ab410b81851bcd19c67b887288c231a6468143d187a229a22ddc4790b63163c32184f78b261a3c2c741a383461a320d2c6e702172fb41bc404389f63dc402140e18bc6289a048c5970b2211cc2d9408f8366) (ReplayFast.packedGroup 6 0x19746be89de8ca7184c005865720c100c639784c90062409c3298a450b2e023c1ee86d91aae35848158a3915fa2962329c08f0b2e164c321867705aa002a018c4c90ca6291401885971aae104e3218647001500c626486d7138e0dc43298a4506a6338452a8bc3006226b4371804701d2043c086811f0db2355c109800b049e317420984d518fe28e21d1cbc3119e04341d1465389921b5c1a989c706e20c8c33a8a590ca6165c6ab8e928daf1bbc11886d28ceb0dc426489c706a6194c2cb8d570c26168c61081e319fe200c51c83ed0bbe354c2a1465381d2042468689ac8b57078c2a144c989661324515810f0ca6291432385970ee2296425984c91456043c3aa85aa8ca71dc452c84b3099228ac087875518d228e457d85ab8d9a1b5a264c77114b215cc25987550b550e8e369823909910dc650d837107371dcc6a2437194360e8c23686ed0d9e1dc452c875506f2194c5158371135a2ee4522854d0b4e0e6c257843518562f1c2ed85e322d228e21cdc46d0ce90dc623686ed0d9e1dc452c865314561dd43aa837906e2045c767805114722ee43ff8a450c263b14615839b0ce90e8e50d86ed07461f442598b6500151f4633a86ed17820fec37946758316194c515837106a6271c33a8a590ee2257a33ad0db09e61f74504895307c618c405583c9882a0ba42a143a3943619d41b883530dda1cbc22883c90fa215343f4836d13be208c205834104721b3400587ab0f5e208417a8a59054e0ac443e8153074521f64a6890d130e440c0b648238b4e1534376872f10fa0fec411487d89663d940054823839206cc77e868c8fd311443e885a70a9a19d4376833b067a08dc4c2820f03920fec34681330bb603748af47d18ca61f4451543c988a2286c3298a2b07921f465228eb71472003452c904f1b6d0f262a68371135a11443298a2b06a61bb439787d10f561ebc41082e714b215442c08db70d0203c43188a190a860fac20c841502320f223e8c6750eaa1dc43668a590daf306c1a046758ca628ac36b84510ce91b5e32983710dda1b5c08280510d9e1d543b88a5901d228ac3e88ec507ae10d45e38e9b0bb6451c51c47d194b2413c3ff46d78966257a329c6ed08e62f04329810f0fd1194e2398d65135a165c2c986130b3229142f68bd086e30dc456a8a2a86e33aec3b887db14b21d54397837103161b5c1b589df06de26b45c084f310021ffc1ee83eb0c62194c2a180e917510dc636b837104623e64376800b09660bc43d787ad1fae153441483071fa91b5e1188f990dda314c58181af001612cc16a90cd0dae12843d745ab90021ffc1ee86130fa2415c88181571c2e372c2ea45a38ca2193400544538f9a208c229812d10fa296455487ff0c26341c3e8422fa1d637cc40e822e88a716a42d185ab025a114a43ec81d025a217c5288a530f86277c43e91530cb9208e52a812d10be294452987c3089e2b4a3f6c12714711fa625988cf02191f5e23c847b12751dfe1808bf48b0b0dbc2c2410b8b26163c083810a8edf3854005403f88f211ec01f458582122c0a2b1d04f148a308467f904d1aa6078c475854394a61ccc86f409b8c66026a229ccdf22390d4e4e3836506ae3cb452a434f8c92204a131c5430f5505760ae81a9003105768a681a902b908365db90da80db2d4c3b0806c83433b1c19c402b904623744ea8a111702237450882ab0efe0c8c46e865d0f96176c8a58a110bc628144ea826301aa26942b18a030aca033c0068a130bea1f5c1068a0111f225d449c802b108e212c43288c903420d3c41941a188a637f42c280f880571cbc0068a1313aa0a4c6078a0d03424504015876f06a63e54393912105b204041a0477f91ba19743e585db229628442f18a0513aa098c06a89a50ac6280c0068a130bea1f5c50788f912ea24e44f58c3306960a3c1fb8e4314f62a541e38c990fc1158e10691590c763a442ce85d5165642a42c781a902ee149c7ba8d2b229a1cdc3bf912084c7158c50888dd04c5158e50885e3140a197446e87cb13aa283c39787dd0ac6155c17e856d062e0c4c21a81f106be1acc4de86ad8dd2007a2b1ca1111ba1f744ea87d7041a280447c89751272158c50682850d5a0c4c3dd82fb0ada10dc41946ad93aa19741ad8a0e8ac71cbc50885e3140a176c01587dd0bea452c46e89d50fae083450088f912ea24e43f484370ac61ab43f688d7108e20cc17d87bd03ba0c5a46bc72f05260a8c1a983190e9a2e541a1872702023dcc19d47ed93aa1f5c32e8a0f11f225d449c89a520c6422c74f87808d5b275432e86ad141d1fa632e8a0f15b615b44d287bb20ea3a44189834b13d51f5e472830914121f1450885f722bd1ab64f58c33216d12763b08ae484d70fa42b042338c5e1fa2106c20d0df22822106c8e511aa197418487db0f96235c1068a0b0466198c1358a030cba283c1ad891684d708cc501800d120e2812119c8d7041a282c3eb82331412284c19187c90f8a275450889330fda4302119c9eb046618ec5028a090f921f144ea88fb142108ce2cc820d14161f5c509865d141e3bbc2c785911a0e1144235810f134a04347ba82330d5a1b7c50489bd0f921f140ff82f113aa2844134849d04d51ab65dd8a0d228a1d3489086ad14111f5e3eb88d70c8a163c2c888211e3d1f5e2cc88d6841b083446b84730fad))) (q (q (ReplayFast.packedGroup 6 0xe261f690e086e7121c01880c114aa09cc059905514561564230435394b2003442f426181822954243803104e627d41a887bb0166415423e90f3093a2e7c1fb8e4301560a8454b422f88fa17a42db81e310060fb42a1412d806245d2060c0c107121f0c73b40c1845e04b40608a2b0b362314796422f818228ac2438261045e341c1b9810914ea015409b852d034e429a130c7c313be04b41a98a388183030451c812d806204b2060c0c113ea02cc22d803120aa098471389c684c309845228559018227d4059845b21d62e9c4d642618166116c1308c888183030479642618c3e185431040c18062098422989ad01821fb2130c0b3090e00c482a8d4114a6121424a8a4520de29640068a390ab21ef417c865d093619241304495816600c482a8eb908c328e40068460890b02cc0189055103a11865548354871300c422940ad801a02b20b5c6150bbe1f8c152816a861b195c347416b8ab215fc0b5866b04921ef42e0818f0172210c1c490228603184c059800d0c8a28e46008a2a83571ccc6358ea31c162eea0b7c54d1ebd03662f48c94816700c452840ad806241544868a3918fe154c5f487bd02de02cc18680d914a6261c42e8284806302b401889f506021dc452c8755035629545438d8f0cb902b601889f506021dc452c84b303161d540d58a5508fa28e43e189df0ffe200431683f501590d4e74289ac860306ac52a87c313be00c44fa830114b21bac87986d104263b42180c1ab14aa1bac397881d0f560c045228675103a056c2918742860306ac52a86eb0e5e20743d68279041906ae03e81ab14b21dc4522800d1472091415ec5e321b50916410822798720836324880c835700c44fa835121e602ac0d541bb85da10620d5c03121e611f459081ab00ee01e42a141ab806243cc4fa8351054200c4879880103561d7c52941ab806227d4247861321e62c8403e8a4506a21ad4486847d0a8623ac007819d07ee28ac20c8b8f06060c040d58a83143506ae01c8843152a213441688b5044e3a6437182450926107c24a407d806227d41a8847d0356083403e8a5921e623f4647848f015620045908a2b0c26150c15e82cd00162e3c23d8c1680fb06ac1c1847d001a28e42ef87e304920a941e2807d145618542ac8dfb0cd6170402e870080fb003401889f51472177c3f183c503560834259835108fa1cbc0dd86130c2e186c40b854307ba01f40e084190cde0b9c17485350f5e1bbc4e3407d88fa003451c81bb0c3600c44fa85df0fc60f1430b854300fa06ac10684b30752184c7bd8b3308f6205c1ee82490d9e1bbc4e38219171e017432a41bb8356003451c85df006227d43f183c507520834259835108fa19a43358535037610441a9800b0ca6142c23d85330a861b3c25d86ef0b7e271c3dd887686a711f415e8bff0a8604ec28685c2835700c44fa866306a2436c0d585df0c41083601889f506a628ac23089ad020e02541b88a59041a123c51c861315f611e433c4461806227d41a98a2b03160d4423e8db3038228241b88a5921e62cc4055841910020b142a143718ee22ad21a9c8fd14b2003451c85df0c2a156486d87e30b8210041d48e62841b18642ef8c211aa608320d5c03113ea282417f83ef148a390c0d5420d88fa323c2d541ab9642200c23e86250a86374450440ad814a150a018c031145602b452c837108fa06ac4e38353041a295437185630cc623ac230807905d20fac20c80ab10022c74166875f049e24540238a9888c30a3c475847d08c2237c2a1447d8e62294a230c8eb09e60a3c1e4c0a70a8508360d58353015a2964264872f0f861bac4ef820d0cba0f8c00188270f5a0b9c275420d841a1bac2648371090e00c40d583c91e82002c00e872f07f61bac7a090fd161a1eb40d487d287931bac23e86ce841b1bac26486cf0f861bac0d58031145602b452c8371090e114423b8485104e413c0018c890cba363c51c41ab89923aea056c031145613240068a39015a0f74202840307fa002c28581ab0dae1144296880d10423adc52241ab8ab2271c1a9820d0c5615fc86d818f0fba105a056c0ad0c26003451c803114562c1c4108a450bbe2f445c089ad13be0db43d4833a815b132440b4031899206ac0188a59102e0c8c7c28e92806300c423c81ab0792043c20580ad07c61bcc50443c9815a06ac018847b08a20dc45d6800b06820ce415e80e90fae04241a186db0dd61bbc4d68a55138e011c08e8493023e36a42768513079102b60d5803108f611441b880ad175a002c1a08339057a03a43eb810906861b6c37586ef135a29544e38047023a124c5908803023e13b40c983c982d2150a056c03108f206ac08783410462271c20580ad08f60dc44018613079219e40a98a39018a1864063846114890f260d5810f068208c44e3833b06862c840c5820da1b602ac3ee84f3079106ae018847b09920f743e8800b080a0fec52c81ab0dde1b2c4e383530cee0ba410687dd082906ae01887db08f61f44005840514b206ac1fd81b3021e0f7423c84c906e2121c3f48231046e271c05680c5018e118452281030cea20a2230c10f031615cc19186630f3211844d68a55023a03f44328be91642200c45e86348fd3132436847d187ba132415e823908060fe452c86d10cef1bbc1a984c90156083459087dd09e643842a146758f86) (ReplayFast.packedGroup 6 0x38d40f68b79061a2fb40d285a3041e191c0d68003074e225c503404b96be168456f86e7020e163c2989000808f274c1a689b91e5a279402389e1043a1b7c03e89e70196276c02589e9095a0d142c18f4b163243b44ee873913b21ee46198d110d8a0cbc7ac8c188097032c4ed807d13ce26e479689e5008e27844d089d3069a012c3aa89b913c230fc4ea80ef1036089a077c9dd0bba2f443098ab280971b7c4e9821d134225b44788931009627645eb86c718de1ee434c86bd065203ac1ee83e5105e3eec7008be313b9032e02389e11e5a27944e9834d137200344f484ad0dbe274c10e89a121da1ee424786c5065e184c22880e901e6165c4ec407d93723cb402389e113a626841a68c3f13aa01f44ed800d13d20d147a58755091e184c0c289de80fb08744b688f100fa276407985590b023ac4385407d8196184c03e8f308197279406580e90dbe087407783290f722d4436240ef87ba07bc40b875520ee34f44f140cb8dbe0874197832d07ba07bc3dc807d18e22f5a023c9a113a60d344dc896d11e224c4077812113ce064c4ec804713d212b410a8fb7091e160c1198b2101562c7430989dd019603a4195832f0f760c0c10c884914f621c454a882f0286179c25e85c4819725b447889310d42032c4eb404781de04844f38047023f457463f404793423cb4077812113ce274c4dc834d0326276403e811f01d2011a08fccaf0ee22ad46e1800a808f279c0c989d900fa32bc08f8047065e084c7f283710015047e657877b20622ad41ee800b065e084c396407d8c2619144ee85df17a1011e1ee807d08e6275c023811f03823e3c4ee407d87ba1dc44f289e7102e19144ee8ced00fa316a0c9c0f30ab216045f38bf11d623b0c74d84510c2627744f4819307ba39920c9ce6901e625b4478893115560cbc0558b1d0f72084c10c8e03010a29ec4f18891152a130416387310e35048607789a113a604844ec8e6913aa064c4f48349895a2c620c9c19313ba04b640d812c84a31924018419393b203cc3ce8bcc824303bc79689e51342274c1a689b9024227a41a285830eaa27a4256857312da24c45908803046635e44eb80470dc609440c98213059a2cb41dd4193808e25b44788931049e0ba46bd88be8243302c3b88819167e2c1c32c8985176e277a077cf2d13a60d344dc89db01de274c4d080f3001a27a41a28755095a25b447889310c1a085419787bb0606084c1668b1b189e160453d8451105e1b4c6fe913b13ad03be4dc8f2d13b600344f489d913a60d341a28755095a1ad44d0896d126204843848d7913ae011c0c981c11b8e047c49282e901de2df20c9c9db13b21d5400689e913a625b449889dd0c76317c3938ee318663cec6488e670a3a2162090c9d90eaa27944ed800d13d21ad44e9834d137225b4478893113c61d7c3ae8d7913ae011c371880304a2064c736883b10b222ac0e08c8d0242105c29d8ca8868b1fec180c4ad100109a61028268824f1f0409342498ef219220fec2e321dd056e40688d30c91049e40f812702b6100c324880d024e056c0dec403080a192a0adc81f024e20448028648824f049c0fe82450eee2f2a093c7bf14ae1f0c0068a3913be056c40f8ed5002e28ac09389ad1be606f43758b07041e25f20dec9c70cba277c4fa8345049229420adc7c306a606f440f815b080610143248b3d0015056e18081bd0f823cb44fa815b07160d241b9438b8b5226b21b9cc3307ba2aaa1a9c59b06a616a44d383010cba1f0c4ec8da520cd0d4e0de8353080610140058649103e2aea1a9c7c10b361fec27f85a50b52286c52889f51c4a26b21a7cbab13d90c060de881f07fe10043e741bd83fa06f2130cf41069d032e2f180ca837b0e2c0de87c114a506f60de815b0b5200341308a3b1e5a1efc52f8127135d098634b865d0ff6166c27f8bbe8493087461e41fd903e126c3ec41bd903e06ee7d987d882b7198c3e08b6e825b056c66086488063233440840138026243423e803114b2003451c80a7025a178c2a98c7f162215a42b582a51086018c43588a51cd6108421e416b8bc61952096c47d00ee01e403d854281670b9c3d84031816638c40189055121a11f4529898720d21ccc7518c6b17fa0fb405388430a86382c42a851512862c9a060c00f037502b602781fd0a9a169c65884b9085a03740808134813b191c757401380262964018809d07da2aa4400409d8166030452a801314b238c4243803104e6415424e847d0791004e09684870062030452a82730166415423e800d147205ac5228821002628ac22d87bd013a0d5456c822f17f22e341808755089602e431588130a8614f41ee83c5037a0d9c20b401382d6291441084870062030452a82730166415423e8645015a0d9c7c7880d002622bc1ee8755001602ac36086c30316101422c8543044627d20b5c00d1472121c01880c114aa09cc0599055121a11f42ef816b14561f8c18e8249078a19540608a55090e00c413985df0166415423e8367038230345e885390c26186c130412d825a0d4a130c48b0a8608be36282cd0d8104b601890550166030452a848704e6243423e849d1c6204b43f183c50a8601dc0d58a52825b1f740968663218904b60608a550166121c018827320aa0dcc24e822f14721f747188261063a15cc5228e91135a0d9c096809f10b2)) (q (ReplayFast.packedGroup 6 0x86c49a81e5126225341f889290f8a257401688fb12923a444a2421b807201dc4b0803707d20cba03bc3b700ee24b4171894106e2256401a895106be1d1410d407780ee252400689450bba0dc44ac81e512620b8c4a08553006a25445c289290b0a24d41a5821a80ef00d44a886ef05c625040f28931006a25441b8895900ee103449440778b3a3b9403b410b8dea11cc2d0810a806b0dc401a403b901e2034844830c806b0dfc4948959049e258400682e312820e4c01a834306a20d6c1b28935126224b40848f6b0846448c1fe82bb061a24e455e895d07322c4201ac37f125225641718941049e25841c98453129a095c49a8035125a1b7c18e86970f3e255201ac39305c6250401a803b0df6205449e86dd063a124c34b8535123e255212bc03904ad114e1bf892912b20b8c4a0824f12c20e4c01c80371ed6016c49a893907be2e3a1bfc95906ce114c1bf894888a700d401b8d0a86ff0b8c4a08959049e25847c78959049e2584006894505c625041ee837f126a10141fe840312720c340058abd1bca25721bfc95906ce00e401b832e849f093c49a835100722534127893504af00dc4ce837e84a3190c3cc424f849e119c496424f849e24f436e8393007200d401d8493164e1b1c29a8955129a1d5439b86fb0f55093e1718941087a04242d0825704a60944127892d129a18e40e4800b0f321184309845284af10f417189410b42119c496836f04ad119e1b2824e88c31b6c36f91371259114e1c9803912ae1ffc4aa87550a9a1be470f425186860b8c4a081090726094c12881c90c8e04dc34984a10b29094617189410212002c12884230d1109464c28be504a1093e36f8393007200d401d824f164e1b1c1738955129a1d5439b87ad0f621be449e8535092510f649481e5126210361b083f1806a00dc6f4439387260ede0f2893087270e4c4b0800d128a208440c894910c225721c9c7fb0726256417189410072236401d8b2712aa25343e2895d004a24e441483c1076e31fc36489450eaa18ec0c243b780ae02941ad8b81150a03cc6bb43939e5a1efc413895d005a25221bfc7c912610dc63e0894c85c700dc01d802e84a30d6c49841e58f9225320cbc6ed0901059e39e840d05c6220a04fc79d13b901ee144828102a60524268807480f3024c04a80f10e1d01de186902e8047015c0118dc10099015e02b837080b720841228c390eee094202cc08d00e9015e03b807900b201ec02b805b02ce25b40f2809f032e265a1a2c6431ddd09861188b5883cb059c1ad896c813f0f0404f41978f8a437a0b8c0130fbd059e3e4898682ab1da439c81458e4e1eb40aa82d105e9026644c82ec804f009c42588c9108607cc68d80cf0f7a0dfc6ca4025824e077404c8a6b028a0edc17c8345062600944e881f31a4a258401381e51c921f8c27981711da60fc434e8fc4828b0774093809914d60c2412081452286065a0a2c1dd0132049c53583b706121f8c8a188ec8133051412080a5013105160b383b70fc60c24669814504c102661f180251376076404c4167824e39241db87e309e60094151802703ca0be44ac83e313762c2c0ec81671096210c464839305461c4439a43f1804a009c72483b70fc613cc15181e510860be41c9cd1b0f7902660128e4905460edc3f184f303ca009c04c4317824e381c4d9426191da065e17c81e5004a009c1db87e31c9213cc1b98fc30f7905160128e4905460edc3f184f3004e079417c83e306be23b43868ed2825f04bc09985a700a9009617c83b7062e00940f28e490fc613cc0b8826107e220e476988710f7a1c441c68393032e02c463f814487e30be40ee81271b5e2e5c1f18a6a84c30be41db83170aca1f8a0eec3b70fc6003409384e5087a0edc3f18e4909e60fc441081e505f20d6c5cb87bd15ba0c4c47680f303ba211c769870915a61a743888013071a0e4c1ee83df016220cc4a889350ee21b94130443d876e1f8c006812705f213941ad8fc287e300341db83c98fb60e2e1cc87e286e70a8c7f78dea824f0e2c1b983b7024e31fc521412787161f6c093839917210e2e1b9800d1b19083e5f6820e86e72e041f18b0b02ce2a1427982f91b5e07941b98add1096232439a87090f82004a1b9c3b705f235f41b9904721d636121b9c3571b0107965c881e506e3264c03d807900ee016c02b80590f82437a0f2c5e312fe17b44c183b705f22fcc4b281e50aa215944bd83131d220d2c4b841e586e225a417c83b70bc6392439787cd12fe0794067831703e2261c3568d310d65079617c87bd1c9201e403b805706e621bc446814503ca3de21b9c2f90f7a016443f8deb172d0dc62f1865b1c9201e403b8057076e0be41af83e3062626ec58580cf0aca05143de8871111e07921a9ce6b0add0d361028b4b0d650d166c689d106be29aa196c61b0d0d089e08483410472089c005432ba2c6456c19d42278b3a02720d5c731035508662a384450971051e7ab81468197032c39342158e4e1cac29584dc83df0e7c258870f05be1b42078c39f07f60fe400540ed81e203b453e41a5914210f20c9cf3f1019048645484668223037c06240f3878e373c70940ef8466213c7368df0819739c47a687ae80fb18546748dfa809711cc37386d51c6a07b4025807d1506165c6ec8111035e0fc400183a7005501f602586e70daa) (q (ReplayFast.packedGroup 6 0xc4c61e8b5d124610541608243015e046413340b181a200945204099804a29045cd80d113e10196502802514820eac3438a3f06b60be403286130162034460582e713e228ec51b83df00be0c2c876861d1246026420a40b18d0e28fc1ad8a0505f20eac1898a430fde18cc20a8417061e05a405080b11b4d0b9e5028025148220943098687147e0d6c0688c0b122627c451d8a3d16ba1a5c2bb8cdc80cb28140128a410d0e28fc1ad82f907560c4c5cb8905040e254c51b8a43104a244c0328a3d13e2156c61e8b5d173639a40eb80f502d242142298878840f28141738207004a29044a9806514850b9e2b98687147e28141d5835b05f200945cb83131482254c6a68a4300ca27c41ef8c3d16ba248c20a8cbf04860b04057826781f60bb44458866840f1a1c51f83ab061227c41ef82ff06a2241451383e1172e0c4c61e8923082a07c46d0821303ae090c16082e713860bb4103826711261ad4286856280cb281440c88f301a20c345138065160e203c51d876b147a1a5c3e390a313b5019603285438f8e276a032c06507ba1a1c51f8819140a0d6c1d5841505ce1d0c2a140d1957e2af4032408b8d0e28fc4d481f10d1e03441e08a85142e2b6c39786f901151d9e2fa86a10ecd1e062fa8bc709e21f923b3cb8113b500d658d8a1900691c6e2598bb68dd307fc3748f448e332c644ec45578ed21eba0d1c1b10345146e28d808511a21d9c36e845b0d8a1ef40f081630cdd155636e8c9a8a872d1c55e4473806211ca28bc86d02c911ce39c876b0cee203221dc7710dca33f21f2c47315c10dce3ef87e3014e0a9418ac4f10abd0c2e11183e50651076e2f189050bea0b8a02fc3e700be105a0c8c4150322106a0ecc5f70bea24143de83730fc1034606a8687147e03442b5856d086e07643dc8e7283b317dc3438a3f06c224143de81db06160bf41f885390fc103464828687147e035451c83610f6e1eec2aa85570cf6034418a83c70f0210ec0ec85430df6270a0ecc1f1120a10d421d86b3063a018c3978737081a22c451e81d90e321c6c28b8d4a8f031a1c51f80d50ada1eec73947438e9228e239ac5e30bee24142cd470d8b321c3209cc4c105760b8c40084c710ea04e2396c21d171d1c461b48d428e1b11cc3768bc10b7604342c9470b9cce15720dfc1bf0cd502d62f880b484cb08cc6fb837e80c3099403044a580e61292380c7271e9a1ec209bc1c9020a04da093c1271b1e1a1c47d8f2c806330e4457830d006110a66db8b1708523c9a0b2c0b102ca050a093c65d024e3cb20e9c17d03a51bae0a983a08da708cc0f183b68c1b1b4c0e145138a261832369c35f10f11b260d9898486630b6419846bd82f20572291c6110a4507760ee89dc88eb11d462c44ed8e06152425c447190ca0e4a061c471018509b61368a430d0e28fc1b283ed120a05b4356426d8d0e28fc1b280a70cc6290c513890504da18d426488c3117a0ba471883eb10f622a451d8b1d100210640318755038617d46bc87df142e13b43718c8c84db1a1c51f8365148624140f1826d0d5b276c350c7c9147109b60538b8104da2a1234ec8eb014e154458d8b810a7a2a141f5826c8d1f1f244ed40ad8e0602b2344ca4107322e02343c7c1147119e648d8cac8cef203c49f87248ceb1cdc37d87250a3e1eaa183c09701260c1a337c3930cb7221411240ff839203fc09846558e9e1fe2329c10d1ded18e61fc8d128c43025c3bb87928c1b0dfc69b45e987fa33cc5a14099810a026219ac3350189170e2288cec80cb100c03245b796b612cc7a0800a8b573cec4f445a9948a2f444d645a38b46002a2d2cef317fd168e1fd8b0c862344c4188459b8e661cc415d4595949628c48288615001a28fa2c1c58b0b2115be22585808ac728ec5c68a168ac327642ac89da80af0fc415d403586fe0aea013c03500ae009a1b9c05706e5157e02b8ed284d700d402b826a82d700d402b816a81db00d402b80ec8357015c0d5455d806a015c73d40ef806a015c077426d80ae00d413644c780ae00d426340f7806a015c07b4547806a015c32a418d806a015c0c643af80ae0eba2a1c057006a36521dac03500ae0ed229ec057006a158229dc057006a157a103c03500ae081a29cc0570f01058e01a805702c514c601a80571ae10a1602b82848a47015c76e451d80ae14f2286c0350ab9142e01a889e89d7015c84844e580ae00d471644d1806a015c63e44c980ae00d442c44c1806a015c53f43bb80ae00d41dd44bd80ae00d4786413d806a015c09e416d80ae00d40b644b1806a015c73644af80ae3e72250c03500ae3cca24ec03500ae335a24dc0351a29028601a80a0892b015c710448b80ae382a242c0571a4d0d1e02b8035068d11f601a80571ab9119e02b803519d5118601a805719b5114e01a8834887b00d4417440d806a20ca1f8c03510590ede01a805714f50e4e01a805710a50dfe02b8035109d0dc601a805710750d7e01a80571091021601a805701090d2e02b8838865f015c425406380ae018a18ec057108d0b8e02b8a948577015c421425780ae00d4422424f80ae2ada0f2c7850fbd075668789c680ef1ec47fd82f480731c0c25740378026316a01ac37112b210f40f2892d00ee25841b88959006a254401c803703aa161449a83e9171d086e2598fd883cb07541b8895906ca) (ReplayFast.packedGroup 6 0x16340848af90702138437d843308821aac872415d801a0ff4035811305ba3a3c1688097229a057403884e100b60c1c2c6843308821aac35290e482272c34146806f02b901ae1fe800d02260a0c0354113a07e021a035c27100b6017c0358e8f0226043c325411380be01ac747800d02f2172408941798eaa03a4006802719aa37ec52481130b721c7434b8771148d044e3f183a916861ddc0d4800a80d700341fe83a317d603a430981b1061a044c1b6800d004e33544ec85c91701017e1fe800d004e017c0358e8f02f2021c14181ed0c920c341a08a4d0f5228ca0bcc3fd02f20d0418f8eab16190c7e0358e8f0276016c130c61304ab00340138399052d05e6074806b1d1e184c0bc800d004e19143e48109149a279c68e89b482f32f34519406b80be0ff4035825502f239d45864179801a057403781790c0e384212ac3fd1fba0d02035c05f07fa00340358087873e021c1d3406b80be0b74325405f87fa003404a809300be06a4082810f0b460e8c5f5812700d61f241c0405f87fa0d0402f8e8f100e06b45c4405f824e0ff41a0821314d229943aa805f0de608a420589cf14be1b7c83b405f8ee2017a117c6b30f9219e202fc095003a017c18f83fd06760d04049823d0f1a3a541b7825500d61acc2168cca80b30164393406b936a0034013806b149a167c5f1406b824e003401387fb14d20c8c4da8663104209840ca8a5f14ca08bc2a683bb077224bc3bb806a877720842028e568303013c381800d0a9a169c32486930d1612e40c085030c1d0ee60ad89fc845f28cc2ac869714463e2436e8555045e3ac428d41278f7e049c68f42a9801a009a0f5c1eb0551067e0cf8b2680870a1c72080431cb10e8e0f683ff18e90cd662d87e1078227720f9c1f308790b9e04a80930b450b966fb86d285ab197450742bf9b1a29aa02bc4c3097e015a07bc3c106b62e043f085f30be21ccc0b682e311c60fac07b40278d42276c694802684db125417e84c4801308940ef80091741090e12086df07020ee44ab40fd877e2ea47c880fc840f046c24280fd077a3e42095c1091a0e165c23c900319f60d04205812b066a054c5d641db822e046c074809083b31184002847c834b0f8c76f8952832f06941db4139903211ca08cc2fd081903de07a8623076d03d612b87fe81831b0c363869908c502de1fa8b3881530e643ef408b8e663732043c179003101fe4a3862500cb390c25e405f835a38ba013c0270d11012640c8b06804f009c521805b140a28e4032868e80730fb426440279472348c10386870cc628fc48280270092289a013ca391a46009c4f880390f3226a404587c90e7e276a024c69d0d1d009e01389db0486009c4ed804907d21a1c51f83510cc624140538801091e2c8402f83c300fe15cc6278a19032e04e41668cf880ff1a1c51f8351004e276c02483e9014e017c1e18b21091e1fec331890504da1d9c15d82e31176225431a807f0181017e20b87e1082a1f8c15081db014101263438a3f06a2241452187c71482029c0548a17010e14d40248a2702321d9c50283b107be0bfc5ae8daf071e017c15d80b71b6101264108687147e00e4482804915e228ea024c55108b6242c36e80f70f422e9c246849301ea10dc024843d107d021e52187c7148220843438a3f06a200e404340a994861f1c52088210d0e28fc1a880390a9a021e16a83b116220f7c20b85db1d81009e69183c105ee1a1c51f835117021f842fb85f50152021c2b282a3004e0762133c45b04930dfc74683ba832f289c48282bf014e00d201cc6ad1a46081c3438a3f032e290c01c8a270cc6241434e41978072289c0cb882104ce184c58382bf0ac5065e12489f10d0e28fc1a888210c9215344978197138628ec10e8c3d05ab016c50240af87be02ba124c8210c92092446940398c8a290c3098039091e27c2160c7ad0cfa1eba057c2ff076230f4663838d04260b9201cc6451486184c17382c10826099c01c8687147e407c1a089c3047202ba01cc2c10db6190c209826704921a1c51f858d0b12100c1d18283147228ec08686dd0dbe285c4e1854d088200e2160c2c11482191452186430826099c30987ff1006127c1f687ef05aa276c5c08a8507c2100c1438a3d09621cd2201c0f107ff1af41d343e18c8a290c16086871482276c542872f04ce104c3098803093e1fbc3218249203e0d0419d8381042608e416c859d147603c42c9895715f219c451e42d584ce104c3228a430c26200c24f87ef0c860b541a0833b05b20c6c07842d584ce104c3228a430c261ffc401849f0fde09242c68a79147a1d5c6ab8a3a8583150c16089f10c8a290c20982670492184c0328a0518aa28f43ff87571476444411c86b0858319145808a4284cf092413382c1101228e420189f107fe281416f82d5176e28ec61f89c30df61eb439787491e262902173c95314090b067b68a4284cf0f743248b49148509266328248842b15d410a42498492290a03dc54d0df21eaa02cc725050e0a0403d800b099a397402c42438f8e2902103c6a113b61a1c1ad8a3e82d3104c3cc41199486208401840b18d7a0e7a032c3ab07061a1c51f835b00ca290c3f7809997fa0d1c4a94065870602643098207146e19140328a26815f1b7c51d409987560be41c18687147e0d6c04c80b113e20f7c032805f172e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c655a86f10016205c550861302760952021c76b007a02a409180bf00860e1c006803b0c12195c40b8ab517161c9c3928059072e1334058807503a2037c0c440bf807600f400d80bf14ad05364e9886113e502fe006907d126e1f8a057ca4714be177c77c40438ed602fc0a68c55007600f40ae8449029a0034013876b003600f401d8043017e205c30980af02ba08fc2118bd12079057601e803b001a0e62057c1272212436c66685df14e2281c05789f2829b02fc0549088817f049c021801b0ed60c3440b80bf029a002c0d7815d06ba1c1a0aec76b017e02a4006815d1ee201cc27a879282bb1dac0548724829b049c02180a900361dac23785270a421c1c39487af054e188205fc76b061a205c05f81230de202a43b5872515e6147c31040bf8ed60c344068043015200ec01e801b001a1e8c05f8b8b0732383a05fc1270e0e0c3440b83dd001a0d742c7808f01d216840e8800b0732182429984d7021a453405f840702ba053452f89cf0e5a27f20a6c4d7099a05320aec12709ae1334534814d8fc60ea410a404381521dac0068123171639040a68ab5061a3fa40218e8f1db2380a0a6c14d0076006c0d98a56829b049c05481231c821dac5c5814d007600f40068d45132a1bb44af86ff08da1bc42178f710dd6205c0e38af909ea05743c881a704b6096427685af01ba31da0d9c03d01521dac0918b8b00b239040a6803b001a01843778ddf1c0608ec5a183a90715018603086ce832b0034013915d15ce07745034123807600f400d8a57001a0e64588802a8227049c3e540a9807a1cbc01d800d015200ec00d8a568087010c035cb5b001500ee39c8819007a1dac559803b0ced00f63b5803d1042203a01ec05b007a1dac410806b1182038400d8a5081c300345cc81b30c92261416d8e031cb210c427d403d8036044c3788a090ed6208408986f11226232c006803d146603840ca403d8ed6006c035882107ba044c3788913007a003401382b90bb608342f18122841b153441085a70d2a1a2c0e58649194a3fea0e7c703009e169c77f403d919600f20cacb11146500f6093800d004e1fec01e8a5513ea44540e784ff0329073e3dc8a2b121a2b442914195839e06541a78a00839f10ac3de419588b615ba01ec00d004e00f408b819513fa23d40b5419586a2057e0938a54807b00f409cc1271f72073c4fd403d827200f44fa41398f7615645198a0307621f8c2de838e807b243401e8a091456189c17f852282271dac737408785ee148c515401b803620843b580871f2a0832043c01b10422a9200dc76b0e6e1c9425d800d004e1fec089801b010e04e40af81170f9213fc1cc8229032a205a114c00d07321fec27f802707fa2b3457585470b3e16fa0afc76b0e6e021c09c801b02be1c9210ac1890429057e25d800d004e1fec3e484ff0732057c0cac6130b7d057e0068399004e205c56688fb1159021e3b5800d02be021c3e487c5102e0e641ee8ff6810f065437c815f0036021c39b876b001a1f243e2802b102e0e647ca8acd1bb62e443598d8b146506563b587370e4a006c3ea81170976021c81b8819001a009c3fd839909fe06542cf81ed8ad200a42a3415f8ed61cdc39284bb0c261f140ca401b8ed61cdc39284bb010e00ec40c801b02be0b6c40b8613032b003401383990aa616fa0afc76b0e6e021c39280b1032a00341868ddb102e057c217800b0d6606bc3728c7a82bf1dac40b8737010e1c94058852720722302058cab517160a1c005830d0161006e39b876b007620643928087001a006c40b8f9502be0ff4200839d072e002c0e884d70a4e13342cb8609042a3df40c4415f8ed6006c40b83dd0e6e00ec40c800d0f920e647fb401b8e6e1dac01d88190e4a021c00680270c26196418686571012074414386f704f60b640f686f90f5e182427a87c909ba01d41ea801b02be06220f6c7d50f5e1bec11e81ed136a26941148b10847b049c184838100560ce41cc8b91114d07b640581ed0453177c3e489dc83db2f4421f41138ed6044c39b803b024e2064534800d118a3e82089c76b0e6e044c39241b186e640d2089c4bb0f8a044a0cac6f9001a16840ca84f50a3e3dc421784b50d661f2448d41958b421ebc16882a705ea013c25b84b908de10ba089c127001a009c51885590b2a29a466685be8163135c293858b0b2d021e39b8a9a80d720840ca401180d6017c006805b010e0e6400887791d1e184c1838109022500461fe800d01620e8c5f5836d06362d0c2f481a9061a00440054087824e017c3e5406b87fa0d04035840b04722c3409d805b0ee20984747406b824e0ff41a0821300be003401381b103da08a41d38087035a3a3c02d875500d629520d8c24507fa0d040d8823c848b049c02f83fd06760d0416c839f06361f2a089c171136a2f4452640b1961a044c05841b180b60ff419d836b00be00340138a5702f3004c19a415da1fa1eba035d0551dd61b0c52f8037148d017e0bc8e1107fa01ac1a082d903d631d464f805f001a1fec02d81b11e3608c412e86b3086a057427f856882f305e402f41b1847a1dc467686e51d1e14b44038f9682f3016c1d4800d0791057618685911d1e165c24c877716a901ae1fe800d00d60ffc1cf406b824e01ac1fe800d0226025c16e82d905a23a3c5f5815d07420914183810d0f92) (ReplayFast.packedGroup 6 0x38541fc82390617085419c430589622002126c2450eea3d0208dc09101d2046a0fec28317f905760ae858e821b3fac7ef86ef04621cf408781fd05663ff4086424587460dec005422182b209141ab8ebb041904fe1c68395075e04fa0bcc3a9072104fe09f83b6827b04f426185be827b1ef414b83050279038640d81ba816309344da406b9b6e28ca00fc06b13ba2084058801e817b1dec40d901901c23982054c50f0ab211944558869015203e2058cacd160d01ae154801b0cc6007c3b880b10c261e7460589e7032a05e455a8caf0dca01aa058c0bd055223c4334866b0a6a0704058816b13cd02c6058801e817b177415440b1863e277a00fc9df003e1f144f38057a2ba31fc154401f93c2006c4f1815911e20aa41c187c513ce007c02f843b13a61cc4399805b13ba02c43f183c50b360a14171886b00ae1eec24d830b04420ca41f38411076e185c33540578efe2b4c1818057017910ee15489e70fbe178c4f34439930a1c6a0d0c6ed034110be11b81a088530c2400542df97ca0b7c211440783960e3c346419b8c66066c628434f8c2a0d3a05ec7bb01790b461688438880b1db433a4059971601620e2c36d0389100e037874087ff16d430740198b6a00621fec5b509c10f862da84dc804f175c01343df8baa009a1e8d107004d038e0718026829f053c01343c989aa009a1dfc603004d052e0a5802682a30544013415782ae009a1ddc4cf004d0ee6300802687471944013439d8c82009a1ccc63d004d0e5e31d8026871f17fc013438b8bfa009a1c0c5fb004d0df626c802686f7193401343738996009a1b4c4db004d0d762698026869f177421440818bc602021a2c8e10a710cfe04b869e849b09346b643358dc61c42076c36916d1000600080ec815b0db405643258052142a18fc8190875030e37680c284bf1b9c12f431b8dce0c9211ac59d04690c262cc8344860f1dc45db42dd95d6074216dc48704e50b6640c87ea8083006c02042d1a2860afa15cc42d092d0a362598eba84873e4c364824281a71744013409f8ba6009a006c35b19a609ec1a1836713420b444ec809f051a0ae400689d7009e034c37a8b03219a172a006c2d113b20a3400642d199a609ec1b389a1159a3e4a006c9dd04f60d0c2b9809f05a227842b98cd304f60d0c00689910afd0036669827b0686158400691430e3e200a168c57318a203a419f8b8d07ba15845a0879a851b15cc04f8cd304f6084c118905d051a275c36e845b231d0a36669827b04620a3215cc27b06b60d9c4d081050686404419f835b04f60fec2d5428d86ce034c4d041758bb2009a05dc6dd08b6374c05d87610ec611c2069cd3901a504061fd833a81a70a1c00f801b2286034c2d385a1026e2772069c01f0036450c13d80d313aa04042d583e3004e184c58c8d2113b21e644ee40d3803e006c8a1828719a609ec06989dd102a04de33089d881a7007c00d914304f6334c3819137009e0d0c0c081370a9a32c40ba89d912de0adc234852d01a60f7458c8eb3004d040600f800d04f6334c3819137009e0d0c2d586131a0e027c09b854d196225bc25c8469095623fc22640d384f60d0c662810101a604d20bac1750036007a0bac75504f6334c1b389a1003e06044ec914310021ffc5fe8ecf07ba184c4ea802721061d3200fc3671342334c13d801f02ea06063cc8413045a090a00fc01f004e27744f1828720ba09ec0c0889b22850606008819482eb007c2b089d9004e41744f1869706ce2684669824104f60c8c0c08b930eb61d6400889d502ea275c36e845b0f7a0c143628b8d0c5619ba0c0c9d920ba334c13d802706ce268476789e913c615544eb81758e0644dc4108180803f278c1b389a120ba334c13d8343001a450c5c9828d13b20ae400f855513ad007e00f804f196215342d38eff097218f4293852f056e372c2e9868d02ea01d422289de857327648b989dc851b0424748881513ae1b746418bba850f279c1ad8d6c848704241b7833c824f049c12141db824e076a141c1271b3d09ee093912484c3049c2ca4091824e0242020c12700810976093888882c3049c0b0401f824e007a12dc1270f4d096609386a684ab049c8714245824e429211fc127217908f609390128477049c4c44229824e16b210ac1270701083609389cc83bb049c52541d1824e24620e3c12714c506fe093837c8367049c1bd41b1824e27ea0d3c127105106260938a20830b049c518415d824e16ca0acc12713c902fe09389b28087049c52e403d824e1c1a01dc1270076292c53485ed00360afc01e86130c32009c02187550e9a443c1e84043824e292c534803b007a049c525801b057e1864013861314d217b458882d5030a295201ec1270bda006c15f8b1105aa123c40189fb07ba354c021803d09c638dc1d490e31f36108c3e48c46807b049c0df891905760f0c3f1403b824e292c53485ed00360afc48c8a310b2a06fc58882d50076009c71b83c3007a01c427184d30576056452e8d830087238c0f1837e807b049c8718bdf114500ee09385ed00360afc58882d510060f74767875520e6295439b87e300b22d5a00dc01b007a00ec02180be824700a45e38900817f003452b890d07321c240d840bd8b7e17140cc80bc8163279c2ef89dc8153364c2e040438ed602a4091803b007a02c402188db08e9)) (q (ReplayFast.packedGroup 6 0x152c35183558dde1c02199c7c514b21f1c19983fd07160d542a688250902184c33943fd84f619cc1fe86290c5a24044f78a2d07d2021a240c68b0d2226fc1ef433389020d54376854d104a126c1c5841d12961d54309895f0f56034c3a78332893737bc4a5448186aa1bb42a688250736120400584330936127c7f8449b86aa153441286ed09020e6c00584330936127e3aa880102ff0fa40bf449b904a12043d58c090fe6327c0f74433871610fa1aac7c7093e41541aa8a3513fe40944f443558f8e09ec24f867306aa200424d8b93092210cc1a3c3ab068d0d5682a918b23020fa43fe917f222a0d544f7449f94b21f1c13d849f094e252c3098def071600ac1ef80d30276377c1878b4f13a5127e879849b8f8e09ec40088030eaa184c24d849d963228aa24dc82507160f7c0a88a8d01671fe41d48fad082a152c059449986a227fa24bc3970f31090e084879904a6090a249c8c713c105a67c983f902d1123e3ff862d0c5e2b4c17d89571c6219ba242c35906ae02fc0c0820c88ef09f40c08cd288eb0e5c2c74473883225ac20b41e183c20892238c399001511a61a88c3c88cb115c005442b86ca0d9c1a889c7135a06044fa43f788560d441fb442b91d627ba1fbcc4f08560fda04fc38b013e0d741b48fad00ea068c0a8821688ab0e5c04f4425886e046617d8118861b20646058771002e1bbc59f830d08aa0bc481d401790322c1c60580170f2d001e00384250939118e042876488930d7402c8026886724ac3148a03145a2fec5fe440393ae276465a89e0873f276431485aa84fb0d9c829401987f606d200ac0751f5a09f400c839f072e005426f80d287fb12b438c401984fa249c03c801887b710cc1fe80950a52304a1e4ca4f03ea2cdc4f941bd879206f21eac36513a1079e3fd84a7100609841a881e68763186c1db436386fa034a17ac35d0e550b5e1b4872485a711ec367422398de088c34c840c844731bc36186c104460ed210fc59d043d06a62ce84130352160a163d13300160ad61ce80d2855b0df420181e883fb1df40fe42558e4a2bcc1ae8074843f104c10f405982ae1d3402c4247851e313c1db41ff809e1bf42a085a71926332464341fd86fa1c920f5c061055a113406941e9889a071e1be81bd8732034a0d4c59d0b75056e1ae80d2827b054401340e593fa004450840cd99ce3a6a04fc38b01a501ce8b18448808703340728073013e04f4021882102b5010e03982bf0506057c3e281c71ada06a4021408381061a5c28c851517762c9c38e82c703be0ec41f1822506c6091c20a41a98e621ccc34b81d107ce029c5fe88010ffe020c28a819f8b36122c0c4c19f0e3904f602181c70c26191463582be813f027c0c482be813f027c039818502be1f146b680430552178c09e418980e6027c3098465038d027e03981c701ca057c3e2809f1042010c0c282bf1d460afc1f683eb1ada07440c4859b1b060dfa0c4c0a71ad9027e039872f01ca033412a815f013e0b540fe815b057d027e0c287c50086004415f8283013e3b3c0e383df02a2034c0c4845b18061fdc36d86e10d66083410281ff00ea0eec0d1409f857e0a0c2a686f900f61a4434587b51056169c16b899f001614ac767809e8347038c1ef415b902206f40ad41258a9a1ec43d582b10e060bd2078c8250a9a3fec092816f0f620b840784125904a15347fd82f105a603c62a688250f8e0d0419c8215024a1e92039c0730e5e0394066844102be1b940d4809303d6068c6b680951f4203c422241a989663aec7a0800b0a8a1e543d7407382be1b94066872f0d6606a422982b500e611a20d4c44102be1cbc6b687c902b21b9435980cd01ca025461581a91f9e2edc15f823703d106a6220815f0f9205640d18d6d019a0f54366802505aa0fec1d081a906810f562208771057e1cbc0af86e50d66025461587c902b235b40668bc103d311140498441034635b412a80cd194e0fec0d680d308c606120d1c44102be1b946b68255019a039439781e90f921acc1ea8af900220afc15a809307f60f6c0d18bc1035a2c340c2846302ad068e21682b90d9a111c1a0849903450f6e3728ebb19da43f415c87ae856b1b942598ced1e822d8c6f641e982be033415a83db09663aec5db87c903d10f6e066844102be0ad404981eb0f920f6a231c5e308c50f6e04a83d507b6097444e44698dca12cc75d8ced1e822d8c85a84771fa10abe00584b31aad025e04b85450ee61ec43d582b10dde0bd20a0c097012a1dcc3728faf19da05043d7847705ea0abc5ba86b288cb31ac0214463838e118c6b6413d838e1a5c2a88613019a03940e882d9002235b416a87330e6204f21ffc07300de0ffa231c1d10c521f8c1e280ef8b36078c077425584aa057a219c479086509563e285db04aa35b2229c6e50b6d11361c0838f00e91126487800a888b009416a443f82ae0e741ef40cd82be10fc13d80cd0552096415f8fa302b207440b642a7854e0bbc38740cd819a3e921fac3f506fd03362f180cc886310c46c344418f8a057a21fc7c902bd10ee6ac83de864f05d41ef84f9064d0ebe00582b31ce20eba126cb71049a2dca0d6c6f3161a11e40d481ad0b2d09563e482550fc50f9e2608ea2875f038c1d340e59f4a03940ee439191c62c841db437b812607ac03c431f8256042488882448473) (q (ReplayFast.packedGroup 6 0xedc43389df000a15cc060831f135900164ef800d06be219c1db8e0d0646243451580e307e6358c08b84510a3a1b5c0028805138e07dc23e40e395fe0c8c07189d90182269a071cd631b6e03a4228833b0dae0852060c20717a101ce003807300ef1864522407380e6415406080b30c4a188c30980070f8e00348bd8a53155229444ef88011c620f7404283710726221c458884100ba3bac16d86df1f2601344d690af1cf1017619186c120ee1144004805d0b2d01ce06080b30c26001c52987c7001a01cc5fe880114120fa404889f480e7277c31286230c3e184c3fe875f03b626b403b80730b0a427a03bc9df00ee24344fa844f12460762048c12b012208e408784b3001635e423d815c818302cc30f8a2a8167001c52240978772056a03bd0650bdd01ce095811b135900f614b85170da5005616e88f0800f11046968015000e025c01e87c50f8e1c24039823300ee38c46fb83b710ae00ac1f1809f93be022617c83ab04ee2e5a03bd1491416278425e8801058a3efa039c739104a00ac1f1895317fa184c3aa866700e500f63e287c700ee04943e387c5013e38c41198df7072622a439c8d11104a02241ee8ca30c0a1fe47d6854b01663bac2528701007a1d543a68751090e3b3c06085a704260c2a059c54b09c60ea471882331bee0edc440837f159e0e0c38489df00ca0aec0598a2b19163b3c29d86b9000a09b2059c41303021a444d681b701aa2e9418c409f8f8a294204bc015000e1ce441286b50ed20ff4274872702aa09c4376802b000e1f1c39c8709002a20941f1895317fa2c8430980730466118c16282cd1f7e0e7c4dc89d70f320cd44d0407387160f7c3fc813b02f1001e3e2800714b101760848126800f1f14039805d000e1f1c2a990550f7a294404b89e305f2283204bd1031d4501ce003801500e6025c1398599013d025e00a87c700e601740038096813f0274412854d0612002c1fc809f0d2a03c454687f318c1027e30287f51765025e529855320aa0c8c04b85990612027400583f9013e2aa452887ff091e184c3cc8126813f27845c986c118d611443099040812f08cc486855320aa1ef44ef82fb05fa2aa45288a1b0d8238c41da407380ba001c5158aa91d9d01962a985e51f1901760038015104a0e2c032839707be1e644cf86910a9601cc1c5882500ba3fb2032c065000e01ce1c587c71256184c1ef802b02760f8c5fe830f172501961c587c7000e0054412805d08661fe47d68073007a0ea4032403d807a1292039c38b104a01743fc8fad0a9610cc240839901e2002a032c54b00e6019403bc35b13bd01962a5806480e71c0c0b784810f560bc41cc878880cb415403283dd07da0fac03b86130d521ffc6358a2d12222784039853680ef0f7c0698373216501ce3ae87fd0eae17341c98a2d1b760462032c8031706105a003c015000e01943e3855314a628244ef910317fa0eac17c8cdd0e2a0e32032c7c7104a001c1c5817700ca334c01583e313be0eac4ef8099141101961c586ef04623aec36a84b308620ad2003c0650f8e209404b83dd000e01dc04f821504720ce4039841321fa08dc2a28773161a1ec44cf87f10d21027e1288226800f1f1c032809707d60fb41ee85530706277c4868a2b14a618a46db8bcd01d20a3c2059111000e3b3c1c98b0d023204ec29b87130b8d025e2a986b50cc62c6424e870d0466200459088030eaa184c75d879903aa277c5298a1b138e26b43af8e1d02c60e4c21b8120810f0d0c13e8cd31606041414640778dde08c475485b680cb1f1c412838b086612cc75d805d0ff20f3c7d680970422152c252916b055e01dc3659081047a0eec284405d88660e2c54687f302a22ffc23883de802b1f140af87c514b2021c03280e3002a1f1c13d8709013e129c61989f500ba107485683290d7e1aec35b85530895027e4fa87c704f60fa4044c739104a20043aa8af30c0a02ca032c0150f8e1ce4384876907fa1c9c25382710f8a29640158c330d6a09ec1c68395083a252c59083ab0332118c72189d280bb08cc0324015810e005402e80e3013e27fc5338a1314c2154c044409f8f8a017400a84a7013e27e475189f6813f017404380e3002a027a09fc55319b9027e82a841d0aa62eac248405d802a129c0438d2d0f8a027c4fa841d0eaa35e41a886b5083a2c84119817f0f7242b4721805d097a1c545048a1b0c7e04fa0bfc5530f7a0bfc504409f904a1f1c1c5839708aa0f7c0bb8431013e163a0bbc3d30ca9005669687c70f8a021c00a80e313ea41541f488010aa62f545c940e3904a0e2c1cb845507be262c0dc8475013f165c2ce8dd8802b1f1c3e28087002a27d41f4827b10022c8411987551af2113c72189df1246351c86f863f14350056412838b072e10cc1ef817702a2038c00a854b0d161a442ce81cc810f1f1419983f7013e29643e3827b18662bb42538b211006184c0bf839f163227bc0438a2c82ff1ce4412838b0ff210ec015409f813e2962092c739104a0e2c2248fec813f0ccc39c8d11104a0fdc04f83dd2302328c30287f91f5a112424d81250eaa05fa24dc3e913da32d44f7409f8666200c40086130eaa2bcc24e809e87ef0ccc3e387090d6a0ff42538a59083a2c84619827b07ee118c1628e43082a274c1d589ea87fb1da439c88251c822bcc30287f91f5a) (ReplayFast.packedGroup 6 0x38c40c6837f0abe216c27889730ad215c40e0820a834b0a7412081a50496056a16cc5e3170e05aa14ec9dd1a6a0094503421d843a0a7205acc970169095e4f1918b0a7902d660780b504ad06964ee8d3b13aa45740d2915e85a310fc02c81c708c90b3671e81518ed2390439281510faa0d52021c04315090b2e2588cab06fd095e15d8c8f04ae1ffc400862307e9001600283fe81630014058406b800a01aa143c005050d00ee002803a815f00140574011800a004202fc00500bd0b260028daa856b00147c44299800a0dda14ac00509ed0a3600283cc851700141684277800a43a2138c00509f909b60028af884c3001483c4021800a008212dc00509510966002825a84a3001482c424f800a41b211ec005216108e60028b128453001487f4227800a0f62111c0050c1508460028cbc841f001448e41e3800a29920d3c005034d076600289fc83af00144da41cd800a297a0dcc005144506de0028a32835300143a94199800a295a0c0c00502b211146b6417f849e088c3fe832882f309140bbc37d02e905be0028a5f00da0e4c442837111622994858889b0012255a051c3970146034a0b2c2651d5a0aea072c0050f7a337417b80e482a305443d5416393e60fa40b6413d80c204f20b0c3eb1a65057621f828c82b7001450890ff05f20eac5fe89531f7e0e2416284c71126248c17641458e5e004c3b487270e4a051437687d505321c020aac025005505463ea8724827715643148ecf1636026c0f1846281971da42a686ed019504b62ed85e3072e36fc092412b9776255c75182cb0929048e2f1812302d501660a88ca500b1019e1b080a500ce2e1470e87bd086e0bec17e811907e20c741e383450fc104961cb85990a9a1a344cf83de805f15443de82fd05f64094136851d005d04863b486ef1f4e30240d4411b813600d208ac11504d627ba08aca19051e1342089c01502d503ee1cb859081e3001408940e1872e2a0a068c43f1c2e113205ec61f18e501262cc804881530d846f44097848a01fe1b183df02ae002a03ecbf31345012604e8428807b0e4c1db840d05c617846ad40178aa22762002c7c50009001e17b832d0bba347456785531a0a1dfc3de843d081a0d3c431886f01f614946ff807d0079001600282a9012e1f1c0038acf0aa6005c00f8a4514a21774196801b01a2294c82a861319ba03c45694007802e0c8c04b800505521ad40248a45065a001c3a28a2a80931fec3a284fe802f001400d800505521fec3e380170092154c82a87bd00fe30ca024c4ff20aa113c3de4017800a0aa400b85530f8e025c00f881900921dc4605807f061a22bc3f38c33036626141f280550f7a435c2c3858d1a2e1e0c2ee88b2802f025c0028017000a1f1c00f80970092302c1ee86f10802083c1cd91870dde08a481681b300aa045468b898c812f001416c80050036025c3e38005055241540548c33159502a6002807f012e41543e380050ff613fc02d8e22812f001481480050552154c05e812d0f8e30cc07088c110361dc460587e70c2626143de8a2b15ae435a03fc819006101f630b83b0800f17742b4856b0c2a3adc6fd8f2700fa36e424480a8800b34b4002800700fe1f1452287091a42177430c855311ce025a04fc86701f5025e07184a080ef01dc221407f8f8a01fa044c6230c4a12bc09d407f800a01fc044809702360b544a982be812f01fc00381dd057e0014044811b05aa0f8c3e38159197e02fc30982610212341c2cb85a102360b5415f83e3012e06e46028174812f046c09282d4811301fc15f8259100601fc0d887c702b20bdc13d8259057e001c0ee80050c2609843128097013e022416a816107560e3420a8bfd05920a542638e7e81131ce402c8fad18ce022204fc0050e72001c3b481211c7a1c9c39282d50faa000c3778e1518121ebc179828a812f184c04b407f94b2001403f809f02360f8c015409f800a01fc08d8709025605543e3802b1ea60e4442b809e82ab001403f811b000e1f1c006815513c2282c04cc3ab0131055608d8125005504ae03f8007000a046c503880317fa1f1c006834713b904962748b6c82371ce402c811b0772112208dc4571f5a0e841d283fb0502002c03a837d077e04f2044c09707be0efc03a407f94b2001438480070f8e049409584a7001a29146198015083a238c590807f0ec60edc5048857023602243de89d3095e0ca209dc6230c4a0d7c0428867113211cc0e086651b3615aa095c00521e61ce440088030eaa184c16b8b8b03460efc12a4125800e1f1c00287390e121ad43b4872704e204842538c33001a107409288e3097a324416289eb1f7e274a092ca0715ee2772090c0050e721da4392835d05ae01647208b8b04aa3eb41d08b25077e068a08dc6bb08d227d203fc9f714160d4417f807e806717ac01940f18aa616fc01e84c3023221ba071c5dd0c320b94119886d007b154c01e405d876e0e4c440888500b903063aa85c280e70fa473e8b9f100227843af82f71da223dc49184610a62075c22e40058f8a057c0028a58807b15ac0b28296800b001400380730ffe08cc4a98a4514a617742a9875d007a15aa002c00500e645d205cc8e30f7a144c05c866d03821472059ca4918d6291a002c00700e602cc5298443064624344a988030ffe078c4718a0907ba1d543ae835f0f8e)))) (q (q (ReplayFast.packedGroup 6 0x4342016c59d0b6200fc07d4001800603c401680011f4a07440ac82bf09ca06c4021802f8e6e01641568d1104ba03440054001805a000c33180f100022984697892113d20f040178a3509fe1e045c087e10bb617dc01c8a670d2e1ccc142859b15a64094432887f11760bec17e811908be36dc2c0819d01f218dc39f8ad90dbe07e201cc72f0e120ab41638d110abe0d741b4800b05260a841ce807507ba11fc0d1402f80060e5c69789e9078224845c085db07be01645338697005e1e6409689b7144a035433d8066805f27a44ff828b05ee15945694001805a000c00088f11a76278401789d9002e109c04d8e31006a0a4c1e1844d0fc21ccc15089e305a212b2017c00113c200b400180f1005e3d2c4f18697072e15cc69d88f10cc6029c71888010ffe2e7c1ee84ad07da1e6426481270a2a146438b871d164e0a140ef865a8003000c0008039008a24440e68a5b145a0f0450c87e10e660a3c260853c808b011410781b703c6360c34b90250a6e0bec17e8e3111d604ac24a80850dbe2c9c44381e0808b198c1e08aff014a2a145c08e31071209ac27980450eae303c63581ab050a166c1f3832f06961b7c4428855113221e404181c305850116517855f00ba0a3c03481170c1900e60008003072e00e448881cd14b60f040228a1d17021f8413585f7050a27dc3cc89af0926109456d4045839a24441358b81025a27da01cc5730002000c331804d047a078c34b804503721b743ff86c108b238c401c8ea2808b000c07885990df20e5c5cf8ea303b20f746df812701f6075c09280491a3203a4054844d045a0bc40228268809b000c000802d07060e5c2b98663009a1e640528d9917022a14718853d0bb617d406984bb00ba1a5c3ab8c0f033e31aa02ec9b10abe0a8c39f404d814a19cc1e08a851c620e24470855d0992095c3fe85150a321a5c60781890b350006016800301e21cdc1568d11001600040e68b810bb610fa000c00301e21cdc01682ad1a22002c0c5802f00b2198c02e820f036e09dc6c18e3106be0dc41bf88b9116e20f402681b9056a1b7448587a11bae14fc246843709d600040ec801903ad013600180f10e6e0ab4688800b00b21be402680b900320fec11c917d086a08ba026c4870cc60904025804d03ae008411c8d7b09de17e202ec7371a220ab4005839d00b9006622b800b073a0724082801880bb2e042ed807e809715340e7402f8e6e0ab402c839707be05d41c7844d06d20954140874d207e0cda016c02d001334bc00489e8805b06040168003005e34ec46a8229013100be8ae802f11e227844ea89d9002e0f8c05587e11ea60a8408d402f8cc600948ae8a0b11f2280c50c82c91b061f842fb84d105460a7c034873f032238c4306402d800600b48ae802f11e227844ea83e301562c443f085f500670a84751855e805f000c0aa802d872e34ec46a815b05f20eac1208bf301721e640eb4009804a284a001c0890006277469a88fb000634d44ee83c1149e242400480f117021f842fb802502c605b4503838907d601cc5148507051e00d41bf806910e60d140e14003800600cc30c802d1a7633d42ee88e701ae033c14b8d211aa6050c43686d2805b18642ef8b8117a20056478816a800700cc004802f01e21b9400a805d000623540d386e516b601cc0258295067e20043aa8102802b002401780f1049600540168136802b069c3728b5b00e6012c19f8103002a1d541804015802a2a14397815101ee095a039c6e5012e114c1d1801c805f00bc019c2751a5d00be0d380f100121b94017805d0012069c0178d3b0482056c47180f10dca15cc5ad8e15001609140ab809107be0a540ec85db1642200417b8d5b03b61182017c0f10dca092c0398137049603c405a80bd002a00bc0198256817b1b945a28a730bda12cc62487e302ae2d5a05ac4e9002a17b45fb811480e72d6c70a8245001602440c58157002a0f7c2ed87df0fc6354c39782a51702063416689e2803b055c173801d064d017605e81b68067239c05a818701e900be77a80b5129d002604480730012000c0198a4713ba34d44848a07138a0f0410e86df0fc627cc2fa85f70bc62a147188389035629242af809703ee03cc514873f00da00ba019c0090006070412781cd1a322f740718e3111c61b7c01980b9012e078c11e86971d4631ac1ee861300b9025e02c809681730a5412c409788ae05e404b40b38bc6154c5c2816a80130024044cfa502b200b40ee4009801201ce41b8d2e801309040d381a50012291c4ee8d3512120f045c087e10bea17dc0b1853d04d638c41c4807303ea29240598697181e166c0c6848b109a1454593871d03be0892039cd3513ba2e042f185f70bea176c1e087e1121203c43848059080a157c22b809701e60a8c03f8a290a0e14dc40286130afa0bec24a4009834a0e0c12081c1041e34ec0e68bdd01c638c447183b7010a0dc41af8881110e22ac43380330ae602240f1823d0d2e3a8c0398c6b00120f7414a816f164e1b741d68f93070a15a410381d6811338c4019838301c6069c12080f100b21014044403397ba06dc1288277044623f46db8bcf0ffe00cc35c80b8811338c41c180e31a76083c2b98097052a076440182f7065202245d1409788ae025c005821107f60e820e0c5ed10622c2447387e31aa60a9401689e1014e) (ReplayFast.packedGroup 6 0x1d543b4804908f2023c0d640499eae054c06280c701ce05f41458c1b036901161fd865e803b1b945ad88cf1812054c7ab80c501ce060c03883e1088e1acc392837a802f03c40018005000200fc01c86e50c8e2a0c00e804b002e01245b98215009a011439782ab1a76075c17c9066809b2edc3aa841d021e0cf2022c049042a084c241804d18660114023404d821e08dc19d90dd01ce01c4037844704121aca025c15900ce0b52024c01d00921d5420e8967100101263688b450426129c619832913a60116138807c807f03c43728b5b0966002c22983790e0a0acc56f88cf0da2385413c8e71042601540d9803f008a01245a5808d074d012637287af057208ba022c04718660114397802b00ce39246aa81d6808b30cc02380f10dca1ebc15c86b3005607c403380b122ba0c4201fc6e5119e167401f81350b22036c5a582c08073024c3728b5b043d001600080051f4a23ec0ac400580020014022803911f6012201cc0391a5d01160028001090e01144f48d3b13c227642f1862914322c645e38db707d60fb40304045808a23ec697404591f6083c0e681b70c522c646c1806b0ffe0fac1f6845f0d720e4c08c8536807b1be42a685a700960b3c027836f0a5e086415b8075039607fa002c001000a00d669788fb13d10016000800500ba000403f8005009a062c01a8001000623ec10781b90aa618fc0328df71c6209941c9887311260aec1de803d03ae1674022809d017100f670e84251bc50016000800500fe2782002c00301e21be42a6804d006a000403d8d3b000a014404280b8800b154c10785990316001404e81d703b22e1417b85e517e61ef430883bd0d3637dc718803c80f7000c07886f90a9a013401a800100f6020c0288047010b085403940838aa6178c4788599000a02744d089d30d0215a43f187df173e13c41e1855e80e7043c08040518c8e01ca002c5990c8e0724083804f0d1a00140284073820e2cba028c21911de04c2026c04d1a5e01ec4f4404d80020134028805d91e234ec4f089d71c6231fc31f83c302c90146000807f00a2013400080030cc623ec10781b91a3238c4119826510e618fc03282bb077a0bac0fb841b1986070a028c00100fe01342b980350002000c028820f03721b746fb8e31046609941c988731126219402281d700ba0c8c07e85530c7e387415d8437077a04645f9405d846637dc107829503b22e8c40182f701d618440bf40458482198c08b8169052a076423982f70089014602e811702d2044a026c0350706000402688f11a7627842f185530fc61f7c1e183c51c6237dc1198165076e13c4273886d06a50136001859901e21be42a68035000201cc03f804d042a014425b846f08d6002c04188fb0171020e31c8652809b0134120848711f6075c0f1855301aa1a5c5c287bd0bc20bec17e82f70ada38c46fb8233064a19bc20f8b2680e70004039807f91f60732039c0f100060004039803500f6346405c86df0212094c00583f90682084c1708c5504c101ee47d800080e71be42a68243059e11bc005807300f624440e6918102d901ee47d82951d46078a039c7371f9501a648080b280bb36640594035801200d469d8069075608a40e6820f00ba000201ac069000201cc478803513c101ce0128069802e0002033c3171f4901866c1845f032d017620b84150aa60be418980cf19ba184434d843d0141013637c854d0e6e1d3403d87af06121bdc0054049880627a201cc1cd036e32d40dc403587c62c4405585e7006700cc7894021836e08a458c401d847e34ba00bc11f11a9000600180f100021b9400b8159057e008401a80490072061405f839d12ee06c4017801c8043060400bc0f100021b940018017006a012401c839d02ae013421f81750bb60e3c6ef8c0300421f8c5a586b3075201ca026c157073a0254078854d087e0e041c7844d169605d4026805101960c6c26f404d8dca0bcc102855718561aca01cc0490dca12cc01c804d071e11345a5806100d2002a026c0390966019c01a86e50732013201cc4b30dca153401c844d04020bbc17990fd073610e201cc54d00ba014418d803880bb1dbc7cc8399037a08ac0d14049806a1b94024839d02ae017421f8175071e377c6018b4b0d66096c039cc2306f501760e48157073a0254372854d0b4e097c203868d16960e042268e1707f601742ab84df02e9012637284b3009201840058067071e11345a5806985de1eb434287ae80cf12cc372800b006a013409e86e5169609e41604061806a1b942a28399009a0e3c2268b4b0402050402ec2b1054d013603080d2809315342d3825f00730e6c01c40358dca0e5c5ad8035049a00e40ab843f064e0e3c3b4873704a900e63728439075d00d63728b5b072e038470a800b02ae10fc0ba838f089a300c1a640178012000400180391a762754024915d07c6276469d88f114321f8405580170542157a00bcd3b01162764478801714320a3c213809b006a119c69940499a76275407886e50cc615cc01689a10092114c0c5915d1e8e0f8c20a82c50ab901264ea8c3313a60fbc721870a8073000435a80030072055410781b711aa08a40ad83ab12a62ff447582f91f7e105c17484c7014212f4439804903ae156c61480c903e501263318117008b351c0e140398006000407886e5005a05540eb88d50756)) (q (ReplayFast.packedGroup 6 0x645d7800106ea240a00cc001070e01640f48018808b011452c801d007f00340198031800201640184033801a016401f83a517fe0e841ee8b25081e20040ba81af0eaa00ca022ca59008700d400e403d80020dd436d829b04e500d6006805908ae00fc00b401f8002003402c8031001a016400f83a517fe0e84592840f02ea06bc391803386d21c84021825480630a2410b8ef30e760bd200fc001001a3bcc2a4800d00b21cec1ae87ab18ca05d200ed04d02e1005e006805907420f741fd88030016184c0bb400d80021f24006801b003a0662006c0010f920034018801f094e126400b803314e204e4023802f06ce048c4018613007a0072019c001001a29c409c8047024200d2017c0010dde416c0178ca50065005e00680310932129c00f81a703ce0004022800d14e204e43e4800d0686301c00086ef119e302406e8017044e14044288320802f1bbc02487b30f560bcc00b81a880930b4c2a74045801a29c409c810b03cd010e0888000807f0ea4862403180021f24000800d0686007c01f878b0086128c022811707aa012402a8123003a1da4018832b02ce072408281c5067a04bc652823705ae0372018c3990061012600083430dda169c1cd821b085e0cac0e4810507ba04cc06e846d180e1b3a021c03f001a0d0c00f878b008a3ea41ea8365008500fe000801f001a0d0c02484a319f60b7c39e8c4502122c1401f4049821a000200fc001003e1f24006835113e9011e1a881d8803f007c00087c9001a0d944e3401f803e00043e4803b0019007e00080470482007c08b80ad002209cc5288a591c6228ac50d828f0cc623ac133404780021f2400f842b001901161b28d18808719844e2401f803e00440cc403b86ce26b201cc90d02d500c61be817506c605ec4b1400d80021f2400681988057154408d400d80021f2400e82bd0019005e0008ca50ed21bbc70a8b5b1812233c00580df028d003600b8049001a00ec01887690e4a1c9c6ef8039001a1da402480310e4a377c1ae872703fa00ec02182af005601141ce8046809300ac288800d0076010c01583970ed207f4392872706ba0114023c1fb07bd011616b804500ea44b413f83d10015011616b814b2242053a021c2a9034e05140f2403f8002108c5f28237130a037486e403b801a1da4154803109d21bbc020840900760ecc4a5861303d500f63b486ef03d500ee37787690d9e233c70a8c091fd209147ab83d10b2206d406283df02521a0c0e9403986621b62018c01700020034018801f019600d63e4801c806300c400bc72f002d00ce000854d0b4e1f241ba804f040612e428281a8806300043e48031003900be000854d0dda169c1ba804f059e40cc061846d005e037407f4031803e153400686ed0aae0bcc3b4857b0e4d00be2598fc900150096147818c80430004118836b0341007e3a38000801b00043e481990022003400d801d8026005e789802a802b094c4c2400d801a00463e48000801b06645288a59141224348818b11015617d40194009801e2662003c64f01010016140844c800710fc0e3800a8003000413d80030d6a00140ac822106ae0d643aa87710966083411d80bf057e1e1c1fd8bfd05a90016000827b010e000e000827b0006006c00f8011050e0d6c2224003800a001c0c281591f4a000c000827b01e2010c0e88fa5004a0b6401782d4800f000413e800913d200144ec89e10006198c000827b0646045c669836501e200f44eb845b0dba066c00386311c620922004c35b0001000e0018088800f066c05d4005800209ec0028007090a0562003c005000211dc13d400580060014000815906b202fa002c003000209ec15f834300760a0c40083dd19f5000e00680018006001400088210ee203c43728193037500160028001003e006c00b80010006016c02b8000800b000400188210c8a2bc4000801f000a006c0f18015055100160008003104200c402b40038002007c00d82a901e200143b8830719da084c2288003000e06dc75b8d34800f0aa40ca805f029a0bdc19483dd102e184c64488611451000e0028001003e006c154800303c634d43a281d919ea033c00340038002007c00d82a90012000a00bc2a9036e078c0e685590d2e0392002c001003e006c1548017000a000400f82a90007154c0014005800a000200bc1e3002b073434b855301c900260088194800b006c008801f0552065405781e311aa1a5c09f40038bc62e140894001800200d400280030002005400485e3002e2e041a44015836e0a5458c4009822e044a002c003000a00040788009002a005c00e8215006a2c641ee80cc803b154c3728b45046229cc624834108a2309a00bc553036e27645f789a6802b00140018001022e00d435a80f1002a06dc76780c11915005600a83c100d22a1406c88e10c5203bc09d400980060024000839f00560094010400381e2000c0028001007e00e400e8017042a191c3728b7300e6011c54180931b32012c02487550da2084c19880450e5e2d2c0f783a90fc207641468e3e809702cc6974049900202cc14a40458dca0cc414886b3088e09b40f7401d81e2000c0028001007e00e437286471506014c00b8045037e1ba4049801d0e6e2d2c3a58c9f00961d543c7804904de1abc1ed404b8292233c7ab80c5030601e200ec053008a06fc3748093003a) (q (ReplayFast.packedGroup 5 0x30240d14009800e003c001817100261f84120904d0bea05cc24380e1004204e41e1802314b2004c3f0817102e624342fa83c30576003c02983e9164226b452980090595001e3848007004e000c006876915e600c400a81a7028a1f7c14c80350065009e38480070006009602084e9001a009c01f4003805a000c0098f3514b20094014804b009900a600e80038e12012400680590052000c226800118cd00a652c8035008d0096022802500360112003c5530bc600341c187e30ad20f141e1802917d21f7c2788063069622c44388e6b0842001a022c03900261f8448681710bea011452c40398e1200340248027006200e40068027006a2962024c90d0087178c79a87e3054a36f40538314807300cc52c400187960002017c36b0001003e0088199001e00b600d8025855200660098f34802b1134001400f8022066452c8019002a009401c802d001a013c0ea8a710cc600342ed800300261f8448681730bea013435a89c713ea286c2218a5307860fa459b831d00c60b8c15d8b210ebe22a445b84b10a7e091c007819d167615e420c402580720094000836d046a010a012c0150072125c52c801795fe003400b85db05a2004c02487e0802f005c00640158072006408b8025002a00bc02b85e300a9015e0008a71022e010c2b989c714a227d47e08233016e37dc1f48e3f171e0d7c181809e802b009401c800d002a010e08b8122802b00041b68be519f604240398014804b00e400c804314b2013433f802500ab1f7c0b8872f0195009657f800d0bb6000c00987e113ea28ac52983c3189e0092029c9f913de014614788eb03190136006804d009f1f8c0b883a9000b01640028002809b00342ed917b0007000c0004043801a00e400c804314b2012e006804b002f1f8c0b883a900b2115c00b404b9dd6243400685db05a2004c3f085f5008b41545288a53078601b41f3400380b2000a021c0450001001600283a48073296402181170071011637680448087069c00c8043008e05147b34047807e004c41883c8808b086c1fd85ce803306640168018805f24840b5402d8bc6045c2a981ec803306640228019005e296400680270026011c139802d0fc20f141e18aff02e217d415d804b0886294c4fa8a2b0c66154474182ca809727b450a8a1f189e0a3c1654047801a009c00980470fc22434016804994a6286c51588eb07861544741818c805b1bbc0164047801a009c838859d02e2176c051402780020e1c02c844d0007009c001835d0b4900be000804506ea013c381802f0b4e15341678203097210b422683d7007a256c069403d872e034a00cc001001a011424b80ad007a) (ReplayFast.packedGroup 4 0x440af80110332004400680010552016c00d803714890006003800303aa001452c8001002620c43f08171148a05cc2f180e115fe0f0c5158a5302c200aa000c007000629640ea8005001e38f42518001209a415c2d44007802200b400380390031001e0078005001a0024009800706ce05c43f085db209a17d42fb83c30042366415d801514b2014c1f4880114a6002c5154015801a0574002400b91d612c2004c0250009001e00789ac800b00440cc802d000a000c0cc8273001e29646cc80070002004c0b88f350fc2176c0928a2b0aa20a3c04d8a5307860632000c00f1b32003438480430001001e00780050332366482681710fc61f7c3848007054a28ac50c84270abd001e52c800303323bac13986db209a069c3ef872f000e01dc00f400780061b6c006802f00e63c5c3a6826300150016007803a800700440018198800300540008004800700b400381710bc6000c0038a5900261f841e1890d14a601445154003800e004c0078003121a05c43f080170cc617d40b9800907860aec17188b501c229644d689c714a6286c69f8567023a03b40c784110609005e003801c8013001c00980030fc205c40b985db121a0034826800914b2008400b83c300a6294c5158b370ebe00aa010c6ef072e00f421f8ee70966)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h42 h44 h50 h58 h59 h61 h64 h96 h120 h122 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,Z4078,Z876,Z876⟩,Z1576,Z2363⟩,⟨⟨(R u7 Z296 7),Z3498,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1039,Z1796,Z2473⟩,⟨⟨Z503,Z3919,Z503,Z503⟩,(R u57 Z1231 57),(R u70 Z1947 70),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z674 70),Z3998,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1427 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2846⟩⟩,⟨⟨⟨Z35,(R u120 Z3298 120),Z35,Z35⟩,⟨Z913,Z4110,Z913,Z913⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3633,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),Z1832,(R Z2511 u50 50)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3937,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1316 u89 89),(R u71 Z1991 71),Z2736⟩,⟨⟨(R u71 Z714 71),Z4016,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1477 u89 89) u125 125),Z2258,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4138,Z951,Z951⟩,Z1722,Z2412⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),Z1866,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z599,Z3959,Z599,Z599⟩,(R (R Z1374 u89 89) u123 123),Z2042,Z2785⟩,⟨⟨(R u32 Z758 32),Z4038,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1494 32),(R (R Z2299 u61 61) u173 173),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3422,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z4157,Z989,Z989⟩,Z1763,Z2434⟩,⟨⟨Z459,Z3899,Z459,Z459⟩,(R u71 Z1155 71),(R Z1902 u69 69),Z2657⟩,⟨⟨Z633,Z3977,Z633,Z633⟩,Z1391,(R u57 Z2083 57),Z2823⟩,⟨⟨(R u1 Z806 1),Z4057,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1537 32),(R u42 Z2334 42),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z4083 u50 50),Z892,Z892⟩,(R Z1582 u96 96),(R Z2376 u106 106)⟩,⟨⟨(R u71 Z302 71),Z3517,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1048,Z1800,Z2480⟩,⟨⟨Z510,Z3923,Z510,Z510⟩,Z1269,Z1952,Z2700⟩,⟨⟨Z682,(R Z4002 u50 50),Z682,Z682⟩,Z1434,Z2203,Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3313 u96 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z4124,Z926,Z926⟩,(R u1 Z1656 1),Z2394⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3645,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),Z1839,Z2583⟩,⟨⟨Z566,Z3943,Z566,Z566⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2268,(R u120 Z2905 120)⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨Z964,Z4142,Z964,Z964⟩,Z1742,Z2416⟩,⟨⟨Z424,Z3816,Z424,Z424⟩,(R u7 Z1126 7),(R Z1876 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z609,Z3963,Z609,Z609⟩,Z1378,(R u120 Z2049 120),(R u120 Z2790 120)⟩,⟨⟨Z772,Z4042,Z772,Z772⟩,Z1500,Z2304,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3430,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z4165,Z1000,Z1000⟩,Z1773,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z474,Z3903,Z474,Z474⟩,(R u32 Z1168 32),(R u6 Z1918 6),Z2677⟩,⟨⟨(R u6 Z644 6),Z3981,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z821 65),Z4062,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1541 32),Z2339,(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4088,Z897,Z897⟩,(R u32 Z1590 32),(R Z2381 u106 106)⟩,⟨⟨(R u71 Z310 71),Z3524,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1056 u69 69),(R (R Z1823 u44 44) u164 164),Z2485⟩,⟨⟨Z521,Z3927,Z521,Z521⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1967 7),Z2707⟩,⟨⟨(R u7 Z694 7),Z4006,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2219 u105 105) u123 123),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3320,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z4129,Z933,Z933⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),Z1847,(R u122 Z2587 122)⟩,⟨⟨Z575,Z3947,Z575,Z575⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2004 71),Z2761⟩,⟨⟨(R u71 Z730 71),Z4027,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1485 32),(R Z2273 u106 106),(R u120 Z2909 120)⟩⟩,⟨⟨⟨Z188,Z3384,Z188,Z188⟩,⟨(R Z977 u148 148),(R Z4147 u50 50),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1746,Z2421⟩,⟨⟨Z433,Z3824,Z433,Z433⟩,(R u71 Z1139 71),Z1884,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z616,Z3967,Z616,Z616⟩,(R u32 Z1382 32),(R u57 (R u42 Z2067 42) 57),(R u120 Z2794 120)⟩,⟨⟨(R Z790 u96 96),Z4047,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1517,(R (R Z2323 u105 105) u125 125),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1004,Z1778,Z2462⟩,⟨⟨Z481,Z3907,Z481,Z481⟩,(R u120 Z1196 120),(R u6 Z1924 6),Z2681⟩,⟨⟨(R u6 Z651 6),Z3985,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u120 Z2837 120)⟩,⟨⟨Z845,Z4068,Z845,Z845⟩,Z1549,Z2343,(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3292 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4105,Z903,Z903⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2385⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),Z1827,(R u57 Z2502 57)⟩,⟨⟨Z528,Z3933,Z528,Z528⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1976 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z701 7),Z4012,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,Z2254,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z4133 u50 50),Z942,Z942⟩,(R u42 Z1698 42),Z2408⟩,⟨⟨(R u1 Z382 1),Z3746,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),Z1851,Z2606⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,(R (R Z1370 u89 89) u123 123),Z2016,(R u120 Z2781 120)⟩,⟨⟨(R u32 Z745 32),Z4032,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1490,Z2278,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z982,(R Z4152 u50 50),Z982,Z982⟩,Z1752,Z2427⟩,⟨⟨Z442,Z3895,Z442,Z442⟩,(R u71 Z1148 71),Z1892,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z625,Z3973,Z625,Z625⟩,(R u32 Z1387 32),(R u57 Z2076 57),Z2818⟩,⟨⟨(R u1 Z798 1),Z4053,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1531 u96 96),(R (R Z2328 u105 105) u125 125),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3472,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1032,Z1786,Z2467⟩,⟨⟨Z495,Z3911,Z495,Z495⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z667 70),Z3992,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1422 u96 96),Z2185,(R u120 Z2841 120)⟩,⟨⟨(R Z868 u50 50),Z4072,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1571,Z2353,(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z4080,Z882,Z882⟩,Z1578,Z2365⟩,⟨⟨(R u7 Z297 7),Z3500,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1041,Z1797,Z2474⟩,⟨⟨Z504,Z3920,Z504,Z504⟩,(R u57 Z1232 57),(R u70 Z1949 70),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z676 70),Z3999,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z3301 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z4111,Z916,Z916⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3635,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),Z1833,(R u122 Z2578 122)⟩,⟨⟨Z557,Z3938,Z557,Z557⟩,Z1322,(R u71 Z1993 71),Z2742⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),Z2259,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4139,Z952,Z952⟩,Z1725,Z2413⟩,⟨⟨(R u65 Z405 65),Z3757,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),Z1869,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3960,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u120 Z2043 120),Z2786⟩,⟨⟨Z761,Z4039,Z761,Z761⟩,(R u32 Z1496 32),(R (R Z2300 u61 61) u173 173),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3424,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z4159,Z993,Z993⟩,Z1768,Z2435⟩,⟨⟨(R Z471 u106 106),Z3900,(R Z471 u106 106),(R Z471 u106 106)⟩,(R u71 Z1156 71),Z1905,Z2667⟩,⟨⟨(R u6 Z635 6),Z3978,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1392 32),(R u42 Z2122 42),Z2824⟩,⟨⟨(R u1 Z808 1),Z4058,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1538 32),(R u42 Z2335 42),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4084,Z894,Z894⟩,(R Z1583 u96 96),(R Z2377 u106 106)⟩,⟨⟨(R u71 Z303 71),Z3519,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1051 u69 69),Z1806,Z2482⟩,⟨⟨Z513,Z3924,Z513,Z513⟩,Z1274,Z1958,Z2701⟩,⟨⟨Z686,Z4003,Z686,Z686⟩,(R Z1449 u157 157),Z2205,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3317,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,(R Z4125 u50 50),Z928,Z928⟩,(R Z1661 u161 161),Z2395⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3651,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),Z1841,(R u122 Z2584 122)⟩,⟨⟨Z569,Z3944,Z569,Z569⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2000 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4024,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1482 32),Z2269,(R u120 Z2906 120)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨(R Z973 u148 148),Z4144,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1743 u106 106),Z2418⟩,⟨⟨(R u42 Z425 42),Z3817,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1127 7),Z1880,Z2630⟩,⟨⟨Z610,Z3964,Z610,Z610⟩,Z1379,(R u120 Z2051 120),(R u120 Z2791 120)⟩,⟨⟨Z778,Z4043,Z778,Z778⟩,Z1512,Z2306,(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z4166,Z1001,Z1001⟩,Z1774,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z477,Z3904,Z477,Z477⟩,(R u32 Z1174 32),(R u6 Z1920 6),(R u120 Z2678 120)⟩,⟨⟨(R u6 Z647 6),Z3982,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z824 65),Z4063,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),(R u42 Z2340 42),(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4089,Z898,Z898⟩,(R u32 Z1601 32),Z2382⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,(R (R Z1824 u44 44) u164 164),Z2486⟩,⟨⟨Z522,Z3928,Z522,Z522⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1968 7),Z2712⟩,⟨⟨(R u7 Z695 7),Z4009,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2220 u105 105) u123 123),(R u120 Z2891 120)⟩⟩,⟨⟨⟨Z88,Z3321,Z88,Z88⟩,⟨Z935,Z4130,Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨(R u1 Z376 1),Z3689,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1099 70),Z1848,(R Z2590 u113 113)⟩,⟨⟨Z576,Z3948,Z576,Z576⟩,Z1354,Z2005,Z2762⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R Z2275 u106 106),(R u120 Z2910 120)⟩⟩,⟨⟨⟨Z189,Z3385,Z189,Z189⟩,⟨Z978,(R Z4148 u50 50),Z978,Z978⟩,Z1748,Z2422⟩,⟨⟨(R u42 Z434 42),Z3854,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1142 71),Z1886,(R Z2643 u113 113)⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,Z1384,(R u57 (R u42 Z2070 42) 57),Z2804⟩,⟨⟨(R Z791 u96 96),Z4048,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1528 u96 96),(R Z2324 u105 105),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1011,Z1780,Z2463⟩,⟨⟨Z484,Z3908,Z484,Z484⟩,(R u120 Z1202 120),(R u6 Z1925 6),Z2682⟩,⟨⟨(R u6 Z653 6),Z3986,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,Z2170,(R u120 Z2838 120)⟩,⟨⟨Z847,Z4069,Z847,Z847⟩,Z1550,Z2345,(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3293,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,(R Z4106 u50 50),Z905,Z905⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2386⟩,⟨⟨Z315,Z3555,Z315,Z315⟩,(R u6 Z1069 6),Z1828,(R u57 Z2503 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3934,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u122 Z1308 122),(R u7 Z1977 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z703 7),Z4013,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,Z2255,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z4134,Z945,Z945⟩,(R u42 Z1704 42),Z2409⟩,⟨⟨(R u1 Z383 1),Z3750,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1852,Z2607⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R (R Z1371 u89 89) u123 123),Z2022,(R u120 Z2782 120)⟩,⟨⟨(R u32 Z749 32),Z4033,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1491,Z2280,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3412,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z983,Z4153,Z983,Z983⟩,Z1754,Z2430⟩,⟨⟨Z448,Z3896,Z448,Z448⟩,(R u71 Z1150 71),Z1895,Z2647⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1388 32),(R u57 Z2078 57),Z2819⟩,⟨⟨(R u1 Z800 1),Z4054,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1533 u96 96),Z2329,Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3475,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1034,Z1789,Z2468⟩,⟨⟨Z496,Z3912,Z496,Z496⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z668 70),Z3995,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1423 u96 96),Z2188,Z2843⟩,⟨⟨Z872,Z4074,Z872,Z872⟩,Z1572,Z2357,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4081,Z884,Z884⟩,Z1579,Z2369⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3501,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1043,Z1798,Z2475⟩,⟨⟨Z506,Z3921,Z506,Z506⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2693⟩,⟨⟨(R u70 Z677 70),Z4000,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1429,(R (R Z2196 u59 59) u171 171),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3304 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z4112,Z919,Z919⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3641,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),Z1834,(R u122 Z2581 122)⟩,⟨⟨Z559,Z3940,Z559,Z559⟩,Z1336,(R u71 Z1994 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),Z2266,(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z141,Z3373,Z141,Z141⟩,⟨Z957,(R Z4140 u50 50),Z957,Z957⟩,Z1731,Z2414⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3773,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3961,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1376 32),(R u120 Z2045 120),Z2787⟩,⟨⟨Z766,Z4040,Z766,Z766⟩,(R u32 Z1497 32),(R (R Z2301 u61 61) u173 173),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z4160,Z994,Z994⟩,Z1769,Z2439⟩,⟨⟨(R Z472 u106 106),Z3901,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1158,(R u6 Z1912 6),(R u120 Z2674 120)⟩,⟨⟨(R u6 Z638 6),Z3979,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1393 32),(R u42 Z2124 42),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z811 1),Z4060,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1539 32),(R u42 Z2336 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4085,Z895,Z895⟩,(R Z1584 u96 96),(R Z2378 u106 106)⟩,⟨⟨(R u71 Z308 71),Z3521,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1053 u69 69),(R (R Z1820 u44 44) u164 164),Z2483⟩,⟨⟨Z516,(R Z3925 u50 50),Z516,Z516⟩,Z1275,(R u7 Z1962 7),Z2704⟩,⟨⟨(R u7 Z688 7),Z4004,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u61 61) u157 157),Z2214,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3318,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z4126,Z929,Z929⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,(R u70 Z1093 70),Z1842,(R u122 Z2585 122)⟩,⟨⟨Z570,Z3945,Z570,Z570⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2002 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z4025 u50 50),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1483 32),(R Z2270 u106 106),(R u120 Z2907 120)⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,⟨(R Z975 u148 148),Z4145,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1744 u106 106),Z2419⟩,⟨⟨(R u42 Z428 42),Z3818,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1129 7),Z1881,Z2639⟩,⟨⟨Z612,(R Z3965 u50 50),Z612,Z612⟩,(R u32 Z1380 32),(R u120 Z2054 120),(R u120 Z2792 120)⟩,⟨⟨(R Z786 u96 96),Z4045,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1513,Z2311,Z3052⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z4167,Z1002,Z1002⟩,Z1775,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z478,Z3905,Z478,Z478⟩,(R Z1186 u56 56),(R u6 Z1921 6),(R u120 Z2679 120)⟩,⟨⟨(R u6 Z648 6),Z3983,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z830 65),Z4065,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),(R u42 Z2341 42),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3262 u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z4103,Z900,Z900⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2383⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1060 6),(R (R Z1825 u44 44) u164 164),Z2487⟩,⟨⟨Z526,Z3929,Z526,Z526⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1973 7),Z2713⟩,⟨⟨(R u7 Z697 7),Z4010,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1454 u61 61) u157 157),(R Z2221 u123 123),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3323,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4131,Z937,Z937⟩,Z1693,Z2404⟩,⟨⟨(R u1 Z377 1),Z3690,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),Z1849,Z2594⟩,⟨⟨Z577,Z3949,Z577,Z577⟩,Z1356,Z2011,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z735,Z4030,Z735,Z735⟩,Z1487,Z2276,(R u120 Z2911 120)⟩⟩,⟨⟨⟨Z190,Z3386,Z190,Z190⟩,⟨Z979,(R Z4150 u50 50),Z979,Z979⟩,Z1749,Z2424⟩,⟨⟨(R u42 Z437 42),Z3866,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u71 Z1144 71),Z1889,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z619,Z3969,Z619,Z619⟩,Z1385,(R u57 (R u42 Z2072 42) 57),Z2806⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,(R Z1529 u96 96),(R (R Z2325 u105 105) u125 125),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3470,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1025 u5 5),Z1783,Z2464⟩,⟨⟨Z490,Z3909,Z490,Z490⟩,(R Z1210 u96 96),(R u70 Z1935 70),Z2683⟩,⟨⟨(R u70 Z661 70),Z3987,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,Z2181,(R u120 Z2839 120)⟩,⟨⟨Z850,(R Z4070 u50 50),Z850,Z850⟩,Z1552,(R u42 Z2346 42),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z3295 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z4107,Z907,Z907⟩,Z1640,Z2387⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3613,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),Z1829,(R u57 Z2505 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3935,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u122 Z1310 122),(R u7 Z1978 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z704 7),Z4014,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,Z2256,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z4135,Z947,Z947⟩,(R Z1716 u50 50),Z2410⟩,⟨⟨(R u1 Z385 1),Z3753,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1110,Z1857,Z2610⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,(R (R Z1372 u89 89) u123 123),(R Z2034 u56 56),(R u120 Z2783 120)⟩,⟨⟨(R u32 Z751 32),Z4034,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),Z2283,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3415,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z986,Z4155,Z986,Z986⟩,Z1757,Z2432⟩,⟨⟨Z450,Z3897,Z450,Z450⟩,(R u71 Z1152 71),(R Z1900 u69 69),Z2655⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R u57 Z2080 57),Z2820⟩,⟨⟨(R u1 Z802 1),Z4055,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,(R u42 Z2330 42),Z3178⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3488,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1035,Z1794,Z2469⟩,⟨⟨Z500,Z3915,Z500,Z500⟩,(R u57 Z1226 57),(R u70 Z1944 70),Z2689⟩,⟨⟨(R u70 Z670 70),Z3996,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u96 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2844⟩,⟨⟨Z873,Z4075,Z873,Z873⟩,Z1573,Z2358,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z4082,Z886,Z886⟩,(R Z1581 u96 96),Z2371⟩,⟨⟨(R u71 Z301 71),Z3505,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1045,Z1799,Z2477⟩,⟨⟨Z507,Z3922,Z507,Z507⟩,Z1237,(R u70 Z1951 70),Z2697⟩,⟨⟨(R u70 Z679 70),(R Z4001 u50 50),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,Z2201,Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3307 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z4123,Z921,Z921⟩,(R u1 Z1655 1),Z2393⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3642,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),Z1837,(R u122 Z2582 122)⟩,⟨⟨Z563,Z3941,Z563,Z563⟩,Z1339,(R u71 Z1997 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),Z2267,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z958,Z4141,Z958,Z958⟩,(R Z1741 u106 106),Z2415⟩,⟨⟨Z421,Z3811,Z421,Z421⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z607,Z3962,Z607,Z607⟩,Z1377,Z2048,Z2788⟩,⟨⟨Z769,(R Z4041 u50 50),Z769,Z769⟩,Z1499,(R (R Z2302 u61 61) u173 173),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3427,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z4161,Z999,Z999⟩,Z1772,Z2444⟩,⟨⟨(R Z473 u106 106),Z3902,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1163,(R u6 Z1915 6),Z2676⟩,⟨⟨(R u6 Z642 6),Z3980,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1394 32),(R u42 Z2135 42),(R Z2831 u56 56)⟩,⟨⟨(R Z814 u145 145),Z4061,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1540 32),Z2337,(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4087,Z896,Z896⟩,(R Z1585 u96 96),(R Z2380 u106 106)⟩,⟨⟨(R u71 Z309 71),Z3522,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1054 u69 69),(R (R Z1821 u44 44) u164 164),Z2484⟩,⟨⟨Z519,(R Z3926 u50 50),Z519,Z519⟩,Z1286,(R u7 Z1965 7),Z2706⟩,⟨⟨(R u7 Z691 7),Z4005,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2217 u105 105) u123 123),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3319,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z4127,Z931,Z931⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1846,Z2586⟩,⟨⟨Z574,Z3946,Z574,Z574⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2003 71),Z2753⟩,⟨⟨(R u71 Z729 71),Z4026,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1484 32),(R Z2272 u106 106),(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z187,Z3382,Z187,Z187⟩,⟨(R Z976 u148 148),Z4146,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1745 u106 106),Z2420⟩,⟨⟨(R u42 Z431 42),Z3823,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u7 Z1130 7),Z1883,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z613,(R Z3966 u50 50),Z613,Z613⟩,(R u32 Z1381 32),Z2059,(R u120 Z2793 120)⟩,⟨⟨(R Z789 u96 96),Z4046,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1516,Z2317,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1003,Z1777,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z480,Z3906,Z480,Z480⟩,(R u120 Z1193 120),(R u6 Z1923 6),(R u120 Z2680 120)⟩,⟨⟨(R u6 Z650 6),Z3984,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u120 Z2836 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4067,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,(R u42 Z2342 42),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3263 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4104,Z902,Z902⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2384⟩,⟨⟨(R u71 Z313 71),Z3548,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),Z1826,(R u57 Z2499 57)⟩,⟨⟨Z527,Z3930,Z527,Z527⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1974 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z4011,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R (R Z2222 u105 105) u123 123),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3325,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z4132,Z939,Z939⟩,(R u42 Z1695 42),Z2406⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1850,Z2601⟩,⟨⟨Z578,Z3950,Z578,Z578⟩,Z1365,Z2012,(R u120 Z2780 120)⟩,⟨⟨Z739,Z4031,Z739,Z739⟩,Z1488,Z2277,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,(R Z4151 u50 50),Z980,Z980⟩,Z1751,Z2425⟩,⟨⟨(R u42 Z440 42),Z3868,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u71 Z1146 71),Z1890,(R Z2645 u123 123)⟩,⟨⟨Z622,Z3970,Z622,Z622⟩,(R u32 Z1386 32),(R u57 (R u42 Z2074 42) 57),Z2817⟩,⟨⟨(R u1 Z795 1),Z4051,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),(R (R Z2327 u105 105) u125 125),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3471,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1027 u5 5),Z1784,Z2466⟩,⟨⟨Z493,Z3910,Z493,Z493⟩,(R u57 Z1220 57),(R u70 Z1938 70),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z664 70),Z3988,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2183,(R u120 Z2840 120)⟩,⟨⟨Z856,Z4071,Z856,Z856⟩,Z1553,(R u42 Z2348 42),Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3296,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z4108,Z909,Z909⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3632,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),Z1830,(R u57 Z2506 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3936,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u122 Z1313 122),(R u71 Z1988 71),Z2729⟩,⟨⟨(R u7 Z706 7),Z4015,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),Z2257,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z4137,Z949,Z949⟩,Z1720,Z2411⟩,⟨⟨(R u65 Z396 65),Z3754,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),Z1860,Z2613⟩,⟨⟨Z596,Z3956,Z596,Z596⟩,(R Z1373 u123 123),(R Z2035 u56 56),Z2784⟩,⟨⟨(R u32 Z755 32),Z4036,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1493 32),(R (R Z2297 u61 61) u173 173),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z4156,Z988,Z988⟩,Z1760,Z2433⟩,⟨⟨Z453,Z3898,Z453,Z453⟩,(R u71 Z1153 71),(R Z1901 u69 69),Z2656⟩,⟨⟨(R Z632 u69 69),Z3976,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1390,(R u57 Z2081 57),Z2821⟩,⟨⟨(R u1 Z804 1),(R Z4056 u50 50),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1535 32),Z2332,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1037,Z1795,Z2472⟩,⟨⟨Z501,Z3916,Z501,Z501⟩,(R u57 Z1229 57),(R u70 Z1946 70),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z673 70),Z3997,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1426 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2845⟩,⟨⟨Z875,Z4076,Z875,Z875⟩,Z1575,Z2359,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
