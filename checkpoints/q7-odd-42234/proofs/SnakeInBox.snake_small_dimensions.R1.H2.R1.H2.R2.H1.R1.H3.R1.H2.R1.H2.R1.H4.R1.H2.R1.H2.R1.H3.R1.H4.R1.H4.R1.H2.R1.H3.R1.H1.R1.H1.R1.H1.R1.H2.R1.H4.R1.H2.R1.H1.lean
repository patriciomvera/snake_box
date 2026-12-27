import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153058409375531192) (lf 155653) (lf 155653)) (node (lf 31339370061861) (lf 15436128358) (lf 31339370061861) (lf 31339370061861)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 15704342545) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 7181492323)) (node (node (lf 14563860617) (lf 3277119) (lf 14563860617) (lf 14563860617)) (node (lf 31339772698647) (lf 128656283091016) (lf 31339772698647) (lf 31339772698647)) (lf 8781650092566125297862) (lf 9150634525732254580904)) (node (node (lf 1843361) (lf 3457383) (lf 1843361) (lf 1843361)) (lf 16980091067) (lf 12617996333166656798742) (lf 7449927727))) (node (node (node (lf 873787397950718084) (lf 17249050845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 12214255623) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 6510338135)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 120407194820755) (lf 3490121) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (lf 132506252353743) (lf 62129722712141)) (node (node (lf 29140078370853) (lf 3506545) (lf 29140078370853) (lf 29140078370853)) (lf 12819325111) (lf 66526426882121) (lf 62129856716849))) (node (node (node (lf 1368199) (lf 17249018097) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 15435874311) (lf 96218878664867) (lf 96218878664867)) (lf 127007083520195) (lf 1008928926708908190)) (node (node (lf 10182981046450943836164) (lf 3522857) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3424597) (lf 10805813397) (lf 10805813397)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (lf 48933972369477) (lf 132507057873101)) (node (node (lf 6641602578041397330052) (lf 3473789) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248542897) (lf 123709622493385) (lf 132507057856689))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 7315234853) (lf 12482723857) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 141302345490593)) (node (node (lf 10671546515) (lf 3408183) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286613) (lf 116560715481146) (lf 33538930286613) (lf 33538930286613)) (lf 6376005711) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3440993) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455804051482) (lf 138555109113976) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315076) (lf 8855504637150434525356)) (node (node (lf 100617059377319) (lf 12214902838) (lf 100617059377319) (lf 100617059377319)) (lf 5033730115) (lf 1810525) (lf 203416228479026)))) (node (node (node (node (lf 548883) (lf 1925339) (lf 548883) (lf 548883)) (node (lf 10920688686960707141640) (lf 16107217008) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926090784102505085681668) (lf 139103322218701)) (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 16643981329) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 7181459491)) (node (node (lf 14564139157) (lf 3178821) (lf 14564139157) (lf 14564139157)) (node (lf 11437260579666835947558) (lf 117661971955796) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 53331750395977) (lf 61030211084387)) (node (node (lf 2886000675) (lf 3391851) (lf 2886000675) (lf 2886000675)) (lf 12685058205) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 303109) (lf 7449862207) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 13422362631) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172896167501956) (lf 6376054863)) (node (node (lf 5570207763) (lf 3178789) (lf 5570207763) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 136350717116456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 981897982156300482) (lf 129757943210148)) (node (node (lf 2214830107) (lf 3244363) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 138552827412566) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353737) (lf 68726792478797)) (node (node (lf 88253503491431971867082756) (lf 3424627) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819292319) (lf 66526963769417) (lf 13577312605488510795824))) (node (node (node (lf 9740205138888510980100) (lf 3162371) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981860438178) (lf 16107044871) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 53332690051161)) (node (node (lf 99516339626131) (lf 3260715) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (lf 14832738507) (lf 130857454854342)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (node (lf 12416622761) (lf 131956697071716) (lf 12416622761) (lf 12416622761)) (lf 46734814781461) (lf 130307900350637)) (node (node (lf 8412526040113757855876) (lf 57349) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685025441) (lf 14564368585) (lf 141303419314385))) (node (node (node (lf 1417373) (lf 3178761) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 14227767313) (lf 12684992683) (lf 12684992683)) (lf 12101424440460528091144) (lf 123709890896033)) (node (node (lf 14429708439) (lf 3178809) (lf 14429708439) (lf 14429708439)) (node (lf 11363446580124630417428) (lf 125356808634426) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 132506789388489)) (node (node (lf 12819095707) (lf 3195235) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 990910679573102740) (lf 1957999)) (node (node (lf 127005338427555) (lf 13422862408) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 68725987057741) (lf 8120893496)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 16912523388) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 59930162520101)) (node (node (lf 972878684649324680) (lf 3162439) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11437260579116744491030) (lf 126458065109076) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 101553310987325458780586000) (lf 13355938164705535475786)) (node (node (lf 11208532131) (lf 3342701) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 999917878962077846) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 7382745150) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3211559) (lf 10134659219) (lf 10134659219)) (node (lf 11879702697) (lf 109963242962996) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 1892455)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (node (lf 101717107974313) (lf 15705260138) (lf 101717107974313) (lf 101717107974313)) (lf 8855446076609772716176) (lf 62129722662957)) (node (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (lf 12819341497) (lf 136903762043093) (lf 132507192107217))) (node (node (node (lf 368657) (lf 3227907) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 16912449543) (lf 1417261) (lf 1417261)) (lf 7896134315035445444742) (lf 12986944728738600517664)) (node (node (lf 14295474325) (lf 3309873) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (node (lf 16711622825) (lf 131956831289446) (lf 16711622825) (lf 16711622825)) (lf 12544200349672429731908) (lf 132507057823949)) (node (node (lf 56628540153895) (lf 1187845) (lf 56628540153895) (lf 56628540153895)) (lf 17248428193) (lf 16711950553) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 1785873) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 118209782210711) (lf 3309881) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366442524836) (lf 136351925076026) (lf 103366442524836) (lf 103366442524836)) (lf 14966989007) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 52232775720983) (lf 62129856897103)) (node (node (lf 8486285992611741450374) (lf 14362386518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 12839366271999003951132) (lf 141303956185273)))) (node (node (node (node (lf 1597575) (lf 1711436585126035516) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 11274616839) (lf 128104984289447) (lf 128104984289447)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 1603336999258325028)) (node (node (lf 1270031589472165906) (lf 3375433) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 104465954168982) (lf 138552693194836) (lf 104465954168982) (lf 104465954168982)) (lf 123709085573325) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3408241) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 48934106603593) (lf 1080995317645164718))) (node (node (node (lf 319495) (lf 17249050873) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 15033171975) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 1220629) (lf 3375401) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 123157382692916) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 1612349146651181094)) (node (node (lf 6241624093) (lf 3277139) (lf 6241624093) (lf 6241624093)) (node (lf 1515703) (lf 125359358771296) (lf 1515703) (lf 1515703)) (lf 5839151171) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 3375485) (lf 99517413531813) (lf 99517413531813)) (lf 12819308721) (lf 15101272279) (lf 141303419363537))) (node (node (node (lf 630813) (lf 3326211) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 12080021521) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 141302345490653)) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 131953610063926) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 128108608659625)) (node (node (lf 4228112407) (lf 3277151) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399019) (lf 136355146301546) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429617172) (lf 139104127590605)) (node (node (lf 88859811120685952352403462) (lf 11275378728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1153025970829394080) (lf 14832853195) (lf 9445818463007429755056))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 15301640209) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 6913040483)) (node (node (lf 12416376981) (lf 3506491) (lf 12416376981) (lf 12416376981)) (node (lf 846777897163456660) (lf 14631370824) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 136904835670185)) (node (node (lf 15100813471) (lf 3539301) (lf 15100813471) (lf 15100813471)) (lf 11658617006051033448476) (lf 47834326425623) (lf 7449960551)) (node (node (lf 26940786663461) (lf 15033475168) (lf 26940786663461) (lf 26940786663461)) (lf 55530236715075) (lf 139103322218715) (lf 140754200363192))))) (node (node (node (node (node (lf 548869) (lf 2072811) (lf 548869) (lf 548869)) (node (lf 31338833158153) (lf 15704342533) (lf 31338833158153) (lf 31338833158153)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 15704662122) (lf 4228243499) (lf 4228243499)) (lf 128106595131529) (lf 6913024067)) (node (node (lf 14564139159) (lf 3309887) (lf 14564139159) (lf 14564139159)) (node (lf 34638307680295) (lf 131954818023496) (lf 34638307680295) (lf 34638307680295)) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 2617548835) (lf 3506535) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 12617996332616565440534) (lf 110620845065368920025317422))) (node (node (node (lf 1089541) (lf 16980484317) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 12214919222) (lf 128105521160357) (lf 128105521160357)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 126455112319016) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3539273) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813353) (lf 128657222615126) (lf 31339772813353) (lf 31339772813353)) (lf 123709085556937) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 3539313) (lf 55528357437477) (lf 55528357437477)) (lf 12819325103) (lf 53332287332425) (lf 1657386792662171728))) (node (node (node (lf 1630343) (lf 17249018081) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 15436144742) (lf 129204227498147) (lf 129204227498147)) (lf 118211393167559) (lf 1008928926440472734)) (node (node (lf 10537312403) (lf 3162411) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 100344827939109294114947140) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3473749) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 138553498501216) (lf 12416622761) (lf 12416622761)) (lf 48933972369429) (lf 132507057873069)) (node (node (lf 8412490009117514285188) (lf 3506557) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248542881) (lf 136904298930389) (lf 141303419347153))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 7315365933) (lf 12483436602) (lf 7315365933) (lf 7315365933)) (lf 48933703852101) (lf 141302345474265)) (node (node (lf 12282159251) (lf 3424567) (lf 12282159251) (lf 12282159251)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3473761) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 120960776315028) (lf 9298240007368015970476)) (node (node (lf 127005338443943) (lf 12482723845) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 53332555767885) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 1925307) (lf 548899) (lf 548899)) (node (lf 10920724715757726105608) (lf 16643981317) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926681079912863791333380) (lf 139103322218653)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 106993846205060452603936802)) (node (node (lf 828750302433935496) (lf 3195205) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579666835947542) (lf 14631469140) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62127843418185) (lf 61030211084331)) (node (node (lf 6644097059) (lf 3441003) (lf 6644097059) (lf 6644097059)) (lf 16980091061) (lf 122060287959238) (lf 132507192058063))) (node (node (node (lf 565253) (lf 901214) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 13422878792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 6376054815)) (node (node (lf 1812127763) (lf 3195173) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 138549740404776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1053955576194228418) (lf 127558718357668)) (node (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (node (lf 1405189058262908980) (lf 15034171488) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 8265082710607389065360) (lf 68726792478765)) (node (node (lf 88255274378863047984037892) (lf 3473779) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 12691900403601495457864) (lf 1657386792661942320))) (node (node (node (lf 13490266249) (lf 3187075) (lf 13490266249) (lf 13490266249)) (node (lf 1053944579064430763) (lf 16107233392) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 130857454854310)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (node (lf 136901614280873) (lf 136354743648356) (lf 136901614280873) (lf 136901614280873)) (lf 51133264076869) (lf 139104127639757)) (node (node (lf 1368103) (lf 1105925) (lf 1368103) (lf 1368103)) (lf 17248526513) (lf 16711885013) (lf 141303419314353))) (node (node (node (lf 1679517) (lf 3211529) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 12101460469257547055112) (lf 141302345474209)) (node (node (lf 14429905047) (lf 3211577) (lf 14429905047) (lf 14429905047)) (node (lf 11363464594523139899412) (lf 126456320278586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 132506789388457)) (node (node (lf 12819095703) (lf 3309923) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 1761367) (lf 62129856929895)) (node (node (lf 127005875298467) (lf 14227767301) (lf 127005875298467) (lf 127005875298467)) (lf 6644359235) (lf 68725987057693) (lf 8120893496)))) (node (node (node (node (lf 1597573) (lf 208915598770268) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 139271) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 58829040083011) (lf 59930162274341)) (node (node (lf 972878685320429704) (lf 3211591) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 101717107859607) (lf 128657088397396) (lf 101717107859607) (lf 101717107859607)) (lf 101553901283135817486237712) (lf 13355938164705535475754)) (node (node (lf 11476967587) (lf 3285391) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 122060220711062) (lf 1080995317913796814))) (node (node (node (lf 1613957) (lf 7382745150) (lf 1613957) (lf 1613957)) (node (lf 32438613270563) (lf 14362402902) (lf 32438613270563) (lf 32438613270563)) (lf 56630687899719) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 116560312827956) (lf 132503030849705) (lf 132503030849705)) (lf 6241755211) (lf 61029808365639)) (node (node (lf 4093911069) (lf 3244369) (lf 4093911069) (lf 4093911069)) (node (lf 12416639157) (lf 16107913328) (lf 12416639157) (lf 12416639157)) (lf 5839167571) (lf 68727060930637)) (node (node (lf 99517413499043) (lf 3449251) (lf 99517413499043) (lf 99517413499043)) (lf 12819341489) (lf 14564384981) (lf 141303419363561))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 16912539772) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 12986944728738600452128)) (node (node (lf 14295670933) (lf 3375413) (lf 14295670933) (lf 14295670933)) (node (lf 33538930286643) (lf 125356540198966) (lf 33538930286643) (lf 33538930286643)) (lf 14832738501) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (node (lf 2039993) (lf 136354877866086) (lf 2039993) (lf 2039993)) (lf 12544200349672429731860) (lf 132507057823917)) (node (node (lf 56628540137507) (lf 1089553) (lf 56628540137507) (lf 56628540137507)) (lf 855787295642878112) (lf 16711885001) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 1786001) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 7896026205551422750854) (lf 3359035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442524820) (lf 138550948364346) (lf 103366442524820) (lf 103366442524820)) (lf 16040730831) (lf 136905372803273)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 48934106488855) (lf 62129856897071)) (node (node (lf 8486322024707362447494) (lf 1785861) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 111063963566275) (lf 12839492374438441746460) (lf 141303956054201)))) (node (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 11275395112) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 9298167940976408625308)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 13134568224772871192612)) (node (node (lf 87421711769747) (lf 3408201) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167352037526) (lf 14631485526) (lf 101167352037526) (lf 101167352037526)) (lf 132505178595533) (lf 1941613)) (node (node (lf 29139809902627) (lf 3441009) (lf 29139809902627) (lf 29139809902627)) (lf 4228309039) (lf 66526426882133) (lf 1076488969238724782))) (node (node (node (lf 581639) (lf 17249050865) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 15033491552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 122610245099679)) (node (node (lf 29139004465171) (lf 3408169) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686381) (lf 125356405981236) (lf 16174686381) (lf 16174686381)) (lf 7315529805) (lf 1612345298024710182)) (node (node (lf 10805813403) (lf 3342675) (lf 10805813403) (lf 10805813403)) (node (lf 16711622839) (lf 126458870415456) (lf 16711622839) (lf 16711622839)) (lf 5839151123) (lf 110016382146554406048989228)) (node (node (lf 125905692598437) (lf 3391869) (lf 125905692598437) (lf 125905692598437)) (lf 12819308705) (lf 136903762043081) (lf 132507191877809))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 4094042157) (lf 12080783412) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 123710025179345)) (node (node (lf 10256632915856606773254) (lf 3506485) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 33538661834773) (lf 136351656640566) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 136905372803303)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (node (lf 33539064487979) (lf 138554169589866) (lf 33539064487979) (lf 33539064487979)) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 96218610196643) (lf 12080021509) (lf 96218610196643) (lf 96218610196643)) (lf 1153025970560958624) (lf 14967070923) (lf 811091))) (node (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 15302008932) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 7181475939)) (node (node (lf 14563860629) (lf 3522875) (lf 14563860629) (lf 14563860629)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (lf 14966972615) (lf 9150666052579048063176)) (node (node (lf 15100813471) (lf 3359079) (lf 15100813471) (lf 15100813471)) (lf 12685107381) (lf 12617996333166656897094) (lf 7449960527)) (node (node (lf 31338833174565) (lf 15301640197) (lf 31338833174565) (lf 31338833174565)) (lf 46734412128323) (lf 123709890977949) (lf 140754200232120))))) (node (node (node (node (node (lf 155655) (lf 2072795) (lf 155655) (lf 155655)) (node (lf 89462576903014139050622984) (lf 15704563818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 139103322218709)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 16107044881) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443769540) (lf 6913024035)) (node (node (lf 12416458901) (lf 3350935) (lf 12416458901) (lf 12416458901)) (node (lf 34638307680279) (lf 136352864600136) (lf 34638307680279) (lf 34638307680279)) (lf 53331750412361) (lf 9150666052578913616040)) (node (node (lf 2885984291) (lf 3539303) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 122610110881943) (lf 132507192090855))) (node (node (node (lf 73733) (lf 16980484285) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 12482723847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670170696942895236) (lf 6510338127)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 128654135607336) (lf 62125695688745) (lf 62125695688745)) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (lf 132505178579145) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 3359091) (lf 55528894308389) (lf 55528894308389)) (lf 12819325087) (lf 66526963769429) (lf 1657386792662171696))) (node (node (node (lf 1122313) (lf 17248952545) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 15704342535) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 1004422578034032798)) (node (node (lf 12147925139) (lf 3195179) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3490133) (lf 14832378013) (lf 14832378013)) (node (lf 1515701) (lf 126459138850916) (lf 1515701) (lf 1515701)) (lf 51132995625029) (lf 139104127639781)) (node (node (lf 8412526037914533249156) (lf 3539325) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685090977) (lf 15101272277) (lf 141303419347121))) (node (node (node (lf 1417349) (lf 3547567) (lf 1417349) (lf 1417349)) (node (lf 11879686315) (lf 13422362641) (lf 11879686315) (lf 11879686315)) (lf 12101460473106039095364) (lf 123709890961569)) (node (node (lf 14429642899) (lf 3473719) (lf 14429642899) (lf 14429642899)) (node (lf 11363464596172608782372) (lf 14631256122) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989323) (lf 128108608430249)) (node (node (lf 14966595743) (lf 3490145) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 118761551593620) (lf 9298226494919463764140)) (node (node (lf 127005875314855) (lf 12483338298) (lf 127005875314855) (lf 127005875314855)) (lf 6644342851) (lf 68725987057749) (lf 991320)))) (node (node (node (node (lf 9518817198302440767492) (lf 1794235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145800) (lf 16644087928) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 112713432342723) (lf 139103053717709)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 972865490509791368) (lf 3227973) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437233557518980268054) (lf 123159530176596) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 62128917192781) (lf 59930565173291)) (node (node (lf 6644129827) (lf 3457387) (lf 6644129827) (lf 6644129827)) (lf 16980091053) (lf 122060287959190) (lf 132507192058031))) (node (node (node (lf 1122437) (lf 901182) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56629748359235) (lf 12913153249393488019486)) (node (node (lf 5570224147) (lf 3227941) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914660876304) (lf 100067638165556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1053962173398221003) (lf 129757741613220)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (node (lf 1405189058262908968) (lf 15302606948) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 95119098552483) (lf 3506547) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 123709622509781) (lf 1657386792527724592))) (node (node (node (lf 7379454313395251101828) (lf 3195139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 16643981319) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023044291) (lf 53332690018385)) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 138553766936676) (lf 16711622837) (lf 16711622837)) (lf 51133264076821) (lf 139104127639725)) (node (node (lf 56627600613411) (lf 1089543) (lf 56627600613411) (lf 56627600613411)) (lf 17248526497) (lf 136904298930377) (lf 132506789224625))) (node (node (node (lf 1679533) (lf 3227913) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 14362001425) (lf 12685025453) (lf 12685025453)) (lf 12101460473106039095304) (lf 9445746397716005191888)) (node (node (lf 100615985488019) (lf 3227961) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608667668) (lf 128655343566906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 136904835899593)) (node (node (lf 14966579351) (lf 3342691) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 52232775721043) (lf 7584211051)) (node (node (lf 127005875364007) (lf 14228168788) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 68725718556749) (lf 8120893496)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 1187847) (lf 92919941079177) (lf 92919941079177)) (lf 125907840311491) (lf 9298167940976811344028)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 1486230763086635074) (lf 1603340847750594628)) (node (node (lf 972878685320413320) (lf 3227975) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (lf 101553901350691461298487312) (lf 13355938164155175485482)) (node (node (lf 11476983971) (lf 3309935) (lf 11476983971) (lf 11476983971)) (lf 4228341815) (lf 1777753) (lf 1080995317913796782))) (node (node (node (lf 73735) (lf 141304224751857) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1785863) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 117659824472116) (lf 16174686383) (lf 16174686383)) (lf 7315497035) (lf 61029808365607)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (node (lf 136901614297269) (lf 16644784248) (lf 136901614297269) (lf 136901614297269)) (lf 5704933443) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (lf 12819341473) (lf 123709622509769) (lf 132507192074449))) (node (node (node (lf 237573) (lf 3285391) (lf 237573) (lf 237573)) (node (lf 4094009387) (lf 11274616849) (lf 4094009387) (lf 4094009387)) (lf 8486466154191170060422) (lf 12986944728738332016672)) (node (node (lf 117110136348821) (lf 3391797) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 126456051843126) (lf 31339638579237) (lf 31339638579237)) (lf 15906480325) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3178841) (lf 4228112411) (lf 4228112411)) (node (lf 16711622825) (lf 138553901154406) (lf 16711622825) (lf 16711622825)) (lf 12544182333624451366932) (lf 139104396091597)) (node (node (lf 56628540203047) (lf 1187973) (lf 56628540203047) (lf 56628540203047)) (lf 1153025970829459632) (lf 9150593986187843240136) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 15033171985) (lf 15906349229) (lf 15906349229)) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 10805764245) (lf 3391803) (lf 10805764245) (lf 10805764245)) (node (lf 101167217803412) (lf 116561655005256) (lf 101167217803412) (lf 101167217803412)) (lf 13893198023) (lf 136905372803241)) (node (node (lf 1297054836638056464) (lf 3457381) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 68723570810925) (lf 52232641470535) (lf 7584211023)) (node (node (lf 8486322024707295297670) (lf 1785989) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 123709890978005) (lf 136904835801273)))) (node (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 12080021511) (lf 128104447402121) (lf 128104447402121)) (lf 125908377215173) (lf 1826911)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 14631108648) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 1603340847750348836)) (node (node (lf 120407194837147) (lf 3424585) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552431766) (lf 123159664394326) (lf 855785096552431766) (lf 855785096552431766)) (lf 123709085573321) (lf 62129722712165)) (node (node (lf 55528088969251) (lf 3457393) (lf 55528088969251) (lf 55528088969251)) (lf 4228309023) (lf 53332287348809) (lf 1974385))) (node (node (node (lf 1122439) (lf 17249050849) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 15301640199) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 1008928926708973774)) (node (node (lf 46732801122323) (lf 3424553) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686377) (lf 126455917625396) (lf 16174686377) (lf 16174686377)) (lf 6241755205) (lf 1612349146650951718)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (node (lf 12416639145) (lf 128657893703776) (lf 12416639145) (lf 12416639145)) (lf 12470386349580669698066) (lf 132507057873125)) (node (node (lf 125906229469349) (lf 3416479) (lf 125906229469349) (lf 125906229469349)) (lf 17248542905) (lf 14564384969) (lf 141303419347177))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315267629) (lf 12214255633) (lf 7315267629) (lf 7315267629)) (lf 48933166964805) (lf 123710025179297)) (node (node (lf 10256777031044682629126) (lf 3522869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (lf 5436465227) (lf 132506789404873)) (node (node (lf 6375858207) (lf 3375457) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115755) (lf 136355548954736) (lf 34638576115755) (lf 34638576115755)) (lf 119311307415701) (lf 9298240007368016167116)) (node (node (lf 100616656707747) (lf 12080685108) (lf 100616656707747) (lf 100616656707747)) (lf 1153024871049330848) (lf 14967070875) (lf 811059))) (node (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 15435874321) (lf 4228259887) (lf 4228259887)) (lf 119311039013061) (lf 6778806339)) (node (node (lf 10805764233) (lf 3277117) (lf 10805764233) (lf 10805764233)) (node (lf 34638441930791) (lf 125357748158536) (lf 34638441930791) (lf 34638441930791)) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 1319069) (lf 3408231) (lf 1319069) (lf 1319069)) (lf 12685107373) (lf 12617996333166656897046) (lf 7449960495)) (node (node (lf 31339370061863) (lf 15301910628) (lf 31339370061863) (lf 31339370061863)) (lf 55530505150531) (lf 121510733455565) (lf 136904768684216))))) (node (node (node (node (node (lf 286739) (lf 2072763) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 16107044869) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042086981) (lf 123709890928797)) (node (node (lf 1695879) (lf 3178773) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 7181459523)) (node (node (lf 14563942549) (lf 3547567) (lf 14563942549) (lf 14563942549)) (node (lf 34638307581975) (lf 138551887888456) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 1925227)) (node (node (lf 6644080675) (lf 3359083) (lf 6644080675) (lf 6644080675)) (lf 12685058221) (lf 119311441649815) (lf 132507192090831))) (node (node (node (lf 172037) (lf 1153060608667254972) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 12483354682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 6510338079)) (node (node (lf 1812111379) (lf 3457315) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 131952670539816) (lf 62125695672361) (lf 62125695672361)) (lf 129207314800843) (lf 129757943210180)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (node (lf 66524279136297) (lf 136353804124246) (lf 66524279136297) (lf 66524279136297)) (lf 132506252353741) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 3391859) (lf 55528894341157) (lf 55528894341157)) (lf 12819292335) (lf 66526426865737) (lf 13577312605488510795824))) (node (node (node (lf 9740061023700435124228) (lf 1157563659344281824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837765199746654370) (lf 15704580202) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 1843297)) (node (node (lf 14295408787) (lf 3244331) (lf 14295408787) (lf 14295408787)) (node (lf 3557187603) (lf 102266795671606) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3539285) (lf 12684861589) (lf 12684861589)) (node (lf 16711622837) (lf 128658162139236) (lf 16711622837) (lf 16711622837)) (lf 51132995624981) (lf 130307900350669)) (node (node (lf 8412526040113556504708) (lf 3383707) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248526521) (lf 136903762026697) (lf 132507057660081))) (node (node (node (lf 1679493) (lf 3383707) (lf 1679493) (lf 1679493)) (node (lf 11611234469) (lf 13422960712) (lf 11611234469) (lf 11611234469)) (lf 99135164195684672269221896) (lf 141302345474257)) (node (node (lf 12282224791) (lf 3522871) (lf 12282224791) (lf 12282224791)) (node (lf 11363464596172608782356) (lf 123157785346106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 120960574849172) (lf 9298240007367613317292)) (node (node (lf 100617059360931) (lf 13422362629) (lf 100617059360931) (lf 100617059360931)) (lf 5033746499) (lf 53332555767837) (lf 991288)))) (node (node (node (node (lf 1204357) (lf 138554170359994) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 16912449541) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 59930162520133)) (node (node (lf 972878685320429716) (lf 3342661) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437260579666835849238) (lf 125358553464916) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62128917192777) (lf 61030076801067)) (node (node (lf 87650737709102135901454371) (lf 3309933) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091037) (lf 118761685827734) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 770110) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 5570256915) (lf 3309861) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 102266661453876) (lf 11879702701) (lf 11879702701)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 6241361947) (lf 3457357) (lf 6241361947) (lf 6241361947)) (node (lf 12416639157) (lf 15436824678) (lf 12416639157) (lf 12416639157)) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (lf 860289795624386718) (lf 119311441764553) (lf 141303419363565))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (node (lf 1053944579064422562) (lf 16644104312) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023109831) (lf 12986944728738600517712)) (node (node (lf 12147990677) (lf 3211569) (lf 12147990677) (lf 12147990677)) (node (lf 3959840787) (lf 14631223350) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 127558852591782)) (node (node (lf 4228128799) (lf 3473751) (lf 4228128799) (lf 4228128799)) (node (lf 1515689) (lf 128658296356966) (lf 1515689) (lf 1515689)) (lf 48933972254741) (lf 139104396091621)) (node (node (lf 56628003282983) (lf 139269) (lf 56628003282983) (lf 56628003282983)) (lf 17248493729) (lf 15101272265) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 14362484822) (lf 15906250925) (lf 15906250925)) (lf 12101460473106039078920) (lf 8302034753247350751392)) (node (node (lf 118209782145171) (lf 3277113) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3375461) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 52232775721031) (lf 7584211047)) (node (node (lf 6715398561535624495238) (lf 14362001413) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624713411) (lf 68725718556701) (lf 141303956185305)))) (node (node (node (node (lf 1335431) (lf 208915598639164) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 1187975) (lf 128104447402149) (lf 128104447402149)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 1486246156383641666) (lf 1603340847750594596)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 104465954168998) (lf 136353669906516) (lf 104465954168998) (lf 104465954168998)) (lf 114912858317001) (lf 16040960235)) (node (node (lf 93469629776035) (lf 3375473) (lf 93469629776035) (lf 93469629776035)) (lf 4228341807) (lf 53332287348821) (lf 1080995317913600174))) (node (node (node (lf 188423) (lf 141304224751841) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1785991) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 84672462880915) (lf 3326247) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686313) (lf 14631206964) (lf 11879686313) (lf 11879686313)) (lf 5436448837) (lf 1612349146651181126)) (node (node (lf 6241361941) (lf 3227987) (lf 6241361941) (lf 6241361941)) (node (lf 12416639145) (lf 16913219708) (lf 12416639145) (lf 12416639145)) (lf 5704933395) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 3219847) (lf 125906229436579) (lf 125906229436579)) (lf 17248542909) (lf 136904298930391) (lf 132507192074417))) (node (node (node (lf 368669) (lf 3293443) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 11275477032) (lf 7315234859) (lf 7315234859)) (lf 8486466157489704943750) (lf 12986944727638820388896)) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 128655075131446) (lf 31339638579221) (lf 31339638579221)) (lf 15906611405) (lf 128108608659657)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 131957099724906) (lf 1531963) (lf 1531963)) (lf 12544200348022960848916) (lf 139104396091565)) (node (node (lf 88858040197222780681601030) (lf 11274616837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1153025970829459616) (lf 14967087323) (lf 9445818464106941382832))) (node (node (node (lf 253959) (lf 3293453) (lf 253959) (lf 253959)) (node (lf 8707709976289488486564) (lf 15033573472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 10134659209) (lf 3440955) (lf 10134659209) (lf 10134659209)) (node (lf 103366241058964) (lf 117661166649416) (lf 103366241058964) (lf 103366241058964)) (lf 14966972619) (lf 132506789159081)) (node (node (lf 1319071) (lf 3506533) (lf 1319071) (lf 1319071)) (lf 68723570810909) (lf 52232641470487) (lf 7584210991)) (node (node (lf 1384489) (lf 15033171973) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 123709890977997) (lf 140754200363224)))) (node (node (node (node (lf 1597603) (lf 17249050861) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 12080701492) (lf 101716705222821) (lf 101716705222821)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3457353) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 125358687682646) (lf 104465886920854) (lf 104465886920854)) (lf 132505178595529) (lf 68727060930667)) (node (node (lf 55528894275619) (lf 3482023) (lf 55528894275619) (lf 55528894275619)) (lf 11732412989545260630046) (lf 66526963769431) (lf 62129856946257))) (node (node (node (lf 1237127) (lf 141303956250849) (lf 1237127) (lf 1237127)) (node (lf 10994736881380318609451) (lf 15301927012) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 118210990497987) (lf 1008928926708973726)) (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 128654940913716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297257) (lf 131956428636256) (lf 136901614297257) (lf 136901614297257)) (lf 1744981) (lf 139104396091627)) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (lf 12819243169) (lf 16711885015) (lf 132507057856721))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 4094009381) (lf 12215001142) (lf 4094009381) (lf 4094009381)) (lf 48933703852103) (lf 123710025113761)) (node (node (lf 10256777044238822162438) (lf 3359031) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33538930286629) (lf 109963645616186) (lf 33538930286629) (lf 33538930286629)) (lf 5436465223) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3408225) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455804051498) (lf 138554572243056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 127004935774371) (lf 12214255621) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 999920078253801626) (lf 679987))) (node (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 15436226662) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 6778806307)) (node (node (lf 14563942551) (lf 3162431) (lf 14563942551) (lf 14563942551)) (node (lf 34638441930775) (lf 126457259802696) (lf 34638441930775) (lf 34638441930775)) (lf 16040845519) (lf 8855486620552901755048)) (node (node (lf 15100813469) (lf 3424615) (lf 15100813469) (lf 15100813469)) (lf 12685107357) (lf 12617969311018801217558) (lf 7449927759)) (node (node (lf 31338833174537) (lf 15435874309) (lf 31338833174537) (lf 31338833174537)) (lf 55531042021443) (lf 139103053766869) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2472829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8462e8c3e996b1bbc3718c5b13f627fc4f38c9f18d23152658c59518e50eb61a687fc843b08744f7834d0b7e1fec3fe80d9108620e442089f7141e281c6588393075a31144f589df12b20c1c49f8c3f10ba31544f3421d93de0d342df87fd0ff603644e889cb004632d44ef8c45179a0f0c0e58113187e08740264cb5869a16fc3fd8841140e210c4fb87fd184632d44f585a313ce2f1c61f4cb5869a16fc3fd8841140e03644e889cb0046034c65a8cd098471bbc3718ccf13f627fc18386790ede308c64f4cab978225ba61fc6ed0dc232ac61f4cd38db61b9c65e4cd1809a0442667c6e3199b2fcc4ff4cab93fe32ac4fd490180f60e7c44089931201332e3408cc988661ada663c73d0d5131d62708c74995b0d0c60a4c4b85620f4a61cc02b004a32b24acc02b004e30e2442c37b05e1216e1a182bd07a5215603d885b110918b6440885512b218b245fc8bf123e312a662c36f06c12f6e015802518b61b8c4f38bdb13fd330e1c98c529983307465fc393105d32f64ff8c9f13f532ee19087fa98ff00ac01388391082283c50385e50a1e31fc2ac4cb998fa247262fc8d5127e0ba43ef855498ab246c45d802b0052009462f820b08de275c2878c54996f0fb422943ad9082281c42189f713a2272c0158025176e163c30e842b09f632d44f3850f08ce247442f89610c9e17842b089f307da18ec229808f196e277c0f683ac996f0e5440689e2996b2edc2c7861d088e32ce65489fe996300ac01380251966279c2878cb113d617942ac893f10ba246c4af84670c9e10ac30e8590996700ac0148027196227ac2f285591282251442f8863137e236c409872d13f61bb43fe833b068e277c4ed82c105d132c660b8bb6995f279c656c50f08dd32ae6428c9e97eb1d4403748c197ea27da432c865118132a63b7882a994f1dfc41548bd936622f2652c2ed1947324c40b4ca1980a2efa64fc02b00522faa64ec41d0d4d326e3a887d898cf1d546334c9396e6235a5edcc9308662f6c4c14c9996e6250264bc76f192b19e435b4c938396079437c86ef13fe279c4fd8c918866323e33c86ba991b311c4f54c8b8cf21dbc35c4c8987420c62643c1e50d95312e0158029004a2f3419a81cb0ff230fc1058c4b13cd321663488ba9907111c3644c818536023a63fc9410cae31f642f896098f71b6c3fb4c79866a1fea63bc65518eb138c4154c3f8052009437c8c3e98e70d1c3fd4c71937a235262fc02b004a317c2378c6f8a1e281a636c62f0b1931ae48d8c69937a25c2633c75700dd319637987f698c71de435f4c61883215825e3c1cb178e318244bc9b5112d317e36d86f518be27fa630c9ff0df2317e0e889d698bb07444ff4c5b8df22fe262cc82f09d620b244cc9b71131315e3968bbc98ab1bd45034c538c4220ba628c57b09d220aa627c7751055313615e83da988f00ac0138c46989711ac4eb843303ca27fa624c41f00dd311e2998554988b0cd418c4c4390c222fa620c7e111a6271c4d2475b8eb601ba61fc20b13ad30f63718c3b86a21fe261cc5e50ab130de0c98248986b22644db8890986718744154c31937a26ea617c8430fed30b62d887fa9857079418d4c1b8daa1ff246fc8df10ce306a614c3470ff1309e2dd87f6984b2e044694c2392e21ae4610c85d12f9307e30e858c983b0cbc18c4c1b9172082a60cc63b0b25305e30e882e982b0af41ee4c138ed21b2a46ec86511b930461c6806e981f26f446a82e8981b0cc418d4c0b90c62512604c8390ff5301e34c8c058aaa300e4ba899f128530064a28bff92ce236a5fec91b17f726f449f4bf986961ff25fbcb9d11b12fd62c6862f13e52fce3b7882c97e30d0c1bd8bef837a0bc25f6c4310d6d2fae33c8698916726c44594be990722f9e19d87f897cb0d7c479c86711e50eb64e889cb06760c741d483a7011d0eae4e889cb075a0eac0474be385862f86014802705d12f7e19d87fa97bb1074247484f80f6213c43e4bdb88d624864318920909f213c44c811897b30d1c5ebc8410ff12f5622386ce922b26c448a4bd3865e2f3a5e8c5af0b1d2f3e1c583dc979b0cd418d4bcb8db62f2641f87f6978f111c37086ce9193264c4644bc585860dbc1724bc385820c8c0e882e90d76234c5e0c9c712f52efe2028698977b19e434b4bbb883e157417b838917730e1c0374bb78b6216325dac925136a24225d9c6ab0d5213543a9806e97631aac35484d508412eae27e8baa975f19ec38e8712975b19ec3918710930f271c4c34bab853e023a5d4c67b0e292e9e3b58b3a974b1f9c5a04ba386121ae45d0c8e51303267c4c041d583a607545bccb7900192e7e05c8552973b21844ba4b9b83a20c225cacb9512912e6642e88d505cd2e5e42780bd109a00325cac86712792e4e35686a70dde07025c1c00d034e2e0a5c8c5bd0b1d2e3e43e8b8d80ba2e2e427887097131dac35c4b87909200325c2c00d1707017442489b510dd2e064e388de96ff25ec35b474b8e9a1d2c0374b7d872a20b25bdc4470b15128e25183f296f301ec42689b710f92dde43e807a96eb204c5b9c85f137d2dc619e811296df03ac2c74b6d83ca1b3a5b5c0d30ac92da65b48b1d0b522bda5b4c59f0b422bea5b3cac90b422b325b2cb1f0b3e2ce25b1cb6316ca2c242cf8b0c96cb16942cd8b1c96c72c5c59385971681) (q (ReplayFast.packedGroup 6 0x295c0d28a5b0e4a0e1240cc673100a1912392c0d305e90e16541893f134e26ec3f98a57034606740d28a5b1a4625c45358725070a34b453b8a6b0cf61c8c67c8b7e870b19ec5358533033216541c285510aa61a4c05c82f505ee34641b48819151d0e1633d85330b2a28544e880910bca179c547805d10de212c4248d191a3e0bc41ff8385001a298c16787e09a33042419982f71a32297a691c971150619ec5378d230e4634b66938a8e9a5729dc694c5e51025349e4028a729a4b074435d4d238b7a16cc5338cf914d5348629a853717091c9633d8725080e1a5268fc5330aaa02e417a4cf18142027c38d871d19e1347639188149a371f5436d879a9a330e1453182c90fc11fce0cc809f01361fcc53f8cfb15161b8c1aa822e9a2f19ec689c71d0d2921364db884c9a0f143c3b687a29a0b034c2ea4b8f971e01ea5bfc5cf14cd1fce541867b0fe62a1c38e876b12e206642ca86951a1a0fd43588d0514ce101453585b10b8629bc53b84330a1e1e8c4cb89c716fd3416050809f0136020403f8a170b761be4114822f09120cfc68247f3833216546838d130fe6343268ac7150e2612d424a4d138b2a027c04d822f0fde3432688c34b045d341e35880a1013e020403f8d070e36343e3cd87d49a0f25c40cc8a830cf6165434a83f51a0e299c2028a6b0b9634363f28a8a9a171de435c4d098fd62a2a683c6b10b2a028404f809b010201fc50b86f70452122411783210fd62a2c19f85bb1a0b07d400f84569a0721bc02e4d01864a297a67fc1a5177d33f630e883299f716543f24cf9880a1a5267bcc050d292e1e4258b8699eb18bc5394cf3886615ea678c7d9150d33be4e18c0b0aa52dd634a8b7512e533b6202869518061542675c0af02312e460758b90924b26d44924ce987de131c213431383220c4c17a4ce78cf219ec5a9878516b1326e2938c9a99cb0cdc671c1e5045930461c78c1099c3134426686a699bf1e340f486ca99bb0cdc18b48d5889e235266dc11d0bbd3366269842099af113466b86c90b261e343c580f1011d335e00f844d0d921b3c3c681ee99ab2ce42db8b1e99a7334c57d85b715ed334e2dd85cd163933462698426999f018403180a10eca1f62666c8051669272e1a789ca997b173c33a4cb387160bca658c4450d9132be2d9858e994b1074646c5c916d531fe223858e982b060460a4c7d857a0f52149c1e3045a0a4c3654c6f864a1faa62fc59b0fc931760d78c3f83b608aa611c1dd0635303e1e682f0923f267c48f4be38c6a2f6e22185909397060408948d58f161b22460c71b0d4d218e3b4882a8ae710742b4432b872a314a10ec3cd05e50006505821d00020cac65d802b004a16542e585d30ba216fc4f589e713ee27bc5f18c4686570c843fc4001843a282c000832101b200ac0148027004a0cac3f78843107221044fb8a0f140e218c4ef8c8913c60b0c1b782eb11aa236442e8861123625d462e89e70a1e11a4237842b0ae6163c4f748638646308c4eb432b8642210c41c884113ee283c503832b13de188460787fc86570c8406fc5bf0ff900064ed821d0642282c06c89d11396008c61f87ef0002210c4208c5f13ee281c4ef8621118231145e6886317b60f0c02681128003282c10e832113b630fc00089c918be037c195888f136a23a262fc841140e210c4fb87ef064203644e889cb00460bfc6118c5f13ce0134089811102e6034c4f585a318fd317e3708ccc98bb1bb43708cbc987f1ff42ca85d10b7e27dc4f788391082283c503862118f90876505821d187d3156433897b0d7530fe5e389ef06a600ac01287f90ff616542e985d1187e279c4fb8be3927e250c42e8861123625d45f1846e987f16542e58c8c978f16fc1d5c3530ff5087650583ab194a0d4c10e89db01b220e44208a0f140e18845e38c0f8b2a31f25e3c621005600a401288c10ffa218c4f38c0f0a1e277c2378c891236278c42e88d517892306310859d13ce1ff4431c6e119650eae505821d13b603644f785bf06a630fc46083ab13d600a40138bc7141e25642f2894518ba218c1b788db13c60ba46448c6e978f0eac4f58c5510ba246c0158025106a1ff45038bc7195d31560158029004e317a607c029004e0b046078c54875700ac0148027004a2edc2c787fd085613ec5e389e708d6246c42e88d505d20eac637c2c113bd30fe50589ef06a616fc06c87fd18de2f1c4f385a311812f1e61f81cb178e0c6c4ef4c6f941631bc652c84313ed31be4f780d9141627ac5db861d0b7e0d4c10e89db0ffa00a4013802518de0b0417488d5108221745038c231176275c4178307041531be4f780d9141627ac5db85bf0b1e13ec215802b004a00044e489df01be223c42589550b560eac46a88d910ba218448d897508d22f8e6698c6e87572f8c4f183ab063131760148027194925364d9894c917f06f4115421d843a31746588c73069a1fe406c85cb0ba617444f589e7117e27da660cb950af532d64e3894898bb08741a680d913a2272c0118843107221044fb8a0f140e188462e8c7d0ffa33044ef8cb513ae333c4f3804d022604440b980d318fe27aa63ec5cb0ba627ac4f38c470bca143c4a08c7d0c9d317610e884313ee18841a680d90b2a16744f38c5b0ffa275c66086e1187e31744ef48bf988e24fc4a1885d10c2315445f89de999f) (ReplayFast.packedGroup 6 0x34c440941f99b0207e4693805f00c6217c33185cb0c35217e42f8d7e9baf26cc4b94d7f80c6018469387631b0201fc02f80810f2e1b246eb861b0ab635fa6ebcd810ad6285c04085cd08a20fb46bfc6a71bad217e42f8d810c4235fa6ebc81914f507e636a81f914f5360653988051bae36045458a6f00be018c2d885b70c35375e6eb8a5f1b022a2c5398809101a2a0c5318b7d0eda1de45438a7f1bc3210463d4ddf908231ca6eec8430ce9376e5418dd99016298a6ebca6f1b022a2c6eb85b71ae1375e5378d811516017c031861b0b6235c26eac72d192e374e6c288129b771a046e0491d936624726c0ca6f1a4e36046dd87e49ba316bc5bd4dbb8c8a36ea6e7ca770bea29aa6e6c32f1b97034c1794dc9901a29ca6ddc5951b7936063f38dbb14be1914050809d00be018c6c0861b0b7219d26ddca5f1b762a1c02f80631ba2372c6e78a730c8a17d453b8dc90fd1372e52f8a731b960e546e64d578d021de46ab4dd19b762a1c02f80631b02373e422861a9b97372c53f4dcd901a298a6e5ca73105a1de46e048e7920e239a6e4c5950b522dec5334dc7837a08926ddccfb1b7533e633c872d19f136ee3228dbb1b7b03ac2c64dbb8c8a297c6dd8a7f0b16111c53387e50fce169c6c08a6a9b7736ec6938a8f0c8a17842c58dbd14bd37164de89bb1b8736546e0c809150536fe1a783d29b7b1dbc215809f0136275450b87e50fce0c846c08327064a29ac52b8a5b0b4e0394533843f004206bc112822f03961bc435e8a7b12fa1cb442e4dbb8c8a16326dcc57b0d6e36de4c0894e9a8f028404d8a1701021234247840f08ad1cfe050809f0ed21de43ea873f1505212e04f809d0726212c6a383da9097027c04e884a9aa716746a94db59b1e296a6d9c0a1013e1c6c39187d30f0a2a0a6d8c1df0d95333e6c08ccf14bd36be1db82f09b5b1da44164dab87260c5a6d4c6ed17b9369e05a858c97bb028404d8bdc9b4b267c4ce4da38866143c2324da18dce1f625ffc1bd0db21aaa4a2c94517fe0b9a6cfc4331929367638e8d3c979f027c04e8347179d366e37487d890ff21fc03d4d998da61a9a6cbc7690fa925964b389649b2b1c7c4094d93890e299a6c8c6a70d820fca6c7c09d01360d342e58d7c9947328c17248679292219c4dc88169b1b1c6c3544d8b813a026c2ca80d3068a04526c4c36f102d361e2cf87e49af716843f2485d90ba26ec4094d77996a257267ac1d1061919163228cf51aee361c6bd8c2d151535ee6bd8a5f19ea36043f34d8786420d4c3f38a8a9aff028404f8d7e9b0b2f044dc4d77810201f46bb4d83938e265a6c0c09d01360c841928a5b0b6635f606981149af735ec5458d7d0fc935fe43187d69afb16546a64d7b99ea020403e85b106761fec6bbc6591aed35e61d08a629aef175c3204d758ca2205c6b9cc3112bd35c604e809b01d635be1a081129adb1dac34086b69ad716a43f24d65817235926b4c0cd05ed359e0758cae9acb0fd42b24d63834a2ef267ac06300be33d42eb86129ac316fc6394d5f8e361a526aec0a10136111c37085bb0919356e2dd87fc9ab316943f24d5783a21ae26aac5a31aa7143c3274cf599ea19126a8c1d10fc21ae4610cc21134d238e4d988e292ff26cc4bf4d4f834a0b945fb8bbe9a9b027404d8d1981d633c619c8112999f027404d8321199d2f4e04f809d00fe01f45e983af07b1333e075811297a7027c04e8bd29983252c4de89a6972b14cc21984050af62e542a84645810201f42eb864492eb0da440b49719982350a430c1a517d5206640c885f8ba229da40cca8303f21a34050809f0c42346c54388191a5e1f5a40cc0a1013e018c030883510561d943b487d283f307e4541867b103229dc3108d1b150e1bcc6788a670d2e32ac69b481990be1fbc2b581f9150619ec2ca80a1013a020403e85cd0b86299c5358533080a2efc4ba8861128615442f0881890bf2a0c3f781f90cf6028404e8a8f0e461a5c4b7897112e6219c42e885f12f626644df8ccf1a322a1c53b876d1056204c30e85e10ce5333e3798ccf14cd352e2998550984b30941854d49813e026c19f8ce29a371db44154d199a322a1a678ca830142027c040807f0e3633c43f78d1a9a8f0cec52f4cf18e4633c441a8a8e9a8b0d2c3fc4d438a66154a667c06300c21a343b28a830cf6028404f8ccf0faa1b6c3b48cc914fd34de36d8d3714fd35060f586d09a7f07ac3674d3d8cf61a5a69dccf9080a301269cc96f0d2d34de2198d358ef21ada699c76d1a5934c64df885f12e61a5a697c7691a5b18844154d238a6617942a98c9910350e165b98d1c83f333ec54581f906a20d1c52b81a514b507e6541838510ba33ec545899903f21fe44218a771a3221045434d198e3a1db43d1882b0a1e188453385bb14dd07e654181990cf60e1442e897d19f62a2c68c8a57034a296c346809f013a018c03087ef07ba0f6c1c58a8f0eca07e436d8a871a3f1db4687c393105907e667d8a8b0fde0e1442e899912fa2a0c050809f010201fc0fc8d0f150d07e653f872314ae19ec3b586b903f21e9268cc09f0136089411781cb0dea1b8c5438b8914fd2dfe40d8b7396e625ca49fc50f0f4521be28787ac90970e4c1ca83d90702298a3f9c32f07b90e163f98a57070a06941a28a5a9093034c17b472588061a521c2c1990fe6))) (q (ReplayFast.packedGroup 6 0x230a447c9b5111d24e64d98938926f26f44d348f5937a23d2483c9c7126d23ee48388fa92a3259c4a844c3933e130a0c7c99f031d1f864d787e0927726b43f0493993521f8249bc9a50fc124be4d587e08d1725a434548a792da1a2a441c96b0d1514f649c853c910324ec29e4879926e14f2261c92f0985063e453818e80f7220c03d4875910201ea02ec87900b921ce439805c90b321d402e400d90b2003242bc8570019214e429800c90a321440064bbb80662eea42fc72d10bd36ee33c8dba99af006466b41d580720752704c0431c112f4e1c58bd29a8f171c6a34e778ed6332a631c68118c5390e1aa8e4298771bbc61d4e3986aa38e261cc3391bf914462d48c3881bb00dc06e42ab812e0aaa156c097055905d604a81748183009c06042a9812e0aa20d4c029035106ae01481aa81b700dc06d41d78072075a0ecc03903b110e601d8438887700ec21d440b8056102a204c02b0811012604c8510804b00940244047804a011a28ac0990a29144e04c85129ab71bb46ad4e3f84ce38fa5e7c839179d37e60508df89ae316fc6b84cb7808632da66cc03319b135263718d4899a300cc66844578086115a228c04308a11156021845488a7010c229442580661092026c03d009914c605085308a570284295452f814214ba296c0a10a59035e01780d6857f027c15f4bab80862eaa0f9c04103e507be02081ee81e700fc0794421806610820e4c031039107d602081f483e301040f844278066109a211c033084510a60198428838f00c40e341c38062070a0e2c0310389070601881c09c8300bc7204dc1898e3702674c03319d139d637787fc9ce7012c0894e718eda20b2737c517090d39b622786d09cd706043394e6982fa0f72733c4ff09e21f5a732c7d109e61f62731c809161526364cf898c9cc316543f44e5f8096045246bc9b311ad395e0dd86a8931326f44c4487d82760f5a438ce590ef601ec43e89b710e2395c395872900b9397629386729cb71d043a1806e90f721ec03d4e218866388272cc5eb06ee205a72bc81510260ddc1ba85e900b90a261458289061139561ce8e538c4e20ba728c13705cd18b6316807a90ef01744ad88769c9f1f6c34a4e4d829219ba725c71f102939263e884d10fad26764ce899f12c5386e70d87a29c8f05fc1ec484d909a00325c5c2a900ba2e2c467490d93622432722c76f1a59242e4db890a9c5706647154e438df2174c3ff4e41816604f406b4e3f8326071a71ec04b021538ee21586c89c73012c2e98112937726f44dd88149c6f174c3fe4e3583a61a1435c4e338a4619ba718c6f90b761ffa717c779105538b630e858a9c57072c1124e219c421ada714c6f50ff1389e37787f89b071cb440a497b9b0625ea712c6f90ffd388e37c87fc9c431f6c2bf4e1f908a14a43eb4e1d8f4a386e40a8e199862266270bc41b0d4d2fd61bd83d28ebf1d4c5fa475d8eba01b43af4911936a244270ac6970d3a19f42044e1383ca0c5a708c2c9072a0d82707c1eb063d383603580690ec104ce4df89610bd6205c09986509c170e74315882e9c13114427784fd0fa5381e304860b00dd38161e383b7062d380e287876b1c031c7c3d14dff8b2e352a6fec3a901ce0c625d8cbb11bf700cc3554df989a214aa6fbc6f51a89269e4d387e09beb117422d864e9be707445d1c681174537c60d886a898d731ac2354def83a2198c35b4c81808232026f6c40515f137ae01780330ac931962dd8c649bd328dc0474de785860b045634de58b62158a6f1c1a51b86358a6e9ca4f011d371633c867b169d308621987e118421ada43dc9b510f5370e5fb82e49b830fbc2554dbb8d6e32ac34a4cc18fc233042bd4da9805e00cc2b34d3780f6036c440899311292ff616182e497431544601869883f329cc40281f88cc72e841844307880a11945fe855083f30c1c2e58663150e17845398d8103f20c1c2fa8a771a6e1b9c53f80a1013e36a469787d29b531cf45418d938ef234b269bc56b1a8e299c5478a7f0142027c03f80610102018c53d867910122a0c3b2879b0e461f4c6e98d369a8f1bcc6a349738e46204a4a4c71b1025198e53981f914fe198c5478a730bc225246e2897c929307e453f8d8112e6299c219894914e525ce2f08d8103f229fc547830712e635fc53d86790e5a36a46c983f516e936d64df88129b5307e453f86790d6e25f44de89bb1b51364e050809b085610cc6c94da98bc22a3c6e18a7292e7172c183ca8f0c8a028404e805f00c629ac30d83070ba219d24a4cdbb0d6d198e3b58dc0860f36040fc8a7f0ad6028404d8a1701021784331883f150e0c1c533894914f619e43968dd5102610ac4df848713660fd44b9869492931bb4247848d0822115a183c1f914fe2a1c3b78d810a6629cc2f084330b320c1c4e389b91b850c1e4a4897b0afe1af441680d903960c1c1c9831f14bd07e6539880903f135fe2e38da89a631cb42028ced902632642a84941936625020fccd8114e6178454181f90daa1b8c36d86e114f6295c5438a670cf61c7469885f90bfe29dc535859d0a6633b2698c71d0cf62a3c2f08813137e26cc4b986950d2e10140d28db514d507e60fc87f710822a0c6c08a731afe29ac2fa8d3114ed35fe54181f91afe018c02f853f1086186a6bfcd8114e617e453b87f7106a34c66998a8690bf) (q (ReplayFast.packedGroup 6 0x179c2f18b8c9e270b0c7894f49953a2c2c7a3c3291e8b16943f44f4385d23d063ed85490d313cfe5e38b349e7b1dbc5be440b87ca102a77dc5bf1df53cee5fb82e89e7314d429b8b869daf03ac0874ecf96562adc76787a1166d3b3e54e8ed708c20b0c7698ecf0c3a2cb459a867b034a16c42c587fb08560c84797897d133234d45978dd118f62be4599871d1a0d3cce2d887f69d9f3b4c73c8ecf1e653cde53e8a41171d3cd6155820e9e672b6c2d980eb1e22163c27d8c390c813cc60d28f2f98d231c434c8d6505d13cb605c85649e2316cc6de4ed79e223b5a795c1750cad3ca60e781cd16f13c9e2d985609e4b346c59f4f238a12193a790c17307b13c7e0cc86a89e3b1aac353827303813c6e3b68b329e3333842954f1789f605943204f1581d60c62789c36b03420b92788c4610b623bee3fb86d50dce1fec5998b2f0ede2df419d8ace9da32d5c2878b0088c311847688efa9e1f39e45f38adc9df72adc77d8b63153a3b6c59a4f0d8fca2cd2785cb131a362c52784c6e70daa2c946548b209df73a9477d8f049e0f39e45f38aac9e0b0d4c3fc4f0387ea06643554f018a06119277fc1ef003e06445d84efd9dfa2c342cc8afa9dfb165c2ce8af49df71b543738b331df332a45974ed19d863b4277bc6e70daa3bd65af8ef399522d52778c4331b713bbe37386a89ddb2f7c5664eeb8dda1fda774c6d50dda2bfa773c1190182222c44d4ee5872a0c2a771c4fd08a13b861a988009dbf1b543644ed188c22cdc55b8ea51da13b762cf87e89da33b4454e4edb86521fa2768ced310561da47688d1b0ef22d745a9874f0da61a9c3e786c9083a107c76cc4ef0a5511861ab84611d863b5e55b8a9d1da62cd276ac399072e2e3a769c3290fcd3b464018b589d9f39e44158d1b159e1de4599833b165e3b3636d87f89d97172c5ef4ec981b20c62763c82b1a361de456086db15793b16426889101b53b0e2e583aa9d83222c4394ebf854605cc1ed4ebd8a1e11b2755c099012a1952230c46107263aaa6f4ca731bd124461f584df0aa6154405e845b096e244275dc2c3126d3aae752882e88c33aac5728ab7161611845964911881624244888b870d0a10ea75cc3971a6d3ade449887e9d6719fc33e8679007615446a18405017a3aca75ac17510b22292759c43b001a245a230c2c31d4a2cac51a8a71153a2cdc58d85970a66118419087f90ff6174c57c8eb31296257c2bd882f086610bc1cc8397165e21d436d88a51666143c6aa86550bce05d2759c9370cf61e864018b3088c314cc0d2859714e627d45388a3513e63ac445d894b12be15ec2be8e79105e20ac06c8acf07320e5c274833b10aa0c7449a81cb040e082c15183db07aa05cc6088655095e1e8423085129d630b0c5fd8c71126e0ba45fe867d0cfe02fc05e836b170e340c2f18eaf880e1542755cb631d562cd2756c89f02e93aae3f48a9d06522ada754c7e71d4f3a9c193832915593a9e548832515253a96595862116353a8e16483089d4313c427d848c8a0f14342838b8e9d3f11f424087d29d3b03541c482f29d372b5c3918ad29d332a7c2d48a969d2f2b2473c8ade9d2b1d7c037841f0d593a4e14c829d032d3a460f486d09d1f2b6c73c8af09d1b2d2c68e8b589d171b743644e89808600fc2c74e8789f6115a685c6811a153a1673c8e8395b2346c56b4e818ed61c4273fcdc51cfb1c8c34a4e7b8cf61a52529ca5316ae1c8c5a44dfb806237ea73cc395105d18fe018802f05e918f631f808b0c7938fe20c8486974f2e9c59e4d23813601325cac5650ac6134c30b8145022a120c0264a538e3e1cb45a34a4f941a2a2c0374a4b95522bc45618a2b1695291e5698a1b155928ee51d8ae4948715940a48560947f03bc18c4a3b902a0dbc55b4a379352167c4d84a0980362822519cd8910261cb455d4a2f95722ad42cf8ac294570dbc3968a279436324c40a4a2380d6048a50fc04300821b422bcc579061926de0c989b6943706945e24a178b3a25fc4a684330af616043ed80d90d76072c0e8831d15b128260668a0585ea0bcc13881c293b3171c4eac6e10ff9271e2e389bd8dda1ff24dbc2670381068e0d18bbc936b165c69149b38b322e52010ca09004126c64f889b0935f27b44d749ad93c226b24d5ca11135526a64fc89a8934f28344d349a5940a26924cfc9e9133d264e4ee899292db28044b6496b93fa25aa4b4c9d912d1259e4f2896692b727d44ad490593aa241201ec02d0079023e0188e3e809b00b4026402581260092023c093008d009601a8024808f00d402340198032023a00bc017011d005600a808e8043292c01049b1946600824d7ca2f004126b651180209357294c01049a9947600824d3ca4f004126965238020933f28ac0104993943e00824b6ca43004125ae51f802092d3286c0104967944e00824adca370041241650b8020810b0214010408381060082021c043004101060208020807b00f40104087810e008201fc03f00410176482805c801b241400648b7920a22da03dc95b00f5215e4ad88569257256c4954875932621d242cc99310b1214e4c9885290f326c443c485193622142476c9b111d922b64d888ac912726c4449488b9362222a436c9b110d91a2e4db868a924f26dc49348c5936e2312455c9b7115522264db888891ff26d447f48c3936a) (ReplayFast.packedGroup 6 0x250441786250c4e1874416828518a6235c1618faf06463ee47d54fbb817e0baa7dccf891f763efc536887516ee22747dc4fbf8b7e36f27ddcbc714613ebe4a08f89105e189c30e882d050a314c46b82c317fa3d9c7898fbd0336226c44e8faf119216fc11e8c1f0b1a3dbc0758a2110a13ea631286270c3a3ea47bfc5e51b1226fc46b853f06de3eec2ca8b630b4a29345448b7711323ef41918f7e9f7b0b0c7b382e7017a04627ddc5e51b1226fc46b894105860dbc4ac89d7065229345448b7711323e247dcc119017e3ede17585531f63066c3c14f898a6e02f42a949d78bca36244df894112b2270c4b288d705860dbc7a28bfd1ece3c4c1738a4d1512066c05e846092230b841cc8395072e3e244888a9f15a20cec5e38fb113ad3ed64c0892e93af2c742998ad1067629d44fb8a3905860dbc4eb8b39034a3ed42f685ef1f6e26fc46b894d12720bac33f867d017a21344488b7701b618a42be4fb7963a29d44fb8a39102a1ce43968d03167e21ec5f386db1d7e2cea7dac1a5058636244df8dd7128224e47c0867915f62cec7d9c5d30dc21ffa7d8c5950ff5353e33c8d4e9f5b1bcc3ff4c518c523142775c4e90af5275e53a89f714720dbc7758bc717ce2bec58e8f3f0dce1b5459f8b3b0866275c2f685ef1d7e21ec6818735054e387275fc629194d275e29982c31b1226fc4a0894d12fe24e46a185510af61af41f280bd0c523ca2488c397072a0e641b785e51b1226fc4e089b91386250446b894d1b4a259475f8a9312223dcc50c8a550fc63df443d88e9065924461ca8a93067628644eb8a55072e0e641618bfd1ece0b9c05e89111ee716545ef49119222067c0d384609d7f0e547d98ebe9e1316547764ebf9f620c842f28d89137e25041b789591372270c4b28f7d138236944df894d11ae25046eb8395058624440d28f8105d602f475f86210a6615f475580371d713afe5e38eed0ba62bda488cebf0c4214cc2be864f0af6241c01b89109d7f0e4c7768fad0b7e174c7b98f0915ee1b9c4148b250a1e1eac75f86569f6317946c489c312ca26fc4a688d712820e5c1ca839905860dbc5f08bfd1ece3c4c173819b017a3ec47d9c5950b2e3bb65e38eec9f633ec431085330afa3aac01b84609f632f1c7d7ca3114da11827d6cbe71f572f1c5664f899f122a7c7d4cd5915513e267c48fa79da62d027c4c397072a0e641c9881106ae17946c489c312ca3e841908329149a2a2456d8f891f463e96328882b0c9e05cc27183d707b621ec136889f0722049c0ba4fa38726188478a8b269f4317946c489c312ca26fc46b8941072e0e541cc839305860dbc5fe8f671e262f84173819b017a3d145268a8915b611847cac3391f1111862308f7d8c4a3df2230c87b1f2a2dda170c46105c220145624f9f95821dbc55e4f9d957e1db45604f9b880a11aa7ccc6dd19053e5e33c8bbe9f2b340c1fd884c9f2719fc33e884c9e9f18847b642e188c20b844028b429def1de459e4eb1967e1db459e42e19e9e3e4c17047838a6a14dc42646b38dce1b545af8bf316a90b865558eb106420c8c1948b6105c22b745468a5105862f1c35987fb17ce2ca42ca85d30c4214cc5838ef7169a069417580bf017a1e0c4a5857b0afa10bc6298eb987323ae23c1c405141e2a345288c6917f624dc7c0869d0cfe19e433e85e316aa214436d88730e622d7a170caab1d620ca45b0832315ba0c8417082df06d2283c5468a5105862f1c3fd8be7165216542e986210a662c1c77b8b4d080a155449e894317f632d44838b9d1b4a257c2bd857d18a620ac33d8679085e05641c983970f053c3e6388c53105e2ca430e85bf0b1a307c0758adc9d632aac7a28b6106a63ac40d28b4d178e2ca43108ef70ff13ac67878eb117f93c3e7a28b610d67236c60588d3196a2a3452882c3178e2ca431085970a66314c2bd832b0afa3c3c415890707320e5c1f58b4d09d21acc7c34eb195563d147588b60983f2384185882f01b2307a758c369178e2ca4310882f178e2ca429985970c420d4c5078a8d14a20e4c1ca83d507ae2b741518bdf17ce03fc77b831d169a072c75888bb040d3e4e40284609dd7174c7754f91928a350a69cc9071a713e3e0758c7e9f1b3e2c0f585930c72265263fc5bd18fd3e2e0f5844f13293e2629f8f1516c53e1e42a887f122e224c06d80bd087610142aa4f35804a3cd27c2c093012e083a7c1c1d9040d3e0620285510fb62efa1fdc53507f6154275bc30b05123adc06e4f7f9b7a2b6a7becc750c9d35c652f8d7114dd3dee22d86548f070db41b587829ef3101434e4f7796921db45a34f75978e27c27b9cbc7163d3dc62df8bde9edf14d434389389edb14cc2be4f6b8a6624e27b3c2c306da02fc1734f4f88c23d3c4028f669e4305941ec499580320054020478396ee01ec5c689950f061cbc286869d0f5a12f41518f210ca53da6173812b06c112d638984b50e293d9e5b08f659da62aaa7b1c899118a08f41b18f61814e04627afc7490d593d763af8f5b8da61aa27acced316c13d5e4048b5a9eab05d43294f53834a1a727a7c461100a3d3a787c82b1e1e1b9c36a8f5196be1dbc5aa4f4f9d862c62427c285109d118655b846116553d363c286c89e931db45be4f3f8daa1b9c59d876f167d3b3e1fa85549d63069475844619d9e11847a48f3e9e97)))) (q (q (ReplayFast.packedGroup 6 0x17a42f58edd08df0ca458b846f1ddb069417580b90ac5292e1948b17072a2b6c7e38a4b10553b762e48b0518f622245c68faf1d2f06841754c7b91422ddc0ba85058a0a1952237c329162e2a245268a0b16963f1462080b90ac22c1417583f50342080c5c6846f0a0a2dda525ca89149a282c1cb83991db91ad61ca8adb1f8e2a245268a0b072e0e644df8f348a130e5443c85090b2a1ad45ef8a5c8d6b21e428486b506de0b0c46b82e7017216541ca8357149631dc2b28bdf148e3bb420e859d1d2d31de5ef8aca94970e543108eec8d6b165447b89bf1496362446c88d30c92310c35a8ec313d51ad61ca8fd110561ad4653877517be2b6463d8ad48a131424458cec314d1142628488b089270e5c1cc82c306de1894414887f16ee21445c68f6309261ca4343871091f32b2c5878b0915ea0cec6ad450991ae0dbc16182e7072a23e44e189651fa214242f581310ca218743108fc10b963bb2284c8f9138625944dc88f311ae3c4c1618be1072e0e541cc8509116b18947be8c750bd23ad432a450986de235c5fe819b05860b9c7898be1117a21d403d887f16ee223445288b511a221b45c68f63018205d42f480a90cae24e428385090d020aac0128fc891f30dbc46b8bfd03360b0c1738f1317c20e5c1cc8d891cb220542f48fc31a062e3442c88c3114222340ba80c1000a02a443d89390c4a3f5c1b188f912ca31da7ebc70d04793f564048ad69fa7202458946b5872e0e6443a8b77113a1ad2458c8b11fa33b0c51648b1937e36242f4836f102a396476188b08d6b36242f4836f102a39641cb839905862e3443881a104ae1ce412e8363023202bc0038009120e1ad434548b193d622c45e38b089f832b2c7df8b08949726fc6c485e90bc20dbc40a8e5911ee0e5c1cc82c317c22ff478982e714963f0c0cd8d03017228b41b188c31bca08f4518870b1a5921e67c1836f058621e44df88d705ce02e450d89c312ca25341ca8fc10fce3f3e2ca8b1715b62d2c2b2841d1a462c142ce8339164e3f3607581109f9721d45bb888d1ec6030405480a712721c3c1b14fc186de0b0c17383950fd22b6c7e085eb0262194419c8fa29f831fa458b8fcb0bc217a47e04fcb872a2b6c526839707323df443a88a51f8e05d43284fc983b208327e3c61d0c423c44593487985860dbc6c48e590bc217a47c1887911ae253417380b91f8216543f38fc58ac62c5a7e0cf8305862f847898859111a0dbc17380b9171a0e5c1cc87e9162e29345bb86250ac63ebe58b80c1015202942d9857d164d3e0e3f38a889e6b20ac76ec87119d5292e47b8d890bd239641cb839905860dbc5fe8f131f86066c5c6887706c62ddc4658625047a21c4415487990f23cd45258edd14153cd676e8a4c949715ac6c485e90bc20dbc40a8e59072e0d5c458859516c6167c2ce8b0518822d2c52581a514361ce446c8b8d188621ac4678f34988310742b048b797fa3c4c0cd8b849163188447b839707320b0c7d78fa7171a3c4c12b88d306c632d408c853b015615f243cc8790fce2c9a43cc395072622c443c88a7144122c64ef88a786723c52441c4170ac121e647b8d890bd20dbc40a8e59072e0e6416188791f821924415887111060d8c12b8b8d10ee2ddc465898f0eea08f439d818d1882286a441c82b072e0e541cc82c306de3f0c46c88d31886241c45881a10e7209747e28119000e00244418ca7114e22dc7c1488380f6220c35ac6b5040d3f1644d889d116621d4653820703160762458cb8d10ee216445888cf16ee263c44e8ca70eea0464155873b000e06947c14fc385863c4c1738859014e227408c4fc1872a3f0c1cc83971f8220ac43887e919d720245ac48799b1217a41b788151cb20e5443c8ceb1f871fa456d487991ee36242f4836f102a39641cb839905861924415887110f20d8c12b887710b2232c11e853d800e002c29e4879872e0e541cc80af0232226c44e88b310f221d442c800b194e0684789825d03b22364621820699d723dc1cb839905863ebc7e08fa7171a095c67583629f4f25844508fa716ed3f0630e8f110fd62c5a7d7c961113a225c43a889f0c4a3e9e63a81750ca924460a786508fff0b8448887ff1f4e3ebc417862b178e2c727d7cfa7153e3ebc7e08321105a1ddc3c08b3f1d9a2cea7e0c82d05860dbc3bb8781050a2cfc59d835f0db623dc47d88d7138a2ff450d88150332363459c4faf9f4e2a7c5e38b1d0a6628e44fb8a751f5e0c8c568836f105a316443a807b10f622744658fbd1b1220542f685ef1a061ce459c8f3f17cd3ef616189bf1372235c49c88f306c20d7c0c6870f047a015c0d081191f7302f41754faf98b23eae161836f10ea21ec44e8fab1b1220542f685ef1a062f96789825717ca234a7d5c2c3137e26e446b88f31f7a0d827d3cfa7153d2e961948ba49e13202459e47ff85860dbc2f28d89137e26e446b88f306c20d7c416882f18a60a1430e86270c4a3ea47d585950b463c2452a8a1915362a5c43a889d0b163ef4223832115461ffc3b786f3154d3c264df836f1f5e0c8c7844faf850a235c1618bfd1e260b9c7de819b0a86227449c88c90e1e08f27d5c5e51b1226e441786250c4e20b41b782c311e60d7c1428361138625944df88d7128230c44ac8f891f56295450c887516ee227408c80bf05d6154c0c287829f57) (q (ReplayFast.packedGroup 6 0x2dda7fcc80514a13fde32b89611282238c7c48eb69feb1db46754ff39ab22a627e3caa71a363f8a7b9cd1b19d53cae4028b609e0f141c795446187263c52170c46105c22ada77dc4fb17313b1e1b8881504ae0d7a4ebc399072e2dda170c46105c23bec5598fc71572275c7b98f071d8e14227f8cc7509d211b27b9c5e10c3a188455a85b1176e379407c87fa9dcb1ce40d14cbb85923b924ebcefb15662ae476585cb155a0e5473c8b7d065618744eb8ab5186232ec7b94fc788c23f1c1704fed905e0e5c1cc88171026193c7be837109762e3a7e3cac31df62acc55c8fc71cf220bc556839306721f947f5cf15145d3f1e30e8621156a3c447544efb95723eac77d49d7902e204c1b8837313ad3eae6ac8ab89f4b13142954f739f7e16fc55682c9183d3bee77d8ac29733296c00a8019002e264a4ebcab90c4a189c52c8a1d13b62e644eb4efb9df62f1c6298ab49df71794408835707260e641ca8397155a3bec4e189650676296450e8bc7156a18842cb8fa49df70e54556833b0726179440b836907ae05cc1ca85e514b228745e38ab50c42165c299865112c225044a68d430afa15ec6968fdf09d23ae25ccc77d0a11275e5bb8b8d0e5214264048abe88c3142454e84610a120c8c19489d7159e2cd45cc882e93af1424595846106520c8c190850905c23bec4eb84610652142459a4efb872e0e641c9835710222cd44c78d891386259451a8a71159e2e647b98fa497333dc4752498f8bca2c2a230c509153a1424595850905c211847b489f3146a29c43f38b35173223744e2898f105d2e6650d8b2d18a63bec58d446188c22e644274ead9d563df43288be190f604c47564b99872a275e7658ace909f1f9c59a446185860dbc23089f3146a29c458585e51b1226e4479835f105a20bc62c82850c4e3eaa230c7ff16160b0c1b785e51b1226fc46b8be117fa3d9c78982e7033602f42f28d89138625944df8941072e0e6451a8a7108c216541d547ff96160e5c1cc89d70b4a2cd2055c15301560462284c7ff0a122a7c5868b990652213a5cccb0d0fce213e7618b408be317c442c89568a131ffc170850917322a64427882f0642188454d8c77185a2aa263bcfe11d4d213e4178f6914322954161836f0c4e189463b89bf1372235c47982e706c20d7c41680a7109d31de3108a9b0c3a0b0c1b78d890bc2192432587e9155216c46f28f330ac2162c05c83f5085611cc1738a9711b2247c2324b9998ee2e64190832306523f1c4174dd395163c4478a863b0c720e9c6e94fe9802e269a7e3cbe5184b172c3fd4be59f8e2b6a5cccc7705860dbc7b48c6f1fda20bc000cd890bc21f8c161836f0c423fa4000800514ba29b42d88de5183e02e45cc400180022f8461289de800b189c1b7881517ca36242f48f690586263c42c8005006e288444e830b0232238447a83609fd3188430e8fe91fd63fbe7888a6c9fd7188430e8f69131e3f9e7888a309ed30b0c1b78f6898df0b0c1b78feb1fda3e0c4178d891fce19245058c6f13bd3fae161836f1fd63fb64df89b911ae23cc1738361105e029c3138ee69fd73e0c417861d0c423f9c7f4cf1113dd3f9e6c48649131e1fa45264c7798ee2f1c6298b089ed339644df89b911ae23cc7b44fe5905e28b453489eb058618844c78b09186216fc60f498f8c4a189c1b78d89102a17a45f28b8d10ee2ddc4c7882d05860dbc3be82850eee0d7c39d88f711ae286a5f2c2c317c93b0676080c098ef3b4c58b45098ffe142454c8c771d862aa2791c5e91e4531de1ca8a93072631dc1908a4b94961f927f1c80915493e9e4488fa716ee253427480ad8b0215ec05680da9fc318743108f11153531de1ca8a9307260ce43f48a4b8b3e3c5454d45098ffe0b845258ec30a11223e1758fdf018114262848321072a2f1c584888f0b2a31da7e4cb731029223e3108a6913d60e547e8839707320e4c161836f10220d5c7e489bf1386235c4a6896510563e942f485eb1fba06841758fdf0182221c447887b01b613a42c04fdf814a14ec2be4fdd971a22d45bb4fc98c423f441cb839914d227ac41588711fa53b763738be694970b843ff850906520c841cb839507320e4c161836f162e282c5068a8b149a2a2456d8fc714963b744df89c11372270c6eb88d71b4a23cc4b2882b1dda17842fe86011f863f240378b2700b216745828fd910aa243c49a8fcf034a0bac09886530a263f6e3968e149f9f2c5c5a58fcf083a02e417581991ebe2d643b68b5d0dd21aaa7e4c5e106520e5456d8b17072e0e647e48fda9ddb165456d8f15164e16745828c411dda2d2a7edcfc7151229345458a0d141617f4300806f04a22e347ec8b769f9312bc02d8329162e0e5456d8fc71056235c5448a4d151628341cb839907260b0c300806f1f862c9c2ce8b051fb221d47e588a505d605d40d2865309763f227ecc82b0ef633aa7e5c8751f96223400380c09f930ca41908b4b1f9e02e417582011f92194c3d6817316ba0aec1ed4fc9951229345458a0d1416140c2838b5d0ebe1ba47e2c2bb0fb13f0e2eb8f109e6b1de45a94edd8b2a2c5c1ca8adb07260dbc6c485e11e2a2c9c2ce8b051d1b31044048e8c94970b841ab87ff0a120ca458b839515b63f1c5448a4d14160c841cb839907260b0c1b788110d6a235c48e894d1496270c4b28fa50bc2) (ReplayFast.packedGroup 6 0xbaa7aec7330f453ba67f38a2094230e541c986211dd2192c2f585e90c3a3dfc414862513ae3b545088f5c9eff3fbc52e4c6f812e1eaa508c2a70e6a23646d287a880ab015451a8f7f10561dbc3ba882f1a3639e423783eb00aa0d4c5084a3b813202543294a119476270c4b2839707320e4c5388acf142221d478a8af9114a2c6c2ce8c6e94770d5c6c48e59147617a439a89f314e23b527bfc2e108de0154776c8411665285e6c48d730c9d015623782e100aa0faa4aac80915010156420882f1cf220ac1c9835300aa00ec01b8035149228843b78a4113aa3c545148a310a1e167423685810b5732d448c40559cf20d4c417839707320e4c41588410fc6285c68d87750ede01542e58eed137e26e44e188d711e625942d58a5d1e2a29b22d5c39707320e4c29f836f13ae21ec46289551efe17ac2d58f9580ae0b0c098812905d60d8c0cd823c9eff21ec4aa853f201a3d742d5c6530ca2143c2d54f5d8bc217a42b18ee90172292c5c64eed8b961ff41b78d891cb220542f487350e5a3ba479b86d515a63c5458f4ee993be3c544f7405586a6210450b882f1a3620ac3ba876f14223bb44a688d71bae172c02a488f885602b202aca110a7e0dbc3fe8f5d13ae223c485805500b217ac72c89c312ca354c7748afd034a3f6a7aeca7d14ca1b542ce8a791d561cb44dd895e911f1ff45088397073214fc1b782c313ae21544448917111e16747748afd034a1cb417586970fb6160a447c53f1eba06944474f5d9eba20245a34f5d8ffa1b54797c809169d3bb6415876f0eea20bc1cb839906de25844df8d891cb220542f487350e5a1e7c7768f2f0b2a1ff2797ceab201a1952776ceed1e1f27ec36a89fe9ddb3cdc36a8afd14f216747ee4a11872e0e6429f836f058611642e389d913fe29f44eb887b137a242c5a281a50e5a28444df89b91bae235c4798e150d2e0bac02d80590cfe3d8a50bc82f072639e456c8a171e2a2c9250bc5cb0ffa20bc1cb8399072620ac1b782c31dda348c581859d1e1e375c46b894d142e2d4436a8b49034a0bac05c81110aca03641fa857d0fb61a62787ca85140e26fc438880916ad3bb62e58a85140e20bc1cb83990a7e0b0c22c89d5137a2d445a48ca7034a19e44eb887b121628444df8dd71272358c34c85391d731cdc2044a1186de362472c88150bd21ce468146b38b02253c48f8ebc87d70fac8018aaa87d711bc17086b310720fac58c489f86a627523ffc42b0b2e141e299857a87d721045af8a0f151a294416183eb0c3a189c31286211652227c2df8add0b160e541918b7d1e1e1ddc3b78f131ece2ddc5aa85071e9640342238ff70b462c1a345c6e119050fae4208b5f151a2944161882f1cf220ac68d839307320e5c56e87ff0ed21dd43b78b7710ea2d544528a11160e168c78a8b290a6631bc4b08941129a24e47b6857b1d720fac3454a11951e284437086c90d96110422281eb03da26ac74bc99501da0c62746c9130871374e07585bf022527562e989d49adf03ac2df8d6e98ef2ddc43a8f4b114a3d52637c50f0caa04d40ba4ba58a1e1eaa5bdc5bb16f51ace3598b3705c220e4237487989de14ba359c46f05c221e44028a0f151a2944161882f18a620b462c861d0c4e2ca42d88f1115ba0c8c60f8f0f11ea3c4c420835316be1ff43bb876d0d662ddc5a688c5034a3cbc174867f1f2608f4053836490f311bc43c82e0913f1874310889e94970b0c1b58e9690f30e5443c861d0c4220e456e889f9f7e2ca243cc84110722d7c68d8f568fff0cec41c8adc88df401443c8aa90ffe0c841918adb08de2c5c5a085e51b12270c4b289b911e626fc46b894106de0b0c44f882f105a0d841af8c590c3a189c1428f7e913f2a245268a0b16820b0c1c98399072e3e8c7ca8ead1efa0bac2a98fb113ad11be43c846f16691ad639e86a688df21e4554900505c220443ff832316822f9429f8adb06422a2452688470f3a0dbc161882f10560e4c1cc839708de36244df89b91386235c47989650d6a3bb42fe86011f86293c59382510b3a2c147e781a505d63f6443d8fcb1262016409885130ca51ad64178397073220ac5448a4d151628341618ead1efa194417589d710f606640cd81a1034a231444f8b4b02ea049c0948363047a1de47ae8b5288df21e455490050ffe0c8c5a08be5105e0e4c56d832106de0b0c2f08dd3164e11bc2ca859d160a3a344df88d71dd911be43c900515521ffc1918adb064217846e98b27168217ac2f48be5105e0e5c1cc882b0a7e2a245268a0b06de0b0c35a8fa711ae24744a68889171a06841758faf08dd1ffe5a08aa906de0b0c5d287ff162e17946c489b911e60d841af882d149620ba5d2cb41155231bc59a487990f22e9454f48798fce0ca443c8ff294970a147d448798fce0ca463b8ea7064220bc1c98a4a8fff1ffc7d0887898df14fc43c8f690a7e21e4637500f96b219ec5a541358a1e354c09a86548e43142c39087a28b07030400480a5087710ec2c14f558a0e3d52806c17510ea2292805c1ed0da1402668d87a0a00f20bc1cb839905860db47288ead05cd40168028ccd16c13af601d80351d7a28a2802cf651da6400e4028a9c9ca30b0c728500195b23c445924f87a0022d0a345cf87000e1a2a800c80516553ffe36b8c829ffb0e546de8ad09ca30db47284ffb9e96))) (q (q (ReplayFast.packedGroup 6 0x17bc39a8ed503b33efc3148b1c81770004586846f072a2b441cb839907260b8441c8b4306de2a7c53a89f714720b0c0ec80bb137e20ac3b487750ede275c43f8b3b1126138c78a8b1c89c7253458689f7147214cc49c84e31672160e0d28fb91f25138e2498edf1dfa223a05dc36f161a28e44fb8a750175124e2e989bc83b30dbc46e89c5017720ac6c488150eea17b42f787351da90016170846f000220e41ca8ad106760e5c59f8b4306de2a7c53a8a390586076430e8829092636244df89c11372375c46b897f1b4a23cc2e58ffd0ffa2c747d1862913ae02ec2718b39034a1cb400244e3918a27dc51c82c3138e1b5457d8b3b08661adc35e86830d0a1a040fd884d047a0bac053836281773e8c1cc836f14ea27dc51c82c314560b9c5e28b390336271c36a8afb1676138c21986b70d7a02ec3418f2889c70e5c1cc89d71daa1c847b14493905218741b782c30bc2172c7fe85631d4a02e420588151c3a26fc46b82e704020baa205c71f1e11076623782e1000220e41ca8ad106762cfc0ec8b4287d72cf44048b2a83b30dbc54f82c31056172c3fe8f3f167206943968815137e375c46b8005800a3d4a000c46f05c20fac00081d9153217946c489bf138625344b2840b072a2a4c4208aa7092618743108fbf1535124e4158d550ed21dbc54b8aa30d161b8454d87ff0d910766000846f05c20764205c3e510822a9a1f2ca9d105a1db47f142338e3e3f8a0ecc46f00020b841ca8a9310823f8402acfc7153900061f5846f05c2000402a836f058620bc30e86270c4a188411985e51b1226fc61888e3105a0f941428a6d03b216fc1918c1e87cb00dc01c8a3106223efc5104285858626e4479835f050a0d844df88d71f4201ec43a8b77119622747de85370f0604640cd8fba846720bc310861d1f820c8c7b48fe483431aa435686ed084102ae6498d8880ab0e5442080550c3a18841a980ab1f8207640d08a211f7e28c20ecca5d1f7e29b20d0c3950c3a188420582c306de36244df88d71f4226e447989c1131a36944a088290c4a0e5c1cc89d710fe22640d081d9017a02fc08c836309261cd415382330f521e0c428864d12720f942a84493858636244dc88f306de0e6405f862513ae226405e811906c60e5c43a88a5137e235c7d089c312ca27044c684931e0e06342a1893888172b647df8b2483b33e841758201033606943c185530b2a19342d187ab17290686161836f1f422f141738f131ece066c05e8492815717947e0405b99260b9a02ac35311f2015441589c312ca284402a89c312ca27ac4dc882b11e626fc4a688d7117a0e5c1ca839906de0b0c055805700b60684525840b1d5a138c05e85970b46160c4eb885510fe403444c893510da22cc3298119004a144c1b1876f054e08cc0ec82088b071dd43bf8ad916062c947c78b5089c70e5c1ca839907262b2c58a87750ede275c42a900d1112245c3298f150182143c584853b0b05102e1cb839507320e4c2f28acb162a1dd43b789d710aa222448b8f1501822c2429d85830b3a3f7a055c055138625944f589b910560b0c1b789bf11ae3e84479891d1282375c0558a3b09c6016405f82eb0406066c0d288a10816275c7be85951869102e4a0890b0f0624e420585569143168c7f885530f06275a271c82b05860dbc46b8fa1072e0e646b288b50b2a31dc0d282eb017a150c49c8f931142275c0ba84e30ca522d645a900d0ca131de61a8c77172935962d18f231fb928ee41582c31f420e5c1ca839907262b2c58a8d1b0eea275c43a88c51216229478a8b091eaa354c02c8f9515ea194c2e9879f137a2c3c0d28e14815717ac05548f980aa270c4b289eb137220ac4df88d711e6286c5e28f13033623e4508ca2d149217943b78d551482275451449eb94d2179451d48f986de0b0c46b82e710563e841cb839911f2165480380ab1d5923e61b782c311ae0b9c1ca8a1113d617ac05f8131162a23e4287865293d720ac161836f11ae3e841cb839901563ab44f580bd0b4630d44eb8f631ede213261ac775172b2d244de8b0293d70e5c1cc89ea94230dbc16188d705ce3e8450880bf200e2c3c4de8efc942320ac1cb839901563ab42cb89eb962a1dd47e540ab8bd2179476a8775162901561b78d891cb220542f485e513d629a45168b150e6a313c76a40059aca0baa000c46f07d60dbc40882c305c2015430e80011d4a29cc2d883530ffa3c445ca8acf01720e5419182e718e2307a000c6210c4e21041b782c314220014774832300023da44df89b911ae238c47982e706160d8405380dd186a02aa774c6210c4a189c30e836f05860d4c7bf8ee91e1e36244df89b911ae23cc1b0835f105a1ddc3b6807b10ea232c44e8faf0232015c095823d03360baa7d7c007014e292c11e4f0f8c42172c30e8ee91efe189431385e10bd217ac324856301723c3c4164fa784021eaa787c36f05861ddc3b78b770ffa3c3c40a89bf1386235c4b28fa114963f72787c7350e5a3c3c5c640058c42172c30e82c3140e2a1459290011e220c8c0028c31183d284631085cb0c3a0e54414835320023ba45088d89137e27046eb8da51f4e1c7c7d48fd501d62eda7d4c80916453e9e31085cb0c3a1e8c2878fa71e222b244ec8d5b15aa358c5694fa795ee27644de8b211ac62c7a7d1c2a70e6a1e927d0c0270052) (ReplayFast.packedGroup 6 0xb9c6008552a0330d14442501789ce40560ae8b76a027079419f822a9dbb210476e4c498ac615940a58c4897733a745dc50118de23d56025848a97131a045c446a18d421a8c26c4a4f88320faa026ca4f00aa0b847aa804d06ae204442283950726400c5068a8b15b6173c0c083391a460f6c13682b50722052c0a3810b01ce038c59a90070a4218c47355007802e006401f404d80aa0b841ab8a4f10223d544228645072a0e4c769804d15b540160c08114a0031e143654f5580aa0b844228395072640043f38f5515b54006190818107ad3fd601780330ad133364048dc10bbd293e1ca805505c233345278add0ba220fc5ef4fef87ea1582527c5d1149d3fae1748bf717d5293e1ca8805149d3f9e20f8d9893eb17e453989f51c0d01360c0833907b609b41c8814b028e19dc08a852900993f1e29386769f1f0f247c74fb7830219da7d3cc9315193e3e43187d49ee70aec3ea43e58c0a17d459b405585c23f1c0c68aa700aa0f9276bc18504a608f202ac39515260154119c5d1033501561ca8a931552015411985cf1dad08ce414861d072a2a4c1b78dbd15362a741198f6398be2a62119c181154e17d433785030466386a789cf8f138108ce1198aa6830f061c0d54ed79a462a5c79f8d7b153506361708fc103192e5e421866c949f066c56749c590863b0a47bcfa916351ffe47b90008d0f210c76546538c8e17c2142c8431fa1066e4218bde831b3f1c1b782e11ee63f9c7698a0b149a2a240c6819b0b7217145938b170c5618a432982851059194e6c48a4b0bde17b45c68f6916ed066e2ca8a89149a282c41485cf0b7217145828b27162e18a47f789bf138225046d28fa30ca6352c3ff8d42831b06347f38ed3166a3fd4416418d9fce3b4c0cd8687137e235c7f38ed30d0e26e447989c11b4a26fc0c0839515b620a45448a4d141618741b782c3166a36f459386291dae27142998907031a1e8c39987351daa3e9c1b6418d8a66293454489d7166a25041cb839914160b0c32385030cde17ec2fb8a4f04a23c4c25b818d0aae3dbc3448b969e270e5c1cc887b1262275c1618ed5009202fc2cc8fb6831b22641618059096e155c05e8f63023206341b149c5962e17d44e24ed78bc2271633785031389380639687a2938b20247008b588d0f0dbc7f5419b9fce3b4c1b7819b11ba27147f5419b9da60dbc5e2819b200a26e447982c305ce02e4789839515b60e5c1cc8a89149a282c59a8fd5162e3d9c05e81811dae2c9c314853313ae241c7b1868710994016789839515b62a245268a0b0c3a0dbc6c488151ca21ccc76a86291b7a2c9a801c5951db540061af870b10593ff60c08ed69fef348c79f4f739ee63f9a7f5c8150e3e3faa7f7cd89149617bc2f68ed49ee73fbc1948b3506523dca7f9c7e714993fc647d89c49fdf346c3f38feb96b2202459a4fe79da62d727f2ce7915b13b5e19c8ed69fc715547f0cc0b12753f7e0c086709fb713b42964fd990862f1a7ebc47307da108a7eac5f50ac53f3e4028ace9f9719c433b84f10a593f1e80282e11f8317441d5c843075536760d28d9c9f7b30042aa4fbb8ba22f7a7dcc8430daa3ec62e887f69f5f20ac68d876f169d3e861ac882c9f2b2e744974f8f9b4a1e8a7bfc1a5041531be04c8c6e9ed30e5c61a475b8eb21d6a7acc4051a2d3d560c08f0986720f5a322cf09013a028432286769e7f06042dc8d189e5326643d14f0f900a2cb2784c09d014219d2783c80513e93bee4028b1a9dd300ec01b857e9d5b201451a4c93900a29c2434c87b10d2009213dc5c11925083e012820f041609ec1554e978d0224da666cf591da633321b6c2c306da3eea70ac4070e5e3d4a6e9cb5f1acb20145994c9d8b7236f2649c605188122862e085ab8bea3102170c2e10b5621044504c778d6e1f6c2bd4c1f8db61ff2450c5ab000a2ae456088a1156e307c416876d0a1130d63bb882c983f188455a861d072a3efc5564b95949628cc68185e90e66204a519c5eb06e6205a450c8a1105d2846560876d13b72afc4048ab6914320ac0028395155a0e4c5488ab9114216ac5608a1113b62ad419d8f1493b71dd42878a59143a276c2ce8a331382270c6d28965026a3c8c76a8735054e1eb2519c59d072e0e6450e8a590eea21fc449887b0ede2af43b4839513b6292c5ca894d015a10ac76f8a330bd217ac76a4b9592c204cc7918d0294970dc451dc73510292846558882f07260e54556833b1056296c4ee87690ede2af437086cb0d9207ac0f68441088a3a5c02049eb9ae6204a2d5c00515862ae43f38d590fca0c8475385ab156523e61b88814916b1ba464e48a58daa1aa2450c0050b07160c562488f8d0a073435c488987de131c21145ab945e3fac78880eb07520e9c77d8cae8b07201455b44e39ba60f0c78a446f8b561192205c41d07d716bc2b0400585c211bc4208001167e0014416876d07d507660c68fd68177102c40a400585c211bc0008839167e2d0c54f839515a20cec0028b0d0176187441484e3137e27046d281d91112235c2c18b1c911316fc7fe4583947227dc53a8b0d0ca6275c4a0836f058614cc49c85831672124c7d18b0d0a6629d451c89d713ee0b0c57d8efd1f6e15443ffc0bf08023b52329c5ed0bde3e8c76a41d98c3a0762271c61d072a2b441b78a7513ee28e46c488150bda)) (q (ReplayFast.packedGroup 6 0x15c62f28d4a80030004008800f00260c843f28a0d0c7e264c01989fd00460e844f2857113560dbc68e89a51012256a2b8c011001e004c190863f132620e43fc9013014a0012000c011001e004c19087e5141a18fc4c9803313fa412c4b481a5014a27e400089670ae202944fc8bfb18d200cc4fe8fad0bca3e044f4504b80461f945068321006627f40098011001e384c809896d209600840c189ab210f20e43fc504b8642412a809c03313fa004c0078011005a25b433c8c690dea1be401089e919f21014018c9ab0d2a1c7440189a4805b008c01680310dc6404a83ac5330afd05460a78151105d41a619c906181d632226fdc0eb0b7231b2033c29b03e100ce008800f002641845069069132600cc01890751bf61bbc4b4818d12ce019c3565075a0c241d450650858afe27c2033c06500ce202c4038762a1070ce40c083d2a0c3004c008800f13a7274c4b487e706420ca483049d393a61f92840c5e1102541fe0bd866e93a7008c19b85951f9a16540098011001e274c51b507d86620bd283dc28710590b2e1658537126d41e61a482f4a0ef195c2708512a0eb00cc01886e70d5541ce2f28d88a0e316cc2b25063a05e26aa828c8ad035540f627386b692af18a4217857a8be721644ab85f2a077058407950398dc61ff281ad051105d3fd62d88dea814b17440524fad86a6004c008800f0ba602947838021206a060c81e4f0790823eb275bc05b102936a637a904a9a9f07bc3684c7d8ef621ea51dcc75009127861ce830b02b620ba011c02300260044007880d12b527761ba8a3a93a70d3c83849cd9b5227e2488c6eb0d5d15c640389aa8a9b20ec63e41538b2a37aa011c011001e004c0118f07135502961a99070804727944f08911004627740529069141902964f090630fcd00be2f6881280470e5416489d3139a004c0088023001e0dbc81c802f134e1fa405282e711a6235c5c088f3137e20b473c8c5906160a241b08ec71b1220540ad887b098204bc68140a586de0e5416489d3139a15346c48b7d137e26e447188f3061639e462c8361014a054c2b88eb68a9b16540098011001e17842a68ff5135d00be2e8884320720b4416480130022003c81d835112d2063481c82c9185e0dbc019802f002600440078d4ea0770dbc019802f0026004400788012076353e6a78565135d40ee16880130022003c81d8020a0e300bc0169004a07300bc0168321064a28347bac5d1200924464f289e1072a004c008800f13f241c44c9800518a626c44888a0d06a23dd42df88410ffa39d481c80209223418c4885071805e00c4837c34505e941b617a83b105ed41ae1f08494a0cf239c1864911802600440079067135e39846f548fd8c4624421bcc85911fa0de2834c02f0062417a833d0631e89419619387e6a0c70c8419290618c7e277282fc34705e941763d187e508be1ada82dc76b0d023542729c3991ca5416625b84b91a95313e3148c4ea0af078c82ac2b10541414e0f083a7063936a60098011001e17842f28da9135d414662c862ca09f30c44098bfb126e1a3c2a8504d83020f6a825c02d00620af411750498b6e41064218c729c2b06944e989cd004638548208bbea08f19f433f8b869fd706947f54fbd834a10145df82e90fb63ef2430c0130022003c36d86f512da21844b44945928a1562822c5bf20870d543fd4dc39b863d4a70ec76f1c393f36017802d1f99410633e867f170940fe33987ef0cdd353e3738d4f13f940ee81d8054a07b1b84500503b8dde40e637189fd030625b281bc53319e635dc6aa5035806600b40338879891621e42474d4f8026004400786db0dea1bcc4b689691a9e27a2819c40707fe2e12818c907137136e63408db8a05f20144ad502d8b5a158a815c1a71a7940a63a4874700dd409e1a68dcaa04b01ac0348764a04715fc6db86ba886b10d421b8b78a043239c3f0501f937e205280bc3ed08ad37560de86a8970731a44cc49ef9bae235c34b897b8fba0b92204c4b10811245e7ca8694921729dc00b80151351192e33f82c512710f7e0cf8b82860720b40e58daa85b30dd439c8814850b19fc162893683071cb433c876f105a20ac0ae897b03061adc6dd8dd512fa25fc01584bd18d230c44cd8bbd102a31bc3d187a50272097c43b805d1a0631d432588d1126a21ec15480491472080420287e7050a29320c1c76f105a25ec1c9882b0cf21cb401d89ef09ce245c4cd89991bae25fc6188bbd0d2a327c6458813102a0f7c0e584bd0272097c80b8183122610e42b7857505b1060e25e81cb03060e4c485884d081214dc2a582d98fca24e4544830305b2297452c901d866a0c5a80bc03b202d245e3b7882b09ce27bc01d882d12f6057433c872d18de1e8c43d88551262245c80e8695173a270440984b90c96012280ec4e707be12dc21c8621009127be3b7882b086610ac3b786790e5a18744f78c6f14da266c6eb869519f2117453487e51512406e2d8858a93df1874219876f0e5a40743d1901b0a06143c22f8c9f13ee27bc5ce89c10fca204c50585e10b6e2e5a80ec03b0ede19e4396899b1332375c6188bbd0d2a327c4098815105a097c201813912f6405e5c69016a03700ec3b786790e5a1e8c3d2850b08b61a545ce89c1105a204c40a897b202e04e412d8b8c92f71dbc396828704fa322c4bd87a49803) (ReplayFast.packedGroup 6 0x1f45e78b99013e02741a983dd07020154531473fa1b22a3c41c884b0e7e20b286cc73f03062a1c4208353013e027468783da8e7f19e42d58a770142027c3b4876f0e7e2a1c54788410faa1f5c38d86f32136299a60fc5cb183d191631085330bca19142bd50d786660bc2282c6250a0943566e48a62a1a719e435c50d194de188441850cf8ad635c2866cd8f14d536ce3968a870db636ca7a7c5971e9d432e391867b1a3a1a5c1b4819905e143260c881c2a18f1cc4681473f8ede2a1c41a873ea18b42a454150c3845e08b40c881c6a1830fc422950bf83f2027c04d807f00c2018c74a85b11bca108c00f83ed0b1e03e406987fd038e1b8c0fa8224a17b1be4853c3550ff934362e28d7c8b57429c2d585d11a19217641781590af9191642e894a8b5701fc03e80810c8a210c2d58a8aa14f01fc03e80810b2a19144218a8b14e6429a85dc5ef102d42e62f684010aa116ae2d58d81214d42de04e809b00be045408980b101ad42d636a87f8a167036462250b18eee42be1cd882c9dd70cdc70944eb89d63baa628ccb518a142b63c0882ca14f429c6f450ab8ec601fc03e8081215320246f444e189c213ac3d14b6d8db22db2853c0a1013a19bc31785ab14dd4296062810a9b9f0c7c10d831894e729cc6c0859f0b36373a851c7230d2d256e04f809d013601fc190810b01c6297c0fa8327064a295c4ad8a5a96eb1cb45ba4ef18b423bc2676c71f19d942862998ef0a13f380c2f289991862365284ec50f080a1e8c5c18694a137179484cc40516e9425e1918de2a12b0b247da4d7985820b0c6bc8a5e97bb1b5c5ee509388a21b22848c3f50d4d422e08a8113016203ca460c3f51182204a814cd6b14ed16ae2d5908b14fd16ae3f2859b0b3e16845358a7714ce40a453d85ab14e541ee83d86bca11f20146f4508d81a6158a845c56b013e027404d807f00fa02043f387e50642166c2d08a6b14ce045408980d3018e2e64079832914ae1b946725085891a405c2475063951e060c54350298fca167c53b8645108a2a1c0c1883d151d2fd604f809d17e930de1d0832f00d2405409e814106ce0f4c405828d186e0bc280ac32f05e5401e15e87d09feb1c7438845798fbe15e27decac71aae2bb27d6c31b00ce0c6261ac2f505e2051c61a4f8d85ea0bc435486ab028e135461ac27500dd09f613e8c3497f31b8c5fc4f8b9026205c39983731a0531de5e08cb518ed3e0614f83af01161e5a74ac5b10ac13a263c8818315a9396e26b814b00dd04ee2ef880d02be04ec0914e159bae235c4bd86989c0f14a42e0866c9bd71b7c6e3c1e30d951c9639b872491ff0dbc1ba839f11fe340a6d4ca5f002e005400c89ac99f320ec15e87d898cf14a44228676932300ac014869c8e7701744c8873a9773120466c400180022ee2624c001200d1d6e000875a982300048144bb3800231225c9c0011f1526560008994970b00047c64a2b80023a52042c0010109020e0008082807f000401f40878002021a020c0010081287e0008e88808700040214a0d8002287a3afc0010ebd28060008e0693fb000472d49f98002319a4f8c001182127b60008bb293d300045c9406f800201ba3a5c0010e95279609f812293a7099c123485f8002217a4e6c14107b1264e40383ae92d30c943f3495b8686371a430c4e12029217e3b4876f143e25b23f6c2f305ee0d2c0e143df8c42193a0d1c40707fe0f7a0cecbbd034606745c247cb866e0e847094153833e0b141744023866e0c72009c5cd1e0d00460788318801f1bd4400400180260044007800113a6269a000c1530002256c01180130022003c2cb89b1068227c20a9c001002600440078153135d02ae0558bc48003008c19c80008f631ec4339463f8dbe321a052c405180a2732019c76f0f5500b60c18020800300cc4fe80a5005a00040098011001e3eb43f489a6814b004c008800f135600b43f68a0d1072174c3fd4065851e0f6a018c3d707a61f2c423402d80260044007802d0fda269a016c06513d200040098011001e029401689e5135d00b64fc803313fa004400780130c7e264c202802d12d2217c0188977181627b42a84031806627f420280130022003c43089cd1ea6008405f80bd0e623852016c03313fa10144fc8011001e004c0168da912da008433c850f006200cc4fe84050022003c0098977124211942198f8093db1794831403199f200c24e6c1a51f7a1f745df406593d21fb45068bd700c9217e008800f002614cc7c04065801e004400990871356008c31f8993006627f4845896900020084515896719120e840328deb14020c5c0f682bf211a210c4f680d90e5a06943fe89cd10be204c3ed89bf0d9225342158587210927b63b4803313fa004400780130c7e264c8458969034a008c18c908d1072210c4d589f90e5a143c69687a31362266c7fa8dd71ef227b2846c80101fe0f6a845c0130022003c0168da912da00846f5cdeb0ff142260e5831720970e4c809c77910593f3629087ce9f0327c44d847ed8fda00060098011001e00044d789e50fca269a6f5c03313fa004c008800f1072060c4d549e58b9637aa000c001137e25344f249f193e2008a000c001129627963f28a0d0642008c0098011001e27941c980a513f2314c4d889f18b7e3f324f2c32100460c6406c80eb13e23d3c4adc0a513f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c123c30f00c2018c2758d270ec5053e2df83ac826b2a1c2d58d3314ed0246405824680bf2074545805f14de1cfc53d86d514fe1b9c54386ef14ae10cc2d58a770a1e167450a809113a218843b78c7712ba265c48c81350caa1eac3d18465054a0a9c25f8b8d18f6053c41844eb8e7e29ec38d874509d520762d58a7700be29bc2ce87e480bf1cfc53d805f150e1b9c37586d31516295c187881d06420ca41938a5b14be03ac4f486ad03223eb24f4c0eb06660c6a40ec05f150e1cfc53d86e7151616ac53b85a9103922de1c98c16903b1cfc53d8a870dce3422187c73f14f61c6c3a784ea80bf15ac6c0873f14f6207454586d51d2a017c4cd830f219e29fc17d85ab14ee143c39f8a7b116e1c6c0988a8f0e8a2a0c3b587a2916f1cfc53d806113d2006c1a9884a861f29fc18790ce8ee71dcc7fd430f869a1dbc4168b7d116d017e2d58a770ad6360440e8a8b1d2a29ac2d1873f14f61b5453f86ef14ae027404d894112fe017c1878321219e07445e785bf151e04542f2876f01721ae43ed8552861f2074545873f14f61bbc36a856b1b023a5402f88e31ae21cfc53d86ef14ae1b5453f81d1013a026c1a685bf02260364186830f059222de1c98bf514c5017e4718a7f14ae15ac22c809d013601fc03e805f01022e6445b8d710582074418680d90b7e043406b858f003a114a45bc3231ae120762d5902889d704c4547427f8e3e43120fcc01d024504c66958a6f02622a2c2d58a7703f229ac2cb87e4826322dc39f8a7b02623adc543413184fe04c4533427f916e0d1c39f849314f504c62d58a7703f229ac2f28db50b5629dc28788b717ba295c6958a6f068e07e453585970a66179450a809113a225044a68553217202e41798369103a27044e18da512ca21bc3d18d530cae0a9c13f84eb0c4604c45c74d2b916e027404d8d5d15160d1c69585bf022942de2df858a9d6f1b9c5ec4d2b83f229ac2d58a770e7e29ec6ae8a8b116e0d1c6ad8a670b461794408807f00fa0184040806301723adc69589bf128215646f483f510121aac35686e70ec53ade2d58a770e7e29ec6ae8a8b116e0d1c6ad8a67013e027403f807d01020bbc1ee88411a562a1c4e0850f1b4a1e8c3b690c49abb07e453585ab1ab229da45bc8b703f229ac2d58a770bca204c4e18965137e25046ae832103f229ac2d58a770bca42dc2e985bf0b2a299c5378dff0c4237d43224d5d83f229ac2d58a771ab22a2a695c1f914d616ac69548b7a1aa3adc545808100fe01f45cc81f914d616ac53b85e5013a026c1b782c3103626fc4a088d711c60b9c05c8d5d116e14cc53785bf022a0d540024d5d8b5629dc04e809b0b2a168c2cb810d022a299c5378d7101b20d546ae830d14ae074453f48b785860dbc17380bd178a06647b385ab14ee179439f8a7b142a02444e8855107ea1aac37686ef14ce295c85c83f7116d3ade0fc8a6b0b563d1453b4dc986de3ada425c05f01ae027404d807d216e433408541f983f22a2c425873f14f634463778c6497bb1cfc53d86ef013e026c688495b8c4a329a0fcc84b069e1cfc53d8bdd109637240d8890503f2031c4ad809d0136398408a4dc9810201fc03e8dc917322f74425809f013643440638905069e08940ee896914bd4346425834f013a026c67d81149b93212c39f8a7b037a3526069907897bb1cfc53d841717ba15ac6c08f2697bb16ac53b8d8714dd07e6425873f14f61b646e48a6317ba2a2c6a48a5f03f239e2688c1bd1a2134061b7881497bb2f74533884b0e7e29ec36c85ab14ee027c04d807f00fa02042d487e9064208bc11681bd03ca34045cc5067837a3b861a182f098cb172c8534bdd8e7e29ec2e48bdc83f307e42d58a770c3a18845378de50b621ff407c8bb6909731945458a571da6212c52d4c6598ca295a6c7c2c120ce2612632c73f14f6172c6328a870dce33d64208ee098cb020403f807d1b1e2e642e5873f14f635fc53385ab14ee027404d850f06a6044c06c87fd0daa29fc3b787a31a5a266c5378d7111c631941918cf4a13719e484d50cd8b7e03ca85fc323034a3d4c5fb8bfca15317242b1506381a6159a539c5ab14ee16542d28a73211a29aa727c1dd062d376600d80d69b670d242e480d31cbd362e39688129af30b041864d47880a17945ba4ccf8f0220b414390d298cb35e416088a714bd1cfe39f8a8b17a716ac53b87e51ab21f9c2ca859f14d6333c537484b9b161f9240fc3451b952066403881f17a51cfe425873f14d616ac53b8c6510323b0c41c88411a8e2a3c5438db31c9e34b43b68a83010201fc03e8b990b560d4c3fe86e3000a3762727c08100fe01f45cc868d03f2027404d8a6f1bca3a5405c83f51a3235c485f82c114ae06947a983231e75351e39f90cc91bf237c18648198e7e29ac2d88a6f00fe01f404090a91031319653f873f14d63b0c41c884120c5212e39f8a6b03f2171c7278a7f18ca2a1c0c1876f151e20e44258d471e66379474a87fb01f211cc5e84d478b56434453b4c65908231946a34e4f8e7e29ac5f0c35313b11cfe2d58a77142a024439f8a7f21b22a3c6d985e5102626fc4e18dd7128225947278a671aba29bc310859718a634b46a186511efa23f41458be09c9f16ac53b85a3080a393c2a850d98e7e29fc41c90d90db63c1286cc73f14fe20e461e808100fe) (q (ReplayFast.packedGroup 6 0x43de37c85c7067e1ff287ac331186943ce0ee804097ef2fdc50d50f183da0c5a877c1b10d5543b60d782f09dc71b2c77186cea1d7091400b50e983d6077438147c98f9219c21bec37f06fa01ba873c3a1062d396e19082f51d4d017e02f8e5a986b017c61a4f8d80be3e32000c05f0001312602f8c488eb7017c3ad4c1180be30425d9c05f17652e4e02f8b92970b017c5c24a2b80be28aa00bc05f002d005602f80148033017c00c475f80be1d7a4fec05f13f9335e02f8cd693f3017c4fc49f180be27c25ddc05f177527b602f89ec9757017c5d5406f80be01ba3a5c05f0e950de61318378a1cb1b743c584450d99438e02f8063002a006400b80430d99438602f86010bfa01ba86fc2f5035e00fa86ec1431b95436e19990cca14719ec85150d984e2071a86ac33d1e293fa602f80191fd1434627d84ff1a81375602f81bd1baa1aac26a8c34a19f19c433a84cf0a59433602f80011b95431613a827305f1430606790ab868a0bca852c5e512e542662de858a8f631ebc3d8486180be0c6c36788610d95424614e81eea0b3007400d842700da071a829c05f0c06181c037502b8b3a33ca814c05f002e005400c8966a02f25843108d2d0bca395475f87810c9e04cc40b881316ee41641318b8ca01b017c20e8c410d4e1aac52184d704e601ba73fc35120722af40078ac10ff639d441c8e7e801f0d44420800e9b6f36dc2c044a989ea0fc42544bd58dca2f527fdc0ef063d3fd60d88e9294bf059c52f4fe78ce21f0c3374fa58da61b2a79bc779157d207637b881c9d6716545618ab5145e16840c08ab10096422a73fcabb03062b125e7c16f179d39f642290069bd7060433a4ddb8dee1f626dac2bb07b9280602f87d10f9e0aec2938a0113e2209a6d0c71b1b03140c3e74d7f86aa397a6b8c4ed1f490c461ca82c90621357629985991a61353607080829a6b0b845574d2b83062b02693c05f0cbe05fc4fe87d49a13078466e4cb183be08aa640c5b70b1531ee2028dba98ef07b436546458b2e19125fac4fb00f92f762198bd38ef236ea5e7c63117312a3e0f68a8b86760c5a543c67b1cf92a0e1a98f0694ff101453dc4331b7529de55782c9155929ce2998a6fa062204a535cae9034a2a52523ca471525299e034861a94c72bbc3968ae894bf02d40914a5b80be00546244a578cf21a524c7c98f165528ce267861a942b13b4262852e93a703a42c649d19f6a35b24d5c1e1062d11be2cb853308661014287846f19e5265602f8017003200544d5490588ae23fe245848d099a109a430c16b1755212e025822e903b012c1164795853a018a3c9c0f10b19018e02f80628e7f14cc759404d85a201320c6c1f70319001616880048e4f1c1c73f46158e4e40aa308c793011a1e522d5c61100d61852275c37711fd01360fb804c897f19e484c41a38052068a21ac03b0869015616880548813169c3f243e1812a4032187c9ff1e6d09fe33d8ff4848f1d447f341d98d0234d20e0c78d1bd5064e04c8860826b0cdc829413187c21022050c25703b1027e27a90c0813b064c4e9409b891613bc247409180be005c00a801912d90206658807f80be005400c8017141901f602f8c8080c7005c4ca40618682124a02fcbd315160d4c048873f14f6017c5338bd315161bb403e8061210e2a3a030c0630e7e29ec02f8a671afe1bb403081310e361aa40e0801b109501f65e98a8b0e7e29ec02f8a6714ae020403f807d00c62e643768edd17ce2a1c41c818d048e2a3a048c73f14f6017c5338bd315160d4424940638e7e29ec04d81b70122018a04dc09b00be299c39f8a7b120a104404e80918e7e29ec02f8a670dae29fc3748a87013e295c09a8a6f012232a204ec73f14f613ac353409b897e2a2c050809f14ae0c9c52f8321013a026c07190a480c70284190873f14f6018403182f10d520e2c18790aa813f0284190805f14ce1cfc53d809f013606f4378822e826b12fc54580a100be299c1938a5f0b7a3532050c27f0e7e29ec02f8a670b5629dc40e8d7f179e1bb41a38a6b151e356c53781350a6624f465a89d10af602842158d2f0d91028639f8a7b00be299c40e83471ab62f3c54786ed02621c6c35380a10136020480b85d30919274639f8a7b00be299c40e83471ab60244537481d951609fc3f54819872a3a8a275c06100c60c3c27588190ec5091e1238dda8f3317946ff413582621c6c02f8a670e7e29ec3538135083a29aa25fc73f14f6017c533834d092509fe02f8a670e7e29ec2d58a7714e62a2c6bf8a6b0b2e29bc1a68d5a826b1cfc53d85ab14ee04c42f2871b212237fa048c5ab0c4229da02fc05f08b21cfc53d806100c612fc048842104fe0c3c275869f0ec62a0c41c8f33026a29ba13fc4bf0e7e29ec050809f04fe1b9c42087d884ff01fc03e8081103a2a1a123c71f0261024612384bf00fe01f40408091108220e413f8a868123007c39f8a7b097e017c03f80610102274450a80910f321b543fc86a9068e30f40e0409187de007c03f806101221c6250ac5ab14ee12fc4e88a870a1e1cfc53d805f082e29ac2d183ed07ea01fc04087971dbe29fc50a846508662f1c5374a15950616ac53b8a87123a266c6938e03151d274639f8a7b0142027c6d0499794663b5240ecd2704ff2a3c13f8130897f16ac53b8d6b1515017e39f8a7b00be) (ReplayFast.packedGroup 6 0x6c8e08422a38f294c8e38b4ca3f32ba45a48ad31e922d1a868c80d21a1471e5ad871d16bd434625391c70d4643444048dc0a3ef0b847548af0a3eb20bc416919d0ede467a8e3c01f084e33a48de91c6a3e721143ea50d1a1a246f60b781690bbd434600b807d052e065a253c80d094e46f4240848308e6107420c8809011602341d7839321a1449e09e8562a1f300147698a94a1a30234045801b0ac604f486891e1224e18c487c91c8a24f158c8f0880521f2449c379868723e347948f3c2e115d22bac0c18aeea24f479c37e50f983ba0cdc89381ad21f1479e37b91c9108a381a8f0d1d901aa06cc03750d19a82434427c85de827b04f409151bd8116203404683af094e0e4c8de86a3083e47648e191e10c7218c440491e723d31b9c37791f0a3cf47a437591c8a3c32024045808d075e470c00d91e123ce47a4377868723e30b845718aeb23df2b9c7228aeea3db2af455a91eb9572391456051e98e0643a48ef8337063603dc0808562a3cf0e4c37591c90a422114339813b077e13e43ea51e585c22bca8f1cb69160a2c9c2ce8b40a3c3022c0468f11075d477e38190e9066e449e0cb9127044947261708aeb20262bb28e1c08d0116006c40481eb032e434412580690246177c27a84f91a8146f6045880d003e006c1c9842300d6131c09191bc998b0b0c66250bf86de42fa27bcabd156a2afc73b8ab0894f2034046808b003e0e4c1fa91c30d46472424d84f5094e13b427b81a10842120436b86f10dd20ebc8ec858b100a47765d391db8cda0f0c33751d58222044c0a080d6a3a71a0435c51cd962a14cc59251c9a3862034046808b075e47348e486e7116e474a8e5cb131c5e2c428e4c80d2386022c04683af239a1a8c1c983f52392475431c86311012472c378841b23b220145d3cba705c2475a8ecd0fd21ad475e571853315c1472e00f842121d2472a8ead1cd23a7022c00f801b1012177c308812300d61084239847f0a01474600f801b0bbe048c0358421239f1204239858aa39b1a8c046801f10121b5c0f584212397065c036824aa39320348e1801f0dd2108404591c7803647028e2cb5b1c5e2d528c5d18b161d470e406808b19d2006c00f8427238301ac09191bf872646f660b85dea377375c4bf91b7237337148da51b7968e2c7c5a28afd086607628dac6990e4e2afc0d28aa487730ef41dc87d4a3672d648098b52a36346b441651af905a1f9479acf3516b146b65a38779168946ae3f28b52a3531f945a550ed869643b28cdd19b16bd469e7d78bd394a62d445ab8b49164a46545e951a58ef220c28d1cb290c422d0a8d0d19f030646368c68b1ea33f2cec3108b20a33b2c943108b3ea3372ca45a18e4516a946665928db996a22d5c8ca87791b71465e5a88e2f16ad46565a88433160537166e28b470d022d12676cced16b92e9e5d3918396be2ca45ad8d3316852e9e5b19183232a20b46298ba699db2d6458b8ced168146563f28b5ca3272c9c3108b40a3231f947388b58a31f060c59d518d8c422ce28c5c5e5167146265af8d1b16b5461e5ae8f45167d461658f8b251a2e2c8a8c1cb1d16122c945918ced8bca33b28c0cac915b22b5c56a8e0315a145fe2668420805b00b44b5517d82ce02d4079517990122d6c5af876d22f145ee296866f095604ea8bcc80d15e620b45be83931dd62b728bbc4330a661194490893aa2eb01ac03683909bd721146f55173837a0d0c17c51718e3e1dac34086b70e2626244be4fc7908a3f1a8b7c4cd09a619da4e8c68113a145b6158916b874e0f6a8b4c2bd0dbe08b28b3cd4b16354596206848922c713141f9510380de43f48814cb1835e32c28b0c4cd0a59457e26990fc997b14a465e515d8d921b4436c81eea2b71b640d88bb0a2b316cc846515783720be28aac0e914b5454e565915181a641c28a7c6d90d9545366748488a2971b5c8065149802a07b47fd5147862a1b428a2c36f1a023fc41b051438b7216328a0c0eb06720c7289fc36f1c9544f62b380fb0ac144ee1588224a273039c18e5137889a010a89ac7950d9d44ce368878b0f1a005a891c44f07520e9c8915131889a1b42897c337185544b60f283370dbe44ae4308eeaa2530a443ea4d3f83d634fc36884ff2252383c0b68a5b22423a4c0db8704a25313fc0b7829f002d449e15b824aa24b0ea403e832f074e296c18d5123802e4472890c78b0f1a296a88fc8ad10e54476226844f002a010a88dc019002a005c4d84b9383da2e4c2c95119866226aa88bc06f083e158288ac6cb03da0202889c26b057d44462778450a21f171482985628d430bd41798a050d4243f2886cd23022530d60df8c350d59442e1a78181021d44262998cc0a20f0a3c15f4c7d8efa31f2882c33919113bc63bc86811de1440e06782f2a203173c88050198fce1f9462f8d59064216542d38b1f16722bf480c8aa1064e2b4c880c9e901d63c5461c8be300f94066190804b139606040748e5f019e406415882b714b601bc22186350a3a121c269866ea033012c4e580e50302397c06791011e7e2b4c06c8225039640641e9837b06222ba2880c1b9035e01bc4b58523087e103424350198096272c0748f3f00fa0a6c221851d075e123410b9018a1ff1f9c62f8d59064a2c7c59c8dfb15a543f61c4838700dd43ee0e581d113d22b4a87cc0d100dd))) (q (ReplayFast.packedGroup 6 0x355c55550b7902e17945898e4b162932de91c83af011a32dc6e085df027a41b485b905ba0b6483c55a505b9bce015457691d7158e2bac54a905b15dd483e5608aaf155a2afc5598a91241e2af28a2c2c32289477675492589de32c5c5ac925116c117762538451077e22dc2ee4ba785e243f420a8ba701092f3e2998ef0974f031483645dda4720ebc0468dc105220a6c14f86a30726177c08b813d20da17748ee8ba702071a8c5e786f1196e164c2c58103020208925e7c70308e62f3a8eec6eb1f7b3aa48d94da795d63ef454a4bcf8b1616e48e445dd822e1b4c36c92650da2496c89b85951b4d0efe1d3923908a21a8c25383bf0dce1b5437786ed03e249ac8ee85dd24622f3c8f4523186762f3417882f5076e03ec5ef45dd874e18bc31c8995224a17728eec6d50dde1b9c308833b0dda1a8c2ef813d05ea477411991e8a3bb177c92f92310b6e3eb452f858700d614c42804bcf8c622f3c02a9028a24f1e5c03f43bf916e0e9c91c84510d460e4c92e83bf24ca49b48ee85df022e2e9e5d386f12366449c8d9926923b71ecc57a85a116112e9e1c983f50e062e9c240847f23b547761c983f51b8213b493584810de24772936d2650dd21bac8e488451cd6133429080190841499636986d70db249ac2ef811724b6495493392530b42166c57a525ba4d249521dfc4a7074e496c1df91cf24c949ae26383ef084149966fd9264a4d31f9493352318b1a48c42c5526795e22d645ae8ac305861c7c8a2526581d616342ca9263a4c648445b052638fca46ac58b8b59160a2d7484f8b40877f11443519239094e49741d383930dd21bac92f91c90a42211433983bf02fe0eec8f98fad09f2498652f85dea4bf296c65b8592a4bb476419784c705ea04f42ef525ba47244748f2525995e201545614a23967e2cec59e8ad114462a7a92bd0fd05ed495657980551589494e5718055156949465828b4116a6427c5ae524f95da1c7c5775239811637048de51e581d6164a897c5b7199b47942eec5dd00aa2b845768adf15d62bbc84f8ae68bbb2b0455e8ab115722afc84f8ab288a320342ee8ccd094e48e422888b7225d29ae5358aaea25f44bc926c5c5248b33349168dc109da476a897c3a7199a0e4c897924523e9491e6eb897f0d2a46da922d233090216c437d512f874e33341c99247225e1b8444485cb245944be925924d0bbe48b4240870503ca44bc52d80b5010e0fb4922524d9b820fbc44480870dca492450482e0a4972bb45718ae71a662bba924c321065e0b8490e522da45a177a923c3a7199a0e4c9198dd1223a16c438281e5248b36b43684f379e6e2af2921cb4b16b22d845828b2716a62f763918bdca4730e4c60b85dd247221146668e071112177c09e85c51fa949061978a04a473333491c845188a20eba91cc5dd094e0e4c60b9238a47f21045ef523b8c72006400a8a1ea47348e44208ecaa47333341c99239236648ec91eccfb0ac548ee09e85df1b820fbc4448087019a483291ccccd1e221b7436f91e31112177c09e92378672281491ac2e10fca2bc2919c58d0b16296c918c0ef0892010a917c473245148b609e856288a322dc22852278dba48b2666c08b199911462ee808d01120a7c14d8dc10bbe489c228522da4521b42228cdc10bbe04f42b185cb09021bec36883ed0b661142915c34305e60bd41b4819914a648544df8dd70d3a46a2914c3ed08a1489e2ee8089027a158c240859505220a6c14f808d0726489c2e191f3099a108c1f686d1235d489e2ca8393237e1f541dc87ef076e0bcc91192258dbe46ba911c2e115e2488654a8ed3155d487e5ad877916a948763f38af0a37f11fc266852a8bbb20342ee41c5838a09da6a7c6e31a9d2e5e00a80209713168c58e4a2383a22e223d9cc5f0b4e2bda2eec805172e48148688ce9094e0fd48df81690bba481c2408483144614043d986f30dc218423d9c5dd0b1605a41d7813d0f66184436186e5243a0c6c05a813b23fd48761909219065e33b47a2c2e115c23d145734a238032005451184268f670ebc1c986dd0dee019c90e85010f6619b4906832f0d41487652d879b07720c6a8dfcce9237d483636e920ca43720ec3ea5219877a486209ec0b30279483e164853320b533b65b18b1716c22c9c2998ceca3ff02d409e8114972f0a6c14f808921a20e4c40286d123fe483c5cb5219877619da5cbcc17240a434467485df240e12042c5882f23622e5c90bd183233a060c8cf4d13969a2d6c6898b5ea42b294c40a520fa3fe0a7c148920510821f528ffd0d105360a7c368920523fe1bec240920ea427060c5ae520f8726305c1c991b30b161f948ed8b62a3ff434414d829f0da20a440449205072647fc8f98c17241d484658c8d591685483e67485df240e483637b91c8a4172c6462f8b28a4132c042d38b12a40f1094214801d144547fe45b91fea40b11fc2668428a3ff47fc868829b053e1b440448ce90bbe480c37b8343084a0bcc00e813ca4070e4c8d98291053e4344380848108fe162c8f9920196c61f928ffc291053e43f41db84cd0fa947f609d866ea3f7406458751c198be2c4a868c47307da1092253c80d094e333400b829700fa43443518196a24f2c1c6bd8b28999b05bc0b48ccca1a3202486880892382120400d84a71b8222dc89385dea383129c6e08089003e) (q (ReplayFast.packedGroup 6 0x497e56983251575496e37586f7084549465ac8b5d164e34cc5a0524f9646188459e524d8c72296a922cb59160a2d4c5ae8b2716c2365491dcd851ced48360b58a5aa3cb2b5c38f8ad882072024081517398be494a5dcc55b177144be6968ae2838b2bc46c48ac28207040c2eb81c4a0db17ec0374f8195ee2c745918b21213e2c9265bcf81249e204a2eecb190a662ca227bc62f0777269c30d41c5838a1a8c08184d30bc20e4c1fa83bb07da104420b880520da32dc36a86ef246244bc92a912909ee494c2cc8adf00aa2ac227bd2531a9624f44a08bc1137e13dc7c085dd15d944be897858a996f1a8c2698393246232dc38191730b16164c8f2816b24320ebc03e8101069e0a441124f819b122b046ca8abe996f1b648e4859302d632dc7c0921900fa1b4265bd1c9072637ec65b51c9a4b24834929805515664724558506d8776040c40281c5082e10441f686a309a60e4c37586d30dce41b48b992398b72162a90dcb17164e2c142cc921aa46343f4912c34505e1486e58b8af116b22c9c5a98ac30a66352c34082c31fc145ce8b991b2a41b2b8456f87e50b322b8a8e4c5990fc945ce3f292090f66404c588506d8c3647244d3c149134d0eee0e28103077645cc8364d138dde1b541708aed15e62b9c5758aef15be344c6ca506d8bea156c20e839320da483490c84530b1647d290cc08b243548366de91f4a0db17d42af86a307261b648368cb6a2e7040c1dd855f038a17d435183930dd61b4c83691c89c332d645b08b41160a2d4c5ae87ff1a27386470144f789ee2b02678d0fd22e50eee0e286a3020633645dc848308e611fc36b86f10dd220142698cf11a26052430d858b0776416c1ded0fd05e10eee1dd83bd0ce9344e2c5906d20b533c62698d130292186c8ec80d7016206046785147832e0212689c611074e0ea4689512995c201545594d138bb241b4280902900aa2e624d3c14b05ed25b619982f4838b20240e24531934e28dc3f243c38b16120426984290ab6162a0e2c1030bae07121e0d0fd05f10ee614f9128838b040c4b685ff0abe17d426985e107260fd41dc81c50df21b842988347076343f417941c587720f0c08184d31fae25b42ad858b0bfe43842af85f50bc20e4c1fa8423003e0ec4689824f0dc607147c08d4e838b2f7c92083c1076e07121d8c24f0dea0aec42087fb18e60ec40e2453185c22bb45748af30e462f3a1dcc3c30206134c7eb896d0ab6162c870855f0bea0e4c298840f077247d492586e505c243f48a383af1f0205ac0b4906d016e1b440d98040a28f492417943b992da14c423f810309a63f5c2ad858b0bea0f0c2af83930dba1bdc8d990f9235e43f48a383af01161e6c1dc82f2a28f134c1c99146a35f28bc91a5147a41a43f480a45318206134c7eb896d0ab6162c2fa83c30abe0e4c444842323c6007c8a391bf0a62022c1d79225246d451e1c991e3105e451c8c8919ca28f0e4c6d691af0a0201fc36f91470da10f0e08184d31fae25b42ad858b0bfe43842fa85e107260fd4046829f053646fc1e1840f0da246bc68988411ee546be1c991e3235d0f0e081896d0bea02348df84d31fae156c2c590e10bfe17841fa842309060f0c37986e1072647d21e1c29b053e02241d3921916ca3dcc1dc83c32115486e04683aea4331b446e24b65a38e480c3f28b650d2a2e744e0881324272d0c2cf8b28a4072d2c5b08b7516b925b6402896ca36320e45e34fbd8576486a6eec97718161f9458b8d4b164d25b61c98c1712d9344e8c191c7179d25b61fa810309a633a4868920519a210a424084830bc2162c4b68d130de61b843088fbd0a02460c00c81631bb9344e2c585e11bca007c1c98d13238e2f3c372882d0ed214043688019228f0ea40f74d13872636b4280801902c605ac1dc811292db040c269842921a20fd42f0829f05361b446e2896d0de61be47de8d1312de2f041d3920e9f7b471c1c98bcf9b8a2f3a4b6c10309a610a424090d10b1625b46f2cb191652317c5b0496d82060a7c868829b0da237141fa85e1072625b48e38bcf902626fc6eb8695236125b608184d3053e434414d86d108521bdc90141039012040a253cb4b16c2484c5a94103901a040a228c9a5202625b21dfc9af136226944cf8bcf12d9040e402923908a21a8c25383bf082e107420f81030dce1b547de83af011a02146e0852d08a635a48a38de50c86170c42192190ff537966f285b10162163a8a3c6d5245a406c89fc5c323d13ef636a83a7174e1a1c8f485b1247648ca081c393182e040a3ffcaf116b22d845ae913f1585040e22886a3077e107c253841724721ffc7de83af010a35a420e808d0a5a3704148829705360e4c91685df0b2a045c08f925b00de1b6413b810324d20ed41db867323353ef61c98c1707263ef4788924d23e93ef6351841f174e0e9c20b923907261b648938087196e49142ca855d24b6045c2ef80b709f213d48a34cb785c22bb47388aee8fff11441df86a307261bac36987ff182e32da6b4d0fd1ad132de91c83af011a37041c9922d0aba41b47de47ff8726305c3ff4ba7865e000417847ff88a21b4c37583bf24721a8c1c9925d249a47222eed01315d60b0c1b787ff1a010efe22886a3094e0efc2ee86e70daa1bbc3768cb7174e3334317905a974f48e41d78347174d483e5ad8add16aa) (ReplayFast.packedGroup 6 0x1334879859522f246463f28af116ba2b6c1ca9190a2f33bac37d50f38df6222493e861d0c6618c43179127245e31260f1824190c61b4210dcc0f0436120423986e50832158c879858b17a218ec31c929f016231240ed80d100de06b41208196a1e747d49258395049a2b548a4905595a6060c56c424d9b9e337405890f28437303c21186fb043618741268595078b3bac941424d8c3a1bec126924b1dd63a12126c61d108e18ec31c912704463a3c3f38321211a45d415883d4844703ac6e7421b884601ac1fa86fb1112211c607821b0bbe297c90e85950aba088c3f283c4844701ac52f806d0df6164c36286c1089e45e4915917504464aa400d8121002a093482a52a9824644dc044824b032d088e110822307a948762ef8563245a1634059808b011248bc041879703be1b42607c4250dca1204213806b21a233a41fa8c0f235e120490292a6a3fb14cc48b4c0f981e46be30e918f9f5e465a8c3c3211f5e461a8c4c61d1e16462493b8d591a832ce48c78b3e981f162c2ef91f519da492c52f83951b9e1b0e5658d5915a114c65b181c98fca33b207cd0f902060724382847f08e6120437e853124e23f5436186d11a8249f430e9295063e03e418b46c38dfa1c14956861d0c6618c489381ed252914c629881c90e0a11cc24086fd254a473c2c7863b0c7218742eb8a5b0ac64a7c4318e908a631c140e4841908fe120437e853124e23f5406a80cd00de303c3618d4124fa18c43cb8299010a06cc0cb4d4189f23702607c47f08e6120450691fd0366176c8d7866f079e303a298c1c90e0a120429885d7211914c60e4870508e6120437e83f5239e42342f0855f21c2480c29886c31a824aac5024d418366065c13482f68a63480c29892ab141114c690185311a8206cc72d87e69a83350450643c5a3263a3a0e4c42700da33441e28769243a072495492a518664aba954c6fd0e0a11cc24091cf0b1e18ec31c91271d264a8e072803ea43b0f143b4842719a230cc0358ce90e0a177c954801b01664a8a1e2ccd10e0a11cc37e86d1078a487495786330c6201fc0f691dca55f1c14956c47f09024a9e0c0866ea43b109c03686fd0e0a11cc36890c900d6120490e801b254a163c07792590fce4a7c72d52a585c2492a90eca0d01ae07ac92c82e11cb648721e2c42700da1bf438284730da243246748cd108fe120495283c5018a47f65068e9123fa18cc3188016878b0bd417b83c7078a19da952c7050dfa4a9406284730da2109c0358ce919a2120c24083f5141a07ac74892a7255205b40b2863b022633b4955c3210fcd4aa667484830902177c09d8a5f068a044a953c13d002e177c31c861d1d0a492a952c6fd0e0a11cc36892a3032241ba951c345140943e640490f8a5430dbc1b1529f8b1e02c450f529d81c600fa94dc13d05ed29de6f38a76a5332d8c94041e786320c5c01f81e714b543e640290f8a2670e5456550f9a26643e424092988af32f045c085790d754a6693892978302319a8fbca5b063143e687c91330c5e18cc9388103084a47dc94b86df1d6520c68a488309d6749dc3f387e5064216545b38325211a3aca94bc61d252b3a3c946c5c50fce423475351f78c5e18c431991f70e02373c6848a5aa51307b418f51f7a3ee489e00a8c4900c60c7a8fbc78d03da489a899d0f90c3a040c1fa85d722661204241847308fe1b7437b928924ee47dc3f287e7211a2d8c19092110b1e3e3c07a803106d24a34574929395a646b45be528da51a25bc5ce8bc1138220bc6d38d1d072a2b5a946d2750e4e0c9c5524f8f8fce0c8430e811505e60f347c752898bae18745c89285211a2d8c3f2928796b238bc5a951338bae0fd4211842522661b7c921863908a64a1c93b87e50fce16541908563211a163c07a917500614a1e86a9243a3c61f949215133884a175c30e8701226649fc8468595250720bc3f28af1072a2b6a93fd23505c22bc492dcadf0b522b9a8a4caf3072a2b72543d275072a2a1a899c425226616542ae9235066625b418b8191140944ce2eb92870c7218ec8a48a1f03d6383c2c49132a0770454504903b022143e687c84d3177233449388fd724b6162c94291e1a1fa207a87cc10321f2211493f91af890211fc33650f9a506478494484810dba1bdc8e7927721f242348d75289a3c24a0c44484230bbe01ac52f92890dbe49dc67d928ca5232bcc5aa8b5b15ba4a3e3bc8b7ca51b49dc2ef806b14be1634945d1e30fc94a264448d23251216542ae9235068a282409d810a950f2a1c5745275a4ea2b4a944c58d250f478c8469234950f2a1c576527595ae3a6c73d51e1a50649d410d84810dee10642b191e1250b46bc17090f915e1478660e91e1019a00fa941c427084a33a403586dd0dee473c2ef8a5f16c648d460e92818fca49da93fc8890846109426685c524fb177c337815f245949ee2d68c6c8437222421185df00d6133452f831f0632086c3808e0f0d8a1b0c0f680410a02048400a52798bbe297c6e7527795e22b6c1ca91b2a4eb473c211806b1112134c2ef8a5f1b9e2224211870100d6134c2ef8a5f0b261b1418f5273834a2b12938c5f519a1040e4068102a4df49bc3b7876d169d49be5a8877916ad49b63188500a49b406c926858ea4d31b9c3798422852f0a5c1488276a4072d2c5ac867b2405499656485a915a1)))) (q (q (ReplayFast.packedGroup 6 0x368e5708c5f15c507ce8b9912882432d545948b5f1686368c58340ef9ec62a6a011c80501f2202401186e90da61bac077812124ee07cc8ac8ea883e749ec9469276824303bc07c80230dd61b4c374812110121a8c0f9927724d6108403590790c3a177c09e8a5f0b1a396c7305079a49638bc552906515ad07ce07c80230dd203bc36986eb10124134945880901f2008c36986eb01de07cc826caf116b22aa45a98b1715b62c9c1648d570d0214cc7da41f3901203e401186e90da610842668121108a39ac30e863103e5161e190904c81df03e401186d30dd61ba40908809020603bc83c858723560b845768aeb0ef220ac30e8f10a357202407c80230dd21b4c37580ef020604848ac9079a0f21874317912722f70b845768e2f15d5449e1998f14a0f31084035926b23a2177c52f8593063e114c04681f081df03e401186eb0dd22024351810301de107c83c91e323b248d283cc6d30dd634fc5dd88450fca165419c81810cee41be3e683da9fb717140c08d698c3a19c269fc5c5211903be07c80230da61ba440480ef23c630cc657c7e5232530ce8f191ab0fca2d645828b17164e1de434090a08ae32d6c5918b3d0ae22c4a077c0f900461ba421084cd24d61b4c375812110121a8c08180ef108a39ac30e863103e62eee57883bf955246cc0268ac283e707cc15a824d90c647ca0f9c017002a0efa077c96d027a177c318832f23ee0ad48f987951d2602c418e40238242202407c8103004603bc0f9824d083e161c423915923ba1b6470c87e70fca0c842ca856301a201bc15b83db01ea32bc2c684fb08a5161e31785ad245a370427a858a849b07cc07786a324d61084035824d0db2161c778926f18662eea676cb5f16aa45245f94bbb8bbe297c67d858c8b0f18bc2ef8117027a297c2c690790b2a1f945788b6115b60e54933424da3ba088c935824c879f1c7c3d241f381de161c0f986d924ee1f942ca91e3044648b46e084ed254d07ce077925101de1a8c8ee8223083e35a45dd90fd245a07cc8bd84ed0cde0f3c178458781de0fd421084cd0b0e1b6467692770fca16540c082230cdd161e077926b0d464724958861d049b177c09e906e8447187495841f38cda3f6c91641018c5e473a077c1010dae1bc420e841b0d4648c482d40238242202407c81030046040407782230e0503be351810303e603bc01f91c31b82449c749807f0b12161c91691d083e74a245c2831e82031b5c8d791ce8047202407c86a3020607cc69f86d924f20cdc962824d0ac6171442380ff01c604048b691df00454b160818dcf1a7d49e6935842100d649bc415923d8c3a49e269fc80901f2040c351812103e634fc20f8ba724b21c0c96292db238602c491e52e395de015456052e195da015455f52db8e06449c0f692d586720c5a962c339063148be05a803ea10717142b149a19242268269fc703210647241978c1d24ba0bd432184fb1a7e02c2841c42100d649ac381908314be177c30e8631245e449c0f68240a10701b49448c1d057e45d484141f381f21a8c20e86f1083647640afd12922e64962090c80901f21a8c0458dc119b6057c37486d30dd6114c60c8121187207cc93d5281a33e492a0f9c633108a05ec0f9424b95da2b9c5758d9315c507ce2e286708243022c6e08cdb08a63064044842100da092c61c81f3032e020c09085df0c6649ee8f192809e8f2bcc57385e515c11b1642292d282bf20240458dc119b603e4081815f083e107429686c50db2114c6e78c1924ee33ec962928a99b705b47a346c59012022c6e0810301f2057c20e841f0d461c0c96d863b0bbe336c090816700de020c2c9927b0d8a211c96a8269032d4b6e20e92db24a3478c3f29250a5bf2b443108acca5b7022c20e841f0a5a1714962415f811637041fa8c3902be1b6437884530842133496f92db19db49bc67691f5257a0e5489752dfa58a4b762ca9280a5b718ec2c98f4782ce177a0afcc39011637040448f47084201b426682bf25b6211c0af816525b9057e423808900da0afc2ef815f25bb0f641ed834522e94b6e962859523214b4e31992d30bbd3d1e61c808b1b820224351848108fe1b5c20d81f3258a211c7a392d525b3187496bd29f10554b562ef8cdb0242057c037808307b209940cb512fa25e2b9a968c05525a14b4e0af8672a5a32df455652cf80de4b36068910e804700fc0208022a59743a402052c986620bc2963c26d07213d1e20e86f1083643f489482e124b22a545738f47155d4b16319907ea5870d7c0aa811884bb1eac12e87a2a5830d8c1b0828304794afe57192b31b114af65648d7b159921f609f887c843308641e952bb8866349295ccac919e62b5295bc48108fe19ba4e6c14713994ad67558a74a5672c742f28b089d230d3c1ea40f9900a03e2506c2c915b501fe03f8e91141902c6058803ea56320bc741839515da346c57752af9a2e2cf207cc80901f14ab62f28b3aa5532ba45be8ad2a53f492c3b78ad91cf22bba925caeb1cf22b52915c1ad044900b600a89950122005c016522783b6065a87cc1ad032d43ce1a781109c5b04840414c0f8e5a34025b2cd09244d086e5b98d0081f343e408183f501f2086c2f084d3177249c47eb84230dca37149378b651c5a20aa10dcc0f043643cc37291af255948760dc82f0a2f318bc2c550f38846) (q (ReplayFast.packedGroup 6 0x15761998316890748c4946424d962e14cc5934031901a3bc4126855d07ea20245dd86dd0dee488c207840d08fe120c24083ed020643f45fb863b0b1e00c45c892230c3a3a3c07a8f8e97ef371494c8a09033247622aec24d1de220344048bbb0206202430e83ed003e2fdc214806d18661b7c0e1855d0c7218ec00c878d0da207b474787e70fca49a474c89b5864e2b2a2aed1e324fe4a0c2ae801f246e435c05c83690fca2d845ac8b1716822c9c39189b49867202430e8701186646a431d80191a123a3c805c7e51d6749a457a85a916192fde2098bf70dbe478493f4bf787ea202430e83ed0e022fdc31c863b0032342474787e70fca16542b1858f211a03d4953836924ba0c9456b8e2f15a92fde1fa9242849b09342409296849b3bc43188633003220344048bbb0c3a040c15a8bf7240a09325fbc6310c660064317880907da3acc36f8bf69d671c046848eb29777187408186a30822105c20a86d30dd62eec943907923b245ea5ddc1810c6618bc30e92ad21fa2eec41587e524121de42294bf78c3a18c400c878d20164a52018c61d255a00c45fb86f7068a488a5fbc03106424a9c36f92ab15e22d845ac8b4b15523a3c391832f1cf62fdc56152ad908a18c41ec82b500314a9e38082bd07a60c8419b87e71d1d4a369718d1b25c14a2638e927b8cf61db484e52799566069454c527396b2346c5ae5271962a317c59247b38f661f925eecb1916122bd45ee8b10a4d31f946ac85a715f5499e2998cf2a4c31c8c84d525d95762b141c28abea4a313c427f87d4a3bf2c7c5a48e45167147465a791a71645472e31c86310a61470e5c08d78a3572d645b08385169546a630e86390c6230ca8d3cb571c8a2cf28d0d273155546664228e6aa30313dc58a517393121c4a89fd2b915993bc6406810485ef0dec40f410985ee04241784ddd8bca2c4a1c2c3850e4d28262ae8b630d321f946ee8b1716c217945a0455d96c646a2229caff0b422c82111d2011de1068695e8ada820b201404f802302060fd40d0810508a61b8436d86e31112108c035806d09a6088c2e58563101215741a980c72302471c17092b1227e2bca2aec33b06320c5c0f580b084471b84444842300d6134c03686db0dc642342ae87ef0fea0bd450490c9203a202411185df0276048c1ed8089057d44fe30e919d0bbe48b409d811701120afc1e98369102a26fc4dc8dd711e649d4543882d1c221db45764453804606842298a2390823b0a229c1050046068404f810307ea288c444842300d6134c89f917508a616c4404914688a71bfc1a885631012451c8b9863b0c7200b422982b10b1e03d41e95147a3362f4c8d091a6a27f108c26985cb2119288e082809f00461be48f881a10832008c37c809f068e43f45048a230abe438417c81b31f6f0214043808300593a160c18ae89447120484681a0820b008c0d0809f24e2170c08286e10db6222421184cd101249f430e86872561109602a8aba820b008c0d085c31faa027c938842524d220fc2668677020a1fea212c0230342170c04f84250dfe210c8214425804606842e1809f24e211fc51141a1813e008c21286f30df21b840d091f10046027c2128481240a3344511c8431f6d0686011809f084a1b8437c86f3084e334408181a107ea12bc036913f1012471c6e2929124de451c90a88131e8e462c09c83710d2a25bc5e08b7d1d0a20b451189df14ba28843128ed4a28f26fc6eb897f24ea2df46d3513f99d2311480e8cdb219249741e0c61d051b20248c741a18046027c21284812081027e40280230d46068420f809f0abe0a341e04d1396be3cf456e45db8ede1af21e0c5f50dce178437688091a250a361a383c0813f068401186ed0daa1b9c14688090bb6158c89f809f01a246bc8b9513f8daa27148f445db8daa16c489f409f813e176c80d4efd868e0ef2748c52d011613c4916428d80461a8c0d0908d0aba1fd417a41a180461bb437786d50dce1a8c08181a119b249ac035806d10120a348ba8efd199a3a4436a86ef0dce416a77ec6ef0daa1b9c19d8317220e0f544218f1523d13a462db862f22e50a36036806b0dda49ac66c86ef0daa1b9c351834705e20bd47488efd0fde031408383db057e0a3414791469dfb3bf48c0c22322e749842c64efd9a463bf2748c3471e2a30e492e8e911db618748cd91cb0a663e0277ec34718e60f348458cdb02253b6e2e890409d230d1c17a8c45187203ec92e90410c3a2e247d7919897133bf457b8b891611396e07e8b1097734acc59444f796be179459f40fda55a2d5207cc34d05e1008e402802309a603e435180fd0dae1b6466c855f0bea396c07c80fd00461b5c66c85f50abe1b6426986a309ed03f601184d301f21a8c07e86e90dd633642af85f51772396e578925705c12ee62fa84f7a4ae0b8454a8aaf24b63b6a07ec02309a603e407e84f719b2157c2fa870319e2202470c44f796a62d743b78af10d461bc492c91d916fa2b6a07ec0231772178407c86a3020613dc66c870321c217d4423928b056e3a441b480fd168635ac58340fd8e060adc40b89bf1382238c6d287e50fce0c841ed8e5b24b64b642c680d901fa08940e583111012460272dd141147e4b2a27bcbb909a61a8c239841d0de2396c27b858b0c3a18bc1708aeb1ec732a457744f789ee473a72dd23103e5) (ReplayFast.packedGroup 6 0xfbc01180ef0062134c2f0810307ea202412787030c220a64298924524de17ec6d1806f056e06041a783db0cce14045be81a11a1334241ddcc3923ed0a662c585950b72498a127c8090046203404f84110d4603bc01881030dd60fd42f08db71a46007c00e84d3077617ec037824f21fa035c90d87e50b2a1f9c1909004849f0aec42283d904ee19a412782991ee536de1f6858b0b720eee26983bb24fd353e54d8b2116462b340e891d29a0b2c342878af4989331245914cdd8cd20f62624d1c116b12d968e986bd08662c022adc52124d9008e01180310bea17fc07784d307ea156c5b28fd7203620244068105081e451a2adca23004700c42ad80ef09a6008c5b28fd70b1530ce58085a916792eee021803f0b21008e01885f50bfe0fd45b28809101a008c207924296cb105c77849e58daa1b8421447ed8dce1bcc21446c5999610cc6db45d795be2b9c570903715d5161657f85a7162115c674c832724c90c165b990a281f32b0c5b08af106de46aa077c5d70063040c778801d003e0fbc1f680311012201418285df101a03bc07c85850d8a279437c86e1239e18448f88a8b0fda02242b849e5a40e022c0448cdb0f2e30644f286e3231e2a2e90b918c93cb1bfc9528c451a9d1b163518411082a48c454746a195ce427c5704585901a177c09d903f190211fc266852d240a022c04686a30daa1bbc36281f11516416a07cc0ef07de007c406801d02760fb41fa8417081e406c20980f90d4216123f6c123027a279403487ec8b0b1bfc2c2808b0112336c3cb8d4f06760c622c2c5df024648b43f787f510f903e62e18e910cdd03be1f7801f101a177c00e813b07da0fd437386f30dea1b6c5119207085248140448cdb00da07c460c81c3063e161437386f30dea1b6c4208b65068e0bd407c80b906d203ba10ccb8915e62c1c5aa8b2916862b7458c84330c420b2488440ef971237149488bbb252608641c28b23167a18840774b65a2ea0f5c3fa8b648b0b20fc9694305901a0c1477888090062040c2c24bdda38e2f745af4a8f8daa1bbc66645859866187462485850dc246ba2c2c585151d32be6e29246951f1bfc54792b09893187436a918e986718746198c49195e34142b885858dc6463a2b8ccdd2306007c2c285710dc207c480e91e68ae30fd48c191c708522e24952806d0386435c1b48815137e375c4a085711a3639ec5a44d058c7218ec00c4cdd803e1bbc36a81f10b0a40748f44caf98660fb400f83f5082e103c65786a1195e312437f8d4f1d961fbc84692a4995f18ec2d8924c989313fc3cb4c338c6218cc00c4bf78dc2348a5eecb5b160e2c645a6927b168526ae6ee8b3c8d431b8c8a3458587da007c6a7918e860b201418243c5856a0f62182c03102063bc400f83ef10120c1440686db0dea1bcc37383f5108226ac902842916ca1fd41e28319062e336c2c281f1011a190a1e2c7f50b2a01b40e18dc50c3a4a441e286a101f202e41b485bf17764a4c10c838501de2c8a5ddcaed070a2ba21e2c61d0b7e0f125b2cbdf18e64a441708aed15be2bac5738ae924c22b824d5c61d0b961fec1a3880922f50f165c48dc5237626fc41591ad043246d44bb8c0b0ae21de48528b3a860b00c40c0883f0dce088c90285d10ced088e41f8ec284332f7458940ef8a66155449e8cb5120e20bc7b68305257100c6778810307ea00c4404880501de0864111840f239e14c2111c3ef0432177c40683ed04460f142c9858b19b616cc90343c58df61c148f18caf0789088e10c83ef100a202440685df003a0fb43518417082a088c2c9858b01d6336c2ca86c523ba1b649314223a462472436c8222843300741f7813b256e0fbc2ef8809101a007409d82190e0a26ac0458cdb1b9e46442ca91610cdd26ae09e9083240d08661f7801f101220342ef801d07da105c20a82191356022c0448797187245724d5c6a30d8a48e436c91c88433177c09d87030432022c66d852d1b9e4b74337421993ca04f491c8703043245f493b87e50b2a442a10cc33704323372077cef100622014404880d02060fd407789ab0dd2103420791cf0dba1bdc5fb922293570fbc00f8809101a177c00e813b07da26ac5b286df1a462eec0458cdb237e306493f83450d4234140894bbb827a048c903856300d216540e186c524692d961fa88050bbe04ec3808b6519b630649214b6593ca0af46df49ab87de007c404880d0bbe0fb400e86a3082e1b4c375927f0d8a022466d81f118320c7c8f187e520991b164f2929a81df3bc400e83ef006204ec3e4848100623bc400e83ef027603bc4d587c90d8a171490247c98f9219ba4d5c5df101a04f4091920700d2443a077c1031de2007400f83ef07da00c4404880d082e1b4c375813b2472177c077808919b607c418f904d108a120e67d867081df27948cc88450f9a0f62018c805101a3bc408183f5101200c424180ef16ca103c8e585310c7600644d586e50c3a3c2c5dd924921e12eee9398e830fce0c9c6ac8a9e9357202430e8f0b23121bf48c389aa96cb18741f686fb0e0a0f1431c863b189200621e2d1e3078903be24188090c3a18c43178633003230cc2078b650dca4a345dd92731d061f9c19380ee96cb202437e8b65256130ce31986310032120c30e83ed0df631243824483882a1a8c404861d051a1b642414bbb83da))) (q (q (ReplayFast.packedGroup 6 0x1c0c0ec87e5105615bc54d8ed31569097e6348c31131246d48518c9f12e634745d684bd04be04e40988909121e249402e807520d51c0e3bc897d03b220ac215861d02bd198e5508ed315750d6e1ad8545957e3b4c552435b86b610c65518ed315790d6e7548dc50ef220341ad83bf92fa342c3f3901303960c846d5435b98d230c44c483bf0e4646d485189731a3a1c4c93c8a6b06b6151474b43bf957643fc5874299834a428a0afc5af0b15036e402880d1012368c0af8b5316b22bc406d82990de22aa493b805515860cbc1818c8d16c22d645ae871f162e34a4447835916810c0e3bc89bf12fe0c0c8e94359865e4402166c43f00850a66402815f1012036c4068da30e0610c45e781bd0d5a49dc19892c920fa43d461a838900be132c2ef8a5f027a0ea46e740db901a057c57888091b461bac3748299077e0cbc61a915d1b462024402815f101a2bc437586e905320efc1978b5316b22d845448a4d14162c5c06d8b410bca1de4340882b105a18941c98b6512fa30c44c48359102d036e0af8da31012203457886eb0dd20a641df832f05f62c146fd91b3059a0e6406d42999bca198a0afc805101a20246d187ed02be1bc414c8343037a30d435682f505e21d8c02f8147099636dc40688091892463c1c9923c9b6f36dc6eeccfb0ac136de9378fe90fca2df46db429982be1bc46d18f8f1bba1f942ca82991f8615826eec7e5201637ec8ed415f9b4620343f6815f0e063234402880d0fda20240af8da3200a1c0c82691af1bb941b682d8b130c5e356459e504d865e4844880920a9bbb1f942ca8809101a20148028ddd1b7a41b26eec7e50b2a20344048ddd1b7a41326eecae118be37ec5714d0996a2342c5ab47ed8dd21bac6d18d091bba0cbc61a87eca2bb43848315153a24a0c623f6c7e50b2a1fb42b08eb3228e18bc1e14c3580da30d28a3c8450b2a1fb4338866d02fe4426293806ea2072b7c2d38ae096cb0c5c0e588091a162d9478a8b229a1320346844f659eca2b12841caeb0ef22bb2768c0cd0acd38665ab8b3d1da21e8a51dcaef16fa2b623ffc5ef0bda340a218cb0516b22d4c5ae876f15e22a2452687ff1c3226fc323897f013e39dc8c7882d1ed210c41cc862c911f2c9c22c8b5d16b21c7c5a986810ede2a245268a0b231e20b47b48d331d7e464c31588a110aa2c5c49a853320ca25f44cc888f013e1e8c21a8a3b059e17b45375065986226241ac8e4aa09b228483c8c49231e419482650799622317c590506d8b2a2dac5b1506587320e5c3f286471142416c38f84e120ca15bc2b6917106ba2742832ca6d146218b282dd1c116454136592919d18be228458a5005a52240143f2859516d649bc8c78c4916fa0e5c1cc8ad71442297456c8ad523ca2b2c2708d590b3618b2270c4e109ce266c4bf81d8a00b2a548328ac69fd32b7c2048ae088f7164c23d858c9f1f1f943f385951e1616a42d38efd0ac217d455c832515a13c2e558832515913bf655983251595057e3818ea924420b844508dfb02bd3bc60418085065e47da4f2c0d513c93a6631781058bea0412747c36f05860d7a1fbc62b10650b3659385991d062c5a06dcb0516a62d643bc8b271996260c4a8897d17f610cc5268a0b1a4606047418b170a663a5c2bf82cd01b2042c16780b901b6155444883f710993a0e2fa8d3e86b30dc41b98359096a3b52701c92713ad379693b8ddd8fca1f9c6db8327152e3a642d385a1153217d48ac8a9a9b6f2b245b385a722a5368e34f80229a133aa46848aaf15620b843f285a11bf62ad2684cea90fce1f941948a971d3216846fd8a9a8cc729dc5a98b5915522b0c56d8af10646355c0e883950cc53126937882c979f18749394a8f9b4a380a0eac6810ed636544158a6f137e270429a853712fe369468584e1105a0e740ea4a8b960e299e57a85e515f5282628d87d493cb43842b349a7887e0fca3f6d0e109023aca333c66d079a19ba30dc345220514c600a8fe8890317dc83644238b7237aa1e2c3a307890f0e8ed87e4853316545b4824f8bea15820f9c87b119a0aaa0d0c06d14cd04162dc81810f9103be7b9806e813f2d4c0ec8b58806300c426980ef0046027c36a86e10db61b8c4f28fd70846157c2fa901b003e202440692a502070d1c502409f900a008c077803109a617841fa8809101a04141f68103078606842fa840f013e478c36f91e1246906861fa84290dba1b948e392031bca312440981f3137e375c4718e7b23f5040e26986a30da61b5c36c8417020648c48e4410387da162c2ca86d3082e1b6435184d30206269c2dc861a82071f9492c409fa516480a011c80501de008c01884d3013e10a421381a1239e1be43f6801f0902040c4068809231e2a2c298904120b50686011809f0062134c214920519d23f5c07785e102060fd4404880d239e068425386fd0c22471c905850110262f3c4df87e71bae0c846848a868343008c01884d3013e10a437b88091b8a03bc8e7880d07ea068430d9285141206644d341a1813e008c01884d301de10a424092051bd5027e40281a10dde00c426980230fda203404f841107da007c35180ef0206093c40482990c3614c477e86ef20b514c6421833b17be0c5c332806503e10a662fd89a7151d093e640858b0c361fd40a4814b05f2202454741a1900a203404f841107da) (ReplayFast.packedGroup 6 0x5dc2c781350c72006400a8e029dcb040406d8dab1672008c25386fb1ab211fc5874e839012294a6d5c1010046036c2538dab1d061f9477281831a4e167c5a14ee59676167c5904e99a34632a2741cb3f1b0e2c926e7c2dd0d3136ae06d80230df6129c0808dab1b9e3a6477981831d053a662de861d1b7a3a64562896915b93a660c18abd12d22b526e7cac10b7a373c1464e03802e010a6e7c61d1b7a25a456c4dab9b9e11fc7018ca91b55380e59f8d5908fe2c526e7c47f1b5616f430e8dbd1c061dbc0c18dce9c072d4459f8d591abd11fe8a88c9f22be207a080c02301b604045a48b450ede20ac08080db00461bf437d84a71c06173c0c0861d163e317c58785f508fd380e7018dfb24be1f9a701c3430b6a18bc5a28b490ede20b41c9880d2552162c51f8443087e393c778410181b6008c08086fb094e380c1464e8396a220247d74e038c3a380c3f290790b2a17d47414e039bf62b546db8b7d101a2baa080c02302022d7c3b78e0310553a5e6548b5e9c07008c06d86fb0c3a380c2fa85c11d07060423fc66f08fe093a701c02302022d7c3b780db094e482c6fd8dce9bcb076c89d4dcf95ba2df44068af28203008c06d84a70df6373c14681830cf21f943f38db70202349c2b7856d0d6e25f47418c31126e2b041698ddd90124852080c101049d373e011818301b6129c9388dfb1b6e203451d4db7901249ba6d5cb111ab22cea6c7cca91691357e58a81831631349e59281831651348605480c0997b20ec41383dd02fa27e264fc5c921192f3e0b78f20932f0b0433c81a50646355c392897c92170b0c4834909856a1e2469348f98a662b2a44ac01912151d961be83a307b11c966348c711e8624da38ac34303720892011c8050045198e57b862115f5057e04c80950cad008e0118809250e057c37b80231012198c38a8aff0fca169c2d48b111d322cea38ac7e502be1bdc01188090cc62034415882f0ef2420c1ca8c331bf62b5a331c66308a61f92331c6631af619b67178b228cc738bc58040f9886619e4653882b105e39e4729878101f221d44a58895015903e66348c310e4a03e2239c099012629b4219846c8853067c96042cb85ba155207cc429132d027e29387148047036c0af86f7004629345448b5316962c145b0867910122d64391877905962b0c4068af101f2340420183f9137e27044bf898d013e1c4441684e71c061252218c61516e60b62165cb530ef22d844068af1068615d44be8d0b105a2df40e58393062e2b6a12fc5990aa904162ac8551017e3482011c61d01b6057c37b82cb00462bf43f285a10b522c7c0828b3880470b2c30e815f0dee008c58387e50b4216a459481051685008e165880901b6097c8708ddd004613543b2425f8fca165406d8dc50c3a057c37b806d04be008c7eb854511121c6c3df8b9d1382204c2f0880d24fa162c8f1425f8fca187437b825f1bba17d48f18f111f1d10a639c88f88597036c30e815f0dee10c43de87bf0fca1654759866d090217dc21482ca886318740af86f700620b2c3f291471d650b2e805861d05960ae4036884521fa086a165c7e5078616546de8f8e84bf16545b5421b869e06041ee415f900a198c3de825f01b62d2c5a9870116c220345788809250e187410d843123260b84165847302bd198e40286628e070c8c0e88d8e8cc700c412f80db16962d4c3808b6110124a1c30e821b101a2bc4165866305c10b2e5ac890923260fac2f0897318621c0a10dcb1701b62d2c5b08b590e462aa45a9880d15e20b2c561821b1ac50b2e5058a4d15122d4c5ac819d15b60cbc2ba897d2112342a0cec7230cf2355c4be8c6918620b2c39383e912e60ffc2f7819c886f1dfc21b86b6975b072c18b4b659dca1ce45b24ba98e6e0fa45b2cb731a51244e8348aae89bf137c35b490f994e3b5441745139262144a38ac74100621c520f3c32f088610fc8928a3f03cd073e0e7878121a5240e26086948e2b1d0425085f709b1139601d80390d75097e404825e873f0ddc85d425f81b61c0412f839f09ca1f9c1908c8d121e372a2a5c5e90e6e204a127c5c1049d15161fa8d5f0045139655287e50fce41b482d8595064e36f456b43e9880e1cdc34a439f84be036c380839f15460fa43f3882f06420c9c1c98ad51e2a2d9483c44b5900a2d521f4c61d0fca1f9c2ca832715aa36f483c8e83233d0efe272906a873f097c06d87010ef215141cf882b100a187455587e50fce1654190857512fa0764215856f0b162a6a1cfc7e7100a0c9c1908e2f073e29741df8a8c873f0c9c3bc8dc508b20fa44be81d90fca404c5d6896f173a261c1cf43e9864e18746348c31193e1f942ca83e915ba36f48268e8323450fa63938ee512e6347425e86490a9604e42f8439f89ce15bc1cf8283175212d41f38439092a249c489439f89ce00ec0ae807b10fe240c48a839f07d210e449783e706ba1c525d6c61d1a1607640fd856f21462ca49078f1120990efe1df857598d230c486543e989ce15d41f484388a8b036c550825f0e0215145b2c81f191a243e87e84d5004524262e085f5211915163bc8b0f0a8a342c87d882b0c3a4634447c8450fdb060465e4545930a239c80c435b8a5216d4336425f900a3d9406d870106b6097c2a24663908a10c62fa8e0684bf10c429f8dc508b21de4331825f12fa)) (q (ReplayFast.packedGroup 6 0x4124311c1831abe2c0c84d8b3e833b03e4404862303062d5c5038a49150a2c54553819d15b1188e07c8809195e008a237c46f17a62c645948b4d01f22d7c5468a0f0c8e008c3b783130c462c1a189c533080a16646cf8a7b12fa1cc4397831297a711bc07c8023101237147428bd313f628f45a48a79168e2c7c8d688431bde1be48db897d189e41944164def8dfe4a4c2e68c7897a7202407c80231bde1be40c18d5f160610145e94def81f211bc01187738dfe188e2e690408c3f3c4c409446f81f237bc74c412196862ca42cb85330cf22d7c5468a51141e2c1c20284330a1e11bc09083070c3e188c48d891918d22f045df86951b3e09843b94e999d322d7a6f7c0f900463a144048dee9d0b3a145774fd797123f5c57e8b49161e2ce48c5918d206e2c7a7ebcd271abe060c27b8b03233a26ca6f7cec91bde32be19a8cae9d932d245a38b391a662c7a657c183195e2d5a6f7c183233a3f9207cc80901f1353e069834d0b9640ea692c34721fa3282669c83f0de61bd46918353030217440898675211605ac8374cab920e25bc5df4ca1880a0bcc17880b9033232825ccc1910081289e5718ae115be2b9c7a3896a90632a7c58e8b0d15a210cc2998d248207074418840f98046210401186e70dea040c5cc80f915d62a8c5a28b4f16aa1c8c418919f1d96492a418c5b10ff60c846398abd06de289a07ccb990206008c37a80f915e62d6c90f8cab23463b2c4184cab8b622edc80d87fb01b210ac19081d9130a239c65d8add18f20b82636ccc90aea25f207cc0230de61b9c37a8103173231b46558a4719a62bb45018a4515022c8c59e859d0c4203e2669c0230de6040c37386f5173231b46558a470ef2008c37386f502062e646368cab225e1de417083470aea32bc4be8d9f1a9d32be2ba897d1a16404c0e58393203932ae2d8901b085632ac5768ddf05c132ae391877903b236ec4be83f51862420474a4c6d968e2ba494982e118f216c48c68e2e9733040c01186e70de62e645a28b3b169e2c4457f8b550e4610145b9d0a516e639ea5ccc10300461b9c6e286f317322c645838b43243e168c5e391a3175b42845944b9980461b9c08186f3178e17ce18c85f3148f42ec4cbc663105517ce5c48dc50be62c7c8d6918d214117ce20285f316462cf47a1896b8c4226ca2f9c7230ef232bc53d89bf1772204a18ccb0d1612425c696431397f617cc6a5410380461bd437386f3138a040c1898aeb15462d145a78b1116422bfc5aa87230b6e41242028bdf157a42fc56a43138206008c4e286470dce0c4c4b5833b17be0c5c2db8cd319aa072c5948b2316124314202831921a525ae08180230dce271437a86f312d616dc8248c8118da1fec53b842b01b20c845d68a4716b62c645558add132e2b12523ca77175a2a1c5238b99152e2c04564899715612eb66e28ad315d22a848d683951bdd2e6620291b8948f25bc4bc8bc1170223746d38cbb148d2a1e5708b1315962c3c54c8ab30e463f5a4b5caf716522c8c5848b1f218a10146a7831999561c9a189c0231f76008c4e286f50dce1bcc90c8bc712d5040e01186e7138a371437a86f30ad6040c189896b15d62d145a78b1115fe2d5483c8521080a1c8c299859906761c9c48b8cf712ee0b0c05c8c0b157a0bcc6a583b50bc240fa189c0230dea1b9c3798fbb150d040e6e28b9915d62d145a78b1115fe2d5483c84050e4614cc2cc833b122e33dc16180b906320c5c55e831302052e666e28a8706762eb45798b5b16322c1c90f8ccb0a661664219897d17323aec06c8c4515892eb66e28bad152e2c0457a8adf15fa14cc81182c31d91408e391890712de358c764cedb15612eb619d8dc508662eb4664897d130631a44a890230a661664764857ea0472c4c58790a31db649e25d6c4331b8a425c29985991d922e665d69022950f371487d90cb212a4524664897d130231a454389a50a66101487a892e934b44cc57045f38be615524b5cdc512d62c8457b8b2916462c2458f90c50e46101434a896f1782353c1d383a9223525ae1c98dc50ad625ac87d907892d70e9c1d491252052265400b801500322e644d7899f12d626941618533080a1c8c48b50fb9b8a432c4165095952e2c0457a8adf159214cc84a8d56a1eb2b4c1648ae8a197425c85d90830ef214cc2198aa51a4a2b5a862c779164542ee3bc8b00a12f1de458950799b8a2bac5a7907916a94226135827107b141f62cd8b148003000490e45f3826e17ca83ccb4516222c8457f8ad50e46101416491fca0db149c87e505b86462b0a692c2c91f6a3492772c0bf1dc929ce2f28a729ed73dac593504d837a41f209fc13f00dd240e25e89029ebf06ec7af50199b2a2d3a545d18115162ee472d8e771e853a063408e80a00b058c0b5811287630d0c1d84d8b96a22d1472d8d8a9fd30adc1e94fd785920dbc84b4fc38652286a7c7ca7d08e62992790cf2115f93d962b38a0505ea06cc8704f4393562d6a790cb45161e499c58f4cf395d62b8c56f91d719e53bce0bf86729de30d3c1ed49e580d22792772c0bd0345380e33c8bbd03461a526d5c27104da089237ec0d11fa9040662f8ab48047201401140dba18a4382011c02301b604046d58b49168a1dbc37e918d10551bf606d8dab0046129c37d86fd1dca1f943f3859524be012c68c80eb1b7a) (ReplayFast.packedGroup 6 0x268e43289a2973f06dc5d847038b3214cc33c8702972f210c7d8445188a2210c0008fb093cb060c8e649ad944e2c42381cfb513c911464d68703135a11445a3cd4116851c0e1a3835123e1114622889ad16aa2c445a28e5b16a21cb46c589bf128225344e1896500021c0c55e8aeb0586283c4ff8b21233e165c2998a730af63df439f470396a21c0c3fe85950b762bfc547cd4714f71f6c69847038e064a02533c80917b9291e8d1882a88a326b42288a471d3111464d680010ffa16ec2284a47935a3f5c0008e36944f357c5874a0f8002037a4f3c27100dd26b61a989ac93cb14cc33c892f173a10146cf91770d2a1da46d049ad80022f5a4d0c5bf214d25ae3ef8b9f05e5259e4048aec911319e420286229063289c57447f595922b344b58ad28fdf135c26787d88ee72ce45738afb0cf220c2183c4330a1e0c1a000c80500011cc61708aea8c473f842a8424f880a2e82000c0230c460004575824f1b461bbc3508731000a2af2127c0f900022d543118b5115d6008c5a2872d049e2cec3b98abd00aa340437c89c115fe36942878db70f45093e2fa85c30d42093c444803109aa3a4493e477380022d5407c8b51168a1cb401187730df20d2c4048aff169e49bc28785751e51188e0008b5516222bac07c80230e622af44048b4f0c462d441b78e4b137e375c7ac80550df22bfa311c62316891cc607c800115d62d440118809169e49bc76d87308ee7008c0008aeb01f22d444048b4f24de1dcc398cb3b16fa34cc56a8fbf16411c0e59d8b2123ea3d3c24ec3932165033652d801523a9000601180cd0dde368c00080f9093a1c0c74a85e110123efc948926f0fea015465b8d851b4d1c0e000849d0046033437780f90fde1cc464085b7101210ac2c680d925c649bc3fa92e100aa35b454a8703158d1fd69688aae8e63000401180cd0dde1bb407c87308fdf000424e8023019a1bbc37680f90fde1cc64048ccc893b008c0668da30002127435091e8893b000401180cd0dde1bb469180f9093a1cc442185d103020d4c867808b21151cc607c80010046033437686ef04661272311c6ef00a9175e4d0846c893b2e2417092e324a62b9c7a381218c42175a066c023019a000407c849d00460334090901b08562edc2d8800101f21bfc404875d1b8a471c01885610aca178487080b91f7e0d5407b8a771cfe0adc3118d1315e5188e742881306de26fc46b897f05d638ac35d41218046033400080f90242127637c91f1049f093c091c03110121d72090c023019a03e40908b5f169a2c1c59486790866325c4be8e4518d22d0c2a286a08243008c066800101f23a14404875d238e00c435091df23a247b468089bf12fe060c5928b0324de332a066c7f50046127437c80f9019a188c64088090856471c3988e8502422b4c0918b7c8243060c58a8b0324de31ea066c023093a1be407c80cd0c8e202409047f58c46191c011849d0df203e440481210fdf16dc0cd4731969a2c6458381d518f504860908e85238e49bc3988b4716922bf42378b1e8e63349c0c18d5f1606465463d462381f2008c24e86f908a32024228918117ba060c8c545d99372206a2e3c405122d127607c800125c649547428183084911468e38bdd1026188c4e08b4915fa2ce45478b4686270a6c0fa41d58ede2d7a091c76f169104865078a8d16be2d3458c8b0716521dbc189410389ae1d9a066cfd7169a048458c40018046040c0008da313ca1bbc0ea80f91012033476885610fea1fbc61a806f0246132c35681b7093a259c4d6839508a1048e09d85df024602240b482bf07b5033601180010206368c87083471869000601180cd06961be408180f910121d7401886a10b8e3a542fe800121c1171e6e291df23a2466c9378a4718da349a066c103004603e437f85c703aa20243ae80310d4215842b280cd068e4a442fe90fd21c237142ec82f1033206cc7db83f3085610fc398926f0d6e25f46348c5725511cc68ce919683ab040c011833503aa368c61a90e108f7172c2b041d58046040c07c88090eba00c464688090eba00c435086ff03aa11ec8cd46a18bea170c2b041d583aa11ee74a85fd21c206e45d341d5995e477a0cec017172d040e404810308f64a42081c19d1012008c08186ed01f211ec824926f14761a844f38a6515ea2b7c5808a6715921c7c16481d48d4349bc51d87310d4249bc53d909f15172df45684a7b96fa2b2a398caed16fa2b5a23dc0231f7e067601180f9033a3b6c8cd419d9012008c08186ef0dda03e423d8edb03391b1627684c50a5906760ce926f23a21a0438f8997225e20c4237909f161111ee76d81e688df1a0473b897d186226247258fa10e25079e937819d23a211bc06c899724de079c897446fa09631120f3c71f24de2e240f38d950c3e26fc287894d12fe388458e41e78d0249bc5c48bb9151634b4362897d13ee28e453a862920ca404a0cecb89164a47348ce8db8820703e4011846f033a2d7c5a68b190ede040c37c8b071012471c63d842b19022f72081c19d169a03e45af846f0ede2bcc01186ff155616ec23d858b01b210ac64a898511ce3efc0818adc833b11bc011856b01f23a140ce8b49161e079c37c8afd10122d1c84f8b3919aa41020f3c0f900461bfc40485bb08f64a4c2c580f103cd067623780f90046067437c8809238e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187418c82191dba2f9c5ef86f30b2a20242f98b07243e2eb210cc0610c3a25d440282191d6e0c6429980610c3a2f6437a86f317121dcc2f287f5059224ec4838cc11272302c49089b900763e3c4ac49759cf22b3210cce3904310c66404831892d7018430e8aaf1c4232a4560473197f630c449b897512d512d66298b4282b736dc30e8091162e2d4c578815b0c6618c42988023096a19e43408b4b16b21cc44b3c845056a1cf43c487d0896b008c1618b2716a63dac4c589bf100a18cc31885310c3a2d8425a873199522d7225ac36f0a663aec4a58cd5160a25f45268a891416211415a85291c3e1f643b487890e3620cc5ac881b0e2617b42f78235086e3b520adc09116a6362c6b680919b6e056c25a809115d61a044b340918c6218cc30e880513ca2c44590809116aa0dbc3988aff0b3227345a88055142e392c7974a17937e25347b6924b01b204d24f2c9cd13ca210c61d805493cb19e46c7473190860b442e6899700aa0d4471244b59b6e056c31886330c3a1cc425a8b11164214cc168899715d60dbc1618907137229f44ff8a4116a234044158817073e277441784c10eea3b52487c6f5174d1cc66db815b0c6218cc30e873105a2265c7b14731900a0b0c6db815b0c6218cc30e82d10e62243c59485331276254466a8b070b9a265c0ea883303364522487c2d10c6618c430e8731108627344878b97142e279458f86ef24a527964f2859919522c0a50bce4300a927961618533198232a48ca490f8586279448389b91b120e7c68082d90bda1cb45248a07150a243a4e6c2d1132f210c5cb818106a6174471c86f51a46422c08a811301c6296c06b82b5074e2732398cdc916321cc4513912910cf1bbc5cb47318e622c3c3738b968e630ad4421868d0e622e5c0c083530ba21bd41ed8d23074e422a398c2b510861bcc2e68e1f1002003c3c4833b150d056e6db8cf3100a056c5908b111676165c57587db0c3a0b4407e8b550e62285c6c48def137e2bfc4a0894d0f32116c2bd415b8d0220144b386791afe187473f86791afe0b441708de70c3a37bc43386ef1d2e3a445c485e51902265c17d876f02b535fe1688dff0de635fa6ffc8050c3a0b4443386e71aff35fc170486797122d348c58f2106de219a6bfc84106a20af46bf4df98fae37e43e84cf39b6e18746798a4116762c444ff8b2115d6165c29982c31d7624e449d895f137e302c6c2880501fa35045aa4cf39b6e18746798dff1cff32a45924dff99e647bc73f8cf30c3a201474c8dff1d2332a459f4e7f99e6379e30e8ca9162933ce402861d1cfe2b8c8eb8ae115ce165c71c8cf31062252c76e8de7126d39fe1688e209c730d4c715c5d31e0d38861a9884105c20af437a8d7f9cce190c0b78d7e9bff14cc6364dc9802a00646e44def8ba6012c37c8ea10c8605b40b28e38933f005400c8017133d372600b89ae9b6f01845a98d8b100a01846db8b609b730adc0dd884a9b6f20240308b1715e20b0c5938533120e26e45a98a4d1512282c5ac836f102a0e7c8098ebf0e561ca476a4da3931a24ba6d0c41b00dd362e3408cea9adb2c5c6b68af09b0b02fc2f385529aff05dc1ed4d6d96822c9c2998c6d1e5525662cb895890e31df44384d5f94963e2a68ac04b1a290c1e29983069a8f191c0024c37871243021c1c383186d35067558fec92b3256480b4d158b9243ca183c5a3060d334e6698b9683e7025c0f9490982ce47fa016c01900590636168818c8cc319844844d13803e456a500c84514012e161618dc883db07b45c246fd8b8a1bf266ac59924cd1c5615b87148eaf1d5c7de4ccd85864a82665c33722d912c62dc8ffc877f12c41df4cb7865e32ca657c4b120d5017e13a805e98db0b0c2f290311b11212e1a7884a9517029c9604061900a0182507c71d213911be3ec8e650a551146161862280c30d4c507806084972ee40de81e7845e08ac15881f4824308e468a406180020484030884318510186125919b08a2092c63681e716422c942378acd00c220247c0446f8ede2df457141e788a20484125846f00c236dc6968b3b1012079a237c24b08de3204573446f849611bc6408b3a88df092c237876f151531b65888b150ede2c246968b0c977306dc7c6446f99022cfa125c00117b20486000824b17ce210c636800108a2092c5f3833b0ffa16544218edd05f61f8c0908b0917722b8c5928a6d14622c7455a92bf137e270c0c688d712ca394c7b48f7d10f623a4030832d15ee3d9c28783e10cad0486000845104962f9c4218edd024247ac55e4121800211441258be710863b74030833b0ffa16542378ae71e8e0484577446f88de396c59d8b51233e2bfc2878a1688df20242374997858614cc6c489bf23ea34b475f8941127227dc51c8a7513ae3e2434186851099056e1b782c3167e281c5249181160636240ad89be88df49bc8d38caf0e3e11bc4cb4caf9a5a2cfa646c809216d092e0008b97049531b65aa91a31c5e3d5a125cc6d1012092a640c621253e34b263dc5d31afd092e1258c8118f62c82640d26f151734b45454c6d90124a046368ae715c6364c5764c7b959a43145be4c6d88a231161708841187530d62e88ba697a720fc2e88bb7869a20025d3c3551001056e2cb894102b63c0c6ff415b886614cc46b894d12720bac933857f0d061a1405e815b1d89) (q (ReplayFast.packedGroup 6 0xaf41a78cb30692129c3308c5f135a207c1e48db2a18b00fc07981af03ba08aa860c457003a03ca7c0c0e102ee38f2709c44122c925ce70981e510c1240e6348615186219ec4b98d1d12063e0285fc6d70d4d42f627984ff0ce942ee06a834d0b96437408a4a4b8b1a03a452550b780c22b92859cac71a022ab2852caf1170a2b0a850c6d9069140de81b8b168b8f2c6436a86e1238e3fb45a685c7160d067600c819ca13f26643d6509d80921e8a017c733005d425e589859b16453bc60bb8ef0a12b1b8c6a24e2192a215fa6afc6d30d91292e00a8e208fff292c3ff8d5ea10307441065079909606440fa507595ae0b24576506f959a0c9455a506b95b20c94560436b970e2144681889b046a0dac82ac11906c509261338248a09f07948a7503f807600dc83a8a30a077317c5185031a0622bb281bcb05080a2d2a818cadf1eb22ba2814c9ed037601ba811ca15229934de01b8d3682870f541ed837d21fa09d40a18390a0330d044ea4e97960637d474b4d059a0a2c522bcc9170af225ba7aac5c91ea922d63af88b485670cf402582b2a02f1bc48774ffd96b62d7c7408b549ce70d3c7394fa996be2b041b78aee976b3ea4575413182622ed465744bd897a12dc3274fed96b619ec5a64fe588820fca7f0c3c7079a422a648cb07165232445a64fdf8d5217c40cc813705d53f5e43d8b949f7f17147ef4fbd857206e41174fb59a46042a0dac1b50d513ec615c822f04e61f4a6eacb4f16462c0495d8aa486930d246ea4fa9957a0dbc5aa4fa187ae4b1c1ed4dff89ea370435389591bfd09de15b83d3042609da34fc69f00612e3e2018b8e9f17128c00c4f8186ee17c26dfc1771b7d3db65ac8b4b0e462d827b3c1e3229d3d8e91486ce9eaf0fc43644f2b8ed6386a5b5c0c70ac9036e2e5908d01a60d3406d85cb069a2dac01887fc9e53172c8214f218a1e36745c187a29b8f1e446e34f1d83ca0cfc8954f13906e1fda783c76d164635745804f038e361a9c8e34ed1869a2752762cb231e8625c2507c67b141d14be267852e9d5721045f34cdf99be005a74cc4fb09fe1b2274bcb25239a15ea41fc83f16293a466eb869b05ba24e273fcb030eda2c0272dc6c70fa533de202867b19ed38ae22583f29c5313e403e8bab0d95389602080430d9d128e22584a29c472cf46968b229c43006400b8d8a9c2f1f6c5ba4c358d9e1b2414e879680ff44d403f483f8eda2c4a32ec33f1c2513e636787950d9113d627c84f50d910f0636584fd0d9d0e161be83d6833742ec57f4091907e1bd461a406182b60194317880d00c101960ad87e300ca203404883c110860d1c40283850cba066c70b41d58d021c4a04fc1d5105901960ad87e300ca20fc406809100c20f0430e86310c660d1c75b819b15c62bac5708adf20522ba42cc8679013e420c8504765803e3c72032c15b0fc6203404880610c6218cc1e080650eca066c4028e1795d22bac577818315e51d960ad80610c66385a157c2af0ec9385e5cb83530302174484586ef1a4517ce1a981810be505060a083dc9bff37bc35384cb00dd23e647c8acc8cc319845904def8d5609cc3534de7893a2b526e4c3551ce90c6650a83f282b7056c18c8d2b90822f1a18cc80d06312a0655e8ac51a562aea501ca03148a2a045c74db793f628f453c8b8e9b1f135c3b14d8b808600fc2c94d7f86a221047144d6d83ea08b24f2c0eb0682279478a42b38566349e0f0822c9a4b2d547cb8b4c99e71bd44d04ceb8e462afa640c0f114b5308e40b88151e861c8c8c54bb7891a122c266852e975b0c843fe4a878a860b9a513c33f1c45285e0758c2293cb01f418d49cd807e010418d415b8fc620340ad405b80b6205a4cbc679194125d64d68b470b2e2d145a88b551cb61cb46a18c991a51124e1a9849292e314cc4b8496b8ea2385a4acc06b00d21d8a460c069037e27b2418c6ad00621aa23b9c5d3217919b61a08e2a8cbb1734376880083370184319863100ca18740cd924b100a1972330cd27163d197673c849da0aa2b720cdc0610c6618c4032861d24960184319863100ca198424e4065868e210c0cd9125062e197403291f68cc301843188347108618cc30e8773223619b404fc2b50f1219841ee90fd013e39223b9c0610c620e1440286330c3a1dcc33c8e7915a51dce2998e7915ba2b4c6d48ac9056a33542028599129634948508c6900d6149c3b4927513fa47ca24ec3471086372415a849d0336449432e83da893b187424e45f38ba2422a24ece7915950f06030861d07823e7c41543c180c218c43198996870b1bcc41f85cd176d0d2e1a586ef1ba9056e0ad8b2716822d4c6c98cea851b17945fd8c3111821e6210cc6f11ba9056e0ad80610c3a08643ed87dd100a0a341c28b3b16222c8407e8b550b2e0f045fd8c31209e1e646948b4507ea1c6c35386e7101240645a843c192963d3c925849d105d0e160ad8219070a1a041e08fa88a130bc40df861a878320248d3438582b60864146867907820e1476e88091b890f0675b8ae8870b056c10c828d0cf23adc58f8ad306562ce2146c219157a1a04284421980c2187410c8abd24960a344028b5516762c441a38b210a66165c4208edd17ce2d143798aff194210141b483851e5d08664b5821906330f040304219900a086475b8e3910610866420880500c2) (ReplayFast.packedGroup 6 0x19845a389ad12ea165c7178ec4898b056c011813b1466421224fc591087e2eea1e8c0f5016a2f6c24f80f500960d3c05a8111018a034c73984ad13960f440ad8023098a0adc03785170936123c269813a898b127c05a804b13960d3c08880d302b6008c06284ad045a212c0c88041037210f48b2806e893f12b402586e5088a123428b806f084f06e415b884a87a3023405a8e7302ee0d3c02584270df2289c7218fe107a243b46b64427816a012c1a7811101a6272c6d940f581c2012c07a8ea10de21bdc37286f900460ef659b8b2f059b2cb40c18b3281eb02d4739817700960d3c08880c51396190c1d882cd009602d47398177139603d21d8c1af1bca005a07ac58f0c850386025834f016a04440628bff205e0e2c739817701c210f400c82b1100a03d440e829b0a990c661d18d2681eb02d4739804b069e04440628bff205e05dc21e8019026a10fc4e58d4481c3012c1a780b5022203142568bff205e0e2c4e580e100de06e477040e1881a122c24386f7063102d61d880e501ea2ffc01f843f213202d4070885b0df2008c1d884ad01ea03945ff803f087e0e2c07480eb00960ef452d8641056220f410d43bd811a13c40fa84870e2a103403740f581ea0ef41d880e901ca02d425680eb069e012c21382b10536089438a81af00de00fc206849f134d109e40583ae877b03d405a885b0df203841d886f108fe03a407286f7069e012c3ae8427007e0ef40d7920521a233a46f28a5b135a129c30885010c6a2082213c0b5095a0ec4075847f01c2216c37c80230de2012c00f843f084e121c20690fd00de06e438a829703e912b61a780cf02fa397a213d20507e6131427684ac81eb0ec407480e5016a0d3c02585ab077a10fc2439163016a0d3c07a8e5f02fa31ea07ac34f019e03d421343bd807e06bc6f28a5b0886121c28b83bc8b570ec407480eb01ca03841a7804b0b5603d40be8c3f14b631ec206803f035e379261fc08d21be007c20681f50e2a01ba2d5c3b108fe216c37890d10df2038407486f7016a0d3c0258e5f019e109c20680b1035e379452d89ad094e16ac410cd59168d16ae31a8c3e8763012c1a780b510b616ac1d88821019e03d473786f90dee1bc407090f29cdf0e2c5ff90d7016206e4110806f07a61034892843d1cdd362e21e848690430ec4070885b0df2008c05a834f1042397a1d8c0b5076116ae05a85ab0763034c2b28c9f09a60ec22d5c0e110b61be401180b5069e012c2d5908b104306046d945ab90b61be437886f701c202d41a7804b02d605dc0b68e5f019e109c0368d8b08ee43042d589f521e516ae410880d100e16aa410c0010b560e2c41083d6a18305ac0b6866f120a0e2c1e982211dc1362e0b584271b1602c42069163090d36ce5b18f0c9b1705ac213816d0df21bc437b801f187e2d8c6d98487142a133c6c54db396c6007c6748cd11b17336c7864c5b8a662c6a61fc523090e33443374bff835e0e2c7704905935a2d1c6ac84a690b7038405a834f009630fc04580e901ce05dc1258db310b6007c482485b987e02d41a781771cbe02c402580e1019e2ffc24583f1011603a484280e703ce06e403784cf19b605ac177852310b636cc1258c5b21e635164038d279d4a339640192b0987f038405a834f009630fc72f90c1209a05f462d8ce514b6110c21e84ef218a123c00d80e31966079c0fa81b9045a01bc15e841921e5339605a90c101c20d3c02582b1109608b40d781e11a8a039421f85891b1530fe07080b5069e012c06980c5019e03d461f80b117fe122c21e843f14b603cc62ec2b11a4d30fe00f81af177230fc00b90c5088623fa5ffc0b1081a43f403782b721b9038605a834f00961b9414980e114b61114860848d018a13cc6438c8301e50386372834f009632c405a80e102d605dc0418e5f0882033c246848b099a109e87e8fe900dd02d61a7804b18ba1b9465880b5011643fc88090fc816b012c1a78c5d0dca0a4c07d80ff0b7a17242e785d314b6111405a90fd084e43d417c4427a1fa1b941498a5b088a2ffc67280f3003a32cc21383dd0912147c42340b598ba1b9402580b51d3d44060708e13010543fe07d8c5d0dca0d3c0258cb101fe0be48658a5b01c205ac04183d3088243d610886ce9d3f1114678c517091102d607d8c5d17fe1b941a7804b196203fc2e485cf0ba6103426a84d3007e3e0407180b519660bcc67486e50b2a0dec678822d03c60ebc1ed884722423a7a678c2b11e1a296c74c85de97ff33c420d8bfe98bb012c1a780fb209a16f42e485d318ba43d417c838b21e5413682686f1049543d61a785d301f617242de8c5d037a32cc8794c5d81fe0d3c02582bd0dee2074425819121ba43f40d781bd0b7a172407d85d321ea00fc87f840d18ba43ca87fc0fb21f70d3c6594c5d80961bdc2928c5d091143d60de85bd0b9203ec2e9834f0096038c65990f30dee149462e81af037a122426a8cb321e60af43e9822d053a07d2879c661135a317c25350ef931e2cda86ed0cb045a0f4c18a81f4a197023404482b1045a01f41e950c1869e012c72f848d091605f42668c7ba1fa455c0374c5d869e012c63d80e5088610fc074803f18ba296a63dc34f009631ec116884b0322351461c80e303c2296c21e90c49a8b07d40468089218131ee6a283d118f6432a6a2cd452197))) (q (ReplayFast.packedGroup 6 0x5e15e86f71c3d005600a8531005a1f9200ac017002a0eac44a4017802a174444a4015802e005400c803d0042010c88d862110be20aa021c5bf0032241201ec8411d86005c00c8015008625d436d807e805b006400b8015117e00b41a089cc805b00b40ce8015002e00642ca88bf143e446c01e8e390be6267c2ce8894805b26a4016899f0b2a006400b8015143e446c2ce8895108622fa016c79d019a22fc2ca801700320054021803d12e226a43f8848b176e3c4c20e8e25005926a60668ec3117d25c63ce88bf019a27644e3908f0059033645f8595002e006400a803d135e25c488d8599133e26a40668ed112e926a61a988be934f153c174497580c237a24b8c0190b2a241600a8017143d23fe2918e3e917f14c43f383210b2a005c00c8015008600f452d81130b1e060451b4883899a134c33948618b8a220a42dc6031c651ee607480e519be00fa3cac58902da13e2397ce9909f205b42c7471590721532363cb0b080a2cdc8778e171a611a7e76f8643a1221b3a320cc7f1f3203a4890461796da11340f286d90782413c7fd8e251c1e3fd464045ab8d3e1a822a6c5cb2176036c8a8908d09a6185a292c9ef203d13d60348616898b2bcc256c80d166d12ae0f58861062d127e7ab84f5212512268d18e7888fb202461144758db62f4a1dac0b9076910f674d8adc884f2cb459b872316610f46583840516990ed65968b0b166233dc57c43b198b62c2a18ec6db17b10c6641c8f2885df178474a42779ae6354a10bc5cb16d5084639790c683cf06fc03741c983ca2f520e3c1a50e5a27ba0ddc6e30ff1042620c856881eb1b8c78e40e189ea12aa05acdb91b4102066438b6d07522eaa031c04b069e0a4c02082bd22d2212c0318177010201a4139826704e206ec13b83dd200a05ac2e4810b01ae416405a86c708ea3ec205ac4890f723a2a040c04b00820af41a791691096077c040817700de071c05a8b990882104424480e11de20f740b58147021503863e190be816b0d3c0618f80810301ac0368525038e106c3af8e5b091101061a7804b016a127c07a86e5052632c4084806f01020af48b4884b01c2018c0bb810b018a01042208b9881c3149474f878b09aa1f4a040c0f500960d3c3728293042203147c08081009603d424f810900de1b941a78293042203147c080151d3e0fd407085cf0ba6079c2e485bd0b2a1e3c0e44211893e042403780f5069e012c3728cb1052603842de85cf04221b942068087042d084624f810900de03d41a7804b0dca32c414980e10b7a173c74f8211042f26a404189b11a5e438a108c49f021201bc02580f50dca384a0f3c49f021201bc07a834f00961b9465880e103ce0ec487d80c5205e11042068488821303d4372842681eb03842de85cf0ba602d407a81e704220d3c659802307160d3c0838109056204d418c83d28213041c1c5834f042e042417880231d4a08841e983a519c90426083838b069e0424110899307a5085e86b82171819084607a81e70716127c07085bd0b9e02d41a7804b05de0adc158806f21f603145ff902f076a042410883d107520c721e8c8051a890bbe07a834f1966127c42581b900de06bc1a7804b045a03d41c580e1018a041c5cc90cb05de0ed21d8c38b0b9e11f423a8a1505e60fcc062902e83cf0e2c24f80e10b92173c1a782bd0dee20144fc8cbd19f2133c30940f581c2174c2ca834f01ea02e40f383d1057a0ec440e43d180960d3c07a80b9209a03842e985cf0b9224121dac40d003210f467843b185e603d405c83b1042202d41a78e3d093e31ec025904d01c2174c2ca83b5079a307409d829d1c921f9425343b1816a0d3c71e82f90792212a07ac0e10b7a17242e785d30b2a03d421583b10fca2c9a1d8c7e5162e2d845a091930bca25c2177c211076207d207ac0f504971bc41a440f581c212b408380c5093e0f4407a808d0b92173c2e98595069e012c0f3824b045a04ec425819105de010442387f2895b127c1e880f5011a03842e485cf0ba6165405a834f0096413471e81e7049604ec60e83b505e5127e05a834f019e05f471e43d1869e086405a804b069e05dc085808901c217242e785d30b2a079c125884b02760bbc1d8c3a91b7d092e15e890482770d3c0259079045903d607085bd0b92173c2e98595069e012c07a80c5002a413463d82b10276079e0118f0c827708b43ca813b0a4a1f4c26a84888277480425340f580960d3c1d880e10ba603d409d80230082079c03188bf0059079e05a804b069e042c15890cb05de212a09dc0e10ba616547864041869e012c7de804100dd03d6025834f076203842e98595020e413463d8f0d0b9e16f432185c90ba6012c011804120463edc206813b099e1222020c34f00960af4292881d0912103402040e1816a0d3c0258111139612b473980d3018a05dc07a83d10762127c07084c50496056c01181e6898b03841e880b51ce605dc025834f0222034c37290a10526006447f424b8496079e842848b176e13347de806e81c302d4025834f0222031407a8e7302ee0f441d8849f01c2034c25689cb008611041f884c503ce092e37c8db283cf02d4739804b069e044406289cb095a034c07080f507a205dc1d8849f008611041f884c5003204d4158842b017242140f3822d049606e43ca829500de134429287191d4a) (q (ReplayFast.packedGroup 6 0x36948e3926f18b6386449f8b51104b38bc41281d896230d4440284510d722c445a38a73106a1982098c805168e471c0984b1188a2170c3fe4a738b62429a41ac621231d04c65a68805106a04c48d148359f5e2d7a098c80516be2d5490f8b5b0a7e1874270901b0856325c6dd897d12fe26244cd8ffd0f46143c09848258c3a10ac80d46b98be61142332cfc90d3917ce2e585bb86aa40e2228c06119be114228dc5bb19051146030889f1afe01843718b9700c2201440680f517ba3b248e384510cf62d5c7a18b131e0e388a228c5f30a3611443098a731d622df457345cd8b9a2f2a31ecf8b0105184e57b8b1f163a2c8c9448b248a37146c56b445188a22b822f9d0750a360b245708ae715de2ba49448ade8a372b4c5658ad915a24a245644455867e40e2228cacb107e2df20cdc44d0d9105065c1869681ff022c0bd8637219d03ee37789a081db03b44028cff161503b607680fb16f61bcc37a8d23106a46c40c083530be617446698db302da36d2076c835178e2dec37a80fb100e200c36d8de91b8a14fc70f80ed14ee24dc4be8da7129620143798ea5171244fc5888dd51c262af2076cb7b0db603ec70f86f30dea37a441a8807068e200c1c581411b8a209c17985e118e602e42ca86650aa624f45e089071b4e0b248d880ec81f720d45ef80fb01fe041c65b40ff900620d470f880516f61bcc36d86f51bd2385c0cd80fb16f61b6c6f488031b8a201c41a8bdf0676387c40286f30dea03fc18d81cb08a903ee65e8b7b0db637a44018dc5100e20d45ef833b1c3e201437986f51ae6209407d89f1071646c46fe8ea50a3611440e5819b08ab388457f8adf15621ae475d897c833738840cd4451862e0c6c1d98d971c6503ee41a8b7b067620946b98cbd0a7e201441383d707ba0ea43e687b7002a11440a48613099232f419d883517be20145bd86f30db61bd48d880fb0c7a3eb4280801f08a9114619d883507ae0e4c5bd8825104e178465e8803100e2f7c2ca8e1f100a1bcc36d8de9196e46c475288331b8a066c79b9083235a10142284825904a33a2332c6651b6538f630489f09c6703fc1ed8393106537f66fe80149c4b17446394e21965a2c6c54e8b2f156e10140d28beb1f7625bc5958ea5196a40aa70fc80519fe46c41d84e17906a3dc267fc8351d852c4641a8ec316f61b6c1608e170de61bd46f488071006371470f892f12fa2e746d38dd51c262bfc5518cff1621387e6e289369c2f37a478747f585c22b9205bc0b7010503b656a87f515a100fe076803e9c270e548d24de98dce2dee41a8f048f2b0a7414787d08b7716ec370844716f613fc3ca4cf999f22aba495c23b119624ac1df4da1830221141ee41ed93d203ac61c81ec92d71ba44b5426d953a09b4170880d15292a963e983cb0f9d2a465528723154109b654883211d4e09b44228055152a203454e426587a6384c034826506ce203461c910501c60492136c181152236846f483db07ae37a41368e13a20e0c5a6f4c3a100aa2a526d9cdb313e936860c08da11c260f7415d8de89c2706046b98e17002a14846d0805f1c260e4c1d98dad23e5384e0c08e129c2f36840c083a907ae384e1ed826d1bd3120454e4db58302319c8864da1830235cc61c80150a4236843394db3871a36d26d0c631153935ce15a916a9adb241c4b7893d177e0b8c2aa4c37830220ec1a2838b07ba30dc15d89f913ea35126a9c1810b9e19da321c6430d9135161c58d27907a209a67cc80d156d2e7e3108ab48f83007c5cf4141871627e43e0814105e533de0308b3699e3033c80a40c98192020a238c47122fd33a63e083dc987720e461d4ce58e7a3bba15fc3d707ba0a4415f4cdf8dc6268249dce2112751e2619e91388ecb0f043678ee324521d923c3c7870f12005265ec8371f751dc636a8f0489bf1dc426f87a287fb21341fe8b8c99770b248108ea28f1f1e3c7364cb382de0052658c0d10296158a64fc5cb069a034c0884c878b960d4c3fe4c8186a63022363cb2d16662be42d186c698b72c0c5838afd03062bfa626cb33187f1b1c596465d87261972297c52f2109032e06580829847189c7eb4c0d8f020e5c4164bff95a239e45734bdb908a3bca20ec80909521c62150c41d202d00b60d6802d21f107a600a81e921d61e441504bd98c6e41fa5eac1e91d261b2a5e9c44d1777162c31a87958b1e1e542c54bb7a0a6445a5d5c1610cdd2e6635486a7037e107c0374b6b81aa181c2b1472f8e5e162a52dce9909f128de3c7879100290e961d28014844308841ee4a3380de184c15b821a8f2f1b2c1e08796810f1db45ae40858dbe0af411340838106021c0428014944f06042e78e72943f079436f9000942b0d4c2df8800939b17445e549b18f1a1e2c00a49af88c61e8a1fbc9d707ee2dda4d4c83d13e20f5a4cfc5c11881039646a858b0b1a03940748cdf226d15de5c08e790aee32ea00cc5cf009600620f7c19103dd25d68708c9e92e342348a884d321992416827861703ca2db45d5816b063522fe19f86ef12e5225601b80391af22882145c82b051620ba42fc6db0dc60152298c34f1899139e4218800897b0d344e343ab868e3022114c4d50ac10676395837510290336394881280ff12f42a84043994e1dfc27386bc807b3074170402d84ca08a2010c3e10ca1006629486f70919) (ReplayFast.packedGroup 6 0x2f2c53d8e190dc22b7c0ba8ae1024615442cc8bc715c5048e0ba8ae11c321b8456f86d515d210145358aef02461f6c5ba8dd48aa305d45708e1917961b8456f86d515d210145358aef024615444a18b9d206234c46d34a7b82ea2b8470c86e115be1b54574840514d62bbc091883910862bcc5738b750b4629ea5ebc28d12bd2f2e6ea8bcb17ae2ba2547c5a3151d2f5e5358aef06a605d457081231c32227c06f8adf1aba2b8a5e5ca6b15de05d457081231c322e5c44f835315ce2b7c06f85a30a1e2b8c5c7c28d12be0f7a54ac8410ee129ae70c8a638db60d4c5eb49e38b862f2a13bc5c3185d05d60918e190b96278c1a08a3f183e276460d8ae315de2b7c3438c0915ce2bcc0ba82771ac9278e70c889f15be38642f98a951bc22abc563832314ee172c09189e314c228947618353138a210441c8c1b15ce2bbc5798ae914d6298c287861f1aca328c3ba8777137e0dd41bb8dd711c63d4c4f08b8e9bc338646f085f31cdb3b440b04e5ba0a615a26f0ce191b770cd44ec85f30b963b2c8138d23079a35f2091cdbb15c2172c0918aef1bc23862091cdd50f3a36ec57085e11c32204457285cb06a6158460d81230ff936ee29f8e5b0c8e36ec7a34e5b9f822b9a719c44722f12f263738bc89c3338647194e3f8dce33d62e58cf49c67388451190b69c4718747174e2195d63a146ea4c818ba6320270fc6e717ad386685b83530b962b944048c829c2f036c0304d11833e34441424e0f83020ce41ed4dfd8b362b8a6f4c44f0b1537565798dbb900a2b926d3c80315e535965318812848318742c4824082eb18743108f1115c505460a881749a9f1b640408eea9a730b1c05e82e89a231f6c3ef872487fb3e4c34b8695033e0ff267fcd011fe23a3a2d7c5af20192eee22385b51775020e5db81b5018d00fe01f8083016d311e19e897288bf116c22f85508e7f1db483244df988e1cfa08dc67909bd035e3f1804c8107046c04140c38186020a063c0c7010503160628082816702cc04140a38146020a00ec01d01ad049600e81248037006c09240f3803603ca65ec4430b7a16422b9c0d10c0e15ca5b8c04b16e11d2607d8748993f2ccc5978e45163531e655b805515c91d264048749156e202439e805510162b925fcc17f1f95115e00f84568e931d243a3861a85230f7414883d697c70e4c1eb411f823e020a064cbb901920bca10ec5cf0b7a2cfc10e8b2496f706042e7866e93cf16d45f1463d89ae0f5c1ea814504de01ba148c2912225098e1318eb481c7039c071863c843b010c6c38b5c808708740218cbc89ef348c7ba421781a218042b140439d86085c0218c79043a172c64387f125c6202c6418b32842f3444021416181a60d3469190bb02c2085c6a7841f1b96279c17a421789ee35820b0cc9f069a172c6be8161042e45440794a0781a625b2021cc870086087438a8b7b16651c564048b32808708742e98353166601844e380db00862b6434390f7181220348f84043966608740308353138e2d2406d8ac116a2174c021871510d30b0433c83231e61010e599821d00c2036c56082c106a608745998061138e2d2422c8b51150a292402187158ee62a9a021c97d11c222ec0e883230e2a073c02189e110d107ce0e888bb11c225f410389e1039e010c0f9471583a20c8c7bf46c781a215a210ec7150d8e0874592835310862cfc2ce85971606276458a4715940e08745fc919d167e1c545fd895f127a25043638b2514922c548e68cff10722d7a67fccb51e9e04cc2f28c5305163144328815907c1281e63c8a068e2b1c545fcc8430d8d1c5638a821d164a2cfc67f8b151a722d246b28b5f17f21e6269cc21d0e2a33fc58a8ac11da22c0c59284051a962ccc402918099ff2b0463cc0db16651c5638a86c710722d7c10e8843167e2c9458a879917f22d24202889f16052fe636388391086460458a821d233a2cfc5af8b2509261b54146894b12be3a5a503c5f31b4d1c562f982d11b4d1b1e10e8b25150a281c36382fb06823b2c85a8fb3162a2d2458184051aca2d7c38a8ac109d63eec59f44eb8b3218842f2879917f625044af89bf105e0a2c791881711fa13aa38acd6516be1b1c1a090b516923ecc5818ecb162a101410e8b250b3229245038c790ba22cfc8c0919d0f322fec4a08b3312be26fc099880d1a822bba363cad9043a2c941a98ec3216a2c548e68b491aca3ecc5818599080a1b1c2e89041172e2b043718aa71a460c8c7ba80b901491b1e5af8b1514922cfc8c087990043188449e8bfb128231444af81331c160a2c010466b8582069469c421d99fe16fc6dd8c7317f2348c27b8d65043913de1a685bf211a1c543358d7c843b2c0c58a8dbb20922cfc2d184f70b7e2fe40a786d5169210145af8d2318e60d3436385590172087408a46c7928226fc4098e830d8d36ee66f8da7966620349714a5b803e113434f4a3f868216fc6de8b6f14b628fc6d34a5b8b7e2dbc2278dbd02de279218ad12307521b3c52d8315172536d61c483d29b4f44dc2c48e0e99ff1b8428d4ce98b7e3724669c809026132f60308b329907320c3fe4cb78e3e187a641c6e7231e18744068000970706fc1784b7b82621bfa588cef7167520d62e5800e82631ae422888050eba2c4437c8031100a1a845a391c7026220d43308e950bc2204c4df89c112fe)))) (q (q (ReplayFast.packedGroup 6 0xd9c78a4ca199422c0a653cb03008632866bd8b5c99230d9c00a8fe903c236aa63fc6e519c531ae07582491e2204d431a8014985f0e2c615c29105e12ece17a81bf17660bca545c0c1000e2a2a612cc7f0b7a111c7ff86d701d2162c27f9134983f060c59749d1885627425f6c29f24192dd677f8764941328247ec82e0941328245408ac305c22dd47198ab696eb348c79f8ea894a710245584a098b720b823c9c0eb1e7e31fc69144b5937e395443842ef98d230c434a881307ea0bba124c6370f2507ee170852a80cb16c46ef401b9022006c7b6806504922044529801b14463db200dc01b1412080c6b581fa887b031c08841ff887e103c7aa41958b7a012c1598d1902ee36f4750801480372dd425a88111412080c52987e70fca356400d859503fe1bdc23f804b032a0c9421e8f111a320acc750816500292dd65048d8704052ba642282bd15d12bb6197816695d314a46ed4a0994a621144088181141207fc2e28ae9132a37ac03682bb0a422fb4298821b06ce43f421e87e7064a0652504ca0915d32044213861d14a621143f180650e36008c3198631002a0ad443187d09413294c42287ed081207ea4cad0531f7d14ae406812280cb20442958f6d1412294c408852b1eda01944e6820280cb2044529852b1eda019418e81948a572044295876916ea10f4408842716fa2bb2295cc1f14a61c6c2958203108a26543e7452b9022109c61286470fd22ba40458c1f1022294c38d801b057a1f4c0bb80631ae214ac0fd84cf1af6336c8de84b50c76066c0b88db11c592ba64088ae9084d3096529859f0b5212d47cc81fa95d31c6c5298c1f0fe62dd44068ae9184a12d45f68a5313621b2422781c100292fb64088bec984b2044101832b0879307e52988110dbe2fb600d87e695db2034574caed0e462ba25baca5310222dd431f801b17da1f9c7b64bed94a61b6c7554bcb8c6a18dc00a4b7594a630e44d84a099412048a588c63b0c720052577c7d11cca1e6a032cd4714a6019467984b480cb191c0328a530dea1c6c41587691082401a573c061063a20342288a9185c2048a523c2bb20a526564ca88110e36294c5cb8f6d108a401c25a8a530a5207ec2d0881100361faa3f9c84513623f343f94a09901a109a4caca530e3621144ca844f0fe622140749142932b1c6c5299239110b211431a86370fe726c400a82b50fa10e0e19e83828f73113422787b8876726c43e9438381d630aa101c9951671038e39587231b6d01962b586211411006e8e3871b06420194548838300363db4193843d110a30e44d88203183a43c418b801503d64a7422586c9084e00c40714203910a0194548801b1eda0c9c21e838304061c6c8e38383110a0194548801b1eda0c9c21e8c391362449452383b307260c8425a882f18a6109c30e87f3030228264ca918c876743f41d98a088fe7372c3f99201057614842408e6a948f006c7b68383238e0c8442283b71b96480403283831522006c7b68327087a080c442c38300ca2a4400d8f6d064e10f419091c70e36221489389e900ce06446d789e9224e019c0c8829501d6291c1d982f0948f39949288cbd0e0126563918b3c910b019425a888500361f947b64885864201941c1801b1eda2a44193843d0b2a16842cd859f03f607fc5038dcb01a60e1c87e90c908320c5c2b4839320a62c44416485d88321592407c5cf18cd156e315885c896b2c8c3918b1e80370e0c8e38e39063a006c0b082488037210418e8fbb1d96056c00d880e870701945488321238e06541948f6d10823b3403291c7152206541948f6d10820c84612824883ff2c4c3918b0e83f72c043918afc80cb0c848e38fed169a2aac0328ac523420ca47b68e3910822c1c6128b1907a22efc4bb8b9d18162f1c58c8b290bba16642aa82d7125d019655591c700ca10f41938f6d1c720584420831d160e2c646b08b290b3207ea032d1c700ca3db40ff884516860e0c1c98c53105a2ca459b81ed243d0e0e89392130fc907fe8e3832103fe0a541b3915301ce26548788d73243e06045234367874e0ea400a4295a24a449a0ffc1ff238e1c6c1b38295197a187427f812523890d9e0ff80eb052b471c03282950ed213fc3f68a46852b471c28f871b024a1f3c011842683ff471c190806503fe080c61c89b11eda3fb438d829521e2307418b801503d64a742258b071eda0d9c6b58b4286cf0c848e381670932156c2134295960e2ca42d08c3913620c845a68393224a12d429091f30766372c58c85dd1941080e0f6842683ff2d6c5aa81ff2096449a0ffcb55238e0c845a680650e022c1c7b68aab1fda1c6c59485a103f62c6450380d3033207fc5f583f51eca109a0ffcb07165210cc4b78977178224846488cc903fe1da46c0846c83f72d545838b2908662d341e88203192207ec0ff8c6b1a49080e4be898318d224845f5820308d50196420831d1ac23b2c0328b3684930184213419599d62aea0b3c84521fa0f5c1ea817f057601ba092c6dd0a3e1f3a00dc37b07060cbc1d08c89062e006c1b38295032a0924442401b824a059c00d4125a45e059c092469d8b5a37a2108cd030422069c34e477f994e1dfc81e4a7b8dca008a535c6d90045250e3bf8bec8aa31b7c15e90070fa621146b8423f83022114298418f847e063a273c159105d05d619d84e68247) (q (ReplayFast.packedGroup 6 0x3b1c1368a1f06c62d1405386850d06214c42b889d119602820bacc3106de205c09b8d010982009c04188f505860b64142885910ee227444688cb151605d4960421d8b860dbc6388bfd00622d741928ad905860bac6188811102e17841ab82d125c602e41908861230206042588b25115e087472f48af8062170c65048618ac6172465345c398621e74680872d13ba0dbc725881711ea21840c688af025e33342e1818520a2231a457c02918623404396836f102e13044ee8e4b010623d4161885910ee02ec44e88af119624dc0d585c3015e0614961417598620e7c1b788171a0223d41618547017a24dc08c815502e92186618836f102e340426089dd1c96020c47a8c7105860bac013813710b221dc44e888d11962a2c2a380bd126e05d4050c3970732028482a41759d1e33140ba80a08e2b3b5c74745c386de0b0c1b08ccd05063b5a23ec5470be1088e5268a0b16f1061e37590068177098488f8186812b0d7c1b181551ec100c60188843017602542e187fb06a2015204ac031044602ea018c0bb18e20dbc23e80311082025459c886117fa1c541918ecb15a121860d28715906a2a7a04ac47d1c7e02ea018c47d1862340438d80310dce3c7c618836f102e178405d8c7105860bac05c8954806330c41b788170bc23404260871b1cb211f43ce80bb010623d463882c300361c1c04a8b2d13f6210439d82611d8e0bac1ca80b915a6159c0188be6812b30c4680801b0e0e0dbc40b84c11cb211f405d808305b202544f9887710b2232c4468715034a20d454e47158a7e23d4638836f05862a2c175447d98620dbc23e868d181e1c5490a447d98620dbc40b8d0109821c6c05d853f010631c4161847d13ee2ce459f89dd000a1bbc7ef447d88fa232443049558b96158a464c04306de30c405d8e4b11923cbc59748c9800a1bbc5398c9f10123914591486198620dbc464447d98620dbc05d847d10c223266ee8b2c90c3010c05d836f18e230c4680871b0daa1aa40cc82c305d6009c40b85eb098214fc04188f51c9627745ca885911862234545447d9672109636a8c86817730c41b7883100c21094430847d20e6232405d8b3e919321043b88b3888fb20c4618868d084a0dbc408847c90c310944188c3106de204458688610d1a11f2430cc3106de340438d806118e22c3c36a86a903322ff419090b510823232212c83100c230c42128c0f06a6210c3fc86db00851096421883100c20d4c85a82d1172e1b6c3718424906330c44308831108630c41a98b97216a1b6c5968c0f166520c66188831165a2cbc43088431f762e5c56786e71e7a2cca430c81121de3622418cb2f06de0b0c0c18679126e0ec45858b33106233cc54e483198e231a40d28f4105d505d603c8118810705d453480831512288c6188a8506de392c4aa8a708dfb20245384083810629c2348c6df200d020e041809598623404404801a810705d45348c7118620dbc1618a711a02205c38d85e1010629d400286910ac616543f485630b2a01d4039807100a60254027809900a20c9452e90a90b6629945368d4f0c420c3c32a8cb908e51a4605c82eb033220c2041cc3106de205c2f08d010e3605d45348a710fc61f9c1948a5514d6171443086fd01063f520bacc311b1214fc63885e514ea29c43488a8900c2273c05c85d102ea29e45e48dc900a905d62e88c711192295450d8321064629747ba8bf702e9273e29f806100ea01cc0388053009e01441b782c305ce0bac19085d1183636dc0d28a5511931b8c5cb469194e2179453a8c7106de0b0c34885330a8e29b41738dfb064a2972348c8c914aa0b0c1b78c311a021c6c3f18a710bca29d46388bfb126e273c05e82e705d60c940cc869114ba29e46fd8a6b14da1abc2cd8ece939f0b0c49b8c311a0201cc038804f11ea273c44d88c70232028466649cf858624dc52a8a13139e0144638836f115a061c5fe832514ba36ac4288685050a29f26d5c67d0d0629f653c8d4f14f9061e3488186919330c468087e300e601c402788f518e20dbc1618329009a0b9c7478cc5017a151c08c8937113a23240504da7856a21140c08da107b6017c1dc461980da01a430c406793d2019c78a4d818dbe008a6b2c6a71bde1d8a6a3c1e5044d0eee87883ba9a4b16e41244ce984e2051c0374c1f9da20184599849300c2307a1dec49319d21b840308c810779307e5968c1f166d33a61a38e36984f015455b4b578a46106c24749e58dda309a4d5c8091d4921be0698bb282cb359c6b78dbd02ca13ec4f2468b90860b821d6c35301bd04c6021847b0262321c41f41318eda04c43458b2316ae0eb4168886f25c10eb623d83ad1f391a2e3b6853f13562d6c937847b0ed216fc3458e7f172e0d4c7588f4318362a3c7bb4131826233a46a341318eda2c8c5ab8dc902622cc25abc53f0eda26ac5ad847b0b2a174c2e88e7f1d623d0c2878a8f07be2f5c7bb486f901a351a153c2a70e6a21ba4d5c8051a8d11ee23d8805166211ec4028f1a88f711ec3b6804288f711ec7e08b3c88f7351c93786d51eee2d6c3718d2516021d74018864716ae178423d89aa96af2d5c5478b1301b620349704d5d8b8641026a3cb330eda2cc2692c6e124dd296e36a8a5a9a332b447588b7c99d7101473d4ce38daa1a9a13fc76d04fd329e19c8ca7164a359c78884fb19b7) (ReplayFast.packedGroup 6 0x1c437e8a0301ae36dc0418199012e026410286db150a04c438e87a71336375c130420580a2014c038807300ea013c06b8db70106066437e8a03040a22ec6348261a1463e9a102c0830332025c049820903960c843fe859500a2014c038807300ea013c06b8db70106066437e8a030126026436786cb08561da4102846d13aa2992102c0970132246c48e8c691336428c3d58a8d01da2a1206bc08303321bf404b80930132035c53284a915121b541028a850262170c7c282090642072c3fe86cf0b2a10ac2eb8c6e840b12a4544851b0106066418e8a5901ae0984102451b8642210485a4205863a1b540fb8097012608140e5854d0ec909860768a8d117600c413044a981060664028807500a601cc02780710dfa280c04b809309522a143b68c6f133622f47c282091ce20c8419381cb07260c5c52e44a98fce1b4c041832106520c9c52c8a5d037e06dc61c861b136233843a886c9154a1a9c17983ed0189035e25481f70106194c28d86d70d9e3a2c3b489b10f1a07bc35a8a6d151225ac3868a71101a2984416839301ae2bb452c470d9a5a29d235ac0f1183229c228dc6d70b9a3b7c53a8d2f0a3629b2329c199150a1b5c04b80930d9e1b240e587690412170e4d18c6e8953111c536815f14d2124c62f8a888553025c0498f8504120c8419381cb055229720afc5c92295038e19481a5053232147c2408381062a242548ed314b1020e7d386fd09522964028807500a601cc02780711406038c0af80830a9b1b6c263c8411429020e37e809701322a1409887a9010626620afca59098e29d437e8a6d02be1b6c2a6415f8dfa2964028807500a601cc02780711406038c2638a7514da057c6438a688a9b014403a805300e6013c0388a031a662a12263c05100ea014c039804f00e21bf450180e3012e02644e68a8502621ea44cd8dd71b3a3ee453c415f8b2e17944f5815e8107020c13040e380ea01cc0388053009e1c6c45280e2895312a4544905f0dfa12a4544805100ea014c039804f00e2280c04b8099069a2754069831d14ca29a454281310f56266c6eb8f5914f21b547c644a989521f92260c38b244912a63f38321064e297417a847d830a29d40aa812f14da0d64532412f8b4e04ba084d0fd0c0604220c2c5a50b52167c534818514c90d8e2ca8a75256a18842df8a6c84c3098453042a986ce0c5a130c80d14e1095e0d2809701260822126c73d0d6a1e144048719098e12a47a6418588fe29b20baca750b461674534854d14d905562cd812f81a629a208cc27d055103f683b8650817705ec334878723e502561a28da080f30adc037404d8ebe1d4c96640298b8a16e412640078062170c0038a4d012a00a404188f518620dbc680881704c2130407e804d1d1e061403c81f7034a1cec3868095005230c4680836f102e130413080831a060b0c168893705c23ce43294079986234041b78817098202540148083058602ec03c8936809b02540148c311a020dbc40b84c104c2020c00380fd10b223bc446803118e20b0c1ca804d01760cb417389370a8e348207ec0310b862d7447a8c7106de204416182d106ae049c2f5812f1ca22d041b08321108a06041c98fa0800f02540cc803111ea31c4618836f05860b4440b8363000e17ac0978e5101fa0d84190826d07260af444b88571656360478a884b163a35ec57d4007986234041b78817098202541308029010623d41618859113a095c00281f7017624dc03c8007030a05d41af4079812a30c4680826106de205c2608083005221dc4658873115a216444e88f5058606ac68e92c1015e046403c81550e29095e04a8029186234041b78817098209840418859113a340c1b188f505860b443238845030203f405d8257126e09b429883931d1e33140c280af0be2046403b8f3886c7170c599803106ae0b449718c311a020dbc04a83630d1a37721b1cb330e3606645a48a6b0d510a1619b8d4684af0b0c0418095005230c41b788171a02130405d893704c2191c638847d05cd03f604a8c311a0209841b78817098200a42e1808318e20b0c7e1832905ce394439d847d01f904de085810f0b9e348a053c1811b4202862908e650fae399c02f87b0812b31c4161836f05d6009c2e1808311ea30c46808817098204dc050868d050a029c42c873b113a24dc386809481fb30c4680803111ea0b0c49b804d0e1a3a3a053cc7105860dbc1758c31102e04dc6808bfd006223d412b8ec706c605540538119113623b407e839510a503f663882c306de0bac6188817026e23d4680825706c6029c7638155115e046444c85e507261cac10e8bfd01060b44194826d112e0e4c43085e50a7e0e4c4088b3d1472287c4eb80fd21aa3afc959489785a20ca41368325112d22be63882c306de0bac47a8c311a02095c1b180a71d8e055440b81371dcd225e11f8ad090c30af442bc8451c1d214e026832c850b31c4161836f05d630c440b81371a02020c47a854701520a1412b8ec706c6055477342858152151c09b84c1004e3b02050cc7105860dbc1758c31102e04dc01380a10a8e02a40608c3106de205c68084c1010623d41618887111a225c42c82571d8e05d61b183990231028616189371862340400d870718e20dbc1758817026e130410e802717fa170c018808311ea0b440ba8b4b147a1cec194925f04ae))) (q (q (ReplayFast.packedGroup 6 0x260c4a88261145a16ac51a430f83063ab452842a99452167475e42618ad6166481f40998132292451e86b114321bfc6b1872d1902294204cca3d0cf21bcc37a8a29143206945df88411fa1008e35887e3004628d204bcacb0b362b32049cb9f157101d659980ed166901ce0bb8d4d1ce501c696f882a80a72a3c5644051879608b411781df21b1013e35583ed176100ce2f68eae801f0aa40498a8904c2024c54485cb006629541aa8c93151a01c4039805100ea013c02982a9061e003c400890f0dde0cc2007c0931512172c0198a55012e29b4038807300a201d4027805305520c3c007884301322a1204bc093151201c4039805100ea013c02982a9061e00cc52a8c93151a025c2db8867001e0cc66db81831509025e6498a8d006629540498a8906a2025c6798a84812f29d40498a8900e201cc0288075009e014c154830f0066295404b81830ede29e46ad8e7514ca0d8c4ce8ba4855300cc52a809315120cc452e84550ba2024c544803314aa0cc452e82a914da29d432e8c5286630aa4536803314aa024c54486e314e22034530832b172e29d2154c093151216fc0498a89006616ec52a409381261f9a12bc6031f8d086615e8218843b012c1a78181144e422c0b6816b132a0adc7784219869e2072102c181066e173c3788a270096397c6dc80e716ae01bc0a381492196005428e8ea116f506e607590d517a23c4427d8366830b0cc410c4093812629d4190803314aa061452c832514ba1f942ca859f0b5216945368a6514d203ac50b8b6f009610fc21e4185812629d40198a55008235ac5324175872643f42938165182e19ca0b2c4d71b2e20b20aac7591a8904be38f8f2a82131bac64d409381261f9206bc0d31a9206e488740938b2a0c840198a55012629b406b8a650b4e29a46358a5d064a2964097908d16d6180c63d40d78066295406b8a5d064a010452c40d7812629b40198a5500963cfa049c595064200cc52a856b0b3616845348a650082012c0c08a2714b2045419280d114ba039c04980d70212414c648851d1b1504260198a550096289c0c0811501a2024c89e40d7812602c40ee80d700de216c29188ff091e1b9474340d7856e48aa049c419081e01bc0588083856e0774915403380662a240418329064e296452e809314da035c2ca859b0b42167c0aa8a6914ca29d40848dcc81f336cc63340d780661f94544409380662a243f280331512020c1938a5d0652296423e8185096229d2041c0331f0501961c590d680673e9c038807300a201d4027805301060c3c4088065150a035c52c8033183e060c25e8a78806700cc5368065150a01c4039805100ea013c0298083061e299404980999c8a29d2049c07100e6014403a804f00a60c3c219809301321dbc637899b14e2247403086a107ea11a2019cfd9006622f40b2891d01ae29640328a8500e201cc0288075009e014c041830f102207dc04980990ede060c53c8d5b14ca03e4415846d0c3a29c4215901b00c1059606b8a5900e201cc0288075009e014c041830f012e024c1908335041a074452e40f994ca348c0ba403380ca2a14038807300a201d4027805301060c3c04b80990065035e0328a8500e201cc0288075009e014c041830f012e026406b8033933600ca06bc1f701f2348c532807100e6014403a804f00a6020c18788bd123a0aa452e821d01ae29a403082051b7a3f646b78f1716dd035e0328a8501ae29e4038807300a201d4027805301060c3c45e82a914ba03e410e83410ffa2474532816514da095c239859d14e9095e2d58a7082cb22f41548a5d01f208740fb8d2302c9087648e80830b2a16fc7c740f98ba6019454280d714f21bb407c8199043a266c45e82a914ba0cec4de421d950a025c04c8d8d0f5903e60328a8501ae29e43768097013203e445d88bd043a266c53087ab101604c207ccbad1f09035e038807300a201d4027805301060c3c04b8099034a1cb406b8c5680cb2104041806501f238e412b8bc71f1d095e038807300a201d4027805300ca296448d8923000e219453082a914ba0cec76e83a1062e36dc0e58256855301c4039805100ea013c0298083061e025c0498323210103e62ca8a8300e201cc0288075009e014c041830f0b2a48fc52e81d114b20b041918841012e024c532820d11722f045c0830d01b203e4536858f0fee10ac3738c8f1b6d03e642085991161019603285951bbd019671c8eb700e201cc0288075009e014c041830f1b6e19e407c8a5d03a2299403282a881f32104408807100e6014403a804f00a6020c1878be71dba48fc3798db70b2a299433c84a9074201945368473055210cc48c81cb196a2f3406c8a710b02187407c406580ca0982254c07100e6014403a804f00a6020c1878edd1b6e19e44208be70de6299491f8595203a072c89382a994da11cc2198c55123109860308a70840b29b42cc847281c7210476640d798d2427a041cfa700a2014c038807300ea013c06b8db7040a2a2404181990dfa280c04b809301c6428c52c897910ca3e141048321064e072c52e831713d20aa41c98a6d1ce235ec54290e514c9081637e805100a601c40398075009e035c6db808303320814028807500a601cc02780711406025c04c8f85117622f4634899b21462a340768a8502621c743d3420580a201d40298073009e) (ReplayFast.packedGroup 6 0x2aac01d8e330bee120455190fd03062e0c55040f98a5237ac6d38bca80ef06040208345107a03e4617403b80822a7201cc181101d00c6020834501a6207c17a827112ea2a72011c031149a00e403b8023007628841938041143100ee011803b0072281c6e6827112ea28d2011c077064200e40188a4d0046290450e8329064a2864510821f8dca25ca105cbcf0ce900e65148031149a087c5148039147200ec1058a1d1a7e28a403b8321007600e451c85ad041628745b586030302034c6be8c7b1a45082e0188a4d007228e41058a190fce00ec2d68031149a0c946358a20843f35ec518420d8c6a1a72105c0311da629320f6c337120900ee01d8a19145a00c452680231482102451480372075037e61c89b122290266460861a807728b40188a4d207600c45268023148201dc1938329144200ec50e407780623fca01dc1ed146900e60188d6b149900de3728035888e16f43974031806e00c4518803b196a00d451c80391e9e28b201ac023148200d451486e1172d00ee0118a41006a28a43708b971472008c520803514521b8401d8a1d068e30a44ec8099145900ee0188a31147218840118a41006a28a4370803b007228b42cb850712a6239c03b908717d20c8444a4077801e28b449e8031146214cc2cb8d850c4225744dc8077139200ec52885e50f3219141ef88170ca212dc1314099806228c401d859712ba210441c8a4914a217943228d2d0f3e0f7a01cc023148200d45f08a28806b00c45188035007216744e28a38807300c4518803908b200dc01d8099147218843594099938a00d201cc0350046290452486db19e900d60188a31006a00ec5168599013200e451e4099806228c451685990046290436a835301c62e5c5248a390a1e008c52086d5145a00c4518908714a217945c74039880a11ac48c8cb504c100c60118a41013200c451e8039006a00dc51f85bf1ac2288450e82c10416286419180de84171b8c5d340df834a237a04ccead066a29440118a41113e28a451a8809006228f4396879d108628e452281311a0e19ec507899905de28b2018c031004628fc5204031946a02641a3880514a202641908a1d112a2384018852a8133008c52086d501bd008e0118a3104160aa401c803b01321a0433c8a45147a1d2410686bd0ed21dbc52486e719ca1f443fc821f1d6e279479986a70d5249ac4db87188133082c1548023146213944be8c69041a0924187809914290c3e12484e5041a28f44c288e71306248410582a9004628c41988e31061e28a2198c321067e2252187c0231462082c1548035007630b43fd8a2d0b2a3e6a124c20b061e2872106c0231462082c154820d1ac22872106c98511ce082c154820d1442225419083231c4e2862106c20b0552008c7b88a308417293401c8037049228841058a4908aa1f9c4c28325064e239c50e8a19062201045128a2905ee1024516420b849228841058a390fce0c941938a1d143201046b58a2884170924510820b055200e401b820d11ca0c4451287e706420c941938a1d14320dec60a420d855200e401a803b188626046318c8f0d7a291451e87690e7a1f543e782a30dd62864193820c8417008c51885b9049228841548039006a00ec28185270a5228a41a08c43123e2604198846d08d2318c64785a707ea291451e8a2d0e7a454482986ad143a3d7c0cc8325041628621a0ca21007200dc4728311144a1f9c192832703020df450e8cad14310cc601a803b123e11b423485a707ea1584516424984921f92147c33d142d09262ca802314620cc451485a90b4e28e45168f11049218d414743318b2a008c51887e706420cc451c8d59145a359c2218cda86630c840118a3101d60aa44f3828f02f218dc089867508f21642147c02314620aa400a836722820a3c70742a9804628c401c8037055229341b18a1d097a12a451e876f08aa0d044c2832111ce1f94416882b0b2a0e4c30e833114322fc451283111442307488c8e4f01e248ca198c327066112a61b18a1d055229340118a31095212f441e818314a112f61b18a1d055229340118a3114922114254ca391ad63564514847f145911f61a18bef0dd606f41c489ec86c70aa4526802314620d0419083250652288450c9061144a0d8c528800712fa1154524884514720aa45268039007635643f28c8f145a16542d48a3d145211ce378900c88ab00e401d85da86c70aa45268023146220f451c8d591ad628b40dc8a2886833fcc154c2a9066b210452442a9855228f40c1883914a10aa618782a90d16048c4068a348663449c510430f8d62385c51a42a9804603ec5184023946a008c52682a91b0e28e2154c2a9004629342b58d7b207628a42e08a2c85533fe41548779061d0aa61548a49004629346bd8a290a5220ac30e8dea8553008c526856b030640ec51e8a2d114235ec51440238552008c5cb42a9807200ec154894f1302318c187c80914890aa651c86210d62018401b803b0b0216745148e3906a6201452489c714a2060c51e40238d6200e401b803b004629341548a3d0cf2323c4be898318d225441878a490de628a41308a2d146a15143508a390b3a18842c0430f85520c3c51e42a98046293401c803b0dce1bb45248a29066228e42ce82a912322f0465a86bb0fb63ba2198c023149a1bb451486e7149200e401d876f0d7a)) (q (ReplayFast.packedGroup 6 0x19b45994091812203b43f1807506322c2c09481f701f62cb44f98351107230248438807100606ec37c8123166211ec6e28b2f15f23d6438e8a7f12de31a458d8987133216dc3888baf165612cc11b82350a1e179c35987a681230c64094809121dd0c6663286f5166617cc59780fb165a060c18c4047808e21b427243078c3a35d2094c129161620d40948b0b060e0c6618c8b36860f04a458583070be62cba183cb3301f60a9e0c18b2c825303ec596812916560d547218af9060e2adc84a8df71ac22cbc1538b32860f03ec59683551c862be420281291656168c1838b370a7e27cc626890f0b7e2c6c1d89167004213aa1aaceed060e2cdc0948b2b01f62cb43968355165e426c1de43558dc60d544d08b1a86ab0d541dec77315f10d560948b2b0b2e0c1c29f80fb187d0c1e41c877315f21f8c03a8129165603ec5968c3d208a2cbc153c307163504a62e88091106e410a048c091166617441aa80fb165a2cdc0c19039165d03ee07d87711072210c27090ef165621045998b3709262be4287880b166204c465b40fb8c9a0ef407d877110862cac3fd86270c4a1384585864d068e0ef46ad8af90b462104599850f024620e48778b3713e62a746918f690dda132428489bf138226e44e189271282369447989650cae0fec153817309020dcc0948e111ade2b3a1fdcda50b46143c39983fb0802130c68384968ff71dc43268347077a210459985bf18363be21dec77109c221041de877110863a9458d883909c243bc5858b2b10822ccc59b8af9193e355436a8bd68c9b048c3b88839108613848778b0b16562cdc55b8d89106226fc4dc894b1282193458d8ea50762165c7a7832b051631442ad8f890d691936326877102462adc42089a100a919363b888410dde31e2270c7711082321c377864d1016048c2708c268c9b1dc44218b2b108220e42498b37190e1b5464f8b2f15f22cc432687f996622cac59981310e3e24fa3b8c7e30ff21dc459747f9966a0d4c5e387fb0ff217443738ea519522cca3b8c771166920764038c78901f1c7479041d789ca22cc0eb47ff82f23534086424d8da609323fbc9f11a4d1fb648a84e48ca305bc5fa464d933625fc41244f58bd61942270c5cb069a21ba130c06d09e907f62b3841f21f9079e06983330b662eca09cc1e723b1000e0c486810ede04e468d8003131626244bf899920b906263b784e1105504e63b787ed1a36000c4c68989138226643f288130f46193413040038e762fcc0ae84e5116612f449685090ede3a040ea8003137e27044bf8da51a161f9c3d282fd031207f40eb4003902a204c09c8255096612a400184948fdb1cec3b78931105613240ae90128e771a043b78e7104fa0a0c39d83ce8f532ac46808ade8f3f162c22790ce810f04c40434783811a0cdc1b38c4a8b5b04e42d6476596b22afc1928ad68ea7006c4094087810e2d623a4c363120d1cfe395872909011cee8b989988e2b3a9c554905b15b51c361a38013183d1bfe28d848084471324240400f801e088a37ec00f1d69084600782108047008c0079034896b008c00784b487fb003c01183fc83e7008c0f946f38046003c480402180460082275c00f09d50fde007802307ed1bb6011800f18451b86011800f20651b5e007890286d7003c011836a8d87003c3ff46b5801e34da359c00f17151a8600780231dc91a7600780231c0518b600780230c59197600780230e7d041600780230209194e01190468c43008c0078c7c86f3003c1bc41a38046003c0d141938046064a30cc00f172910d600784348c07008c3c145f180463ce22edc00f1e95175e0118f928ba7008c00789d68b87003c0118ed48b5b003c2f8459d8046003c7ee43e180460f822c7c0231a810036011800c8a9b008c42645458046214228dc023170d1426011800f16ed1396011800f10fd1326007802310f512f6011800f10a912e6011800f10e901ee011800f00f50176007805c896f003c43944a9801e2e32240c00f1a0511e6007802310e111ae6bb88fc87a3428c5a68b191fda0f4434c441d8e32132420e44699696428c5ac44558dba2eea1f9d05320590d8e5068af086831bdc242433f9016463a07cc1810b7a03e4633433582ee03a4087433197c620ba187c0c52546043a178c16f13a50afe06282f2855341f459242978b92098e069881f10ba43f2130c4b9009101de73c880715c900c601887e680773f3c56e40318076207c018403b80ee00c6018832700761b0a03bc031064e0e1c4ba8ace807706042e782630076207c42d90fc8077098c0188327007621145658acf04c206042e782a921fa01dc71982971bcd0aa629185f70cdd0a5e2e78181068a0bc417981bf036e031430d840d087e148c1f984c90cdd098e01883270492025c3178ace84c3317c566403b80620c9c2e783450302092401d8ad918ce03e404bc0970fc90926069881f070e443a01dc0310f3a092419383450b9e01dc0c08041007643f429186770bee2b3a01dc03b05220afc1eb829702de36a427886310c3219da124c5cf030201041a286750fda148c87e8c2a80770f7413782be806301041a2803115321f942ca859b0b4a2a6c54f818100ee2aac1248c67154e00ec719862f154619bc0c18523154243f4284424980820d143f2859500622a642cd8a9b0b4a2a7c07c8aa700ee) (ReplayFast.packedGroup 6 0x3d4049834718522ee41a584930342338c3558d6512b2135c2ef8a5f0166297c25181f922a602240f787968343056c36a8347177230a440682670342336426983ed21fa01bc678869e84cf2ee42ef8f8d037e186c035841514be02ce05982bf079a3ed207ac1fb1d4a2034091815b1356098c8ce924f1e924b7c07a8ea5101a048c13180548307060c131c1fb13563a940ad880d063a048c6228ae683f7098c0fd41839356060a0fdc013012626ac92781fb06a235fc8ce871f101a048c6808f4925be03d4181919e8307060c8c642619afe0b820c1cea50a5646740c1919f1d4a1ae4927813110220b8413083470aea26647008263183e3414299861284c346740c1919f1d4a1ae4927867b02621cb440882e104c20d1c2ba92df1ce226641c98e01203a07ac50280b904c6307c6828663171234ea131c0db1d4909860988b7c848710146028f788407231428441dd817a02fc37f41ad83f6004a0cbc80d0025044606392a30221024630789f8810700b43f1826304d500b6048859f0b2a1f8c5b18a9f010600b42b041458ed23252016c7e316c600b45b4841900de0344048859f0b2a2a7c0418562805b16545b487e316c602442cf8a9f010631040258263145e051490985630ac20fd420780c7035a00b4404880b04863a940cb81dd17fd00b659c8a9f0fc62cf400d867b04060cec01642038396077c0ee8b3b15a2295c16083250af1051640280910b3e2caa041c34f0fc602442cf8b63053216545b487e316c605141318a2f0122167c15b808304060cec025852f011a03ec09d4203967e0adc036804b0dca452c63f82931096058443c8b3915a2099c0d6827303960fd4207855f05820c940398111002a0364222830d091a238427684f318d21c64957408396d2012c2ca86f701060c8c03140838122167c5b487e30dee36e459c804b057209cc0cc82190322072c15b859516c6098c5178b3b0cf20ec4909826104060fd4207855f0d32020c088896f15a20c4c44b80d92385080e59d8b391eaa10ac647897d18d22ef440482028763200c41d879515dd0cee53d8b2a85731bdc15c822e85334384595414581a2051472f42638122167c5b4826300822a7a131c7e316c62da40fb826300622da2048c7e316d2024414c8031145d0c8e222851f09190bbe0688563028a0d3c72f42a59df62ca214cc9691599098e2ca908d066621bc0698dcb12da28142b2814b0366106403740918fc62d8c5b485950122098c517409181223b4c54d426b9da628ba119c7ed0871020e19e811101064a72048c0911635085e025833d01f600540f0816100de106424784cf0ac102463f18b6900960cf45b18595042e29ec62e80fb012200540f9c0e716e103ee025833d01f601bc04d840f02c2077494e843c82c308ac135822c81f7106428b848e81231f8c5b48a7b00960cf40bb8c5d002901d619e8e5e80271f8c15280751666004c0b08b2b01f62cb41778b0b01222adc8249041068e11d438683b10b2a2cbc4cb8af881230a945998161165602444e68b2e81230a6409187e3054a01d459b836f01222a7407d8b2d02c22cac0f98233159d0bbe3f18075166e2ccc14c812302c22cac0488a9d01f62cb44f18d5d0d0e2cbc55b8acf06de07ca152c79d0532058459580911db631e2009c1611656210c71281611656024454e80fb165a2adc0d282ef1666004c46c8b9d01f62cb44e28b971c722c2c36d8af91f2e2cba009c2a5166e0bbc599829902460b0c0488a9d01f62cb40d2836902c22cac5e282eb064202e400984f685df0a6409180910f3a0152152c3690532048c0b08b2b01222a7407d8b2d0fc601d41c58803156e2cc40d28d9d12f223745fe83210ba230220f9c1a505820c8c1728de318e21ce40f942999016201c0b08b2b01f6109c14c8ab7068e0dec6ae904920820bcc38683b10b2a0ed214ccb31044703ec5968807166e024454e81611656088c599829912de2f044e68b2f1aae342c56781cb0676439a111c0fb165a201c59b835701222a744f9876d1b3a10c44b78b9d18d2261c4e08999175e09fc6ca8e4b079e38042598377054a137424088c3124a08ec0058494837717a42f5822282c30584599812914462c2a0b0c0910f3a058463c80fb165a06ec59b8183165e227c0dd8b3702522c2c57c880b05dd058607d8b2d03762cdc0c18b2f02522c2c1a389d9012203ec59681bb166e060c5978129161636ec0b043bd933230c430c8e5309910d563ba850885df03ec596872d0f3a191c59887f91a6619ec4cc82ef163506ee0948b0b1072200c4038b31024606ec63985b11a662c6a0ddc64701220b82094c1bb02522b3c4038123072a200c3f180751ce22cc20ddc129159e03ec596853f0c8e024454e8b3721de06ec58d83b11d4a165c1de8b3306aa1cb455b86450cd620ac274802109bd0ef60dd8b1b0b2e191c29f83b1166e43bc0948acf01f62cb40108e391bda1e621aacb370a7e191c87780fb165a2ccc60f8a8f15f106ee59b853f0c8e43bc07d8b2d1a562ccc0c18a8f03750c6639281f283772be444f8b2e825304a40dd8b3701f62cb42df8a3f17be2cbc0c18eec837746c4094c2fb0c8e1f8c58d8ea502522be40dd900900e906ee07d8b2d080a165c29f864713e62cdc87789b309d63134597831d156d04a607d8b2d20322cbc6408b370306))))) (q (q (q (ReplayFast.packedGroup 6 0x26a41c085190a462b9457c8055056200546928d7b163503ee0098b3500ca2adc1e880fb064a0ca459b8acf153a20f41b3818107460de42788482874720f4302860b13ea18241c68a3286f3060421c8672837f0e8c1d241558e6e12a2032c1f300262cd43f28b3702aa01941c583790761055659b883d0716004c59a8155104e0f94585843d0fc905560aa880300262cd44118273186e1d843f284d50b2a0fbc2b08b0a82ab13040df815500d6186a0aac06f13ea055223ac2950b7a110c5b7443d80262cd42d283ef165507ce1e88013166a0c8407d81f3087a2c2c23a8a9d064e2b3c0c080d30b8a21bc5038d7d202a09c48648d2321fa414c70285231aa511d607d81f3087a035c58544518302171412b91e0888b102457c443d81f607cc1f782cc87f73da426486c287df004c59a859b0b4e2c6c1ac8af8859b004c78641f381f6004c59a8b2b03e62a741938acf059a0fbc6ac8b0a87df004c59a80d3140e49040c889e9077b020c3f242cd80262cd459580fb064235641f78b0a83e707cc1de42a780262cd46b58b2a83e7010407dc013166a2adc1948325153a0fec1668acf077a172417781f301f62ccc10b86e50de20a9c59742178b920bbc0f9821681f7172437b80fa83e705dc0f943bd9656004c59a8d6b15f10b360098b35064a2b3c1908329153a0b341fd42df8d2e0b7c40a42cd8872109458d8013166a0ef45978d7b15f2081444782cc877b109458d8013166a07941de85c50302012c37282ef10b6058403744398c3a20ac4178393047e2ccc3b78eeb165d10962e28c6a87f7004c59a8325159e0ca454e8b0b07f603ac09a8425084f2f2c64e442580262cd4202cd591655100615e8da087f72c2c58d801318be2cd21f7c013166a33ec43743d18026213a1decd7b15f10d661ac8030876b1bc42d743b190922c2a1d6c013166a169440f8b0a86f3004c59a85a700622be21b9c34f0186042a1a9c6a90e2e1b221a6c5c920190d2e4d88fa485330e9c1ec422382da2eaa06dc34b0b960d341a987f11812210406d86ef2072379a06dc0db155a0d2c2e5822306e6202c14c437386a6088c36a8ad301b62ab41a5889f15922a4c4e28ad1069a210456c8ad70262203a111c0db155a0d3442080550246202c1a683530fe20d2c06d8aad1082172c6048de715ae320c11140db8696036c5674353990e0d2a1a6cec306972b2c029803a826725844df81330c9e204c40b858f09760de219dc75f1ee50ace03d88d081f703ec1598014863b0d3c7344167865e149c290836702cd0c363ab89f4857f0af410d42b987a61f141eb40cd8bd2033213bc053161509862a2892883431b540d041fb82f2039c08941ad803a4a8a094c2e911a6236c4838c0b0d1e155a029cfc1035a014c13b853f02520184406831d02460b8445f82be835b06b4059882b03f604c20d6c53f034228fc029c53f04ee04a4406812300c2014c18e826080a714fc0d6805304ee04a4404880d0246018436a85e5102204c415c8ce31e06252441689c1072a36945648ad91a0e2b5a15cc30d016614fc02982770252018436a880d02460ae413b830d0c4a02cc30e853f035a014c09488090262018436a88111bfe2034091834b0f82296c34f8cd9089e177c716801504f228ec5be89df15922b5c8f283bd1a0d0c3613b8129101220349584053802606b413b853f0bca01844068123061a0cec18e8809026228ec5be8052867714fc030880d02460c3419d81ad04ee17941a6885f06a62b245478ad886a739e41d680b2869b20341308122867706b413b85e515622a3c1708d7f15810c36569853f101a048c0308e7901660c3455d82e110be2682186c80d00c20c7440491f88573268417041ad8a7e068429f87730572204460f81ac85731dcc18e81ac84ef14fc0d0889f03f60d4c13b8e1f057202cc7928b3c84ef0ae40598b3d15f62ce413b8a631e4909de29f80611676263c13b42b99a560ae44088b47002628fc4068d1902450ae62df83530a7e306c0d04293863a068213bcb1d016626ca0fcc3730b8507c60c188050025060e0c181f904ee17340c1877303f209dc18e81f083f307e4009880d03060c3460f92548307004c14981f903062d34030880d02460cec56282c3057e46844048a3f0bba0ae219dcedb03f2018418e818314cd0a4e56e82930ba216fc009880d0912048a186c18303f22cdc15fc80908a10a4e13b82930b762aaa149c19705250ae65a68b5b1fda3e541e84293852607dc13b829986a6048c168868b10be2002149c27715ba07e40c18ac5069a0c743fe8b37052617744048fd917b90a4e0fc880d02460b2418e88090b8d09de0fc81a084d731d4264851283f7202400941f9830607e463286f519a6004a0fcc1fb1d96098c0fc426789f60c6c0b7807c84c7036c00941fb9556172c0c18b4d15ba07ec5aa81d11d8621045af8c8b12fa2cdc06d8869158907ee7368ec303f31a2c26241f185c2065c5794183802607c40fc8c8703061b9c36a919a83f316ac13b41f180c21b545cb806103062a545af8b43165220246998b5a8307060c37384c68307060c67b86d50759068603080128307124c2d88dc91a4610942568bc706a6138c676411b92fa266464a8e3502361534746415b832207c207ac3ef0d4d02ce408861d135607ec13181831d4a056c40686d51bfe) (q (ReplayFast.packedGroup 6 0x436c16181308bcf04c416180b28bbf201c15345dd8b2a36f40c145db867a1e3463b45d5868e168c32081a086db235c2ed84a90baa0db40cf86028bab02fc4a088d70aae1a4c1b645d181b203ac7a781968b9b1a342e5c3b1094515ce2e48c6087e30a4c38f826285e315cc45a4213847e13120b1c16302d639cc178816302d205bc0b5808b04260d3c802810f0b961d7c1f88149093e137a2e5cf5b0d4e08547b143f1857a1d7c3d78353869e0f740a3810e84270bc4044808b06a6084c77186cf0d960fc49148d910e2e1e5a1a9c04f06a630d2109c213042a40121a5c07d06950a6e4f4829b224d0ab62db8c9c82330464156426587420992001c71f0005004e7168012823f047c00945c78bfa004a08ec11d0025170e31d80128b7f18cc00945bb8c62004a2dbc62f002513a62fd8012894317e4009449b8bee004a1fec5f500250f1e31c801284ab126c00941bb8942004a097c71f0ed6143c3d1899913121cec415862712b6266c48e84e903aa04bc12a81bb0c3d007e00f844d0c850596267816486d70b0c1b5421d8b920872028c3c700a10dc64c883fc84cb0ce413241f986e207e2053c845014d037e36e80de8b6301ac5fc45af8b6625c2072c5b301c916ae3918b7283bb1bac8144027804e0772033c33300cd12162e78484832b1bdc0ca40b58de202d2031c6e500c500ae01586e08b3f482c0d743a386ce0e8a177c5c905dd0c8e36e83228b2f1b94623458f865e454a092c78b024915e602f863c8ae717242b945658b82216a297c6f11b7114ae1a18c7a81031b6404042af80da0aba28bc60d149d144e83781968a233c2c0d0450da4be03b227fcefd029d13ee619829289ef440c15344f3a4120a4a229c453024513c692d82a689d3144417944e396ce09da238c3ed08e109b613683508823104480844e1936218fa26fc5df00250cf6588801286371bdc3788a8083c332745e581e101d60cf418d44dd8bca2a3a26bc2b50fa5010e9518042862f0c5c197833705c100060008f34898f00043b244c580021c52261c00123251306000874886c700041b1400f8002003a014c001005111a600084688977000480744b380024292256c00121e5129e0009036894700047b6449780023daa24ac001094d071600081c48927000492c44898002478a241c00121d111ee0008be487570004673438b800217521a8c00115510d1e0008b4085e70004505429380022d6213bc00115b5098e0008b5c83e3000442341af80022d820d0c0011609065e0008b26830700045b1414f80022c5a098c0011585048e0008b52820f000437d40ed80022d2a071c0010e09036e0008700816f06bc913403d826a0e9c01e40b3859a0a9a030c28b0d69014e61887528087030c05b40018002098c00082930762060c029804316123f045868d2d0262202413b40438306010c0298197024611ec51f80db16fa398c09840438002010c0d0814e8087010c030818300a63f045868b09002620246998b1280c300041a3883907560e2c61d8c2f020e0bca000c197016607c4030805301c6210c0008c3d225102ce1d880e300c2060c0298b1501da02cc5858d1b1fa503b60008cdf01c601840c18053032e44a2071c0010db62e5c03080ed0306014c559800101c6065c1a8812280c300042f980608283050449f4061832e271454840018026018451180131012463c0098061032e18740008c8688f7060c02989ac86a30d4400244458bfe004a13bc277030510f640480128873001c4704291896a34b2110c221052108ee101823a880b0ec48e343ef8c02004a1d8c80500250e9627f84f30cdd08a626b8228859b203400940c181820baa153c12315e106e62218014801b00344404077833e151202ac2c70a89004e1d2801300aa4024599405580ee06e459782cd00aa201c89687f480ef004c03b8ace8027015430e8ea5054e06e459782cd156e004c59a832506522b3c54e81e501d645048918592854f004c59a81b9165e18743f480551656004c59a85a507622c2a0f9c1e50f1e0d9c77541b9854e07cc59b87a115f20fbc0dc8b1b00aa364c59541b980262cd41668ab70fce0c9419481b9159d0fbe5858013166a015420243e58a1a3d721e8c39b21590f260e5878f00290eb63108b7c859b0e9402a8b2b07160eb416642a780aa0a9a0dcc1b915390ec602a8b2b00262cd42d480831ba22be204ec09d1eb5019635e868503ad015602a806487470ce41dd406580262cd40328ab703e62cdc41e83d106522a740c083a31f7e19c458585cf0889015630e886300a90de64228e5d0fed042615e810880ab01541d240fb8a521ba43e7405581f601545998379108a0f241f283b10cbe1f1c1ec43e587920154599884501f6004c59a830d104e27e40bf83d70cee0c8473043c980aa2ccc4228013166a019455b89f10c12149c3aa87d5057a0f2454e90030ced0de6422837913e2182429387550ce60f243ea4379908a0de41d889f90f8e391a1d8c527108a28043fb87cd19b90de6422830d104e2f6c4fc405587a207cc59b883d00aa019455b8013166a0c941948acf153a0e8c1bc405580aa0e960f98b3680ab1e7402a83a5159e20f407d8181069e0f5c1c08ae510063d2459843a580ca207203cc83d13e226a41ea817f00f1015641e879d01f6004c59a8065156e0ce40c08e0f07ae) (ReplayFast.packedGroup 6 0x74668429b898a012c2e783210302272c0b5908b006e2b5421f84430b124a8c00a807d0562379411681b108ee127441e867480331314109888f0032194410c42999a660a0e21e84c684db0ff44cf414b85a20ca413640fb812632a2073c29304c6130c68d401f80260a6a008d0f10021004e00f814f00260ff400f814f0506004c4228fbe803f0a0c0098845003e039c07d814b0ce614841b38f088297060400940fb802612840738013108a007c38d84a301f60c3436987f306ce05ec18f83d881f706bc25180e70026211400f871b01f606840a582a3063e1f64577866905310c7e15d815a85471bac7fb414b8526048c34081970546052c18f87690f6e33244be885707420a9c003849b09d204e4098431f908a3dcc0adc49b02b50a8e42285270a4219a41b383d90576056e274806e8297048c0cb84330b3214cc14986810bc221143ec87cf057a0ad43b48cc912fa260c5fd89511a9615fc1fa80d90d5e056c0a58367063d03ee2518013108a1c6c29486e901f61f6415a879b0e36052e274836481cf0a0c009801f193a039a008c0110029039e141801301ce14848cc871b0026039c04582a3032e052c186812300020d941998e3d09450d964228e650576126c03743338a661ba40d08cc912fa126c1be90fd054e3aec098430d80261484422871b0f160c343e786d309450a8e14984bb0d0207bc09140e78506007c00980e70262059c87e849b2331039e05982d1003e0d9c1418013108a0d5c15181810672383c6b982bb002a0e44073887d02e10a8e42289f10a4e182473542838506004c00f83a7056a215a141c01304f716fc2dd8014840f16fc3f94109908a04220f7c6d30fe5007e166801e836b14842dd8672825b16dc33840998a52366a030c5990341007e1d881af09460a6c1b182a704ee004c149871b003e018436987f30132053417987e111f606d41ca836506be04b41d6873e836b1c2c5be4061854e07bc13b401f8762128c009829b054e01840a782770e3614cc0cb85b7036a007c0f7c00116f906de87e85270845007e42286d31b3211543f9817b1106077400f8420836b004c030814f0a66065c2db829b108a05fc27485b90ce1048608e84de81e316dc2c640998e122df2030c29b0b96004c078806100d601b45db406181e21c6c2e5809900c2004c09086ad04e233a472d41219b320a4c0918681108a068413b8451057e1ab40988351098a0664090819708663cb45e14121858206640c08f2720e2414c05c908905d20e4c4698b81173503c62e280128133004c2e28098819305a426f40998b96004c030871b0132107c0788123108a09dc1498001019206d41a88d57130a239c35481b703de157c92b8131098a0b045cd8393024107be422818107b219c41c98cfc836f211415d87cd20a628ac0bf8676836b211415f40c9883e211435180c9057a061c0ee8aef053e391a064c6a30332048c20f8417108a09dc149835103a2355c4c2886501921f44577829f024306041ec40c985460aec103806f0642032426240f1883e105c3698f5b0fe603c430390530abe07740da8d230ffd03c63f9817b011221143388677179e22143dd82bd222207bc36640998026172c13b871b083e0df4153884505260ff42b18ce91eb6048c7ed8e1280c3004c38d85c100c2128c302856108321fda030c01305e20fc413d81ae807f0ccc5dc806680271734076871b013211f40988013036e3d6c14d4013853617340308293007e053c04c847d026217e438d80ed0bee048436986a707ea004c26185f480271b4c35388d51b82176c078844708e2336414185c30026137a078c64309f203c42c745f5832e14cc6a585f5127917e61a385e503f917de0a783470b46060c61281a088fb11f405945db803e176c66b45f5920e1c24415447d800a0486090829a86e705f41b941218b9a03b404c803f029e0184149812108fa065c0c1853301da1c6c36c83470d4e0fd41d881af0bca188c3848d2c88fb0e4c30b8277072f0e540594303869e0212090c12103f3130c4174121857a03b438d86d911aa20b43b487d31ffe3c6204cc2cd054e1734076803f01320a4c09186810002053c1a383b1035e0fc42f2847d0262071463689c10a6e14d4415882d131a189c31280cb872e12f4007892d0241026605980010be60ec401f814f068e0a4c0d782e10e520cbc09182f312b60c0c2f2881703f2404a01fc0610b9a03b41a382930e360ec40d783f10e561ca416682a7007e000404c86eb1a5a0b840cb8b7d03ce09da04cc123068e1a9c20f809906a20b845cc8e9d0642032c197827681970e546f9409982460bcc0ee81270952404c4ad85d2807f0a9c1a3815f048e1b4c2f48099057a07746f880cb007e065c704832b16da09da01fc6d31be223540e08f19002a1f4c01f87690be72df413b40998da6091c153809905c1135e19e858c850726c426b911c84770a0c11d45e9882e1a9a167c6d91cad0b2617080b285370fc40fec3b1035d018614981fd059a0a9c1b183b1035e0b0c098814f068e01842d1818308ea0682030c3470bca0b0c098833905920b3c3ef87dd0e62252c4af8e530ba23df4030912705360cf44f48c3907262e4c2bed013024501863ef8197098601842be41fd8bd2173407682cd054e0d8c16183390262372c06981fc8bd3171c16682a706c6))) (q (q (ReplayFast.packedGroup 6 0x50c05383468287131415e801d06420c940538ab880e3131c26286eb057a023400e8071064a050c46a813b02c335ac288414382fa00741908111956a314c1958393155e0df41e94071864205f4084807111aa15f2084c393072a0f4c1be82a680e3191c0fc401d803a144413b8d6b00e1026e15e8143063a37e41bf921880e309dc1d88add098a01c404d8ad90dd60af4556832115a2225c0c088451b4204241c9837d022229dc563882f105a18743b486711f7e061c2dc871b0e7a23e48598cff098e26fc07fc70f1271026e04d8e710505026e1d8801d0a2209dc116827707261e7407f87e504ee0604038801d0a22131419085950b4e138c565809b00da3fa41be8275059e4b5a07fc27703022b741c9801d0a221e7403884c5064218746bd87e50812144c2ca8acb013601b47f4827504d20b3c56a8003098e0ff4337852d09da0e9438c409b976e03441f9408f8b722f4a038c01d0a2209dc2628321011e03fc111818100e20e4c1eb83d3107a0ac46f387e504ee16542d3816109c501c613b82230302023c00e84c5013620f410d82b7056227d403887e4813720bc13b80ff20d6143456e872d155a39c426381e902ae451404d41e984ee03fc835801d0a22088c323882d0eee35ec01141658c4e189441487ab04ba09f4159811881ff09dc00e85110642023c26282bd1b4208b204dc80b158d023e00e851104ee2ab42628369011e026c56c82bd0dbe2b541108ad1112e0604422839301622b7407f85e102ca205c416837d13721e0453b8ac711e620bc6bd8361020f055c01140ff84ee060465f861d19f61f22058c84513e20e3c1c089f91c7a149c90c83b919660de204dc01d0a2209dc116879d013627c41c68e3d016209dc00e92bc816320f40c0801d098a16e414d80ff0ce2146400a861d056232fc2c3409b811e00743ce810704ee0da4288850d15ba026c4df89c11bae36943f280b1098e49d43b684631c0102c63ce801d04ee14446bd85130fca16542048acb041a2b7426280b103d214b4405917483d308340c0866717b219dc5e583cb076e078c74481e922620904063910a8163131402f9053056e09a405886590b161b0420e40b1803a06043cf88b70b0d023e047822b1bce0074288827713e202c471e822d9ad62b42058c01d0a2209dc05885950b4e138c2d48acb15a23c9c0c0883d22dd08ae26282bd04ee2ab41108ad1112e0604422839302221f9441785951ad1023e047822395a2088600e85111ad609da047c50d04ee131419082210562078c1138199011e08ac1098587044641aa115c089011a38a2111c4c506d200742888277107a0edc56e90570e5a1da43328e1b08c61f92110c01d0a2209dc6bd87e50812144c2ca816195962f2c1068a4a8223017c6d687d08137360c56e40718b2a138c5e58670803b00740b08ad4803b01c413b811120d6007456884c501361434378834d0361026e3588ad104ee1a346f389f11ab22b2c28b822a80e309dc038817d003a2b4404d84c5006e044411185bd098a012c29786f1016a01bc24784cf081606c204dc277003a0ef2038c277022241ac00e816115aa1dbc038811102c2026c6f38221098a012c19085bd1ce604541168299035b37640d64299888a0faa116c32104ee131402585bd022a39cc08881610136379c110906b045a01bc7f48393100639c4263422d883210346ec92a28137058411084c500960c8437880b5219608b42de8e7301364552116c277022241ac56a801d04574b7c65442238762379a110c277003a2b440fac4c505de06c66ac84fe82c309dc262811120d6007456880370532144a088c4c50642007437b821900960af41178191022202c20a4c2190dee0af414e813b0f16018a088cad1009609dc2ca80830b4a2b2c0ff811081631f9413b40978dee0af4046851f076604ea039c1771361007600e851d00320884262804b0b9e272c0c0832100e6025c01b80e915aa0054158822c812f01cc00c84c50642088400e852300f2173c0258181022a272c04b81491bce1bc4208822b036202c20a4c6e50d9d025e262804b0b9e0c840c0851304ee0074291811508ee058403780d118be13fa039c4c506420064110801d0a4601e428e804b0b9e272c0c08149002a03a403982a308ae07d2039c4c50096173c4e58277003a147419081810032088429180790292005407482230dca077c2458073081e025a111c4c50096173c4e58277003a147419081810032088429180790292005407481f51bce0a8404b4149809602240f181db2116379c0a492a2803b006411084c50096173c4e581810642088c00e80890562078c0ed908b07b62b54951883d093a052621f8410803b012c2e789cb030200740b68bcb211500762e7804b0302045400e8b7b0cea052441e82a303ea379c1508dd88547173c0c0804b006e077c22080732115088e2e7804b0302272c1518ad50dca00dc0b0908b02b6088a151c5cf0096060408a822d056e0a6c24e86f116ae1234115848f00de06c41f680c2853720f44fa8676845b08b41ed86f1107a1272110c5cf064213140258181022a272c0b5908b006e2b5414d82a3091a121c00e86f10c6a2f2c24e807d056220f48b782208547131419085230a3a0054158807d044308b411286f119d2127441e8220803b173c0258b7b091a121c0a4855f0de2) (ReplayFast.packedGroup 6 0x40c0d080470b2a10f42638087097604fc858811b068d011e0368803010a040c0d08263098a013c02b806d01820d1c00e850d2162011c3ed81310e36131c043811b9e9224fc0a0899b1332067c0d38dd713121a54389827f1256346a060c1810b72030409f406d809e046a023c057009e040c04281a104c604c4286801d098a0c840368347024e06bc02384dd0b66053a093c085020606841318321098a0074027850d0262015c03683470e36049c4cc893f1006021a093c085009e007409882c102c624da023c263068e143c09881f7035e1d7424a81f1024e055c00a814304f2078c3c881730da210ac0238007028d011e48d895f08da141472a804682af0234227833d0b15050e00a82b10481049e04480e909ad01b613181810b7204fc38380c1035e1254093814f041a01b4114876680db1c6c128806d056e09d41e98109037e0a9c607914519fe20bc4df90b118b2055c3258203047903063a680c0824f068413181af092a34c42f085b70b1619bc227814280af021400e819704c642c46278e0b010a13140fb801d009e1434098819702360b0413182f30e3613242848887119a049c0b1819b0a6614e429d854d033e1a5c4bc8c6911ba26643d6811904b6015c69082ea833724bc5ce8da50d2e1eb40d3811882c7200c25d4127810a013c08181a1003a04c4160826305e6143438d84c50a1e142c1a38181107a01e406085950b8a00a427f84a7122e12ec2eb874b017a049c12181a70951046e21e875c82071314042804f0642046c2e7813f1006040c24a413f830204fc3ae411b810a098c098804f0a1a1c6c00e84c50642058c0cd84c7010e383425d81f500961c6c08d814f0b9211142b9856100de0fd415b82731cf608bc112896f0dca072c5e08c8b0245046e22c82f30a6614dc29a8197006e048c0c4811b18d2262452b869704fe067c1308cae83eb0b0449b8907125e245c4cc896f131a1e9468d8b7d0d2e1854389827f04fa067c495419b898a007402780851006058e1a38495006e065c3ae832b028f202c153411198d230c416f4085809e00742628321064a02140888a81006e0ef4081c037009606042e78a27211640140b6814700be3fa408141478dca19c433780510a463fa43b34111810a013c00e8325098a41ac40184c702222ae40c085cf027f20f403c876109a20a6a088c4c5003a0c94027850d0c8e39c468d82fd012600dc2de8abd191635644be84ff18d211147f78d16810b0074192808502c22ae2042c085098a060441e807919f6030207fc8031f3903064fa883d053616c4268806e8137102427f4085803a0c9402785111ad62ae40c08a810eba35ec3f284090a26165427f820d02860ff4337861d1cf201c64058aae809f10f40fa84c5003a0304192807106423e7479b82bd0dd61d7c0be8085009e026c1e982130462051c557810f072a20bc04987b90e5d026e37581630695013e19084c5003a01c4060832503ea3e7479b874f158a021427f875f02fa049c0318751098e1df43bd8111002a05341f0804f0a2213fc2d384c5003a0c9415e832107a6084c1b48ab907161794183813e809f018c68987510ebe1d3c37582bd0ed206fc0b58a77155e026c6d0838b0d92066c8a7804f042a0dca04dc393158a1da438d8369076e205404d89bf137216e44798ab506be14cc07f41118182131400e832503ea3cdc3b48f66810b1d7c0be8751057a013455c80850b660442042c75f01a205f40878cb114860ae4352816b00fa02120d5c1ab105907d60fa882c84631d7c0be837f057107d6060801d064a06ae1ca8cf882e316f402581710436045400a81ad028e432a060c0710d1a0074262832102620b040fa82bd0e9e1d7c3a8873d035e05f408484c7024e0bcc38d81f7046206fc153836f1a02451467f882f137e055c11a8239046e20b462c88d7099214243878887115224e40d58603015e0302118c17d057a1c6c1e983db047e0dfc3d7882f054e18742618cff027e08c4416801520ae0002120c3db072639c4116c43d052507d600e826303ea30442638f49016507d60fa843d12b108ae0988007016507d63a284c7003a07d4131421b81d205c20facf490bbd05c62de8e72827f05dc6df80e904ea04fc0b8414389a214b203cc2b704ea086a038c43d00e201e4043801d00f202d61cb882c80f301e40b0807903ea01c4835801d064a01e4262875b18222b142638003157a1b646b58511009614bc05a8e9f00dd01e6038801d098a0c840a1832520d62ae40c080790b8a08ac60884c7176e0adc13a8d1f07a508ae03492cc80f301e4141422180961bc428e85cf1cbe3a84726407989fe00740a183250642131455c8079030201c4835870712b216ec110806f1b1e14645bd822388121442110c76d098a0c8415b82751a1e0f4a03cc75900f1050e038801d098a0c841318131068e0b040c081430eb6304426382210c22048c2dd822300de363c28c84cb0cde140401489d084470234045822284430604046808b098a0c841108223856e09d41e982cd075d08862628c110eb601c40c0808d064201bc6c785190996135411085bb0cde16e436c84df22fa390408586ab042a1e5a110c5c50ac1050e1a38071098a0c840358069028601e6046808b132601e20f4c38f0639050e21e876280e3131419082bd0dd61d7c3a8873d00e2)) (q (ReplayFast.packedGroup 6 0x1da400c8063064213142008181047e02c40d7813100ee0df4153800712fa011457481a100e6065c00e82c11272262c04d81230f0a131c0098710813710cc49d83010d7d01de422849b00ee45d204bc31111260372039c43d00e5024e39c81a70d2d01ce1668321098a01140318093013600640098097003a0a9c060869100e6029a060c3950dbe0af4098883b035e2df48a2882f0ed2045c30e87d30aa21b2426f84cf1db1029e19084c5008a018c049809b0dbe025c15e86910fb211bc29889b11ae2133c0b780c881371b7c15e823f1cfa029c4d88bed0c6e450a049c0190126007204bc4c500c60064022801d008e10f4049c001016902460bb821a80e33cf405940638032018c03840798b7201e203ed0b11056064c4164071803202d400e406d887a007a031c43d010d015e1cb882e80a31ddc1aa402d9016021a00cc01d064a33e400c84ff098a0074192802d00a2144401b810080a3006404d404780c6022c04b4019803a0e54023801906d20c8426282bd1b4200b436f801d064a20bc30e80e50125011e00e8325072a2844416402d803a0c94016906b157a014402384c680a30074192802d20d62af479e8070808f000c2c1402d898a0074192801906d20c8415e8da11572356401684fe803300741928019008e014402b802d1f3d015e00e832500a22ae42628019008e058455c804b0b9200dc55a832b155e013c4058f9c80a301b402b80470ed20064262801d064a011419081810b8a39f47cf807d00960bbc5138037211605b40b5856500de08740288fe880fb131400e8325008a011c3b4806d1cfa00647ce8f9f0b8a14446bd8513041a371c03c406d8032007419284c500da1bdc2888d6b157206042e28213108a0e4c417861d07fa19c2036c0570a1a011c00e8325098a41ac7ce8f9f0eee1b94288806d0c8e200c562872d102a26e44798d7b10162abc1ca8e11020e39e203ccbcb1495015e02384c5003a0c9402b86eb0db23e7a02bc019008e007419284c5008a17a46f880c700ae3e7c0af82cf0a22443c036cd6b1571015e00c8045098a011c3b482bd0fa22114016c02d0fc9013e1918062808f007419281aa805b131415e801d064a07dc55c802d0b52144437b821903fe212c0c892a3018e345200cc01d064a011c562801901fe00741928047158a2df44038aae808f007419284ff0202011c27f801d064a204426284090a2200dc18d4047803a0c940d88ab910220064262801d064a13fc19084090a2204040c085cf1cbe289c01b81ad02e20884540401989fe00741928fab09fe00641114045803a1314190804f008e0af404280450a220c9402b8ab9108a01e4036809a80af01142628047009e0c8415e808502c1011621e84c5008e0244022834700ae06bc027813105e6143438d801d098e39ec4bb8b9d1bae25944e084b510560b64409854b1cb21924416839b073a1672022c4c5008e024419082bd108a060411f8da100f2017c022839100ef06d40df404586421314027850d008e007409882c100ae0af404280911b42211403c806d09fe01dc2dc81970b2a017c0c081af034240941bf8717054e001c48d894b00fa19cc28187bf21861c0c02281231c76119a03ec61d0cb633543eb86df024501de15e8da100be211403c823f03023f1c7f3867700de05bc29087bf06a601f411390d90b6e03ca036c1810b8a095c9674057864213140278047057a02141fa84a700ae21140c08da10b8a01e412b805f0d8e01ba02bc321098a013c023801d02620af404284a700da0d1c0d0850d08060fd404881af05e601dc2d981030182290c4fe84c70862015c22d8df51caa19542f586fc8183013c19084c5008e0af404284a700ee16cc06087bd0f861ebc1fa861d01ee10ac21e805681ef16cc2c88a43045241c403780f71f61040e0278321098a011c15e8085094e01dc2d9801d02620d1c0d0850d08060fd404881af05e61c6c4af8c3113120b644098e591caa01742f0892d0ad203444fe84c7097611e441583bf0e2101de19084c5009e011c00e8131057a02140368347034214342018091035e0bcc0cb84c300ee25844af894d1862382c16c8e5918a60a2c25482ff0a1210bc2c040778986065c19084c5009e011c00e813105820af4042806d068e068428683f9080602440d782f30e36040c0b9817d09ea27f426384bb052210c449c8dd7096e14ec03b86968207011c19084c3020632fc15c41038986065c0608321098a013c023801d02620af4042806d068e06842868403012206bc179871b06d20f3440a882f021226fc4e182ff07360e743a08dd7129a25942c084c71bea18542f5859c81830c84262804f008e007415e808500da0d1c04881af03421c6c0608369102a26fc4e1894d12ca040c0cb84c318a60e4c17f85310b0205cc7bd4103864213140278047057a0214253805f07ea3c9a060c321098a011c15e83dd07aa0c740bb839313fa131c0fc857d0dbe23547144091857a27e441d81e880db011c1fa804f0642131415e8085094e16540368a4313f9021602586f7218609cc117406d8b2a0fd402781a1094e122422e8057808e015c0d7804f0976131c098850d0e361314190811112fa076409186df0e5e23540e0844d0f7200542c683350c3a031c41581df1825015e0488f26808f013c286871b003a1314042813104c6) (ReplayFast.packedGroup 6 0x296014804f004a04040768123029e04c402e835101270214574405d8cf206945f58feb12de150c48340298202179a012c10101da013c0918679029e04c401281a1094e024c01480191ada14cc156819680530ec40918679035e0bcc323879d00ba14dc29a80290212067c2a280a5034e066c2f684b6814b0ddc2f7894480530ec43ce864705e606bc02e8533032e16dc29a85370a8e00a46de8277097e009e05f87390e6e12a401388911a22074c4708d790612056406e405d8cf203244448147120e245c7f1891b12fa17b44b78739017a250c5df819f00b9024e33c814f01261f7c16a82d7180d024e33c814f0fbe03244be894312360b0413b82c3054e1e7404980a506a20e8411f409387620b1c16287df0cf2053c0d782f30c8e02fc16e82db049e38542f689bf05b20172012c04f0202048c0a7813101da043400c8117004a14cc0748196804b0ec433c8131035e241c4b78093076206bc0a78679120e24f4019896f126e25f445d801905f61164098879d004a05c42a940258cf20bcc05f80bd05c612a434c886b119e23ac0158025065a073c0e682ab0411045e09183b105a60b5c16a82c7058a1f7c33c814f035e301c08b802b0e723f2434e411787621f7c16b816d035d021615e834f01090436080804f021a053a082c2c50fbe01641cf85ef017e045c082410d826203b40868102833714dc2f8802b0902156460183e8830f0ddc2f780bf00b5045e1bb85ef022e154a0bbc375034e1492082cc99020905b61cf85ef19dd051e1bb85ef017e300208bc947128223744df82ed0d26206a081c3b1032e14cc0918679035e0bcc75f8103129625f42ad8ccf0992045c24b8907137e25bc16c839f07d2120208bc53305e60b041628116820731a45fd8c311a2224dc16c839f058e00ac6e78554820304040818ab30fca476c0a387e680bb017424089350a3614541fc842d08c9040e08087e702062aca08bc2c7086a1ad42bf410d8b6e223a080c101021a0f0c3f380190296211408b4147803204b60f0814a82530ec42cf410d82021f9c081c3210296100401c805f15d10406529810101d203c600c87e681d316d4078404f82ee053c098804f0b72190425382ad003209dc1608103035a03b432082ad04ee0b040d08351034a03a43ed854302133cec5df40e981da0d440d282c10c82068465584bb0c8206841608351034a32ac69185b9108a060407485e1025903a61d8867d0cfe06bc1608109034a04a47a9896f12ee25e45c08c0b11ba155c4bd8a1b01720da4153810d078a036407483c91af104a639b80270251040e2dc8103035a0d42081c641034210f40768131034a16e425d87250b6e03cc48d842308563c02078c0eb01e1013e0bb814f0262065c299804f0b320684081801904ee10f40a34125920e25bc4698124828f0ec416080ed035e007c25d890712de26e446988450072178440d8369057e0d440d28125934e1a6a081c177029e065c0278599034214cc21e81770262007c25d81028213069439c83751b85013e21e8177029e065c299813101da007c25d804f0032040c0d0816d02b9040e1d881af007204942f082a706de01de48585d8809f0ec40bb84bb003e053c0cb8533026203b402784a702060d448968277058221140c082bd069e08fc15f807702120df40a382a682070ec40d084bb003e053c29980ed035e0694052815d05b61492027c5cf009e14a436e81970a660d440d2818704ee0b044978b9d111e1a6c30e83f5020633020c3c3b1035e065c2998351030e0a9c092c84500720ce41d183a10af204920c3c90b11a6286a0bbc1771566061c3f3417782ee066c2ca85a70362190476981ad152d06c62cd859523b63b4c54d804f8096013a0d6c6df03571cbc3dc80f0833705dc3f581878032055c0a541778fca166c2d38ab50c822ac20b8c5e10071055e42282bd066e055c270416d85ae34ea0b4c0311d65058e2ca85dd16de03ac19c8267114d058633f869682bb03b40a784a723f9055e0bd83a907b5051e4978cbb173a072c34d819906050516344836a82870d9c00841418dca085a09fc367077502460758b91012204d40dc4127962a169c581403785522c542d380371605046e2aa8211017a194a08bc1811996109a088cb13134a39c2083cda30e25040e215848480ff178c03f40ff83963e92062c0c505e903de6388a87126d0396291841b01c903ce2db858a81cb06ec26c40c998d22fec49b82cb177d031e0ae862c80ab0b1402a40c188560512039c4a500e502ee0008d9f024502c60c085c504ad029e01c8a471c1d026e6bd8ade80e7103c7f2406d803e0a4c09180011c5e1a048e981d90efe1c440ea862705020f9c119404580360d1c0768293060a34a200ec49b02b643f415d874301760f7200cc01d003201cc02280578986015a022c0730032065c0318045098a0c840c08ae9080208fc0d08369016206bc04d85e102b60ff413884ff0b32029c6a58941137e01b440d40a787ea2444253409b8032018c19084c50802060411f80b1035e04c403b837d054e001c4be804515d206844228073032e026c3488187024614346cf843d0001026e00c8063064213142008181047e02c403b837d24320e4c422804515d21da414f8833002a18740b486711f7e19cc26f859500521ed4248926b01360eac35380ec8137)))) (q (q (ReplayFast.packedGroup 6 0x3761d889ac81930ec48d140c187621252052c3b12291024e1d89174810b0ec45aa406d87622c1a031c3b11699018633c82c3000e0dbc5be8de312fa14943bf8d0b199e394c0cf81d680ab0ec433c8131035e0bcc15382c3000e0dbc4be877f199e394c272807b0a12222c4658055102a12cc29289bf13723b5c49c88f3199a04ac690405586de0b0c39c80551cb217ac4dc805b194623cc095842880ab1ce40aa404b87fa21140254025908a1e1c3e787d10a420092029c61d1c0d01464478039014e414c1b3874305764942019c5c10dba14a401c803320a609d413787d7136205ec105404f95c61f2c566404b8b6e3efa019c8450dba00e42948fc520a500ae1668d34804b0ad400a40178762005c012849500960ec401280ed035e005c131872d0066053c1a385e5102627046d289bf1282375c09882f300aa00ac13b82c11caa0142015c3b1004a06bc0768131002e098c3968033029e0d1c2f28813137e015426e81a1009e00ac2cb83508057235c6eb81a502c200aa019c03300970ec4012801901da06bc00b82630e5a053c098804b137e26e46eb8941008a01843ed85330d2a014c0cb40618f960a9c161814f01da165c48381a1094e12ec7bc81f305c6097c0cb4045859a124a019c3b1008a2664470802501da06bc00b82630e5a053c09882f3009626fc6eb894100aa00cc13b82c113c20146858818700a212a41b885ed080e14dc05e855680670ec401280ed029e005c131804511c226640198595035e1cb416684b3092602e40c084b100ea01840cb40538392129a027c3b1035e1cb40988377017e071c25987cb06a100ae0d28f531a7200aa019c3b1035e1cb409882f3009e09dc16089e12162061c0288053137e375c4a0805509520dc429b803280ab0dd40d389ee80a70b6401784a880a314240288c751c01013e1d881af02621cb4179804b137e250446b82cd054e12cc5e280b9009e1a842588d4b032d013e2f785ed11ae25046eb872d178a2e14350854702363a42025c3b1035e303c05940458762009411581ae804b0ec400b8045004a26b2023d0690031009600b8045004a0ec44104045804a011455987e7004e402a012c3b1002e00944d6802515661f9c00c814b07062c246bd802715e900960238025002e0f0c3f3812d00c5011e3f383b1002e01140128019029602442564045808a009400b87e700c6052c1c187b2808b00943f380278032165c0a5402594a60ec400b87e700321f942cd8ab520d202445048aae802f0ec4013801905f6013c0d7814f002e0d1c2f2813101da0bcc0228123004a06842d1909b008e1ce439b804b03ee0cb483488eb054e07141b689be804b01140278123002e009c00c82fb068e053c09880ed004a011c2b58459087a0ec40d785e50ea626fc4e0897f131a01b2023c3b10cf206bc1a385e50986065c2998ebf18da20bc14586f308d6156a022c0270032013c0a78017008a129c02940458762009c00c8017009e0c840d7814f068e17940988597087a00143a982a7137e32244a685d0804f0ec400b804f068e053c02381a10b4606bc2f2813101da0bcc02a81232136040c2b5808504ee0b0444485370a6a009c0224085876206bc1a3909b0e7219e45d485a30bca0bcc0148187111212042f89069033e02ac1534055802e013c0a78047094e04c402982770762053c0d782c10125014e1d88347034206bc09882f305f613ac0cb912d0095011e1d8804f0262005c0a78047030600a40d783470bca03b43ce85d5024619e4012827700a60d4437b82bd1096066421e801f0ea604944df854311ae0ba2029c67916ca069418c402583060094025d069000a0a9a023c3b1008e048c22c81af068e179409880ed05e61e7402a83510dee0af40528149010a012c10c834f0276212c3e990c303b60c4c0cc90d90a063fa40558173054e195c405805312bd01161d881af068e1794160805b06ea0dbc0c380ed0cf20bcc5d483d1008a066c2408707033e054c0e988c3031e2362052c131008e0ec43ce82f3035e03b41a38459024601541a881950205024e0c3843d0089015633c85e516ca06945d48055030e1c9425b84a9117621b4467820e80ab1f7c16282c7020a00ac5d04047826201541a88597010a011a022c3b1035e0d1c2f280ed003e0a4c25d80450b5629bc29b81a280ab03b40d283b108b206bc1a385e501da0bcc3ce843d003e12ec3a989bf1386375c4a088d712ca1a6c1ff84070bca0154174854914dd01563ef80551b0a228c499815101f9013e00b900b002e1f9c00c8093009e2aca049c0170fce00647d5804f82961f94012c1950305005e080814f004a005c1908019009e06842cc819700bb21140c08d73084d013e02e8017004a04040a7813101da013c0498351108a0c840918679034a223c0c080f90c3a065c299890712de234c34c854f05d60da4198405d820204c400b83b105860a9c42282d305aa14a40d78d530bc2202c00f8b7f08d1005e012810101da013c00b84a70762053c0d08599032e048c2ca8679026206bc422802900ba0d4411f82bf07260da407b88e1014a02e417388d9173a1c9c11640a5a21612c406c830b04ed00a616182c1054e41a413b4017805214a4080804f004a165407681230cf2053c09880a507ea15042a78937120e25f446982e9034a0d4400b80c10681) (q (ReplayFast.packedGroup 6 0x4c0128019068e0bec00b847b024900ae0098025003244b40a5802a804b00f4045819700260c8400c805d004a02240258d2300a2053c2998123034210cc09881fd087a0a4c00f80010d020764610897d05a626ea028c845030235cc2e280b103f6045400a80d10a4242f43af80ee80970174012803d0116065c091813103fa0bc401c814f0bc214cc02582a706de016c149801f0d0201da025c04b00b9009602e81810112211401e808b032e04c40fe801300320c8400b80ed0b8a014c153800712fa01440d08d2301b602ec0fd8115004a03444fe4051908a029c44780510726187400088328117022c01e8ab500ba026404e80a198be2aca04ec2f100c1026602e8845002e027430e8098813b022c00b801300ba00f455a80191af62ac40288f3710550146422805081170174009814b0113211415e8013003208fc15f818106ce028429086eb002e171485e867700be47ca02ec03d00ba048c0cb8151068d020e47488eb099202b44df894d09ce1602030cd7b1561017601e83bc80af0a94026cd7b00d900f601e801300320c8402e4043803210940a5403d807a004c00c8321087a0004230882c807b01340098019064203ac834803d00ae010c69a40578026006483480eb007a0134190814b00870a3c15e86eb01d60cf42c98f1506ce13f422484ef0fa61d7c08f8042809b005c009801901d63c44834833d007b006409a803d02962aba011c157108a060419c8d730046022c1d140238da626c400a86cb1abe14840f5844b0f9e4a743af80c3026d004e1668083026207f400680230da6015c15382c306de03340a680a9034201342f083fd029e032c0cb85991f2214cc05e80bf03fa0a9c1b782c305e601840098293103626fc4dc89411ede24e447990b902890136006805700460334054800d0da6032c0bc804d0b7e0224045806101564664293809d16e9033604182a7001a008c3698057019a13a43af87f2819b020c01189b103fa04c400388e1001a1b4c02b80cd002a31dc13b80ff1031033629085bb2331020e011808300ad032e2dc81aa81570ce40c08845036a04fa054c529108a223c01c85bf09d2056c4d8833a813b077436981c1002a047426f80e1093e1ec407a4083813a003405580a9010502ae006804d87fa21143698fbf009a081a04ec00d0da61fa42ca81aa81330ff47df40618da6093439e89670139008e1668022809721144478181007216ec2df815b055e0052011c04b00ae00343f381fd05e604c4091814f054e0b0c003894b12fa01840d08023032e14cc2cc843312ae051c21e8293002600043408c63020e241c1408235127a0fdc85c84a8804716dc2b58131054e07f43238023193a09da011c00711c20b0c1ca8b7d13c20a24011406183fa0dbc161812300c2016c14980130d02125c4df81711035020e8ed87e880b7211437485290e7a016c04c817b0b7e0aec04140a9908a14a444780390c3a13a40ad882b0ebe1da47b9408382b619ca030c8450b6e0d6c03084e90ebd018642285b706b60c7c04c404b80ae0034178804b059a1f9c15381fd0262048c0d08197000e10cc4be81d90459016e39e802480af018402b805b059207f41a3814f0bca10f40098d29137e238c16682bd026207f400686d3054e02ac0cc82850235015e030805b059244b421e82770026015c006824703ba0fbc0fe86d311aa070419e8015023a137c6e082cd0ace02e42594061859a020c0308f448107003402d806105c21fa40af82cd09e1018602d8061001a1fa40c18c251d650186006805b0da6091c0ee87e90b2a020c397834f02fa03443dc810e80b7016c17087e70165016e03087e7029e0b341a381fd0bca048c098800d0dd60a9c0e282c306de02ac4df89c100b606644c680bd1ca6256c663829300021a048098f6f019501863f3813102460d1c0a48061032e202c6c9829280c305241ab8123068e0bcc0fe853f0ad641a413b880b0526004c00086810582256c72a901301520e6c25c8061137e270446b8939131a14f4389823b04a60dd417240619cb20334030414982920d1a0a8cd93045905261538123087a0a4c0008e2f16fa11ea030c19d0901014e1d0818101620ce41c2400d8fce0154323813101da07f417980170a7e00340cb843d003e0a4c0bb86d71332014c13180871a36313c3d2862b04fa1324466811903ee0112029c055108a005c29f87e702620bcc32380ed03fa0a4c36b897d003e12ec1fe8053016604c40fe82c306de340429289bf1372069449c83510aee0182029c293024602ec7178053034104ee65a8c4f0875046e08d8302805b00b4153412d90160a4a056c2d90a96396425440558fce00340cb834700aa098c06080ad0257202c6998292815b098c0cb84c3068e04c40fe82a70926001c73c894b04ee394c7b4882b189e079419b84e50ed21b4410f88930856122405640558fce0034261834701da005c02a8125816639e41708061a25a09da02ac53f02460b3409881fd054e0154391877900c102a631090af099100362b587e7087a007c14984bb059a1f9c09880ed03fa0bcc00b853f054e12cc161836f1a0214944df819f1bae24e473d80a907c6003208dc2770396206208bc3b11de904361d88d6482130ec4504410587623d4204fc3b1013d040e1d88c5a82030ec433040fd87622ed207bc3b11f51) (ReplayFast.packedGroup 6 0x3424982650746439c644837d03d64a7420984991c550036004800504c600340cb80130016006417d81f70f960cb415388e9189e3da401e84c8802700140048123000e002c00c826303fa060400981a1001a065c013849304ca0da440583f1052648ec40a40278012048c00981a1001a065c219800504c61dbc003800b00320bec09882f303fa07dc019832d029e23ac478802f1d7e32a44df862b12fe41ec03d400d800a001c0058019001207840064013800e060400480050026002c00c85cf040a124c132837d000e148c00481230026126c016866f1c460a4a009c009000a0302003c029001600640038009068e00141318013032e009c09584928053002400984c3032e001413180ed001600640038347026200a424480e7189e34b43b487770076202c249403b85f60bcc0fe81f703ca0cb4368842b010500a600480130986005c0058019000e001419082630282124c68d90e719120e8c14981eb00e64a72009c007000a002c00c8009070600368348492800f00240918347000a098c3b7801300120d1c0fe800504c61dbc098800d00520a9c0d08007031a143c654899902ca20b2014c009000a002c00c800d0122124a006c0470017002c0068009000a003e21e8087059a00140048493054e2df46a7827680170024098800504c6002c0a78029001e02ca016c49b0e8e0392007c19702460bcc0fe82c306de00f47b48c4f07f626fc46b849705ce1a0c34280bd001d002e004800b005200b2019c009005b065c166800504c6048c3b780c1026207f424982a703ee00cc0038b7d034225f42198cc9007a3da462780648053002c1668009000a098c091876f09260a9c5be81e104ed009621e83f080170014004804500120d1c0028055001604c401281971a5a0024098800500aa002c01284c3068e065c01382771cf200b2013cd2f209d00960f68277016a07f43b48087229e202c0e582a708722062005c00500120114004800504c6048c3b783470016004e6968196801700241a381fd0016053c2f281f7000a098c091876f02620bcc0148187002606842878ca90b46187c31387330e6a1bf42548657119e258c6d28052802700240fe82f30262001413183470246002c0a78029012209dc0c385e503ee1dbc009899907ca42c4012873506ea387412c8ca2802730c40178e552162256c284400b8012001413181230ede0d1c00582a716fa11ec415400b801207f40028263068e048c02a83b5034204bc09640098012002c2c187e706420064013814b0076015a005c7e70026010c55a80a100c20024005832100320ff409f85bb0a3a2dea021c7e70032004c002800b0012009c0a587cb0302010c024804b087a35ec002840515fa2b7c3d48b01058626e433d87e5120e15b468d404b800a002402482fb009e2bdc58f80070e5a303c4cc89bf0fca375c21e8b23230a1db44d74049964a35ec58140438db200143e581e5209e02045b687891dc60f041f68a37002a043404987828027001400580090fce0c8400c803b029641a40098109155d00ee004800b03da005c015c20d0285004e0f6879280170ef400582e10fce00640a58912801700243f3838300310026004858300560b340048dd50076002c15280051ba602140098043014a2fca021c205009900ee004800b054a021403186790b0600146e98105007632a43f28ebb0ade25f464b403b8fca15b4415400b802600140048dd3010a078479e803a8013010c00987e700322af40a581e10012012c3f240098086004c3f38019157a052c0058005002e2d1400481e105f610f41ab872d0a7e2c844ff8647169e49bc36b89990f4a313c19f8c4904fa18ac37940098016010c5a2872d00261f9c55e80170b8a00640a581e116420604194864715d603f41618007181e26644df89b90fca35ec6278f69007a375c46b88f308a6132403d84e50a12289c03a88cd1262232c48a80d901720bac0d3819f02321eb43d280490eda01649608ed706e202bc7478009105204ea021c04300a2002a029c25d02321eaa021c2cd0fce0ca4005801905f6004c00280030ede010c02d88f7195218ac31487e50ade01744be86bd0d6e20b4143805280bb052c00c8007040a026a02dc76f1d0a0404003897d0fca20ac606803d189e15bc35e86b700a7062c0eb404380860062017c9dd005e0e7c25440518006276a025c20508a5010e15680128017002c3f240338b8211ca005c005158200ac002801315821f9c0c080190b2a00cc00b8043164a1684581807501720c94166800516a22d2433c80170a7e2b0471080f70586001c4be8437199e00f4272890d0096002c0cf82eb11b22e7434b8eb90d31012e0fb81d7087a342201ec62b073220ba019c205024e2c0c21285a1164900ae0a587e68027004c7548013000a0b843f3814b157a2b04557906901f5009625486b300fa1eaa009c01301e1008e052809f0109004e0098005004601b404880c9022d008e6b58f8680270ef40028091087a004c59d8b3d00062cfa009c0050fca16a427d8aff00062c0a002c013003200940028157108a0c840118181002e35cc01985c50162348c08a81fb01a226c400a806f0a420aec7b9867700be3682002c02b0026009400c8321007a1b4c00282a707464414255878b253a112c6af40058056004c0128019225a0014098403d8056))) (q (q (ReplayFast.packedGroup 6 0x7c13b83951a5220b44df87690ef61df44718fff1f4a395402c81cb09ca028c04b400d808a000c0108197003a211400d80050002003c03480231a46018c0338029006201241b18527093646642df800d00ba12ec0ae4023801e14a444780391b4e09ea010c01d0b6e211400781810b72108c338852702b6012415d8da0803b01140018005003a006c001806d008a000436e8005029e0d1c2f28277001e010401a81970986060c2998007004225346a1857b017210ac0118029005a1b3c0c886428047000c13b832b054d006e01b805f008a000c002801b003b129c1a380ed029e16ac116401b81be0002002c00100a6000c0028277009a0a9c1ca806f007607e2002c00300de0d1c000805100ca44b401190c9003a4b54661819680030b340018005024610f41498001003e0a9c00b834700ea4a3c13b4005800610f40008005054e006c2f94017800601b40228681029e1794694882d13822634389895b04720d742e9860314dd002600980091c5d004e022806d0bda17bc25440098c5618a42844005859a000c039814f0012211409180ed0cf20a9c03b827706c60e5400b835103a2004c0cb8533126e354465d897d00020c8435d8005086600e40d040138006048c0e880ed072a053c0098293003e00046ab8ba312fa0c846348ceb01f2068200bc003054e01dc13b839506c601cc0a7812301da19e40fb843d0526007c0008017032e125c299898b0982041c419871112de08d411c82370c520fdc4558927005e32bc34d4017802e01dc02d800880ef002403ac03700bd01ce0378009859a002400182a704ee0e54091843d20260a4a004c003054e000c022812301da00dc21e82930002015c4be90d30012404a036c00305e5011600181fc803b01940368045070607ac0e14005803a0012003c007026501be228800480db079c0024067812a0012032ca07000901663e080048083010400240578aea0012026c2f70009012687e8004808b27a4002403f97e2001201bc32f000900c61c48004805f001c0d4402d85f20012014c37b0009008e1c38004802f0d0c002400f868a0012001c2cd0005002e002813902fe00a2001c0050016000c3f3800f0062005c2048a97064e2b2200bc9b51531003e007801900d6000c3f38321002e04fc61c80230302009e013849b0b76095426f4027827a297c09b40238fce0c8400b80610779005e0078019002e002c15683c30a46016421e8026802f003c00180590fce0c841de80051e2a27a4075829500ce00fc1c98483182e32f2007c0050016008c01883c3000a016400180230062038c69187e70642005c00781810b72023c18780050b7200b4079815b089e06cc5ea80788047003c156800b02521f9400b87e7064204fc00782ad0006016400582a9009a008c4df89c11bae36947b482a909b6191c21e802f212e166c68d80c71ce100be54c8b0f0e5a2c4c41f83cf040234f2011c0170fce0c8409f800f055a002c8ed851d0b2a02340c0827b008a19ba00bc005001e002c02c80dd002e04041ac806e802f317c06e400f877a002c805800508ea00c2005c7e70642000c0058d23001e00140c08d0c801f01941de400b852e0012001c7e5000a000c0248059006e015c0078041087a044427985a71e922b22001c057000601640114003809201cc03683c30fce002c02b804900e601b4190802f00b21f9400b8127000613ca017c0050b7206f40c0802f0e8e1ab426684d3082a19bc0628bcb048a02da039c0050092016406e804100df102408140498092002a02bc00b000a010415680d70785002e1de80570016402a02bc00500ae00c2036c24b0009015e1de80050082015c3f24069800a211415e86df047e100487e85271c921fbc4d8816f2331019600287e7064216ba022c43d008901860028f15187227a40758393105e18745c9405d8f0e27f43ea4059800a017402c88450fce0c8403080310302348c0318da102ea0f6a031c005056a0aec13d815b002a41b48cc406180b21f9c190805f800a059c42281811ae609ec339849b02b643f415d809480bb001402c87e7064208fc200839321fa126c2938c172331016e00285b9030208fc200805b02de0ebc87e85271b4e3f1a02dc005036e100202cc3bd0fca00143f3805900b600c42b8405b800a002c0b4405980ae001423f816280af0014759832f0b5d00b60c085b70b7200b433786c509bd011e36986a724d6011a008c005065e235418a8010808f1b4c353804f108a07bc2df817b008e220c0374055800a1b4c1a44053800a091c87e86d3009e01bc06a90aa802b00144228345012a060415a82bb036a0f5c00a816b0b7e042c8cc80cf221101466e68004805b00141a285b903022424016404f91820012026cdfd15c1012e12480048093035c002404782b616fc09040458bc21d4a021cca5000900ee00283450b5d00ce0c28004805f001487e9066805b00140c083450b72044a014c43d000a01a41978c49072636d4883855c804f126c8c7861d16f5006e002832f1d3a04e420f85c720c5006600290fd19e204e200bc00500621612009c0050b6e21140c083450b720074338400f800a00c427b400d8e36006c3c387d480170014069915907de171c295400983960e4c18b400785a200160038009000a003c0094007802e001400580190026001c19080090302) (ReplayFast.packedGroup 4 0xc0008045000a01b4091800703421dbc21e83f1052604bc0068351001209dc4158d5712fa25fc618899b189242c47d187210f4636547258193002616b2004c003087a001c0d081230022065c00480b28023000c0228005000e048c0d0843d052604bc1568346801b00040018005008a048c00381a1087a0a4c0978347018200fc1538009032e0ab4005cf4904ed00260008003008a001403683f1052606243408e77202619744be40078002000c0028045000e048c3b780c104da053c0068197001e10f4149800b04ee0044153803f06a2355c4be897f1862266c40990b11f460022008cf3d0009002e16680030002011403680050182001c007843d0526048c01981890d0200340cb864708b21dbc1538f691892002c01e84bd0cba12bc49a89992139003e000804500060092006c00301d209dc002800300e1001e00183470246001c21e800500020114001876f07e20a4c00b80b2800f000c000804301810016000800304c5000600280070002003402a86d3009e056c0078d23008e1d7c0188014801f008c003c00300da0114002814f068e1794000800d0da61e7400781970986060c299828d000e252c4af89410516156c28383df00fe117c135400f80060d1c00180450002003402a86d30ad600140a785db059a10f400882a70526)) (q (ReplayFast.packedGroup 2 0xc15384bb001a053c0088001087a000c002804500da00240078087032e14cc627803d1ce20fec4df89c1127226341ae87128023001c01b8060801b10f40018001001a012c073400d887a001c0018001000a0024022803701da021c0158143068e0f1c6e881a10a1e380402b8998801310f40018292800f) (ReplayFast.packedGroup 1 0x180b3000a000c004800b059a000421e8003001a021c00881971a5a0d1c00380371a9e006461c813f030201ac013400d887a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472829 : (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) p2472829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h52 h58 h59 h63 h64 h76 h96 h122 h125 h188 h191
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u32 := (R u96 Z1587 96)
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
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3104 u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z962,Z3928,Z962,Z962⟩,Z1704,Z2362⟩,⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z4005,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z562 76),Z3610,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1330,Z4108,Z1330,Z1330⟩,Z2005,Z2697⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z3789,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,(R u96 Z1511 96),(R Z2195 u59 59),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3187 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,Z3949,Z990,Z990⟩,Z1741,(R u63 Z2388 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,Z1886,Z2580⟩,⟨⟨Z619,Z3658,Z619,Z619⟩,⟨Z1375,Z4126,Z1375,Z1375⟩,Z2045,Z2756⟩,⟨⟨Z856,Z3831,Z856,Z856⟩,(R u96 Z1561 96),Z2231,Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z3308 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1031,Z3967,Z1031,Z1031⟩,Z1775,(R Z2432 u127 127)⟩,⟨⟨(R Z443 u12 12),Z3515,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1220 57),Z4059,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨(R u70 Z670 70),Z3710,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1411 76),Z4144,(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2119,Z2782⟩,⟨⟨Z892,Z3877,Z892,Z892⟩,(R u96 Z1622 96),Z2260,Z2898⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1076 6),Z3987,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,Z2471⟩,⟨⟨(R u76 Z501 76),Z3574,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1281,Z4079,Z1281,Z1281⟩,(R u7 Z1967 7),Z2681⟩,⟨⟨(R u71 Z717 71),Z3760,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1451 u61 61),Z4165,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2164 u105 105) u122 122),Z2802⟩,⟨⟨Z929,Z3910,Z929,Z929⟩,(R u1 Z1647 1),Z2329,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z974 u52 52),Z3932,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1715,Z2369⟩,⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4009,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z569 76),Z3632,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R Z1344 u59 59),Z4113,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2022,Z2701⟩,⟨⟨(R u1 Z804 1),Z3803,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1519 96),Z2214,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z3231 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z3955,Z1000,Z1000⟩,Z1745,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z377 1),Z3488,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1184 u32 32),Z4045,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1900 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3665,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4130,Z1390,Z1390⟩,Z2054,Z2761⟩,⟨⟨Z866,Z3837,Z866,Z866⟩,(R u96 Z1566 96),Z2240,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3317,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1053 u69 69),Z3971,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2436⟩,⟨⟨Z453,Z3522,Z453,Z453⟩,⟨(R u57 Z1229 57),Z4065,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1940 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u76 Z1415 76),Z4149,(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2126,Z2786⟩,⟨⟨Z897,Z3895,Z897,Z897⟩,(R u96 Z1627 96),(R u76 Z2264 76),Z2902⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3351,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z3993,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1822 u52 52),Z2476⟩,⟨⟨(R u76 Z507 76),Z3581,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1293 u58 58),Z4083,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),Z2685⟩,⟨⟨(R u71 Z726 71),Z3767,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R Z2169 u122 122),Z2806⟩,⟨⟨Z937,Z3916,Z937,Z937⟩,(R u1 Z1655 1),Z2343,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,Z3936,Z978,Z978⟩,Z1722,Z2376⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2548⟩,⟨⟨(R u76 Z577 76),Z3642,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1348 u59 59),Z4117,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2033,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3817,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R Z2221 u123 123),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,Z1752,Z2410⟩,⟨⟨(R u65 Z396 65),Z3500,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u96 Z1194 96),Z4051,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1403,(R Z4135 u45 45),Z1403,Z1403⟩,Z2063,Z2766⟩,⟨⟨Z875,Z3854,Z875,Z875⟩,(R u96 Z1614 96),Z2252,Z2888⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3321,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z3975,Z1057,Z1057⟩,Z1794,(R Z2458 u64 64)⟩,⟨⟨(R u76 Z460 76),Z3550,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1269,Z4069,Z1269,Z1269⟩,(R u70 Z1947 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1419 96),Z4154,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R Z2138 u58 58),Z2791⟩,⟨⟨Z907,Z3900,Z907,Z907⟩,(R u96 Z1633 96),(R u76 Z2268 76),Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),(R Z3997 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2484⟩,⟨⟨Z519,Z3586,Z519,Z519⟩,⟨(R (R Z1317 u89 89) u122 122),Z4087,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1993 71),Z2689⟩,⟨⟨Z735,Z3776,Z735,Z735⟩,Z1490,Z2177,Z2812⟩,⟨⟨Z947,Z3920,Z947,Z947⟩,(R u65 Z1679 65),(R Z2351 u45 45),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3182 u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z3945,Z984,Z984⟩,Z1730,Z2380⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4037,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3652,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4121,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2039,(R Z2749 u113 113)⟩,⟨⟨Z845,Z3827,Z845,Z845⟩,(R u63 Z1550 63),Z2225,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z3303 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z3963,Z1022,Z1022⟩,Z1768,Z2419⟩,⟨⟨Z421,Z3508,Z421,Z421⟩,⟨Z1202,Z4055,Z1202,Z1202⟩,(R u6 Z1920 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3703,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 (R u76 Z1407 76) 96),Z4140,(R u96 (R u76 Z1407 76) 96),(R u96 (R u76 Z1407 76) 96)⟩,(R u57 Z2078 57),Z2771⟩,⟨⟨Z882,Z3873,Z882,Z882⟩,(R u96 Z1618 96),(R u76 Z2256 76),Z2893⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3327,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z3983,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,Z2464⟩,⟨⟨Z474,Z3568,Z474,Z474⟩,⟨Z1274,Z4073,Z1274,Z1274⟩,Z1952,Z2677⟩,⟨⟨(R u7 Z703 7),Z3754,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1430,Z4159,Z1430,Z1430⟩,(R Z2143 u58 58),Z2796⟩,⟨⟨Z924,Z3906,Z924,Z924⟩,(R u96 Z1637 96),(R u125 Z2310 125),Z2911⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1110,Z4001,Z1110,Z1110⟩,Z1832,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z556 76),Z3595,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1321 u122 122),(R Z4104 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2000 71),Z2693⟩,⟨⟨(R u76 Z772 76),Z3783,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1502 u32 32),Z2185,(R u63 Z2817 63)⟩,⟨⟨Z952,Z3924,Z952,Z952⟩,Z1696,Z2358,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z965,Z3929,Z965,Z965⟩,Z1705,Z2366⟩,⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z4006,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1841,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z563 76),Z3611,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1333,Z4109,Z1333,Z1333⟩,Z2011,Z2698⟩,⟨⟨(R u1 Z795 1),Z3791,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R Z2196 u59 59),Z2829⟩⟩,⟨⟨⟨Z35,(R u125 Z3192 125),Z35,Z35⟩,⟨Z992,Z3950,Z992,Z992⟩,Z1742,Z2389⟩,⟨⟨Z368,Z3471,Z368,Z368⟩,⟨Z1163,Z4042,Z1163,Z1163⟩,Z1889,Z2583⟩,⟨⟨(R Z627 u69 69),Z3660,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1377,Z4127,Z1377,Z1377⟩,Z2048,Z2758⟩,⟨⟨Z858,Z3832,Z858,Z858⟩,(R u96 Z1562 96),Z2234,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3309 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1037,Z3968,Z1037,Z1037⟩,Z1777,(R Z2433 u127 127)⟩,⟨⟨(R u76 Z448 76),Z3517,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1926,Z2627⟩,⟨⟨(R u70 Z673 70),Z3712,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1412 96),Z4145,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2121,Z2783⟩,⟨⟨Z894,Z3878,Z894,Z894⟩,(R u96 Z1623 96),Z2261,Z2899⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1077 6),Z3988,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1810,Z2473⟩,⟨⟨(R u76 Z503 76),Z3575,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1283,Z4080,Z1283,Z1283⟩,(R u7 Z1968 7),Z2682⟩,⟨⟨(R u71 Z720 71),Z3761,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R (R Z2166 u105 105) u122 122),Z2803⟩,⟨⟨Z931,Z3911,Z931,Z931⟩,(R u1 Z1649 1),Z2340,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u52 52),Z3933,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1716,Z2371⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,Z2511⟩,⟨⟨(R u76 Z574 76),Z3633,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1345 u59 59),(R Z4114 u45 45),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2023,Z2704⟩,⟨⟨(R u1 Z808 1),Z3805,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1520 96),(R (R Z2217 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z3956,Z1001,Z1001⟩,Z1746,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z379 1),Z3489,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1187 u32 32),Z4046,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R Z1901 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3668,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1398 u12 12) u32 32),(R Z4132 u45 45),(R (R Z1398 u12 12) u32 32),(R (R Z1398 u12 12) u32 32)⟩,Z2059,Z2762⟩,⟨⟨Z868,Z3839,Z868,Z868⟩,Z1571,(R Z2247 u12 12),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3318,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1054 u69 69),Z3972,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1784,Z2437⟩,⟨⟨Z454,Z3524,Z454,Z454⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1416,Z4150,Z1416,Z1416⟩,Z2128,Z2787⟩,⟨⟨Z898,Z3896,Z898,Z898⟩,(R u96 Z1628 96),(R u76 Z2265 76),Z2903⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3352,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1823 u52 52),Z2477⟩,⟨⟨(R u76 Z510 76),Z3582,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1294 u58 58),Z4084,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2686⟩,⟨⟨(R u71 Z729 71),Z3773,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2170,Z2807⟩,⟨⟨Z939,Z3917,Z939,Z939⟩,(R u1 Z1656 1),Z2345,(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z3939,Z979,Z979⟩,Z1724,Z2377⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1858,Z2560⟩,⟨⟨(R u76 Z578 76),Z3644,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1356,Z4118,Z1356,Z1356⟩,Z2034,(R Z2722 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3823,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R (R Z2222 u105 105) u123 123),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1009,Z3960,Z1009,Z1009⟩,Z1754,Z2412⟩,⟨⟨(R u65 Z399 65),Z3501,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1196,Z4052,Z1196,Z1196⟩,(R u6 Z1914 6),Z2606⟩,⟨⟨(R u6 Z647 6),Z3691,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u76 Z1404 76),(R Z4136 u45 45),(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u57 Z2067 57),Z2767⟩,⟨⟨Z876,Z3861,Z876,Z876⟩,(R u96 Z1615 96),(R u76 Z2253 76),Z2890⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z3976,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z463 76),Z3563,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1270,Z4070,Z1270,Z1270⟩,(R u70 Z1949 70),Z2674⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 (R u76 Z1420 76) 96),Z4155,(R u96 (R u76 Z1420 76) 96),(R u96 (R u76 Z1420 76) 96)⟩,(R Z2140 u58 58),Z2792⟩,⟨⟨Z913,Z3901,Z913,Z913⟩,(R u96 Z1634 96),(R u76 Z2269 76),Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),(R Z3998 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,Z2485⟩,⟨⟨Z526,Z3589,Z526,Z526⟩,⟨(R (R Z1318 u89 89) u122 122),Z4088,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2690⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,Z1491,Z2179,Z2813⟩,⟨⟨Z949,(R Z3921 u45 45),Z949,Z949⟩,(R (R Z1687 u105 105) u113 113),(R Z2353 u45 45),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3183 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z3946,Z986,Z986⟩,Z1731,Z2381⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4038,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R Z2566 u58 58)⟩,⟨⟨Z607,Z3653,Z607,Z607⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4123 u45 45),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2040,Z2753⟩,⟨⟨Z847,Z3828,Z847,Z847⟩,(R u63 Z1552 63),Z2226,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z3305 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z3964,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,Z2421⟩,⟨⟨Z427,Z3509,Z427,Z427⟩,⟨(R u96 Z1204 96),Z4056,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1921 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3706,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1408 96),Z4141,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2080 57),Z2776⟩,⟨⟨Z884,Z3874,Z884,Z884⟩,(R u96 Z1619 96),Z2257,Z2895⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1071 6),Z3984,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2466⟩,⟨⟨(R Z495 u12 12),Z3569,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1275,Z4074,Z1275,Z1275⟩,Z1958,Z2678⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1433,Z4160,Z1433,Z1433⟩,Z2154,Z2797⟩,⟨⟨Z925,Z3907,Z925,Z925⟩,(R u96 Z1638 96),(R u125 Z2316 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),Z4002,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z557 76),Z3596,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1322,Z4105,Z1322,Z1322⟩,(R u71 Z2002 71),Z2694⟩,⟨⟨(R u96 Z775 96),Z3784,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1508 96),(R Z2191 u59 59),(R u63 Z2820 63)⟩,⟨⟨Z953,Z3925,Z953,Z953⟩,Z1698,Z2359,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,Z3930,Z972,Z972⟩,Z1707,Z2367⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4007,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1846,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z565 76),Z3613,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1334,Z4110,Z1334,Z1334⟩,Z2016,Z2699⟩,⟨⟨(R u1 Z798 1),Z3792,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2203,Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3193 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z3951,Z998,Z998⟩,Z1743,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1170,Z4043,Z1170,Z1170⟩,Z1890,Z2586⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z4128,Z1379,Z1379⟩,Z2049,Z2759⟩,⟨⟨Z860,Z3833,Z860,Z860⟩,(R u96 Z1563 96),Z2235,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z141,(R u96 Z3310 96),Z141,Z141⟩,⟨Z1043,Z3969,Z1043,Z1043⟩,Z1778,(R Z2434 u127 127)⟩,⟨⟨(R u76 Z450 76),Z3519,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨(R u70 Z674 70),Z3713,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 (R u76 Z1413 76) 96),Z4147,(R u96 (R u76 Z1413 76) 96),(R u96 (R u76 Z1413 76) 96)⟩,Z2122,Z2784⟩,⟨⟨Z895,Z3879,Z895,Z895⟩,(R u96 Z1625 96),(R u76 Z2262 76),Z2900⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3339,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1086 70),Z3991,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u52 52),Z2474⟩,⟨⟨(R u76 Z504 76),Z3577,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R Z1291 u58 58),(R Z4081 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1973 7),Z2683⟩,⟨⟨(R u71 Z721 71),Z3762,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R (R Z2167 u105 105) u122 122),Z2804⟩,⟨⟨Z933,Z3912,Z933,Z933⟩,(R u1 Z1650 1),Z2341,(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3150 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z976 u52 52),Z3934,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1720,Z2372⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1850,Z2541⟩,⟨⟨(R u76 Z575 76),Z3635,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1346 u59 59),Z4115,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2025,Z2707⟩,⟨⟨(R u1 Z811 1),Z3806,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1522 96),(R (R Z2219 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,Z1749,(R Z2404 u45 45)⟩,⟨⟨(R u1 Z383 1),Z3491,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1189 u32 32),Z4048,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1902 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1400 u12 12) u32 32),(R Z4133 u45 45),(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,Z2060,Z2764⟩,⟨⟨Z872,Z3840,Z872,Z872⟩,Z1572,Z2250,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z190,Z3319,Z190,Z190⟩,⟨(R Z1055 u69 69),Z3973,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1786,Z2440⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),(R Z2643 u113 113)⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,⟨(R u76 Z1417 76),Z4151,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2130,Z2788⟩,⟨⟨Z902,Z3897,Z902,Z902⟩,(R u96 Z1629 96),Z2266,Z2904⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3353,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z3995,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1824 u52 52),Z2482⟩,⟨⟨Z512,Z3583,Z512,Z512⟩,⟨(R Z1295 u58 58),Z4085,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2687⟩,⟨⟨(R u71 Z730 71),Z3774,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2171,(R u63 Z2808 63)⟩,⟨⟨Z942,Z3918,Z942,Z942⟩,(R u65 Z1670 65),Z2346,(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z3940,Z980,Z980⟩,Z1725,Z2378⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u76 Z579 76),Z3645,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1365,Z4119,Z1365,Z1365⟩,Z2035,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z830 65),Z3824,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1547 63),Z2223,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,(R Z3961 u45 45),Z1013,Z1013⟩,Z1760,Z2413⟩,⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u96 Z1198 96),Z4053,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1915 6),Z2607⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1405,(R Z4137 u45 45),Z1405,Z1405⟩,(R u57 Z2072 57),Z2768⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,(R u96 Z1616 96),Z2254,Z2891⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3324,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1065 6),Z3981,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1796,(R Z2460 u64 64)⟩,⟨⟨Z466,Z3564,Z466,Z466⟩,⟨Z1271,Z4071,Z1271,Z1271⟩,(R u70 Z1950 70),Z2675⟩,⟨⟨(R u7 Z700 7),Z3725,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u76 Z1421 76),Z4156,(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R Z2141 u58 58),Z2793⟩,⟨⟨Z916,Z3902,Z916,Z916⟩,(R u96 Z1635 96),Z2270,Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),Z3999,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1830,Z2486⟩,⟨⟨(R u76 Z554 76),Z3591,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4102,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2691⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3780,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1499,Z2181,(R u63 Z2814 63)⟩,⟨⟨Z950,(R Z3922 u45 45),Z950,Z950⟩,Z1693,Z2356,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,Z3947,Z987,Z987⟩,Z1733,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4039 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z610,Z3654,Z610,Z610⟩,⟨(R Z1373 u123 123),Z4124,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2042,Z2754⟩,⟨⟨Z849,Z3829,Z849,Z849⟩,(R u63 Z1553 63),Z2228,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3306 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z3965,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,(R Z2429 u127 127)⟩,⟨⟨Z431,Z3510,Z431,Z431⟩,⟨(R u96 Z1207 96),Z4057,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1923 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u76 Z1409 76),Z4142,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R Z2086 u45 45),Z2780⟩,⟨⟨Z886,Z3875,Z886,Z886⟩,(R u96 Z1620 96),(R u76 Z2258 76),Z2896⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1073 6),Z3985,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1801,Z2468⟩,⟨⟨(R Z496 u12 12),Z3570,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1277,Z4075,Z1277,Z1277⟩,(R u7 Z1962 7),Z2679⟩,⟨⟨(R u7 Z706 7),Z3758,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1439,Z4162,Z1439,Z1439⟩,Z2158,Z2800⟩,⟨⟨Z926,Z3908,Z926,Z926⟩,(R u96 Z1639 96),(R u125 Z2318 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),Z4003,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1836,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z558 76),Z3602,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1327,Z4106,Z1327,Z1327⟩,(R u71 Z2003 71),Z2695⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3786,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,(R u96 Z1509 96),(R Z2193 u59 59),(R u63 Z2821 63)⟩,⟨⟨Z956,Z3926,Z956,Z956⟩,Z1699,Z2360,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z3931,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1710,Z2368⟩,⟨⟨(R u71 Z310 71),Z3412,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z566 76),Z3620,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1339,Z4111,Z1339,Z1339⟩,Z2019,Z2700⟩,⟨⟨(R u1 Z802 1),Z3801,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1518 96),Z2205,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z3952,Z999,Z999⟩,Z1744,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z373 1),Z3483,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1176,Z4044,Z1176,Z1176⟩,Z1892,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,⟨Z1384,Z4129,Z1384,Z1384⟩,Z2051,Z2760⟩,⟨⟨Z863,Z3835,Z863,Z863⟩,(R u96 Z1565 96),Z2237,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3311 u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1051 u69 69),Z3970,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2435⟩,⟨⟨(R u76 Z451 76),Z3521,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1226 57),Z4063,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨(R u70 Z676 70),Z3715,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1414 96),Z4148,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2124,Z2785⟩,⟨⟨Z896,Z3881,Z896,Z896⟩,(R u96 Z1626 96),Z2263,Z2901⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3341,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1089 70),Z3992,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1821,Z2475⟩,⟨⟨(R u76 Z506 76),Z3579,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1292 u58 58),Z4082,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2684⟩,⟨⟨(R u71 Z723 71),Z3763,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1475 u89 89),(R (R Z2168 u105 105) u122 122),Z2805⟩,⟨⟨Z935,Z3915,Z935,Z935⟩,(R u1 Z1653 1),Z2342,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u125 Z3155 125) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z977 u52 52),Z3935,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1721,Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,Z2547⟩,⟨⟨(R u76 Z576 76),Z3641,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1347 u59 59),Z4116,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2028,Z2713⟩,⟨⟨Z814,Z3816,Z814,Z814⟩,(R u96 Z1523 96),(R (R Z2220 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,Z1751,Z2409⟩,⟨⟨(R u1 Z386 1),Z3495,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u96 Z1191 96),Z4049,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3675,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u96 Z1402 96),(R Z4134 u45 45),(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2061,Z2765⟩,⟨⟨Z873,Z3841,Z873,Z873⟩,(R Z1586 u127 127),Z2251,Z2887⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3320,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1056 u69 69),Z3974,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1789,(R Z2456 u64 64)⟩,⟨⟨(R u76 Z459 76),Z3546,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1235 57),(R Z4068 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3721,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 (R u76 Z1418 76) 96),Z4153,(R u96 (R u76 Z1418 76) 96),(R u96 (R u76 Z1418 76) 96)⟩,Z2132,Z2790⟩,⟨⟨Z905,Z3899,Z905,Z905⟩,(R u96 Z1632 96),(R u76 Z2267 76),Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z3996,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1825 u52 52),Z2483⟩,⟨⟨Z516,Z3585,Z516,Z516⟩,⟨Z1312,Z4086,Z1312,Z1312⟩,(R u71 Z1991 71),Z2688⟩,⟨⟨(R u71 Z732 71),Z3775,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2175,(R u63 Z2811 63)⟩,⟨⟨Z945,Z3919,Z945,Z945⟩,(R u65 Z1673 65),Z2348,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z3942,Z981,Z981⟩,Z1727,Z2379⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1878 u5 5) u45 45),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R (R Z1370 u89 89) u123 123),Z4120,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2038,(R u125 Z2728 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3826,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1549 63),Z2224,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3302,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,(R Z3962 u45 45),Z1019,Z1019⟩,Z1763,Z2415⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3506,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u96 Z1200 96),(R Z4054 u45 45),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1918 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3701,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 Z1406 96),(R Z4138 u45 45),(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2074 57),Z2770⟩,⟨⟨Z880,Z3868,Z880,Z880⟩,(R u96 Z1617 96),Z2255,Z2892⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3325,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z3982,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1798,(R Z2461 u64 64)⟩,⟨⟨Z472,Z3566,Z472,Z472⟩,⟨Z1272,Z4072,Z1272,Z1272⟩,(R u70 Z1951 70),Z2676⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,Z4158,Z1428,Z1428⟩,(R Z2142 u58 58),Z2794⟩,⟨⟨Z919,Z3905,Z919,Z919⟩,(R u96 Z1636 96),(R u125 Z2305 125),Z2910⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3378,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1105,Z4000,Z1105,Z1105⟩,Z1831,Z2487⟩,⟨⟨(R u76 Z555 76),Z3593,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4103,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2692⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3782,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,Z1500,Z2183,(R u63 Z2815 63)⟩,⟨⟨Z951,Z3923,Z951,Z951⟩,Z1695,Z2357,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 Z3186 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,Z3948,Z988,Z988⟩,Z1736,Z2387⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4040,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,Z2579⟩,⟨⟨Z613,Z3656,Z613,Z613⟩,⟨(R (R Z1374 u89 89) u123 123),Z4125,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2043,Z2755⟩,⟨⟨Z854,Z3830,Z854,Z854⟩,(R Z1555 u32 32),Z2229,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3307,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1028 u5 5),Z3966,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1774,(R Z2431 u127 127)⟩,⟨⟨Z440,Z3512,Z440,Z440⟩,⟨Z1212,Z4058,Z1212,Z1212⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1410,Z4143,Z1410,Z1410⟩,Z2117,Z2781⟩,⟨⟨Z889,Z3876,Z889,Z889⟩,(R u96 Z1621 96),(R u76 Z2259 76),Z2897⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1074 6),Z3986,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1804,Z2470⟩,⟨⟨(R Z498 u12 12),Z3572,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1280,Z4078,Z1280,Z1280⟩,(R u7 Z1965 7),Z2680⟩,⟨⟨(R u71 Z714 71),Z3759,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1450 u61 61),Z4163,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161,Z2801⟩,⟨⟨Z928,Z3909,Z928,Z928⟩,(R u1 Z1644 1),(R Z2324 u105 105),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4004,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z560 76),Z3606,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨Z1328,Z4107,Z1328,Z1328⟩,(R u71 Z2004 71),Z2696⟩,⟨⟨(R u96 Z781 96),Z3787,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1510 96),(R Z2194 u59 59),(R u63 Z2823 63)⟩,⟨⟨Z959,Z3927,Z959,Z959⟩,Z1701,Z2361,(R Z3103 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472829 ok2472829)
