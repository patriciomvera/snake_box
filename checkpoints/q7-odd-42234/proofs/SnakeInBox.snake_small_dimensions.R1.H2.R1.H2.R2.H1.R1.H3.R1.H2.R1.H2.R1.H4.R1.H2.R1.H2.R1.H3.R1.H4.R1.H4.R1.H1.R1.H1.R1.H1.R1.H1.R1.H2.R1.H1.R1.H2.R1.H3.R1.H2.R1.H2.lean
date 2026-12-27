import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 105565196386356) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 6510338081)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 131956697071716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56629748359235) (lf 8121098343)) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (lf 3959840787) (lf 16040845519) (lf 130307900350637)) (node (node (lf 2080595991) (lf 16107044871) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 12765561280206010400794) (lf 1859763))) (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568176) (lf 7181475939)) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 5704933443) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 589841) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 68725718605909) (lf 208915598770236))) (node (node (node (lf 1630343) (lf 3162407) (lf 1630343) (lf 1630343)) (node (lf 828759099802173604) (lf 14227767368) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602264933327044768) (lf 1876069)) (node (node (lf 29139004497941) (lf 3539303) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 5167996997) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 15704342533) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 120960574849172) (lf 132507192058063)) (node (node (lf 7084274890716363292816) (lf 16643981329) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977629) (lf 121510733455517) (lf 210014103650366))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 138552693194836) (lf 102816082649251) (lf 102816082649251)) (lf 1017924579749298371) (lf 7449927719)) (node (node (lf 7822230218758660702340) (lf 3359091) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766697) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 10805813403) (lf 12885426183) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 8120770585) (lf 141303419363505)) (node (node (lf 11476983971) (lf 136349643374616) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 6510338127) (lf 1157563658807279808)))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 4362592287) (lf 141302345490653)) (node (node (lf 927837191354318982) (lf 3457357) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 131956831289446) (lf 15906218155) (lf 15906218155)) (lf 15503777987) (lf 8121016361)) (node (node (lf 88520954929301) (lf 3473791) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 121510733373595) (lf 2023655))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 136351925076026) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691421857) (lf 6913024067)) (node (node (lf 3422773267) (lf 3342685) (lf 3422773267) (lf 3422773267)) (lf 4228243495) (lf 120410282221763) (lf 59930565173323)) (node (node (lf 50031738740763) (lf 589829) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 12470404363979179180050) (lf 7584211023)) (node (node (lf 35736342732825) (lf 14630469649) (lf 35736342732825) (lf 35736342732825)) (lf 855786745484361882) (lf 68725987057749) (lf 141304224653501))) (node (node (node (lf 368657) (lf 3195179) (lf 368657) (lf 368657)) (node (lf 828759099802157192) (lf 15435874376) (lf 828759099802157192) (lf 828759099802157192)) (lf 5570601027) (lf 13134568224772871192612)) (node (node (lf 86321931657363) (lf 3457387) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 7315628109) (lf 1071986469458690250)) (node (node (lf 981886983818403986) (lf 16643981317) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362543129) (lf 16510599318) (lf 8855513644349823500462)) (node (node (lf 1335331) (lf 92369177608216) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 139103322218709) (lf 141304224751841))) (node (node (node (lf 647185) (lf 3473719) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 127008828350631)) (node (node (lf 1677910035) (lf 3539315) (lf 1677910035) (lf 1677910035)) (lf 7084346957107568115856) (lf 6375989323) (lf 68727060930637)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 52233044189267) (lf 1153054011731837136)) (node (node (lf 8338730055520019054755) (lf 105564391079976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 12913153249393756454942) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 131953475846196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 516143) (lf 1153045214564942032)) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 136355146301546) (lf 12684992677) (lf 12684992677)) (lf 598085) (lf 7584129065)) (node (node (lf 88520954912905) (lf 1187845) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 132505178595533) (lf 139104127590605)) (node (node (lf 12819112095) (lf 11274616849) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 120960977551514) (lf 17181909238))) (node (node (node (lf 1351813) (lf 3178785) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 119859653066816) (lf 3288670247) (lf 3288670247)) (lf 141300197744801) (lf 15772459235)) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 129206509461699) (lf 13355938164705535475786)) (node (node (lf 87421711769747) (lf 14630469637) (lf 87421711769747) (lf 87421711769747)) (lf 4228325415) (lf 51132995624981) (lf 7449960527)) (node (node (lf 87046200935750735069642768) (lf 15301640209) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026781) (lf 68725718556701) (lf 140754468831420))) (node (node (node (lf 630829) (lf 3522861) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 16912449608) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (lf 91880723694654925561987088) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 1946378261) (lf 1187975) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 8120967253) (lf 1974385)) (node (node (lf 2886000675) (lf 10201137176) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 139103053717709) (lf 141304224555201))) (node (node (node (lf 647199) (lf 3440955) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 125359358771296) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 1071983720075411622)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (lf 434227) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 14832345237) (lf 15033171975) (lf 14832345237) (lf 14832345237)) (lf 136902151184553) (lf 51133398278171) (lf 1153054011731607728)) (node (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 15101321423) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 12482838586) (lf 6912548903) (lf 6912548903)) (lf 105565935485086) (lf 1153045214564843680)) (node (node (lf 1712273) (lf 3342675) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 58829174300739) (lf 8121098313)) (node (node (lf 828750302635278484) (lf 10201636888) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464594523139899412) (lf 1080978823360118928) (lf 8855504637150434525356)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 53332555817037) (lf 17181909176))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 128655746220096) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 15504007363)) (node (node (lf 801725406134829203) (lf 3457381) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 1053955576194228418) (lf 131407546245347)) (node (node (lf 120407060603027) (lf 15301640197) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973103722518) (lf 14765695172) (lf 110620845065368920025317422)) (node (node (lf 123708011454623) (lf 15704342545) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 139103322218715) (lf 7449862207))) (node (node (node (lf 1679505) (lf 3375413) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 126458065109076) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 1062975421309026468)) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 15906513101) (lf 62129722712141)) (node (node (lf 4093911069) (lf 11275395112) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 8120868889) (lf 141303419363565)) (node (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 9298154428528259072156) (lf 141303419248833))) (node (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 136354475212896) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 7584145509)) (node (node (lf 711652314142883974) (lf 3441021) (lf 711652314142883974) (lf 711652314142883974)) (lf 483379) (lf 14966972619) (lf 132507057873101)) (node (node (lf 2214846491) (lf 15435874311) (lf 2214846491) (lf 2214846491)) (lf 1116998273120764072) (lf 50033349713947) (lf 679987)) (node (node (lf 95119098552483) (lf 131952670539816) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 1008928926708908190) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 12080185396) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 6510321697)) (node (node (lf 1433759) (lf 3424579) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 136354743648356) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 7584145481)) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (lf 12550840499) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (lf 33539064422427) (lf 12765570287405265141786) (lf 16510632114))) (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 126456320278586) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568160) (lf 6778806339)) (node (node (lf 5570207763) (lf 3440987) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 113813212455107) (lf 61030211084387)) (node (node (lf 32437673631771) (lf 12482723845) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447573) (lf 5704933395) (lf 62129856929895)) (node (node (lf 1318945) (lf 1187912) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 51133398294557) (lf 208915598639164))) (node (node (node (lf 684626317392527492) (lf 3227943) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792726454291169416) (lf 14630469704) (lf 792726454291169416) (lf 792726454291169416)) (lf 9445602263833815416992) (lf 6778806309)) (node (node (lf 46732801155093) (lf 3359083) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 7315497035) (lf 131407411962027)) (node (node (lf 120409073868947) (lf 15704563818) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 14966907031) (lf 132507192058031)) (node (node (lf 8264866511433774596240) (lf 16644186232) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311925) (lf 139103053766861) (lf 210014103650366))) (node (node (node (lf 918828892453732484) (lf 3359031) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 123159932829786) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 61029808365607)) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833321) (lf 1695823) (lf 68726792478797)) (node (node (lf 10537361557) (lf 12886007872) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 1549291054011318296) (lf 132507191877809)) (node (node (lf 12013854883) (lf 138548666662936) (lf 12013854883) (lf 12013854883)) (lf 139101174472885) (lf 6510338079) (lf 1157561459784024256)))) (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (lf 516155) (lf 123710025113761)) (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 6912811049)) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (lf 12550824083) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 86441664369572614550798358) (lf 16912539772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455803985946) (lf 122060556427466) (lf 2039929))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 138550948364346) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691389105) (lf 7181459523)) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 1089608) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 1744981) (lf 7584210991)) (node (node (lf 53330676293661) (lf 14630920282) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 68725987057741) (lf 141304224522429))) (node (node (node (lf 630801) (lf 3244331) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 15704342600) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 130307497681093)) (node (node (lf 99516071190675) (lf 3539307) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446959) (lf 100344827939109294114947140) (lf 1071986469458690218)) (node (node (lf 981886983952621714) (lf 16644087928) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120705081) (lf 16510402710) (lf 1080995317913600174)) (node (node (lf 2617548835) (lf 98966247473176) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 123709890928797) (lf 141304224751809))) (node (node (node (lf 253959) (lf 3522871) (lf 253959) (lf 253959)) (node (lf 1053937981860438178) (lf 131956025983066) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 131407143297191)) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (lf 8855234388183685070992) (lf 7449862223) (lf 68727060930605)) (node (node (lf 12684894365) (lf 14228185172) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 52233044189259) (lf 1153054011731837104)) (node (node (lf 1351717) (lf 11274879016) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 15101321435) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 136351522422836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 516127) (lf 1013431976714698912)) (node (node (lf 1187977) (lf 3162451) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 138554169589866) (lf 15906218149) (lf 15906218149)) (lf 663625) (lf 8121000009)) (node (node (lf 101715631349909) (lf 1089553) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782372) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 14966595743) (lf 11275477032) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 122060489179290) (lf 140754200477880))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 123158187999296) (lf 3825541159) (lf 3825541159)) (lf 106115557171377) (lf 15369789635)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 129207314800843) (lf 13355938164705535475754)) (node (node (lf 102815008792731) (lf 14630821978) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103820838) (lf 6241820693) (lf 7449960495)) (node (node (lf 106113677910173) (lf 15302008932) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311931) (lf 105180088500219139439820828) (lf 140754468700348))) (node (node (node (lf 9887797121271134814212) (lf 3178801) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 119860995244116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 129757741859012)) (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (lf 91882494582086001678942224) (lf 15906480331) (lf 1941613)) (node (node (lf 4093878299) (lf 10200743943) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 6510256153) (lf 7584211053)) (node (node (lf 3422871587) (lf 116558433779736) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 139103053717661) (lf 141303956250849))) (node (node (node (lf 647215) (lf 3506491) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 126458870415456) (lf 3020251173) (lf 3020251173)) (lf 954875284410613892) (lf 1108012517094375590)) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (lf 3959857203) (lf 14966989007) (lf 110016824881924623227781164)) (node (node (lf 14832607389) (lf 15033491552) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 51133398212635) (lf 1153054011597390000)) (node (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 15101321375) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 6912532515) (lf 116560715481146) (lf 6912532515) (lf 6912532515)) (lf 105015844126878) (lf 1153045214430625952)) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 58829979639883) (lf 8121098281)) (node (node (lf 828746454143238280) (lf 11274616837) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608667668) (lf 1080987069898670224) (lf 9298240007368015970476)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 68725987057755) (lf 2072701))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 131954281152576) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 15504007331)) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1053962173398221003) (lf 131407546245323)) (node (node (lf 120409073885339) (lf 15301910628) (lf 120409073885339) (lf 120409073885339)) (lf 1396149972701069334) (lf 14765695124) (lf 132507192090855)) (node (node (lf 106113677893785) (lf 15704662122) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 123709890977949) (lf 25636487262))) (node (node (node (lf 1286277) (lf 3391797) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 129757741613220)) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 14832738501) (lf 62129722712109)) (node (node (lf 6241394717) (lf 12080021511) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 8120967241) (lf 132507192107217)) (node (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 9298167940976408625308) (lf 1157563659344281824))) (node (node (node (lf 1695889) (lf 3408193) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 138553498501216) (lf 4094009381) (lf 4094009381)) (lf 1026937276964839556) (lf 8121016421)) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (lf 417827) (lf 16040714443) (lf 132507057873069)) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (lf 1116998273120764056) (lf 12765570287955625001034) (lf 203416228479026)) (node (node (lf 99517145063587) (lf 136350717116456) (lf 99517145063587) (lf 99517145063587)) (lf 4362592315) (lf 1843297) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 3293453) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 532543) (lf 12986944728738600452128)) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 138553766936676) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 7584145449)) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (lf 12148170915) (lf 1712209) (lf 139104127639725)) (node (node (lf 6375596059) (lf 16643981319) (lf 6375596059) (lf 6375596059)) (lf 32439015923739) (lf 122610379350219) (lf 16712130791))) (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 128655343566906) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 6778806307)) (node (node (lf 1812127763) (lf 3490139) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 50029859676187) (lf 12885426181) (lf 50029859676187) (lf 50029859676187)) (lf 103915996881045) (lf 6107586627) (lf 7584211051)) (node (node (lf 35736342749209) (lf 14227767313) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 68725718605901) (lf 1711436585126035516))) (node (node (node (lf 756683911430455428) (lf 3309863) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828755251310133384) (lf 15033172040) (lf 828755251310133384) (lf 828755251310133384)) (lf 1597507) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3391851) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 7315529805) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 16107044869) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 16510599366) (lf 131407411994831)) (node (node (lf 8265006124671624773776) (lf 16912449553) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311917) (lf 139103053766813) (lf 210014103650366))) (node (node (node (lf 253969) (lf 3408183) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 13208364209366475784230)) (node (node (lf 7822230220957885309060) (lf 3424627) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132504104607917) (lf 5436465227) (lf 68726792478765)) (node (node (lf 12684861595) (lf 589831) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 1549304248956157976) (lf 141303419347153)) (node (node (lf 12013887651) (lf 98967321215016) (lf 12013887651) (lf 12013887651)) (lf 139101174472877) (lf 6376087631) (lf 3162371)))) (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 126455917625396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341807) (lf 123709890896033)) (node (node (lf 270353) (lf 3490127) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 1035941177349128326) (lf 8121098341)) (node (node (lf 101715094462613) (lf 3539327) (lf 101715094462613) (lf 101715094462613)) (lf 837768498751226002) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 10805829787) (lf 10200743953) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 999920078253801626) (lf 991289))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 12885491776) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 7181459491)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 10404224882845128286226) (lf 14227767301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 6241820755) (lf 7449960551)) (node (node (lf 53330676293657) (lf 15033171985) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026805) (lf 68725987057693) (lf 139104127525053))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 16107044936) (lf 58827831877675) (lf 58827831877675)) (lf 5570617411) (lf 130307497681061)) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 16912449541) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 135254830006422) (lf 1080995317645164718)) (node (node (lf 2885984291) (lf 102264782405656) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 139103322218701) (lf 141304224686305))) (node (node (node (lf 647175) (lf 3359035) (lf 647175) (lf 647175)) (node (lf 1053944579064422562) (lf 136354072559706) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840311491) (lf 1108016365720846534)) (node (node (lf 2080563219) (lf 3449251) (lf 2080563219) (lf 2080563219)) (lf 8855301943827497320592) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 14832378013) (lf 14630469639) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 52233044189211) (lf 1085498367919390896)) (node (node (lf 29139809902627) (lf 116559507521576) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 123710025195727) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 1153045214564941984)) (node (node (lf 1319057) (lf 3227987) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 136355548954736) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 8120999977)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 10671579287) (lf 12080021521) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 1810525) (lf 140754200477880))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 125357211287616) (lf 3288670245) (lf 3288670245)) (lf 141300197728441) (lf 15369789603)) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 120407194837147) (lf 15033171973) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820822) (lf 12544200348022960848916) (lf 7449927759)) (node (node (lf 106113677910169) (lf 15435874321) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 123709890978005) (lf 139104060407996))) (node (node (node (lf 1286289) (lf 3211569) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 123159530176596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 129757741858980)) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (lf 91882494649641645356941328) (lf 14027432133) (lf 62129722712165)) (node (node (lf 6241361947) (lf 10201653272) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 8120868937) (lf 7584194641)) (node (node (lf 6644097059) (lf 119856968712216) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 8265136760400524181660) (lf 141303956250817))) (node (node (node (lf 9961593105864873607174) (lf 3522875) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 128657893703776) (lf 7315234859) (lf 7315234859)) (lf 1026932878448541828) (lf 1108016365720617126)) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 16040730831) (lf 132507057873125)) (node (node (lf 8117414157133615939732) (lf 15301640199) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 52232909905995) (lf 811091)) (node (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 14967070927) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3293461) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 119859250413626) (lf 6912598055) (lf 6912598055)) (lf 1581121) (lf 1859683)) (node (node (lf 1543675923) (lf 3178841) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 58829979607107) (lf 7583899689)) (node (node (lf 828750302635278472) (lf 11275378728) (lf 828750302635278472) (lf 828750302635278472)) (lf 101716973740197) (lf 1080987069898653840) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 12885426193) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 53332555816989) (lf 68726792364093))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 136352327729216) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545760) (lf 15772442819)) (node (node (lf 29138736029715) (lf 3424615) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1679437) (lf 131407546245291)) (node (node (lf 102815008776339) (lf 15435874309) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 14295793812) (lf 132507192090831)) (node (node (lf 123708011454621) (lf 16107044881) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860061) (lf 121510733455565) (lf 25636487230))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 1892455)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 15906480325) (lf 68726792478821)) (node (node (lf 4093878293) (lf 12080701492) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 6510157849) (lf 132507192107185)) (node (node (lf 12013838499) (lf 128653061865496) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 1826911) (lf 1157563659344281792))) (node (node (node (lf 1302663) (lf 3440961) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 6913040457)) (node (node (lf 18143619768341) (lf 3506557) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 14966972615) (lf 139104127639781)) (node (node (lf 4228128799) (lf 15704342535) (lf 4228128799) (lf 4228128799)) (lf 1116994424494424216) (lf 12765570287955625000986) (lf 2023651)) (node (node (lf 125905424130211) (lf 138549740404776) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 6510338141) (lf 3178765))))) (node (node (node (node (node (lf 548871) (lf 3326221) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 4362592303) (lf 123710025212113)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 128658296356966) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 8121016393)) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (lf 12148170899) (lf 53331750412361) (lf 139104396091621)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 122610379350171) (lf 2040055))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 131953878499386) (lf 127005338427555) (lf 127005338427555)) (lf 11806208974138999439392) (lf 7181492323)) (node (node (lf 5570224147) (lf 3277149) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 50031738724379) (lf 12885991488) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 6107586579) (lf 7584211047)) (node (node (lf 53330676293663) (lf 14228267092) (lf 53330676293663) (lf 53330676293663)) (lf 846779546229620890) (lf 68725718605853) (lf 141304224653533))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 828759099802173576) (lf 15301640264) (lf 828759099802173576) (lf 828759099802173576)) (lf 5033730115) (lf 7315693605)) (node (node (lf 83418980732527781374738436) (lf 3441003) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941189365801) (lf 7315497029) (lf 129207851638955)) (node (node (lf 981871590655615122) (lf 16107217008) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543145) (lf 14899789974) (lf 131407411994799)) (node (node (lf 8265006124671624741008) (lf 16912621692) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311901) (lf 123709890928845) (lf 141304224751857))) (node (node (node (lf 385041) (lf 3424567) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 126458467762266) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 131407143526599)) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 6376005711) (lf 68727060930661)) (node (node (lf 14832345243) (lf 1105992) (lf 14832345243) (lf 14832345243)) (lf 136902151184565) (lf 1794139) (lf 141303419347121)) (node (node (lf 15235113123) (lf 102265856147496) (lf 15235113123) (lf 15235113123)) (lf 139101174472861) (lf 6376087583) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 128654940913716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341791) (lf 141302345474209)) (node (node (lf 401425) (lf 3211601) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 131957099724906) (lf 15906250925) (lf 15906250925)) (lf 598087) (lf 7584129097)) (node (node (lf 101715631349911) (lf 1089543) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 123709085573325) (lf 139104396091565)) (node (node (lf 10805829783) (lf 10201735192) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 122060556427418) (lf 141303956299961))) (node (node (node (lf 1220741) (lf 3522847) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744825) (lf 15504023779)) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 14228168788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 5704933397) (lf 61030076833871)) (node (node (lf 87045020344130017658339344) (lf 15033573472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026797) (lf 68725718556749) (lf 140754468831452))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 16643981384) (lf 58827831894059) (lf 58827831894059)) (lf 5570650179) (lf 125909316706469)) (node (node (lf 99516339626131) (lf 3342701) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 2214830107) (lf 16912523388) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 6510256201) (lf 1076488969238724782)) (node (node (lf 6644080675) (lf 105563317338136) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 139103322218653) (lf 141304224686273))) (node (node (node (lf 385055) (lf 3391803) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 1108016365720846502)) (node (node (lf 10256524826167014998022) (lf 3187075) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1466419) (lf 14027448523) (lf 68726792429613)) (node (node (lf 12684861589) (lf 14630838362) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 51133398278219) (lf 9445818464107209818288)) (node (node (lf 55528894275619) (lf 119858042454056) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 123710025195679) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 105565599039546) (lf 2751782947) (lf 2751782947)) (lf 106115691405471) (lf 9445746397716005126304)) (node (node (lf 1450129) (lf 3277139) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 6778593321)) (node (node (lf 720660063086346376) (lf 10200743941) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363446580124630417428) (lf 1008921229322190992) (lf 9298240007368016167084)) (node (node (lf 12819095707) (lf 12080783412) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 53332555817045) (lf 16712122552))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 126456722931776) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 15772475619)) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 102814874558611) (lf 15033475168) (lf 102814874558611) (lf 102814874558611)) (lf 1396146674166186006) (lf 121510330671253) (lf 7449927727)) (node (node (lf 123705863954585) (lf 15436226662) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 123709890977997) (lf 1153060608667254972))) (node (node (node (lf 1417361) (lf 3309873) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 125909249589412)) (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 14832771277) (lf 68727060930667)) (node (node (lf 2214830101) (lf 11274616839) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 5704851481) (lf 13577312605488510795824)) (node (node (lf 6644129827) (lf 123155503644696) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 9298167940976811278492) (lf 141303956119745))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 131956428636256) (lf 3288703013) (lf 3288703013)) (lf 1026937276495052932) (lf 9076870067985174806694)) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (lf 3557187603) (lf 13893198023) (lf 139104396091627)) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (lf 864792845361676440) (lf 52232909905947) (lf 811059)) (node (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 14967070879) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 123157785346106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738221944865) (lf 6913040483)) (node (node (lf 1812111379) (lf 3227993) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 12175256455500821782594) (lf 8120770601)) (node (node (lf 828750302635262088) (lf 12080021509) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973740181) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 14966841503) (lf 12886089792) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 51133398294605) (lf 208915598770268))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 15772442787)) (node (node (lf 46732801122323) (lf 3457383) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 5436448843) (lf 130307900334251)) (node (node (lf 120407194820755) (lf 15436128358) (lf 120407194820755) (lf 120407194820755)) (lf 4362543157) (lf 120960574849172) (lf 132507192090799)) (node (node (lf 123708011454617) (lf 16107315312) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 139103053766869) (lf 25636356158))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 136353669906516) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 6913024039)) (node (node (lf 7822122132367603810436) (lf 3539313) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607919) (lf 15906611405) (lf 59930565189709)) (node (node (lf 6241361941) (lf 12482723847) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 8120967193) (lf 141303419363537)) (node (node (lf 15235063971) (lf 131951596797976) (lf 15235063971) (lf 15235063971)) (lf 106115557138605) (lf 6510338139) (lf 1157563659344150720))) (node (node (node (lf 1433735) (lf 3522881) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 43435608825923) (lf 6913040425)) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (lf 3959840803) (lf 16040714439) (lf 130307900350669)) (node (node (lf 6375612447) (lf 15704580202) (lf 6375612447) (lf 6375612447)) (lf 1116998273120665752) (lf 12765570287955624935450) (lf 2023603)) (node (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 4362592315) (lf 53332690051105) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fe22e848c986f30dc4d746c38d860ea261ec099012e1dc43d3876c98732fc44d94c33986630e44d74c3b936e1c9c3dd4c39934e30de2a789a2986b030c18b4c338c12308c618cb5d138530be2028b91185b0ccc615c907185323b44334c278aae268a45ec8ed1179309637b874e9847269c610c5551345307e02b891503ba083256ec951122a18e456e4c1d8d3e268a60dcb2d066930664df8c178e4a1eea60ac5bf0b15304e1d587b498232fcc4df4c0f86d61e4a606c5b90f65302e25c859298130ffc595487f921a108c3fcc7f910fd301e1788c05880a0cca601c3fb066930062d4879e97ff1f343db4bfd835a0ffc2114bfb860a0c1c0114bf98d2e268a5fbc6dd0f412fd6202833497e71a3c4d14b6386662d8c4334bf18d26268a5f2c33d06720cdc20282f117c91fa647887e895872b0c03a4bef85e20cd25f6c6b70d66130c24f4beb8e5a2e725f4c0c106292f9e1d6842297cb265c1b1899e97c70d5c5f0c2f3075a0c4a5efc5dd0b1d1ff63fe8052955f1c944df47e7955e1ffa3f2c7e70fc92f761e187a297b7030c18a48d380ea1ce440888ab11a5221612682510afa15ec093812b093a125c55e47c187fe1f0223cc8ef11090fc622b84cf08f10fbe1f8805d07dd2ce63e78bd9162e1c3459c4bd98f661ec42e98b7297af187c3108a8b0e762a425eac7a311e62f4e3fd8901156d2dd628a8b7497a302d407c4b1787ce2c5a5e7c4d909aa194a5e6c743044e19ba5e4cbc91797173438887ae97932d043d787b10b9e2c5a5e3cad9096d2f1634e8a4e9743122c5d04bc389b611ca5e0c021091219b4339874304512efe345867f148d2ebe5d78bbf13d61a445234bbf8d3a1a3c4f94bbd8e861dc25d7cbaf15012ece5d887110e262eca5ddc031006624ac3458697177324fc49d8bb78c5e195a5dacbb10e1e1c345d9c8c300c60f9c3d94bb18f5e1ec41f288c2975f293434b89f8975b2eac524869713e92eae33e867f13d52b2e2ef8a6c9187171456545758f4a23cc3fd88c311c21ac42ba877a97530f8c1944ba78be21842573c74315cd2e9639087c296cf05b426f8b6697470b841244ba18e8219b25cfc29100c52e7620287bc973708543374b998c6e19b25cbc787067a1e525cac787122d2e3e3cf891f962223ca081c9490f0e25240818917867a1e5a081c9490f0e1e5c0818917171e247c0738029004e0dcc49282f1062e21643fd89010f0e2e4e2a485dd172310143df4b8f8f0e040c48b8b8d86da1e5a5c5c2090ca92e263188782970f08245c2c63117071bd432a4b8186c62d3a590c36316412dfe18183cd064d204e1b182e708711fce03a87f310252df61dc838896f71e043654b798f0e1e525bbc45509192d660a183a88207040c5ac4b6b8e12018a5adc3e30f652cfe37a876c8207040c5b589248e6b1cd43dd410396ba040c0738405167d2d4655587a2967f2cfc48f82f10f0e00a401385490bba2d4259fc7871626246c5ad89350fa62cfc4a24b758e121dca5b9c70d16cd2aae555885c915f1eec58888ae96e30af40444b6f8bca1cc43e24b6d90b621ea5b5c9290aba2cd449a485b91ee216a5b4c5eb0a912d9e387806296cb1e1c2a44b63960a1ef25accb5912912d86396866490c7218c481887896bf214c413c8ef104d2d763c3879096b715744944b598ac224a25abc19f08312d563df84eb0f792d4e03a812f101620a6478882896a30c5c57dcafb10b12d3e1738440969b0f641d14b4b88e2018a5a4c3b30f452d1e3bd8859120623825a2c5f50966164a5a1c46b0a712d063898062967f1a744944b3d86e21e4a59dc82911e2208259cc5d10f5d2cde47b88f4966b1e1c599c7d70f212cc62f98548965f0d9c3c94b2d95762162595c5df0f7d2ca62ee8548964f17dc2a64b258a922c8e2ee87be96430b9c2214b1f8e4219ba58ec7210f792c6e25a8592963316d42c748618ff2218258bc3e500c52c563e5879496270dac3cb4b1192062402587c59b0f452c361ff8420908723ac4214b0b870e21b63fd886c961300a40138316960f1bf43d84b0591da241a581c36716031f543c94aff8c4e1dea57ec7fb12021ef257dc7fb12021efa57cc7d30f212bde416884d91a2213257ac2f307720c4a579c6e90dd6014a578c3df00c52b662688ad895df0bc448089070ff61fd442c887910ce0c5421180fd06692bb632b865509ba1c2c0314aeb8cae195426e847295bf13fc56f4ae984ce1b42573c74101112b963c2878295c7188436e86b095c3240c4614adf8582022256ec63b00452b6e269859095b3134c3d748bf91ba22fa56bc21b043a2ac6558800e95ab0c4c0f5865895a702ec18b4ad1833e163a45cc1430b1d1fde3fb88b8959f08641994acd8c6e1e0a565c5c300c52b261ee8ab8958f0c241858022958b1b2c368829509a6018a561c80b1583014c3f5c7eb0ffd1f963f2800e957f18f425a86ce957b003c02987e511de1ff255dc90310c52ae6382870300c52ade20587bc956b1b9c559c3c30f412ac603a87e911e2202a557c7eb155b202c03a4aab8fea23e2554c45908ae1b22553c203060e0c84011846f0a792a9606c853c954729643408a5c9543036c06c8063131e0d244cf4a9f868a0d2c5004a9d953a2a0c545867915292a7654e8a7d0d022a0254ec67b0d1a2a2254dc02f015e058c0a2807700c5) (ReplayFast.packedGroup 6 0x32460b28590901323bc4044c8788ae12e2640c02f02de2dca61fc02f006614fa5fdc2f306252b7636e879e958f26dc34189a2916f24544a88bfa913723b444d486b873e1e0a433c8ed116d218e3a488630b7e269c2dc8c3690c7271c61189c30f0e1fd402b80550b2a15240738c9110c6265c4358ac707ea266c3fd88f911da219c1788097012a01e403b840b0836323c19a899f067a10e2563c5950e92308c4e187f50f0e15240738545012e025448a8951158e116c22a85930a7a0e541cd8c5d0872267c480c405191d21ae2ca87491846270c4e387f50f0e1524431854512a201ec43580f30f062b7461f48f58faa3182435c99705e21e1c2a480e700f201dc02b891512a201ec02c898f01f20d0c0598901066a219443588f7110223d448687fb0f3e1e8c3de899b0da60eac3908c49190e3202480c07b00b22402431c749192216d44d78c2313861fd43c3854900ee2544619898f01f22f443c38549016601ec02c886312030fe42058c931335218e3c385490166039c2a289c712022c0c03c807700f601644cf8419035a0d24649899b07660be421188630669324e62483a90f063216363859292031e1c4df8c850f7a240448188790f2e0cf41b3836b133e264c0d682cf084932463fa8c2313861e1c2a480e70a8a271c04c809500aa01642ca85db0c321f4c3eb89bf133e10146478997190a1ef448288f711ea31443cf8b4913761b9c4cd8c7f136532164df8727190a26dc2448c3c991f0bc45ee833f1919308e61187490b6a313259fcb3f1365323647c8c8b98520cd2644c88110d532063c186c90d9612d40f28c809817007c0598c0a990f164c36383a6990b1c9c39289b70c6e26ea641c40b066931f603b805518f702dc0a24c798dfa30ea637c789003e122407c854c987b24544a88bfb0f052f961b78438954f02cc1d147498fea026404a805500b21d244d98be50baa176430c87cd154e26fc34689c2984b1e2463d4be5984a270c63c8be498730c343c14c2597ca30e43a48c6f137e318404c809700f201ec61e8c250ee52c163bd87bb160a2392637c9b318c219e44db4c618f0a1e4261ccbe50e9226cc3fa891500b21f1c4df87870a9230442a28679136e122423a8c5d0a7930463c3879697cb1fd404c809500aa01642eb86190e9230445f289c2982326cc3e98c1097cb1d2461c4acd844619ba48bc78915991d263a4805500b2175c2ec89c70fea165448b89c317ca315e63789b697cb270c4e387890a92268c62b8be5132d315e3c485450a92039c2448099012a186463e88f911da219c62b8c61137e1f644cf840517dd31f648a895117ba1fec4cf899b0fb22b1c4df8b8918a226ea5f2c0e70c5e271c4e18be50d3e264a5f2c0970126082432a824904861b4c10a879f11f230a45f249178132025430c87d30fae1e1c2a4899f137e31f44cd891717ba31444cb89bb18ff0c0c5c4491781ce26fc48b88f31206240447c88ed10ce101419c87bd042a1c843928727137626dc318866e98fb039c1ff8b4911f223cc476890310ce24043de87210e4a1c9c4dd89b70c6219bc3cb8215067a0ce23a4c9a30e92270c63a89af0b9215544d34c7b8912151263ac55b1385236e46e88da954f1f2430c47498f0e1d243fa805700aa24544a880590f2e1e443d387c90baa31d463d862f0cde19543c1823903c62a9c1064c7b92a201ec5bb854498eb254403d86530c5e18cc246854498e7115c329474980f2015c02a891512a201ec02c8c730e9231ec4e18c7d18fe1d343c286530caa1e4463a87c90baa11bc25b87830d9e3206563826898ff01e403d874a98fb01e403d86fd0e951d2603c807b0c6218bc3a44c7b984631e62e48c4c98ef0c1c3c14c7580f6016401081db096e1b3a639c7f50132025463889c3189a1f3430c4c718e0e026404b87c70ee531be34389a298db18bc104865698d70ffc3de480d901a01d2634c7210edd319e20582f90f7e31966158334916322cc4584c518dae1e7a624c01f0286302a623c0e7066930ee25a8abf073e164a619c09501260db462a4c1f8da619523fdc3b90f451fd660f87fb0fea2de44e147f5983e311c4e38c330bba165462b87f48ff7307c62389c7186617742ca833d16ba270c3facc49137e1a344d98c650fea1fec3c489011875312604c809718a11fd604c8097012a254448a8c650ff624043dd87bf17221c841fc840b133e266c21f83ab079a1e8c4cb88f905e21fd442e831501761dc429e89bf08de2b1c6244c658132025c479879f0da61dcc631c9bf18c31a644d14c5d80ee254408680ad01f1316647f88610625307e62385dd0b2a01ec03b86090bf216142c38c5913861e1c60f48d79202240c46b4c1f938e31743ea89bf0f2e0dc41b3842f086a265c63089010ff623cc3d1879f07721b4c37386d7133626cc4dd83a30c62307c32a4c6180f225443dd87bf182e1c84393840b137626dc4cd86370cde2ba41144c5f8e9a1b2262ec07900ee267c20c8b9112021fec47987a307560f0c1d989971336316e18183a298b318246264c57812a024c19e834506a2265c4c78c5581b2047a629c91f0f4531463b987710da61c84627c79f123e1eea626c9af0ab6268a625c9af0aba268a624cc170e4e26ec56689b6988f30cc03d80770b7e17242fc4c4585e20c4a621c0d3065931061bc80d906fd)) (q (ReplayFast.packedGroup 6 0x20ee478883a902f23c440b482f91de20ba423c8ef108d21064778840903f23bc40f488991da2222229c8ed08a5223647b8c9a910723dc450486f91ee21ba440c90311050a064408280831722040c54875910221d2276c8b309d9201e4598806911722cc45244cb91ba132a3bdc8e90ef52226472877a910723843bd485191ce1dea294c8970a5120be449852890232264294480f912a14a2276c88d09d9132e44484ca900f222c26544539106114a140c8510501062e417818a80eb204403a4803901e01d2029c80700a5200640080528fe3200c029400f8fe2003a3f7c7ef001d1fb63f6800e9a371a043438a4c95d318fc5744aef86862bba5e0c01b17812b5e01b8ad698df006c6374bb58f9e2ed2550c02f1541341e3188d0696c3189c5b04b4d86062d325e6c63b179903be01a80ee85a7023c16942d5811e0b520d7c08d035d06c604681b0818f009c06342d1811e0b420fbc02903ed087e01b821e8a1b02442864ccb850a332a656c7871959333e3e58cce9a070d9c5bf4ce3812e338a65dc3631975328604c8ca096ef01045bb4bc380662f0a5e8c03d17a1146e04c851a891b01042464477806611da022c03b0089147604c851c8a2f026428b45198132146206ec02f01b9038601780e081bf00bc06f40e3805e038a175c09705d50ba604b82e8838302540e041c7812a071a021c03b0085070e04a81c295bf010456f40f9807a03e2114c03f045111ce019847281cb00bc07242ed812e0bb2109c0310425071604a81c4845700fc1154475806611d223dc03308f508460188210841f00c4107420d8062083265bc095196d33360178ccc990f133c64343f180660fc2671c28305d92e660d6835508452b9e0b985db154701841fb480b99c62e6452f880b06de274c216842f154625ac4d38415082e02242af8a550a2634b2405cae710161e2452c480b9732297c551880b1a521ffa405cb9914be202c551cae70f122e645514cdb8faa1e625ccc78715cf338c4b589a7082a105c0448b991a36336c1738ae70ee2144c5208a55167a156c52f4cdb94ba336c6814d1f891619da681cd0314bd2bfe46b87bc91c723dc4718afe9a37347c52c8b9919c625ac4d38415082e022468d8a550a262cf452f8d29085a34b62f886189a5325ac4d38ce3082a105c04482e71a52269c497867b1a461c5c52b4d2987a206f42214d1b9a520dc41b78d1b14bd2d9e1e98b67088534a66948cf49a5706ec2214d2997321e4a692c50109e61dc2691c76b09ea1dca68fccdb15472a8c52f4d1b8abe274a66dcb3d17332e643ec8d2314a92e66671842f1a36297c68f896b134e105420b808907f22974692862f1976336c50282f11732122c6944b9989162e62694c6731a4f08545b14d2594ba346c52f868d14ad348e68d8cf49a4312cc31b87450d91347e68d8a5f10162a8a68dcce31a1710bc3cb4ce39482346c52c8ce305ce297434c8d0114bd339622a867299c7290468d8a590f12290468e8a5f19c6342c5208d1b14b2347452f869914ba269c4b58ae719ca11040c9818f0a9133965208d1d19ca297a68ec3710f2d346e4d3892f0d061a1c33e8a5d14be295c17383710faa1e4c21d877d07a20f3c0318717179e1dca464c8dd119134662ee86129a2f10443de4d158d7a1952685c9a7125e342c5208d1514b2342452f86990d26297452b82e70ed618bc3b8871707a210fc0de8ca117431e245d04d15934e24bc34186870cfa297452f8a5705ce1dac1b8871707a210ea689c6c10b21342e6858a5f1482339634c8ce499b70cf41a28cda9a230c4c42ec8ed10b9343e3c487829a1b081c32a48c591ee2312685c7d514ba29043418d0114b134263c28b3c99e7274c2b08a4090171f643ffccf314a90ab6677873100ea202c47887ff055a1b9437180529a0f1bfc3648d05899e194a681c699148134061b88cff8f0a1e5a67ec199074533ee28a861696cf1ec45b387b299f31be437d806299ef2ae43d84af384be0e823f3c7290e562bcc67587e7055933d652f8cf38ab62902404c80900e92bce6758cef15e533c6144826a99cb29743ec8ce499df16b4676c3cb0f450ab63d0879f07960f242d5805285570ab4155833299d7104c2f187be99c70dbc6714af38fce2bca674c0c107960c52673c15f062933962ad8a54900b014c455880499c715844e94ce18dae1e8266fc59b14a533763b584d90ee1336e65d8a0499b3305c48f8c5099af06f421f4cb999721eea3f4c7e9001d215616887eb80a61fac42a4b7b96f60e8266ac29f053a0cca669c2650741334605d8314999f0f4c3d84ccd815e058c0714ccb83b60842664c1e303c20e82663c59b0f3d33163938a589987247c3d04b998e421c945cc8a5a9983177c65fc72d0f7532f613383a0997708245bf4aa786162a9a65cc5dd0a8932de0c6816103852dae2ae8a40958b0ea41d0816515891c5e3858b6a8e2b1c540308716996b0be420583889967017c02e8718996316fc3d98caf8b1e162c14a816515b2018a656c19b033e1522586c9f114ee287c1678b0c9957174c2e88062995317342e78062994f017c03083ec994b28941d98a3895d72bac651c0330cad328626c8516993f0d1c64ec2f907f60cca64dc8e30ef532660fe865496e300fc5b84bd997b2325e01780330a79325600f80211871324e30f8621150d) (q (ReplayFast.packedGroup 6 0xe22651c5bf0f661ebc14a8c3f1962328c0b7806315b2164469cc0af1a71328e14a85bf187e14fc26e847500c6115c64841af994606bc5048a051bb7153c50141af994606bc5ae8dd194f229546e7c5551489366639d866c9b2321d448644e593ae155c52243b594e61c9c53b41af9946376c1da81ae897f0bcc6cc43b58aa2376c163c69f148106be6e881af1b9e34d2140c727156d06be48588b1120a220c48382f307022d7452f8949130a2704536851f0b2e177c44485530afa15ec30e8127025604a424a81af15060a045488d910dfa1ec43d786cf02e60a1c15d85d504d2136c0ed8658850311444828883121a2214316849709361aa43f487e50ffa2ab41da81f1058e0a020d7c45115f6188431287e9001e20cc44381af0c0a12fc27284a09bc7148429187e49bc31a5c5204ddf8a9e28b25b5cb6b13a5376e4f68ddb1bbb15444fd4ddb93de27b42cb851f1bb627a43c3879506e6154c4e44ddb8f0e177c4ab891b05e60ffc1d687bf120e24144868c29111221bc44187f907120e1c2bd8b99025604a40eb84510fd220843ca80ef067a0cd26ecc5dd01ce2d926ebcdbd111a375629387ec9ba710845fd822f1ab937262ae89e29947328c6e489f316ba27ec34989ea9b93328c6e44dd196ba2a626e7c5df1b9b2d745364dc99b922d745418697149d372e4da89791585372634a8dc78d3e291a651cb5d194636d26e2c6551b6e28ca6e1c725156d328e6518b5d0bbe37065368dbf8ab6290a6dec62b1b7714944464db9875a0c526dbc1eb17c5328e5ae8ca31b6b27c46d9ca790d3e2912651cb5d194636c654c8daf8ab62942651cca31426367e2ad8a029947328c6cf86891a9d36b6344868713d5367e6c689fa9947328c1ff83ad0f7e241c486885d0ff2369c3178d9f06ae2f8c21082351a9d367e1d689fb1b3e0d4c3838dab97f636a60f586549b4f0eb454589f506ae2f8c11a84209947369c6d489c313f6293c51e8ca30d3a2a526d4c55b1a9e268c516869b194629326d3ca8b0ab62922651c62f19461c1c5d086531b4211c43b98b1705ca32ac3db4da58cae194c6d1c293041936865e785169b3f27ec6c38a949b3b0b3c2104d9b86b6353a6ccc3b503e20c4a5e3c6fd178e32ac3d74d978a4e14940948ab09b2b15744e44bc78e2618c43d88291050e196436586cf08de13ec5e34d918c621bf436487af0f622b646c84d93881635726c8c1730ba9363e3fc890c9b1b34d420583410432362e6158d5c9b13102c5674d87859e0d4c2104d8586e61e626c1c31507122e64211814f013e05e46c0c12f018e20644154b058c4e1cb45824d7f8c5e35f63c2866c9af711bc2304d798c5e194a6bbc4f10a2d35d64a589c313562a426b9c12b157935c660b89f89adf24143df4d6d903220024d5cd670ba6174455c8b170f6122564d5801b002e006444a4d6b85e622326b4c3730f29359e3d787b307ce2ae2411c8231019359669a8d63911a24126b0c1af0fe220da57dc3ff15f624521b0cd6106c20d5c4f24d6193d20d6c5004d5f869e0d144f24915875a24526aec2f90665096612c86cc9ab714f422a854a9ab329e42cd8a6c9aaf34ec22e854a9aab0fec1d98420958b099c5624d5381b60f841944d5186a20d3c4e44d4f93e2156c4f54d4d9a6a28626a5c71700c611c432c4d4985760afc0f44d47844e19da6a2cd351451350e1338cf90d95350667c86c89a7f1b4447b82689a7b13f427c84609a77010401e854a9a6f34d469b47238e461ac269cc199028934de5c88a169307260c54786dd1501328e0188ca29a6b102c3df4d33943e34c650c855d139934be51182f908160e1a696c63f1a530c143c14ce38c7a1e0a64dcc9b1997332c2ad856113ad332e522855f13a1326e53c89e10aba293a5e4c6390cd92f06348869b15052d9e182878303be0c9a4c5c329065e0c141074045812601124c3c347069227224c1c6d70dce29fa4bfc9fb1452284c4b18a8292f729c42cd8a6492ef00840f284b70da125ce31e863f004525be29e81710a7125ae14186ca92cf115c235895492c70ee4373894f12bb2aac3d04959808200fc33b49558d9223dc38f48f183b623c24a8c6310d9619540f288f0929f07cc57a494386560ca4148820e927f12d42568585126711d429c491585e60d4c0f9831292070fec1a3842091ef1b2414486d091e30a1410648ef8f9e2d9a476c7d1179123ae31c8bc08047251c01148e7925e239a472c92711c923864a788e091bb24dc46e48d192962342459c943116522ae49588aa914b248445248a19232228244fc93f113d226649d8898912f247444b48959266225243bc91510ed00ee016803a91d300c46654089855e338a022c02d0089010e01680428037006c04440198032022200bc0170111008e4c1802291cf25ac01148e592c6008a470c98b004523764b9802291a3261c01148b392fe008a455c967004522964ae802291432554011489f92f6008a44cc9770045225e4ac8022912b25bc011487792a2008a03fc07f004501f603e802280830104011403f807e008a01dc03b004502060408022807b00f4011405390ee014a007c877001d01d645580748fdf22ac3f7481d91562072401c8d110051fc646887f0901f23ac40747ed91d61fb2449c8eb113d20f6475883c904723ac411481991d62062424c8f11091) (ReplayFast.packedGroup 6 0x3a3e2a889ec9d1b38a467a4e8b84961b2a0d7cb5d035d3a261dd87a104ea0e1a641c2f919053a1e1ff8e82835f06bc743438b870e0e2c180812e9d0f284c742cd9f14113a0e1d981ad08453a063c38ddd85f238aa6d9c997002e006c00c88a492a325443c14cdf8b52337a0d7cddd035e36cc4f889ef1b9b102c73b4db39b9a2d746d94e7f87720bcc73ec315017639ee3fd8e798b2a14ea71ece3d0ca937366ee81af081639dc6df8dcc9cef166c2ef87fb123e1efa565c5a90ff623cc588855115961efa72cc181014a04ba6eecddd0ace06bc72c89f108160d045a9c9ad126a25c417983b91cea23e4479885d10da2c4418a83890f7a1efc5aa8151013e392c0c28b529ceb0bcc1dc87fb0f4213245858e6f02aa057c1c48e73862a39c642e88709cdf16cc3f888a69cb337742b381af08163964737833d1abe2de44fd4e6f9236264417983b91bd639bc3df8907120a217459b886f17f60c543fd8389070e09cc0e6809f0b56200440287f1107a213c41681f7025e2fdc03782549cdf37ac4ab899105e60ee42f185e11cce23e4479885d10da2c4418a8389070e1ef404f8dec9cb30d0472c4e6d8032234272ccdeb16ba001a706c2f307721fec2ca8e671ae21efa60dc10318362c226f5c2f3077237aa003c56705e60ee4003856705e60ee43fd85ab1cb2399c3df8907120a2174614886f16120e247068e4e800f23e4479885d10da2c445848bfb097e0c541c483870f7a1efc0f6809f054e178c097882b105a206442680c704aa1abc444880f000e39a42af89c09ccf17f43fd4e2d86820bcc1dc8e2d1bd733bc47c88f310ba21b46f54e2d934a24b42b382f3077238b43df8907120a21746148b3710de0cd43fd8389030216ac7274e2d92d22694496856705e6399c59b8e2c9cd733bc5558ce89cd317842f182f30772399c47c88f310ba21b4588831507120e1c3de80bd1bd9399e2f085e305e60ee43fd87a10b562c2c5608805155a233473387bd120e241442e886f1c9e0e22733c2f307721ccc153872b070e1bc4438885d129d2c2e1798b0a9adb35b40634e6581760c62731c72d1515398635582549cbf133428b4e5d817614ec4b44e5b8a76297a72cc9c11caf156c4d04e5597f612fc729c1ed1579394623785389c9f0bcc25f83150fe2027c416812e9c9b002400685289bbb06bc2058ddd16ba36d2725c2f307721ccc39b82a714ea29cc1c3863710e221d442e88ff17f6253c3d081eb183e29c2724c2f30772391c5aa8907120a217459b886f1bee12fc3fd83890b5e2ecc41387fc9c8f0bcc1dc8803101220b472387fb0f4216bc2d887fd161712fc13a8b0b10b1391e17988f911e621744368bb30711377617983b90b521fec479886d16220e241c387bd0f7e178c2a789eb11f2159c1dc8341054e21741798bfb097e0c545d981ed0a5e20b4444884d0d5e09526edc5e10bc637742d487fb11f221742b383b90aa226144e08aad10520d045d9c2f31bee0c5405f812e835f0e040d78bb3132e28546ed8ca31409376e6ed8a089c8b28443938a0c9c87283c3928a109c83348c28b4e3f8f661ec438988c29c77189431187e8976706bc1c08bb314f626bc71d8ca314a938ee5ae8e3a9c7b18bc3188a730e5a29d2456c3ad07fe0bcc42c886d16220e241c387bd0f7e061415384eb0bd31fcc45685e89c77373c53c4e3994ee1c9453a4e378aa6278a71ac5210a461fa2719c6310ca9362e10c8d8b0f7938c60f082689c5f216c716c7871c57219448283350f7e039c5944bb39c562eca702c3ad1c0938ae5ae8e298aa2389e2a78a4e8897112c4464e25875604841c44823866a0aac41180ee9c4720ac41687ed109a388670482549c3f04842c746018c02108a70ecc61146d386e4938b731572384270ccb111a6d385e3938a3695ef04bc57b82549c2b154c4e74e1395021c9453f4e1194721c9451d4e0f81de0cd2706c1810669382e3488a349c131484703c62b111138160618b991c072db418a4e01957237fe31f825d0d9537f63c287929bf70eb40d384229bf3153c4f54df785e60edc6d8c0c506292ece0d78b5d176636c26fac193087d37ce00d8017007d37ae18a81510711368e3c4854889871acc26186b69aeb195c32981d91b4534e6414884904aa0e34658c09f025d2e0e3178b82983318bc32a4bb39766297c16389ec97830bcc1ff83ad1bd52ece2df8c3f1a7230641ad8353138628f45d98bb517822a5260ccd390b7e1ecc3d78295187e0e046f98c190bba32c42c7858b00b201ec4e18a9b0d2a14fc4d986fd190d306669c85bf0f5e30fc1c08df51aea1a546fb8bb30dfa1c1c60c89ba9bef16fc61f89b313562ed453f8c17150135d62df8c3f138635d45da8c17152937d62df87b30f5e0a541f6816f0a7537ce2df87b307560bcc6b8cdf3120d34e62df87b307561ebc61f82f30702264c4fd8caf1ae2241c6f9836107ce2c5c56c84dd0b2234e429f4d718b7e30fc4c98caf0bba1efc1ff89e913562ed46b889f69be7217418a8df1817614ea6c1c90d0ff22414437890710ba0bcc1ff83ad1b0537be2ae8a509bdb0a9c5a94deb862a0e242108b990846027c0a782c9018e20644064caf8f6632bc3d74d81813e36026f4c69114b9328e2df87b30f5e0a5461f8cb119461bf4388806302ca05bc2c8853f1bcf13e46434de59b22)))) (q (q (ReplayFast.packedGroup 6 0x25847344d8388161efc4828b371b892bde00382c9035e2bdc6c14b3b90b638aa57bc5e30bbe0ee41798af708160d047338deb11f223cc42e8c2910da0c5419a8389013e03bc59d8e589bf32cdc7154ded804e00a418c4af78bc6177c3ea83b905e60d647358af70816399c47c88f310ba21b418a8af5097e0e241c380bd03da04bc416884d16221ef4395872504a9376e2ae89649b070b241dc8d35120e241442e8b370ff616546c14dc5868238326c1c2f30a7602ec1a083149a73241c482885d166e39f25e0c0bb1cf12bde2ae8a4c85930b2457b8bb39bf227b257dc3551c092bde00382c913fa0e0457b85dd0bbe27bc2df8b650b1e14ec0ca80b31d32035c0a24af78a560b240d7800713fa1f2c4f483ff12ae246c3df8907120a243442e87f91d5a2bdc4f782f3075a0ffc43783890256049c1c3833f185e2fec18a82a303a209cc7004af78a56159c54dc33f1b050b2600381af15360b24530854f14a10b2617987cb0f8e0b2457b8ddb07fe0eb41a982cf084221f443d887910ba21bc588831517f612fc1c487bf0f7a2d540a881ed030a177c395872512da26a469c8aac95ef0bcc52e8a6b130225144de8a3b1b8a177c28f859707fe0eb44828afb111a21bc4418a810c3a0e1c442857b04962a3c24a86fd0d9d0b262b38af7120e2414486886f0ff20b247178dda859321741798a5d1302251451d83ff075a0d4c6fd8421062a2fec1c48387097e0b2404f81ed1c462eca57bc56705e62f046f685e31bb60ffc1d68353059e1ef4210872b0e4a21f443d885d10de12fc18a8bfb07120e1c04f815103da2bda6f6c7bf07fe376e6ef8a2e9783159c1798a5d130226f451d83ff075a0d4c3df87bd16aa1e1c715885b10de37dc6f64a9b85e614ac54d8bc11312253453785df1bb628fc1ff83ad06a61efc4838905121a217443787f917f60c5425f838707123ab421081ed024e04ac1648e009bb72a6c5e080071bde278c6dfc37318212f062958007035e1f2c3e38bc11bb6241c482890d10ba1fe470d8dbf1c5f0ffc6c3c3ad1b0d36fe29587cb0f8e2414483885d121a1fe46df8e1b90de0bcc5358981128a28ec1ff83ad06a6108c210831517f60e241c384bf03560b2404f81ed1c03031c40a88470fca36f412a4ddb835e001c3e387cb05e637146ed83ff075a0d4c16787bf0842177443e8b651852311a6edc1af000e1f2c1c08a310bbe34da6e2ca6b181228ea61fc3ff0f7d2f060d780070f962f0448687f91d5a38a25e0c3590f8e1f2c5e082f30f7e1ef45aa85df0bc625b44d48a3114d60eb47568e9d0e5621f4401885d105a2fa418a80bd025d2f063e583ff1c512a6e003852b05e606bc2b3840b15362f044838ea9185228fc6f789e306e60d04199821919fe2a325e0c9c5131214ac17987bf16aa17742f1878716ca039c1a083351c5638bc55d886f10f22f0451f87d51b892a6e2058567000e14ac0d787cb0f8e2a6c3de8ea91b7e28ea54dc5bf035e001c3e585670a560bcc1c087211bb62a6c4838ea910ba267c4e783410a7602ec06b83151c36304a54dc5bf187e1efc2ee858b0b1e14ec29c84cf08ae3a6406b80cd1536051402b808500fa38046434ddb835e001c3e58ddb1c5315745164ddb8b7e159c2958ea91d3a1efc0908bde9b8b2a5c34e8a509b7f1a745164db58a763a642c74d9b89ee12e26a6cdd10b211286751858a858f297c7148a78800f12844fd82c70682001a67ac6f50ca52b2e40c80c6800f29e41dc82f3000e102c52f8acb0b521fec479886d16220e241c387bd19ea1efa003ca7913f6001c6e68a6c894312846da4cf5854e376a250cd9b1a9e154467a82c71a9a241459b87fb0b3612826a6cd4f0aa233d41638d4d0bbe12866df8007881637ac295840b000d0b1e0d784a1120e21741638a7b13e229e434a86890d3629c45398a770c5e1c1c3e78dc49d5719646d3c8f10d9d0b1e6d382c71d2f389c52f4e8f8aa22982163ce8f0aa20b1a6d3c2f307023a5c2508da713f62a647558d8d15153aae4fd890710ba06bc75587cf147a0eb41a98afb17f62a0c0f58eb18c5e1c1c32a4eab9d5627ea6a2c59d1a893abe548862115053ab61ff8e9b875a2e626d3cdaf1b4e353a42bc81d10ad369e2508907121a1fe442e81af0ab61a2434d8e9b1512102c3e78da7146d3a6e34d869510ba2934523862f0e0e19540f58be31d353aae5e28a949d530d4c6c144a1894236d2750c63f0f05374674c853a9a8b049c2be44a19ba23a846a2400b85e6216c4418319018e002c09584a10b0535161c08d449d4f066405c4ea59d321642751c1990b213a866e88d4d8ab60e046a64e9f900620da74cc163015e03726e8cdd105e60e0474bce9913f62a642058e969d3b0bcc1d68b99071221bc43d4e978bbe29b42ee83411d2e216442d8abb1c560ccc3c4821915153a6e51687cf14993a666e8855b14a2156c2ef8d4f0bba0d6c34d840b14860bcc1c085bf1d2e30fc2c7858b0a7214ec42c8121099e058c436838915360eac02b87b516e6293274bc5bf187e14e429d858f0b1602ec0b180af028a115c2678315010a01dc1d584b915721ed21dbc2f3076d3a3610c8a889ba33a346e84ded85e60c541c48387017e06146f64ce78dfa1ed21dbc3b719cd3a562648ac09d27212412a4e918dfa19625f4c2f3076e2fa2702c2f31c09) (q (ReplayFast.packedGroup 6 0x1a6c4e0898512920ee417985fb0ff61e8473a86e90b62391c42c8de5030a061c1c48c8b10e137961dc82f31c92393c6f28eb89c8f0ee4179886d16220e2475c8b55030a391a767c3870d4e1ef2764c2f307723a7629983149d271584526497f8fce0ee46ce840b0f7e241c482885d166e1e8436986d706820e0457a869b03d625fc707ce331521359e43a88fe903f04ac09380c68fcf06bc74e87e713fa27e440f85dd0f92255c4c882f30bf60e046b389e91d920ffc1d6833f13de17942f38ecf13da147c707885910b621b4588888110f60e1c75c87bd03ae10845568725059a3a4a707c3ad07fe255c4c882f3062a37dc06180bf1c1e30a441183350f7a03bc48688250ff2200c16584209c1f0ffc43e890708463ae47064d678f9224744c982f31ace27dc392840b0f7a241c6148dd9172e0cd26c6c1bf0c292f6e1aa8bda903f2cd44f483ad07fe0bcc3df890510de0e2448687f9120e30a442e85fb067e0c5421180bb02a2027c0bc8e8113da030c0d88831103e383a3f3ce9d05e606bc6c68b351d9626244e28a97147e0ffc1d683530fcd3b3e3e485c91d022d9476781090c2922961ff88a49d9f1f242e48e8116ca1854056816901b93b3657e88789d971f245ae4ec98b7218543d787b302d60a541f64ec788aa11d2760c5b50a75374e6b187bc9b1b3a740d78ec11b1a2a5c70e8a3e9b1b36346e94ec58b9e1eca735c6150c3613cc28c4d8d9c3a1f246c64e1d86a639aa6c6cd8d1c393b0e2ab8a2e9ba728ec1ff83ad06a61efc483890d10ba30a43fc8dd29d833a7459a81ae9d3f1a745244e9d9d3a27ec4fc869913d5359e6b385cf1d3d3afe2f985f11be51f9e3f388a49d3b3a746ce4ebd948e155452b4ebb9496155452d4eb9881a3ade39587bc96831c445a04e9d8d362f123fac7f51d393ad60178033125e17242a047f5812a02643fa861a9d67155452e4ea988e21462751c56113bd3a7e6b38cf707ca32a274ec09501321862741c67914b13a062e4853a9cf31c943de4e6b87fe22946c787be9cc315845164d9d952a2d4e34f8a4c8fcf21f443d887910ba21bc58884bf17f60e243f38386914b0eb46ce435f922a29920d7c381035e001c4f28a091cc22d4c73587d514020ffc1af85dd0bbe281c73c8b49166e229273cc7870b2a16a4502853b16ca14e42a280ad1b6a03d406b810d028a33fc2c684f716ed22961a38e8086bf1f5450083ff076628244f287bf120a243459b87f916921e842ca85a90da62814501835f139614e429d80cd01ae265c49086970d16282c506862f0caa11bc23888a50402018a739c60308450d7e1af8e869cd7001c7254e6981ce0cea1ddc3bb1ccf1bac3d04e658dca1e82730c007035e28545a987c71c9738b45084c138b2a304a71ec301071138b64f2869d1405388e1af81ad08492d4e0038a131412156c5a94e1b8a7234e622b84cf08e92d4e0038a0295a73a6429f4a9b82420e32456c09d01dd0b260f58ad2801716fc29d400785e606bc00382c912e224d44d689f1153629ec1dc800b0faa28cc1ff835316a6295469c87bf16aa1ef47258e1b115a23e447988ff10ba21b43fc8df70712108c0c28e0d9d3e06c2456c3ff126a26b469c87bd06a60ee44b887fb0f42168436988ad122a2bd453881eb1c7934e61a983b905e6241c482890d10ba2cdc43787f91bee1fec1c484230b4216bc0bc8e4e96a70d4c1ff83b90a5634e42ee8b5316ca2c340738c8e9a730d4c1ff83b905e634e43df400b859206bc0038a9b14f627c44d6893512e21f8453b840b0016295470687bf16aa1ef43958e1b1b7e275a70dc3b905e60d646e2885910c221b447f83890ff606142d08e469c1b29541dc89ad126a0bcc483890510ba2cdc43787fb0f420e241c38e890b4216bc2d886d30dae1b9c1258a630fe2201453a8a711c0b20b44278631157e1b3c2568e0103d60c6405f8531025e22240378bb383ae3982005c341001614ac1dc82f316a61e1c5868df90ff52c3617985950ada14ec1c480bb1ce52bde42e8314801714ac1dc89ad126a0bcc3df8907120a217459b886f0ff61e847448389070e1b4c37486d70dce05547378801100a014c53a8a710ae2206442788870c6222240eb825500e619540f58af506b2002a54dc9f1135a25c417983810f961f1c5198a7707fe0eb41a98b0d10fa21ec43c885d10de2c4425f8bfb07120e1c3df87e796aa1ef40f68185054e17fe55687251d250b2657b8bb315ee0b241dc800705e606bc2058e770fce27e43ea89e915361efc2ee8b6501ce0cfc19a8c8f157617fc43c842295371f544f4852b15351f9e73b8957123626441798e050f7e2d543de85dd0bc61cac39287270f0e15145b2880d13ee27d424480e7108618dc3c180b5112e072410f833b0fce2cdc4324e05923626441dc82f3120e241442e8b3710de1fec67787a107120e1c74485950b561b5c37388010fe2201441e882d109e38140978009013e07dc18c4e0580de095429d81cd1cc92bde164800715ee102c1798e050b521fec59b8787068238aa702ce771c5a294a700c4730cb137ae55587fa9b8b0d645ed4d8395560c526c0c54f12c92bde16483b905e614ac57b8d830bbe178c2058dc5068237ac70688f911e6217443683151b020e226e2c3591c1a0bcc1ac8e6b0bbe0ee447c88ff10ba1fe46f68e83133a) (ReplayFast.packedGroup 6 0x61c3df4f1b813e04b278cc3c91ccd3c5e20980eb066900ce00a8013002222ac019801500260044018869312762edc343889e97732ee40114f158b5e1e7a789c3711821127e223849e977300cc018868d0d022ee2788c033006219ec32b893a9bf70ff46fd4f0f884a05642104f0d844a0b0e16d82c29e17156c4554f0983ea0c4a783c1f5077e0c4a782c41105561ef2781c2650d953c062ee8d36923b005400980111df600540098011123a23442aa88aa9dff067c0cc83a49dfb066c08a4efb992e239a77cc6730e8608a277bc36d11423bd664b892f0aae24aa779c05b005e00b477346258c4618943f24ef186ea1e525ddc085091924763bf892b177624743cb8c97125e0054009801106ea155c4504eef966a153c49b495d92ba0c52776c2cf12053bae3eb8b2e9dd31dfc3ca4ee7823e046c0c781c49dcb19e40114ee3910223ca770c7451a7d3b7e27c85909dbb064c0e24edb8e021bfc0314ed981b20ca276bc05f00ba1c7276ac3e907d6018a5cfc7b10f5e19540b98b9e9da70fec76783349947328c2df87b30f5e0f6c1ee84dd00c53b4609d85909d9f22344324ec987460a1c1d44e9d854607441294e7f98b60e9c15c8cf0991b10141788c8d156539d61e381a9084d39563bb83128383064c0e04e4f935e006400b88dc9b3318dc6cc46ef87921bbc3d04e498c4a0bd44464e478b2a14e2710c19501f1387631c863b1165381e0c48aac9c0b02f417b8314969714ec29e817316952bc66a98af09a7f1e0469f4ded8b9218426f2c019003600f260fc5e50e69306e2ab8a4e974f1cec3374b0b8ac2291a57ecb3710b639fa4dac513174d25fe2a584fd16ed258e2388652914b17943dd47e78a2a186a2ffc555145912fe172843e83af147c2be4075815a0372039c1af0fce01b44fc840b12ae26441dc82f300e6075c4fd84bf0f7e3ae43de8b550e421c9439389f713ea17fc47c88f310ba21b41c38389030a01d44278951172a2bd225fc52b123626441dc82f3120e241442e8b3710de1fec3d083bb070e0e242d085af0b621b4c37386d7049627bc3f8880513e638144fb41d780e6255c4c883b905e6075c25f88f911e621744368b11070e0e2475c8b5512c512fe4ab891b13220ee417987fb077616bc2d88ac1097e21746af8e9c897f21c448383891d722d540c28aac83af01cc48d899107720bcc3df8907120a217459b886f0ff60eec1c385af0b62201441f88a480e7255c48d899107720bcc2fd84bf13f6075c03989051d721ef45aa87210e4a1c9c4fb89f50f0a17fc47c88f310ba21b41c38389030a200c03a881b109e254457a8319067a027c0a880c70f2a0d543eb89e892a3073413982548bff1e1431b83b90f421b4c373895113e5075e48d899107720bcc3df8907120a217459b886f0ff61e841dd83870712055437486e71cde1fc44028571103620fc44481d703ee2bd418c8107103d12fe4ab891b13220ee417985fb097e1efc75c87bd16aa17fc47c88f310ba21b41c3838912c70614406883d114b357c3468313039a09cc0fb45ff87721d4c3d044bf87720bcc483890510ba2cdc43787fb0f420eec1c383890dd21b9c0aa87f1100a39bc40d883f0ae222240eb81f706260c641ae881e839f073c0fb406d8fce06bc2ff897f1616102c03641ed95fa23ca036c34100d901ce1dc82f3166e21bc3fd87a1077637941c486e902aa39ba036c8a5097e258c1dc82f300da07b425f8963136a216403949b58ff616c41dd85af100a213c1dc87a10dae1684179886d1622391c1c38eb9000a0952039c4bf1d921fea036c07100da01cc2f28e48897f258c45284be92c71e2c1798c1a914b258c1dc89b10d0a26d45ae87d7133a229443e887b0c5e217459b8af50f422c360f58c1e897f0ee417985fb1bda2c340f6c8f911e62174614886d16222bd425f838707123ae43de81ed030a1c9412a884f00ea00d419a4b0d87721fec73a8de5161a25a26f6c5e516aa247c73a4dd78fae36126cec7d71ad12c2e4bf840b137a25144c08d9d06820ee41798b0b11f223cc42e886d16222bd418a84bf070e0e243de8b5503da02fc0c282a7101a01d43f6884f1c412c2e1dc82f30ff61e842d785b11616201456088cd1bae1bc44a7885910da2c441c383890f7a2d540c282a71559375e1798dd710ba382418a80bf1ca9375e43889071d9d36761a08a5d137a25144c083b905e617ec6ce88f911e621744368b1115ea0c5425f838707121ef45aa81ed0176027c0c282a7101a01d43f68ec1109e29ac12a85771c0d367652e89bd128a0ee43fd8b0d1ce925fe1dc82f312fe387420587bf120e241459b886f0ff61e841dd838707121ba436b8dd7068236726ebcb351339367642e82f307722bd40f681551bda30a4402884f04aa0a8c6ae4c8b8c5222224bfc3b905e617ec4c08945137a102c3df8907120a2cdc43787fb0f423a241c38389068205542648805119a200442e83b905e6253c57a83150de207b404f86ab0fda375c7048e6e8bff1f9c0d7897f0682102c6ce869b138226144a483b905e6322c2f285e71bca23e4479885d10da2c4457a84bf070e3ae43de81ed0bfd37962f385e507720bcc3fd83bb0ada16942d38389158221d4556890d1d71322e6ce869b138226144a483b905e629b464588f911e62174723831514be02ec7604c8b9b3a))) (q (ReplayFast.packedGroup 6 0x2fce5f989c318463de27bfc143074d3df6376879e9ef3268c5f989c300b215542b089a7131e14e429d80cd08b23dd431a88769e4316843cf4bf390c601645f989a70a72116423a886317e6269c29c84590a761df403d862f0c6a123443b80ad0a9532e61548422986f17e42a44bf39e422fcc4df87d3186d2fce65c8bf3136532e631889bb0c5e26dc3198f210efa026404b807900f63de44df87c70fa6271c3a7876d135e1cb436985a90f3e12344798b1119713dee0a185909ef3268c3178f778d0626da7bac45908e93dce22c8efa9ee333241144f6f812a024c03c807700f6047408b8369017636cc17883c312b919d63be86749edb163c44a4f6b81b214ea7b4c679137d3d9e37f846d0d9213fc2304f6585ce1daa7b1c3e715713d861ec830307413d7e13386ce9eaf0cac193816f1ead3d7618183271eb70f541eb80629eb30c1431a832b064e195432b816f09ba3d5e14a80629eab2a247a9c69914913ade14f8eb69ea31e7c3d186e9077a1ff27a7c77f07460ea40b9828700c53d3609d81749e97222c4854f498582106c042874a9e8f18d432c4f4589be05cc0314dd58a4a37527a1cf3f0b9e32a45b98f4187b61ec279fc7b30f5e0f745b94f3d844a19ba79dc7871dd53ce63e782e70ee5232e43a88ca8c0318042fe87a28c0323fc3fc86009e6f0c1479ac3071ddd3cce3de8b5502fe0a845564d3f860e18dc3bf830512b20c0c69f845b0cd93cc602988cf0de13b7e76f858e9143263c00c801b002e2282788c2f1067e0cca651c2cd158500460088ca295e300445784ed580223b5275fc0111d7d37960088de4968300445a04edb80223b6a67bc01119ed26ae00889aa973f00445cf4b4b80222d2a657c011195d38fe0088e3e976300445d84df3802237ca6a5c0111a952f1e0088bc69a8700446a14ac580222b1203fc01100fd35060088d4080fb004403e403d802200f2040c011010100fe008803e808300440204959802225626abc0111aad23be00888ee99570044655471780221c5a654c011195133e60088cf896e700445b94b3980222ce2476c01111d92c5e0088b16976b00445da48c38022230a576c01115d9018e00880629573004455c4ac980222b22785c17302ce0e9277dc4dd08e93bde23a853e9d23134c25c4e07899e12da468c5c90f9a1eba01dc03b0f9623443e88f0b11b937ae14282688077004470383e300fe37ac01d836305d60a3c3d8403b802237ac70383e300fe21dc5ad87b100760a3c26f82eb00c61c640b88209065d37ae1f187b300220f8c74888771dee33dc70387b11682137c38c82931bd60c9a748c3e306ce3a444684ef787c63bdc221836711a22d6c748ce910f613bde1f1816d0f65381e1f187cf1c0e3bd638787b09c0f1f3c1f18e070f653ad60b4843e9c0f0044703836711a20d9445088771d69070e0b681c29de7059c0a34eb59952157c46e4e07802221dc3e783e300fa01fc70382e705ca1ec40088b730e0e262c0b887b29c0f00443e783e311de106c21d44e789ce381a748c01110ee3ad45a08b731d213ad62e985cf11ce154446e403b8076234437e86f71d233a4401143eb86520cb41b5820e8077004401f887715720fac37b80230e0a1bf403f803b1d6a0bb47778ef3064e091c1074ef3804622641b58691112d3bbe3bf8d3b802234ea75ac01107d601f403f8e9111a20d9c3e587b302da05c421e83290606106a748c68d113137ae3bf8d3a992f1e2433b4bbf83a2087a5dcc1ef05ea0c5a55ecdeb15e9252e31b87471e05251e3ad8616927723e455943bf877e07d418d49378bee1522497c59517b924ae39687bc924f144c3b449218b161404364417f82fa05fc3df491d85660bb248cc7a105532cdc43d41d38372184a018c2a9006100ce0e981cb062500c614e8420805f18c47484025813a2af200ac897177e227a009c3d90659004600a80130022009401988d0804b0094490891d005e0054009801100623bdc195490f8b421e8a459c7d318c109de1df831300b709dc210402d8b521fea012ceef1dea2464487802501ea016c016802f022e3b742a4890f192e24bc49b8015002600443c3892a804b005400980111df600440098015004a23847778927080a243c49b805b038a3bd448c82f1067e00bc016811701ce0cd461489070f7a22cc495c55111a122ce777890f1dea2464779891d002a004c008878706ea1e0c44b892b11662e2431b893b0cfe227a495c7870e4a251c3e3892a804b3bbc0128926922720f40fb490f9dde249c0088013002a252c470802587863bd448c82f1067e244c487802f005a1014012833501ce045c0d1842310fa21e442e8b11062a1ef45aa8f1d013a208a012c3c31226243c012886518522cdc42d887d120e2acc5ee83131ca6108c3df87bd16aa09f4264815b054205fc561494b80220054009894b0f921f345dc88d09297004400a801312961df43c3878911a23c4444f494b9d6a24ae49585550f22252a797c843043d3cb616084189e570f0c20282f1067e241c4868f2990ba30a43fc8313066608bc729c3c3084107c60f88e529b630f046d84be7867e0fec5f34f278f7e2d542f44f238786030c2d48f229e4b16544804f23862a217447c8bdc9ddf004c00880151df600cc4a580150022004c77788aa9e431df43c84f1f8e62202278ec413066a) (q (ReplayFast.packedGroup 6 0x31d4613871b04631f2c5ae40959c8e026404b80950faa1dca04ace4710c626fc04a89bb046222dc4e342318dae08c204ace7717e601e402b807b012a1d3449986cb03ca21dc18582689267391c3c38bf0812b39dc08089b31c8e2fcc3c2865517e2218c04a88b78f961eba04ac097012a01e403b805700aa22dc0ee820d10ee0dc418583f512653da66bf8f769cef022c4d781011366308423787ea984f04044d986d30dfa309a723cf99138531f600e80dc98eb04044d986d30e0e309a610c08b135e218c29c87ea934f30844d34c27938e08c61188c27134d315e1dc895c983b030c1a18314912b0ecc7764231811626bc44a89c3134608c41198f6897bf10145778b908e6b178439a4895912a315a4cdc0d906d20caa44ac23100f201dc03d8c1d1f4a36cc44a801f00420c3408089b3183a01ec03c807704623e946d9889508de007c3bf808b135e268c4cd8395073631f45ef8c5d18e931f603d807900ee36cc1188097012a0154559879f133e165421c853f06de03724cdc1011366307403d807900ee08c47d28db3112a11bc3bf899b17be391c3cf4bdf97e623cc58887bb0e421224336499b811626bc03c807700f617742ef88631ed9225663e889513360c2c7c24895811626bc03c807700f63e8c20588f31cee2c4444a87bf10c62f7a7d2c101136622dc2378c6c9f470ee43d04f9f84120d8c1934c1d97e6343a4dbc53b015a2d92119c375182108c64c98231183a270a118c9931f3e26dc4d1869d137e31743c28bf31f46085433787210f7624343fc8231046601e403b807b16ba304462587d506da267c6d984051ca53e8e4c989a30d3a26fc62e8099012e3e9439087710faa267c7d18b9098bb218c2ee853b182231745b24fa58f763e8e4838c291326268c34e89bf00f201dc03d8b5d1822312c3ea836d133e36cc7d0c4051e213e7e34589a29f3b078c1144f998116156c4d74b1f842a2c7a625c98f0116312a7cbc1db041d3e3e1ec87b49f1b036429f4f6f84ce1b2a626c0d906592cbe00e80e2853f108c213829f05a524461788336820304044884933883610e2080c9a3184e269c4318101133e190402a8059189a1e14499853b165e1f5434789be9ed315744c74c4d984e269c080899f0c8226dc6268f68965f35a459780dc9267007c4994f6990c6015402c87870a7614e46c28b2f08ea318e00f80dc989b04044cf87d51ed1309e4d18c218116153c4d74bf998a61ef25f8cbf30f05265e2f187dd88121efa080c10117f2264a164c7870f0504063208bf30132025c049807900ae016408089bf0fba1c845f889c30ee21db43e386d30e3a271c164899706d6091c610822b1a7e2b9249dc59b171e2a82164c405059224ea610c097012609240ec82469543177c5c8497788b612323eec7dd12232fc44e147dd880a1f743de47f58dee1eba3eec405120e1e1c1648b13132d0b26614885d10c6025c049833f05e23c443ee8215134e090c164853a8fd7153c4d347dd9852217404b8093067e0bc478882150486091c0f58375186a263a080c1010d1a3e72080c1011386022c62641018c8204043ee898f06ea2c4c7c747dd8c82040461389a68203218c02c85390a7611d422a854b18ba1e5a045c9a31f1a04044e1834b18c6271c4bb899b076630844d3809501260fec17c808b1aaa21f442e8c29066a039c2b0898f022e02ec18a80d9132d022e4bb899b05f23e341fd810113860d2c63189c71f2e10743fa886301320254045807900ee244403d86130fba17742f58d351c561d4444a8907166e21bc6148b491d12335434f85a50b4e1fac169410198c6271c7c6897713360ecc4318c21134e026404a86130bba0ffc29d8d3505f2241c486885d18521fe45508f99066a04042114aa1883a01e403b805700f601645508f6e9f2f3e5c7cec78713853e5e3c48c5692ef3e3461089a700f201dc03d8f97138625dc1a4898f18663dbe19f8db292ef025443180991842269c7cb89c30c26177463189c712ee3e3403c807700f614ec05d87bb120e21747b7878717e63e6e18187829f3301ec03c80771842269c4c78c331b66218c29d82f119a13e5e63189c712ee3e344318c21134e026404a807900ee01ec1a586130bba1eec483885d0ac2263c29d80bb01b23dbe6d98b3f87862abe178831492ef1fd44bb89bb167e270c3e98aae967f318c4e3897713761c847c6841d0fea218c5f98099012e02543c5861306961f7439689b70f121a7c2b08993131e1db433686d30a863dba4bbc72112ee1fd43e989c30132025c3498b3e92ef3e3420e89bf0e421fd463187270fba26dc3c2809510c602643098bf30bd625da7c6c7f5133e1f5c3ec89c30d3226fa4bbc78310c630844d38c6317e601ec02c8977061614e443b896788de259a610cf8d133e1fd43eb8c209f2b0f1c7c9c5b10f45308661089c29f1b101404a88630132184c2ee87bf120a220c59b8f8c9f233cac5c84f8f812a024c02a811f023a02b40714f8d812a218c04c86130bba318c4e3841d00f201dc03d85eb083222542d0890f17ba2d240eb83ab132e266c0908c5a99470d2c19c42cb8596328a7c5c57b0f3e125436986c89f131cac68b4f8784060cb263ec0b718fa3e1618488769f070ecc3d04c638fea1f243e68c6313853e0625a858a9ef311742464c2384f210823a4c5bf0e91) (ReplayFast.packedGroup 6 0xc147ff5013954a036429d84db19563b54808c205065d403e079854ca01b18bc3374d73824e35ca805c2bd045140261dc8fa31ace0e22803c3b919c1401629e896f01b9400e3048538a0030b6c11f41e783ce33c27ffc48900813ff62ac855513a13fee1e184229ff3268c3394ff7891219da69ec4611a7a12ea7fac2b30edd3fce3a3874513753fc63b88769051e0ba27f7c83d10013fb625a82689fd7122424580170081387e5a483890b2a387a7f4c17101bd3f9e0318fe588e214e27f1c05f02d214643094fe18c7618e401e42a39ece14ea13cc1cb054609cc13c4cb786de06fc08c48af915e1812175c1e303ba090a157c4df0f960abc21f843b02da0dcc0318289074a0e8465b818d061616e40a342af89be0a3c03181671e160e8c157830905d61bdc1354f1f8e663c7a7efc0d506513a561f083df00c5210629d853902de137403146638b1e162c09d84ad00c500c61e1803108420c4c13b822f04f3087c42081f6804b101433186290049056e1e1887d11f2241c729842315662f7413c8f3302b63a527eec4211fb72db41894fd98f0e1512579c3db15e53f5e1a8834b139d070630d81c10c2100961e1833f05e21ef44838905121a21746148b370ff20ccc19a8bdd156609dc18a803302be13240124fd58f9626aa745ce8b070d3f4e0fd83269fa31ecc3d7870d1da9098e13180189f9f0e9c0cb81469f9b0f441e780629f971ed47e4c3dd07b6018a7e3c7b30f5e0f745a04f43892e2b0a620c32718820cb2611c7cd1e85234e3de8b5511a509ee13f8c2280b709ec02d4217868e0bec10b8c049f8b24144378cb49f87051c031819707b6096c1d04f63873a3d7a02ac0551ec53d1602a8f449e9f01547a74f5d80aa3d727a1c0551e853cfe02a8f3e9eb301547ac401180aa004276ac0551da93afe02a8ebe968301545a04edb80aa3b6a67bc05519ed26ae02a89aa973f01545cf4b4b80aa2d2a657c055195d38fe02a8e3e976301545d84d4b80aa352a5e3c055178d350e02a8d42958b01545624d4180aa350200cc0550031005e02a80168037015400d48ef80aa23ba655c05519551c5e02a8716995301546544cf980aa33e2640c05519012f6602a8bd896e701545b94b3980aa2ce2476c05511d92c5e02a8b16976b01545da48c380aa230a576c05515d9010e02a804295bf015456f406380aa018a55cc05515712b2602a8ac89de70e9c1d081971de53f0602a8077002e006c00c80410ce13efe37b86cc9f7b01542e085bd00c53eee06c8fb982da14ea578c0d915e1048e400812310193ede14882109f6b0154021823e9f67015476a87b11f630a4c1964e6d80aa006c7364faf80aa32ac38d4fad89ba137c29f4f5780aa08245c5865709ba3d5a7d5c40514753d6e02a8f5a95e3015476c832b15e23ea6148817307e53e9e14a8293065d3e961548f82931703541b2898a9f3316a456e4f8580aa2ae436549478eb2251a7bbc16716393dce05680f899fb067c67e4f6d8efe1e043398bc91ed30afc1144f6780aa171c2e5806284d31b3c36482bb04d1205e40b88209ebf0ae41344f2386e2336a753c781033a3a9a78dc4f708b612da73bc021096209aa72fc7850cdd2c760ca8b1c8ecb18543b286129c8f1b5c5074e3182760e9a710c67b141938762b08a029be71f647b24841908220e2166c3c5059a10826f5c1bf0c3137962c0857b030a3c6a6e5c2e5088536ce0cf86169af701543b5876905ca14546548b170f6d355e07b807c9a8f066c05c44ef89de397a646c905156d31d620582f9067503c6078807c98e306e430a4c5d835e27fa625c79f123e2e42622c679142102a6054812c987b31ac48f8f829867088c1224c31911a309e48287c498431cb45074c03923e30fa5f9c2f913fd2fc626884b897670cfc6014b9d9dc61e7a5b8c05d0bb52c760598144958f28044e589ff138f0d2474349c38cfa19e452649bf942228343418a029377015400b8de49367337c52a85a114c50fc61f885930b16059c26d85da935f05bc1fb49a7931e27224d1c2bf00ef015403b406d845a01b2003c30f000d128e31e84a2933f1df46ab467580aa058c03146718cea19c2039c30f00e5128e2518f6692cf0cfc646445988b2259a4c9c93d1b95263e1aa8f2292c71c244b148eb8f1223aa4bbc7431e79139e04884e6926718ec6a348b78c7e3d7a44fc275176521de3198d7a8fd70adc718474989ee25da325c64b1ee504060ed8dea813302cc71040958c6e3872045c0550032005c00d889e80f7015400b801b0032256203cc05516e101de00c8df280b30f4c3d94057963a1db202ac9a300aa31d45f98101136619540f58057138e02544cf807900ee01ec02c890710ba022c6d980978786024a045c08b135e1fac7cc89c31866312a049c33f1889016602a8c75012e02643b68721012a2e744cf4057820226cc02a8c711c8d0156045809500b2024c4d387490f5e1f8c3da8101136630842378095011626bc5f9805700aa157429d898f019a30cc3c3887707da218e18487828127022c4d780950fc2156c61840599c8e309c02c89bf184204044d9807900f61d2c43189bf01261e145634093820226cc610846f0ca202544cf8bf3012e024c03c807700f61e0c61e82ef1b66317419f8c2f042a090c34e899290c711cc22a8f68812b015c02c8e47012a))))) (q (q (q (ReplayFast.packedGroup 6 0x43128ccc21913d9465e5078bdd147145ee8458303050a45ea8cac6dd1469464e020803d0a8d46461728fcd052d463e14386ce96d72dac52a518d9f9a0e925d8c7cb1761462e50c89eb1492327c5165177857645da759ceb314994626524855514b1461e2fa85f700354616280874aa307298471b8a7aa29f453c53a51818a9e29da8bfc2df087d373e3dd872d22e11ffe6e787fea19f433c3dd517d880a28028bdcf5b074145e63df9171182e3eaa8bbc2b7192d45d62028a3c9b9f15446e7517386960d3c4f45171972228e2490c4a1124243e400d439f873e1b3a435c86b0d9d45be1858eee997b0c2465e516d8b220e5c3675155861245528b5d0cb0f7545a609d8062a2cf101451c516586161e0a8b1c4fd0a0219da8b0c3090c7641741138018a2bf096c0f4515d8efe0c24841c07f010201f4841515b880a28da8acca4917d628b289ed13d14b9455e1e18ce0a2ab099c1d44ed986060f3476c5153946a1b7451c515188e2422a8a7c5a914b5417682e8018a29b22dc040874d8d9243e43a6514b835e4474510869113cd452608484389dcb01fc040807d1dc9451e0398a11141a27944e582190e4e0d34616c40b185a2ada8a2c9071852320a8a1d0dd1dbe321c828c08520a1317e87c892118bd45063a48544922b29f44fa8a37122a283289fd0fb14b144f654b85a914ed43ee87d8a8ca2770cb4193836d01bd44e62c884a118f544de5a488f91852327a601cc03169144d65a4891f18d544ce5158a8d152e28fc3938c6a993f086464f51318f4642744ff8bdd142d44be84e910313fd44b63908ab6a25730fc70b87baa25328641ff8a2ca24f29642a88a72a19f1efc867872d2229449627e848ca24717ac2c55121869e353a88fcab721c61ef2888cd352222289288eca2700e6284288dc0b30079391e7238a10a23306bc50f51179456287c2d48a1aa22b288c889c3ff146d444660b8a26a21f018c06b853aa21b035c15149218966248270bce171475442e14683f4a213364455b5107896617b42c55105870e060c0974255871a0e241528254a2070f0c50b4eb586f20452499c16f1d6901ee03d893312b144063d790490fc543fe056803ca1fb0fec51750fb8b5229ca873d0e714ad43e636482bb0d9d3b9600b808b00323b9287bc22103d143d650890f3868a0c52878c1f903d143be041874ca1db1b9c7d150eb840a0c9a874c6791475439e7418a5ca08329c48208a76a1cb13ec64350e3880a285a870c3b90719437e2a580ad1a75098e13186ca9bff437429d413f826a04fc6ff8062a1bb162c86c85909bff37fc03e4bf385e22fca86dcedf001643660cc9050a1af29e44f0855314bd435650c855b143d434e69c847509b6162a868ca2b07fe28fa867ca2507fe28e284cd0990f462b7465250cd945629ec51f8a151d36278a563cac71411432e86587270e4a2a1a865ca890e5a2a3a864c3670651431e15c82b3052d431636b8a3aa1871e242a250c1868a282a85fc25f0d9d424e20c819f212542f63c490b98f060c2c1848d3a977742e45dd8418a17702642a3509b8f0218fc84d50b98832066c0cf8546a1170c0c84550b7a0ae097c36586cf09661d3285ac19b137542ce2c286c90a021d32858c7831a5a0c1c03e50af8aba274a856c54f143142ae2dd8062a15329442ad8a7aa14b429452d50a79422314450750a592562962851c17102e60cb2827c085209d428674a8ec4a13f286c0398a04a13b0ee41d98a00a13702e403e509994422d2451a50979d2a0ca27fac2c11fe9425626d8474a12702140cb8c870b25424626d847aa0d30b94834508f9daa30e282cc9f520b229f2216c619085a1e52846cce707b60f741c88063099e1b3a845cf5b065941ce45c90730b1542260198030a00f28a45488a99152a401c5094c43860e310a843c7a30b52296c6708a5ca0130bcc804508596ee1512841c74b00f54206267845708e541fe5148a1305e60e2283ec29700c541ee17983ad071141e63138d63125541de51c892b146d41d639687c4a0e7321c22b8080984330845065071948e156c538506f86d20ca2836c4d50a2d41ae54f833f147941a63e7876ea0a302bc828506793061e82832c1af20c7286c50f855313990fce02f806107e5418651a83c31415417e6e48a7aa0b7260c82d8a84a0bb09840f4505b95261b5454b50598d222a2282bc2c105721b2a82ac9fb145201b450950538fb21dba828c1630289413e043841aa09b06bc5154b7d85e62df2825ca271476284453b8afb13bd412658b87b4a07f40fc52b4ed986ca3b62731ce631521411e1b58326a08b2a14546867f13f9324e31d8ae494ff324c53f862714f9410e3da87af07a61f8a820c67914e540fe2d48a70a07b0c9c196836901bd40ee1ee8062a073135423950378f12152a81ac13b02de0e9a772cee5113140ce03184ad1a8138c67ad8e30a063170429d502f951a1684533502d80be01841fa4deb8fb237aa762c20906c60cba476c7d11d8a23b2815c62f0a96152427e8f788fcf1f643f3502989aa136c30d4ef587d23bd2009c30300253b7e76f8c870b21409e2df8e3f0f5e1bf45a0816502de3b7c2c88c870a7d409639e873f13753f7e0318e951fbd408e3c18305060e0102810c6d70d61407e3c0832aa03b18bc336501b81ee153280cc62f202f07f45755015860e) (q (ReplayFast.packedGroup 6 0x18a6a3c1431a8d009601b80249e67023c79941499f8605228d5c971242945763c0915c9fc70c0c8d547ad82e23f8a157c7ad055d3ece0308fb2931701744c54e7f860639fa036c30f00d946460309190a2f701848bd51438a6e450a82ec30920b9406601090189edb00847b64d7b8fb235ea62bc2f318ad48861709220924318f449050698e1e41a2870c2f321c1210614a8840a0571df48154faf89be3eba6a1c63f1a8549d620e92cea44f1f3c913506b8c6a49d273bc30f20d513060438e76893f130424f49638c5e258a703c4571c0d3d1614a8f44a5e7023404784269c671bf471952f18e0e1eba977c09f04a94bb68948a45145a280c57d89d0a5d729145168a031d5a2742974c6310dfa194c973d2c50ca94b96544868f149136461ff8c6b1b2241ea971c4d30e314b863478a2ca5bf1f1c3fa828d8b72170c2e288c316e61ec41468e419c821dca96ec31524562162154cb4905523a1a96dc1ad249d4b6696c868b0d0627e296cca4d0d0a27aa96bcf590412092412282db04554b5664f89fca5a7327c4f84f5984063d62968c3750f314afe1ff92bea59f4aec1a489caa59b0a2c3b952cb81960ca2964d0810ca54b1e1018aeaa58b4204961d0f902021b3a960c6330ca52ece17c833f17654afe1d982f325694af6614815aa5770cfc1a189cea5730be47678c9ea56f22240ad4bb382b630a45d952b586aa030c57bcaf702b54ace19f8e2aa56335ac48252af815e058c06f52ad945a155c4e752ab89be135c3b952a98d1627ca953ca0b0daa283a952ce3f247e3b52951ca1b140a28bc87e89d3156e4a861d68aeea09729747d5904aa53f28d45108a0b14ae29c44ec83ff15f54a766c78eaca5371f1c77a88c31fa14a661678fdca52f1e1c94ad1410b154a4e4e18a8125231a0c52342bd857a08aa877c08521dd4a3e5158a6114f6278c51f8a1521a22bea946c4df0e3d34a631a8d28a51710e43f052898aae278a943ca490a9e29ca7bbc7871eee1522942c54f14f54a0e00f80f8a503102c50d4f778a8a1d247bb527f8e5a292a93ec72d14b549ee1458291087d48fe388923ea4f30d045094f778b163ddc2c9527790e20e2293ac71304021962939c20b0cb149c65078be3147149be5178a01186a273a936c4fb097112be5448a3b193e27e20a2c085003e12bc0a28592a4d7059403152699416187c50651e389fe13ec2308080981702cc605859309a2163a7f6c4b51f02478c7f647238c4e1c8a933c4b311ed49960c8819b0239498e1b181fb065d425e1b19096a4c30b8421c51bb993e2a2a87dca5921f646ea92fc4d10b25497650d91991ab946e667c91b8a3670d6c4a7514f8b0e46ca88bd14f15253e6684c9117207e453c36e8f83145e3e64519525b86de110284ed09d0f412d7e0978b5f05a532160a18c851efd0c7e18f8ce2a4b31dfc19452578efe0354837525581e600f2929ca331692287a928c17b0361437686e853ea49f21fc495524d9572171456487b2a49714ec29c92499d323b7a923c55f0ab22952922c25f1efd490e15b81e1045549060a18080a47f170c3d7523d9622473291dcab90f69344e09d8d131c6148e61a28beea46f099c0f45235939a273c5a489e2990332043d752338146031a918c7cf0f6e110c0dd8b72a2bf0c248af522f86120e9a6fac19f1be948b615c83a2a4570bcc440522984ae0e82913c70f07ca1eda727c01b1c9d48967e68415087d488e00e80dea4430d8c102823ea1b7436c29c521f8aaa269290ec8c30b0a161c90dc3db04be42fc3c083a6a4330eb41ab8420a42f287c1798a08a42b26b42f4521385ce0d8c3ec8e95087548463a48546a41f058c906cd390a7d482e37787fc9fdb008431e8feca4131f64590520794061554502520586de06fc22152038c7a12d447b51bb94462d2451b4d47861646ec6a380169c630c0c7188062a40342ac33151f9840a0a5a447c88f23f147fe0a1830b23762d141d491fd8bee099400b4ac58c7e0c2456251fb861646ea8fccaad0a1a069c30251f5811a023c212503ba3ea2bcc81d51f79daa1ed28fac3a3074204ec12f8062a3e712b42704f9387963e4a7bec5ab1ef93e5e1428f96a3e30f4c3db51ef9d3a1ada679cffd19e547b6511872d144917fe2ff8a2ea3d7034c29f51e98b7e14e28f3c8c9121147962d885af0ff9478e2c981671db5478606a832ea3bf14b447151dd9432155450d51db868a280a8ecc3451409475e4f6855513d547561dc82f3070d474e2b089daa3a315844e651cf87722f528e6c7bf0f763eac393915aa397432c3de51c99f7a163a8e3c4b91ef547166148f10a3870e6c2578592a3830f6c4614f7f86163dfa8dfcf8f0416230a8dec4b508c21b2427f874c971f2e3c3de51bb828622e476483a30b263ef4855817309a2176a8d3cb3719c1415e47891a704193f7e1b28fde9cdb005c7364f038e7e3c0a669d05719a542ae2db90aaa37312cc39e86c8a2ff10548bf4e65879239928dbc20b211546d62de908aa3673b247de51b18b6a14e28d7c77f0a8946b6257801a96e301845b851ab98b60e9c15c826aa353164c0a1825b04ae010424291a2a34f0a441d251a58c6618d401e51a3803605042c951a1947a0f0c509519f8f0e153275ac0451d69467651491351479466e306843ea18b155452850a78f461e7c85391970786) (ReplayFast.packedGroup 6 0x16a45c88905166e2f745068bab141540963c392970a8a15245b8874901e603d4812803d0b2618f409d90329da31f1c768524d8dba283a88bc7871626493281fc7a30f42445c36e903ea5470b74123524da49a0052950c40505e20cfc6fc529385e20f0c202833f1c562cdc42d888d259e1e8a926c2331e7e4932750c3091d41263e4ec898f14153cfe3e38f3e9b9f373c8ad87bea523274c5308a0507862bba926d23d215f42bc520855313a142be2a790ae8a3715142a487490a3521ae3c3863119ea1bd48408f0310d6164c2c89187178548f652a893512e226b45198a7b13ae2824202915d85e245724c7c2f1131d487638b8652895f12bc51351ff86da304200ac0151d2147f619a8c8321c547ce50f8a551466275c50483ad17b546fe2978314a16720e40fb4015802a42da57dc7e10f21270e1b592fc802b08cc00a8f770bba1e1c4e1879706d62bec50f8a3313ae282469a83ff25412bee8259111121a1fe457d8ead945e274c5028ead14352bee57d85531e993f0e9768a189e9b1a0c4e849c3802a4ba4820801525d208cc3c38b132096270c52c87272545270e94f89c315f72bec51b4ef194e229dc3478a449dbb28bc0728a049c6f38dc52d4e9f835e285a57dd11513b6283457d8a229d234b645448e9f13e92fc62c98bf10b1d005600a90b6990b4a4494992e48a07162c28185c30a39005600a8c8521ce3a444e192e49d2329c42a989d89c6f29d42a78a4a990b0054632c233175d2fd619f834713c92fbe46185870f56095c1d34261a5c228d20e3d2a71421039619f8bee81c3081c32d401581c2098400a8ad10f0e18cc31a8d3b01e640aa00ac787002a038431986351a76050c0e385f50bee005c2ee878104c21e5c3c8833d06ea2fd47bd8e9101c92fd646187ab04ae3dfa072c1431ef61ed464383ab07ba196c07281eb0172039c56d890717ea0bc45068a091402283c4e5840525b52b6e8df8adb22b52fd642e8c2917ea49ba56dd1bf197e459a0e3c5450a92302c27b859281c3038413081c715a30ddc60841c7802a038413087870f060c241858ad10bea2b6c3c3878306160c2469d8261038e2d0409d8591190e369256dc0e1008a1e1c3c1830b061234ec1308ad1230e177417780150b8617144618fc30b0e038c76e8257074a1e5c08b83f9067a039c63291be95a31e1c69d8545124311546d240e184c203820e3c6530f6a11b47e440e18f0e1e0c18583090f2e1e4469d837501c224842fb81c701f2152c22a865316821ea43d38f4c924315142a4845b0a3702642c940158f0e00541818d2d17121e0c6718d131dca47fc0a1914d168a17dc00b8f2d04ca3dfc7ad83d5095a2b6c366401595a2439c56880150f3641042d4851b0c7a18fc7728921190a2b9c45c492182862d142ee85f71242005c1d582651efd248662991cc8a37005456887870a36218c3c391651dc9146e3cd904121661b4c9818f810bba300491e88f288ef137423d401595a211dc82280151da21e0449081430a362d141d391fd1909248631f863d2439005676887870f0624841858309002911de5688ef108ee38dc820447788ee3b4692691c08a371eac7e484ad1ef511de5688ed10c7e18f43c384771a76050c5a2851b1ef247cc2a585451efe067413289baa3e71eac7e487a923e548763c38d3a9da31e1c76887829de33bc4528854f20813bc63c38ef11da21e0c671863f1a7603cc0a1854b168a1232768c309061634ec490c4b512422ae43d38ed09243248490e8c3a934f269c4f44ad195a242de3f08b5c95a32b4431886fd1f9242dc3da530ba61642fa6c1cd830f454c562598590a62736843b953118dba312a948d29115014c3e17e87eca5234a4453e530d94ae297434889eca48b29f4540868513e546fe86587c2a29b050c642914d0b2546f67cb820f05223dfa689c30307b2344c9228af300fe01f420c4d1391863e3c3818d12a29b12b47ad4adb8e3e4a3456d50b3896a317c8de90f921660fc2849c05f00ba1c6a718c05d04162bb2568c6310dfe12b487c874d18be42cc251859302864532130c303254a0f6498682610f4e171446191bf2276050c7bf8b4d04ae424c32d426187b23e3c5a087110e2604ec7188b4d1cfe09845688418a61b18c437e91bf0ca942de461825f217e42dc985c58907494c26764826a9e7f0a3479f52f585e20cfc97a92b6980f27b41a99199180d48fe71f923f1f9147063d791c10f6131165068c4514154c1e25a91a2a60b12d4368530396e24a32980c7bf0f760fe43908ac4a56f0bc4202833f256d4bfe04181410b1e164c2688ae716e2176c1d381711a8e4bfc25c802104d54bfe25a826700f943a68748a349acb0be46b252fd84123d6497dc249048a0ac41154cf58c6233d297cc68513d14bde3ec82df0dea1cfc3b552f5804a3012958c771194332843b5512ba56244aa967c53106294ad600b801b003222aa90dc01f00420c3290ac7fd10021f9441e80bf062a0c641a981f687fb0ff483d515d87864ad2156c73305593d461dd8f50a11b1bf48464149803a052286dc30b22b9426e2df90daa11f17ec00342af855e333a4c5c3e11315404e382921a9fa318f484d4ef586d2404a490c4b5124121067a28840978f409c5e34bcb8f9a3bd46548fd091db1f444768bcb162d2ece2028bb29f873f248474d139a26))) (q (ReplayFast.packedGroup 6 0x22e42c984d125fe2dc47bfc5db04d605cc7bf52ff90d622ac0ff863b0c7202040a185931172134431b8087010a0fc47e48f7f19e2333c20c48ab9156497e1848c9303fd470e12d83a691570fc443581ff0f0a22aa87dc08721b7021420c48aba2ca1e0c8e1808090d707fc4358637115643ec0a18c49a4be3122435c3f121b60c2443581ff0f0a4a6e9678417234707fc8f192fea1b70fc40ff878521b6105c96750db90d60fc40ff8785259e468c994814103fe478c94d859308b6436a8d1c14123454b3e93f807915be19ba8d1c1ff23c61e142c7859315ce134425a85db261605c41858d479da2351a435c1ff10d618bc993486b87e207fc3c2886310d530ee160874a92b31ac48f387bc90d71e148b2878526161e0c981839b0b8a164c61d845b26510fc60ff878507e23cfc8fd91ad1742467c8d187d51e7e47ec0ff878512b24c2c9818b7110d6006c16f87432561468e79f91fb03fe1e144ac930b26064b3c22d91a30b261d0c09d866f0bb60ac426f84d70ed94c2e01f80410ce54c0e2c5858f028249fc22d804092b347ec03d873b19f2256409d8b1aa59f3cfc5b881ff0f0a19cc3368743134609ac0a091e315ce0e9294ac48b218522ae0ff862f1155478e1818ae4a3531f2c68450fb83fe18bc9854aa7983a275a23dc7cb00b10fc60ff87852352478c23d91fb26060fc48d68aa71a4243ea8cfc30919252a9e0ff878508f647ec8d691a907e2478c9818aa721f743ec1848ae4a1f72dc48418fff08c213442ed8f0b22ee09aa553d1fb259e252c281c01b003243ea23dc1ff23c646a43c285c31f92140c245919f154e46b423d45038b861e142818637189246b2281c5c3252a312428151e391721e1428191ad8c7218ec87d45038f0a1e0c18491a488f707fc9968087010a1e142e1847b0f060c2418590db23c6121c8d68502a65b348494a9302a6570bc4505407ba3f64b3c4a5801b0032010403d53298ce619b415f874a9ff31e14112867280f73fe403d53278c6e4c2c2e18c4911554c2e0ff88b911554b7e52e872514b54a562e18fc91186171455c825f261522ae31d86390046226434788aa98772ae461d527f8ce6268c33651a983fe1e1431791170f060c2c8d2cfff1fb1464e0108f8120e5429e27d84f70cd93dde33784ff0ce526fe93f8a488cc71f4c968445d80c216dc33141ff855e1e1c2f581ff0fae361428d41ff855e17ac7bb87871fb23b944df83030f06117415785eb1eee0c0c7ec8787252a1d242db85bb2156164c7ad8143227607fc0204ee58f0e2be24dfc2af0bd63ddc60691930f0e4a542ca89bf234a4b7c85349bf855e17ac7bb8fd90e92164c0a18787252a42ac8d48c0d23263a847729045157e1b443698721234a4b7c4df51a594a22a3433e8a84a3271e1c88b85eb1fb2152494a87492156164c0a19193234a115496a53258c4e1aca991c21916c5429e8e58905166e429a990ced11efe0c2403f4d6385e2358a5acc30b16b14aa63938b62975b2eb49548a46a63f06f430d52a9a55229f298ec3ab1987330c3df5195a2ce10148ca531b94c24a245285319852608427a7cf4f0b1d4c5e318825f1db61b3a983c85901254bf60218248a5db4b5432984d300c54b962698652983b0bc460e52e193b6277c33c89d8a5bf456c7d5840525bd26fe3de8905166e26fc55990e9a1d228da96fc6791469043e0878612a5b705fc21152d58cae0a4c32952d385e20cfc6c152cfa54e05048fd915500f94a9e0418085260d47061ba8796981b1f242dc8c0d23823f2426c8610a537021497f529786ce1e5a93ec4351da1497693e8a58855f00541578e91247b1f545ae4ac3928225f44dc8ac2a45b24e44ba89b11585462e26f871aa1f7010401e854ca09b28541788a1513c630e61a18c3496030dc4580486b810a020c0a0807d234609ac268918c855f1e1c68e8014851b1f2c1578058802b21ac7bb85dd002a0a3494d8c391a6e241c4828c29166e462c82690fb1519413669b890718523ab42a79281145e27b41a3925c9d5b287c9698a329d3f28ac96a8a3e98730a3422fc78716250a364358f770bea177400a87871d3e1f1c916828d0f661ebc6538b7302ca164425c801f0042117c61c4e9f9d5a08cc82681af18ba3a7c4f38f2b1a6d3ab6947923d1a6e24144868b370ff244c42d48eaca45b4b7c00a514d86061e0c7508041028645342fb8543002e02e41918ed0a22f18d44314ed1a45a0e9a435c86b222e3b428c1c7730ed20ad4174504588ba3f62768ced1215e40ce539868b13e13e467c88ed0a04b42bc5394f91a15e155c4eb4ed1a15e2912435d1ff002a3cfc88b886b247a385488b855313b6274434589c890d7445c5d5886b1c2b29644f6868b14812eae51b8a2d0d1627a2435d117002a3cfc435898f0f0e2eac5398a0914ea189c9494baba22e005479f886b131e16a45d585dd1b9e241459b8bdd1c292eae88b80151e7e21ac4c78787252e15142a48b710e9203cc2c9813b00c6137c26d8bab14fe4a4c70aca0d13ca1a2c5014baba34a194a4c7ca8d13fa1a2c528486ba22e00544358f91131e29644d3cbab14ad263e4358ed1247a460c70a898f134e283433e8a02934f0bc42a989a70d2e27427c8c0151da221ac3c38ea1222e411481285dd254e40cc51789ed1f222812953ca3313e23e4450450339bbe) (q (ReplayFast.packedGroup 6 0x21c15a8da10ed144ae6919312a22303cc7f08fff192d140e2a480f50a053d7618183291eba036c1498062a13734dc48f91309e530f0c2028bdd02b63ca447f4e9783c61dfc3c08f770cde1d1c35d84a100312a763178d0e82fb2a74996817d153223b453c8e97153223b42df91e90016426c76f904302c62d020bec17d153a4cb454b88ed1c7d3d4e76f853882fb17ac7a987fe82f705f40bd83349ea742a49968f5323d2426c813c78925fd400e1a28d9e9c7f29dc2ad8a4c95b729dc2a88a5c953b400c54e91111532177456d890710ba2a4454586270bd61f8c813923f1c7e4a9452f8a2907562fcc509912b1cee46fa888d0032222346c5445111a0063d4a54eca9d20074cb43179111152a2a5c8019394a223444454c869914a14446996865d0bba4e6488885eb0c5e400c3ff5111945244444838905121a2174614886f0ff24e5c17c8a3d22ea190471f92a50756284c1c38eed1cee0c4c13c8f10a7334cb491f93978bd61f8a801d0270b7e1f8c801909b08e23b7c09d9334a72b29742a885eb14ed11a62348a5ea7274aec199496b8692278237dc6fb12d61daa9c8c20b0ca94e3e09782549c1b05e40a78e0ca71b1a1c516538b8dc61b9440053898d560e1a78ac6e91e294e1e0d88424a70b080c32a53838c5e408a92dc1b524b54e0642e8092a6fb428c89d4bf182822fc2923c70b0ed9479692389d30aa2275a87ed0fd26f93ab67568a728a07005c2814f51825e07341c643bb877647947a8537f83c208a29beca55145e281474d89d2a6f70d145085379825e0e324a1c63b12854dde142826aa6eb08241b48326a6e704ec5a053718d321a6c4f5536f8c76088c7bb532da64e2a54540869314994c9e9969327149d11a6527846915054db652c867b14ad387e1d98e1e9b6f36dc506536b943e0fec519532d8d1a4cb29b4caed26cf081c031536583be08421d7c3af15814d8e31b8ae682d710ec2208fcd1d2a0a540b583f4a6c316a4898535f942e48ac500535d94e61a1c522535ba66e29249acc69314f94d5e538869113e14d5668d8f54a6a710fc089843aa6974d2c2c94fb19e8a3ec254fce77153e284a9a8c34506a2272a9a7c0b11ddd4d361038240a69713dc22d8bf09e8f080c7a34b598c422d647bd830b0286092c24a83a30d6a0eac46488fb17ed4d26181914ea68f47dc76a8fb0a68b18e431d807ea687283c5088ce1142904fe7c0858b0b1e12b409a8cf9027d4d063bc8388a67f4cdc34386890c621bd45c589eaa67b0b8c1028248a677010c1214b0da13a2c3457a53398c6a080432a53378cf61a1c5234f538d023d4a99acb4100c61ed41488654a6670364197533186d23d5a885c43d22161102997c62f214e321c329909325d94cb634c8a46a64f1a3c54153118c7218ec03e530986123bba981c3cf05ae10e297fc62f08de445c3c1830b26152f960da8be4a5a72a4454186dd153149f6349925f8d2a27aa900c2252019479e0d58422a38f0c0c84583d5050a0e9a8d2c45b1791468e31c87829f730f0c96941c5838a05a47dc4f3d97e623e447f885d0ff23cf45634f3f9a721b34325cd390c961b4248ac9151445004600891e89e7b0f0c1894e37860e2b92573c7471e79239e5758da5041a018423948e18f921e4246eca19144e1a744f34667a14e116c93f44878e8e1b4203dc1ff00f6121c31c863b0c6e199c0a0819f2345199e0ff86670f0a23743ea879091bb38dc3338f3f03fe121c31b863b0c721e0403d85dd0f0a23740a19241010e1d0c76888e111ce19c403c920091cf150c05c83230f2d23864558ae7238d2376317863b0c72025446e88e71132239447085a9262138de0ff88b30ccf199c0ff84870c6e18ec31c878100f61e142fa91a500823fac0a1879124fa1e5a5f7cc2901c92c9e8f386b68ccf07fc243862f0c6e18ec31c87810c3a01ec2ee8785164e497c33384fd00823f040a185431da202e43c88797075602ec19187e117de0cf47bd849522f2241c71b929b1c8538de8bc89071c6e241446286b1038e4a6e42e8aaea4bf07fc24386370c7618e43c0807b234a021c0408143248310645b851a5a34a01e461d8670a34b46947e0867100fe480615b8b58a34b461415d8b5900fd468e041807d06162dc28b1cbcd0031182e305922498a7314c3dd50618452458a624c405147d218e27e85010cd9121e0ff878510c601ec24385f703fe1e148b2878518913dfe24490bc98933ffc93f4c0d8f3e1e8c373906096e34c241d44b278bd601ea158c2b5056219ba551c2b7057619ba243c5f500f707fc03d86370f0a2a8c24391ac95470fc40ff407ba4be01ea435c9df0aae29321f8c48b1fb101ee0ff807b0f0a429c2c98143234901ee0ff878500f62be41f844a584be1bec365407ba4be01ec0ff87852652121c7ff445d949a1c94525407b83fe467c1f88c0d03fe1e1422e9201094a4b3c8fd807b26161c0425a801b0e8e2552252c1ff0f0a4a9c8b2807c87e307fc3c2886b1e7e0fc431d8637235a050c45c84870b262dc404384a51efd121e0a18c4911710fc60ff886b174207fc3c2886b090e0c2479f929b07e122ae02f8aa2890f07fc435878511561d04853866d0b26121c92048ab90d63cfc1f881ff0f0a4b3c20b819b0282468c2c9830b00fa116c593486b83fe21ac04388ab0c7218ec31b80810286) (ReplayFast.packedGroup 6 0x6400d801700ee008c34192b480ef4ad4020808b0036006400b868b112e1e1c8e0879111421f4c2ae8e4e8083006400d8017008226ec03b899f0f1219ca8fdc97f0a79146e27e851aa35b14f426d853a9bdf278c57c8def14f53fc65b980db1d01226695888991fe100f607a80f322c600f2807c7890cda403c8d64ca19df20ac43a18ca08a871e242a1819d24fd478e431927f033a40da8dec3ab121d03761828bd11ffe03727d2cfa51aa946d63c2862f1afe3da67b4867283cf1e047ad908b0cea0e9c76886bf03cd46ae3bf877d06c63d5a8c7c4db065a428c29b85d48e5f126c39786b0a1333d140b9863d2131434e7a281730c7a196484cc4db08ae463c0314e2988de14fc7a286589bbb14ec29e84710bad2d663c385390a7625fc5968f73160717dc2a248998a2e018417442a980ba175a04accff06d622cc672809514e227c434b8a44812b1e145818ce527a233fc1b593cd055202541b6889891cb0eac6294899913218dc8f1489991ca2d644e789d5113227725acc8e516b234c62ae8a4296b32d645508e2896b3241459b8add1277157452548e593b2157452348998dba24ea04ac30323c6324c31c88e5120a2cdc3d183ab16b2025456e889896b346f462148e5a3c618dc1818c930f3634c41fc8405232a459c51a88e523f64d245ac4d318c721efc3de85dd0e42434c7e080d3237a46d48f542a999fe0dac1b6833d27a222cc672878516060aa42b391ab213237746985099a7a233943c28b030f3e42643698d990c6e1cec9e0845b0d9137768718ddca35729c450f91ab13ad0aa667f87851606438c1b6833d27a222cc1549253143e377659b8ddc85530aa44e789d5139a177c60142a98aba28b41548a18875f0ec41d753d58bbe29ba7e0c63b26224d140408fc0a7a31e1458993d0a7a72c4455053d18b2a4f343c288eb1e6e14ec0698c931a7523961818ae5192618e447253cda79a47fc85753c18f0a366431b8d2d1c6e01028d5c2f914660d249e08c03226a23e42758c291e2e0aac8d553cd916647fc9e3cf9114a94f06929879f15ba1b4c53a86370e76252c337937f0d954efe1d383a1032e3cb29dec2290ce14eee390911ea1c7102c87152eb94ca29bc36e8a68a20716845c74d5b880a28c2672cce5040618bc57683050042428c6ad8ea581b614ea6adc62f15d533966ad84890c5e1e1480e8ce51d4943364b78062a12b28fc2d08a2e9df30ac45de4ea58c5e3be480e4e03810e0ba26adc62f0f0a38dc9854ce5981e1d645c54be7a12a14f2596c97f16ee02147b949b785e22f9a4d7cc57220625720d6cec9135e0e8a07bcb91080a2fbc48340e197e603dc2ee8b6501ce06b489885950a7602ec33493cd165a03820d6ce0311f103de07b80bb0a76165484d40ad8f0e02b429d853d09b611d400f84551ab603e406ec19d0a8902b60d685dd1fb22d94056900501ba115402f8474835b06b442c8b110f0e1e5c1b889b6835b1e1c3cb8371035a273c51987870f2e0dc471441ad81621e1c3cb833d06e202ec6728ea500862abc1e18a7b13c606b41788405062e10940f582c5048608546174ea594064f044e54ce590f22c444dbcb91139e0bb6516855d146503de5f986691a6e241c42e80e121a24332070cbf3158e0c541e183b9142d02c63c393b316ba1f2c3e4879704662c4c19e80f701c20bb42e885bf0f5602c43c086370c7218ec7ba853d017643fc86f8b65091617742fc8cfd17e619a48bc890710ba26dc4e589cf1b7227324dbd3bd25d6157450493bf146502c63c38783136e218c2fc819d206e122423a853d016240124dbcfd916ca122405a8475200919a643c8b1110fa30a469b8dd923f90bb6070823316ba1e1c3cb87c901ee010c58987cb276614e429d8d391d4a33949da8455091611d402f806101ba26dc05885f901060bb412186690f054ed62a58545033a4ed2672c239277211d47ba8ce4a773017c03080dd003a0842070c23316ba1e1c3e480f700862c4c3e593b301c218bc238846f277614ec9dc8b65206e13f49e3820703fa018c0688d3aa78f11bc3178e330caa379c5a087131d4a034454e85f91a760bac04182eca77732ac3d38d0ca77343fc7b981fd26de088c0418e330e96403207bc7870f2e0cf4589823316ba1f2c9d993bb01c211bc4bf80f70a764ee47b940f78132039c65587ab0f4e081c99c86551c6634ec3c080f7278e3b449204e0398524f32070cb5d0a7232ac3d380e097cf0eb47018be6a77708cc3c38b1327754f3e7e4930907454f365f991fca7973b4420c53c9833a3dca9e3cbf32196447c4838c2923f94eee9dd93b0a78b2824519840501c9470e18491c2a7774eec4bf53c3a1d6018a9e0c55d14114efe1aa8db8a77b287c2ae8a189d4b002c2df8ea492ff1e1c4bf8b64a7774ed49dcc085033a4ede5bb8fd8a76b3dcc07c853b003e174423a53b38f8e2d729d8c7870a7a4014056801f224b2d94892854aa75f1ecc3828ca8a6130c2c98453ad8902120c55849b3936629bc53d859714c14eae3d887af07b632a29d4c62d11192bde1e18af6a74f429c25c53a5860e0ca29d1c78108c100ee065803aa743137c2ea539d86de0354084939ca73f4884031503d83f60c141f1903ca73b3a549308062a737089416d8246a73308dc33953979d2a4044031539589ea140430c5313a256)))) (q (q (ReplayFast.packedGroup 6 0x118419381fb00f908ee31b836304760c9c9d190b0847706d431b8363273210e4339823b24c908f620b83a0822b18dc1b19259022a06d411e866d0e8a1c163a38016847b04540da848b06c649649b18016822b0d8c01d8081272e134c1978edb1f4e015423b8115047a047a08ac363274a0d8c21c9263022a0ca20a5c417002d045603e863706064e8c7af86d115be066c08c408180be01741f080d51d8a1c7a01dc36307c6020401d8ba916fe1c0c55c87050376401406a8fdf065e498c181830700fa325c3d38175022a10e47b181970836052c25a8486822b0b6c11e8ee1032a045264bc443087a0b6c11e8efd1dc12ea61f1836305ce1f3c5b98b2102da48c25bfc36307c601545bf8fa71d8a0ca492c926325c611dc1838db31ffe4e8a5bfc055010203545a08477019640f403e836300760f8c5bf87891ffe1184269939d0a952dfe065836317522dfc1938f49209e1dfc7ff8c970c9601e25d4c3211a1d00ee3c086390c7600ec5d4408180aa020460dccf313c2306c52f50458f120c147ff854a9dc318dc00b86671dc13bbe3178f569b671e041828307210502063c280809aa71f440dc8db308792e8e3928a9480ab015438a8ae789ba2e8a38cc2e704811c561b18d531d2a4f0a02ac3630f021dfc18283072616015438c871508de137476b939701b20c8477747158e3201541b18c6d0e2a0b9c57384df0a7e036419092fc95cf1c6402a8c6d0e2a3b5c1b1939700c60364021933c8e3301543bf8307060a1e049858363167241146368cb317461c649cb829301b22b9c38c504586c611bc26e8cb30e324e5c14980d91ddd2e8e26f85388c97067c2a2405580aa0c84182877f01b60364069863706c64c2c777864b1745406e35d866c9ddf13745d1c06315cf010c5d1464b8efe18dc57384d31a7e118433580430489015631b8eef0efe2b9c02a8fad0c953bbe1b18329212e3d1480d464b86c63e9c85090970e3e1cec69f405586c63e9c31b86fd157201543818cab17520cbc92c92631eba0c1c77781010a7e115432586730e8a08dc4d181b302ea065c21c501b89ba1502802c05f1daa495a266c73b0c6e1be43b684cd0d913f3e09a85909f671be428a87689ef73f3420b843e9de7297c2d08a6c9d871d0c3a080169d571f4458b843c968b2d1425985f50b16059c3a286371a4223dc8dc8ab925192e9e31b8ba69cdb314c54c4e4f8ab628ca6b6c0d91d01344e28f8b9c99fb28d43498a2c9887136c0b985d6986f2a9426d8af082bb07bc0048bb9062605746b64c359466156c5164b0d9f7a4372185c77f0f2e0dac500833d23820bbc3c088e119fa28fc1858a1721c62c34715430b8efe238451f8a01139e0bbc3c0830b061230dc03e8a311886115451786530cae1b4c0f58f21155630d2586cb3710b62c3267ec77f23821dfc7ec854b0be62f42621c46f200930de184830b00fa01ec2da8e50969f00d401b8910969b0dbc5a747c78be603e23c7d3ab1682173c1ee87b28c9b18c437e87af0ca6175626d8b9e86bf1ecc2e78cf6816728c41af89ee81030d9c58a407f87b20c0c03f801d003e02cc04080d307d6018406fc4750a79020605980df01021e3c32e807f0f9647fc18183d90f8e4abc76887870f0610640428cfd1ef2406a059c3030c9a079c03f801d01021f243c3878317121754059902a8bab0c0c1ec83a71fc601742ea478f81021f248ff83030f0e1e0c3c7864d0c5e40923c7c787060601fc3c181e7003a02043e491ff07b21e3c3e392af019e0e9c2ea8fe30c6e40922eac061051217547c747c783ce01fc00e80810f920c0c1ec83eb00c201742ea93468f1f037c03f878703ce02043e587c906060f6462180b1195a3e5c20c83a7010e02cc61b464d80fe0f640698c43041632ac29d41e780fe007c00e80810f9601ec75588b91ef647ac6898de681bf01fc00e830307b22d34057917b07d501fe04087cb23fe0c0c1ec80df00fe0ca49578ed118b6106467e819b16c901fe040864d01be01ec03f8f8f0f8e1f2c18183d906d61e3c727913b00be01740f387829c9f0c0c1ec82931f2e083c7b083a7277e393c01081df032e017c65984190da2021c25b464d8c9a01fc7c787130dfa0f6406f91ff255e3f8c4ddc0210c6a4b1a326c3d9060601fc7c780810652004c3c7864d0f05037e03f8f8f01be2d0406d80130ca2150206fc0df00fe02047c787c713761c6426e853893773a9455c46758a7214ec26e867481bf01fc7c7808106060f64030805d05121c4c7ae8e4f0f1e47a47ba878280ff02043e591ff06060f643d38eab1de6037c65585d3050a096c193807d0f1e01fc3c18cfd2089037e9be81db050a01f406f81711cda0ca4319878f0f05037e03e80df00c60fac26d92c081030f643d989bb01023aae2df807a93770f643d887b309be26ec181801d1cda33dc0318e7f015e3eca736c05d02e20faa040c3d90f621ecc26f89bb06063bcc1448cab00c64df40b881db07d501fe18181471da2106462d407d810201fc03e80169c9f0c0c1ec8fcf1ec126ee18183d90f621ecc5838b410e26059c85182031fc5267e5168ec3139d22861f487b0912f1b8c3cf408b8dfa18c475540778c5e19ca00dc01b275501061ab815a80470a0c121401b95924eba00cc405067e0bc457b40178082022c00b8e6d0d0e4ad200bc0410116) (q (ReplayFast.packedGroup 6 0x1f249d981e7215e3bc200ac7930f922d6c23d81e703fe1e1403d862f1c6e1e0c05b85910b1e00546f392e48f272d6c0f381ff0f0a32bc952879317a60dda657d3b303ce2d6c03d87af0f660a549718591024232bc2ee83ab2246418c7e2917896b7079c0ff807b0f9634243d98b5b162e2b64891906499231f2c3c8447b83ce07fc23d8c911c1600847e0878520b31e0c0ee8aea9c173f043c2807d0942162c659c48916fd2f4e0f38bd303fd32469d9847b1c1632cc64887b49f8318e431d807c9c1711ec0f381ff0f0a01ec89c8e0b234601f2705c47b03ce07fc03d9139192534ee31d878288f74ecc0f381ff0f0a11ec254807d0c7634ec3da807b1762329c6d987829a774ecc0f381ff0f0a134c23dc47b234a3f049d3466789122f2223dc4fb0e9649b404193450ccd0fb60b78291064a0fb20f3c1e723d2450c00541e78b7e11ec69d93b31476079c05885390a7627a482c80d72742382a69dc1e720b234ec9d992451502079c50885bf0a72002c0668787016227e4925807d20e611542ee854b01ce03da925d19f0cfe2a22922c5bf248a14e400580d7274149160f390598b7e492a69dc5bf276614e476f813b274234ec05892450cf2416269dc5bf0a723b7c0a081430f0a467c8398d3b0c7211545bf53a188e22d047e54f419f8e32ac3898f40a73b06bc856909ea7330bc4794c3531e514e461608016a6fb21ec71752bb8aae435a95ac9cb00e62732767cecf14e943f650892b514153b3e87e8a5a9b4f29dc539868513e1222e85793c6863b1bf4272878711c238cc4458da70f2e2e2418e81dd269e4c240058ece9b4f18c437e86531c664ba4840807f1b4d222e31886fd0ca638cc237845725d201fc44544e581621e1c11988e116d602c43c388e109c946762fc8fd8a02f18d480b5185a4ea4aec50051658466010c4e150fd8aa6277286dc19b0a8d2f4e05887870c5e2f4c8b290db203201f286dc0b10f0e23843178233276612245e48ff921b643768c2874b010a31ba5e9c62f0f0e46740588bd31afe3fe4974937c97a74e443c3862f0cde08cc39080b109122bac10488e117e6437450f91f317a6216286ec0b121b92db65178a0514360eb487e8b6d17f54e46058862f09122bac3c382390f2d4df69d98787230a15129b0c3071ffe3da29a4ca3f145e4d845194f4389363d0a9a3c52b1f214c862e68b16a6270fec5a253118aae272a985ca670a3e296297ec9d30a3e2752640c5450a964ed40ce8f730a792f665ec85c919023a02963ca4313aa155c52952c38c72199a753ca3107fe287205cc0b900f932567539310802b00542c8858f09f212e431c8c9483cb059c78583a303ca09aa960c557145941d620590748bab17543d752b58d1e280a946c1bf0fb2110a931c4df052633e438b871ca4b327dc36e89f2a4af11bc32c4dcb99520f946e55129949a292c8948e7897ff17245ff4f699ed219b26c7c3ff1812363c7114269860a09a28f0c36923c121ce1c788730b010f8e1f192538fa21eda700c7b327421ec2045c08b1c0148c624493829e973d2c2bd522f88da018a8f5c62f04122e2c5a087a923c10ba6895931305d1463e8c787b4a3cb1ec43d987131951033e067807ca3731c4c9c848d791ae305a8cec7cb167945be3c38f9a84d30c0c183826908ae01f2700c6310dfa2c1c3d7817300c60a448698e00911718c4445514d9f92339a86dc63725d238cc37e807f0ca64204445d0b11b4d022e38187af15b2136c0454873911621ca7bcd3211da207948b74ecf8c62194c32a92c311e2347e70384fb0d95340e39e873f002d2ea618183a6968b0be47678d5c8c971b2c27d86ce8a371d1468f420f8606083c28d863715c9083e3c3830304ca3b441d082c10132192c1968329010e0c0c75087830a96083c5d4863d229a018425b82588c970c0c7688787015e338c7508d3a8a37146c3c3830321463e5c133832d0f0618f403e80af0746436c00b8f790c95146e3c383031a060f341b38f9706520e8411e83a7082a005c05781630132051c2a58b450a35358e6b18b90a277067c00b50f18f0e122c4318fd898bf317c26793351a71435e86b8a4ca16342c4272d0dd0466139286ec233215d435e5238679149142c61198b6aa1470e9c1d08197083142861ba8cfea12f29542ef8a52a1070bc42028b11157622043de8f110c3a1c8439382151cbe29ca830c5df189d41162e081fea07b059c031501b9ec614ec7288f8181a201f26ddcfcd074530e61788c3891733e0445c807c8c53099c91741f98c5236ea011c1f9004643c2802d19d1531074e2f981d29a9318ec1138d490cdd3f9e31c84891f4f430c2f88543a06e150c8614f639ece3f9a7afc18f0c253d2632a8653041611c40314efd81b6172c29d40dd8f1218bc54e8c7701b93b8639289dc9a1f479486b4cf3a0c2005a64bc5010bf12ea6149820e96ff218c93f40dd81ba411256fc63709a63c6c80d471f8f0a0d8c3cb423b8bbe291208aca710bbe299201fc363022a032c01f807d060a3f4a01fc489022a032c02a803b01023b6c23b863706c608ec3a2871f15be19dc111803f09624e8c193423b822a032c02a803b01023b6c23b863706c608ec38f866d15bf1dfc193471f852607ec38f807d09a6118211dc1150196015401d80811db611dc31b83630d761d1c00b823b0efe) (ReplayFast.packedGroup 6 0x3440b68487055e4114752416d81a21bf437a88b902da1c0476d86ff0da618c418684870d82128c3bf8adb0f3e23e44798c291622091468793311fbe12bc756911f0aa2331256dc5951d4a44fc340913c8947128c3ff46c195162a543418a4e894718c425186c0890f03440b68701090d0c3637e88b914f62a641868e8e890f18c456d84b51fda12248c39177090d2b6e31887890d831e0c6948f34861b03443808edb048b3ef475240d18d8218c456d82450e0205b47de8edb0f0a1e0c74b80d106191b060b688b91636287c36081ae9637091476d8db302da1bd436092b50abe4152360c701048a3ef456d816d0c622c6c74b81fd044607a43608dfe96371c040b6824509463ef476d895d80fa0346068853a848b1bf40b686d316362d641228a991452284c52f89e107720bcc061834312b9091636986f50dfa05b445c8b5916b6091484f85532569091637e88b90dea2b6c67f824516b92d6e50f8a0914f6275c52a80c3172a315a5acc8b902da2d6488c8b590dea22e40b6939c96b32c6c45c8b59046629e25accb590466297a5acc2331c4d2d4e2aa8a02963722e43ff4adb8dea22e476d8b1b16a62b6c340912696a736cc6654b1b8dea22e40b68b1b152a289c50882af0b8a001a58dc6fd117205b476d8b531b662c6a5a9c8b90e022d4c7de8b5919352d4e37e88b902da2c6e0ff8a5f153228a45458a7914261c9c2d491ce827304e403e4b0d943629749408a5905f24aa245cc70121563b6c37f86f50bd6441c45c497383fa43da45cc58f0a32058430944a3896a11bc586416d82da128c03d416d82da17ac25182c70ffe128e76d813b0e023ef42c884b50d824c241d39035169505b676d813b02da18a40b9858e82db3b6c09d8b1b26121c0437e88b902da01f47a281711a8d05b645c84b30b26059c0a18063094601f2045cb5313f100ee26f843d087605b41478062802318bc01d8b8a801700440058a5d149a2db4008800b14ba2dac0ff8a6b0a3e2a243cc833d06ea0db41b989f9011628ea008c00b14ba29342a78a771bae47fc5088a3b16d6002c0ff8a6b14ba2a5c2d0851f151226f44c0894517ba23e461492f480172dac54491ff142236fc51d8b5b14d600447d5833f137a26044a2800b152e1f8462c879904320dd44fc400b96b629ac6d98cf716d6002c00a85bf157203344b98c5e802326f44c089451d8202ec00c8a970f9200425adcdbf19ee47fc5b58a3b080a284419f82f1137a26044a2878712fe38ac0738b3716b624dc2ee85df152e151453b8b7709e21f246f64db381ae40c267bccf716d64b645444cf78a7214f405d859519ee02c454b4cf7a3fe28446df8fb9147532be2cd906098b34af47884bb1868e0bc45d8408b843228441788c0510ca2234471861f151e022c5404c0b98160f6c5648cab0f5d302e3d985d319ed2ec60f98b6696e30bc40f98881260d03ce0798fe096db1f248c04b6ba3fe36fc5b54b5196a20c4a5b5ccff142228ec19f8fab05e21e144de8981128a0dd44fc8b6b0f0218dc317863b1f822a0407981f30a92152c5b3848b152e238400a914b0bf2020c0cc819f16e12dae51d83750f0a447485e84890a8a40dc2ee80e716b52d9e0ad83c31a212b1e18e8014933f43c485e84890a8524de5ee8bc10031230e010848923691d2e0cf92ce8b8b02c415a43f1860e005415a4307828a16d43c385eb04662c4c6da42b58f0e2d743cb824586e21f8211bcec30ce108460a2847b214202b42f585b51b69070e07a8936828b05141ba82b4828b07fc3c281c3160201ec0ff814521c6070c3c28015008608dc1628211067a2be49478f9911fe1fe45638e53133d08de021823700f605140ff8bf303861e1400a824704860cf40f58af9251e3e6447c8f3d10ba49ba11bc07b03fe05148718bf303861e1400a8236842301ec0ff814521c62fcc0e18785002a08441228237842a2be49478f9911f223fc61487f927262b1a108c1c305c607fc0a28211046e18ec72f87610f31070e18381c3028a07fc3c28b6b0bd62da41f88c0a860f0dc415accff03fd079e55983c324ea31620e1c1ff038600847e087851ffe199c7fc90dc838707fc7e0878500fa4dbc111866f0e96020c0e181ff0f0a4dbc111866f0e960ad40a2807b0086091c121833d06e207ac5b6904b17624a7a0e1c1ff0f0a03e45b4414588f607fa00ac1e7002a230c5b3814503860fa42e2820506d6411c19783071fd12f4e04393bc97871e043c9c30526c117169d981e7002a05142dc8b670f25051600a85c30b8a230c9d981e703fe1e1403d862f0e26194c99c8783028a218c9948455178505165e98455028a4ca25e9d3a700fa02dc2c941c3838600542dc8b672766079c5b5c07b253e412c5b58bb18d1e3f0a0e1cb67002a170c2dc88c317621f2c58b828f03860d9c00a85b916ce1f2c0f381ff1a1201ec83241c3888610ec0c881c296cf32bc00a88c303ce07fc5e983e916ce1e049658fc096cf00544618bd307d24ecc0f381ff0f0a32bc5b387831c6e36cc8dc90911ffe430c2c293a297a700542dc93b303ce07fc03d90a117a532be00a85b903ce01ec9d9837506da2f4e0d788dc96b703dc5084015802a079c0ff807b21422d6c3178a9d23fe486c57581dd11cd2d6e0f38015276607fc8508bae8f273e44986447b8f0a2c4a00ac0150f26))) (q (ReplayFast.packedGroup 6 0x34ce26d8f7494fb102496d43079d4a454c3cd8787060e4bac53e8d3306923f0c74783c305e240d428f8e9f202e40ba81ace8f05e23a948a983c31a66260c53f8b4711123a7c47c901717b93f0e3c38b131f8540be75291951bf21e8a65cccb90f45405e4c18fe18b2a2cb629d8539165a25fc9e48fd89f87260c5d64a7d94fa260c33e8fc2860f260c0ff8fe1060e02b27f0ca7d0d164962056c45f046602b2752c79b1d4a3f849694ced8b4e33b253ec98314f93a964c18fed1d2d2dfe7b38d8c968f0bc45a38c1c93073a948a9879b16fe4b4c47a89829d4b1e6c752872116fe4b4c20287bd202e3a3c1e18f2b15de49648508d32a02f1e6c4c18b7f012a4b4a752c79b16fe4b4c4c1902f0faa1f4c8a98ea5206a4bac2cd8aa1120a2cdc5ee9016a06b260c3cd8b7f25a61e1481787d5206a1e5c108809506ed40d63cd8b7f25a6260c81787d31d4a1f548ca91530f0a42843cb925906da3a3c0d78f2b0c062a843df92eb0bba199c7ec919f01c64d2a818d3d311e540be3cd8b7f18c24b4a80bc0951d1d2dfe74b89830d26158434f8d3324b203cc01e8b7e9fff06e43ec87630a2a3dea27bc4fd09ee162a7fcc5f10be6005a7f9cec300f219c27f6d33726b13fa62fb85f5002d1d3e3b58d230e9d29f653e86dd150d3f8691e89829f871e2c11992590f364b4c53e8fc304320dcc1b68e8f146a26c449c8975232a31627e1c79b18224b4a7e0c1af0c053e461728f66924f1f6476189271f213e663ec85f10be63e46761801705be1daa79ec2fb27513cd60fd871896ff34cc3cd8b7f04664b4a5bfcd3301e63a5c244848b0da61e246d185550ab63a7c53885f31d86005c8b182dd019a1dac304853a81e71e2481b854501ea03cc5bf4ef189ae145a01ec48909161e2401e4ea59d4a29c2756c6e50dba48b2752c6dd14e93a7e52d86dd14ad3a5e52586dd148d3a3e9268a0a9a67277436e89d893ff27fc0ca801c93ff446c0ca81468fd70d141788f1c8df72e9c37d87ea93cf0b9c7b2876d0fb213ba020c40500811f762f387dc939b06fc3ec8b4c91bb0f0c48746038c06273446e8e8f15a1180e2728e8f13fe28ac4e68a170c06426c6ec8900939b27343c28b331a6623764e690a10f0a279c6b487d511b9279e4e690a113ce3a3c4ff8603124626644af8a171d2e4e645154e97a766273485088dc9d1f47fc4e68e8f1a652fbe7b3854095b719547a4820b040612ba201c403034a1092301c60315b6286c2ca89231332257c5f787c90fae28ac50b8e9713fe37c400c4e97939a180c747c47b116623725facd2d00f92fbe63089cc8c07180c51393b314562b6c50d89cd27a227fc2ca8785124626644af87910a761f5405d8019142d2da622b85388c073a3c20e89cd1a66428430191ff17e62fd43344603883a287c4e68d330c0642844f391ff059e438c5fa842495b742b450c8adb23fe3a5a56dc9ff143e27343c289231332257c4708a2b0b4228745b480e7166a285c871833f17de056a4e6c9cd0466279c511868b143127364e68a1915b6155c50d4e978aae2732747ca171b7e34ca56dca2315b6279c7478685144d39163938e449d1f3a3c4ff8b5d0fa647fc6994e8fa76628ac5118adb13ce086491e89231332257c50b90e318b12b6e0588a2b15b603845134adb98220dac4ff80b114560dc48978375139a288c50b90e30e4e2b6a735c63300f903863c393b304662c4c580918515f20382722c35305e210149914e378b7e4402713c4eb05422022705cf37065937fe5ba8707162e30643db8207195137b657683e123c136d63958d8f880e1ef26b3c2f7017e0c5a422c845043d351e76d8f48831306140c4907e9a533e8c687cd6723a933de0dc86169997478c2a24cc5833a3fca098c131017131e629d8e51019931de28c84f10be2151262fc7230ad61e7a62cc33f18b1079e18781e6936f0cfc4db4b6da42e47ca5adc021202d1cbe313872e83d34cfc68d414398f24c22069c30503d101f6069807c826f04dc03e4131826201f209ec13d00f90326064807c819b033403e40cb819601f2071c14300f902de05b807c816b02d403e40af815e01f204dc09b00f9007e00f80e2828f007c0a3401d803a051a07cc01d01f12d664e989d5121e278a59dd09514612b6e57787bc82db2c6c0b690b111711f1e6578a0886174c245c4416d91722c6c37e86f5166a304419e80d104661e1c0b686ff0da618c43e3865703d62cec56d830b17112cee50a8a61189241341788b3a86170bbc0f3830a95b745f456d47c78f0e11cc00f84551fb21f1c2a54b1b917205b476d86f504664ec44bf85c50b9614ec5968f730be63f62586c00b13bd2b6e5038e45220628124c3c1bd1cd522e637a8e90912b25144c089bd152e002c50889df1f5628ec8ae8a5c8d8327d451b8eed14451546518851f145d12be2e5901a8947261c4e7834d13d107a610181e8890f31dc671807c82db18c48b78edb0dfe05b406d848706ce3a54197865112dd121e0b68edb0dfa1bd477e90b6861b2a245118a6713ea276c51b8a73059e363a0b6c7870dfa034437a86d3162605b43cb42458bbe299a0b6c33d06ce438c0b68245055e0c342d08a6b0d0a27ba186d19916190abe8178a58848b1e7c5c788f911fe385c61487f9095e1c9c511889513e905b65468e9f185644ca068cedb1172) (q (ReplayFast.packedGroup 6 0x26444c690a1132619e44d88fa30f2e1b4c3be86549f1b1f546c2834313193b8642d83b905e6399c05d90f29cf7187c73ac5711119399e59b844b1cf62692721c0bb063207ac32a865b0c62450a225cb370ff614ac42d85a90b4226b44d4844b138207fc3c28e430186263457c91c100e52dae3318dd716d61b9c84e4e43811a41ac4c68dd7136e2672225c85b07720bcc225853121e5112e22582f30772168442d8e43017e43ca721c2f3111a2cdc7d1806700ca011c4378e431056212c097889f21c1390e179888d0092216c1dc883d039e0d145fd41cf8c8a073a225cb370b423e8c0338065008e21bc42d83b905e60d6c205831523aa2df405f8531025e2234416884d113d1126224844a93571f444d54e3985be1f640df928d08823d147fa4e139f7a453c764809916c938468398de70b21362e8308f8c9a6720fc0fb4ad58f020bbc56a4703895a1c0c2e1916c9a3f05cc0b78fcf096a02e2648c0cd0a79323e010863f09f52e6e148816f00c52c6653585df14ed154e2a98a76951f2fcc8a3491f923e3c82534c9e9146e385c6c549b98c6238cc37e88f10ca6347c36741319aae04c24a0c46f061524ee06c832e832702ec0c9811691c30d9c3f040df8f0e3f642a5819d01bd070628a81c0906b033429d4753906a06c20e0c5c7038113ee36586cf09f612da374d2f9146d07b620281ed22ad11763eb8b3c880718bc5c542cd86e61e5a10fc53b1a6614f20d2d0cb0f0a06940058a9711c2441a060d29d1811002e0d2800b25be2c342ab845c8017432c3c2800b1c222ccc71c81a52205002e3cd90cb0f0a1c8420e800b1c861e443f086671e6e2a74044400b834a2c341aa83c3083a2a3c39989bd128a260486587850cba002c1168fab0032056c62c80c110ba00cc10f902f10864e2a005c41d034a432c3c28797061e002c1bb41a5a1961e143928b9b034a1e5c850879106e627dc3f086911c2606946eb8e110e4a2e6c54989b9128225f486587850e4218bc8ff866f1c8608548b38c58834b1c9477081a5216a4b7a0d2c725127629d47708b9b152626e44a0897d21961e145998e110f2e0cf40d282cd1c86465c47f87f9080a006464783c581fa3fea166c72521961e143cb836b13ee1a7422e41a5a1961e14392893b14ea1e5c19e8b331c2214ac7708b9b15261ca439581a506d6459c4fb82cf059a21ec43c8b37162245c42ee84030ea61ba41e28e668ea705341e387a120ce1b4c3178f488dd326e44a090ab1cdd100e37485a50f4229a458c8ca4859b0b342108e7508062b0c65285a5060629a45728ec10c7218ec03e41a58b2a432c3c28725127629d43cb833d166638447708b9b15261ca43958e430ea623fc3fc8c91220216940d285a71586101416641a5881206947fd4c91a362492476047538e4a2e6c5498753156524ee770872512752e6e865878511c22e6c8568ee09737005488090cb0f0a238471c85df1922384439287210f2e428419e836d13ee390c34882f11c2630bc3178b9a9923432c3c28c90a15b42b422e51079c72440e586855d08b94406535872514d143de0e290dd819a045a85ac557149542b62ae8e38a1571f7456150959462166c51f401b8f92006a848c7871fb2152c2f99282a0d70ee460e413f8f0e18dc9b1873b17423fa409f8016a0cb1e4c3c14e298e761b2a110c08704424172452c7dd10123c7c452432f8656082c5a5853d065211bc79b432b865638a41974c93818e00249774b19860601ec76085b523622c646499193015d38a63c08e291e6d418665583e920c139ae31a8e6aa0c711c48fb50618ba632ac5a0820b20c20cb43c092571e6d4186655820b0ba62d0429b9060a0b73d04181905b195616fc3d3820b231e0cb4830c65920d639aa82dcf411f1e1c1c3f15059953a415647593089c3b2b4450989cb9c3a272a825d309277d411650689e50d0a28422a9c553161936e61008635008603e40428b77182219541bb828f05d6088c011491d840e090a044cc65208a2d7404486090b8e172c5b28fd900ea3b1c29e4089a08a2d743e487d718ca010c3c385390a7602ec74c904b08aa11d402f8061277222ac63e90ff16ca25fc59885dd1fd641549b18225230a416c121891d01120e943018bf322f2241c482885d166e427450a8db9147d41566329045209b2d743eb8ad0a097319429d87871fb2152c2f98f72a08f318c63e90de81bf3dcc94180dea08b1e1c5898bae98cb47fc632503586061e1c5c44a87950e456c20292f8950f432c5c786d7150e1a144fb4c65821e3192817c2f1080a37e45594d499fce2ece31b90bc821f002c3c391c1166a23843cb8791067a3a443178fa71fce122c74f902f021e16543048f670a92039c07a9255002e4ce410082270da635248b0866f05de438c3908e2d208a009c5d98b8f147d2ece30190351322255c5d989fca06b438c81a8602821f1e1c47087970c5e3f9c7d3848b067a2cd48e0853b021e02ec06b80cd0be63d8c00b933904021b4c6a4916105de38b4822d0e30c0626bc51f89fd206b19a46c3502f8f0e4704748862f1fce4164473501783ba1e0a087c787021e1522144c28907493fb62d388009f8723142b787229d4b0b0485a4e9f979e146274bc5a11691343e68787fa9d1f23e44838ceb05590c1e1838e96930747bc5b0430793061e6c1838fed25a5) (ReplayFast.packedGroup 6 0x112c43782f30dde39243f88805105a206c4278c9304aa16843cc41cf889621bc42d8b3707720bcc7d187a319c23c6426483bb0a5610342d381cf17f60c6401387f1100a206c42781071925073e206886f166e0ee43a88ce11e321e8c7d184c90896169c0148805109e2c242b8883f05e6223403681ce881b0eec2958b3707721e8c7d184c91e32112c42d830f081a227c0148ab1045a0d6c0d783b716b317ec7374ab1881a227c59b8fa30dce0ee43d18f1919c221bc5b5440d87022cdc0598fa30da61b9c1dc87a30b2a0eec295885b05e629b45418e431cb50eee59b844b01662e544a4875114be0eec42388271f262ac41dc87a31f4621bc42d82f300da2d642068318972b2ac459b87511f461b9c78c83b919c21e8c437889f00da2dae5ac815521c22c240e6891310952d660148b371f461b9c1dc87a309923c64670844b10de0bcc3f88805056a20b441f884f111a07dc58480ab039a44123cccb371f260ee43d18fa310de0bcc29880bf111a04bc0c18798913f2cdc1dc87a31f46132478c8ce1089621bc42d82f317f60c641ae802702be1fc4402882d1036213c649840d8a6202fc4468799081a103c44f93788f3347545be8799113d2ac659b83b901661d443d18fa309923c64670844b10de216c1798567121e169c779892d12d21fc440288011036213c036891517f60c641ae8c92922b2cdc1dc87a30b4e3e8c264844b10de0bcc48a8ab0961b25448ea4b0987720bcc1c490e1054a2542558c2b511191bee2258b3707723e8c3d185a727161324225886f07720bcc37d891511191bee31686e50df52a9e52b85a114c92a6e4c28949156129d617382af0cb51bee4378dbd0d561bea48ac5711baa073487046fb9ae60e3215ac27d1fde073a157c4711c8102ce42d8b3707720bcc1578e7d056a02cc3eb8b9681671bec15780b310b62cdc1dc830f14763e8c3d18ce10dce1b4c2ca8a39146a3944318891500e619548c281fd106924566d48af48df73b9415ac2b501661bec91e8a328df70ad4059844b10de2cdc1dc879b05e633bc7d187a30da613242ca86fb0c8224540f5802904fa196c5c28805107e001c1168f2303ee42540e68a9b1dbd24561dc885b172a2fea37dcb3707721e8c7d184c919de0ad43a8844b10de0bcc18386a10df624e479887fb88163a2237dcb371f460c1c35083b90f4613246778b0f056a0abc059844b0dde1bec4988a31100a1fc4427881b0ff607cc79189ee8ff714ac437885b07720bcc5fd83190686324a37dcb371f460c1c1dc87a30b2a0abc42d82f30df62cdc7d183b90f46165437786a1099233bc587844b10de0bcc01481ef0c8a20143f8884f105a0954090858f0bba102c6b291d501561fea454c34318cd1fee4a8879980de04ba37dcdf106310ad63cd82b5000d0abe42d8b3707720e0415781ff0f3222a448a86fb005a29c43fd862f14ee33847d18a750da61f023fdc7d51bfa0dcc55346fb91521e6459b90ed0ff61f5459b88a921da1fec32082af03fe0ee43cd86fb0c6e40fa3fdc79b227a1fea37dc2af03fe2cdc32088a90f0a0ee43cd83811f4640fc369873b0df524564548799055e07fc3c28b3707721e6c1c08a551f461b4c48a864121da40fc52e86370e761f5437dc6fb0d95245659b83b91f461b4c0ff885b0702295c6bc862f0caa07ac5fd833d1bfa1f54962908691532cd43ccc2af03fe02cc42d8b3707721e6c179830f07024d2451788a921da28ec3e98799067a0c544a780c313d22dac4e748a983fe2cdc1dc8381146a18bc4598a3b1f4633843698a390f834b9c6bc42af8166216c59b82af14a628c43e08dd720d627523e0c79b13661fea157c0b3055e28bc6e68b3514a90abe59b83b9121d02ce4378b3705e62acc1ff8bdd0da647545be824b0f820abc3208307115226dc0598a5903fe187c73a8a5281670ffc4378b3715660abc320830701660bcc70f8b7d02422f742ca89150b2124fe3cb853b067a334248ac641127d02ce59b8bdd15661b4c43783ff23aa092c3e082af0c820c1c4db8b7d083a2c24320885b05e60c3c1c080b31cf62452584c7c107020382454c41d10b62cdc1dc82f30a5600b45ed890f115207fc4dbc6371c5122a642d8b3707721e6c0598a630cc62d62157c7c10ea22cdc5ee886f07fe2df40aa8ab309921b4c1798e890896216c1dc879b067e2c2457a8315100a07ac46686f10d420c1c60c88a90a5614c40ff9079055d22a659b8ab30f821d44179886f07fe3a245ee84c908962df40aa885b067e2c2440288cd0de22bd48ea86ab107e07340fb822d00a622a42d9cb3717ba21bc1ff8b7d02aa2acc26482f3000e22342fd85710b651f0659b8bdd10de0ffc5be8155156613248ea82f31d12112c42d83b9136e009c04f880510021ff441f884f1032209c5e08b0d156a1f045fd8355018e3a5c298812f00de227c44647c1839a1f040fb4b0d94ba2f6c58647c197ba05541ff830f070208b488e91571b0e254443c806f0e562c44097856d0f812f0659b8ab317ba132443783ff16fa05541798e8908960ee442d91d5178226de18a831906a60d5401481cd161a201455a8d328897399c4ce844b134a023459b8bdd0b2a14ec05d89b69ccf3b8405d8e669dc33b844e0806900ce019402580470092216c59b83b905e60c5418c833d03d63e344de83410686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ecc1dbc69513810e3672b89ac86c326b42ae91ff13190d661438ca8862318dc24486770a8a33142a542d1934a09562aa89a083e315844d041cf934a03644c6418992423db20c1ceb705a1057e79b871482ab097c1d340bd85c2018a037c6530caa11c40fe8207095e018a035c1fd040e406a016c7170e164432002c4630a81000e002802d166e0ee400187a310b60c3c8478361000e0eec44f4005966e0ee405980030f46216c11680051cee0eda002cb3700063e8c1dc87a3099202f413e8029089621bc17987f1056a20b4446806b081e0ffc4b087fb000a00247a8406b966e0ee43d180bd10de47545be81cd0ae20012016cb370166000c7d183b90f46132405e827d0052073c225886f05e6261451e83ff23aa2df40e68155100a1fc43fe88cd114e00b444685711bc6001411685b2805b09f432286ab0de1000e05981cf000626140c480bd0052112c4378b3707723e8c3d1827d099200b420591d5039a01ac11681f31e621aac05e8029166e3e8c1dc87a3099209f422587fd05e60c3c37d888d035e378c5ac406b966e3e8c1dc87a3099202f413e802908962004059898505e60ad448a8005111900b605981cf152a21bc42d83b90f360bcc1878381029a16b40aa83b714f20e2419e87d9037e0fe4885400390b62cdc1dc87a300060d141db4003966e3e8c1dc87a3099202f413e8029089621bc17987f110022014416883d109e00b4003822d056a223400187fb000a00240e68387071a103c0974005817a2cdc7d1827d07721e8c264844b005220144278801107a1fc4416886f05e607dc5fb8255015604bc03781831619000e001806b000a25c40fb8b0f17ee4e3a016c0bd00522cdc7d183b90f46132413e844b0fe220b43fe802d031221bc179830f0bf61f640df83bb056a1e644468d5f169a0fe48ea8b7d039a02ac2b88e6f025e01ac6f1402d966e0ee405e81cf10b60bcc187898100da1fec0168a7702be3e4c3cc831121e9057e0e7830f166e3e8c1dc87a3099202f413e80290896216c1798e6f02be43d2016c1cf00da26043fd830f166e3e8c1dc87a3099202f413e818901f600a4225886f10b60bcc0168cef0fe2200440282b51036213c44681f117ee324c87a41f1907a09f40fb8009001a203a0c4c1cf0166062454a898113be01b43fd855906b1062659b83b903e20624003822d081a10d458789710ff510d64ea855f14c510360f88189000e0b9c59b83b90f4616547d186d3017a07ac2b3840d0cb61bb43118b8514ea11bc23886551832010c31a824304923b7c21a822b02720adc83e440d8ace062459b83b903e21e8c20686230ddb16a42ac89d68c470d644e9440d966e3e8c18386a10ace06241dc87a3099202f413e8029089621bc42d82f30a560d1418a83b70fe2201440d884f19260d6659b8fa307721e8c26480bd04fa00a4225885b05e60d74674855f1cdd062659b80b303e23e8c1dc87a3099202f4014844b05e627846ac8a790ace33bc1ac82b5111a02f40148b371f460ee43d184c904fa112c3f8882d016621bc1878381196a02ac0978e59031222a21acc30f045a06ba0f8c0b3128e278420680b307722cdc05e81eb03e62a0c42d82f31b8a0d6418a80bb1c0a33a422581f10c4629b42d287a50da61b8c707462394be16d472d41f194be07cc5418985005207ac0f886231d8229b2311c1f91b7a2a2c5c18a90881b02cc4a389e10686251c05989e110b60ee41798315018638146748985081a17ec05e8029089621bc59b8cb5081647540e682730dda1e9455888011cde20f43f6857103ee188c4464ab1966e0ee4179844b016602f4206894710b627846748e05062a030c52f886f196a102c8ea81cd04e61bb43d28595017627ec17381eb061e0e0425e85a5156220ac425812f02ee01bc0c48f17002e2544614890720ea2a2c112933a95632614014883d0fda07dc22286411ded1bb64fd82e7130a1f640f586d31eca010c12189a302ee2ac437686e31c1e2a0a558c0290fe2200415a882d0fda2234292812e928f17ec42d8b3707721e8c1dd8345113f0edc3ccc2f3089602f40148b3707721e8c7d184c9056a223413e85fb10b60c542988e6f0ff62bf44b443bb817a2cdc7d1827d07721e8c2648029039e112c437885b05e646cc205835b16fa0c541db8f310f3214c41dd47fb817a2cdc7d1827d07721e8c2648029089624547f6440d8a261f6459b83b91f461e8c36985950ed214043084107837e041c94643bb8ae239ba083c5131a461dc46928f45128d02f622581cf166e0ee43d18fa30992216c1798319004e02f4320815f07763cc4083886f08191e6659b8fa310de0bcc206c88d08161aac8ea43bb966e0bcc43787fa820f216c17983b906322cdc3d1815f0b2a3e8c05d8bfb0166112c437853101460eec13a8e89071a060c2b8812f1056206408343bb814614c40af8595099202ec01387f11036041e063835d1cb502f642d82f307720c6459b87a302be009c5fd80bd0a62028c1dd8107018d0eee59b83b90f463e8c264844b10de0bcc40a881b104e1fc413a8e89071a103c2b8812e817b216c17983b906322cdc3d1815f1f4613240138bfb0166112c44683bb06ba02f44c28a830c4a482a1ddc2f3166e3e8c18386a110b60ee418c8bfb01660c3c1dd90c115050eee59b83b90f46057c7d184c9004e) (q (ReplayFast.packedGroup 6 0x1f541b0403992ae1e1c32e803700721a144c08af9035e180c1a98b6112fa05b467a8b8511e218c4367845706150d4e4ab895b12c20d4c4608c89169d0ce61688957067226249d9836086730b444ab833912e21f4c1b0c68513010ce63c38b8d12a61e1c01b80350072304419e836712c2101419c8869185222fc43e8b611d0e25f463f860285a31e1c1688b1312b50b4627289890cba09a44b481ff12da16841688961166a36044b842d189ca262401a890084d313944c48787006a304468e833d169e2584178890110ca0f0c2ca885b127d095633e896484271a1c4b241cf8c6a18cc648409785f64c3a048c26704be04f409984ab00c5023604190a280d3023403486f70f9e1ec439d86f70c6e1b243e78ad9162d02363e793b30c9a2a0a034d3b3149e4ecc33e8a8a80cf29ac9d98a6c80cb3c6c4aa404b981a2cec55a8aa68093195c22a8aea808f011c4e080911322012427289c4809302444c88047138201241b5899505e20dd44c6833d009626741e1809710fa21ec42e8b37062a2f6c05d89a5125e14ea025c0911322011c4e083710093011c60889c0808f0124025806500ce01a4023808d06c248b2047c7d9087e1dc40dc8798811b023413489bc811b073c0488991011e09544d2808d133a084c36987070e121c5c4e286231f4a0f0c4cc89950412036c8454213811a2674048899100d2019c032804b008e01241688213132a21e45c58403162218c44c98beb158502361c6870b0fb202444c882e7011a08540e78f651a461dcc39089a31ffe266417c8c2c8a831c1c58b8bfe85a3023410a8213080a471443e41f18c763242046c9a100d2019c032804b008e01240468693245902362d98e57135a07c44c68091132203cc24582d1011a0dbc4d085410c5e1a644de89cd05ce1f643a583b7a69a2dfa046c9a1133a0edc72b89ad1342150490f8405039e02444c8808f011a109443e887918522c4459280e724720cd44ca82ef03b91e6628980168de3000c71546ed8b8e1f9a34dd0610a7e11c42378ed51c15084e0e782128bab39ac29f45b380d2019c032804b008e01244c98687134115064d0806900ce0194025804700921e243438992895f04dc03144278546103606b8f62876f15844c643618d2626820e7c1cf07190a4e2ca84df18d22fe2134c6991341077606c899b040a0a8a0e7c1cf069626720e7c33d012226444d085610aaa26344d28345132a073c7b58efd0b8e4e5a04bc3c325e502460328067009201a4023804b0122264c34589a0812301a403380650096011c024809715860a4c17786f1084e2654134899d06c2270404893b3138a0f0c37692f30b6621f40f58d108123025c1b089c1084e0a4c3c0822d011a02444de81a50d220edc4d881dd1b4a0834328806100ba10344e280150baa4cd44d487c90b2a26b42ef88ae881b025c134899d084e265402480690096019c023806515861b5c37643b786c2270404b89bd04d2267421389950de20a4c3c0822d0d2212bc4d888df0ff24bcc1d68999233e06249844361881a109c4ca8269133a1bc41b083b70d3630644e286d30786188a1dbc427132a09a44ce86f105260bbc0f583b7138a0f0c7ed92f2876f109c116829303ba0d843c08da50ca217543e681af20aa2662134c3b7247a09a2225c7d51bf9109e2258427131a07c44e04427884e150237dc48921211bc61a786f113810d86024804b00ca019c03480470df50a4e024804b00ca019c034804706c20a4a378c33d19fd0d861b086f113811c2e4d08561131a15542ad89a5005a26b234dc69b137a0124034804b00ce011c0328eb10df71a5491646f18c5e2b92376c3c306a6188e48c92f28b6701a403380650096011c3698c191d5915064de93b3012a2712257c04900d2012c033804700ca2b0c3a881a5011e02443ab86d30daa30644d8444b86c227041b68cfe839f15542b081ce877706fc62a4097812e0ede4e083618d3e268204bc3b7012e0d844d043b7916609a621389bc842710148fa409780d2019c032804b008e012410989bd012e1a449164097812e084c4de878504d1025e10989bd076e025c134c69b1381025e10989bd012e09a44e289950c6e023c04883bb0caa1c8436980d113521d5c46c8b371566331c4ce8b3313590eee04b86370caa034456f86d0876f18dc1dd83b70cdd109e34e89a08777025c31b8d14876f18dc551822d26fd084e04b8213170626c2109c3b7042618dc1168ba715464dfa1dbc049009601940338069008e10d4149d22d0d2e2682109c785076d025e31b822d00d2019c032804b008e01244788097245a084c14986911c5226f204bc1eb04d227144ca808f011a0eec4ce83c306a6109c43e885d012d10d637a89b6877708b44788995077610d467a89bc886b265411688f1077609a44e28637011e024434d89c10f0a36946bc8d7503ba1b4c3378f770e421d1c00b875711b22cdc05987a113320eac11e43bb8ca226dc4de869b13821e1431b822d086a2afc85c83ba886b18dc36586cf0e8a381a1ddc073133109a61dd89b10c9a09a44ce87cb0f9e2704206c69b137909a61dd89b10c6e1bf4329841d081a46e41348a9c881b08b41dd89b1063a193431b86fd0ca638cc4ca89b911e2348436586cf0e761d1c267806d0fc6005c4cc85b90bde050c846903a87770eec34889bc8777) (ReplayFast.packedGroup 6 0xbc4187822d12da28a491f879b00ae08044c086551c662d04383817c93031e04318862f0c6618d45488a8b01c61cb410c83a307f22d8a100d23f0f561ea432a86310c6618d40718e110cb5015e178830f045a25b451481eb040226141d58fc907b60f4c4c08313041a28f48ba8a9510b2077c7ee8b11058a2f3c02b4985945208b44c28a8b178a416454a4985861e28a4116820111e208644c28bb5147a45d47d08c29120e24ac54886310d962afc82549858d0a2a52100c8f1247e1c4438987a9040208320bec7a702fa04ec2c74201861208048b483a693030bc4187822d12da0eac1e98a3d22ea4a624bec255110125e66ab80b892eb1b94371837492e3160c2bf88010b3a0f924b6cd5f24f227ea4b4c01700f20ae40694965a4aa15224b0c77f1ed63b6461b495f9f2e1b2a191c325064609224adc3c123cd255e547860292ab0cfc0ad8c291045254e3c88374812f1c2c1ba4035806a025a023c04715350ad602382b4928f011c6b04041806a011c0204939806a011c79348a5806a011c4524937806a011c747492f808e00d47a14921808e00d47134919808e00d45d84915806a011c62c48df808e00d45b348d9806a011c9cc48d3806a011c49b43af808e0eba0aec04702b9233601a80472759006601a80470031230601a804715ed229e01a80471c19227e023938a911f00d4023921490ab011c42a4885808e00d495b4823806a011c97a42cb806a011c165480f806a011c95f480d806a011c44745e9808e00d42f44025808e0092404c047006a234a402c035008e35ca0adc047006a056a312c0350c49200e01a80471e3d048e02380350245200601a8dd48ffb00d479944e7806a139a3fdc0351c691fce01a8de28fe300d471d47ef806a011c41147ed806a1fba007c035001d1fa601a87e88fcb00d40238d968f3300d43f64791806a1f923c2c035008e2ab23a5c035008e2032385c047006a2022382c035008e1fca326c035008e200a311c0470fe116ce023880480a7011c02943e5808e20021c6c04715810dd602387fc855b011c01a82ac86bb00d4023888486b7011c56b4353808e00d45018a51125227ac9cc8a2c85a3011c01a8a0b265624e451a89f31e522a12134d27d1b8e27ca12ac2f91451084e3c4851b0e0908460da80f50231062620a83a4827f27fc2a54039a4aa046201bca6b0b42297201ac13f130a259401c8979006e00d44b082130312256c02a869f12ad06264b2813f130a0b441c68981042600e44bc813f130a2594108869312ea258c01a89610312255c173825513120dbc5a788650006257c7e6928d06a500de4b28037027e1a644c24211827e0d144c24037930200d44b08965006e08444b887d9042600e44bc878904d206e42f986150dda15242a28f670b9603d40cd848905ca10fc23a8d571d2a31f429e432f8be24a52134c03912f225941088971006a249c4b0403792ca04fc4c28353007225e401b82130c5e194c2378c1912c6259401a8961124e09a4031832f1f020a8a197c1fd12ae04fc34f898484d300d44b081b90fb200e44bc862f027e0b941488e31040e110c6fa8d8d06f900de109803912f218bc329853704d216542378c1903d6258c4b28255131200d44b0813f130a00dc4af8abd12b638c479b8fdf05a100de109803912f2258c4b2803512c23f3401b87d906e909a601a8961042604fc4c2833d065e256c1ad835d12ae09a44a940378b2a00e44bc8213183207ac4b1862f04aa262401a8961006e249c7b381b905ca38c42218f7b12b60cf455e895e86eb04fc1a9898486c339043db82e51955095601b8255006a258410987d10b920d843db87070e22261c5a0436184aa084c01a896107ca0f9c7b1425592ea04fc1ba8984806b00d40c4c13f04aa261201ac957006a0d844a94035806a00de0c48970806b04fc4c28037006a10146518865166e084c2d9895b03ba35b47b58303131216545a4895e8b6704fc4c2834b007225e45a78c29120e0e344c0878901e600f45c9438d827e261434c896486c304fc1b0898486eb1a4c4b2436785ce37fa134c03912f218bc09f8985068a256c1048dec84ab1a7c4b2421392d204fc4c2855512c9084609f855b1309062612a813f807225e46308965027e4ecc4c081890d1e25d209fc189131200e44bc803504d226043ea809512c2256c109896d06ce255c1088f25027d0d9e0c4836712e9084e1098971006a177c07b43678d2e2592134c213007225e43a8826912ae34043f0426983121a444ba4213831225d43e987c90fae26044c489610dce084c3488956842700e44bc803508f6259c4ad418996ba09a44c48ecb12e206244b680350f96258410985df01ee256a134c18912da304419e803912f21e14109895b169e219459b885b0f2209a44b087d706e625c46ed895284d32f7446e8b3f0b2a3972109cc1106d6255c01c897919ca260434e89648313304401c89790c5e1e140c4836b0f262b920c4c03912f218bc563898918220cf44ad8b4f10ca02cc3018ae500f64c241848269031100e6109803916b90d862b0896486a7156c4b8411184120d8c1738f590492090419c8ec5057a010c088881286730d8c10482e704923d641f08aed0c66407c0658042807300e4109c21313090b462b0895284ab26142ad8964807300e412a897480730ce416889570072))) (q (ReplayFast.packedGroup 6 0x18c40b690b9169e4242015c5a10a3e030c96083c311ba360c5fc8c5311f223ec3bb82f705ea101c20485e5113623243c2802b0a6a1fa42ab8447149a408452540d18c8a2cd4068878715f2319456840d18c8a1e1c57c80d0847318bc3c3900d1afe08e402440d18a5601ec322878708ba44bc30180d1034a29d4482911e94eb1e6c59b80b3268526de1788405256500ae01580270a6923969cd801681a307fc31780d08d2347fc0d746458c8a16a429587870f36153c85791c11b7e47fc1a94673813e0544096412f825e20a43c2436d86da1a420f0c6371ed219b4339830903c21c843a289a311ca08f23e0cd85268d034603d80d10f8119169a38dbf0c8925ce1a1840b1e2e3ae449c464592e6282451989350f0e1014178833f2526245446f902f004a19145398a7112e6282451989350f0e4d1c85089f1134b10144db4973a3fe4d1a473c55d139d212e76580668f2729d429c46e98f32212a113c6e9147503e609e83a280cf03e40334193832606c2033c0672635070e3908ecc80cf019c07c89a48327193441b406780ce03e44f18a510112157453d40f9846627f40338a850d2e2942033c0f9134a03e43c98ce5142a089c022878715f229ec6088c6111ea0cf451f82f10386019c9ea8aa1135203dc483821501ce21748068ec30eb230640f5831703262d920e1c8c311ea18bc5d08ce5008a1e1c57c81c30a86458c01e90f711cd1e4e4c782278f0e03e457c8a7b14a208cc6e440f994a203e4530928501f229845288c65251103e63c380f9166629443c380f9059a417a07cc78715f62a4c54b8c6517261e1c0698b651fb203e4042818f171a3a7c3098f6725aa4ce46dc853708f61e4c7d840d396ba1e1c3cb80430c1217c42f98b2d002e2a8c158822701a60ddc175897295272a5c6328b9316ba1e1c3cb8043152618242f885f30a76394480d801700fa437c24682b106ee081c57b824295273f645b280e7152e2e4c3c38a3f18922e347f38d5721fe02d47f5853b05462a8c2e58a93120e30a40728a151f622b6a549ce790f7a2a4c3908edb0d952e3654b8b8d14a12e4e528862f171b1a0c54642b7856e4dfa5c2c63318e50c161828f8696ff21243c24b6b8dae231c47c8c5e908b02fc06289528fdb1fb442243b586ca4cca122c3b5048a2c624d5cb3909f50916393824489f73f5499689ab1faa18c437e8e330ca611c42378b171c6e13ec6738b67850a32aa39fc5d3192205262e88cab0b7e3f240a491c284bb174465585bf04ba323a0b0c11702c202e2115c22b24861cfc3654195a7a621620c6c18d032a04725acc67914da234e2aa8a428d230c0c19483271f2e2ea404692af02c600740a380ca8cf319e44f7834916d62992033c0670d221e1c53587d51ad22d62033c78b0d22019c53788d316ce281a5b5c69714852d9e518834914ca19e44f789311ab624624b3c7871d41234e52191ff11a51f2639487848d2319e44f783490d22299233cc6790466275233cca430aba0d245328a6316ba1f4c3e487d714d629bc51886e70cf2299c23d8a071ab60f0c4b38aef01d636d449c4b4f88b62d3a1a4cb5d069228c43eb8a4314c61e1c16688d38aba27521a4c41d0f0e24c45bf8a6f069227bc5b38a6b1ab6234c6728a07136f3cac48a87bd042a1c8480648d3936e0d244f78b7f14de299c8ff88d3140d2d9e20e8b5d16fe1d443f08c65136f2d9c1a489ef16ba1f4c5b58a6a91a710744988d5b043224521a4c78723824b1c3c391c100862dfc5378349136e281a1a4c9d5069210746ad878712620bc46fc88d296ff13944f7878b00ce2dae34e8a4296cf298c5accd3113a92d3e242874c967f4e8c98440f1836e03c408b4b3b869a2b3a592cb1724a52c3e7f88bfe86c31c1c3e78963162e15041b0470d8e1a1eda586c24f049a24ba584c2510f212c0e3e58d6891c330444708b5c95fb34d46ec8c8295ef43c411182251d7e005c6ab8b6495bf3b1c06f4ad786da24ea563c5f9276d2b0e10c89a8855301841544ac1860a34ea55ac36920212ac603e853a955b47fc06e4aa78e8a1b4254dcb5d01621e5c3e58376951f021c3c18f9d1eed29d62388b1693e7431c91449c588de4c224e1ca790bba177c60a8a6c90ef122443b49c181b20da4104832a937b460c7208e030a2d2636238898c937315243d68074936f11ec4e149b18c621b224d6ca4513e21a7453b49a9954230ac60249a58f0e37ba48ec28f1239268602e924705162bb24cec0db1cd649cc031499981ce320a1f6c3ed0cb126560ce8bd09327280c7d18a188f5306943d449918c6618d4065498d8e12196a4c4cf5b1da112867f4934b1fb10806100814101063fa42c7934b0b7a2c0c86d8f4e8403080495384b50c7a12847de825f217e0a5477f498795220d145074985821a14f24c0c3070f3d08060a0820123924c24764841713021df404190bd177526060a0820126124724764819b0a9108064c09309033e06748a7820109412606984808517e2067c8a781411ea51ea65d18a908e072a645fb8a82840305041d18ec9095a455468f806282fb11bc1858ede80af0eac1c0923f07b20f4c10080570f56284c51e817d247e1ea43d58fc90e06194c708846d01c5015e51483d9142608040fe805713f505f60f586310c5e18cc0ef8a911516038c396858f0bba1eec9c0890680af) (q (ReplayFast.packedGroup 6 0x290c14d84c0912f1f6467d8b24898319e453683678d26299214dc7d902a21c8433c8a6d0536281c34f868713de299c17383671d861dcc53781b91ffe287400189050f7a15841fc8b4d13a912be1738b74894f0bc47824151935e29ac52181510cf229b434f89ef139a2daa048c26504be024400b84a7098212ba05ec7d1162e3aac21d81bd0179054614d8a6307f20a6c50385fb0cf229b444b8a6f02a226bc535851302962874178800310ca24143f58f05127105465ac815113b92d663ec89dd935e29aa0a8c1510ee1264678e82ab1271225e0a887d1132226bc5359053112e4c7c5b949918cf229b45ac89dd162e14544c849dd8fa219e45368ba3172e29ac4ee8a4310d62daa5d1c5cd09b21eda5cbc7510a31052e20a814a96b319e453685131321054633c8a6d02a226464c88a6a82a319e40a88a6c853726bc535867914da2d645298b2113de0d8c59e829a972b299433d8a6697270b9c1b1843a971b04dc1d14b6b8ac227520a8c2e702a227ba5afc5fb12711c7e50e8abb162219e4536871f05f23c1241bc623106d2d6e06c82a307be2ad214dc29b13a92d0e5a18ab0969f0c9429d4b3d837e1bb462a8e9524120112590c67902a229b2531ca070cf20d14536487d85ce4a32153cf2f0e950a6e2b08a42846b2c84531417f935e19e45368381083a3a9c0bc8c6b075a0d5c61f8b55025e05fc21141518d3e290a097c3ad05e621f443d885d10de0c541c3907b054e061404f8151025d05fe33c8a6d07021074753817916aa31ac1d6835702fe2c8411a887b08420a8449c4235875a0bcc42d886f062a0e1c83d8105054e229a0bcc3ad05e60d5c4838905121a217443787f917c60c541c3907b084609dc210823502ae0a6c0bc809f16bd2cc642982d2964319e46e04b1b861248da582caa304d5195e1b1865695f707f46194ad58e761db20c8c2e708762c847b281911d85121e79b8486938b271456a4a939ca214ec29c80cd01ae11c431a9334950f11c46c54a7594be147c4714401843a100419949dd96b2294a4d7c67914da264634c8a4292270f940e589129237144c28a87d924263a545908191037a01e49cf471f93aa28741a8840b05f23c5c49c465784123d5c32b8f3708de010c96b871f183524064c8901e91cf24343fc8e728017002c425459f892e167c2bd48dd86de34aa45ed25d0aaa26fa44bd06919512256173920490d706fc2e486ed244e443a3b3c4390ece10f2411c17d04ce0f0c01587870eee208c2ee8549165a039c7924823805605f413383c30eee208c4828b371fc22f72411cb9104cd1dde0ff89d3212e2f7a1adc0170bf215247b980990a7614f46218ed0869316ac44b4267975628b40be8a330466239a0becee500161ddc4f48341146e08641788037061e1e1c3cd90e91c2e01cc5b1860307f205f41a4835b163618c4133830b1ca211bc2e58f670cb2097c82b86cb21de051a133c267197a22ac647477780160bc401b830f0f0e3b9451d90e923821b048c28a390dae0d6c1a48ec102fa02ec4d7435b9472385c51d8a37124a0d6c36b916b160a313c7e1890486b7189c2ee85e70bca2dac2a288bd111211f433285250a4e0d6a22ecee50111002e772800b011200da005c03708ba002c360cb1b0c6201ba005c45d0f0e470477283c30016277c7d586c080170f0c772845d0f0e47043bb800b03d91dde8b389dd0d832bbc8e5466b81664df20bec7870b6a46c40be8e51222e038a22ec0371dca1e1c22e85950cc74a845ee445d867e0f0c1788405028a00a44a29299123505166f88018806f00ac517892d03fe29640a2803723320f162028914806f3b9401b872700560c3c3cd84050f7a08cc94842618fba307c3854145805629640ff8a2f028a19048738bdd11fe1fe447c8c29005624b4603882312023ee4202833f0cc60f1497e41458056295c0a28a590f0e2be452e87270dae44d452d860318ca030a0a2c02b14b21e1c0a28af914b905163938405171d034652c867d148100ae322814518ca034422e862f0c8a00ac79d826088bb00ac32287871dd605143228c6508ba03460a2802b01a211ec5d74557813a0cd222ec02b04c2117c3c3906484c305143228c65028a4ab4435852b03fe19e42d0802b028a117c54390350c063a5c1d9913511fe1c9c3fc86c08473005c28985f11bd5084e00f925481a34aec970402b8c8a00ac3eb8787167a155a015c6450f0e2be410980d100561914632879b0a5622548c2826103fe01ec31b860317e6438c0598865120a0ccc11c8ab684c31e6c295878700962cdc4db92ac8427280c109931084731c8410a8e5e8427191463281459dca1912068c0d10c8a319432280d100561f4c45992d11759034601586450a563b9406885a10cf201ec0a2860300e63872068d0fd0f3614ac44a8c0d166e1e1c4db826080571e6c29586450f0e034433c85a115f231942ab845d112a4614109823900161ddc4798b112396456c8be802b1e9908e610986450f0e2be4632855708ba461406886790b42030c8988bf321c637e2109c79b0c8a1e1c57c852b0aae117444a879716b6319406886790c5e3f9c7d3823900921c8433581eb11ba084c6ab8b3091bb1684295877711e62c4447c885d230a1ef4202917d05e249ba3bbcc51232d155e322878715f23194826444795f23a42061c78715f2) (ReplayFast.packedGroup 6 0x37c2448477274504fe4b38ac915720b2408ac7810d7d043637e80650f0e42e43e5807f276601ec3c3878305de037c2448d7c81bf054406f85df048a425c08a8a3314e6147c202861f1ba5037e8e689070aa6037c7418a5681bf054428f888924d24a1c30f8a35067e197c617406580ca05b43c38ea1021a037c09b829a81bf25bc02e805f0f0e11bc22a80df0a9615146d980d7054603d464b410d821a1e1c750806502da04fc03191ad035a0a3c14dd3090d8642e2147c787021a04fc03191ad19c618f423584ab06062cfc3298c63091208cc5d641ad815e338c31e84ab073d04fe08687871d4205b412f813f0a7214ec0d6819d8f024c2422b90be827f1e1c0b6810d027e0f6c12f8061033a3b243c09309217e2afc84c845b0bae152c2a29091130a18243ca419d8f0e05b4086813f079e0f6c1ea825f00c23a841ca8ce317120a6c5d9835a827f097c1d083a50f024c2485f8abf08b604fa086c78700ca05b435c8ae70d7a1aec42087831f3642e41d2819d00c62ae467c8edb051e019c086859507322cfc29e848901763a6404482a9188a161c5b282b9130a45221ccc78708aa02242a28587055104363c385390a76115474c80890a960434084928b0f29067602e8f0b0ce901960b68787158a019412f826507321e04984839b15ce018c4b7846f08aa152c2a280df033a1e1c1198cf317590e6e3648aa9095643321ccc78702da2b1467187830c6e0e6441a8b2c873305b41cc83a300ca097c0b9806309b614f4032878702da2b1412f8399074605cc03184db0f0618dc6718bf5019a4ec21ccc0650f0e05b45628ce304be04dc05791ad00c501960b68ac50f0e019414d8781260a4c2214dcce301c60ea2032c16d158a1e1c14d8065035b338c05783a880cb01943c0930916d21b42032c29b02da1e1c785839900c606b414a8ab919f23b6c1d083a50f0227fc032854a835b2b145bd86cb1eb63f247e687810c7a02bc0d6429b87360a6c1ccc4df09a21b3214dc16d07363c2c14d8fd51f9a0e845bd930919f20e621cdc7870a7e250479f429b8f0e018c14d90b91f0a12941ccc4590a790a6e0b6806322f61e0431b863115e60a6c1adc42d0bad0a6e79f853e82db1e1c0b6839b12ce1e0c6718b89015e087a0b6c7871d4205b212cccaf208105b61f582590f0e05b414d8ce30c7a0e646568f2d0da2115c22d84b10a7225bc29e8fd90a96411c2fc8609021a3ba214dd3090f0e42e414d86c7074e0d6c6058fc90f560e46267853885733ee4133429b85361e1c85c930902da43ec1ad901319560ae400b819b1fa23e0455c923b07221b3215cc2b91da22b24366435b82da43ec3c390b90c6e0c2c98483eb04b210b427a8cad06b513d698480cd106a02e4154819b07ee4f2a216c06702fa3b94622429b82da32b4796416d8b0a3f54033814b04b205443c38ce30c7a12c41cc86d10d9e2a9c390829b0e7a13d4369816d195e41043eb842c8b0b052c3c3830b2172087c87f8b6509fa1e1c86f43eb8f0e0c0c67183eb079a2fd486443eb8f0e0c0c6718ea11f3631fc5fa80b9033616147968a6f04be0e441f54a6f97521b347d68f5a8b0b1b1c5d48f5b09a2133c29f425984b2052c98a84b30b7a3ef42c98fcd04be0a6c1d3878124cd09663c38ea10402106479682590b2212d485c88350c6e2cb212cc7871f7a480c85c8f790c6e3d1412c858522810fde0b983f694db033408c4a6b904e0dd231fc63f1635299e59b8cc694cb3d6c7ae4a63916602222a9c55314b91afe31e86bf026e0e9a529d35714ed290e1798129111249da518c1a70812108a50ec02700520c6a0a1c0c70631015e2ee85df02a2015c3c3801502862e2202bc5dd00ae1ed49b9858e940f180c51449ef9cd61a6a4a9c49d092e254a4eeccd32145239e1ab8f0690530b8c14b47fda6121cfa1e0c3c106291a6e29f869b08e219448fb45578f7a239c5fc441f8d9213bc3b4438b8c7e3dba050c0a10aad09c61ff87fd083e20a41c68271071518061d986010f7e239c60149d59cd6193c8a849afa0c211c42ea493181b241ba007c00f1021234e319925685ef0bdc3cc48378f1219b23adcfc702ce38022fec803156d05262e9814884bb17f43cf42358dfa097410191f708e200ba0a8c151046919e612f8ca886cf40542a2417f906e49420a8c67914da234c521867914da1a6433c8a6d02a228c45218a5314d60d9c5378c23143a05fc5038d6d16d50d9e5358a4314a60d9c7b3875b0cf229b4349868714ca299c728875da6122a723adc1511462290c5298a1d02fe281c33c8a6d0d262c843438a6513de299c38fc9c101b90d9e1b3859500ba19e45368a4314a61a4c53287170ac214ec99c8e51019a27521b3c67914da05445188a4314a61c7c3ad83ab0786281c1b3830300ba018438b820b1882422c7358b8a8eb719e453684050f4623e447f869316421a1c42e87f90eb6299238fc67914da0544518834b1486294c2fd8a1d02fe2d2450388f30d262c8438f8a65138227ba009d2af00251d6e4f78a670cf229b432e834b126219043178619140e037418193308c330f0c48a82f121111406030805f1ec513060018c8c82a305444ee429b8582067c280801682a3054414d875b0eba1f64260861b272a18647a28df5272210fa260c29b02a219e453681bd03721c5c7618b948537)))) (q (q (ReplayFast.packedGroup 6 0x111c06980ad1115040e9d980670c8a385201bc0d3015a01fc272916500ce00ac5028a2f006e0f0c3bb40d381a61e1c8e0807f27663a42069c0670f0e470401580ad13da290403f802b0d162962061d255205502b63c380ad004218cc23780c315ae47046d240c3815a11bc29e896f0c661e1c7cd8c62815b1e1c88b80ac815f01fc00d8787015e40bc13340af98421f1a056c0ad00fe006c3c380af21fe355c29e853b018601742e081730b962b1c043826b074a10646858b5c818702bc87f91ad00c646dc05790ff235a018c061925501a61e1c3cb8a9b06ee2ccc6ee40d38a76165403f801b0f0e02c468e80671bba05f457c8c2122fa391c5c740c3815e495487f80430a7614f48d680ad261201fc00d87870f2e384c2508783238e2d7415e842f0566193c1218376815f01fc3c39124815b01fc05680af223647ea056c787222d01fe09f80c30036034c183806702061b4c3da85d1015a467c03f853d0f0e087c23a84551ed101fe061810301a61b4c3da85d10036005403f87870a6e043c984873f1535043e31c84891a7a1512081c01b01a6040c183806701863f242e893b3034a00540a8884b015a01fc52985df0f76241c42e81c707560bc43c3893e8207034c369807f018618bc6bc865508e22e6c1488fcd1f920fdc29d40d3827e043c0a887870f2e02b408180d311d602b40bf807f06ee030c10087870036467c0ce801727664c240718f7919222b944558f74833b021c54787810c72038c920417f81860804761919f015a1f540bf8771256213c45e9417f8186112c10080ad05be0b9421584331ee2005c7de84f7046d043e08188f500fe043c0568ad0821f01fc08193b300ce043c3cf88f31622034c0568787059a0b440bf89e90d2e0d4a0bfc405154224d4504891913e1043e2b381032766019c069807f015a1e1c4bd859b126a28244f882f103e60d0408782cd1466101446f410f8ace034c08193b300ce25ec03f859b141202b44f881f305e2079c47a8a32820702b45d740d3916601fc05681ad166a3044087837680ff030c00d807f00ce040c06986d3060e18bc56d40d3820601fc459801b034a019c0ce8c4f0b2a05fc0f087870186040c77591ff1ca218bc0698ab083c3040c0d6ca63018506762ee817f8186040c45991ff0f0e1bec7ec93830111040e03f8067012a2382056c1030186428400d8043015a22cc04486fb0c5e2bdc0378ae7123a1c6a056c0c3015a04fe317899e822b46b456f853c820702c4061c0c30056019c11880c30056212c08a80c30056019c9d9884b027e01fc03d81510a3e0e043c5855302fe165c2ef81031c5905fe061802b00ce4ecc4258553027e4d5c461875c827f030c06fc02b09ca019a061c0c300ce4ecc2728a5d027e27b2061c17f01be28143cd80c3145e01ec0a88ee514aa26cc8188bdc82ff037c50280c3145e006c52d81a503da297206fc0df08f627b206fc0df140a025452e813f8d3a290206fcde1018628bc4968787134a295a061c06501861f546c2888a818722cc032ca41101627b4025c69d14b9006e06f8d49003640d403280df109600ac00d8a05006e375c061401b81be212c01580650f0e04fc405801b21ce00dc3e98c0f1409006e06f884b0056019409f880b145e1014496807b00361e1c31b847b140a245410a8e5f0e422e9c3de8a5d120a2cdc025413f81be212c015806514ae27b403d813f14b237a431b87870e761f4c7d9866d035a19ba09fc0df109600ac03289a681bf019406f8067005604fc40589ed02fe067433f8a56833b1e1c88b80df00ce00ac032813f101605fc32e88b90c62194c32a8787206a2e240ce820c82ff037c033802b00ca04fc4058a5500f626cc0a8878714b2425c0bf81e1041e1c8465786d31af21154185420f8c6e1e1c3378d07035b0adc78d86d082ff019403d80df00ce00ac52c909714aa054452b81ad02fe0e2c98086d314ce24120bfc06501be019c0158a5914ae04fc405817f010608a431b806501be019c0158a5500f605443c390b91fee06b6390873b195e1b9c52e417f8c6e037c033802b00ca04fc405807b0f0e42e4244919d1fb2021c679416d902e03ba09fc0df00ce00ac032807b136628bc84b8b91120a2cdc5ee8a050f460eac3c390351626019403d836d041d037e032807b02da259c06f8ccf00fe4ecc3c381ad21620914483828f217204fc4a5817e827f01ec9d9807f18520e043c59045027e05440818fa10a3e4664985428f9852054430e8637208a0bc4444851f0aa2301c9854245a39a1eec31b894b0e4242e41148ff6835b259c06f8ccf00fe4ecc032807b02a21e1c58c85df141228cc85889f11c8a29cc31b894b217205fe114831082db037c667807f2766019403d81510f0e16540b687b507560f747e484bd080a05fc3df87bd0e42091431b878307263e120bfc16d080a241c486885d18521fe40d68a55141224d49e28c1d0b460bc419f827702fe108a0d6c90d0ff2241c614885d080a16742cb892d140a3b74178833f04ee2bbc18a8a31071a060641088ac82db28bc2cb8a32827f28bc08acddf1465040e178833f172203dc6b18c2f120e241408181d510ba220c2be857b014a06042288799105619cc1e0812c821b0adc80583a481bf2d744b38ac915720454086813f26120bbc032807b0f961bf403f93b30d76) (q (ReplayFast.packedGroup 6 0xb3600587028593002c4be425580160952023c00b008d0b1e0058eae8573002c82d42b380164012154c00b1cd90a6e005932c851f002c60d428d801611a2135c00b264d099e00592d284b3002c8dd4245801645d2119c00b234108c60058e768453002c83f42278016401a10fc00b1881083e0059042841b002c64d420180162f5a0ffc00b06fd07b600589fa83cf002c53c41e1801625220e3c00b1479071600587e2835b002c54841a580160dea0cec00b06f105fe005837c82fb002c54a413f80161f6a096c00b0fbd04560058a98821f002c52741038016297a07ec00b142503e600589e081c3002c54540df80162a0a068c24306de010a058c00b058d02a62bd8581030a02a2057c07d17ce2ac204aca6b0259012e0258f6a8123002c7eb896b1479022698480f880f71b2c04886c880e7032405c406b8e0a2352033c00b129228a4548812b024e254a025caa509b624c44cd8ef51eb63ea2015c00b1672308c29d853d0ba2174c23793090292495481580b9027a07149b48eb480370be47694015a0c21eca005c78700164a5c00d8067109601cc015804b00161f5c00a8d09213d019e00a800b0036180c0358073002a019c850888a80cf012c039806700560222025c04b11660052025c0732766019c0158a05002a002c225800b0036012c30140738016006c3018b3516ba1f542e281ae802b002c00d86030f0e00545808ee5035d005600a8073001617ec0ff801b0f0e0b342e2895680e7005403d800b0f0e42bc1b98d1d19b601cc03d80898036427a03dc0150bf60544005801b0c061e1c03d8b0300ce37347898c5c80f7006c00a85fb02a2177c00586030f0e4ec44bf80e71a3a01ec0338dcd18b901ee00d86030816002c3c393b31faa2c540d2833d228a1f1200ac07b002a002c3c38d1d206501ee59a800a80e700ac425806700161f2c3e0406ba35206ba00ac00b0f0e4a5c3c387970036180c501800b002a1f2c0338003120a219419e8afc802b006c3018a03002a002c5bc804b86e2001a00ac00b0036180c3c3884b1e7636745f98a0313a2102c1a186f08017006c301804b002a002c0688233035d012e035800b009602c485b406f900a034a035c01b0c06005400581af2766019c015801b0c0600543c3806b140a28bc00189b680d7006c9d980e100cd012e005804b002b47fc22f808900de00540338095011201ac005801b0c0606943f0807316f20cf487182f916c6089c3348219138e2722039c08900e5005600d860305f2128c04a801501124ecc0d2806b0016438c5b1830d043201ea04ac09523fe034204ad1ff0f0e025418e8d2d022a1e5c18f807c812b2d7400587e1182202241b5806e8113025405791ff01120342069c9710b3215fa057d1ff015e0346857806a8167430c4ca9036815f025405893b3175d02b63598b0d0d61025604a800b216d02263c3862f20c21e0c34d8f37064211bc5db406b801601ac04489ac80d702240378089182201ac07d83772766025604a80668113304403580fb06d6006c005808900ce02c45b6885910da2aec58893b314ee180c5198a09075a485c69a8973210615dc65a40898016006c301836b1412000c5198787136d01fe001890480d701fc00589d723fe01aa03fc00b0466275a03dcd9513d501ce4fa8a37068e006c301911300de2a24167800b14e601cc7178e23141a47fc4ed40738036180c17c866880df4ecc033802b0016006c301806f145e29544f681ff14b2337c89b406f801601ea035c00b0097006c7e0400b909600ac035804b0016117c502400b8096212c015806b125a28bc005806f2142274a037c84b0036180c059887b10ca0ecc1ff835508460d5464180fd0031012e035884b005627b45208ee5009501ae772801b0c06212c3c3807308be02248e090e317e646143348e2b016628046aa82c5008601fc31786fb00de2bdc48e82431ece01aa03fc07308be212c00d860301122fcc87187872382461471580b3225e2cdc3cd86c1268501ce03f80730036180c4258787223a02b44f280b3136d02b600d8603109601cc3358e4a80ff022456b801b0c0601cc1ff84a305f202b44fc807f034a2d8c5568e8c815b022400d860305f22b5c251884b00e60ecc1ff8787015a01fc71591a713ed02b600d860305f2022456b84a3109601cc1d986691dd901ce044801b0c061e1c63290e3094629a4039862f0df63e9c8118e1c80ff3b94044863100fe3bf46a3407f8036180c0398e4a80f7006c301807b0d22128a03dc01b0c061a449d9801b0c060be420587871c562cdc5968595246a0bb49d9806700362d24301406583b64dda01bcb7f04a5006e01b801b00fe2eb200dc03700360194058845d00f60fc40a8801b034a019c183807f04b101ee03d807f006e019422e801b0162019c1838a7f0f0e2c041198b13230a283c610917d015e2e3c4ac81510b2a12546a6407b80ca02c4033807f0f0e01ec5808233104501ee03280b100ce01fc01b845d00360c1c0d283f104b20542032c065006e295c03f80d080cb00ac42590b0806f02b401b806501be202a032c0ad00fe043c081810f006e034c056807b02a201fc00d8787034a019428f802b00ce0f4c3e5828d199e369c3ad83f9082a177c88b87c519e224141d382ef204a238c7674065806e02b4032410f966a00de03f8787006e) (ReplayFast.packedGroup 6 0x14765d48ed100c914363e791f0870b1f3c1e983851e721edc3a08ef08a0f146c256801688a71a5c087442b8c4230c2204c7b10f5e147458b43858f9e3d92038c0710707079c168c54f021d048e3cc812280e319042e1826702062ce40384097a0ea102c4828c3108ca21bc6de852706ea2c241c340718c82099c08186d3038e01c42a887b50756025c50383ff060214fc69c82d086030d54180853886ab162c86c81508603379c64390510b110b462a8815105a204847e287be812f15443da83ab1f1e3f2404b81ab01f10bfe31d863901990a1607e830d155d06ae2a8853b0a72043c23580cd01a6049633e80e081a718ec85e4097838e091407e81e701f615445cc887916221efc2ee82d10b12133c56940718c82099c0d686e10dbe079c369809701a601c409280950532005c2ef81c7080e1f0c081890d0ff2241c42e8a07035a188407c80011f1e0f641818c4d19560a14046412583ce177c0e384070f8624343fc890710ba281c310809501f2040c87d80011f1e0f641818c4d16ce3d82000c5df038e078407e830d1ac600044ad880107c9025607d820c80e3034c3208267012e281c0f385df038e06b437086df0c420784369812509361eec483890510ba231435b80710b2a16743da8f8f0c4616cc1d580fd1036213c129800905ea0734189831906aa031a038c1ad0bbe1eec4828883093601c40f0857b0afe0bfc29381ab01290bfe2ef88af0a0e043a092c0d3024a069e070818b8cfa043a092c64104ce025c50381e7035a1b8436f86d50da60bfc0d38245038e079c0d585df0f86242c48688b10c0a0494382889109261432092c1e70bbe05dc092818b01ce1e242a485eb0a95069e36982ff0bbe071c0f0838d0f0a10240d387c3121622c440684930c090bfe2ef81c703c216542ce87b51f1e0e341d587850812069c3e182ff10fd034e3208267012e281c0f385df038e06b437086df03c21b4c39887330d4a034c12283010afe16542ce87bf0f6a3e3c1c6890d07560bfc3c287f914610c060f385df110635ba069c1ad0d4a1ccc398864104ce025c50386e10dbe1b54122812103ce177c08186d30f7e241c482890b121a217444188b10ff2034c7c78cab0856036410640d38bbe071c0f080fd05fe256c069838d17320eac3da855d0b2a203217fc23101f9034e2ef800112b60e341f28785100228c4609857a812f079c0e385d9038e0ffc0f381ad0dc21b7c0f080d3110621bc2ef87310e661a9c35280970b3a0e343c281290b061de41c740d3918a220c43781c707fe079c2ef81ad0dc21b7c31081e10f86241c17f86b700de09442ce80d3070a0e0c229810e85ff220c43781c707fe079c2ef81ad0dc218840f086ad08fe35142be8573071e0c0417f89528afb079c2ef81c707fe21bc23f8883070215f42e28c3088ff1de42bc838e80df1adc2bd82510a4a01ba04bc7310e661a942bf8129024e025a232c88310de3514093934088a71b7c37083e5071a18841c383890d5a093c1288129100a20043c2846508fe114a2f5c48b0b1d175e1ff85d70bb3241460445d785e621bc441838720f60d7412885251009171650382ff00cd075e44181d7093a15ea0ebc883111a075c17f880481174dc404545c3835a05f436a80de8b8306b436b817c8b7f0c1c7c145bb85c64ce43b585bb0b7b081c41445bb857609b2054c8831e7a238c17e8953015116e62a2830b1ca2116c2c88f668b6f168428f8b3711063e2a2daca091b3e03f22cfc51f1dc6243a1a3c34b068e07b22cbc36f088605bc08c42d585e64b720c1c18305a90e6e31e839a80030bd400040a98ef202a20f2c05d03c901ee1c5807a83e318e40f843118f120c422c9c77f178510b63c0842c856b1e2415a43eb8f120faa2c8c05d262d159e2b385d68b1f159c2fc458d8ace176200ec5670039051e2b381468977159c25d44b78ace12da0a8c59102a1162e2c581508b13163c0a840e381c6054209cc13902a1161e2de81508b0b17040a845538b12054209ac13502a104ee09d8150828305040a845518b7e0542254c4a902a114762e181508a3717dc0a844f78bde054227ac5ed02a113c62f5815089cb16ec0a844df8b72054225ac5b702a112ce2da8150896312cc0a844ad8bea0542255c4b502a1129e2568150894718e43c4802109123da2149c4d7052505762028954800300040ae44a1868a129a0c8c363032111ee0438ca088ef0d1c56141078fb2041a0e0c05f038111a663b851c83cb05cc0f2445f8f9a2f6222ed36d0205009601283c488b31e249184451a0c21a6a225c51f0b3d08f61b28960804f009c422408d847a023215cc3d90571111e3e88dca88670da48f5442d8c5e250a215c061238d106693881ac87ef0d9459e43f18c6a25a215ac6391fed00a601482b48443020c110403b9e8a00ea1f5c6370a350f761b19396861310549814149861205221edc7890ccd0f065b99262873f4d740f34399a3b6043a1cad0c101bd0dfe8ec810286fb4774503437b9d7606b21bcd0d5140d0dde6a781ec86e7115481c43579d0a0d5c61a43718b1a05421b6cb1116550dae2ad8a0886b7164c0a843538eda1da416f812c80e7495403943418c6e20da19fc21b0fe50c8679b80fd00ff01fc69a400b8016398a18fc00b14e90c760058986861b002c54f42ed801625b2168c00b1385))) (q (ReplayFast.packedGroup 6 0x53c4688115038e03f4119830d05e21b9432081e10da610141e2801911be056c0f581cb18523064070924f159e055c0fb883d113d053e19480090da6170408a85c90a7211c48fb83290da603c42e08115001217240d6817d048a39e4483885d038e30a429c8471121a1fe4482886f0db21b6c32080fd061a3e8474080bb0f6a03f40f083ab1f92108c210822906360b3c0a7891281e30ca400486d301e2170408a85c91fca2c92078c32900121404369832901e200241b0865b05222e6c5f743619af203843ec836101f2073c1fb88950cb203f40f682ed05e207ac0df85390a7a3d9c05d927b062e0fe442c8abb159d0d8607d853d12de267403a902b0ca503c619480090da60d8407880e1021e10041db82bf8fb222541738f6500861d3c15f8242880311c43ec864f0bd60b9c7b293690e9e0b0466b43b78d1607b2078c47108de1f64317892703720edc2e58f670a6e4da47a482e52672011422180f102fd0ede49381b90fb23e6430a436180120d841944383990e0dc21b0c4710a82045474a80fd1f9a281c001890510ca1f6408786d31a6a17741b080e70a92151c3c480e116ee1a2c27f8f6503d90d8607e87d918ea320c10a833d05da0d0c17383b701f10ca600486d304ce23442e142af85ce0abc32941ff86520cb410481fe86a70d6c2c484d1274d0aee984801722c62a8c2ce428b85a2040a0fcd3091719034617380d10e31067617380df0c5e04543e7912a812b18bc3a1822505ba19c43b683730ca501c63b9874f0ed60b0415d83a5074204ec3c08bcf26d101be0f68065833a0382004c0b100e2037c369809500de04542e08009140e019400580e1022a068c08884c101f90196503811512c605ec032815f05ce03f400189050c5e2e846d0912d0ed9019660c8a0700ca080c0d74065940e18bc3c4817b1ed24e0c0d7400980de04542e0809500e2037c36980090c5e258c60c8fcd02f61e245d0814b1b4205640328c192672076c8b1806302660e92032c7891ed207e4041813d00ca0e920fccec306a63faa0acd3090c5e4da40068b8c801301bc08a85c1012a01c406f838303ce06b4005815901c204540d180e10c4e0e0429581e10da6044407e817b26120024006809b01c60a2c483890503f22222145c7bb125617741fc85890746161c7e641f98c4e1b8c3728b37118a33bc4ba8623108e14a4227844d1305003631a8c98801303f437186e50a56078436988bb166e238c67781f912ea0024006882e83f322fc48487bb0bc61cd449588bb118a189c1c081f9006e113c35b41f98c4e0e040f088bb117e2cdc46289090f7624ac39a85dd0bc600dc35b8bed092a221c2c580530ae633bc07e4037854a00da0acc0e1022a079c660890511c607e42938159034707b40cec68b021d05660708cc1120a2cdc06f81e10da6044407e8cef12ea1e440e4815902f64c240ce810f0aba40ac07c8653019a11c429d903d0171067692a85c501f105ee319846f0ca50566030805d040e4da408788d3205649542ae80f880df025420e807101be06b41c181e70da601bc1e98f410f6a1f3c2ca9061195615440a4817d0f52177c36c815902f6081c08788d30a16157445780f9034603341b7803882f703840be868503d905660f385df04de03f40f08097021e0bb428587bb115e241c42e8c2902f615744a38a9d02b22712037c06f012a01c406f86d30f261ed2037ca07012a01c406f81ad070632ac83080fd0da601bc0708361012e01b40f640978c5e3432037c1e70aa2177c655826f0b2a0784313872d167205f436c8c17120a21bc44188c500de2234356840b08fd025603881ad07060a2c04a819d01c2002c0e38beb121a1fe44858905118a220c43789071852025c07c40a58f6a3f947e44097822a071c06f81e703c21b4c12284c3140e327c0f689c101fa0c346c88f1101ca256c1d6840104f637ec052821b08420e1c35680970f5e07143a8857f05a6043c2628853119a1c2c2f084ec812f189c0f085950aa2177c2bd810f012e1f9446684c509d9130e1228627022a071c06f81e703c21b4c15c8f4101fa0c340e2895b04f62b3c3a8857f03da12f42618fc904961ed42de8caa833b025407c828b022a01c406f81ad0da618bc0ce90270ca506762f680fd0c5e071c0f381e10da6281c1d685ef0b2a32ac2e885510ba609bc2ef85d70db205f49b48653008a14dc0ce8ee68bdf17b436987af0f6a07146538eb1173614ea2f6c0d908a117162ae810e851701c41c181e7035a078436985c10dca1b8c2f685950b5a0f9440c8095038e14ac0d680df03c203e42e280fd051603843138beb120e22249198018851703e43cd812d12c63064720828b221d17b60d686e30dca17040e3807101be14ac1c181e10da6025407c85c501fa08cc5ee88f911e6217458885ed03da2fac070862f12c630649b4865303d607f40a6846f0632026c56583e48bdb071c0f088d88b8b043c3cd812d138217142f5c1ed0d1603822e2c4031832258c2e245d987560f0c3da811487070e0c106457d84122e2c4ea865a87070e0c081857d00e2037c369825505e203f44e080d9057204542e0812d154a11c484585c5841626f22cec0e30751160e36d86d906e915fe02988cf0de515f60588255041a3b6417880fc8ae7161c2c280630416464412d908b11a601f22a5c4950b15) (q (ReplayFast.packedGroup 6 0x2e4032811500121b4c1e987d10f61019600486d30b82053c0f680a9042e06e44938064842f002405485c101e202e40a786d300de249c3cd8f99051e105c04187d91bd6145430a81e50b190606208870a82e7170400487d9035a078436987210016249c3b5876902ee0b9428a880300c605344ba40a9829e03c408185a1035a0c1c28f80b90702078436981c7048a0d1c054800b0d4a35e4231817312ea3e541e388f91972226c0ab853482e71ccc40188a50bce3d2a054c245038e1684372851f03c21b4c0548bf90f7a03841e38907120a35e44ba889b1852220c79e8463104e14d405089531bc9053e2e0830701e2040c28f80b9001206b40f086d3029e002c351862f080602545d080fd002e22140a981c6829f170418380f10206168405c80090da6053c3178403012a2e8400b8153048a08cc5fc41538fb20b9c0dc8b751ef5053e2e0830701e2040c2d0851f01720e0400481ad0da6038405487d905ce2dd43a78fcd22fe0afc0de936681531b940f081c7048a2fe43de83c7120a25d441380a8817306b40c081150dc61b9412a8a0701e2040c0f0840b0172168410b8907029e0ef455b8d3516aa25d439985e70e1502e60c0811504ce0b2405c8255140e03c400481ad0da605cc18d892704fe18ac31686a30d5618bc2058ab7020607843698907120a226c437838f070e054c3ce865312ea118c3c8809f0a6909fe0bb81e10ef6222443a890704fe102c1c7838702a617f44ba431b82e6281c20581ad04aa41e407042759d2a14546f54173801203c408184f10eea281c2058181022a099c16480b904aa06b40f086d302e609d43be878901c2002c18d858b0b1212540908d05069a05344ba87f304a20e3c46586b6869b2c7416785468637102c25a84e500c64da417281ed06362b3c59d833d251a03e218dc865000638c407e427589e209d41ad8589096a0b3c2a2427589e21f6413a81bd09ca18520b9c4f102e6059458e854909e21df418d84b506534b242c5431b80c60a44576417389e20d6c2c484b502e63a5416783f5052215143be8aec85ab0d0c07c42cf88b6366a13acb1d0a91060605c800905921f6412a8a0701e2040c0d686d30302037c16384090816147c44489070ef621d437086df03c209fc1c7838702a604a42fe837483031e6c05c800905921f643a88255140e03c408181ad03c21b4c32084090a3e102c18d832901f206fc13a82cf097a13242638b25088e0cf40c086ab04ff222448382d48303102c28f81e122120e3c0958129156e241c482889b1852382479e8535066a1fa40c042758da609bc13f827519520e1c44b886f0bba309a194ca070172002420586d305921f643cd84090c821d4412a80f1020606b40f08329059e09bc13f827519520e1c1f1887101fa217460e43298da6002405c82c90636281c20580f102061f64204851f04aa12f426484c7164a2c5c65485bb03da0d3455b8907113630a429a80ff06690c6e3908d7a85ab1a9c55b42cf8a3e15fc2d18127042e21c4451838f0d5a1602164c0b90012170c2e088ed0229085e28f8e09111218b435586a9100a21ca0a7c871120e085a05cc255140e03c408181ad03c2071c1fd814f01fa0c341d680b90b8605f432086db0db21ea473c8b63120e21747048df704f300cc44740b9829e0c3407e8a07038e0fec0d680b904ce0454320800310f6241408a81c703c2056c495885d0c3102e600486d30f9a02e426f87ae8173281c0e3814f01fa0eb418683fb04aa03c408181ad0da6147c167827901c2189c16482d51112006c42c80bb10e2039c049822903d6048432380df001a19543c08633017109f613e9075042e179436f870b216509e6167822d01e2040c28f8a07038e053c07e83ad061a0fec12a81ad03c2197418d8d6b245622245a2890510b221c4049838704fa09e436f82168637281c0e3814f01fa0eb41fd8255035a0b1c3558eb1070e07ac9c08870859f03c4081851f140e071c0a780fd075a0fec12a81ad03da087c16780e11d6207ac049885910da4e2491542cf8c4e4ae210fc1ed0206147c50381c7075a037c1638b70829f00240a782671796170a10bc389070e04a409386a7049e0dd43e285e50e15053e503825501e2040c00486d3029e085c60c8bcb038e04541d981ad01c2189c1fd800b12562f542cf89050b2a21bc27883890242162210bca07038e0fec12a80f1020600242fd81ad0da617040be81150db61b6473c8907120a24346148e0910de1fe410b840301c20c7c26f84f10f6a38942c44217940e071c1fd825503c207b41a382cf042e47f44818f0f084a0ebc1ba88330f2203a4928414f841207b450381ad029e128c79b8a9c829f071c1fd80e104b230a4483892a824713c42a440f180121b4c194814f063603c43178c1902f638c4101807d054503c618d814f01e20ca400486d302460bbc12a821f0416080c7b38e511561087e2be821f1eb60f541eb85c708e217546a54123835a038418d86d300120ca4078814f11a2045437186e5038e043c0f08401140e0ecc2f58b8b138208240bd800d1cd6010c04883610136048c10a824305c60a8a091c3fb0c4e3274432886910de22fc1c483870d4e093c33284830902048a200c0e1021e15f41db436187f6072410d825100fa0e1c1958871067a30a464e431b835a1b4c004832901e2) (ReplayFast.packedGroup 6 0x3b6c18e8b41022a09e418680fd068603e40df817d00c6462c28784dd0a720dfc30982fd8bba13d42d08cd8857f079c13c817d0da60afc162830d03ce23b408a80fd068603e40df84e30be20bec070872705fa1044209874b11261a0c2b242fd8f7a2e3c484859511b6184c282875685f7122c07942d984a6038215fc0fd068603e4176830d057e1f44164c3e711b90afe02f805d04f205f438d80fd068603e417685f105321d14129429981c20a0e341810e84f31b4c176830d067a0b9c38387170e121bd413c828301fa079c1a1810701f10a0e176830d05ce0cf49a88345020e282213cc31d05da0c341739003067a03f408a834301f206ec13c827f095a099c070800b1256189c5c7890512b21654001849506e204ec503427f87f2102c21c8fcd140d09e6657800b04cf18bc5d0425b80c604ec2c4425387b61e24806822312c908de0148231896213d42c5422f879e0f447b14217894e162a109c7d9162e0f9c1e98b73264214548278ff52276225a105c55506fd080e04180870f124b3a0c6c0f5036a49940c6851b0341076e597821283af06d476141d18fa232a430d41c99ff2123428c80171ebe151a0b9c4df0b15054e31a938481e3038c2c440ed86e635e205cc51f07fe1f1448288830896075a038d2cd1831019631c848908c100a625a84e500c5009e3ec84ae8013002436980b9004e00a401a88ed022a170403283cd01da12d4272807081db07444938cbb00dd02360a5843c80cb00a400480b9004e00d447681150b821b4c03284b509ca3f34038c06305ca1f6469187730296466a032c0fd004e00a400480b9006a23b408a8173035a1b942e0838101e2040c0f086d3011a0fe40a980ed01f2307442f88bf1192074403881bd124e03843138b4709e216242c5806501322d8423e854d0efa4204976407183a21f640e48071002e3f3416f8b7483a31f6427b8c7081db1f640df81c901da06fc3ec82df0fce48920e4c51309ea185a0a9c027011a104c20883f901fa00a400480b9006a23b408a85c10fb203c40d681e10da60eac1e589750e16138c03881bf22fe03b600b80a9828213dc2c440718fb201c400b8153037205fc21e407185be10ec0bf809500e102363698009017200a401a802711da04542e0811301fa0bc40b981ad0dca03c408181e1015203b41d583cb0f7a2d8c4ba89071852382419a80e7011a03e461c80e903961e42046c7d9037e22540378927028213dc046411381fa1f64176834305ce03e4691814b139903b617887d911da045437286d30152307407c81bf09e21852054c38103c2217c42c88c916222aec3e28333066a177407380651102189c0708927028206e4046c417034101963ba85230a42162c24a86b71d3a074437440358052009c05c80090da6099c2e184df0a1900a605c80090052099c61185c2805300a407e82f1061a009c12281c7035a02e40788103001207843698641006a045426f8c230bb205f43d48e790db61b645b1890710ba38246d88278806b03f417881c703c21b94371823302b60f1400c885d1c1200cc062888e8053009c12281c7035a02e407881030012078436983030052099c08a80350b2a12d42728f5b00c6082c60c832d064e038400580bb067a2fe405483c70ef225d419f8b62806b1b4c00480b9004e00a41338115060609140e381ad01e2040c0f0803509e22a742c4858b01c224ac4828b371f2a25d43f981c9170a038a01ac6d3001202e40138029022a1704133830300ca00d405d832d060a082c076851c80cb06b436980090172009c01481150dca17041338303048a0e04078810303c20eac7ad8515011a044c6bc8f4709c20194070800b095241e45fc80e305f616c41d4858912ea2d5c423814f8532094a089c4cf08da05444dd80e2811b3d6c28a824b072e0194267815080cb06b46bc84e101c2002c24a8627164e24aa01ac6d3001202e40138029022a17041338245035a03c408181e100ca16c444f808d0496053c6bc80e10016189c83c892b006a241422288c502261adc24a8150829f06b40468303048a053c0898ed118b643ec5ab838282270c0c1ce813b01c6050431a8203060a488c664825b20ba0c9c08980630a2213d4309414f83c21114319845708aa00d45c5815120f20adc0a0823701c10236181824503c20e8404683a721f60fc40718445006a41e40708d7908aa3fca032c6d3001202e40138029022a17041338303015201941d0808d074e43ec1f880ed8276038c03184a90a2a11b4270406581521b4c00480b9004e00a413383030496019460c8d7903b6147409d922f01c501960138115048a071c0d680f10206078403240a98da6002405c8027005204542e08267060609140e381ad01e2040c0f0814f04160a5c60c824b00cb0384005862720f224ac5fc82fb05fa241c48283c7113623144ba85350d6e11e43c88499093d00a626f8f8e804f02e40788103001217ec0d681e10da6147c03281150152071c10b85c302fa1e3c1228e79120e226c01380fd1f1e0c0c1ec859519521734304820b211627cc05d90a30a6a096c23186590efa18cc87f8548804f39e448687f90a3e241479e89071852217436c86db05e208c47d080e5111a36f46d880270b060e3418b8791106600a411780ed01d24e1a10bc0b900ca04546118008829f0a0c16c90a28153))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3407e811503ce0bb4064841d067a089c2ef824d0bc2178c2ee817d021e142c09f822d0d060a6c0708789239e281c140831d001231445c788fb11e60fe420888db16221c2c3ab8853058a02c40c1844108761524137810916950a064a582790e8a052c00b81b501ea09fe0a081a084f3252c31b838b0d9212c425584a70296005c12ecfcd011109362f185df0bba05f439087a90e4e1ee412680e10c6e1b2436584b10956129c125825d1a1e281c03d814b261236ea12ec1e10b2a16b42d58589071a048403d86eb2012281a113c2270229093639587c8807305ec00680cd0071089e0be810f0d060a6c070862f016205ec85e8a9d0642281a105c4f3201d080e3e892050f6e0b8465441f18d9212942538062830b06143c28939025615dc3f8888883a33fe4281419b82f6003407840bd812e32ac549403b81920bb418680bd00760e641a281d114121f6415f819b04150746801803b83a2079c087803b0287153c1bf403b861a0bb406480bd029a07440f3811501fa0cf401d82e70da6050c37c8cf90376035c13f81f119861efc1d583b9120a281c5338585015507c62ee85df0b0a48342c54143861a0bb406480bd029a07440f38143022a0cf401d82e7021e03f40f083950da60c7416381f1116a1fdc4338b1111f624dc12e87ba83e3192433e81eb01c209040798223044a12247f581df819a08420e8c30d05da032405e833d00760e54173928d1e8a1f644e681bf021e1f9c3b2861b1f9a067c289841b00f209047db81df040604920cdc1bf0dda0c1403141758f1203cc01e854882cb1e240f88ba1259d05361738b730f9e0b220a1c491021d03269a882d501f902f601d829a815704ec3148175019212ac0a8408d807a03ca01dc399011a0dfc01d834526a202f40558716817b0bb401d8345017a02341bf935104f20c3419e937b06d606fc0a187130e2214640e84143837e424c3408a0d0c5e3d8c1708295269a4b5421c822308de01e40cd8a6c817b02341bf803b068a4d4476d83990157156c1828a08811b0bf401dc2790c820bb4186833d01fa0bc41a180f900760b9c38387170e121bd408a81bb04fe0c740a680f903c21b4c116808d0296281c00183b91f4640246948905198623e40c2824d04a2093c3de8b5510ba1c2c3c286af102a20e444481f70ff602ac0a1408d83760b9c369843908820eac1e887590f42330c50388f30bba34a4588833504961ef400b8f0d001500ee07e834301f20bc413c86d305da0c3419e817d017a045414081e7027e02340da81bb002e3b6c16d831d0f5232bc0b288f3162233ac60b82d90bba05ac01d84d30b15059608a87a1044e0eac0a5843a811b02f4140813f022a03f413c86d3061a0cf40b28905166e000c3d08a07075602320b2c0bd050204fc0f3811502fa03f417882790da60bb4186833d19d6059416d801705b200ec21e83190816281c1e88fcd1db6134c18e87a9182e32bc2ee832c8633079c73c87bf035a17742ef8edb026b04d42c442d98da60fe40a58e790f7e1ef45aa8a07035a177c395864d0f0a0ee47d190091a523b6c416884911f225440a6885d19620c620b2c1e7088611047a2829507f2052c3df83f50bba177c0b28588850302f408a817d01fa0d0c07c82790da60bb4186833d037e0a0400b82db0636241419d843907f20b6219dc33d061a1b4c07e80bd022a0d0c07c81bf04f20a0400b82ed05b60c6c482817d0676281c20582d8867702f436981151e8a0cf418680fd068603e40df82790502005c17682db063624140be83d11f9a3b6c26c834d06390c6e59b80030f42281c1d5841508710b663df87bd0bba1c8439382d8850303f41a180f9061a06fc05e811502fa0bc413c86d305da08b40bb831b067e0eac3d088f911e630a458883610dfe3b6c7e68165140e102c69487bf1d720a045aa85dd0e96068442180e7177e0cea1b0c0bd0da6045419f83ab0f4223cc58882951e8a03f41a180f9061a06fc0be831d0e36305c26c8d18867f0c34176827901fa0d0c07c817d017a045418d81bf0da60cf4930833f1db6018c18e918b09b213741a68905166e089c0548f210a72040a1a6cd19182d0cfe186833d01fa0d0c07c827901063fe43d6821086370fe40a5819f140e000c48287bd05021c8416c40bd81fa0d0c07c827905da0c3419e8b410e220f9c05e87d10b9e481416d80170a32354a05ec6fd04f202f461d83f9061a03f41a180f9168206ec3d483e702fa1b4c17681e70f7a242446d810f0a161d5c34182c501c2237431787a70f120f6c967900d032e088c0648174817b1bf418e830d01fa0d0c07c8b4103761ea41f3871102fa0bb419e80bd0872079c162831b0a16043a02bcdc30f76015c503431b8da61d5c18d8afe866b06d45f280f5052a49ac0d042bf85c20a549024279857e043c13c82bf02fa1a0c07082bf01fa0d0c17d80f8865b0fe401d858a864f1e242458f7710c60854734854c86372d041f387110da60fe4205827f087a281c16287a70eae015c46b42bfa00609e415f834526f62824340832f14190c1602e910c85fb15541cc42bf84f2079c15f82fd05070384141817c85fb09e476d87a9063a2d0408a830d01fa0d0c07c81bf02fa021c04286d305da0cf4182806105c24d3414a827f044610e45c7841b0b2a31e42ca837f05fa16847f380f0860b) (q (ReplayFast.packedGroup 6 0x3b0c0bb80ac81731c3c3e6876b1af60b8c10f406799521c3c3e693aa804f197401381c70e5a189c26f85c90206147c654826f0b2a1a8400481e10416222443888c70d624c9424e8c23140e0ffc05c82510bce019a105cca90e1e1f349d58254804f038410580270b920a3a013c10f04261c1c5928027076d084e087867d01bd082e08787cd04162c5c44a83b6841706fc2e687e684071c442388d7882c72cac2a8820302c62c5c3df85dd0722162a0b1c7bf165615443da85dd0b161624269820b059e084c5a081630a7e472c87287892039084e2a8820f9c36162a105c5512476339c90742038aa2071459181b58f5e1ecc14a858b0b122b6493540598aa2083c0a58059085e14ec5738a651d32162427c8150833712c42c541998042350c574805f096d019e50381ad00121acc12786b103c202b424d8067076238f4023419781b6100c636847108de018c03e82231239050e3c48cca82273cdc7e9807c820f05442c5819918f503264378dbd0b4a149c2b883e50f3209441c740ab8b42344a034c13b0336350c071403b93ce1b2200fc2ed061a02ac3c6803b01920cf4089814301c201a400f818b0729007e4e687d9037e050c1738f6500724bdc0838d031d4a3fe410885470b2e007c24640698f1a0cf418682ed019200ec055811302860b9c07e8069032d066e255863d0d91065e17381970ed901a603481e7022a1c84681873d098206d407a8a07029610e41d5819b034205042cd85df0551066e0f381150bba146c2cd82a8832f01a408a82e701fa13bc0cb805f00c214441018a0709821c840cd420385ce052c0cd8d030ebe496a0cdc6cd1a82490c31893650481065e2778e410ebe1b349218241136223a20a1c2e70f12053c6cc84cd1aee2b52089c0ab0f1a00ec06482ed061a0cf40048113029e079c0cb8385022a066c0a187211d861d0c65780f5082e141c13f4143867a0c3417680c9007602ac089814f0f1a079c08782e70eda067428b84d709aa14e40a141d78c762b320cec48b0415066e0a7878905ce06d47618f650eda0f6c21b8431261205d427991630b1e038c1d14197867a0c3417680c9007602ac089814f0f1a0024503819b1eca075c0cb419b8816079c17380fd0f9e045426083b9201237346618721024217743b689e7201e0dc426b8d76832f1e34503840b067a0c3417680c9007602ac089814f03ce0c7417380fd05e23d943b98e41169a110c3908ec309de135481684d7033e065c29c879b06e20dfc0ce85df0a3e10aa0a7c2e7139a37cc0838ec31d4a17cc6d141138f1a03f40058113140e1304055878d00760324176830d022a053c0df81858406084c4e6414f81560c343c681150f9e281c17682e70076032419e8185088610ec0da814e830b1e340f380ab061a04543e7831d01c2002c00481e100760eac204840b0c4e177c83a890510de23142328cb5025202b20a7c7cf0852413c20d87b71de23fd2089c78d01560c3417682e7067a044c477811482271e3400580e101560c34004831d021e03f401d82ed029e044c0f3414f8cfa037c1c0862705e20784657819b120e24144448b37118a399467783490f3e300435986230b660614726884f029e141a0cdccaf0f7a32fc19885dd030a1e7c59b88bb091e2d820c2c5950b52066c08140ab8f1a05f401d80c905da0c3405581850592079c0df87d104062c5c13590291af10b263c680ab0592040c16880c905b32a4c14d42d181561e34164810302fa061401d82ed1956025c13542c98f1a0b4211bc25f217e052c2a9918c830b1e3414141099002322c3cc40ab8f1a04540be80fd05e2078401d80c905da04242fd80ab0e421ea4393872b0e52038411b83950dce1e2419782c9140e102c00183b921da40244828cc3030a23e2164c94b03a10afe31b93630cde088c09f42378c6e1b2411b9081060a025c7b342378c6e194a055c1090f1a0454087817d01fa078401d80c905da0c3419e82370b2a1a0c14d80e1057e0c141bf85b10b4216bc1c682d9059202ac3de42d985da00ec3c6811501fa24140018a0709e20bf2055c1150b4216c40be81e1045a10741fc840b0822104c50382d90bba1eec4828909166e236c78a8855015600243ab43058a76025c20642d98b2a06fc0f082d905fa16842d38103071a1e1429c84e31d52184a17ec62f03360ca215fc68301c2045419e8f190dd623ec47988db16221eec24982be85b306fc25e85af1f9a040c16ad261084d0b267c487bb09ce1ef211bc1090f1a043c0be823704d61e3408a817d0076032417686830eaa0384627800d044d08de3c680fd022a0324084810f02fa00ec176833d0d060a6c0708237063a00246288cd911f6236c15fc757058a089c140c1fd0446090211bc0e1022a473c503894b046e09360fe82230c7d08de070813f9ff204fa113c5dd027f3f9c3c48964815718c40df813f029602ac1e79260815706fc0148227094e3f340558062844f43e400b84f70b1504fe2588591046d04263c68115021e05f407e803b01920c3417681e7044e17742ef85e30bc20934084878508223e244828003140e04fc5c780090502060e34180e0827f16542d4810303360a6a084c30d00761e3407e811503ce0bb411385df049a17740be81e1021216542d685a90b560e340818f1911e62c4414d8ab70336281a084c30d0076) (ReplayFast.packedGroup 6 0x4e2788172800f00041bd829b000e004c39293550d321e245168a9d061a0bbc9848489080a00566938076800f000414d80070f1d004e0008eb2800f0f640459355137610cc1048403002639fa000c007034a079c00a80fd038e000401586fd0c6201b450382f3075a0ffc0a48c09120a21bc1c3824b0d9e192c0bd865308e212da042c8650e4221bc745406d834a00040158bc7038a18c437e800703ce005407e81c7018e038404282f108ee07b47198653040e11c4655914c8057001c00a80fd038e00240d6802b140e0bcc1ff806d01c2002c63586271b2225644838889024212542bc855102a101b6003802b140e00540e38001034a01b400f81e70bbe18bc1ff80fd075a026c04f89631d6207ac5d0851707fe0eb417983131fba21641628b11174a1db204fc7a90f86241c42e8daa8137079c2ef83ff075a0bcc389870719561ea46b887c280db154413f402b800e043c0d2801500023d040e280c700da007c015406d800e17aa015c007034a00047a081c5018e002c00481ad01c2189c0f387070056330448288c50d62005407e817b001a026c660890d0ff2241c614885d038e07841228f1112b60bc410d827712a500ae0528000800f001c5168007034a393a003c02b013e01b407b814900021c1c0d2816310b20de4106800717c605ec00681eb24aa40ac32a4163834a0e7c2ef8e18829300040d2855115260832015c015034a00040368707041a2a4c0bd8149019a00aa092c2f505ed02962a880a481ef00540d280010c5e01b4383896302f6031c1bc81af012e00349b48cab12b9031e000870702f61d7204fc015034a16d2036c015034a0d5c00086410a5607147a080f707fe049417983ad00da05b40b18907120a243442e886f0ff22f8c18a82770abe41ec1c3895b039a07dc04f883f103a031a0b6ca770d322912092c015034a3a1207bca2701831a6450c40b982520ff204ec2dd256102162a88c0b038a1bdc3da821f1f9100060008015010a02e400f8015034a079c29585df038e281c1ff80fd075a34dc0ca80c1120e241448680f7185211943fc809d02ee37ec0b640b98a5600540d28001010a0d5c0d5828717e6438c69b8907120a243442e8c2910de1fe4128855f06f2156c13582691406291c11688e7075a41ec90c8315103e335442b82d2810b00042a8853b0a7234e41aa4001802a021416882cb01be08ec07d81a503ce03f408781c71816071437b801f048a0bc44d48215000212f47e480b90f6a097c0e087fd06220492000c01f038e03f4550890d0ff2256c178890710ba09dc0f0852b00020dd430e82010c4a12941c5839b01350b460428015034a14ac165810f01be00240d682c703ce08ec07d80fd038e007c1228aa105e2241c484890d10ba1fe413b800108ce125c284859909950b2e04281a504760a1c2ad93371492034c0798489091642f42c782ff1929034e3c490c30a9212240699254850f29c43498a448477069410641ab8bbe08ec3498a70810b06942a8820f0a36141c165828701be08342a8853b01ae02140d58fc8859715446058265038a0b4437b84a71f950a1e00a81a506ae154410785dd1d0a083429d853901ae02ec04283ab1f9211ac06680d31b9e4a6c4834195838e0654142421f894e0544034c0690282340a0e4c00d0115069622f81a4838334e47ba86ce834b172416c845f0b92005417682451d02070474c8539034a394423881c9043e339c31886fd050e02e210fc0fd01f2071c57782ca8393005407e81c707560eb40e48a06834b14e405d801501fa05f407c81c703c2069400f82fd0f6a0eac0b78aef050a318c3ee8b5510b611d443d821f194d0bf606f80431df6008422a931919021e24070867f25f607b2143c2870d9e192c25b42ed802a172414d8e810a7211c4176816f00ea40ac99a42ed8b921ed400a85c9053639447408043034a2d047c08d1b01162bec7aa42cba39645e419787890bba26e20e4c5c90a7211c472893cf261243ec54e8ed1039107062e48e8109e23a642c44015802a3b542e88f6b03820832154c789158109fe180853a8383005476a81c1002a3b542e882a9053508d60a88de70b1102163d982cb0f69005611a90611956005404280d904fe09a2042c2350b920832032c0650976021427c8c6e857313542344235846a3dac15c8539161e1ed477d845519021e2464242b99d02036c5a087b485533b541ec871108e226bc1f6853e846b3dac1064015802a0a6c11a8efd16e6234211ac01501be083477a805f88a607b200ad061002a339c11a8b431da900560d6805f02fa071c2028e79121a1fe400a90611d02036c29c8b4120c500560e382a903ce0ae40e28a07002a0eac76a8bfd150e03e202fc70720c247dc22889ef0f6a017c03083251a950b466818fbe85972dcc0e241c18f9a0702164cb4300c50aa60488ef5049d09fe1f48ab484a330d40e3424f868e45cc0e34241837e1bb210fc3ab1f92108421184bd03520b2a105cd79012e11c4655904882ef028406340b980c632ac29d816f0f69019e081851f0d4200240f08851111230c446488a3081e1acc05685a306b9009e01380e119521c3c2e687cd00ce18bc5cf406780ce009c07084df0b9232a438787cd0172228407e40b98206147c12a86a1058e220442c8889118e281c00481e1061e007c6fb80b90e42))) (q (ReplayFast.packedGroup 6 0x363c45240eb9aae068202bc057141502e616f801680b30a6c02c80b10ffe016600f80b901be0164070861f020603f407b82f101d503de08180e1051e187c07e87d905e219fc0f689cd112a0fe41d5802710ca03bc05d8ccd02de0c540ed88591102147c278921106b503be6238cb681d7000407e8115038e08cc07583151b062164296888081d714cc2978ee317b903a61d0877f17a21522062c31515561e9205ec3cb0b6203146c14069827633e403440b980b24d6a033c001218901660008067020603f408a828f0f120bc405b80f3015a00f400482c700b102de02f80de80cf04e414780670aaa02b492f8a46815b1e2439d82be80cf00041478b530aaa1e245288a4706f60c1c31080f3007a0bc402cc0ab0245015e3498a028023000451a8a85060e2aca000c00100ae23b4033800100ae016407b886b00222c2c4ec401180220164000805701ee21ac34a89c90ac227aa02cc05900cf037c008805e80b300448eb86951d79015e033801103da02b402c805702f902b603380b080cb01940d6406781ee000459c87fe80cb0384005862700cd015e34e810e8023004402b80599672000202bc0570ffe02c402bc0010022015c59c828e80af00040df814d0309004607b817d00ae02e4008829880af03bc07b81e7051603dc0be810f030602e4095805702e602f202bc0b9008618bc3c480f703ce05f4087850b003e04ac3d481ad001203f4000820300ca154454e820b266a015c389890911b61d5c16282eb160a016490d80b7274e054202cc00100b204ec8c6406581ee03e432e817d021e142c178822d0f5206b400481e10bbe019460b8a07120e2414484840b1152217461488c51b7a236c6ae80e901d62fa43ab829d015a07543f640b981ee05f405c80de825704ac07b80b082db0d940dd80d5023d01963c4800125fe082c54e871100ca4c220b1c9c10ffd03de07787ff0116058c0b680f700024d5410581738e263ebc549416d935600020b1c16301de38fa0b1c68d01de41c2094c507025104ae27d80008253066c2c48141002d049e5108693143104862c585890e9242ea080c7830167122405940f7841a03be14d88ed0001031e2aa868d148d00460088000814b1e2419789b8812b10d404a8100800f1fac2f44001800e029400080b081731a3c08740a5800e00043ff402790b646fc446401b94461a1c50c40138542229a003c0070f9a029412280130dee006c3d780f709bd006e5e580fd05e2007c35080010206071c06f812701c2187c6118a07075a031c28f88890ef64c4c00d8b47148621c4430821d04520e1c5fd812b01de254442688248027029400387cd035a009c97880a5002601de10980e08027029416381ad001209140008103038e07840038077140e0954009851f111a22043bd888910ca216443a88c7179603f400f83ad1bee41ec05c8c1d015a04ac39887ee814b001c0528163025203de5e586f70f9a308c3188b070f5e048465380f7195104a6094800108ba155499b8a4882932c4455d8109223e19841994129800e0294093c6f70e7618dc36581218f9a1fd41ac835e82132c4455d87dd1e0a2022052c007024202940a4816300ee438c3e68001021224945178a39142e28dc28f8bcb23ca0be4344872d0c4e238c9af8a0107561dec4448b45120a21646fb8a43062600cc43a88c7043a09f40564109800e048405287070292058c03b90e30bf600040b68bf30212147c2aa89bf16c6447c483885d1112187432f86551b6e288a084c92d14b6286c52c8a0524ba42941d68d9115de2d8c483924f024e04a4095821b02121d4a090c149000e058c03b800102da048451a867b146d04865f9801f14fe438c22e85550ab2147c0908a19111a22046b183ad10ca241442c85e50bce0c5488f80bf0fdd05b65e5800682c71f3426f84f10369052603b90e3000e1f3400081490e0e18bc6bc82670f120a3c7d381d106e63be20a4c01300022f2c5f9814910b604e428f8555111a291c3108643083228920a4cbf3003e1e24715413994ae1a4c52040138f9a2f2c26f84f1002604e416790c28273329c38641219c42282a07bc2910c961b3c86984b6818f1f3426f87f4814b2f2c00f40779846001a035c4b906e100be2788544800f00bc14d800125d2001a017c06b0002001c0e3829b014a05f407087270c621bf406380fd00ee00bc4838093848a1ef203bc78f0c621bf465487ab0c12097c2c889dd0e9246ba017c85d0dfa339c2ec8fc9005e01dc147402f805e07ac04940c786060f647c7867913b90296003829b00024ba400080c721020292063c6310dfa1b3c2c88ca9153a0e4c67340a58c621bf4329409f8f120d9a04dcb1115762d546da87dd054e3e8203bc631210211b436490f90e9a22dc92a8ff909fe151a036c34b193901ae003800105361bf41479355039204fc4a592e8805704e42c4401580d61ce2003c00106f6001c14d80150e4a000401581c7021e281c63583ff120e241442e8c290d3a07b4503800904aa01dc070806d03d6082407e801f17c101de462831f0e461254009406d8c5e1e241938049265100ae000808b26aa1a643178a2d143244a4483885d1fce2bac0f5820917c6280a00ac0011d6605f2003c007021e05f43d4829b00561a0c0708789153a0bbc984801f048a122400a402b821e0c0c3418a9d01c1) (q (ReplayFast.packedGroup 6 0x1bd420f9369001a340c09b8f8112f100e67428039009d0436343808c80730164086818b08e211bc7e68039041904ee09d8585046900e601c80c38e2e4da400680c280730dbc06b81bb0a7600e43b385950b0a1b4c1fc879f11e60db41cf418b80b2060e106814d839e25bc90e405f85ce18c437a8cf500be00340bd847104564c247e69369026e01cc1d18043085e091a086d0d501d30e7c2ad821d14910346732837480bf18c437a82ae80b3062c07b800f01fa045402c805f0466078408a80df038e1d440868a07030600245598b370299017e00780f701be1f6402f80d101d2281a0c5c0f700ed060e0f08115003202ec31b873b094a0a8a097c75f0c250436179800307fe21ec48287bf1ca61ef446f8a7d12420a840f981f5166103a602c832f02961e240828fe7021a03a42a485c70b9611d403a853c821b0b9c7fc810d1779034607b811501fa000c4328789001e320c6c980e7042a15240688ff91f322f3498c410d8a2a182a074c9b50c2a18440de81b90a2a005c7e6806304ae03a207ccdd10749003e14d800f025a03dc08a823301be069c08680f701be003c0d381c703ce265c0968115046603f407c8ab311f223fc42e8c290ff22e442f08245050a024c17880a117321fba086c905166e083c3d0819b035903e63698195001103164cb811503c20bcc0018c6b07fe30fc432887b09d63a6c46080a10fdd003e007829a814708943a3841504ca0b0a007c0f701be017c07b805901be062c07081e70306087c503812f058e06b407e811505e2043c007859b198e32bc5ce8a6711f21ccc39885270a4a219448288671e3a011c0f784910c91003e08782f1022a078405188f911e623f4433885d185222245888f1d001e031408683c91e11031608a83cb0b5a33a40628b5101f202ec0f5836f01a20844079822504463faa086c10d06ea17840c0400f8b56119c2848649100e07ac0f7844f001d06064018d170e1504363c487bf0f760fe4390880307b6075c1ba930901c612f46dd40a385e204540f0852b0dde3df456e8cef0b2a0dd40868181120e2414433885d1112192418b80a3089220ba0c0cceb055a1eec3de85e1030104be3c486370e7636640978ba108a60f6c0a5819903da0b9c9b184cd04ba3faa10fc0f701fa037c08a800310ca3e8c47c885d15ea253c0f581ed013b02746c9418381be0454229818303d908760018865098219846c9405180fe0452007c52b001e0144068410d8f1207ac0f981ed01a2089411185070b12162c07881412585022631b8789021a19dc1f582b51fd6052c044418385ce060a000c0010acd086e000858c8427000411e420f80020b32105c00105650206000808082d700040b5420380024cba100c0012125077e000898e83b700041f941d580022bc20e6c0011dad0726000871a825b00040964115800204520e2c001147d07060008a14836b00044f141b1800229820d5c001152d06a60008a8c834b000453d41878002176a0c2c00107dd05e6000871c82ef00045424165800227f2097c16500d2052c256812e82cb05940348fcd231a0e8c12f930900c612ac2c2815082cb161c37c821e825f12c41ad412ba3a22862082c7d9112a09047e640f7800a4d6a05cc7d91a061da43b585130171027610a80d0811b0004528400584d60012028c215014e2442008c789011a048a002c29b000209a4008800500a204b410680f302ea122c28387430139015e588840517221ef45aa81870fdd014602c84f100ad01360008a3f129a28ac86882f3075a05e46358c3f16aa04bc90c8a7d08460a84490885305a6013402882771ce209c2047c4050c3101ae0008dae80af12cc107401184d2001402b806b053600443c4820d02ea03cc2ee8507091201fc1128977179a0de4068878101c63edc768406b800a09a4008804f800242a2008c29b00b212cc3ec878909e20cbc0c28fe7024605d430880990a2a01aa002c05704d200140279071146a2a043c4818525420042027c269000a2a0483880591fce291c2b089d9048227340ba8475033e0592002c05702de1a4c04780050f122914516859b0cc5001614d85fb011e1a4c0b78269045a015c02c852b030a28b41838a4b07862acc02788f910ce2174002404f956623cc58887dd078623e442e8a1d11fe1fe447d88c90c4203dc418885302560a7c027849703622b8c35a81050e661cc462b8bb905a600dc729408f8d2605bc134805700b2023c14d878905ce29140c1820d195e0dbc0ba80f30e4213f424481d703be163a047c6930536000417387d902e60cbc0c2808f11e61e844c983ab029610fc0dc8ec3124e005c66e8f0d04ae1c72047c1851496188417889290f1205cc5888ae11576220425087eb02ee23e459b885d1c560fe420589cd14322744674808f0ade24bc1e481f516a1023e31087d905ce2b8c35a8721049633747868fcd011d05de55d8b110dde05da0cdc6d3032b18dc39d841e830b3f9c3c4873b1b324d8c0eb8feb1ff2355c2a441838da60c1c56a873b099a35dc1a0417799da0b9c3ec81730f3e1e842d283ab1252264c1c6837509421fac3c284e30bca052c3dd843f0e42200c0de8df319f2292a0b9c6d3060e1cec6f9416f80021a4c528414d8f1226da002c26f03ea0efc7b38e5501760014324412b90a622741ba829f0352158a07bc7dd1006) (ReplayFast.packedGroup 6 0xbcc00183b910f6241401c8185038e01341ff8c3f0fba31ac08188c111be3fec210805b001602ec0f58157058a24841ba86f505460a5c2d2824b1a1d00e602c802b000e03f408a83b905e6038403281030b4200e2039cd8903d9019601587d900b2001c07e809d022a0ee417980e10a7614e472889b5017611c425b831500e6217c42c885d035a002400588c911f2189c91586b10ade1e9201cc039035a002400580650c4e15d2012c025005902767b382e50b961c5c01c87730ed6348c3a7809d0c1a268c1608043088249ec121817e804b0094035409d9ece053499c817b0ee6348c92a860716ee151a012c0250b2a001c0158059013a44c4479801b157a07ac05c8093017b172c57640b985e621b4588861d0c622204867857721c62df204ec59500b2006c17983b9157a360c0f580bb012602563ec85cb1ece2bb429e871705ca1df43b98d230c0e4212012c06b004a00b608681a8804b00b4012837d012708748c44025a25e001c29d80bb17e6438c18a8d8310b22184588886d1a6e15b42b48b7d0ef6288c4918025142d00b6035802b00b200b404680930aaa06c2049c08d012615840da40938352003403ac68902c900b601587d900b200b41be8003051e24140df86150bba00e445e87ba805b1f6402c853b0a7226d405d8b77002e0b7c016812b0006315c48286d30ed61c8416087bb1266177403a854680e7005c31886f521f100b60168427267231e2013c2252545001e015800700b218bc01384f10f120a3c09184b301321622013c7891f4e00f40914007804e04540398233038e038407e8007005617ec02c84f1012a06b4004800b0c4e2acc02888fb10f624144648a7d0f7a1eec35884070125014659b88c50f3e1ac42ca854a804f009c0289206804f01448c4805100ce02740398051014e15545168a4b0786189c8ac890505e2009a053c687148102760158059000e01cc04ac6f500d218c4278858906b6165425a84e5005212ac0f8825f26121c844ee83a907560fe45fc936903bd01ce003805100560a3c27887d9037e37ac30a85150a2600a47e6814b097d001e015800700e5024e27485e880e703f450381150bf6014e001890510ca0bcc20589910981013608a8003120a21ec1dc82f303c2071c05e880f07fe31ac53e842316aa1cdc0c9400780a2481c3a8802b00a201cc02685fb00a60df40018905000e433a026c1c1009a08b40ef40078006241443282f321c62d54782800680e70144903805100ce00ac02987d909e201440398045051e0df40df82f300060ee430a88650b2a360c05d8999022d01ce015805900e61c5c27281bd0ec901ce173802b0fb23d943a782c1139a0a3a035ca0d0d0e280a029c05100a5019e03381b080a7016437a863125ce33d2028c02b00b212cc29d84f100be01440299339084d017e25984f102410036016800d18f1014e38b81690ec9014625984f118f2048201cc6f5017100ae01c80b10072079c02881150b3603f40f0805900561974320805f12c6079c2ef811500a606bc04a8a0700123f346578a670e4224143df83f912c618bc3c48ba107b6403428b89a100c60adc1d281370266458a029c1e701fa04546e68073140d014601c81e701fa078408a802b0cba01643208051020616a4029805f838e2f7447c88ff10ba1fe404740538072014402c802b0c5e014c0d78a07012a024a029c11503ce040c2d480590c5e014c0048c0111f230a402f80fd022a281c55e81eb0139014602c80390056029c0d79059140d00e63ff806b148a00e434f89f08073016401580c5007204b4028803900d628cc49a81a5141200ac32e80590c82287c9b5800302b621ec038c85d011d01ae3ff806b00b200ac4b180c5007204b43178789174211ec28b80d711321c8465786d300e2460a06bc59b0bbe04b484d805192c618bc5d080510976034643b875c818b016401580c5035e41641bc40c58ffe00ac053c05912c618bc9b485850f122e844bb8507026a005a039c9631f9a18bc9b482e70f122e8403989770976052c00b8877014e06cc0ac87591ef5029e4b1862f26d21e241ed81d703f1017e3c489770a0e017a01cc0390ffd024e3c48ba10946052c15d80830a36017a01cc039035e0164049802a812b10d44788b82812708341bc878925fe053201cc0390ffd017e5d0814b002e05041ad858903ca13440c340538e761bd413c8095170500e602c802b0c5e258c9b4820d02860dbc0dd80d7007a0462015c02b016200ac3ff403784320f12015c03900b203f403781e70056071c01b8a07025a071c08a80510012002c55988f31622024a028c6f519ea05ec238818a806f04540018905018900ae015838101c2079c0f081150a56017c17881ad0012002c3138caf006e241c4828c2911122cdc4628cef0692399402886b30d62014c423844f1d3a20440538336806f32bc31382f10e6a33ac49581810822193402888f911f6217444488c91c9a1acc01b827307920c4a028ccef06920342015c1e7140e0454015800b098100ae31886f519ea00340bd847100a24da42ee85df0b0a00aa01cc039073e156c1bb8689149101ce37a8b8902f64c2201cce85009e016401c812d01d20de40c1839f08e211bc0c580730da61c5c09d85df14ce24146e7407388e211bc984800d1c820b8c031813700e608320c5d3090c62)))) (q (q (ReplayFast.packedGroup 6 0x1e007800700ba2842007c00f000e00ba007c01900620074001830d01ee1904002865d0d32290449482f1080a003a018c003061a03dc002801d0c82197400380370072022c11680190d3224a41788405078a056c46f81cb10ba026c43c808e803300741e18003061a03dc32080050cba001c4a28fab02b60bc400c83c510ba30a4019803101ca028443c80ff00ad00e6001830d01ee00140038082806f00143c48003061a00dc34c8093143100de0028789000e024c513401d8006001c51d86991459003e02080190ab2217461480bf011e039402b8878800b001c0018037022a078407e81c7046605f40708727048a057400c8bf9017614c42ca853b0205000e00f8005013a001407e806500060bc41168053014e19040078007022a01c403a85c1035a00742f285e70072040c2d08f2101562e3c47c862b0c5a104442e80470f0a02fc6b3883b00b2360a01cc005000e003c03280a700a6000c08a80fd00ea17040d6801d0bba01c43c482f1065e01cc052822f0a92052c15180990512025a00ec007000a01c43c4862f02fa045466c80390b2a040c00e832f0a7608bc0a580a501f22a8c7fc40758f12028c1268ff9027e16e414740718f121c843d483db0682075c900848b1fd63fe40a581b9027a03aa001c0a700ca001407e8a07022a000c432862f0f12130458f8d9280a7003c03280a7000a001c02987a900e205f4087807f09e21e24317807526de429c61280e306b501d63c4862f265212241a9814101c6005c0fe822080e3001403a4053814e003c2fd800501fa04540388053140d029e003829a80e313c431880a700c2164438084ab0962052c03840a789e200a410b825a80e708bc0df836f084e01cc170820706120fe40a58ff90f7a2d8c4838215185208fc077810b2056151c8af8485019901d607e807502290226044826503110276003817d012b043c03fc69d03d9003e002800f00ca03f403f820c81071e2404a820301a101fe3c4862f022a03cc0498489217a281a03ac4c1140d01960028007050500160038005005f06ac34c808c803b00bc317801c805f093463c8f670e02025a00ecc790a720c1411181fd22be11c40e44005803e00bc4e5801d006e0014317878900ea1a647f38093217a2862017c01d005e017634c8a02805f00bc00e8007006e01d4002806501161e2417d8fe700fe03040a5880b0d32020c4798b11013a480402e872124aa2ca43dd409da03204fa041c5a1121e31441d58a4b197a028c09f407f898201fc39085dd04a5019603a8037000a1e24003832f084e074404582d706de08949a6402f80ea00dc0028789000e00bc0918489091649540e8808b00bb0dbc16d8280803b001c0328007013a00dc0028075014e447475981bf0f120cbc213822f008a052c0e8805d04ae020c1d2801d028e446c86e40a780ea001c5088037000a1e241b782fb1d6606fc213809303a20c24513409d800e284401b80750bf6014c5268a271d4613c4069407580ea013a04ac789061612ac43b4075803e3a141068037000a1e2403a809385e2000c2058e2a80eb18bc1bc8f7f01e501ce0df836f05a901c61e78237197a03c2035c0a90462005a032ce9313bd01661e481f6806f001c9aa402b8ab629243408a4c801b41042ad90d6800f007c02c80070056003401b828f0be6020c3c4862f036e03d409f85472032012402281d9022e40345978171025e185201bc05904ce1e243178ec3002e49fc8b183db12ee0ac402c862f006e1c242398da4806f0164012c0ed0ed900363c4862f1fce00342f98549031e355c80b862f183202f43b2400d953a1e2413391631d863f9c317934f016a0a8c29d85490c0e2682003c00700560164006811501fa00940e3823300ca18c407081e1022a00dc081851f02b900de0f08115006e05140f685c70b964da2032c0e103c204540d680090016189c55988fb11e6232458893250e5e1ac43ee8cbf12560a9424e856b0e9604942ba4039923e1eea006c06b001a00e402dca49009b1a7c4fa40399b5a003601580391492474c02c800d231100e601280070056043401c828f0072013402d8561125210141e18145078a16543308bf880b71a1c4e8404d9cc2273a01cc059001a029c28f855512520574516400d801a05342e385cb08de030a012c025000e00ac01c8417009a0a3c2f981b90fb203d46f58615034214540b3821a809b17cc0dc87d90dda18547c88f7a80730094015805900720a3c3ec81bf04720b7c5ba9224807300ac3ec80590072027411787d9136a14ec00b814b05be4d4c0bf843a807308bc3ec8105013a26d4728853b02964c2474c83a2804b001c3a88039022a078407e80e1140e0bcc00183b910ca21ec4828025038e31ac1ff88df0e6e108402d826110a6096416940258072281c07e8025000e00ac02c81b90fb20454001886505e603842f9804d051e37ac07a80730c2a14541738597043501362f981b90fb2038404186ed0c2a172c7b38d8905ca01340f64039805a01ac00d803900b21904001887b21c6087449e8a3700e2056a01cc06b004a00ac02c801b0072024c033403983721f640418039035217cc37686150b963d9c1728075009b1c5c9b486310e9d00e61dc82f303721f642f986150b2a2af46c181eb01760252012c007005617ec02c8025022a078407e80e1140e) (q (ReplayFast.packedGroup 6 0xc0c0ee805926b5005e0a8806b094e2622009c7ff000600340008303009500360018001079a0c0c0099375001a022a009c013001a2eba009c003001a000476c880b018e3aca006c00d008a000c0008ed9079a1ffc0df87d9006e45fc07a8238801b000c0008ed906ca0f3443e87fe8003004c000917300260004048800d00260004046400d8006270400b400180020034009801d0aaa0d3c4f5401d869e27b2000c00d00263544009833d001a011400083bb000500060018001001a004c19e8f6b154a136c0ea80970b2600aa006c00d003a0a3a016c62f01050076001800d003a005c317805e802f000414d400d803a00340008013067a000c02680171ece171c1ef804721d5007600e800123121a04759401d801a0004009833d009a0074021800304120cac06d8f6300c20b841ef92210e2a057c01681e31ca20af40b5860f24c101365ad8002801b08340068013067a1ffc001878901b2024c10887811e6e32cc04f401d86a24b82006c20d0006058c006800180020072013c5dd02e90086001878907b6075c79b80cb0042076c837402180421dc43b482e300a605e2010c19d0a2d001e0018e9505ce1db428b8087209e09b440981bb23f2018a000c00300260cf40008d51008a001c04787d9037e0082003c34f02c90006001800700260cf402682e700b600043ec80431236009c12487710ee63fe439d8ec3039a0f0467b4079800601e41ed876d00fa135c836853e80f31d04288876c80b7001c009833d0132016c3ff403d8f1203d401e92551d862f22038c00304463cd202dc04d00b60012003c007003b438c009807122e6024403c801d011b0d2c2ff401d800607744e080d91ed62a943bf8f37054611542a282e3156a17742f986090c0e007498e407986960712038c01306960942025c04b0005001e003808d00e2013c003c003011e1f64009833d000e35440df80450043047407a823905be110c22083ab1d2a0fe414987e6800f023c009833d0132001c7fe835113a5001e001809905ce1f6477e8019000e3ed482782bd00f200840dc86ed02bd026600181bf139a21f404c819f08363a5428a8e390fcd0266001827510f9025e1a789f0805f000c022802f1ed62a944c5818d0b2a161c69c8f7500c6260468188f68127000c38a8f6b09b62a92047c0132242000600187ff00260cf41068213000a3dac06c8aa50422136c74a815f000211547dd85451026413c2c740838cae000a038c0030aaa15840d883f70369006e001840300aa01c2009c01b00ea004a032c03312c6018c2c280648027004c0b781768027004c00d8075800618bc22c814280e704b417440718006100c63689c104021374237804300c63cdc0cb829503fd01b638f800280cb000c7b580dc80bf03cc104804880bb000c8d58f9f0406041a01fc0031db60f84317803f0cad015e06e80028083258c0198063009a0114020404d800618bc201865704120ce48f087168083000c0b680dc80270a6c02083070036013402b805f10f624140938cfd00ba0a3c1bd87ff1f0603ec02c85fb11e6438c436842108462dbc3de80131969017e1838b3700ba1e8202bc00300820134183801b0552049c67e8f8311e62c440578fe700ad017609383b319f9015e1068f0102e90136134804d0ffe000c3ec82e700360d8c02b80031d2a1ffc14787d9037e1454955861a80b31ffc008828e80af21f49048b93008606e482788e4809b09a400182e700360d8c02c805b0086015c99e83230099016e001878900aa0d8c5528f6b029e036426d817504223dd4431858e80b3000c13482e7000a010c02b820d064612cc29d40578006006c02a81910fb2083200bc0031dfa006419783630f123dac29c80430572074c00b82252001014e0018cf90f121cec31b89771742075c1ed8d3f002e033c098404d85460832020c0410535011e059815e808300e400d403b80061cec31b8055007500e600187890e7618dc69683db090d00ce001862f1c6100b60018ec504120d8c4698112803f3d5c001401b805a4d543a8801f00664d6c871801b144628dc1d982f9007229642d0890f0b3e44d4479886d02121abc6974039800629242b089db1382013200dc03321c6007c9ad80390082006c1d9804700a623cc43c890f1f062d244968a5b214a09ec2d382f9120a032483c4047800601041d987510d422e1c34489ed05f2243c0a488f28083000c50b8a2f05f2147c344907913d22e1c51c4039800600cc871935b0072006c020805311e63e0c5a486d30b2a05ec0a98ab08083000c5c38030807300cc9c6401f803e01048c4401f8066438c01c8041008e1a1c0298879003e24141be837b137e28b4520913505f2477a00fd11f125641dc39b8ca5003d014e5888abb223e41dc330806d23d9011e0f480028083000c01c84b31ed6017a01cc03321c6000c01980390d0e28b450c8a4503d20ecc4df85568073288c51b91150c0229ca01bc003037e0d9408e4033a6aa000c9ad8111006336b402d402f80060d9449d401f94fa2d7a00ec6d3060e340c3b74019800608140fd8f670591001e00182e707ee0d8c9098b93170214542e38ae7169e06e44da905313463ed2002c00301b23dac2c2858707b9000e00f8003000e071c07e81e1022a001432e8789048a0f140ad821510ba029c320900d0386023a007c5a903cd) (ReplayFast.packedGroup 5 0x3402d8a070126079c00e80470006001403180070b36177c69a8905166e299c3d189810da60eac39d895f011d001e00280470006007402d8789042200a4022811b01223b0c10a9110800b000400680930006016c0f3801d05ce01c401d805500120014657872100f2001a001c001001a00bc00780030206168400b8009001609145c7401780020064070809b0345004e00687d9003a06fc01b80e701ea31d411c886505be2cdc8de8442801f0034000801901c200bc0158013035a002400586270006040c1228b8f002e003a001c001003200ac0708003034500ae000802f038e281c015800d000200bc0e38a0707fe0ecc00c80e10c621bd404d81ed049e095412c8219010a2d8a017c0010032023403740178002003407084f1002e06b4004800b12560144482402b80020034004800b187900a6000800d008e0074503802f008a046c47c80e7185231d200cc00100ed003608a8001801a00ac02b82690056003402b829b003200ac317802515da0004035870900b2000c00692af0052026c019901900bd0066006828f003200ae030935526b60004001803080271bd43188f0300d2005c00981290a0e0d6c2688052804701f47b14003804a000c4c68717009a016200bc017005600f40348155002d00660068001007a022c02187891fce01f404e8019044618ec0eb8bcd0046090c7fc8f670ec21d8c30840278c6e009c03d838b0111022e006820c80c30034147404b807a012a006c00d000200f404b80a30c5e018404540a3801a4d52050c03d1539025e006829a803f007c04b40038afa000a04fc2a900050276057800281372e1c00140979dde000a049c3f7000502465608002811f0ed4001408d8222000a043c1dd0005020e2c9800281033cdc001407d9dfa000a02ac055000501ae201800280cf02040014063885a000a030d3310005017e7f1800280b73b640014059a116000a029cf5b0005013e65d8002809b036c001404781b2000a01ec303000500ae1ea800280530f5c0014027879a000a012c2090005007e1b48002803b0d940014013800604b4181863100d23c0c20f89dd0a0e1b141ad400d800600041818013003a0114018801f0006004c0008303003a00c43178033001a01cc38b870901aa422c328814d0ffd007e00f89bb000618bc181801d17421e24251813f007a150c06587430562058438b8024803f000c3178e3101b20a8a00ec00306d20824480801e802f00a400b4013802609a200bc003060601a400b40138006000418180130056013c009c01d0026000c000830303ba003467e935b027216840568307004e312a015c1dd00cd007600980030002))) (q (ReplayFast.packedGroup 4 0x2401e801f00ad0026001800d0002001c005806b007e071c01280090c6e281c0078c3d0e4201241a0400f800e01b4005c00305350026002800d000e000436986e700d6037a003c00105320016001800102f9000e0018075001a00040058245000a000c1478007038e040c00485a101be1e24087800f18962e3c390869703da075c113400f80020034005800500060a3c00381c70012037c01a86dd0c6e1cec056824f001e17742f285e701a60004006800b038e001408180090b42000c32e8751140e09541058b49002a23e461482aa801f00040068103172216dc482400b800200340058005020600242d0851f051e007400387d9037e0a3400780bb0a6a226c47c87a507564a3421e887d05be01149328238801f06fc00e811f0422011411c89cd082a0262005c005051e003400080350006001c0b9873b0da6009c50380450c6e00240028103006e004c07a821507d6098c8884009800a0a3c00380110005001e00080b1000b0014001803300460004006800703ce071c0028003006618bc0048aa1120a299c369806b00e5002600180650009001e0018041000b000c0028789013e027431c8100800b000405b8003000a021c7f38080800b00140258001001a00140e38003140e001c4828b37007216fa003c12d00064eec01040058002) (q (ReplayFast.packedGroup 2 0x6c03f401180060024006800f0002001c0058011038e1ea461e80a1140d0046003800b0142000c0048001001a0014007801100161ea45038dc3081624145c78b370b2a33841d58095000e0024001802d00d6019c02e4011801200040d6400f8012003400180010b81002600380090106245a004c0070016) (ReplayFast.packedGroup 1 0x900060004002800f001a1ea40088007020616845c7840b048a281c005804f0129001e004800700060004002800b021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h107 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z4050,Z878,Z878⟩,(R u27 Z1539 27),(R u44 Z2442 44)⟩,⟨⟨(R u71 Z310 71),Z3620,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1079,Z4149,Z1079,Z1079⟩,Z1749,(R u52 Z2652 52)⟩,⟨⟨(R u44 Z534 44),Z3880,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u57 Z1235 57),(R u71 Z2004 71),Z2786⟩,⟨⟨(R u7 Z697 7),Z3971,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R Z2301 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4083,Z925,Z925⟩,(R Z1609 u64 64),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z376 1),Z3735,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),(R Z1875 u5 5),Z2700⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,Z1303,(R u57 Z2072 57),Z2806⟩,⟨⟨Z735,(R Z3991 u100 100),Z735,Z735⟩,(R Z1476 u125 125),Z2335,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z999 u116 116),(R Z4102 u100 100),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1638,Z2541⟩,⟨⟨Z433,Z3792,Z433,Z433⟩,(R u71 Z1156 71),(R u6 Z1912 6),Z2736⟩,⟨⟨Z622,Z3929,Z622,Z622⟩,(R u27 Z1377 27),(R (R Z2169 u108 108) u122 122),Z2838⟩,⟨⟨Z786,Z4009,Z786,Z786⟩,Z1493,Z2362,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4121,Z1041,Z1041⟩,(R Z1687 u105 105),(R u52 Z2601 52)⟩,⟨⟨Z471,Z3833,Z471,Z471⟩,Z1200,Z1952,Z2760⟩,⟨⟨(R u70 Z661 70),Z3953,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R u44 Z2243 44),Z2894⟩,⟨⟨(R u65 Z830 65),Z4029,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,(R u63 Z2390 63),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4055,Z886,Z886⟩,(R u63 Z1544 63),Z2464⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3675,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4154,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1786 107),(R u52 Z2656 52)⟩,⟨⟨Z554,Z3884,Z554,Z554⟩,(R u121 Z1260 121),Z2022,Z2791⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),Z2311,(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z945 u91 91),Z4087,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1616,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z385 1),Z3749,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1127 7),Z1883,Z2706⟩,⟨⟨Z596,(R Z3915 u100 100),Z596,Z596⟩,(R Z1318 u122 122),(R Z2086 u43 43),(R u63 Z2814 63)⟩,⟨⟨Z751,Z3997,Z751,Z751⟩,(R Z1480 u125 125),Z2341,Z3199⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3519,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1003 u116 116),(R Z4107 u100 100),(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1649 1),(R Z2566 u58 58)⟩,⟨⟨Z448,Z3806,Z448,Z448⟩,Z1168,(R u6 Z1925 6),(R Z2747 u125 125)⟩,⟨⟨(R Z631 u69 69),Z3933,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1381 27),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2855⟩,⟨⟨Z792,Z4015,Z792,Z792⟩,Z1499,Z2367,Z3302⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3577,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2636⟩,⟨⟨(R u27 Z477 27),Z3841,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1210,(R u7 Z1973 7),Z2767⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,Z2277,(R Z2906 u116 116)⟩,⟨⟨Z840,Z4035,Z840,Z840⟩,Z1525,(R Z2404 u43 43),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4059,Z896,Z896⟩,(R u63 (R u27 Z1552 27) 63),(R Z2482 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4159,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 (R u44 Z1813 44) 52),(R u52 Z2660 52)⟩,⟨⟨Z564,Z3900,Z564,Z564⟩,Z1283,Z2040,Z2796⟩,⟨⟨(R u71 Z720 71),Z3981,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R (R Z2327 u105 105) u125 125),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3469,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z958 52),Z4093,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1623,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z402 65),Z3762,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),Z1890,(R Z2721 u61 61)⟩,⟨⟨Z607,Z3921,Z607,Z607⟩,(R u27 Z1327 27),Z2124,(R u63 Z2820 63)⟩,⟨⟨Z761,Z4001,Z761,Z761⟩,Z1484,Z2348,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3534,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,(R Z4111 u100 100),Z1022,Z1022⟩,(R u1 Z1659 1),Z2586⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,Z1184,(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3942,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1385 27),(R u44 Z2235 44),Z2859⟩,⟨⟨(R u1 Z804 1),(R Z4020 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2372,Z3306⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3593,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z4140,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,(R Z2643 u116 116)⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1991 71),Z2776⟩,⟨⟨(R u70 Z677 70),Z3963,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1419,Z2283,(R Z2910 u116 116)⟩,⟨⟨Z856,Z4040,Z856,Z856⟩,Z1530,(R u107 Z2413 107),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z907 27),(R Z4078 u100 100),(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1585 u91 91) u127 127),(R Z2486 u108 108)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3706,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4165,Z1110,Z1110⟩,Z1864,(R u52 Z2664 52)⟩,⟨⟨(R Z576 u108 108),Z3904,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1294 u58 58),(R Z2060 u100 100),Z2802⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2331,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z4097,Z979,Z979⟩,Z1634,(R u121 Z2528 121)⟩,⟨⟨(R Z417 u105 105),Z3780,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2727⟩,⟨⟨Z613,Z3925,Z613,Z613⟩,(R (R u27 Z1347 27) u59 59),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2829⟩,⟨⟨Z775,Z4005,Z775,Z775⟩,Z1488,Z2358,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3563,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4117,Z1034,Z1034⟩,(R u65 Z1676 65),(R Z2592 u122 122)⟩,⟨⟨Z463,Z3827,Z463,Z463⟩,Z1193,(R u70 Z1947 70),Z2756⟩,⟨⟨(R u6 Z647 6),Z3946,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u44 Z2239 44),Z2887⟩,⟨⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2380,Z3310⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3614,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z4144,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,(R u52 Z2648 52)⟩,⟨⟨(R Z521 u91 91),Z3876,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1999 71),Z2782⟩,⟨⟨(R u7 Z688 7),Z3967,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1423 u91 91),Z2294,(R u57 Z2928 57)⟩,⟨⟨Z872,Z4044,Z872,Z872⟩,Z1534,(R Z2432 u127 127),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,(R Z4051 u100 100),Z880,Z880⟩,(R u27 Z1540 27),(R u44 Z2448 44)⟩,⟨⟨(R u71 Z311 71),Z3625,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4150,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,(R u52 Z2653 52)⟩,⟨⟨(R u44 Z537 44),Z3881,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u121 Z1249 121),Z2005,Z2787⟩,⟨⟨(R u7 Z700 7),Z3972,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1436,(R Z2302 u61 61),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4084,Z928,Z928⟩,(R Z1610 u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z377 1),Z3737,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),Z1879,Z2701⟩,⟨⟨Z583,Z3911,Z583,Z583⟩,Z1307,(R u57 Z2074 57),Z2807⟩,⟨⟨Z739,(R Z3992 u100 100),Z739,Z739⟩,(R Z1477 u125 125),Z2336,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3501,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1000 u116 116),(R Z4104 u100 100),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1639,(R u52 Z2545 52)⟩,⟨⟨Z437,Z3801,Z437,Z437⟩,Z1158,(R u6 Z1915 6),Z2739⟩,⟨⟨Z625,Z3930,Z625,Z625⟩,(R u27 Z1378 27),(R u107 Z2214 107),Z2839⟩,⟨⟨Z787,Z4010,Z787,Z787⟩,Z1494,Z2363,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3572,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4132,Z1043,Z1043⟩,Z1693,Z2607⟩,⟨⟨Z472,Z3835,Z472,Z472⟩,Z1202,Z1958,Z2761⟩,⟨⟨(R u70 Z664 70),Z3954,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,(R u44 (R Z2245 u43 43) 44),Z2895⟩,⟨⟨(R u65 Z832 65),Z4030,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1520,(R u63 Z2392 63),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4056,Z889,Z889⟩,(R u63 (R u27 Z1547 27) 63),Z2470⟩,⟨⟨Z315,Z3677,Z315,Z315⟩,⟨(R u70 Z1095 70),Z4155,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u107 Z1789 107),(R u52 Z2657 52)⟩,⟨⟨Z555,Z3885,Z555,Z555⟩,(R u121 Z1261 121),Z2028,Z2792⟩,⟨⟨Z709,Z3976,Z709,Z709⟩,(R Z1452 u61 61),(R (R Z2323 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u91 91),Z4088,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1618,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),Z1884,Z2707⟩,⟨⟨Z599,(R Z3916 u100 100),Z599,Z599⟩,(R Z1319 u122 122),Z2117,(R u63 Z2815 63)⟩,⟨⟨Z755,Z3998,Z755,Z755⟩,Z1481,Z2343,Z3200⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3521,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,(R Z4108 u100 100),Z1004,Z1004⟩,(R u1 Z1650 1),Z2573⟩,⟨⟨Z450,Z3809,Z450,Z450⟩,Z1172,Z1926,(R Z2748 u125 125)⟩,⟨⟨(R Z632 u69 69),Z3934,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1382 27),(R (R u107 (R Z2220 u105 105) 107) u108 108),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z795 1),Z4016,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2368,Z3303⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3579,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1053 u69 69),Z4136,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2639⟩,⟨⟨(R u27 Z480 27),Z3854,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1212,(R u7 Z1978 7),Z2768⟩,⟨⟨(R u70 Z673 70),Z3958,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,Z2278,(R Z2907 u116 116)⟩,⟨⟨Z845,(R Z4036 u100 100),Z845,Z845⟩,Z1526,(R u107 Z2409 107),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4060,Z897,Z897⟩,(R u63 (R u27 Z1553 27) 63),(R Z2483 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3697,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4160,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u52 (R u44 Z1816 44) 52),(R u52 Z2661 52)⟩,⟨⟨Z565,Z3901,Z565,Z565⟩,(R Z1291 u58 58),Z2045,Z2797⟩,⟨⟨(R u71 Z721 71),Z3982,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,(R (R Z2328 u105 105) u125 125),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z960 52),Z4094,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1624,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1892,(R Z2722 u61 61)⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,(R (R u27 Z1344 27) u59 59),(R u44 Z2130 44),(R u63 Z2821 63)⟩,⟨⟨Z768,Z4002,Z768,Z768⟩,Z1485,Z2351,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3545,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4114,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z457,Z3824,Z457,Z457⟩,Z1186,(R u70 Z1941 70),Z2753⟩,⟨⟨(R u6 Z641 6),Z3943,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,(R u44 Z2236 44),(R u52 Z2860 52)⟩,⟨⟨(R u1 Z806 1),Z4021,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,Z2374,Z3307⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3595,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4141,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1741 u100 100),(R Z2644 u116 116)⟩,⟨⟨(R u107 Z504 107),Z3873,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1223 57),(R u71 Z1993 71),Z2779⟩,⟨⟨(R u70 Z679 70),Z3964,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,Z2285,(R Z2911 u116 116)⟩,⟨⟨Z860,Z4041,Z860,Z860⟩,Z1531,(R u107 Z2415 107),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z913 27),Z4079,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1586 u91 91) u127 127),(R Z2487 u108 108)⟩,⟨⟨Z368,Z3710,Z368,Z368⟩,(R u7 Z1113 7),Z1866,(R u52 Z2665 52)⟩,⟨⟨(R Z577 u108 108),Z3905,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1295 u58 58),(R Z2062 u100 100),Z2803⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2332,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z4098,Z980,Z980⟩,Z1635,(R u121 Z2529 121)⟩,⟨⟨Z421,Z3786,Z421,Z421⟩,(R u71 Z1152 71),(R Z1902 u69 69),Z2729⟩,⟨⟨Z616,Z3926,Z616,Z616⟩,(R (R u27 Z1348 27) u59 59),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2833⟩,⟨⟨Z777,Z4006,Z777,Z777⟩,Z1490,Z2359,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3564,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,(R u65 Z1679 65),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z466,Z3829,Z466,Z466⟩,Z1194,(R u70 Z1949 70),Z2757⟩,⟨⟨(R u6 Z648 6),Z3947,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u44 Z2240 44),Z2888⟩,⟨⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2381,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3615,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4145,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1745 u100 100),(R u52 Z2649 52)⟩,⟨⟨Z527,Z3877,Z527,Z527⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2000 71),Z2783⟩,⟨⟨(R u7 Z691 7),Z3968,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1424 u91 91),(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z873,Z4045,Z873,Z873⟩,(R u27 Z1535 27),Z2435,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z4052,Z882,Z882⟩,(R u63 (R u27 Z1541 27) 63),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4151,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1783 107),(R u52 Z2654 52)⟩,⟨⟨(R u44 Z540 44),Z3882,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u121 Z1251 121),Z2011,Z2788⟩,⟨⟨(R u7 Z701 7),Z3973,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1445,Z2304,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z931,Z4085,Z931,Z931⟩,(R Z1612 u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z379 1),Z3739,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1880,Z2703⟩,⟨⟨Z584,Z3913,Z584,Z584⟩,Z1312,(R u57 Z2081 57),(R u63 Z2808 63)⟩,⟨⟨Z745,Z3993,Z745,Z745⟩,(R Z1478 u125 125),Z2337,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3505,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1001 u116 116),(R Z4105 u100 100),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1640,Z2548⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,Z1163,(R u6 Z1921 6),Z2742⟩,⟨⟨(R Z627 u69 69),Z3931,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1379 27),(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2844⟩,⟨⟨Z789,Z4011,Z789,Z789⟩,Z1496,Z2365,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3574,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,Z1696,(R Z2620 u59 59)⟩,⟨⟨Z473,Z3837,Z473,Z473⟩,Z1204,(R u7 Z1962 7),Z2762⟩,⟨⟨(R u70 Z667 70),(R Z3955 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,(R u44 (R Z2248 u43 43) 44),Z2899⟩,⟨⟨(R u65 Z835 65),Z4032,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1522,(R u63 Z2396 63),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4057,Z892,Z892⟩,(R u63 Z1549 63),Z2476⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3686,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1795 u100 100),(R u52 Z2658 52)⟩,⟨⟨Z556,Z3886,Z556,Z556⟩,(R Z1263 u91 91),Z2034,Z2793⟩,⟨⟨(R u71 Z714 71),Z3979,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),(R Z2324 u105 105),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,(R Z4090 u100 100),Z951,Z951⟩,Z1619,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1886,Z2710⟩,⟨⟨(R Z601 u5 5),Z3917,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u44 Z2118 44),(R u63 Z2817 63)⟩,⟨⟨Z758,Z3999,Z758,Z758⟩,Z1482,Z2345,Z3204⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,(R Z4109 u100 100),Z1013,Z1013⟩,(R u1 Z1655 1),Z2574⟩,⟨⟨Z451,Z3816,Z451,Z451⟩,Z1178,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z633,Z3935,Z633,Z633⟩,(R u27 Z1383 27),(R u107 (R Z2222 u105 105) 107),(R Z2857 u127 127)⟩,⟨⟨(R u1 Z798 1),Z4018,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,Z2369,Z3304⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3589,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1056 u69 69),Z4137,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1725,(R Z2641 u116 116)⟩,⟨⟨(R u27 Z486 27),Z3861,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1213,Z1979,Z2770⟩,⟨⟨(R u70 Z674 70),Z3961,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,Z2280,(R Z2908 u116 116)⟩,⟨⟨Z847,Z4037,Z847,Z847⟩,Z1528,Z2410,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4061,Z898,Z898⟩,Z1562,(R Z2484 u108 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3701,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4162,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R u52 Z2662 52)⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,(R Z1292 u58 58),Z2051,Z2800⟩,⟨⟨(R u71 Z723 71),Z3983,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2329,(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z964 52),Z4095,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1626,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z408 65),Z3775,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),Z1895,(R Z2725 u61 61)⟩,⟨⟨Z610,Z3923,Z610,Z610⟩,(R (R u27 Z1345 27) u59 59),(R Z2142 u58 58),(R u63 Z2823 63)⟩,⟨⟨Z771,Z4003,Z771,Z771⟩,Z1486,Z2356,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3546,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4115,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,Z1189,(R u70 Z1944 70),Z2754⟩,⟨⟨(R u6 Z642 6),Z3944,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,(R u44 Z2237 44),(R u52 Z2871 52)⟩,⟨⟨(R u1 Z808 1),Z4023,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2377,Z3308⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3596,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4142,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1742 u100 100),(R Z2645 u116 116)⟩,⟨⟨(R u107 Z507 107),Z3874,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1225 57),(R u71 Z1994 71),Z2780⟩,⟨⟨Z682,Z3965,Z682,Z682⟩,Z1421,Z2287,(R u57 Z2926 57)⟩,⟨⟨Z863,Z4042,Z863,Z863⟩,Z1532,(R u107 Z2419 107),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z916 27),Z4081,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1587,Z2488⟩,⟨⟨(R u1 Z370 1),Z3725,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1869,(R u52 Z2666 52)⟩,⟨⟨(R Z578 u108 108),Z3906,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1297,(R Z2063 u100 100),Z2804⟩,⟨⟨(R u71 Z730 71),Z3989,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2333,Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z4099,Z989,Z989⟩,Z1636,(R u121 Z2531 121)⟩,⟨⟨Z424,Z3787,Z424,Z424⟩,(R u71 Z1153 71),Z1905,Z2730⟩,⟨⟨Z618,Z3927,Z618,Z618⟩,Z1375,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2835⟩,⟨⟨Z781,Z4007,Z781,Z781⟩,Z1491,Z2360,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4119,Z1037,Z1037⟩,(R u65 Z1682 65),Z2594⟩,⟨⟨Z468,Z3830,Z468,Z468⟩,Z1196,(R u70 Z1950 70),Z2758⟩,⟨⟨(R u6 Z650 6),Z3948,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u44 Z2241 44),Z2889⟩,⟨⟨(R u65 Z826 65),Z4027,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2382,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3616,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,(R u52 Z2650 52)⟩,⟨⟨Z528,Z3878,Z528,Z528⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2002 71),Z2784⟩,⟨⟨(R u7 Z694 7),Z3969,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1425 u91 91),(R Z2299 u61 61),(R u121 Z2936 121)⟩,⟨⟨Z875,Z4046,Z875,Z875⟩,Z1537,(R u44 Z2436 44),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z4054,Z884,Z884⟩,(R u63 Z1543 63),Z2463⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4153,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,(R u52 Z2655 52)⟩,⟨⟨(R u44 Z543 44),Z3883,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u121 Z1252 121),Z2016,Z2790⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),Z2306,(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4086,Z937,Z937⟩,(R Z1613 u64 64),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z383 1),Z3746,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),Z1881,Z2704⟩,⟨⟨Z590,Z3914,Z590,Z590⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u63 Z2811 63)⟩,⟨⟨Z749,Z3994,Z749,Z749⟩,(R Z1479 u125 125),Z2339,Z3198⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1002 u116 116),(R Z4106 u100 100),(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1647 1),(R u52 Z2554 52)⟩,⟨⟨Z443,Z3805,Z443,Z443⟩,Z1164,(R u6 Z1924 6),Z2745⟩,⟨⟨(R Z628 u69 69),Z3932,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1380 27),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2845⟩,⟨⟨Z790,Z4012,Z790,Z790⟩,Z1497,Z2366,Z3301⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3575,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4134,Z1048,Z1048⟩,Z1705,Z2632⟩,⟨⟨Z474,Z3839,Z474,Z474⟩,Z1207,(R u7 Z1967 7),Z2764⟩,⟨⟨(R u70 Z668 70),(R Z3956 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1414,Z2276,Z2900⟩,⟨⟨(R u65 Z837 65),Z4034,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1523,(R u63 Z2398 63),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4058,Z894,Z894⟩,(R u63 Z1550 63),Z2477⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3690,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4158,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u52 (R u44 Z1807 44) 52),(R u52 Z2659 52)⟩,⟨⟨Z559,Z3897,Z559,Z559⟩,Z1269,Z2039,Z2794⟩,⟨⟨(R u71 Z717 71),Z3980,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),(R (R Z2325 u105 105) u125 125),Z3085⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3467,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4091,Z952,Z952⟩,Z1620,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z399 65),Z3758,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),Z1889,Z2713⟩,⟨⟨(R Z602 u5 5),Z3918,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u44 Z2121 44),Z2818⟩,⟨⟨Z760,Z4000,Z760,Z760⟩,Z1483,Z2346,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,(R Z4110 u100 100),Z1019,Z1019⟩,(R u1 Z1658 1),Z2577⟩,⟨⟨Z453,Z3817,Z453,Z453⟩,Z1181,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3936,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1384 27),(R u44 Z2234 44),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z802 1),Z4019,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,Z2371,Z3305⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3591,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,Z1727,(R Z2642 u116 116)⟩,⟨⟨(R Z496 u43 43),Z3866,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1216,(R u71 Z1988 71),Z2771⟩,⟨⟨(R u70 Z676 70),Z3962,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,Z2281,Z2909⟩,⟨⟨Z854,Z4039,Z854,Z854⟩,Z1529,Z2412,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z900 27),Z4077,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1563,Z2485⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3703,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4163,Z1105,Z1105⟩,Z1860,(R u52 Z2663 52)⟩,⟨⟨(R Z575 u108 108),Z3903,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1293 u58 58),(R Z2059 u100 100),Z2801⟩,⟨⟨(R u71 Z726 71),Z3984,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2330,(R (R (R Z3102 u108 108) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z4096,Z978,Z978⟩,Z1629,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z411 65),Z3778,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z612,Z3924,Z612,Z612⟩,(R (R u27 Z1346 27) u59 59),Z2161,(R u63 Z2824 63)⟩,⟨⟨Z772,Z4004,Z772,Z772⟩,Z1487,Z2357,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3550,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,(R u65 Z1673 65),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,Z1191,(R u70 Z1946 70),Z2755⟩,⟨⟨(R u6 Z644 6),Z3945,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,(R u44 Z2238 44),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z811 1),Z4024,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,Z2379,Z3309⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4143,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1743 u100 100),Z2646⟩,⟨⟨(R u107 Z513 107),Z3875,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1226 57),(R u71 Z1997 71),Z2781⟩,⟨⟨Z686,Z3966,Z686,Z686⟩,(R Z1422 u91 91),Z2289,(R u57 Z2927 57)⟩,⟨⟨Z868,Z4043,Z868,Z868⟩,Z1533,(R u107 Z2421 107),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4082,Z921,Z921⟩,Z1601,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z373 1),Z3727,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R Z1874 u5 5),(R u52 Z2667 52)⟩,⟨⟨(R Z579 u108 108),Z3907,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1298,(R u57 Z2070 57),Z2805⟩,⟨⟨(R u71 Z732 71),Z3990,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2334,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4100,Z998,Z998⟩,Z1637,(R u121 Z2532 121)⟩,⟨⟨Z431,Z3789,Z431,Z431⟩,(R u71 Z1155 71),(R u6 Z1909 6),Z2733⟩,⟨⟨Z619,Z3928,Z619,Z619⟩,(R u27 Z1376 27),(R (R Z2168 u105 105) u122 122),Z2836⟩,⟨⟨Z784,Z4008,Z784,Z784⟩,Z1492,Z2361,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4120,Z1039,Z1039⟩,(R u65 Z1685 65),(R u52 Z2598 52)⟩,⟨⟨Z469,Z3832,Z469,Z469⟩,Z1198,(R u70 Z1951 70),Z2759⟩,⟨⟨(R u6 Z651 6),Z3951,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u44 Z2242 44),Z2893⟩,⟨⟨(R u65 Z828 65),Z4028,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1518,(R u63 Z2385 63),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3619,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1747,(R u52 Z2651 52)⟩,⟨⟨(R u44 Z531 44),Z3879,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u57 Z1234 57),(R u71 Z2003 71),Z2785⟩,⟨⟨(R u7 Z695 7),Z3970,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u91 91),(R Z2300 u61 61),(R u121 Z2938 121)⟩,⟨⟨Z876,Z4049,Z876,Z876⟩,(R u63 Z1538 63),Z2439,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
