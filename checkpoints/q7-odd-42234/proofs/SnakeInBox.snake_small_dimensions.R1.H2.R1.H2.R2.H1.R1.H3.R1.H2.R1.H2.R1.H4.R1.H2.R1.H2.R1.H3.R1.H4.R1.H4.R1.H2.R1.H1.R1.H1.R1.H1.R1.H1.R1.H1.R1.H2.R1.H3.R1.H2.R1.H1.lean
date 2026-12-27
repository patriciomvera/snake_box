import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550679928886) (lf 286739) (lf 286739)) (lf 7315234853) (lf 128107132035271) (lf 15906463915)) (node (lf 810733705035423890) (lf 103916265447589) (lf 14966972615) (lf 141303419347177)) (node (lf 10805813403) (lf 104466155389082) (lf 122610379350219) (lf 17249067261)) (node (lf 1026915284316102818) (lf 1153025970829459616) (lf 129757943210148) (lf 3178833))) (node (node (node (lf 13423149193) (lf 126457259802696) (lf 13423149193) (lf 13423149193)) (lf 7449468971) (lf 1486237360290627659) (lf 13429788193594314162220)) (node (lf 86871620378770) (lf 101717107859607) (lf 6107603027) (lf 679987)) (node (lf 4228112407) (lf 103916399665309) (lf 68725718556701) (lf 3178761)) (node (lf 127005338443943) (lf 46734412161093) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 7315529805) (lf 139104127590573)) (node (lf 119309428007061) (lf 66524279021593) (lf 50583239688212) (lf 141303956185273)) (node (lf 10805829785) (lf 69823216705583) (lf 6376087583) (lf 3227925)) (node (lf 128104447402149) (lf 954875284611965122) (lf 66527500738601) (lf 100066832859176))) (node (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 5436465223) (lf 132507192058031)) (node (lf 120409073885339) (lf 16711622809) (lf 51682550005782) (lf 69826438225983)) (node (lf 55528357437477) (lf 140200551866527) (lf 6913024035) (lf 3309867)) (node (lf 1342097980676988962) (lf 113263121064130) (lf 132506789388489) (lf 1474612)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 128107668906181) (lf 130857723052202)) (node (lf 30238247673875) (lf 101167217803412) (lf 1712209) (lf 132507057660081)) (node (lf 10805813397) (lf 68723570860085) (lf 122060556427466) (lf 17249050865)) (node (lf 30239321546787) (lf 5570601027) (lf 1892455) (lf 3342685))) (node (node (node (lf 1417373) (lf 139651399532616) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 120410282221763) (lf 16175177901)) (node (lf 1253401) (lf 12282290327) (lf 680003) (lf 2039991)) (node (lf 10805829783) (lf 12685058221) (lf 121510733455517) (lf 3244301)) (node (lf 1035927981531660455) (lf 11953868503918762827842) (lf 57731273498697) (lf 98966247473176))) (node (node (node (lf 1812127763) (lf 1966192) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 14027432139) (lf 62129856897103)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 121510330671253) (lf 8389492828)) (node (lf 2885984291) (lf 11732412989545260630046) (lf 8523603999) (lf 3195163)) (node (lf 128104447402121) (lf 1026937276964864197) (lf 62129453998121) (lf 119858042454056))) (node (node (node (lf 10182836931263069331474) (lf 138555109113976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3691405331) (lf 6375989323) (lf 16040911023)) (node (lf 120409073868947) (lf 34638710399003) (lf 136903761928345) (lf 69826371108926)) (node (lf 10773348923201055662114) (lf 12819341473) (lf 59930162520101) (lf 3227961)) (node (lf 11611234467) (lf 1646665) (lf 128108474212521) (lf 136351522422836)))) (node (node (node (node (lf 1122313) (lf 131953878499386) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 8560262142083443769540) (lf 68727060930661)) (node (lf 3691192343) (lf 34638307680279) (lf 114912858317001) (lf 9445818464107210014928)) (node (lf 14832345237) (lf 68723570810909) (lf 122060489179290) (lf 3187075)) (node (lf 56628540137507) (lf 13356277955) (lf 495453140528414758) (lf 3342687))) (node (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (lf 12819226795) (lf 13893198019) (lf 16980484301)) (node (lf 252219172996677640) (lf 31339772813337) (lf 1744981) (lf 139654621610166)) (node (lf 12819095707) (lf 16980091037) (lf 139103053717661) (lf 3162383)) (node (lf 26940786647049) (lf 125907571876035) (lf 62129454243881) (lf 119856968712216))) (node (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 16174686383) (lf 14027432133) (lf 69826438291535)) (node (lf 50031738707987) (lf 12416622761) (lf 120960574849172) (lf 141304224522429)) (node (lf 11208532131) (lf 12819325087) (lf 139652943790286) (lf 3178789)) (node (lf 128104984289417) (lf 6912811079) (lf 128108608659657) (lf 131952670539816))) (node (node (lf 117108257235091) (lf 33538661834789) (lf 7449862223) (lf 1974385)) (node (lf 1946378261) (lf 279255615845777434) (lf 136354006106264) (lf 17249067199)) (node (lf 99517413499043) (lf 17248542897) (lf 486445941139456036) (lf 3309887)) (node (lf 12550758563) (lf 468418346611163204) (lf 136904835670185) (lf 109963377180726)))) (node (node (node (node (lf 145140367032329) (lf 116561655005256) (lf 145140367032329) (lf 145140367032329)) (lf 8707709976289488486564) (lf 8560262142083443769480) (lf 68727060930605)) (node (lf 87421443301523) (lf 279253966913945622) (lf 131955422773452) (lf 9445818464106941382832)) (node (lf 6375612447) (lf 12685107373) (lf 51133398294557) (lf 3260675)) (node (lf 96218610196643) (lf 1613893) (lf 16040911047) (lf 3342701))) (node (node (node (lf 1695903) (lf 139652204838996) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 1679437) (lf 132507057823917)) (node (lf 119307280507017) (lf 66524279136281) (lf 51132995510293) (lf 17249018041)) (node (lf 14966841503) (lf 1564735) (lf 1135028616360984732) (lf 3293455)) (node (lf 3837174995301750308872) (lf 117111747322053) (lf 66528037642341) (lf 131951596797976))) (node (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 16174686377) (lf 15906480325) (lf 17114734831)) (node (lf 102815008792731) (lf 136901614280873) (lf 6308905030) (lf 140754468700348)) (node (lf 1351717) (lf 17114325167) (lf 6913040483) (lf 3309863)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 132506789404841) (lf 100067638165556))) (node (node (lf 99516339658901) (lf 270246767524986900) (lf 16040730831) (lf 508966138500743216)) (node (lf 6241394717) (lf 104466222637226) (lf 423388948615282762) (lf 17114587327)) (node (lf 125905692598437) (lf 17248526513) (lf 130307766132901) (lf 3227975)) (node (lf 4094009387) (lf 114912455614661) (lf 9150666052579047833768) (lf 125356540198966))))) (node (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (lf 7315365933) (lf 128107668906183) (lf 16040681643)) (node (lf 954848893111279762) (lf 103915996881045) (lf 16040714439) (lf 132507057856689)) (node (lf 10537361557) (lf 1548349) (lf 122610379350171) (lf 17249067249)) (node (lf 1026919682362613922) (lf 1153025970829394080) (lf 127558718357668) (lf 3293521))) (node (node (node (lf 368669) (lf 131954818023496) (lf 368669) (lf 368669)) (lf 4228243495) (lf 113813212455107) (lf 16175177957)) (node (lf 100065759912082) (lf 12416639127) (lf 5704933443) (lf 6577340466)) (node (lf 6375596055) (lf 139100906021045) (lf 12839352759550854397980) (lf 3227913)) (node (lf 127005875314855) (lf 55530505183301) (lf 1908841) (lf 3187075))) (node (node (node (lf 1812111379) (lf 138553095848026) (lf 1812111379) (lf 1812111379)) (lf 1369121227842879528) (lf 6241755205) (lf 9298240007367613317292)) (node (lf 6789122479188201341064) (lf 11511308765289750265880) (lf 121510599237829) (lf 1153058409375531192)) (node (lf 10805813401) (lf 69823216705567) (lf 69825364451407) (lf 3277077)) (node (lf 128104984289447) (lf 1026932878649893058) (lf 57731139051561) (lf 102265856147496))) (node (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 6376005711) (lf 140203907735727)) (node (lf 102815008776339) (lf 136901614182553) (lf 136903762026697) (lf 8523726942)) (node (lf 55528894308389) (lf 9371806279240076607646) (lf 1876069) (lf 3211569)) (node (lf 102816082665643) (lf 126457260597442) (lf 132506789388457) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 1523770) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 119310502109321) (lf 15839346858)) (node (lf 1677910035) (lf 103366241058964) (lf 62127843418185) (lf 141303419314385)) (node (lf 12684894365) (lf 68723570860077) (lf 122060556427418) (lf 17249018097)) (node (lf 56627600613411) (lf 6644342851) (lf 61029808365639) (lf 3162463))) (node (node (node (lf 1679517) (lf 119860995244116) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 13758980291) (lf 16980484325)) (node (lf 31337759301653) (lf 855785096552431766) (lf 679955) (lf 2089191)) (node (lf 12819112095) (lf 12685058205) (lf 139103053766861) (lf 3260685)) (node (lf 1035927981531652258) (lf 11953940561512800755778) (lf 57731273498665) (lf 100065759117336))) (node (node (node (lf 3422740499) (lf 2031736) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 13758980293) (lf 62129856897071)) (node (lf 7969822190145161560200) (lf 12416639145) (lf 120960776315076) (lf 8389492796)) (node (lf 6644080675) (lf 11732696719070832476190) (lf 12913288357382577569822) (lf 3244315)) (node (lf 101716705222821) (lf 1630279) (lf 66527500509225) (lf 1376296))) (node (node (node (lf 10182981046451145187346) (lf 139654620758136) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959840803) (lf 7449731147) (lf 17114718415)) (node (lf 837756402579759250) (lf 279256166205636650) (lf 136354006204616) (lf 69826371108926)) (node (lf 95119098552483) (lf 12819308721) (lf 55531981545509) (lf 3178813)) (node (lf 12550774955) (lf 44535120453701) (lf 136905372803273) (lf 138550545711156)))) (node (node (node (node (lf 40134926082057) (lf 136351925076026) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 7969930299079227113608) (lf 62129722662989)) (node (lf 3691175955) (lf 30239992635415) (lf 132505178595529) (lf 9445818464107210014896)) (node (lf 14832607389) (lf 11658617006051033448476) (lf 1810525) (lf 3195139)) (node (lf 56628540203047) (lf 13624713411) (lf 468430992672604198) (lf 3178861))) (node (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (lf 16040452267) (lf 14698537163) (lf 16980484269)) (node (lf 88520954929301) (lf 66524279136309) (lf 51132995625029) (lf 2039929)) (node (lf 14966579355) (lf 139100905971885) (lf 1135028616763703500) (lf 3211535)) (node (lf 3837174995301750325284) (lf 117111747289283) (lf 66527500755017) (lf 1245208))) (node (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 14832771277) (lf 69826438291503)) (node (lf 10404224882845128286226) (lf 12416622745) (lf 6376022087) (lf 139104127525053)) (node (lf 11476967587) (lf 17114325179) (lf 122610177917086) (lf 3227941)) (node (lf 6789194545579406164104) (lf 6912794691) (lf 128108608659625) (lf 136350717116456))) (node (node (lf 99516339626131) (lf 33538661834773) (lf 14027448523) (lf 508967238281003088)) (node (lf 4093878299) (lf 105016045559979) (lf 1794139) (lf 141304358756543)) (node (lf 125905692565667) (lf 17248542881) (lf 468429893160960036) (lf 3350935)) (node (lf 837765199746654370) (lf 468414498119122952) (lf 9150666052579048063176) (lf 116560447045686)))) (node (node (node (node (lf 110512261243017) (lf 119860189937736) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 8560262142083443753096) (lf 68726792429645)) (node (lf 100615582834835) (lf 252231819058266134) (lf 131955422773448) (lf 9445818463007429755056)) (node (lf 2080595991) (lf 12685107357) (lf 68725718605901) (lf 3293443)) (node (lf 100616656707747) (lf 46734143692867) (lf 16040911015) (lf 3162479))) (node (node (node (lf 1695919) (lf 1785946) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 7315497035) (lf 139104396091597)) (node (lf 119309428007063) (lf 31339638497305) (lf 50583239802948) (lf 16712016089)) (node (lf 8191210140627843104918) (lf 34638576148527) (lf 1826911) (lf 3326223)) (node (lf 97318121824421) (lf 125907840344261) (lf 62129454227529) (lf 138548666662936))) (node (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328744) (lf 15906611405) (lf 16175194319)) (node (lf 120407194837147) (lf 136901614280857) (lf 6308904982) (lf 139104060407996)) (node (lf 29139809902627) (lf 17114325151) (lf 6778806339) (lf 3162411)) (node (lf 8560118009301034123400) (lf 127007083520195) (lf 136904835915977) (lf 102266661453876))) (node (node (lf 117108525703317) (lf 252230719546621972) (lf 13893198023) (lf 141303419363561)) (node (lf 4093878293) (lf 104466222637210) (lf 423388948615282714) (lf 140203773386943)) (node (lf 125906229469349) (lf 17248526497) (lf 128108474179749) (lf 3342663)) (node (lf 7315234859) (lf 119310502125765) (lf 9150666052578913616040) (lf 126456051843126))))) (node (node (node (node (node (lf 548899) (lf 109963645616186) (lf 548899) (lf 548899)) (lf 11879686315) (lf 119311039013061) (lf 15973843146)) (node (lf 954862087519248530) (lf 103366442524836) (lf 16040845519) (lf 141303419347153)) (node (lf 12684861595) (lf 33539064504365) (lf 121510733373595) (lf 141304224751857)) (node (lf 1026919682631049378) (lf 1153025970560958624) (lf 129757741613220) (lf 3342673))) (node (node (node (lf 630829) (lf 136352864600136) (lf 630829) (lf 630829)) (lf 7449468967) (lf 120410416455883) (lf 16980517101)) (node (lf 100066162573463) (lf 105015642742935) (lf 5704933395) (lf 2089209)) (node (lf 6375858207) (lf 139100906021037) (lf 121510733455565) (lf 3178765)) (node (lf 819750800968704162) (lf 55531042054213) (lf 62129454243941) (lf 3219847))) (node (node (node (lf 3422724115) (lf 1867876) (lf 3422724115) (lf 3422724115)) (lf 1369155862660481064) (lf 7315497029) (lf 1957999)) (node (lf 7969714099905612644488) (lf 12416639157) (lf 121510599237781) (lf 2072701)) (node (lf 88521290514584) (lf 69823216672815) (lf 69825364451359) (lf 3277079)) (node (lf 101716168335497) (lf 1026937276696404162) (lf 66528037642313) (lf 109962437656616))) (node (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 7449747535) (lf 17114718439)) (node (lf 120407194820755) (lf 9150418326558640242840) (lf 119311307448473) (lf 8523726910)) (node (lf 55528894341157) (lf 12819341497) (lf 57731139264549) (lf 3309873)) (node (lf 11745468587) (lf 126457663258823) (lf 136904835899593) (lf 126455917625396)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 128106595131529) (lf 15973564586)) (node (lf 30238650343447) (lf 846777897163456660) (lf 1513254010252525640) (lf 141303419314353)) (node (lf 14832378013) (lf 68723570860061) (lf 999920078253801626) (lf 1157564759124410608)) (node (lf 56628003282983) (lf 6644359235) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 1679533) (lf 1736788) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 14698520779) (lf 15906676941)) (node (lf 252219172996694036) (lf 1515577) (lf 6107586627) (lf 2089143)) (node (lf 14966595743) (lf 16980091061) (lf 139103053766813) (lf 3293453)) (node (lf 1384489) (lf 112713432342723) (lf 66528037642343) (lf 102264782405656))) (node (node (node (lf 5570224147) (lf 2064508) (lf 5570224147) (lf 5570224147)) (lf 11879702697) (lf 14832738507) (lf 69826572574799)) (node (lf 1269787) (lf 12416639129) (lf 120960776315028) (lf 8389361724)) (node (lf 2886000675) (lf 12819325111) (lf 140202699612367) (lf 3277083)) (node (lf 128104984289445) (lf 4899528771) (lf 132506789404901) (lf 125355600674856))) (node (node (node (lf 86321931657363) (lf 139654889193596) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 6375989319) (lf 17114718383)) (node (lf 981871590655615122) (lf 279256166205636634) (lf 119311240331416) (lf 17249067247)) (node (lf 99517145063587) (lf 17248542905) (lf 59930162274341) (lf 3277117)) (node (lf 11745452195) (lf 44535120453641) (lf 136905372803241) (lf 139650057355316)))) (node (node (node (node (lf 145138219417609) (lf 138550948364346) (lf 145138219417609) (lf 145138219417609)) (lf 15906218149) (lf 8560226109437932765320) (lf 62129722662957)) (node (lf 3691241495) (lf 34638307581975) (lf 132505178579145) (lf 8892402629997261095088)) (node (lf 1302559) (lf 11658900734477227884572) (lf 51133398294605) (lf 3219847)) (node (lf 10846928735012546469922) (lf 13624729795) (lf 495453140528185382) (lf 3244397))) (node (node (node (lf 148439304618014) (lf 136353669906516) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 14698504387) (lf 139104396091621)) (node (lf 119307280507029) (lf 31339772715033) (lf 51132995624981) (lf 17249018089)) (node (lf 12819095703) (lf 139100905971869) (lf 995415378645057692) (lf 3244303)) (node (lf 3837174991453258285064) (lf 125907840311491) (lf 66527500754985) (lf 125354526933016))) (node (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 15906513101) (lf 13503521126143398363182)) (node (lf 10404368998033204142098) (lf 16711622837) (lf 6376022039) (lf 140754468831452)) (node (lf 11476983971) (lf 12819292335) (lf 139652943790238) (lf 3309861)) (node (lf 8560118009301034123428) (lf 6912860231) (lf 136905372803303) (lf 138549740404776))) (node (node (lf 117108525670547) (lf 29140480991253) (lf 14027448519) (lf 508967238281003056)) (node (lf 6241361947) (lf 103916399583387) (lf 52233044189211) (lf 17114718431)) (node (lf 125906229436579) (lf 12685090993) (lf 486445941139210276) (lf 3178821)) (node (lf 1417261) (lf 468418346611163144) (lf 9150666052579048063144) (lf 119858981978166)))) (node (node (node (node (lf 11275534473) (lf 1638472) (lf 11275534473) (lf 11275534473)) (lf 4228259887) (lf 1663051) (lf 68726792429613)) (node (lf 100615985504407) (lf 279253416822489110) (lf 131955422757064) (lf 811091)) (node (lf 4228112411) (lf 16980091067) (lf 68725718605853) (lf 3326211)) (node (lf 127004935774371) (lf 46734412128323) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 13825851550) (lf 125358956118106) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 5436448837) (lf 139104396091565)) (node (lf 101715631349909) (lf 66524279119913) (lf 50583239802900) (lf 16712016057)) (node (lf 158331889238044) (lf 34638576148511) (lf 6376087631) (lf 3178773)) (node (lf 101716168335525) (lf 125908377215173) (lf 62129454227497) (lf 139648178307096))) (node (node (node (lf 46730922074131) (lf 136354877866086) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 8707854109071898132676) (lf 16175194287)) (node (lf 102814874558611) (lf 12416524441) (lf 5503500310) (lf 1153060608667254972)) (node (lf 55528894275619) (lf 105015911309471) (lf 6778806307) (lf 3195179)) (node (lf 8560118009301034107016) (lf 127007486189767) (lf 128108608430249) (lf 109963242962996))) (node (node (lf 117110136316053) (lf 270245118056103956) (lf 14966972619) (lf 132507192074417)) (node (lf 6241361941) (lf 855787295844155546) (lf 423388948615217178) (lf 1153061708313116862)) (node (lf 125906229502117) (lf 855787295642878112) (lf 130307497435301) (lf 3162443)) (node (lf 4094042157) (lf 128106595147973) (lf 16040960203) (lf 131953610063926))))) (node (node (node (node (node (lf 141841429446674) (lf 116560715481146) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 128107132035269) (lf 15973843114)) (node (lf 1237015) (lf 103366442524820) (lf 8781650092566125297862) (lf 141303419347121)) (node (lf 14832345243) (lf 33539064504349) (lf 122610245001371) (lf 17249050873)) (node (lf 1368103) (lf 1153024871049330848) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 147339658756124) (lf 138551887888456) (lf 147339658756124) (lf 147339658756124)) (lf 7449600047) (lf 13893214411) (lf 16175177933)) (node (lf 100066162565266) (lf 12819292311) (lf 745555) (lf 2040039)) (node (lf 10805829787) (lf 139100906021021) (lf 139103053766869) (lf 3195149)) (node (lf 1035923583082487970) (lf 55531042086981) (lf 66527500755045) (lf 92369177608216))) (node (node (node (lf 5570207763) (lf 1884262) (lf 5570207763) (lf 5570207763)) (lf 97318524526761) (lf 7315628109) (lf 69826572574823)) (node (lf 7969822186296669536392) (lf 101717107974313) (lf 119311307415701) (lf 68726792364093)) (node (lf 1335331) (lf 69823216672799) (lf 8523604047) (lf 3162395)) (node (lf 128105521160359) (lf 1026937276964839618) (lf 66528037642281) (lf 116559507521576))) (node (node (node (lf 46732801187861) (lf 139654083887216) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 5302214727) (lf 16040911055)) (node (lf 120409073901723) (lf 1531963) (lf 136903762026649) (lf 8523595838)) (node (lf 10773132750418941878306) (lf 12819341489) (lf 59930162520133) (lf 3211577)) (node (lf 102815948431523) (lf 126457663250626) (lf 136904835899561) (lf 131953475846196)))) (node (node (node (node (lf 13020446866) (lf 126456320278586) (lf 13020446866) (lf 13020446866)) (lf 12685025453) (lf 128107668971721) (lf 1941613)) (node (lf 2080579607) (lf 1499191) (lf 1513271052884099148) (lf 132506789224625)) (node (lf 12684861589) (lf 68723570810925) (lf 120960977551514) (lf 3162371)) (node (lf 56628540153895) (lf 3615931174303144902723) (lf 495453140528414790) (lf 3318163))) (node (node (node (lf 13691617436) (lf 125358553464916) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 120410416439491) (lf 15906676909)) (node (lf 252219172996694024) (lf 31339772813353) (lf 6107586579) (lf 1892535)) (node (lf 10671579287) (lf 16980091053) (lf 139103053717709) (lf 3326221)) (node (lf 26940786663433) (lf 117111478853827) (lf 62129454243913) (lf 116558433779736))) (node (node (node (lf 5570256915) (lf 2080894) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 15906480331) (lf 69826572574767)) (node (lf 50031738724379) (lf 101717107875993) (lf 118761551593620) (lf 141304224653533)) (node (lf 6644129827) (lf 12819325103) (lf 140202699612319) (lf 3277089)) (node (lf 128105521160357) (lf 5302198343) (lf 136904835916005) (lf 126455112319016))) (node (node (lf 99516071190675) (lf 1482805) (lf 7449731143) (lf 9372026984762097385646)) (node (lf 1286173) (lf 270248416591036442) (lf 136354006204568) (lf 17249067231)) (node (lf 125905424130211) (lf 12819243169) (lf 486445941139456068) (lf 3277119)) (node (lf 12550791339) (lf 44535120437257) (lf 132506789159081) (lf 102266795671606)))) (node (node (node (node (lf 145140366901257) (lf 139650460008506) (lf 145140366901257) (lf 145140366901257)) (lf 15906349229) (lf 8560262138234951729288) (lf 68727060930637)) (node (lf 10256632915856673923090) (lf 279253966913945638) (lf 114912791199944) (lf 9445818464107209818288)) (node (lf 4228128799) (lf 12685107381) (lf 68725718605909) (lf 3227907)) (node (lf 10847144907794660253730) (lf 111063963566275) (lf 16040927463) (lf 3309933))) (node (node (node (lf 1433759) (lf 138552693194836) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 981897982156300482) (lf 132507057823949)) (node (lf 119307817394327) (lf 66524279136297) (lf 46734814781461) (lf 17249018073)) (node (lf 14966579351) (lf 9298010295745849426076) (lf 1135028616763703452) (lf 3260687)) (node (lf 3837174995301750325256) (lf 125908377182403) (lf 57731273269289) (lf 126454038577176))) (node (node (node (lf 84672462880915) (lf 138553766936676) (lf 84672462880915) (lf 84672462880915)) (lf 16174686381) (lf 14832738501) (lf 16175194343)) (node (lf 87421711769747) (lf 101716973658265) (lf 6375923735) (lf 140754468831420)) (node (lf 93469629776035) (lf 12819292319) (lf 139652943691934) (lf 3227943)) (node (lf 8560081976655523119240) (lf 12027736546106405347394) (lf 132506789404873) (lf 139649252048936))) (node (node (lf 117110136283283) (lf 270246767524986916) (lf 14966989007) (lf 508967238012370992)) (node (lf 4093911069) (lf 105015911211163) (lf 51133398278171) (lf 17114718399)) (node (lf 99517413531813) (lf 12685025441) (lf 130307766132933) (lf 3342661)) (node (lf 3020251173) (lf 468418346611146760) (lf 9150634525732254580904) (lf 1490998)))) (node (node (node (node (lf 13423018121) (lf 125357748158536) (lf 13423018121) (lf 13423018121)) (lf 4228243499) (lf 1486230763086635074) (lf 13429734148748914294828)) (node (lf 100615985488019) (lf 105015777091735) (lf 696403) (lf 811059)) (node (lf 6375596059) (lf 103916399665325) (lf 68725718556749) (lf 3350935)) (node (lf 100617059377319) (lf 55531042021443) (lf 15503777959) (lf 3309935))) (node (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 6241787981) (lf 139104127590605)) (node (lf 119307817394325) (lf 66524279119897) (lf 46734747664404) (lf 16711884985)) (node (lf 10805829789) (lf 69823216705591) (lf 8523604059) (lf 3195157)) (node (lf 92919941079177) (lf 125908377247941) (lf 66527500738633) (lf 98967321215016))) (node (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 1695823) (lf 132507192058063)) (node (lf 120407060603027) (lf 16711622825) (lf 6308806678) (lf 2089087)) (node (lf 29140078370853) (lf 140200551866543) (lf 6913024067) (lf 3244331)) (node (lf 1400875) (lf 127007486173379) (lf 136905372803301) (lf 116560312827956))) (node (node (lf 117110136348821) (lf 270246767524872212) (lf 16040714443) (lf 141303419363537)) (node (lf 6241624093) (lf 103366643761306) (lf 414381199000682522) (lf 141304359002353)) (node (lf 810742502202319010) (lf 1153025970829459632) (lf 129757943210180) (lf 3244363)) (node (lf 4094009381) (lf 119311039013063) (lf 16040960171) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7238cc79d0e311c5e3d087168ea71e843b447418f421d4a39fc7a10e811c8e3d087228e731e943ae47378f4a1cfa397c7a30eb500d639c80348e571cdc01a40278e5e009a394c729004d1c763958026800f1c74003471b8e36001a38cc719000d1c5e38b80068697191c1a5493d8e1224f24d9c5591365278617189e093b7081c4ed49e38e0e278a518c2d50e75236e16888da945f18b42c04a2d80360322515c4330a1128a6219860a944f10cc3024a25890a11dc34c4a238866199c3024a218866121a50fc2b1115128761a286e49437006c0654a198c02143a50bc1790b012856080838094270ec41cb4a118c5a1814225857e941f04cc17d4a0d8c4e18a40174a0b91121b5a504c1eb05f11cc63988034940f109c3024a0588ae1612501c6590c4e10b43024a01844e089414b49ff80c20c4413c49fd82f227ee0f5821893f3097415989f786221b344fac0fd04f11cb6013878f0e5927ce34e856e93e3183c2c249ef8d26115434c49ed87320fc24f5c12d070927a612e809105620a6a4f3c559105d1c4e389800693cb0c0c17c49e3863a1b5a4f0c5f113bf13a436149dd80a6040c04249db82a606124ecc01b0185275e04887ae93ab081c17c476f832215842c8434b8c92192c01a876f0695274e0f882f893a3056413b49cf824e04040a249cd87a227164e2858e939719d40ac823d03a5272618186ca938f129c41549c58d3a137246dc31711b5270e1dd857e9383061c04382aa92370c0417c8105112918e631c891a937f099419f82ec937b149c36c89bb8a16142410b8105137322ec01744df87a2137a4dbc3470a921b9a45fc35d117d26d6298852f005d26ce2d3859293630a24142810f010526be22a8496935b0e9440d49ab82de16024d4c4a1114d269e12f825d0fdd1e6e082850e8e631e8c39847458f461e6a04bc035012e1cdc3ce8744934b097c13b49a3874a0fc24d0c5a50add23360b188cc933f0ce41c1499d8c8a181a4cdc2dd06f9266619c86e4932f129c4cac5590d4506d600981b49327191437249918bc2244a4c7c17b0ba6160a4c6c5d30afd0a5614a85948e6b1cd401a498b8cb21bf24c4c3d109b9261e2e6857e930b129c26d49838c1e260628986c892ff07c4180497d8c2215ba4bdc4a7114125e618486cc92ef1bd43024975831e0a6a4b9c6110d9125c603e80ca916b183c36447118e22064c45a495d879625724b7c077051525b6307856e92d7191c371496980ca09ea4b3c18f0b21030631286d68177030405d805692cb127c4a4496386061b324b0c49f09b5257e24f84ba92bb19142c7495b893e12f24acc2c5070d255e1d1856e92ab12a438749538c1e1b6a389c7a50e25224e449803492a3024426e494f84ba0a624a6c4c505151c9639280269297127c4a349438b7e250a387c7110e1d25261e884d8928f019425e494580ca09e24a1c3a50add1e7e01a86550e721e3c3cf477d8f461df2474c39308960f1a31dc7091286237c31d88e892871b6436b85311201237e19888de92831154228857e927f115c1e0493b88ae0f1a49bc9370c7e190449d493d926e18f431d893b913600bc49cc3310db124de36a86d7065e226a49ac9351042170c3e749358b5216ac3e24933825204d41c1489b8a5a226a498c32d050d24be12c837e925b084c017492b806a0d243b7c7370f3a1dba494c6250da9249e1e8858e924b05ec2f186230b01240e231890291c70b44471478b8f461e2a39dc31705091c7e01a871f0e75248e18482ec924303a4288491f8d4212fa48ec3230db5246e31b802e92330cb436c49178ca21b8a48ac32d0509244e1de857e920318ec48049118c8e243e2ac858e921b0f44485c5590b2524262ac86470b4a1642483c235007924161e5858e9207119437149018c7a00ba47fc3b909951d1e3d1874691fb1b9c23886e48e6700d406a87330e931e943a448fb8c22169446448f989b211bc37148f78c9a1b8a47ac32305f523ce1df802e91e30c7417d48ef8766132a476c641005d23ae29d86e291d314bc36a48e78a761b9a472c3531109238e12c838691c310d428848df865e00ba46ec6470dc9236e0bd82848eaf1e843ab48d98e021b5246bc62b0dad23561ea84d908e2163a3bcc7a10ef11c5601a87150e65234e253853d07aa136238ac7150eba0782468c701065a1b5a467c25f061209da466c25d055e09ea465c3a50ae523262ac8570918f0ca401748bb889a22ea462c5830b02116431c802e917f120c45f48c383e21832460c6570c1922fe11c803c917b113c28748bb889e1b5245cc095012621f245bc7b300ca1f8245ac731006922ce02c84bc916305642c248af85f604e428548ad81d2142a455c35105f522a60488298914f0e9425d48a5831e0a5a451c7b31143024426d489f88b6181244ec05f0979223600381651119226e295802e91330d7c1804897864e222244ac6070c1a085c227802e91271ccc393c0270e2a1c9a387c70f000d224621a860a911f001c446c0270e1e1e8c392488b8b7215c2444c6330c6200ba443c4330a9a1422442c31705f5220e19f86e491030e9440e487f885e0e5a43ec191032621ee00380350e261e9439948798e6600d243bc3930c0921d616780c890e701f4267487182f6160a437c86f10aa21742d2886290df21bc42885ad10a521be2d385b910b5) (q (ReplayFast.packedGroup 6 0x14032827904f60c0c0b1884512b6144c4fa4005905a1f2c12f8007000a20ec2a18545153e21145578a93083a145427a8727158221e411086e4883b12843e582bd09760e64315858502b21e0c4d2860b0c0e107432284ff05d21b92002c7cb057a20b412f84f3155e2a4c002851314f21b9447e873306061c2442485c713ea21140b1827b00be12d425c86a30aea15742ad8447111d1cce12f827905da0bac02f811f0e6529e63e587091092171c2a38ac115b610fc393400589e61f2c416825f155e2a4c44e87091092001437288fd0c9e15241ce88790e920354178849f029e1a8a002c54706820cfc1a18ac114f20e7439a8727000a1de424f84dd0d4612ec2b083a107ad27d631586da860f0c1c4fa4adb8dc22b0433984470e4d1c5619f888314ce280417881890e292abe15e8aae95b30c2c36581fb05d508fe327823e95830d0c1a0887894ff240c23783f48ee718743b9478784ca29fa003c0070fc1046e2248496800f213c3e587870f96046c0038985930a20ec184825f12f20bb427a86e6930b0c244c28aa710760d041a182e7147625e4223851d0e4e1cb443c87970a8623dc30f411b9582213a024c11b0092035256bc5590b5615ca56ac21f03c12b0656084f3000e1f2c56a8ad70f0f0abc15e87870fed2b5e12f830912f21b2c22389850a4603d41764ad5867e1fdc3c482bd0f0f1aa442545238a461c743c347898612097c4bc86cb13ea111c2918789130a009a0fbc14903ee0782569c6a90d4e1fea568c42d092d2b3e2668834959b0ef42654ac1909e001c5608ac895970abc53b4ac984be2b1e18486cb05d61b94307899d83be2672560c007067e29dc56048f98a8e23e2562c46f09b12b0e2a3891695831f2c1a0834309e6212c0adc2bd04be0c244bc86cb152626945578279088e056c02f87250e8e1cbc06a81e105dd0e76398839d10f12a8e29386d50db22a8c4dd4abf8fce191c3f24abd8db21b5c320889a873b1c941ce8712957715742ad8712800f001c233884c957305540f94a79868629e255bc62b0b012ad617581df0c0d170e1d285c309761a74465438b87161a8a110c22105e12276252889c873b128c1ce84ba95670e942ba4ab183d2181a557c25f060e019c13c4aad802606da554c62315512aae3178584955317342c04aa782c62692552c1630ae92a8e19888df117611642878aa309a126f6432864710bd1cce110873293771b644dd86d488cf29f4295852d08cd1e6e29386d50c56149c36c86d5042e26f43cd810f005e22ec2878aa380a6291a3cdc2170a4e133426884e308b20f0c01783930f352a862b0887a953f0af4250825f02c61a8c549827b0ab61574033805f0e1e1c9454ec51514e12a6e2e785df1533211c3238848952f056454ac62b0b092a4e15e898584be261225bc27b0d3a12dc2b94a918c8e220a547c4a3094a1c3a257c4af0e2d2a362e5881e951712b43514a89831a062c43d4a878b0615fc10a817e9283250424b4985860a057c13b4007800e2614426884f14d21b8c322862b0c0a1b5436b88bb022614d2542c49f09b12a0e17086c295030abc4524a7f867e0a6211fc23f0ced001e2a882e7130a001a53ac3430682224a535c4a70d450346068888e930b2134415ca7d0a6214bc233c889047b237c36b4007800e0ce411e880b108a29ac24f87e104be261221dc25f0d4508f653486e7109d001e11e86a510161f8412f8a6914ea20bc3e3883702c620ac25386a30ab2156c2ae8a7d0a2613ec27c80d10e2e1dfc26c8467000e107c2e183a3087615d253ec6d50db229ee198888894eb29d44224a798682025a53ac83b094229d253bc6a90fed29d612f86a30ab229ce3538846800f119c1eb80070ef529c61d384ba94d720ac3ef84a704be1aac3518559106126163558995108d08f611e882d10161f8412f86fd130a128435188450ab219944234985907a127c35186ab0ab220fa11ec80b109e29a4535823d055a0b34373834306821f8412f87cb0dc629c4417882b0f5e058c25384d904f61a8c237805b0ab62612538c7b300ca09ec0b18844847b212c405823d14df1f2c15e87e0847b1f8411e87ca930b157443d423d908a097c2e0816304ee0c0c1bf823d0366061c155808714de26144154a6f9076128426d4a6d94da0adc15e87d894db1efc15987c094d729143fb4a69909e14fc41d4a6784ca0a5a532c1e50c11298e23b8481083129860f8891a94bf1014204869494bb01fc52dc32b050d1e9e3d387c105821eaa3d3c2b9056e1e9a52cc2c1002606e252bc12d0289295631c802f077e1612529c1f1141a181a528ca0d0c09293e01d847d0c1a1e3c0f94a4d890211f41cb4a4b826e0292524c48107cd291e09980ea948b0cfc3734a43890a19bc2aac0370aad15462aa80390aa1290633d86810c0916f62de85c710a928fe117803c947728ec4054a3d899e044426547a58a4a1e9251dc6cb06121f8251cc25b0422081430347a380121e8a51bc9790d9218443f14a358c0a1e3c3214a338c0e24462c2878382a61e0a478c163119d1e9628085290f1e00ba3d1c07705120a1c10981808f430edc3cec435072d1e3e302820b0c191e0e103817e8ee7058446447698b4a24423aec34d11e1009e3b98026800f1dcc00340358f1e00d238dc78f0e351d6e3c787828e571e74395471d8f3a) (ReplayFast.packedGroup 6 0x60260ec6150e49306e0ee81db02a20612458c60f11613066253853f1291305e28e851b0e4d272630789c8982b1b9c09084da9827152443c4c118a421b321d0c51f074212ea607c57f0b0a073c2fc4c0d8ace0eaa50ec64f1439302e38f87910a952b162388ac49813194c3724c078c222fea602c5170599300e23184710ce5300621a8508928b16fc465491f857e2514032891e97ff03a417f4bfd80e213c25fdc5170d912fe6074850e97ef144c25e4bf581260a4457b4bf3873215fa5f8c0cb019201440534bef8d5e029a5f6c07d09991d6620c8b1f0835065601a875903292fae31683b50c0a120c1cb4be9858a0a1a5f3c2590d252f9619182f895c321dc5704be3822224fc005808297c307c43054bdb85120a140878bda97bf0a14190c31f064200ba5eec289050a16042c1810f08b22f6e10b802e97b3168c5ebcb170b012f560f7866d0c0d2bbe0f782f90472181a10ec21d15dd2f4e36486cd0c2e0c343924bd185f60c040898209005d2f3e00e8414895f116c089802e895b12b42574bcd84d61a8a5e5c3250dad2f2636c86d5064e24025e3c889066a1b625e2c4d10afa0a2a4abc61b12ad2f0e09f802e978315a458c4b2f965e142a5dfc25d13292ef608780809777102449f4bb98226041c17e4bb788b20f0a5dac53f0dc52ece27280809763112c21b4baf820a03aa5d6c2090c152eae10381f29753081c1454ba782120e0a5d2c10d02892e8e08380ec97430acc12e8276973f044416cc28705160b640c048d582220a1a0cbc14d032d22361d3839f1119108632b85a0871f23541e98421071d2e7626e846d09b52e6e16582aa973302440564b978bda1b0a5cac6691685028609780a0972715143734b91831a24aa030c31100c209fa5c7c6df14092e3628b84ba8d1b0e041be868d0e192e2e253853f09b52e2629f86e6970f120c37e4b85893e1a8a5c1c49f09b92e062af85610e2d2dfe2848b7d890a181208bc11702321b9a5b6c1a7046e2db25bdc2c705112de6230848e96ef0c8c1454b758a2e1b325b9c4a10a2e12f25b8c30305f52dbe3a0816896db08bc303489983de22621e7c547079e13625b5c129014d27a60c789e896d31c2c2f586c2919b0194466448d920612325b3c3470532048c3734b658c362a945b1c4430d912d8602180d295d30c3c5744b5f868e023414c4b5d874610fc1f849f193e21b22060c70901811db618a871d0ed924be384892e96b70cfc13288a896b3147c3644b57831207821b2c28906ca0a2a5aac5610d450c4e38e876d06252d4e2a7850896a30c7417c4b4f862e0be25a6c2bf12891ba632685470dd12d2e07f80fb12b523de2a388f696930c243654b47833e0d541554b45868a28043724b4383de181a2b3c5670d912d063518b3f8ad612fa59ec4b904f5159e351856709752cee2e081630ae12ce612c81dc8ea32a3c3a88166966f156c2ae870e966b058c13d4953882e254c20d4b33874e0e7c4474b31893e2282597c47d0a1d2cb6317862d005d2cae0c7855f0536024c38b4b2980fa0a1a593c3d307aa21ea592c333066a00ba591c6d70daa1604089892c964303842874b1f87220f9a58ec2fb04120c0258dc17b0b012c6634f8276962f05ec58ac62f0c5a0a14144810f005d22360ae888c96270c3c588c61d0d9516962ae82610d450fae2ac85a50c8e163c32386e308da0fac3728b11024a16942ac86110ce61cc43c0856f08da10f424647638ec6090a586c72716190fae32385a50ab2184433983eb0add2c461118908961f0b4c39d4b0d88da049443c4b0b8532088c14d4b0994ba231a553c2bd154d13ee25084fa960f095c34b4b0589521a8a1ebc3d709b92c0e2dc87cc9603052c0b44aff8c2219ca4cec2eb133a1b9257ec44713831cb44e04afb8a36147453a4af987fa0e441e148ed86822bba31fc63f11d92bde55d86a295eb1c8400b4af3891a009c3c245158742145425d4af18b1e1a7426c4a05940a1f82577c64f0dc92bb618686cc95d70c2c574c6190d952b9e10086ca831715840c5859095cb132c571c39315c3112c1e14adf8a162b7655784d09593144c2664a9b87a20fc2502c005109d0f3650285850b0219ec2f0887707810b3625084ba836f0f345644007843a06da002c007000a1c2c00380050e0e21344248add0dca191418486cb0c1e1844422860715360b320a7c14f03c12b76002833f14ed2b6e2c085850bca0f02564c4a909b12a4e12086190ce927063cb861e930b0e341eb495388ea12623c4cadb0a111cce1de85e102b7188c2bf4005909600143e582bd130a13cc399882d15920d0c1a0815a8e6712c415e84f30f111c562c2841d8f06182a166c7830b0100160038005109a1f2c425841d12a629a429d884d0a4e142c06687cb057a097c2a4854715260b3438a87f6859b1ecc12f853b109a0af439984e5103a1abc42385b507a22b7419c86e1138a165416689c092a714ec4a98a6895bb2374384884892a702a442585270a162abc26684d10732254c42283bd09e1254e15e8aa70b822a941818952883b10740034adb8266143a53fc5cb002629fa557c10300a6020254fc33f14f3063c53347338a4e13342858059020609e418184f591121b6a183c25f060d0016003884d1096001420eca450dc61c2442486470fee08863578846800b1f2c15e882d04be))) (q (ReplayFast.packedGroup 6 0x155c1b1800f1446121430480571756081414f82a51a7a074c68c46fb8df61e92379c13914521bcc52785568de71bcc37d8b0695f324ec0068d4a8473348c22b8af91aae102420684071ad214a42648527193e0ebc6b78d710472327c62e8d6084733174354823898bb00e401b8d651aaa2ac211cc70d1ad608e401e8a23086617d428882530596317406389cf175a0e1a514c1e9145200f26b5cc751ad535c664f85eb0bae1ac46b8865d0cb635ce1ab803c9ae328845588d6506aa00f26b2c1351ac935be6918d57080e115c57c835b06b235b66b5866b007935ae510803c92fb15644be4d6991d224ec0058d589acf1c0c5834d658262358e02b800e94f32054400885f14f21f526abc45707922b8c1e185290a22002c6ab4d6198ea0d8a6afc8c7050d35764638be89ab700ec1b14d598a22041c6abc13101d535562cb866e9aa70c841454d51980222b40074d4f890a00f26a6c1391a97293c01e4d49827200f2515ca2b0079350669c8d4107812b8657086049a8f14242858ae31a56351620484cc9a53215443588691a5221726a1c7f905721ed26a0c02d191134fe01e847d17f134f6463896e96130b145848284817302e40e94d3b902621ac5c787d29a73112c1c983c09a6f231c1454d3580e6015a450cd0b11421eb2632cc650fb534ce40182b30fd90f861c883e09a630b5c1434d2f880e114424b4d2d83060862695c0531a2d34a61f588629a4f05c410c4d2586be0d8401e4d2396fe31d401e813918ea00f4098850a9a432a643724d1f8fae21ac3f682bd0fae218445288029a3b08e43024d199a32346e50288149a33281440b880d101e0fac4084d17820603aa5bec47d16f9248e12f89228353055c35681a896ff10cc5bf4d15893e20ca689cc950f95344646f86da9a1f231c686c2c50509342e24f880686d70db41b586969a1320a441c896510c1341e18e86da9a0b0a1414582d70105340e2258be09a0311441e04cff887e148a67ec0e1021e0bfa67dc87d052d33e6101889299ef00bc2168a5099eb181c3138a0d19e70c846394055825e01540534cf190be145c41f4337805600b419b4cef8b4e308a676c17b05a20a32675c6110ae133a612c85d903b5339e1d6841508920e5a663c02f118e331a634c16d18d1339613686a281a305dc14640cf819e034211ac2350349338e47484148b8f1f2c2e3884891b3236436c83310c7d338600f81d299bf09340e94cdd813a0aaa66dc4350c0933661a682fa8e831d043944cd7886a322266ac5c70f9d334e088808296f30fcc5bc83f6836b0b040da4cd1841a096a667c17505112f6e0be8bdb0b0908ae115825a9997116c3838ccb070604340178ccd84160be2665c45b042200bc5dc82290c4a096a664c2df06fe0e04129810d005d331e03c828689ff145c27f48c78656231a662c50b0a120384661c42d005d33061928a08997f171c3394cbd82de160a60bc16d05092bee383882a8a8b23b42a28afb0a8719342a186e295f70d0c5758afb0e622f4a2a2c8ed15d61b9c47e85450e6221e460b8bd2997707b401e4cb98e0220aa65bc2ff026203b265ac31b063200ba659c327064a00ba5e4c6ff179132c60f88156995f1b9447e879e995b196c32e803c995701c46194ca999521f342da88509953169c2e087ce994f080c1894ba385fe0be40988ba2994b175c32f83dd0b41328e4218b8910d932862ac85a70add327e2948525005d32760858b28993708541454c998a9a153c01e4bd782f62f5a64bcc7b0d3e0a6a64ac7f7031e211a649c07905a60a1a648c8890c0d2f660bd8bd8991f041c62e4a0f8272283a646c00b00120f1c0168184991714942874c898c16181411981f2990f1bdc3024c85846207ca641c52b0a5a32065928a0a98ff1c1c2334c7d877a2b342bf8583147a116c10a802e98f7063c2db8592972f0b7c3858b9698f3036c2854c5d825e317263bc559128531d611c82310c0d268e2df89a298e7038417f4c4f8bde313a5b0c2b90fb10e8e24583a307e113e600d84ee823f13fc27c811f16c131c61ad8c6f86b200f2636c2650d4531ae09a805685c70b8c50d411b88e6046a634c19d03b116a61e885a9121d319e3ed82650fb1319640681630f85318e2888509020e03aa630c0290a71317e40886111019317602a80ea934315644d04c5b905a145c41d4c5988a614e262bc4730892126262ac8e90a22142408384570a71314e1f38417083211441e34c5180360772627c01b03b5313611b803c971f06b45c7400584de001229bc103005d14ce299802b0a6d2fae0d68a0494b316d44b343cd8c460f32002c6df0009108e2118bea949f121452747738b9629622d5c5ab0ee52d1e1658b46829f07ec0a74ab9845e2ae25d5c153175511d620b84750835028602a80a098970c7436c4c49877a1342533c33f14cd311e02c828697e72fcc4af49b1801205d44d84c4580b609ea621c5970c0d310600580ea987f1e0c3034c3d80ca0ac413c4c3b82f630e6168828495071c2c5414c3782a60602482c905082530d62728412808301040354c3389ca1332618c1f10c0d30be16b84e500fa286a616c701123127ce4f984ba9857097414d4c2980b20c0c1434c278ca61b941118c2296230c2c5884c2585a62ca250fc25d143d170e0ac85c2984715642c84c21860605641424c1f82a2) (q (ReplayFast.packedGroup 6 0x101c2bd80c50d56221c6e58409081a17a41dd86ad12ee373c37786f50a0e3684303800f007a369c114802f1ba6269c5d380571496050c5f882ad1ba92e9e0878ba69bab14ec043897592c220c43f989750f8d374e0398d369b9f221c6e583bb0a16373c3768dbd9b4236f46e8c0df001d373e44380c50dfa3736336803c92ef25dc2844dcb9a723726119803c9b8f0dfc1c182dd139d2b5e25f80fd0975101e2038d2315ae1e246e2c42d1a21368e0498b269b1b20e44018b310f79228645087ee95af101c6918ad71b4617cc6c683b91a210146028800e9b1b348c6c64da3880e348c5118da31a8e1aac2ab4dc381d632ec242850c97530aac358497d846610b46d0860703ca3652119c6050466182a2fdc2b3057e1eaa203cad7018a17ec5d4897d080e370c01c8037026e04b43378dc51b8e1c343038209040a0e0a6e3c03703e6181a6e2cab10c0e2ae45cd86b09b872b5c2fd8ba912fa101c5218a270aad37066dd86470ffa29144084dbb901e29143fd4db583ca36ec0074d678c1200ec0f9440795ae17ec5d485f312fa0ff42038a211ace153c6da8c9f0a0200f46dfc66d14c936d656b85fb175217cc20483fd080e28844be854f1ace0ee42668db51b7b36e40174dbb8332055a6dccda7007936de3fc87e3056609e26dac075007a19b46d8cda1001d36b63088ca09acf24ec1e388e9005600b46b3497d95ae17ec5d4897d0be631541dc84091ada144c2648c9f1b6236b26d9c16b02ad36be16e80c69b1700dc3378d9a9adb142421984cd1a8e362c68dc0370cdd25f656b85fb175217cc62a83b9080e0ff41cc85a31a36144c2648c9f12fa1ab46d38d6d022a36bc3228db11b56215c42f88010fd615642b98cef02b205740c381930b1e2c9c01f800f03d2055a6d8c1771a6d36be3038209040e0a2c6d6c84d1b5736a451b8973101936a640889790fcd369e3368da583ca181a4bec85510d221744be88629b3318445a44d1b8a1614242fd8ba915ae17cc2048c55077203142668d471b1614dc02981270c06003c0b586ed02ae070e0e381c307092ea62ee8a231b462b8c1e18d810c0a322c3348133007917ee56b83990bea368c2fd84c9193e1aac2fa85a31a36165c3038209175117ee56b85fb0bea10246d183b90732168c3558d1b099a01dc03f85971b31346e68d8a05101a319462f85749b47288c49d83c711d200b4305878919763222693c17705092b8614381cf05152b5e062839915c2349c22b893b193e0f0c5dd82570bae2b5c4638da30cf60dfc16286b09b472b5c558800f1a7a363e10386069a4f2b841cc8d8f0f1210b44748ae3177610242eb8da30cfa180c56b84cd00fe01dc463802f1a4e003a6d1cd8f0f122b8c2eb8409085a2eec4748ae10732133456b807f00ee36626c7cd8f177617bc015802d0896359c6c04d9786120bba6c7ccad1b1e10246cb83b90c0e13346c884331b4236540f2803c9b4332ec3034d9f826e015a6cec1e90c15366e06d80e51b3336240174d9791d2181256bca0515ad36560178d9380ea003a6c8c5091b0a143a6c7cae30bee195c3024d8d878e23a4015802d0a12359e2878a4700123222570c65915c2115c49d8c9f0786101c6b34ae18cb203144438ae1080e1c0c37e86970a9e094401e4ad7901a1f0c6328ad7101d362e285853700a63626558800e98cf34ac1454ae18cb22b824d3c9a718cd361e19f87f29b0b04cc6954d83902a0cfc4004b6b81961e8c5b580c69b032b8c1e18d7f88ae14226bec1630fd5348e293893a8473094434b40c5818a0bdc11c4adb85aa0a1a11cc239018a348c22b8d7b1afa15ec2e78adb193e1a946a64d7d9a46115c11c8d7b018a0f1c1e18c9f0bb60d4c6a64d7b8bbe17ac1e14239818a0bdc11c4d4f8a22041c29c42f78726182c63a887705ee144409c8d4e9adf1fe415987e2988707ac30549fb92be20e211cc0c51a46115c6b78c9f047227ec5dd8c430ba63532621cd231ade08e422b89fb177603141e185dd1a9a327a5ddc5e30bde0f0a4fdc9fb1a4635bc64f80c518860ef45dd85f89887348c0628d6f193e27ec2fa8bbb83d6310a4fdcd231ade327c0628bbb0af60c6412b89fa9a3f200c3f6825d1a3d2eee6918239018a115c1e185d7177528862a6866b144135e60f58d718cb2181a6b7cd23018a24ec49f85d104722eea6a6cc7503d6181c30584330cdd2eee1a686b0957b04d401e436591360c9455e423986a603166918457047215ec63a8d6f1a9a2eec6b885cf0bce179456d802109921aa41b1813502560d9406289e9940a1fbc3e187db101e27a43d64d4d801a35346ac4d778a021814242866e9777130c5dd4d719ade08e42bd8d230a260ce46b884c90a4e0d946ba85d30bc635dc6bc8d21102d35e64bc884c9aef34843f64d75940a202a6b8c57b08ae0e6449f85d10bd21ac42898d0f18b935be643843318e135ae104828a9ad3041c28884330079359615b88a49ab3002c21a8d58926f1c1c49b4d61940a205a6adc807107200143ef4d5785160a1416480829aab0444089828a9a9700e46ad4d1d918e33b254dc81d1536211a62eca0515f3201c514cd0b09751bee0ab800e8de71c0449b429f85920a2211ccd23047204e42808d1d053e353c43b429f9a4608e42808d1d02722be464f8a290a4e132428184570786103420386f30df6) (ReplayFast.packedGroup 6 0x60e0c186a50a06155436085291af602e400583930a2203ac01c897c9af715540628dda8d83060c2ef85eb15c6140c288855508ae35ec64f80c510ee2244119865b0cfa082401e81270d81377e32c88768307155406281831bc617cc1d78de0977706646d943c39bbe310a0c1c5551bc6327c28180c503060e4c1d785110bee095c4488a410412371a0c1cde30aaa327c22b80c501720f0c5dd8cb503d6274c0c18ddc9bc7155406283b71bc302e46edcddb193e182c6efc5051639377612b8cb50431376e0f58c9e9baf32d417e49fb900a201c4b2880e8d830e0c360837c8a07140c2aa850110ee2df41198645007a153c6eb853b0a260e6437189fa9bb3290436b4dd78a061554280823316fa00f42a788771bae165c4be4dd78a061554280823316fa00f44488c9f040a082409680c514820e0a281c55508ae03142818bd10171375640a8801106e372e1328b849b930c5c16a8d9f85f208a41bf4d8b84b20b2c1be4baf975e319a6b6c2b70fe515562aa839315f1359e126837d038e08ea5fcc09118552be63c48b7f1b91155657c80c50172359c2aa844b0aaa141c5fc4af9817203144e98d670172031457c4d3f8aaa141c4bf830103d607bc017810f001e367c69f4af99ada2be26bec97d1adb141c17d45558aaa143a6b3c0b9198a07ac06282f901720c646624d53833208ea11cc6630e0608e2691c2fb17f30c04104831b005d2be65fc800e93ab35f43ea440783ce00ba1e1c0b9018a0f0c20384570992327c19089d51aa5101e05c83c3080e10242638af915c6176a68cc3171849340e04884de95f315ec1df8d52880f0f0c2668077001e02e41e180c5099a01fc6818321141200ba1e1c0b9018a101c49d83c3127d291e32c8cf692fb1814119866e880f02e406284070bb72fe42e7cbe1001d155617a860a878715ec1dd83210785101e22588e9064215ec1e1c2f905f6354c0f58536817302e423b83c31a461ad436a43c381721a9c05c8477080e0f0c2f58d7b15c600ac01684570a12143c3c48a470aae002401d865b0b9d0f1601d8554878711dc20383c515c60f0c015802d08ae142428787891486291c2ab80091acd173e0f98608878b02e42f8840708ee346405c83c50b9e132464f86bd15f2084c14345cf878a0ee420484cd00fe00bc03b8477080e35b40078a4315610f1605c8477078a176c2f5893b080e23a46e74477817217942f385cf0bbe15ec20385a308ee25f42648af918bb1aa462e4d61902a350642f88651522200262ecd61140a20143e1880f10221fbc1e8818f0c8e165257cc6bd051125f623b83bf017217942f385cf0bbe101c4be86a915f21aa462e84cc8f7f1efc4b387d898bb2dfc6c5850b0042155c096813713d20b840644af989ce27a24bec477077e02e42bd82d5118e0a1223bc0b90bca173c2ef8407127e25f2203c6a501710cde145828505b6020a05cc4070af602e419b8527127e17442f485e11a82149c289839918ba149c22b85130732343c23b8af89a83101c37983379a82101c19b80b90ba224fc26485d308ae15ec6e54d418d560cde19b80b908ae101c2bd8d410bc2178c49f84c91b9734dc6ba4d2f91061ffa23bcd3700b2130441c883110662a443f94337818a02e42038337193e350432c8703160e1bf423b8d2e9a8302e42038337077a132422b85f90a26347456ac84d14ab1b343f0830910150cde22b857b073214e42898af9066e25e46aa87e0866f257c41b40b981720cdc688844b0b2e181205cc40701720cdc36d8a5515aa178c4be83bf1a212b5636d8a55127a17e252ac3bb11bd0dd61448375051528fe4638c38944704dc097850c8d1b127c41c43378d1a101c05c83370b9a1ac2346c4070d1a0efc05c83370bc615ec52a468d880e0cdc2f08d391a821814305865b0f1232ea19bc0b9080e15ec19b868d0ba2288c51f83bf15aa165c2ab8da10a1637440178dcb00792b5620380b9066e1a342e98a23018a174451f83bf0e1a165c01b8d9b15a9372e0f2824904312b5651c8383025a142a346c0b90d620cdc05c8407018a2b5435785f912fa0b2c1df870d0d1a0dfc1268253005e285409f8dc3965e00f26c5cd8b1a552d4e163828495ab02e4203857b0bd20eec52acd0f1ae90cde05c8407066e17442e98a23147e0efc52a4a3f9a721e246e5497d9a720f046a086050c1608cc01580091b8600e43374337866e02e435843378d5e02e4203857b018a2b542fc82cb147e0cdc5a9897d0866373e3028ce1948614225a9c039006e362c337850b0c0e04dc1048ab905552b562f483bb14ab231c6ba497d92fa0b2c01e819f168e093404d8ce0947f231c5bd844b1b2125f64be8cbb001d25f63038c4d0df51bd6175811d01a910361778ad505d9070e06d802e8173031405c854f080e1aac01b857b16a6142c225812701ca366c00786030dda055c0e181a883a30f442ca40bb807a037c6d3802e8173101c20683bd077e15ec4438a550d5617e405d803d0cda369c4be824d0c0e00bc2668a3f01be02e205dc0c5080e10341de8a550d5a1aac2fc8887014e02ec28586f51b6102ee69580eb099a041408081d109e102e627880bb0172015a52ac40d110e34bc203857b0cb236843038a550a161bbc34b825704a207ca52ac6591b4237446dc8a54942b041450a41d185ba030c0e8837c881b)))) (q (q (ReplayFast.packedGroup 6 0xb1401f8119123a204c00287e9187e11c4630858502fa05d4644800f085a00bc0398a5a854700fc42e811910c6191c48e8d2f102507062728872807f070401f8c3f05460b1e16384d782f62c5c2c242a389ae070401f891d02320a8c2fc448d8136003a151c3e9109a30fc1518645091a31842c2860502fa05d4216802f001e01cc6ae448d8af218b468742a3987e168c37286e306820d0c29d8849091a183c630858502fa05d4644842d054600ba246c6c90ce6300c21f848d0e621e0226bc91d101500fe0e0891d023230fc2d187d90bd200fc26b44718af22c5201fcd41007e370423886e113061ff432387fa930719141328ad91306183c596862f0d9203bc5a1899d0c8e193c3e78831056e147c5b38892933b1f446b2885a9307099463085850c0e18144ce817d02ea077c216830305e2003c01780cd00e6015c1438087055a1e1a01fc8830dca1b8c3e087fd0ff60d04549818b007e1b2c364867318060c3421f8a74807f1fec3fe860f0c2e31842c2817d02ea3224007842d007e00bc0778729161a1c5c3eec55f0b1d135e40788110f861fbc666864714b21a7c26b47d98382247408c8c3f0bf235840bd8aab0b0a18b430786c90a261f743ec8dc08fbb1b8c3ecc53b1a3e34720e0c91d038217a46ba44d7901e1f0c3f78647031e1b8c14d84d70b29070648e81190bf21f644e6828f035a168c3ee81c110be209c4328647158635323eec6e5137a097c55f41c1987e247408c85f90fb2273414785a306721f743718abf0596097c1848b4912f222c43078513057e31842c2815902de070413e800f0556016404d808709a225843d747dd835a14ec37089830fba2d244bc860f0a2635ea3eec7e51afa1f726ecc1070a2122c65a488b1119d27360d685a3100a20444078647051e1b94371812507a2249c2a385950ac2088c0ca49839802260c63047d9823217e448e8c3f0fb227326bec5471a991f664d389bd1b060cfc3fe87fb0fb2191c5a489790dc6183c289853b18c235ee2c285090a1605bc0bc842d001e037c01749bd8dca2afc56389bc939b247408c85a3100a203c40887ef0c8e1b9414ac3d1052a273256ec53709a11b061e18c9f15b9046648e8c3f0bc2188c08c8861105235ec2c2817d02ea32242168435005e003c5a180df00e620e402b80870d8135ee43688170bc6188c61f87ed04be0c242c2886b0fae1fb415e89d0856b0ad414d4119987e04643118585123a1ac40be81751af50a8e6e8800f0a1601cc089805705460a1a6bdc623191210b40178435001e01cc06f80570546296a5a1c07f1685046648e85e3023234ea1fac71f0f0a0fd257ec0fd15f9046648e86230bc2178c61f85a3023102be09180ae8233281408c4d4d87a21b94493859506820d0c6a4c56103292e46184825f05d50466402880f0f863524147811915860f444e686e50dc616540918b909a932b0c1e887db057a269c3f788a516ce31ec1a287351a7f15845954a33857a0b043d44007831a001a08cc645146502be08c80ae87eb0fcc1fa843d091d347e29b850a999b1f0c15b87ee987f15dc0624bb9996a336248ec281165a18b448e4b7d996a2df248ec0e10c1e32d448e8b7d8a1e180417f491d8a261bce364884c8bb70c6466645cf86fe0e0c0a182e48787327c28543278cc6094411d428181720a042c285cf06ca1bcc63083c3113627d4193802f085a176a1e1c2131a9a0f0c4fa46f38bc619ec61f436586ca1b522e7c91d02fa226a140c2810b9e2df43798c751a911bce5be897d086a14042168d3f1af9173e05c82810b0a318437985cf1a3e10b421981f102e6181c662802f0cde31d45dc46f381d223ac45685111a9a31d42168433005e1bcc01e4d1f8172003c630c435072e1814241897c97532f840f881570866181c11b866e9687327c26848eb81d222b458e82fb0a22327c089835d889a14e2140c0b90b46178c2f0857b0cfa0a0401e88611052039c1ae853b027225fc1e88af11292191434686070f4a07ac2c2855502fd0d762bd867d007a039c1ae858502fa05d42858511085a10d40178d7b17a10d762bd867d007a039c1ae897f11d50d7619c835d1a3d23ae2c283cd8f060f340bf428198c219f42f180b911d616140ba81a7168604e409b8a0f05022ea2488c2d3198d23ae48886070c8a23aa630c67d0af6178c05c803d01ce31842c2817d02ea142c2888c9f085a10d45e885391af7003c379c1350de531862bd867d007a161407387830c1631842168cc50f0631840178d4f82260bfa630c21305fd2d0e33e857b00791bce08880568d83127c4c4467d8cba2d0a2bdc4330cb618122aac4cb09a201f42784503805a318223bcb07005d0f3610982fc830700f407385108173031436080b90b2e21da062c183018a155422b83c7079a226c23b889104121c0436b447783060314474855508ae0f1c28183cd0a2214b4005847701d600e44be8183018a23a42aa8457078e0f3444d88910412376223bc183018a23a42aa83cd1886226a1e6c183018a140c62a40c5879a1bcc06243cd8d8211dc1c981830a06155422b8d4e818b1b0423b83930a0614440058555020e03ac01c897d0d8211dc1c985030a22002c2aa810701d6049c0c18457005e15ec06283cd10ee224433e820907051b062aa8457018a1b0401780e117a11b062aa80c50785) (q (ReplayFast.packedGroup 6 0x25e458886e7158229d439c80fd01ea09f40ae840c8cab2084428883110be1f94589896d0dc61b9c11383a10e4a1d1432a846f08ca268a1d0c9570d3a0e82251c5ef0946207c310c965105d128e2f781ad0ce2168c2ac8ae1104e20dc67787eb074a25140b2815d0946111c31087930f2e2a3c56b4ae18bde20744168a5b0ab20e944a2894304021f844b6815d0e4a2a3c351827584ea12fa563c84d007e21144238ac702ce2b7448b882d0dce296c2ac89430c3a304256ec04b0bde2072563c04b1242059c37186e70c8a0ce46b08b6294b30c5c61c416782ce212a490c62919b5130618f8d2682cf00fc4228167141a18a4307853b007e012c2f784c1193e0f0c284810315c613423cacb491015130640e884718ee20b20b3c9cd0f2a02e429d84c102ce2132260cc9f078614242168adc82cf24843ca8a410a76012c2f781ad0b46130452a851310162b840b349f396261c920b3c847105a059c12f8b1314b22b1a260c795124214ec02584c113e62b86285850901be330a4f9c5a30bde09bc52081ad02cd1d462bd89f30079059e423881d105a003c2ac8a5b074a051c4a188cb0c3a059c3a8875515af2b5c39644c1809624843ca8a410a76144c26086cd06062b84216802f039f04440e78d5495c314440298ae0839f073c1434a41801a335a260c9210a261b3402585ef04de1b24260830d0c36080c5204d2d82da3412520c81d105a003c1d28725028e2a3c25d44c18c36201440383a5098203ec65349f38cba36823cac7951099257621a839712ba29423cac53b124227cc05c804b0bde1e5428585551482014c2684a418a16300412a8029005a02e4075800f1b3604c409384a50cf60e1416e8bbd09a11e5629d892113e6012c2898a550a2605dc4b1896f0a2609544b18795086a35645208dc70a2127ce490853b0096140c60089f3001e142c0728cad1b4a28aa4f9c1e91562191440588830fee066c6d9479592c6003c252c16b03d20862251c85f104e20dc3f58559074a251425d815d094a128c38b8a8f13e61e5439084c10c4201946a04d17886a1e3a490c53b007e012c2f789210c1e18a41a48d1719de215a68bc60f0d92144c6624cef90be209c63b8836924300fc490884497c310b45f049218a7635ec0258921069207ac677885f1a2e144c285850901ce10cc6a24d17805a1b341818d171bb933be29d834903d633bc29d834903d635ec007831917fd2486025853b1a5a331429d8d7b1a9a07c40f78d4f124214e26a7c11101c21444219800f18d723ac635803c9a9b353c6a685389a9f03846a74d7b886a15ec33e81829ac300ac67b4921885a24840074d5d91aa00ba6a6c42d0c1533ce679802e9a5b140c12a8c0103d600b46964cef82d62ac40ab8645030e33ba6a2c67d007934b665a8d2c9a83005422083f69a5b086468bcbff02d6003a66dc31f04aa07ac0bb82189827298466d800e97b72f844e9842d1969194632883d50b1d2df60d382aa8097012c4254b3b869e2c561a8803c96132f844f2c0e9001d0d2664f8cc480972734025863b007e17dc025846d069218a45068c9f0b56281458489e5101d2c2601f85f70b56281464f860f0ab227943ed8b3b0f8527960708b7c8b57327c5a1807f1a890d2642387cb007e17dc025846d069216ac502846d0dce0ce440587a3996a2c5a2d5c84d0dce245c52d85ab06722d8c4058a4514ea1fdc07782c5161200bc3d1820702e2224400748738a26327c36681eb13c90d2601f85f7009611b41a4884688db189c21684950772149422e4349809614ec1a48629193e0f0c29b8559123a13421a4c7cb0172156401f804b0b462c544398bdb0dc2062c2c7896708da04941a44bdb9aea1b943228b150a76345c2898c9f03ea213447e8a5b0d9a202c1868727182521ce65a88730c8a34bc3724873996a14ec5ed8873198a095c0f58ab11a5921ce65a88729a2f142c60082a309a2366c68b4d2f86722c5a5edc53b064221cc60088ad1b123312439cc9f03d621cc304404b8096211a439c50505fd162e216849508b9136659286da809721cc01f8bdb105e1b8c48b86e70ca6127c025858b09b12f6e5ed882c9a3f202c666c30d14e93186029828a97b721cc5ed4c11901629d4576c52115d92f6e2ac86e30ca619445ed4477941a11da5edc04b0dcd2d8e1908b1785f60be4070877090e724f442387cb139a2134439882c962b06343298c229527111c2b7487394b6168c61385ab14b223f4439477183d600ba1a4c035164e134c3b886a304da0d2252dc61b16c6328252cc559074e309c370858f08da21ca4e6c03f108926f644d8cc4933b10b422e4983888a1b224b6c311182124762d1839912da0312148c207186d012e4b08b85093e048402584d9052200d4593877104d60d22439c54910f21c9c3c0c52116961b321d3c3a70c3615ba163c02d17b50a8e03b84d085030a8c163403f987e00fc315858505021e040b781791912226c6e24781987e00fc3158585050235d419682c782fa226c4fa42a3842618ac0ba8b25085a3222140c03f0c560a0201fc03f109d0466290851f0e4900fe61f82a30f020b1c01f878110ba30fc08c8869123a204c43186470fd21b945618ac11692183c30c86170b0a1c9c0b7817901de330c64447d9886a31846008511020e2cb23c0c2a3123a00fc40980050fd2) (ReplayFast.packedGroup 6 0xdfc16989cf0a161444086835c92af05f464f855490fb1c0c01f4683864e30fc01f86590c461a0a347cc670a151a0e63a86818c0e0d7e5d58584864f00fc193835f0dfe2f2444d863d17950d7e193803f06be19ee64c867d141a038444c435f807e0c9c1af88eb13161a0433d8c1286bf00fc193835f06c200f4310c4330bee376444344098866255a193c3271026217442a8559007e102435687ff04ca2e1441a4409807e1c0c310898b193200fc381866304a21e942048a0d1b4e291a310c03f06b60d6401e8c99139a17de506857a8b9f1ab437e88010c8a259a21ec43d103d11de43e85928527164c14986a2887b18844284327807e196419384770d021a0c3128a0d007e1a3c077860f0b4629ec29d854d12ee00f41ac84090d5a173c18186cb10be215c41b87eb10022584049843c8b9f0dfc1c185cf0202071c2878601047510265d384d1099a102427885f702862a9e16e838492ef0434089897694f71a3c37e83591ad2221c01e49cd8a52273253cc35f14c2003a4e6c50b01b6162e6a3897488ef00fc32c87030d1e162c05c8a0308ee221c4e6803d0472103c26549db86122a9a4e6c03f0e0619642fb875104b21a5a4bac9750a1511de01f87031406196429484770ea2124c3d2868f18de1bf24bacd2b09a1162e01f86590b1617bc38182590d2e280c3a8c7510a9a125a3a8c6590dfa321c2bd8ad08b5710d457c458b864e00fc2fb858b0b561c0c5238a410cb21a3c3a886ad0c0e32140f98dd10dfa0944007853b174e015c04389a714da25d22d5c6590e061a3c58384931b71162e01f865906a6162c3028a47085a0c6c58b458b9af200fa193c3270b162834314852900fe272c2d584cd15c617dc2878105129e13c22c5c03f064e196405c858b13961c0c3478a4705a2272c0bb832911c60a3403e8144939700a45a1458b81720c9c01f86590bee11b40e0858b00521c0c34788c704ae2c1c0a2849312ef31bc1c1458b8b5600ba193c03f0b16183c3408683141a18a4313832b064e0b444718109050d0c9e4bb86590d1e272c4e689db183e30dc3068433007a0d6419349db9a6e040c5d386f90a1527361958513021a0e1c1c18959055a0ce43648a7892ef0d4c5b1494f80f234c22c5c03f0cb2253c381868f0ea2162c2f782590d2e276c0158887092d1a3e1ad854f0df9162e01f80b9129e17dc2c5868f12ee00a452081811ba6003a347c0b9129e17dc2c588c7007e1c0c32c84770d1e124c53d802f118e19643038da7040e27340418d3694f70b4c1c3837f028231ba4bbc35316c610b44bb49db948e196455881770af6181c3028da7041210d400789cd98c200f42a7850a84d7127c422884704d6202a4a7c03f129e272e37f895c929f00fc4e585f7129e044c0e749cb8bde00fc2818659129e04440898607186e0a2a4a7c503148d00fe01f884e922b01ec619488d80be223223ccd9109a100fe4e6803f109510f62ac843c88c3222429688970db110f6464888d0add012e24f843a807f211c2d1803f009617cc1f4894f122a11e4307888901de1f8456b864711923284339876902ca10f42308af288f302e401f804b0be611e44e5842d158e26724e5c94f1a2211e623c8915129e144c29389cb1059251e3ed89470f59272e3f0894b0f6524263ed82bf0f5924162958cb30dad12261178155035511e64238ad7007e012c2fa85f3129e0b7400d89150b4611e420784e5081224240c389050c1e122446f852b1339122648481870ab2122436d49058c8e272c464448985ba226c3198253094a074c4ed8891105a003c3f08bff093e10ec4054479807e012c2f9894f14f62b5c01f804b0bea17cc00d84790c1e122223cc4790db6253a23ccad7007e012c2fa85f3129e0b7400d89150a56226c3198253121224140c38c570932074c23c89db0c112b5e025884894f7237c53d852b085a02e422e8ac7892225f250cc4e50995122632385a30ce61224482c5a30ab2191c48e8904922b253c01f804b0bea2b1c168891502da24c419686db0c6222243198a1900e6364421a800e9433038450c8cf2958f0b441968d271135268e36d8d3100f222224aecc831231253e4a7884e92af1e3c1a4494f807e21140258849109a0fac42349459a4e00ba48bc3eb109106660cc8cde90e70acc4a7410b8212042c143479790660fac41b468b8652349a1c7c4e517d909ae2ac86a304d609b41d385210e4a1df4345838f0e1d1e4e5478ce50e1d1d163138be08097012c427468b873e12cc351826d04d61c3a32ac751007a003c0f78bfe8c3b08c417d44b78a4e24a2251c4b70d45012e49e804a85eb202c12f87e083eb2ffc00741678c3a15c40ff86ca8097212c01f884505ea2b742518167009617bc2d181f5108e1b9c19c85a30ab224742aa868b122e19520fac8470dce0ce448b81f50d17360c1e884df1216021c0c38b9a8cab202c3a287e083eb327c0fa851314b6347c36642f58946059c02585a30caa217c2ac891d0d161b8c37386450672298400780e9163a327c17a468b886a257407085290a1d19562518167007e012c2f786e30dce191419c88730caa0bd62f7825905ea132c27882dd196a0df405f84d085eb189c2168c8b08ba182417a868b1b8d19560628ae316422832251c84b02ce00fc02585ef0ce2168c56384a30ca91d1612f830914b6))) (q (q (ReplayFast.packedGroup 6 0x21344228847122e213a0f6c847109a07b4499884e889b1e5c41741ed889a04c4422882d1016211c0f687e082631c2c06282d50d86142c28488f111aa04c2478c083050e235621688c68107014c081808282630a1c05f8d2b02620e02226c70b089922ce35087a191660a1a30dcbab0c1513b622d84ec889b0314226825905be140e2818113021a0e1a281ca0d0a7213b6229869a889b03143d08513089a140c17084ec8a071b0c27484ed9ab628146858946889b1e8406286a90042113417089e8889b1aa428186c309da235429c85f719ee113432e85110c3625dc4ee80c291ab050c089811107020e1c0618d4b04a22af23d0c0c50a060b543618c550f4213a400e888d141a14e42fb8a41092a0f9c20a488d865623523d0c2d50a06144c01084ed198e00ac313844d0bee3224119860b0a22186c0048977186e0cdc061830300b2256c3d047d9908a223440e47a18d9a20da2d1c8290d1a229a163c215050903160628c7f018a1a94163880f10c226ec3fd833f0f423482163c0c50d4a03144ce85e70bca0b1c3d085a318b91d8e1e887688e271c4c3b146bd855e23c235dc8650c8e21b2340c0391a3519be22d864288e305f455542c7858e1a9406242c7933a1e8406286a90bce17940108c3f0d7a1aec3ec82c708e216140ba8c89086610b4337802f006e003c085807301be2fc405280568cdf19bc3404a03874a20a24cec84d133a03144e6c6a5109d26ee35480c4933b1e84499c91710891e863d0884691971aa46dd48b580fa0b6c2738b6a914b0b54463828502b2232a44fc151001d1e8606287a10d5217ac40e85ed111b15643e587f710fb0f4463d47a1818a177c42247119b0e201a37dc52713751bde15787e88c37142464785108b9f019c44640c5818a212a2c5c17b16f515e62938974894b201c68584bc885f00e4005842f01d61442082c9f50a16084c082802e818b031401f840f8e02119a1aec443152507b62ac804a820319ac51340c5818a07b42f48101007e19b433586450b460d7442f8815007a1f5408a818b0d5a1bb437b88010b9e099415b818f114a2cac2ca833b07aa1cd21aec0c503da17a4080803f0cda19ac61f83270d5a1bb401e835d0b0a2eac66888910c1610b4207817502fa003c01780e500e6142c02b81131265103e536880b11621f820f6c0c5020207b442643e38d5a20020f6cc3f007e19ac33683270bf20f943ce803d06ba16140b7800f01ca142c28981ec86bb183c59685fd0d92036c289850c83db00fc1ad8c3f064e17e40e386cd0d920c0c3078c0f0b0a05bc0e68c8906fa10b45e14101909a00fc06286ad020217a41ae8c3f03da144c40585090a16300421683e3006e34ac6de860f0af22d2469b87e087c71a0459680db007907b636486cd0c1e0c0c30286070d021614216843503ca07b401b87831b7a00bc0078073050e015c16980a486bb00e401d84330c0a2cb46b488868203031401f832707c631c40628c3f06ba040401b86810c1e260463c8b2c820330fc19385f9007e0f8c1f2879d007a103c284850b085a36f45968601020204146b3440f8bf2093461f85f30a72043408381131ace0df42888601181d0f8e01d8433039e183430281f30c5a00341bac49d07c628821aec0c5187e0d741ba849b12e90dd661f849b159a142c207840306e9126e2948c9f165a363c555435d86ba03141938c3f0bf2126c1f284a5038e327a252c50b12ea0dd606d8b2d0f4226746cd435d818a30fc01c8975193e073e219878e838f05e455540c5909a031419385f5007e168c35681c7108e073c32286f70cd619b4405803d022a0d742898849108a3004285850911f6308c072860302b2061c37d435d8b461b34364897906060c2c186861b105e1f8c4ad835d00b207341ba41cf864e073c0e3c03f064e162c43e866d007a1bdc06285f5094a144c600850b0a12039406d8127085a180c007802f04a636cc0e38384894b1b341818dab05a212941bf461b8c8a156461186110c36163c3fe872507aa1c4243ec03f064e162c0628c710df9162e01c858b0a4a19ac135c433146904ae09581350191031601f86ed018a00fc135885f10ae15643568dd490e70254439468b85a2357a135c327018a073e2fa803f0b4613cc35681cf0a161424216884704d6277429b82d10d1509ae13587518ab2211231ac2d1050d09ae405863504d61fe46e5882e84d72bac67589730c2205645a48d3704d61f7a31acd1518da1ff20e7c5130d9a0c0c2f98539039e29522f9c42d113d12960e68284818b213401f83270bea17cc31a8c7101890726129837c818b1bb406281c91802142c3c4812701ca036c216800f005e366c0f48db304a6085c0e3837c8393144c64f85250f1e10d445a86cd0606094c01b84a50c0e003c5d58d3d1b5503162c58513193e1e3c21a83e7039222d406241c98a4a126464f82530a261b341818db9041600f46b3823b174a072461a468386b600f231ac327007e19ac2198635146a19ee22d85088c6b10cc01f866b0c090d9633183590df90c9e193803f0d060d9433d875086cb18d41b24751864e1a0c01f86590c462f546bd86070af607c401e86ff86c223ac00743658dfe0d92341c03f0d060c9c2f0854f0a9a21f432c862314061d443038da1160e08e40f94683807e1a0c43e898a92ef049c01e435d8706) (ReplayFast.packedGroup 6 0x134499c6ad0fed06de355854d07ca1e74352847710262134336854f1476183c6d081b688ef153c2a6893288cb1aac42343f1840a1a520dbc00f15021342026c5b307a2137c0db894907e22bc402680950d3a119423b4b1f8b5a16cc411425584aa05dc0ee4aab8e021bea331c6630e0609444d74aa384aa077410a869495270b5c5eb481f8fca0c2442f48138e022a8a2ddc5c5103d15de2dd8854843321942dc8856837b094c1be81bd043102e62bb80b88d7b215443487d310261ffc35e87e887bf0f7c01e4a8197fa132a4cdc14113351f162df85c10f8928c6262805693d72c7c19044098a9a19ac204424783ca091c11d49df80e2133a15ac091031e0ad249ec43518c519a6334860c885f14442848107085d24de0f586290c0d24d62ce86949237107456e43df87be21fa48bc707189523563538232915b07bc48d48a583d62cb430547ed803e07723a2c25d18791bfe2c182150afd1b4e51b8da88cfb219c30888588cab019413e461d805600a432145c9856225a22d7c7070da6312a29cc24f0a07067c0ed441d8c3a0bfa1e4c24f03b50c8620c841708a2126217bc5af10b61f3c2e4882085e711641e442338d4a211c4168233108a156411988450d66012c20e8a3105e60c8417b8503030224d440e802d1149140e16a8317050e28c45bd808305fe0bdc148441d908e20b43548233093e1f844228bbf0fed0dc612e86a285ef24f438582590bda0b7c4f58503115a30040078cc503e205ac3148a9285e71a941198c7f0d8508ce359804b126e0dc4518831705aa08cc354870b155605f40ba857b0dfe188c17b800f05e61952119c6a506e20b54359804b062e0a1c518817d062e08cc58b802f0a6e0d441a781111b850dc61b886b30096177c2bd86ff0c4619f42c08539083a1e0c59583b1196a2ffc01e800f06a22f6a29cc70b0bbe096448b89410d350dc6352882d0d66012c1198cb506e221846978d2086e31acc0258233196a2c5c1b886a9067214e43f688030fae09745404539867234821b8c6b300961aa449b8745046632d458b8351069e06ac46a880306e200f429d85388e8b07c40b789df0e8a2ea246ac9370d66012c46a853b046632d458b8351069e00f429cc4330a71277e3168be08e8b2cb465a8c728a73142428880e10a710dc616f85e71a122cc43de89df00360dc217bc3b505ee2d8a134c2690e2d0c860f88b6b19ea196c01e80e705fe1d1419042f381d200e45c78b9b05062ffc50782f2973703a402b8a4b15b92e3e037809900ad2dae32e81ef19e923ae1b0803c889b113441848bd8c8619bc45e42f381d23314475851105e610b46ae4b2b8c6e270a584c02902fa2312119c62d085a08cc4be8dcf1aee108c584851094f30c845ef828702fa01e401749df8bca277a3eec585017216021e9c3d30fb9005e3908725002e057c0dc4905812630aa37fc5df02b5118623089050da90d861b086fe944b34944fdc6ff126700f444cc93301d2226237fc0e712fe00dc2a786ff086a060a499c66d03de29e421a860c91971b9c37183390c8a29822e7c5cf04ed1f6604a8da2889b113441c47118ab231b2025c04b109504c61688bd6825b17a45eb404b809604c429d812d0d4a232c430412d92661a94098812d13f517de13287f6825b1aa4388812d02621a942ab853b144a2be42fb412d8e221c2c16a8131027204b43548381070a0cac46387d90bbe18e42bf83bb1a72115c3c447d984b204c429d8a2516f61f62512c49f137f228c3fb47118d4a1aa441c81310a761c443734933826214ec3ed89330fce1a944b587ec92671a9450285ed13d510f602489be8097212c595804b108e14ec13785590d4a10f440b880d0dc6191c4998810887b1a942ac843d13f714ec42788d592d6212221ec26f087a17ac4f58a04887b14ec137843d0bbe2352499c5df126527ae38582df04b228942ab813913d526be34c89af0d25012e4fd88310096203a4fdcb2b1016012c35289fb0a7620cc4b5883893f714ec5b58807171e1eb45bd89fa971f2cc435487ee96f70b842748b6896d7012c4164b5388aa12625a1c25302f22772595c13110952c8603384bc963b2bac5e942958b660a5256bc01b15ad02ee07280ba836b172c0da46d38da6278a57cc32b192513fe25084fe95c30a6404a809319f52b760748c6a95af13946d740bb820202ea568c34f1b3d1b4e3698cca959b063c64b4ac78b4e309a55ec26f171d18862a6862095570d3c6e44a93805a37721d1c5bb07452456294891494f319b453c4a7b84be365a523cd5918010d9638183649483149c2654a27858a24c2510c4c917c527a61c98bb0895f085c25749dd85ba31424ddc64910f115ee311857a8f2f010c20645b78c5615fc2d8c7970b010a0631582810b0104c663f81308b5f16c42db85af0fa116c641185b10f8926760f6817b12ef07740ec824d035504c6354880b108e04c44bb495582f62d4a4a3c4ab12a907b60ba8bdc826303140f6894705aa04c444686390a72115c2bf49478d52251a1b8c37103b5251e4058847128e25de352884f0fee2a4442442e389d20b8a4a3c1ed018a1a94499c6230afe23546ba89178e162e5c12c84050d35235646a841d8c4615fc2c08d39083923c6037828691ab188c2bf85811a7205e40b78c888f2f34e430dc2330c3507b635281ec8d87)) (q (ReplayFast.packedGroup 6 0x1aac1dc83af073207140ab8361001e1ab40e1802903820794040816a83cb013403a83af02ae003c35681c506c203ac35586a505c90706431885510d218440e0416b8772070c06283bd10de0e640db81e50c8a0fc40c38ad51a26144c0b582f7881613320b5c16b05ed0fc6611884485ef094c0eb41c383860f0a172c0c5077a21bc1dc839909ca24544f5802f00361af40db81e50c8a0b9402c8c330a26126c2ac87bf0ae6058c63289d5146e1f42172c9a705ca0fc43f142e594da269c2ac87bf0ae609e4632830913a90796558860f19421f8c40686d310ad055e0f281c50d4a013403a83bd07720ebc007803d0d5a32ec336820f0c0e22540178145042208540ab8db5120e0b941be41e5809a01d41dc8915005e139435283bd038a03ac3558399144a03140f241c5955603ae3528075073201341de83af0d5632e4075854f0a9a3264336800f1b42183c0e281c083cb27ac00d803d0d5a1af46d3860f038b06dc65087e3101a2d2442b41c190c621544d0885c81d715345124075809a1a9403a80eb193e149429386ab03ca07040e2800b00ee131406286ff0af21a4417b866b05010bde24c83e705ed1a4603b868a8af312bc64d44c59132102456e41c5809a07940e0807501d61aac2938525193e144c3528691018a11c437f84990d8e19142bc8411098a07122bcc86f079615e20e2c6ff0f3a105417b800f02ee07a414481c502ad15e637985790ea2163a2bcc85110b618442bc46f390ae243c42f46c7993e14a468b800f07ce05c40f48411112a2532348c52706eb22641ba4621839e00f20f2c0eb03ca149c2a5c51315a9126e429880d146e215a23bc4771b5228dc3ed87ad0fde24245fc44778f761fac40082bf17f1079603a80eb03ca149c1ba4471807210cc63143f1901a215c1848db686eb102447541e58d56149464f804d007600dc44c866d09320314356849b06ea0794005878f014a0f9c2828a310821079601d803711320dd40f2866d009a1a9449e800f1b420f9c10882f706b2354a1bac0c5009a1394267841100e224f41f340eb80ea3004284850b085a0dd44e582a3005e03ac00786ab035305c40f48a3f035103ae01b889901d50dd603a83f1009901d603a8249993219b43d2407588ee01343558075071e272c15184d11b2210d42168c5706ea00bc238854f0a9a013435282f7007a003c0f28bba841f00ac0148a350c8610d46d84075993211dc2688d91085a10d402686a50dde1ab437c854b049201d4107802e8493134426584e504922ef400781090b520b941c045a98bd232f22a5c6f90dde19b4355847709a236441ba8c57085a10d402684cb09ca32e42a7854d0d4a0bdc2a58075049a295c0178383042e369a2bdc5fb16c21ea22a5c4cb09ca13445578249001e00a445e8da088cb174437f442f85ba28b21f8ca1915bd0e8e0ba858486eb0e5452441b7836e217a18fc3db072d0bde2fa8bce8493132c5d984d08477160434a822917550136352804d1095083e5968da6836f216c3f2880f1b322142026c1b70d561a940268659064e08ec10782490c4615ec0ad8b091422377c6de83c2841f00e406d8529193e14945068ab1092e1a54102820f041a22444b7800e85032ac401d8433085e003c3048077175635aa11dc04d0cb21aac352832704760a040db82490072036c2948c9f0a4a283424b83f10c0d036e60085090a1610b406d8a0d1b350a06311857b1282160430386951756093c3c14249809a1884026823b0d561a9419381b70cb209242948525141a125c3818690849330046c08974847706dc32c8105926e0d22026c6ab020a1a9402682f710de0b445ec404d820a1a940db82490d56031411d8375050200f435681150dbe119440e84f3063e01341cc89570b0501363fb8849101609945758a9b009a118c245854b0f1a1e443c587270e3e2c7418680f506760bb218fc8490962202c575884507a218444b983a30d960c3429142818d4a06dc08282490d5603144268527050230046c08554849304140db8349063e00b41a98b16820b092408286ab036e1bcc37d884d103a191406284b109e628ec42482f50fc229542d4860f0d8e185c30c88450b02148c0ac80fd04f91bee35581b70492204a379c24906ea04140db823b007a213440587e10da72d244bc860f0a261814600850b085a366a1bac1b70d56221c219842f0a4a0dd2082c6ab036e031429386fb0a1630042848105085a036c44486ed1b3509260db8349005a0d4c18c8b16847706dc3558899047609242898c9f1b4e183c01b80c5020a1bca2bcc6c910bd09260db866d113200dc01d8c010a12142c4ba842d0da636f211dc81d036e2aac40f8b1f109a21243368359113215e42898c9f0492369c0f2862f047628dc0c3890d101915e63368899006e00ec0db8c010a12142c2168dbd0c1e28ea082c5270af230046c083bf020a2ada40fc6ab036e2264409c0c510b61f944078aab0d5a217c40f87fb16922e84307861102b2160442841b78d4a06dc42546638abe2c120dbc6a50d56153c2a681b7064e198c01e41b78a9e153401e81b710391b4e22c8bb7165a15f403f8d36836f14ec35284651132204c426866d036e2a042aa8513193e140436481e50c1e18220dbc54f0a9a00f440e853b08ca11dc409884d0cda202c54081b70a26126c3694a818732) (ReplayFast.packedGroup 6 0x124420a42e39a3a0eec4c740b585c6177405a804c85c702d416e828705c6012c2728303065a0d8e426833d98b61b32171c01b05ba02d41b0833d05c60a3419686c286c3162c2f4899c867b09642f789dd05c705ec05a82dd12621b0c2f7804c854b0aa40ed837d054a06aa154c03b006e09340ed890706f908de16e801b1436106420b814308a206a646380d1005d02de053816d03360762026c2dd00360a1c5eb893105121a2c0b680b703b60964126836706f20ddc4f08c2f018608dc026803d03521ac404d800f07b2339a0d4c01b05ba0a1c05b81db06ee030c1268bd712621a2c144816d04b20d9c1bc89e1185e08dc026803d0d5a029c00581a914922e1a026c86f010e027404c81370d62003c02586fd19ce19141e586f318b62e0c026423785ba0a1c00d80b703b60ddc061824d051205b43458237007a026419e800e846f0f7433385a0816f0b74144816d050e0c5c3458931003606ec05b82e30186286c15482370d5606842cd859f19ce003c1ac8363007a0e14248870d082a116452f423785ba0a240b68364816f0b7414481bb02da0a1c1958329062e1a2c5eb801b02820da41bd89e1016e2b5c1ba83610076067c11b86b10096154c37e4361957200f42488361082a120c44a436191d20d821bac2dd050e0cac19483171572166c44a40b7803602dc1ba81a10b3e00f4248841886eb0aa40d5803b046e27bc19083e70016029a1b2c2dd050e0ca418b8ab90656006c06182a9035608dc44a41a985ba0d641438329062e2f5c00d8259049a0de41bb803d13c230bc248841503520d8622c8c8886b302640a089d8867b0f6c673433b857e098c62243378ba215fa193c5e509c631f217bc07f05b6139c64e80ca85cb0cb438386d6853b0d1c43942819072280c42c41c58ba62c6a0c9c7ad0e8a1f6a08ac61716b104060a08aa6818b355419b404d906e20cc4b9882e8097013408080c50d56012a06dc5cf0975031608080c501b604543358433039e1834238800903e5045635680c50d060134080840f109a036c06286ab105a211c12b849f10161fdc01e81571092099408a86a30abe158408c81930c96071208ccaeb02322c720c9c2650ede0f4c4a381c50e1e064c19d80930539095e381898a82ab05540d2410186a6095c3358101110e12bc2f98b1684af27ec06d8461137a1bc4660425193ba092e0a881aa84931ca43928717038a024c585424781aa0bba107c17b05ae0a120f2c25d1709075e0ac87dc838b1cc43878093173905ae0e0886302d6214a0e0c5bd16061f4a06fc0df10c6214c2df882281bf037c2bb8824836f20b44408844835323a462b80e509f2104206fc5b90b75031602686ab018a226402540c581b60d94279804d01b6103c3558899105a06a406288470d5a2134424821b0dbe127c2d6880b0fee2bac13280df0d46157c2b081c1036e0adc15982b90f961f8454987b28383192423183d5173a19dc2ca8093031e1c4a0dbc26515c20cf460541a98352127c3558899108e1ab440588450e221fda0d4c0db009a20bc1b2804d0d5620c444c8807081e20dc01b80db1066184447d89730d962d240ac851306061a3c3ef4157908e16b442440eb918a05e401740e598ae338a06dc54f0a9a00f435680db11321aac10d853b108e1fdc405826501bf127c3518561150a1f644b040db809a20b205cc62b156e02e42c240bd908e16cc40e40bb963e20842e2885a80eb211c41689651039015e4ad882c809b015c32c804d0d4a01d405d8529193e283438180bc8177221c06f80bb00ae196406d803c81bf015c1b280bb8d4a013402b80750176326205ec2570d2502ee02b8703009a11b432c825106b202ec34c8529174e134420284cc81772834017824b0d2502061c180bd06fd01d62eb832680af013403a83bd0772020402b86ab01be32e41ba80c501d602ec0ab803901ca142c5c784c313d61a4400e4157807a28ac3358281193d02ee0268075077a0ee404080df00ae32e405d80eb8382190a06fc04d00ea015c355808107720ebc06f80eb001e06a40e140eb80ea020402b80df02ae00f206fc04d075e0ee45558157077a00dc44c866d001e36843218217042a2ebc14584c90a15015e040804d00ea0ee42a6854f01d601dc01e866d0d5a06dc6558a4b00ae141c06f802f14ca070610b821512dd06de64f85010af22992075cc99009a01d41d783b9010203ac2a7854d077a19b40078da10492190c1088217041e1bbc37c838f028a0e0a075c6ef12b902060db80eb038a02041ba81d70cd6070401e41d7836e071407581d71456188464f41d781d602041ba81c181ca152c28541b78d4a01d41cc804d077a071407586ab01020dd40e083b9036e02ec3078ca1108902ee05d8da7078507160758081009a01d41dc85270a16037c44480ba82d717043e840eb8d5a01d41cc804d077a1534040854f007a226465c86a501d61aac43781c1036e19b40048359108a32840b5860f193e14046df416b87320ef40db84f31942156448e816b0bf61f9c30887ea82d70e641de8ca10ab215cc100815902d612c43f08163038a09340eb818708ee111c183852283af0ee41d7824703ae365417b41c58faa18443e8416b902220546d6880c81d701342a680810a9e00f433687a519550206075808102af102423840818d4a013403a83bd01d6))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec22283a50c3d0736001804309fe13ec234841e839306dc25d41bd893e20b20ddc68d009606a20d5cb73097e209c1d288568353127c4e3418581ae34d20c1ccb305f504d627389de82571b5c36c8633136904063098c1c81cb05f401740b798b6213205acb370c3d026609b80b2810b20e434684be81030f6c1d8841480db00bc31f89c280a3006c16e8367009a096467489dd007a05040288029042a081c1098179037a0e1c095813509ca030c0428c8d00da16741ff8aa280db105433f860680a3006c026825905ba33a44ee819d00a20504017818500da227c1ed83b1082a02040808387026a043c06140818d0a0cda036c2dd00da0d62028c02b005a12540c283bb0c7224d420a404d85ba006c028824d009a17741b38c69016a00bc040825919d2277404c803d0282030c03780b707b6227a04cc49506ca197c22c869481030204272824d016a00bc028804d00360b742ee8367013201bc1ac803d05c627641ee836501ca11640c181db03520c5c55c8609003601342ee82dd06ce026403783590cce00f20d4c2dd11e202620c1c377050d026612680b5005e013416e801b0bba31a404c818307b6003a0c1c04d05ba006c2ee8c69001e020400d804d0bba13944c780e5063d02d602685dd0391013604084e5009a0b7405a8930817f10ac30240b580b20cb4416849f17ee268a026c08109ca13a416e801b009a0f2c05f8361035209646278187109602d4097c845025b169c42340bf810201341fd84030796139427482dd003601bc05f818310e204b40b68283001e0f6401e812f03b609641b4804b0e1a0e0409c8351148d04be0dd8237035504b627482dd003607644ee818704b221bc05ac84712162112026c04d0bd22a4a026c081009a02fc037824d025a02d401d84e509d20b7400d812f039a076c0cc89dd02a21ab414180b70e1a2562026c08109ca13a416e801b06c204bc026424d80a20b7403c814313b104b616e812d00a2006c16e8141018600dc04084e509d204bc0e689dd03320a0c11bc3571335073612c81a986d2012c361419985ba006c12881da816b020427284e905ba006c05a806f007a0d840d4824d033204be2f7812e833300f405981db189a08bc0cc84950d2a116420a419986d2039433d8608816b02042748199016a00fc01e818380a2006c16e80c3049a0aa414189dc816b0204272818300360b7405a808109ca014405b8369133a2d1c01e40b785ba006c12a80b7005d066600d82dd016a020427280bf06c206a40cc83690bde02da0ccc0b309ca13a400d803f016e039400783ad0a12114c20a40b78036125420a8099875a003a040c05105ba006c063809900fa02040cc80b7054a08dc119803f03990a960cc8051085e050400d82dd0bba0d9c01e4237830607363ac84170642114412a802e816f014400d82dd018e01bc05b842f0282066405a808100fa026400783db072a07340c18051085e006c16e80c700de02640cc8141016a003c1ed8395007a2d1c126875912ee076c0bb8c4d045e00bc22a8608839b08cc01f850918b21d620ccc1cd016e006c16e8051018e01f404c8199046600fc11b8253005e12442128d7f083508de0e6805100360b74063807d046600fc037809903b627740a8800f02ee0f64673802e839b026400d85dd07ba1064248802f039305dc12989dc83330204028801b05ba031c037807d03060664549836883330b7400d82590926076c4ee841902a20f6400741838bd217bc1b440b78102014400d82dd018e01f405b8a630bd217bc2ee85f1025f00fc1b440b780a210bc0a080b2816b05b40cc803c8167154c0258556810302cc0288099085e0cb4040837314150206028842f00360b74063806f00fa0264152800f02820f6401e8b47049a0f6c19680810e021c1c35840b380360b7402880c700de01f404c82a5001e0cb4059802f02ee3412059c3ad082e104c2f7849116a6114c36d409b88b614d204cc2dd00f201560a18a1a80a302dc16e80510136026405a8079016601541968d57039a0a9c1be405580a2026411b80b70be200fc2f785e9010e1ab402a40b580a2026411b80b70be200fc2f785e9144e0da204cc0b50131014605a8051013301f4267838f08ae1a2a028c237016e17c401f85ef0bd202d416e801b00a22fc4059893106d101562268a6912c100fe025803e80a302dc2f480550bde08dc05a82dd003600e401b8099026a050409b8a1b00f20724016805107fa10041f38395025e116c0068c89030623d4299412f826a0724511845d11120da2028c135039217bc2f4812f00a20eb4209845308aa11245118369065a1b6a097c135039217a42f782a5025e104c62b845314460da2097c2a5001a23a449d8a23025e34b21b4c849109a211462d8972854b05b41968d04825f0c0c1b140b7846e02d416e801b016e00e404e8141133a30bc097800d18a504be05a82dd016e050450d8079046e027400d80390eb204bc09a8051054a25dc20b817705060e54017845505f6186a05bc04d046e02d416e801b00de01e405980b700a20a9420b83d9007a029c1268502854b01441d688c7005e094c1524237816a0b7400d85dd06ce0da401e83dd046e01bc5f743698bba0b7400d8c69016a026409a8141001e286c1ed80790832105c22881c9918e07240174367834209340ed436587ba) (q (ReplayFast.packedGroup 6 0x1452259c01b10e9126e2a08499812a2582241c40b0c461a94424883b108e0a94427422d870e08b41c0440b965a120c24c849b0466102c4e5807f0afa133435f828889371a9c24cc4990d5e18ac4268623165a120c24c860f009618ac36583030e1a0b1424d810b1a420ce41c044998932012c35844998222212c24c849b8096213a24cc0e9101612643fb82b9056e120c311860f0d960c0c3d982190f9512663fb860f0c461b2428986cb0606120c5968265067e220c5b388fd140208dc42484791059120e31580e90c1e1f843ca884c88f31cc408c447783da01cc1434139827200f2238ca45114104e665d866881d304440748b2d0c1e1b2c07083030c1e2dc409c8981083b2cbc20e803c822318ac42640e9965a038407483ff0226142a074cb2d01c22384317862b1aa203a400784af0222246a074cd510866144408380e9005e108c007446d893e23e2171c111136a149c03b820705c5105e34e86c9096615ba192cc2d08b61b5a116c22d19a10bde15b818b159a31ec04a869d0d3e34fc5628a010e690b6e1e583b3072d04d603e82db00420bdc09a88b5077e2ca44968288826b105c16d84e712e204a409a80a6853f01f414f412b82560c9444b89b50da9100e1a9838085cb17b416f8b970e160964271824b007626ba158c7b305621fda0e4c66b1b99036e35484030392036c2f585ed08da18ec17244038392036c2ea863b10610b9641788190f8e1fcc2ac887c83931c14172846d01b617ac20184b10391100e35480db0bd617542f684710d3a129c40d87c90fea21f441f42e58a2629f206dc62501b5064e3f78193100d0abe1ad8382813f027c007423d88061eda06dc7050daa1b5c11e84ed0a5614bc17281a90d4a29a435483030a2611b44f1825901b6216441c8d8d16f6168a06dc6a9134e1a9c23b87e510622b4c42887cf055e036c4ad44778d5211dc3f187cd101a1fe41578a9e88ef1aa44d38994847b1c1411e44718d4e1c1425b823288db177c38282d886470c8c5bb82ff00a6040c17144698bc22caa231caf91201102622d8408817308a417c40b58c562a5405c80b481371b6404d86d688c304e405940b5816a1b6a039c073001d0fe61fc8d0088bb020c1434455890a02ca228c0e50509113e1c08387045a096a226c8bb08ae063a09bc481026e00f2224c2cf19b910be30d8584884b181c23f860a8843181c306844f086d105e27382db00fa031a209c3d113d910466148b74881f235429987070d4e278c22d831d19920ce41a982df0a6a04341c38259108e213c424864714d21baa205c529046510265e885db020e00ba202c31d122e278c38385af0c623322201c2331062252c289891719e1100612e85c8828b042c0a243ff83e20bfa1fec7f707cf291440543df8abe2a2a1e2c3bd0b510e5659682f38b0215fc0be88f284330b4431a806f078a0f9c31a8059054601340c28385165a0bcc30783951872085433785990d4e183410c87891b2207bc1ef421982b208640d4882d097e2dcc1fe43e78c6a01bc151804d030a0e1459682f305a20f9c14243fd935a20f21f3c21502da190c007844f072d0f16142816d001d08c6642823116290866434882710ae20dc10c8ab2870b00ac014832b00f233b43214185830a0e14444439390d62e2c420418585a20e4c19682d1050e06141518cd3178d0e4e4988073111106163678701065a0a8c16886af050e0a14041821502da0e4c287850b089e0f1423e8a4b005e10d401e8185001d0e4e5348d8d0dce0ce447a88a1067e1fda1b4c7fd05721ee2151c3d50c620f5422c845b0546263c22782d10c1e0f9c1818317072606740b6828907f61aac6c886af06d10fee2ec825903a90e4e1f3831706060f5422c898f08b6113c168800f063e0e4c03e8283003e1abc1fd85d916710fee30786ab1b220da6365886510ae2004421886d1b061ba41b443e785a20a1c142807702da003c1ea845905a22ca4227831f08b60f9c26543f181222e2a1f3c6a709e10f561688a5d118e25121d6c6c919450e4e16882870d1612bc22c84d0870b00ac592894e854f061c153437b8cae189c34a84490c090dde01b81f3196a0d441c1424b8bda139c354801f0496076a1bac8350a2e21021b9c6610cbe00f21b4c9b7094e14fc5c48b8b06ae2fd443c4367905e16e44194365840a096a0d2c15103490d8664f838e86b3327c23c43578dc6089c37343218bd2244a16cc62b0daa15fc22b8b22852f116426540c58e0e0312105c4cb099a116429b415383d626d2062c3230db2054c062852711a9054e19186d9052e00245058029173d031619186d70db2116c14b8ba3041626d401780c50222054c16c42e3864632dc5f242978646235a14ac27b04ee03ec101876c84c31a7c13082630e2e2a2439a86530b21063e31587148317063c15b85b50b221a7c14d82970242157c2ca818b052a02440498b270e1e2bd400342a982ba12b4351425191a616b4253894907a226242a08250854f176421042a58a7e25aa139c02903d63242125c24b03b9094604988b90b2a164c3258aa0849b018c25e423780fe2f1205ac45705163554264853480d312bc089858508ae0e4c5d6802e808b0b44260400389422dd436484bb040603ec22287250e3a009c3a187770f3208dc001806904e602d435140038006011460642378942) (ReplayFast.packedGroup 6 0x195406a874b0ea602ac435833f013d02ae12f830904fa1b3407e8b4903f60bbc0218ad9023a011c28b80d50e922694067806b109e1abc5608ac3108d01ae15987f6808f097c184827d169207ec1778043019a2b6408e805b0d9a03f430781d700b226943628047057a0acc15f87cb00d61cf43a380d509e61fdc05b85e30b0215fc0b783b71ac612343d9404784be0c2413e8b4903f60bbc0218ad90d9a03f44d280cf056221ac41a833f008e01ac39b8767013f2af4161404783ae2d24307805b0562264412f8ad9019e21ac19f87ff06820c2413e81fb05de010c066811d008e01644d282ad01520aec00f87d30552178c357816f0afe14e442e83b70d4615842af887b1ac6117c04f803c808f016c12f830904fa1b3407e85131692183c0eb8059134a052c15884b5008e02ac0fd8ad905de047427b80d50e961cfc03580a9057e0aec41a88410fa6163c567891309e102ae2b18afc80b7097c184827d0d9a03f45a48447134a033c158805b096a011c0a7806b057e02ac42a8b130a4613cc1c9414f86121b345a48447019e097c39e87430e8e1c7458981fb15b22164177834309ee035202dc25f061209f436680fd1692111c4d282b10d46053c15f805b10aa2cdc4f9414f84be1a8c5a4830904fa1b3407e8447134a052c06782b104de087c42a8859138235bc0fd8ad90d5e0bbc42880430ac2157c38c871b0e9a1d0c3b0814f16ea01aa10fc3090d9a03f45a4844704be2c4c2d2871d0e5a1d343a18761066a103428b85a883af21240a5c0cf05620c2412f8b490d9a2ba422382790962052c28e81d7134a09f4393871d0e5a1d0c3b08335057e21ac47b8ac11711075e0a58309019e2ba43668b49088e14743968761043e13dc3aa825f04de1a8c5f583f28297033c1378beb0296091c5a4861106121b3457485ba82970b9c13782b1019e2d24307861106121b3428982790962111c574825f1082215469d83210a9e16040eb8159159e09f407e871d0e5a1d0c3b0814b066909e61588279019e20d408c872f0e8e25b4435837506121b345a4825f157a16bc13e84b500be16a4351814f05d909e61ba80cf1692184457483090d9a091c13c8839157a16ee2d780f514f6087c0a48b6f0ebd16be5a4861106121b342238ae904be1c74396833d0e9a1d543b086a302d2087c02785ae84f3091c5a4861106121b342238ae904be25b408c872d0e8e1cbc3aa821f0b5209e415e8169000216be0a486f48b5325b418486cd1692097c25a805f0d46035408e85a8848f0c2406786cd1692111c574825f04de269413e82bf01fa1c7439687290e9a1d0c3b08335096a017c35185a9029e34cc3578b8110c1053e1a08343029e091a2d4cb91124616bc0a7437586120ac406786cd1692111c574825f09e62dd428e837510721c7439687290e861d8455e838d134a09f415f8334871b0c24366851d1692111c12f838d0b5107de0fb8b90843f0c2412f82ed14f6087c0fb45a9867a1a8a273c5e317cd0e2e23e89e90b090aa62f18259059607720a5c0a909e1033e025883b00960ac418486cd10960aa442286c5016e033c1598932819f0c24366851d09622d24223825f119e09e4100872d0e521d8439f838d0d460cf40a588b107320ef440e8335081a004c1c580ce871b13dc256814914f50e2e1c6838a8553012c41d82b10612097c5a486cd1626111c425851d0e521ab43fb82b317422f04154433d84021d041f942b1939a0cf418485a90b76211427389a515961f2c2f686a909fe0ac2273c15902c6139c3e545bb8b520cf42ef86a909fe1fdc3d9833f143d16a62d48d99109116be01880d48b530c243668b49088e183c19e84b104be1a9c423884510922ba400285e70b02056413e80fd054a148a19ec8d506120cf2273cb970bda0b7c12c84e709c61fb22d1c5d917cd075e02c81d704f90fce2b48b008717172c1f9438987120e2a2cfc51d0d99167640182b70fad166e289895e8b27039c455458f8bb200fa2bbc5770fb9162e3c480b30a1115f62e8803e8af315745e640698c56235c16c8a950daa01a42f4893e8347068c0ea457782de05e40178dd1078515ae1dd841a8aaf2eac01d89e888ff181c305847f086d0f8601d83e08a631aec42f44d98cae181a20ec41d01ce22ba264c30f15ce2c62116c32d045a0a1219ac06b00021e5a199c335136a0ccc264433589b218fc03f83351789136629884d90b0a0a0c36d453189a213661df84d8899326d40be828b136a05f4298863f099216122a0c51d0e51136e32589ba811f129c2a0808f09b5000e28b8002844b164c112858e85930b2459440c780e2031a1d2c4a1074a2e321fdc16d07f50dce1b986948aa7152460a435586aa35ca09ec725020205942ba4117822e04f22a7c5d3007d15360ae85728a97176412c853382361a52138c5590d4623ec13886ca8a4315ac59e451582421b9a281c15102fd10060ac840089ff139c54144c382ba130c2d244f98a4e3442126c521049913b628f898312bd13a652d8ac71125000e0018b72898b098c02f827a89871a7435084a289831fe42dc87fc81af027c06b8d6281db012c6e740778cae2942007c077001d037606e800e81af035c00740e381c6003a038c071001d01be037800e80a7014c007400b801603b2051c00b0145002600480ec814f002405344b78942))) (q (ReplayFast.packedGroup 6 0xec40ad40db8d4a00445348a770d521a9c40e88471a0601d43d9821b0269031638c874c813705bc38380db00221a9442786a7029e191457d8a7d02e2103c18e80c5080a09cc1a7809b157e096c0868849070e191c170823c82e31a940088a6914ee0f9c427416f8e0e29dc352884f06720cfc05e880a829f1a940088a690dd6213a082c9e7106103b629789b511be190436b40538dc6213a008c6a7046600442718105064e1a9463f80ed029e28144058cb502de1334029841d155e17ac27f416f8d4e08cc00884e3020a03b4352814f140a202c65a8593162e0d3c01e8339109e327c4c981ce829f31fc353823300220c9c352821b0d85041629288fe81db1a9463f86a70466004419384e305aa2da4361401180221a9c119840b0fba03b464f85ab16fe162c216802f020a01fc0ba814f1ba202641e141058d4e08cc008840b01da327c5bf858b085a16ac3ee816f005e1a940bf8d7506920384230897e81db004420587dd0d4a05e40be820702e6084c44881f51ae9004635382330d4a1aa400880ed0cb60f94082802d0c52125c0b8858b1886182c6ce880b0c36122410482050386008450288b5051628843ce800e838717b434d86b903a905c600880ed195a1914352884f0c0605c40738999060105c6076864514ee1a940b8884e820b00440768cad0d4e08cc53b86a5109e327c3c4842d0c06084401781c319fa14ec1f340ed80221a9c11980ed020a327c114858b0a1218141ac81fb149d08a6008810519ee1a9c1198c9f14ee1a9442780ed10160cfc5718211139601ec47386c0820b18a43c786070236081434b86b50d2903b63538233020a24dc3d28cf701c2143c20e810f0421004600886a70d4a1b0a029c6a704661a94114802d085a322c66280ed0b16290c24084591186134443f805284531a9435387a3069e0d4401e826b08663382008c6a70466036c29380110d6e290457180ed0a1e18cc105421b85ca2e5c16f82590cba138c125421189a213342718ae283f700345db416f8aee05e40b780990a0e00bc6c98d6283bf1f1454687cc83af0f4417b41a98fee05c6441880a829716d442d40e98942265205cc04d05a602e402581f701d20cb410840e98fee02e40fb83e901d202a4025867102950336381804b05a60c5c4728353019a28540a0800b001201bc14340e9809621240748170834708a41b24171909a012c05b826f105a1b343648115048503a61b18265016e06a442686c915d60c3430b80270eee075c41640cd862e100a05cc0b9019a0d841948c24819b02e43fb81fb05a6213c0b880e90606231c18b842d019a20b436681df04ca2052066c5131016099419f8a4505da14ec066850c81d320b412f8247188e1acc23689b7093e0fa425f83990886099c132880b0b26086c0d1857d01d215fa10dc21b068a0d5c01e86e50a7610cc32288c31aa1068e39a81a3073e2112133c46d136e127c5a28b8507121cc438f88790eea1dec1d58abb0ab2024c1eb425f8a2620b4123c8b303bf2d9c5a2884d08da13b436686c90f0233e20ebc4bb0ace0e2422283aa82e307ec3fb80b9109e0cb423380f30a261b3c44d8171105a0cb427982d311662d9c5a2880b067e220c3c388fd0c8a1cac303874d03be01220b8cb0f03d605c444881f481e70cb457c84f4817302e40fb80f30ce202a40a5870915f2026a0a5c84d105a000c41d40f386060c5c19680b70d9a213c6c18ca281731fdc05c8329184a0b4c0eb814b041a1cea05cc7f7009a03cc0eb814b062e096c1a780b8829729a4169814b065a24c402c807909ea144c02b41d794d20ff4427414b8d661c344278a450dce0ce41bf8303062e052a079c4e500fa075c488404985d60bc4079804884872d2c65342118e02026c36b814308c608420fdc1fb043f0adc3fb4211870e0844227420182fa0a120fdc04d0f9507de272807d184a231c0ebc3b9099d068e1338268829f37446b1414b900e20545ba880882931ed44a887f881b307c40f580e301b210ac017412b8bde2f9a08ec8830fed03d6308884481ab147c53840cf863a030205ec31d1896102436b40ab81ba00ba04fc17b00d70cb4686405b8c461362027c21d0485011e205857d122500c6070841c802304ac3cd4001819e213c0d180ab008e05640a582b10612097c5a486cd0c1e080422381d70002147407a8307013e29ec15687cb02920964035883b0b1e07744ee814f0022207405e81fb108a05a42c3875507321d6c5bc400196920c243668447008e080412f871d0e9a00140d6833d0d46016c018800102920bac177834301a900c60238b4904020c2436684470e5a1d8438e874d04be103402780d5006204740fb41fb840215a420686a30ec212ac254871a8157052c158830904be02ac43187b9157a016c5a681fa8157068c00281ad0156016c18486c50d9a02dc25881fb0f6102ae0238159015613cc0d183091692011c10f88450ada091c48f87b2848f07ec3d7421f8962068c27987b303f72d2418486cd088e011c100825f057e27fc29141a38562212a0a7c2cb034502ae31187dc813f011c5a4820106121b34223814b13b60af418389c080b7011c5a4820106121b34223838d0a81011e12f830904fa052c5a486cd088e03f402d85631382097c184827d0d9a03f45a489a5019e0ac40fd8ad905de047402180470a2e) (q (ReplayFast.packedGroup 6 0x6ae25081aa81b330c406c42b18e020ac2187c02911490c262798534801313cc004400b89e6002a183c4f3086d0c06279855085ef143c41d42f18a1620ea177c9e510750bb6280883a85d7149441d42e58a5220ea171c52d10750b86282883a81c3038441d40e781ce20ea16fc52710750b5e214883a85ab14ac41d42cf886620ea163c43510750b0e216883a82371a7c08d4145856605120e6c517039907d62f781f485770c2c6664217842e0b1a075c5e301d507a62e581e880a31774028419f8bae067a158c32d064907c62f48b42815707c405542a98982095a152c04b109d0a861b3823c82af055c11a42978b8e08d2149c39107f109f6284883a84f3143441d426b8a2220ea0c0c991077a139451e8638816f00bc0398d370d160602008c011016d05ae008816a81bf004406f41c180220702134c0110aa9099e0088d2884bf0044275425b802213ba12bc0110ffd092e0088862849300443864247802221a2121c01109e108f60088834847700443f4423980221ac2119c0110bf107b60088854820700442fa40a7802221ba025c1ed014e012c41d88450d5a1aac3fb8847094e156408183710fc1040e32c893706a6298405388e503f603640818a0c83db029c025883b0d5a1aac42387f7108a030c405411b8ab6157412440c384ca265a029c3d100a5029e05382330cb2188c61886050156012c1a9870309ce239412b83cd0715029e053823d0cb2188c30282330096030c2f0811b03da2eac2c2844b1a72095c38186ad160e0dac19c802f14ba1ecc3fb8a1f0fc107b632c86230c0a012c11980c30bc2046c11c40c38c46030a053c6590c461814119804b014e1784061c5810aae056a053c6590c461814119811b047619643118605023608f411985e30042095c38186ad047207b4583836b0d2e2eac0f9836f0b0a029c0648d39098e030a11ec6590c461814119804b08fa02cc4f4835e846b004442542338c4635c206cc0d90c0d08c6211803c845f139463e422b809620ea114c45b052d0896243803c8437281c01741cb964e098c0e542138d3a2cfa108c6db02a7054c17c4197832e0122106c7010c56235c46f88bb077610ba076c70101da1c0446c42078a661812102c345181107ee18b828b050e0b440c040c1865a03020e7c64711ee0f444938d490b29072e25586a2828b09745a240d98c0a02ae0f781eb01b200f42138431015504a60418cd8806f0b141aa837d028a04a401b82ab0d5e05420b8c8ef02e1043e4768478820f0bec4e78d8a818f156432884e880ab139402a80c70282073a052c0fb0625020647c873109da1c92023c5d11226183c02383c50c562cb40408d931892029419c86ab020d029604085d11226011c59680a50c4618ac1de8c7d09c6160c355870d021d02062e889130c460ef418f85fd0101043e1e28d93189204340874081808e17441de858307b602040df85a0821f0e040e58382820f144c29483ac814b043c2578c48808f174448986230ba2244c31585d118fa139400e808109c60ef42328583122607ec0ba86ab072a18b4386807f09a212bc0868107050e358c10280470d5e068c1bb80a4840b0a8411a822b070502061de85d11226020418f847316a507ee2e88c7d09ca00741de84650b06140c5438783001a011e2e88c7d09c60ef4489804703f616841ee842083f7199c5a98599082907d612c837b07a906562ac890b044a06520f6c35b04ad07a61608aac834f00d43b2411f86fa1a1c1c040f187fe0bec17f81eb0461034e20f811e8087010c07880d281c7038c17d4155845e05520a8c151034d019e02f8067111d076e08d860880630cb4415803103b6341c4da81eb19820c8c1b682e31261076e415862b111218c452e807f07aa0db45bb829117c900c6293803109e906a615f87b2807f32e431d8849109e06a4423896b19722bec5348845007e076a0d4c8470ec6207203dca990351015603d8054830b0cb40c286da83b718ac55b857f077e0edc46f84f908fe27d410389b483b30af459a405585ba01520cfc3dd09261062063c01b059e031c01e819f03b200bc1dc841b08a6132a0e7c09d0965031e00d82cf039e00bc23a83af03b2066c24680c683b3076410681da839f0ee4248841a8387193443c417f82f628bc46340b3807600dc05940d180fa26d436880d082e7108c1f240d185ae03420b8c00f099905be46f89f481cb0394687415f87aa0b441df84d6829f057c1878ba081b705b452c40bd81fe148a05bca6d0fa61bdc3ff409b82ea2c3a04ac70106a602f2029c29309b9004604d884d0d4a004453980db094e213c5618a7700a609745348663016e025404983570e6a04d65aa8716816f014c5398a7704ba036c25380b7132a1a940088a69094e2114193881d07a21382095c1e9005d02de35280110d4e02dc5348074816f004406d84a714ee1a9453480b716f6228a05bc011013602dc42489730136004405b86a7025620c442885e509062fca095c6a5109e212415280da80a7014c06dc0111075014e352884f0d4e1f8406d8a990d4a0044534805281b71a940088a69109e04ac06d86e28257026c42640db8022026c06d82d516d2138c05b8963026a191406d82d50e160a140a78bfb0c1e04ac1488606829f036c16a8b6909c620b209ac0db05aa17ac23481ed1612231c0178adb00e6) (ReplayFast.packedGroup 6 0x207425b8773036a0e6c1208189111d064e3fb8c95108e2a640d988dd0ede09041a3839c80cb04f40798a05002e18ac032819306a20b5440581b9871a0b3c187419393ea060c181819280cb005c315813d01e628143d987e1105a202c03284a117ee341a09ec017066603cc50287f70f66202c0488b8b044903ce00b813d01e5061603689f4823b18ac190835b007d03ce00b87f70f661f8408e80f302ad04763fb825d0f66005c3158a1d053a03cc1b888471532094c13e8d070ede150c1ef8513136a1cd4416889d0e2d03ce31585d306b62adc200882c802f212400b884480af19145da4017802e03cc357806b02b2289c02c832d108e2a642ac888b0c1e1b6c2898057176a0b7a080c34d16a103ce42280170fc2034440586af108e15643b4896b09a610ea068c031014714fc4b5822080630d343ae8cc116a207bc05580e701c200f4444802f0c0a121410440179092211405180310172005c3fb880b103a024c15b87cb01a220b41b88883030a191428989a905f90346415803f01a20612049c7f710160994049403184e6005e00b8848804b191c0c54017908a028c08e8017004a0aca00bc11d002e028a012caf9161e22241488395169d005e2dc82e701521b143fb87cb004a1f8412e8163002e193448186730c260a52012c7cb017203cc0188b0f103a144c2e1882c802f28742dc86c504ba0a740b181d90e622e8407d876b062a07f40808025037219e455283ef002d04763fb831d0146047405c803104fa207441689a30942144c453411d943a1f8412e829d11ee21e413e8213157629aa051c7f7023a1e9c05187b316b6202a051c2ff01460c0429f81ea86030474051839085ff0dbc180839303d70c7420e818305c60b5401781eb19820bfc1b6845c87270dbc08e8391908a1fdc41687b30fc223343e5430186de232c373833906022214660808303f50dbe0a9822585be060a0a9c7f712f61eca08ec84906de054c112853f0239065e5488a670f0e099419f819686e31fdc4058a91108d0dbe1fe8153844a0b440a989310106221419c8b8904f90896159836f04490c06180882c86df054c416830104f90dae12282f101ce00f2180c4a1056621143fb87b30fc222dc12e8b4112d10476405811d0c8a191c42382fd85a20cb40c282e31a4e00ea13ec18305c60b54444802f03d60e4a0c1c31d0db613d41b582cf0c022cec5a8415382a60b7c051818304e70acc112c9a70127212442287f70126202a0c1c1850471054e11280a3863a028c16f818306e213d2051c0a3176a2e24322833904720c74530815309ea2d4417d80ab075e0372105cabb0add028e12180a3044a0b7c1054225976a2e2437083fc8417132c09dc4cd15c60d12051c243063a09f45da8b890602191419c827302a6084410584cb099a13d41148bb705fa2b8c084849d0722028c09d822484fb0c7416f818304f90c1651987ca845b0b4c116413d865a30ea02fc4bf027a017c59b41658a7e20cc5da8b89150a2584113846f02421e7a069c49b082a0ffc12e86a30986156c08d81650c2a09dc13d84c50aea0c1425c871706de1d2c3bf853d01a5024e5b38a4511061e1c0cc809309aa2bda1fcc25d07f216e45c28a1d0986156c39a87790e2e26140498b828427024c5c540c580862274062413587be04d2033c067042609ea082c1050d450dbe44e84a109760e7c2d280c50085093e02d824f1755010e25084bd008613ea104c2d506dd044e31586d511ae044c3038605041226e220fc62b0c0e18143c18d391529107648c82e305aa320220ac4a10a322c82207c4a1177d10365a28cae8807203c00287e4864f0c9c201440b8ba616da202c48b088e19e2201caf30ced0ffe2508a9c87f3152424c403b911200ea13fc273136a18ac36d830319660efc268805904fd0c1e23d830687e70b1c1d743e7908a16fc40e43e58586085417b42258bfe07bc112427d95ca09f21eecb8910cd0f5e12184cc86b726341ad83bf136a344213fc58502b209fa1d7c3af063d060e16f86db09ea18c4070836b08fa2cec0c1400d801a294c461802b060d07560e981d50bde007a1e6cc17001d0f1630d834505190f0e161860a876f03644424361862e01445ca8b3b06c10eb6163860487570b0c4be4395884a2cea1c9c425071904ce02882c319120bdc13e813302710e360f58c4316760b846eb438b859e2cea1c3c19d1961094e129831913f9070e5ca8c310c0a0b3c16382c3167600f465a80e28333193c0e140518cce066201dc3870c0900e6028803900750e263028937070f0b0c01743838a96181210ac0e7195a03620eec46d136e21e200dc01b0bde306c10a81dc8703122c33c43778a92043a1b0c36100790dd631c81430636047a1b9c00110150ace3fb823505661f821b8c0e105e10dbe161827c80db0cc40364199859e181201dc5ef04b200ec249837303310dae07082f686cf0af43e5422f8bd208ba1b2c2ef05e10d8e5e6879286c3039c17d429388d22c24663424f8ba619840d0824f0b421a54149857e86bf0edc2bf435b8ba6285a1a8c2e306a10d6624a856a86a30b5401740098016002403743498dae1b5416a88de868b09f46c282f6867b12b439443358c722642106c09504190c9e33a84410ced0c962a4851509bd0916167827c82371a7408d404f809e0912191c69f0a41)))) (q (q (ReplayFast.packedGroup 6 0x6e42788450132028c3f0806b1092000405986cb06061b242898b130d5e162401c84b10fee02f40a2844300360f9c40e803f16ba1a741e582a70181006e35787f704ba202c2ec803900361ecc454809106720a6c0c3865700da28344e983f30b4203846c98365115a04dc6b140c18aa623e46578879125624141054099908a212450280a30fc200e4258806b0166026205acb650f95026604c86cb0d922c4c05a8aa50f9502d622180bc8167183c32b81c31015028e05182a510cd028e2c484a70a7e2ed447c855306ae1e7a04fc0e3007902662e087ca812f0cfc5b3840c807f03fc2b8835d03fe148a01dc4a717122ed42a983cf044e1e7a01cc005007200fc0f6803b04ce092c0028247047a301c115403b804a00e401f803b047a08ec0f6824b000a091c4b68b13022a1c943578257093e09743518b370aca131202fc25d16ce287443c819912062bfa01dc005007e07b41238039049608f411d81150c221b244b6841700760c8c02f403f905a00fc4224067894204d201fc039007e01ac04a80670455025600286c2807f20b4422802500d600e4033822b007d019e28b8973109100fe03580390fc200fc03380de80d3088c0e8403380660874193406780720fa42c486af00d200fc58982a900ce0792034c00510ca21b4400846d07f100e6034823480371abc00d8038807f2c4c01f80678d3e019a034c845009601ac42780690fc20acc35788470ab206f402b4069905a21143f0806900d62c4c04a8067025a00fa04ac69f0d4204b401d40698fc201a40358b13170a019e34e855d00cd01b632b81c280d7001442640678ab6035403340698fc20974030c6af0fed006e12c82dd003500ee26186a3162625b401d40158b4e2b1c3288b1307a2015c25484ab12161a8419284e90e620fd454489f70e420afc00a405d964e0652013c4a90956009c39287770e1e0ea42a640578b4e2b1c3288b130d4616942a9825d04c62c9c27484dd032a025c0b182bd00c1010e0708a0d042900fe2618b1312da0e9c3928a8f0d4600ee1318b3304ea15ca018c5530101009635782b2800b08d401280c10009009611a8031007e00c431d8031007600c438480570566009442287cb0fee1f8441685c102c6097425184c30ab62c64025862509360c0c42780430dba14fc17385130189015e02e80c100ad00fe384802511ae00fc494405780ba033c3568043804a35d201fc44d11bd009602e805700ba18ec01280c1008601a401f882c80d3017401dc7090075010e02e80690e121894021834880d30b2c18e834d125d010e02e86af018201a4021882c80d318ec02ec0050469015e38485e305b1010e422884705ea03a201fc8450fc2211c20787f680770d2431e890106a224e2012c7090cae18942d14005806200ec0028701185a0ac411580250612043411686df03760074468860f0a2618ac355816b020600fc34f8d5502b215c4422403f84b6041425d839912a606da01dc00500620ac446882d10076085c017403b800a00c461682d1111900c60028031007600fc38082d9041a08ca01fc00500621ab415980ed0fc21c0446b809500d20c0c4d389d08077001401887010cca044a018c0050d5a1f8401888530ffa097401d885b0ab2001436f8cb903761a8a018c025056600143f0822b105a1284018403b8d560012018c8450fee20b42dc80d2804b32e4002c005109d005e169814300f2032a002c005004a0b4c196801713ea0ccc289803104020d42018c82d09421e82012c0250062005c01f80e71aea005c0128031007e00140f88351007500fe01f8031002e017401f80250062005c31580570d5e04f401dc62b0d5e27d446f832f06620b0c01d897d0d02115412240259092005c0188057134e18ac159803f000a010c5028d5b0f861f6c3f7805d00d627d4289806d004a100a036c337073228a2035c30311be09dc1dd8a9680bb015c20f85b70b2e08ca02bc62b03060d4416a81b88087010c0f885e902dd010e13e8042807f00c400b82df023a27d446f83bf0586063a018c84900ae00c450280d1101500c6159803100ae28143fb87e11016097450e854316ce1cac3a6882d007e005a02bc0a3002e18ac0188005105a015c0f885e90afe01b41cc859b13e9015e3f087f704ba00c441682b3002e150c50e8b6710f21d2401f804388160dc201fc62b05ce341c289853f008500c600b805d006218ac01f878300ae181a02ec031002e18ac5da8b890c8a1b8419c86070f062a541df88df04220ff2018c11d002d001602e8017000a00c404f8a2700d60b14041817502fa02d41a886af05ee0bc423e809901660d545be40e78eba040407080e70c7e341c1a882e103c6079c01e82ef07b2284a018c00500ba005c05a80311aea00c416586af01e617a455b817902df0d440c240f38c560d2400f80f313ea04f61a882e305aa071c69c83c10c0a25f43408485188209aa079c8df065e0de41e182c31572186c0e940b580ba1abc032ca991769018e0238242800b017400b862b023a0ccc01f8783000a0f0c16f816e807f2a541de86af007d001600b8333023a0c143f08005176a202c322827e80bb2124032832d002e27d402e835102fa02d202ec01700ca0cb44fa85130c5604f407987a70fee1ecc3e5882d052e28742508543097612f41cc805d00c62a540ac8193066e) (q (ReplayFast.packedGroup 6 0x213c40580190b4e15640b38ac7105a06f401240198b4e01b452d855902ce011c307800100da15642d38651158e296c1f582c5000e13a439a871f061a1c8c3c286cd091e144c07e80f900ae006440e841304d1006600083e9071e1ecc05680b1010e022c00c82ab035a015202bc33906aa1b9c29d824480ab061c5b689b3028e2c9a027c04116ea02945b940478b4e15640b386c90d96328418680bd073e1c9420b8362808309bc000403386322822000c001046900c63dc83dd094e14fc04783f111f20d5c49540258f0200c2000c00100d5006e36480118a2e20b2000c0110d560002008c011009e0aca008c7e1004a000400d884f0066013c42487f70f662ba412e8a1d053a23dc4ff872b10f21d3c0088727022e20b430b8b99008e1b2402c8243159100ce01280010036213c0548033009e21243fb87cb052e2ba412e8a1d053a27e447b872b10f21d0c0088727105a185c02386c9103a110c21f840507ee06c40d7827b008230aa027c6af000100ce0128001109e06b401986af10921fdc40e8ae904ba287414e85c511ee27dc01a88790eca1c9c0278617070100ce01280010036213c02386af105a21243fb8011143a077200ac3df04a10046574811512da1c9a003c54906861b9a000c06b000e0094008857b002a1f84423884902ae1fdc3e58d130f660974000814f1aca27dc14d808d01120d2c4b3876f0abe1c5c39486170d9210fc65f4015800e00442bd80150ac600940d6803304561f84423884902ae1fdc3d9803f04ba0f7c4fb8ae90e5a1ca4393875500aa05a419d871680ab06443b7829b011a136a019c7e1004a213c00380110af62a64423884902ae1fdc3d9876f04ba024450e8b5f053627142c681ca80231ab43f08025109e0a3c0038055060a28140088ae91a422a6442381570f961ecc371854707a61524130892b13ee087411181e90065015600381a9035a0094427828f002200045748d211532211c0ab86e30072151c2a483e91256088c01985910d3e27da008c0251091001e0358055004a001c00887e1108e21243fb87cb1a2609746b28001053604841a5818a800f1ab402a8a6f004a213c02a8a05051e1f8454c88471092055c3e586e311ba15242a3892b047e06340038ae907a616541f6826113ee00ca02ac06b00ae1f84115805505660054012884710921fdc01f825d13ee0f7c574872900ce20b411782511039019e28b889d00cd015e11c80558d5a1f840358025109e0a3c0d6805506e60b9c54c88471092055c4b580390a92151c1f4822f15d23484416892b12da00ca02ac025012900e669086e3108e0494424881d00d2073a012c081004a012c11a87e101020afc3d98081055a0acc1b3803900ae015412f80710c46178c12c834d040e32b404e8141089203240df858080e300e402b808105660d9c02a812c80af0204159803900d60d9c02a83670bc619c41b9882d016604dc0ad4055830203742f182590c46056c1af8581021a0efc246807102f203ac5a381f301ae32b40ed815c807302041b382bf056600e402b80550f65015e427806b0ce200040b7880f104200ec02b416f9016015c0b1cc19103901562f7805482bb188c65686948103012c04040538b66014a067c0d31832033a09ec1a1079104de1dd83b1196a2ee408980e1080e0bba096c5e30c4616c40ad410d8bc626aa040c081109e04b403587e10ce20434059882c821b04342c48671008e00ec40e412d821a02040968137027904b6040810d027a04340238259025904f602d8783155104de32b86230386093c554412d8b9a195c09b409f8c8a062a040c84f025a0434338813d105a211c3f0806b037a02cc04087f70c46027a040c55312da08140f284c9010102ce28b894b0005027e1a6809f008619145dc86e3058602ca04fc04312fe181c3028389075a07bc167831b013d051629d80f1808609ac16780f0827b1f841b9806a825b08d4427812d140a202c09e8847103a1f2c60c81d700ae1fda09ec733021904de3118206825b08e4096810c81bb0d3416585e306ea26ac1af848d00e2358c2bf80dd077e03aa096c2590bc6188c0ad89ab06be0efc48980eb1b26035c6568206823b24dc10d4113869a0be2086c01504690016002861c820700142984101800a0e12079c005035503b60028d8281d3001412440e7800a2002071c0050f750356002886481a7001442f40d1800a21b2067c005104d032e0028856818b00143ea40c1800a2052051c043018202661c582f6802b00544224057816a010c5dc40158036211c00280570ab200543f0822b094e026435140578b4e028c3f080390962015c42440a38096005603580a30fc2213c00a80388183010c69180b585d6189c1f24015896215642d38014816714ec13540a38036211a04cc25d07c5015e2ac8b130c2225cc13888fb0d960d740ae80ff067a02f200ac01513ee1a8402b401587d6296c589801480db009c02fc30d0b3d009e58885a70ab2194452d84e914ea2e4a00ac559002a009c02b401b8d56213c42280390fc2006c02f806b00da12c430889730d960c4457486110b7206b467f86af15fe19e43fb864f0c9a013c14e81a680db21143f0801b00d60704574805f007212c43088973016a02f4365405f80361f8403588450b7225cc01f851d15d21c9c357805f0fed00fe30b851b0d91) (ReplayFast.packedGroup 6 0x2834463894e805f000400b804700260ab405c805d04b6195c00082590bb20dec463802f007a0f6c2d081bf050900f612c85d906f601240418001118e030c142402f800209642ec837b118e020c674813d04aa067c55c803d005e04fc471805f07b6181c1e386850835017e20c868509b101760fa800080b3031415b80e680a3039c15c80e2809300040ce83fa808f1abc00bc01700d500860fb8000803b1edc15c87fa80331fcc15c87ae802f08e400b801d003202044278163108d0066422880b00be006200ec84f00020a3c00b8925035a211c422880b0ab2169c253853f0d461b9c561857904da0d0c1a0805c802f213c0008013055a0124038801713620004311806706562234143806500e5005e023804900e2007412f8021002d012602380130046011c6548049037a20b442388451016154c5768b11018d012600082c9053e0c0c46382910d96183c1e140478002004c1568925108e2114427880b0b4e2c4400380c715da20b4023800107aa0bac0248243027609a2024c00107aa0bac12c83b909a2014414181d503360124007405180020f5417583b909a20f34024c2d70689011e000804d05920a7c1ea8303065205b417586cb04d2183c5718c88806b087c3e540278fee0ae43d940238f960b043d94019908e009c427401380321aac009804701aa034406088ed011a039c076826514ce1e1c5b388fd0e5600d43a6876117120994024814d03c207e4011843c808f004c06880130ce2030400c85890d5e025c07340298002174c098401380321aac02c80610026213c07480d70052183c365880b103a212418585c511da2cb403487f7148a220c5338787067e099460181230e6a06643ab87490e72065c5ab80488053016406b884f00260064046880b0fee00a45ad87b28053000416981c501d2213c0488303008e00a40a1844e808f000402882d3038a011c01680550586113c0a081388123202c3fb8883067e09943228ab480c7000411580e900d20394175817109a201f403140598026018402c8018810b0ce43738d8c810700042e6813080b3173404e865700b62aa40ad8ab917560f842d04057900a201c1d2880c80270064355806100ae016400c80130b12020c06e405780321aac00080590026023402b80a50d960c0c0428c250121021600080a50d960c0c61280c8810702cc2a2808280af00642c4886700ae2042041c8390502301202cc0190d5619c400980610032162401dc81d0076213a02bc0970ff9004e115801300321abc049884e803f02f41ea40138456018400c80fd003e01643078a0d00ae03d4077806103be1b2c041881710b220e441487d70f7a200c18583a11286004c59880af0235020e33880190b121fdc04b880a80af000431388c7141a183c11582c5109e1b24289828700ae042408f40598002018400c80fd003e195c338822b0c0a181c1d686af05860a4446380eb0516016404180850032162405b853b05e2144c252809712b61fca042c281010902de03088a10032162423886e70dc60d5c3f887c10f560d0c53f879e803f0004030801905a2176412c837b118e041450686290216007c6748c691572230416380b68217253c00041058cae0e0a07ec0010cae03e407e8a0d00fe0b9457c83d681fb000405e8607075a0a4469b807f0256003a07cc0010cae0a8c1c140f595f2000204bc265012d03ae00088c705a60a3403780790255018603086ab003103262a280c881bb201c62f8bfa81af213c40585451091024640b885910ce1ef440184a712e600fc048826512f6137428e8b0b05322bac58640c98f5a0fc43f740c382ee02da05ec02d05d604ca059c16510cd02c6044801a814b317c308854510b102765848000811b1abc00c40618002006435780b910161ecc0308b5b109d018603080188117201c04685170c321b22043c7f304ca041200cc01900d500561328014803300040458087003208ac04e801b108e212440587b3105a2bac08c8617094209345ba8b730efa1ca41818059039a2fa42fb8134813b02740458019108e202c3d986ad0fee099401282b50f95027600c822b10161ab4423884501861fda047c003106502364088807022a013a045c08701160064115880b0d5a1fdc13288471092005440e408b8002006435680b8811303d44244053908a2074423855900a61fda043c04b00310206043801c80eb000404080b880a7129c029401980d60064427406580020b1c1e2403780020bcc2c2817b0465006601b880b1a420cfc3fb8065000200dc0748019058a01a40728b2d00aa0b0c30283a3199e1a0452184571a5609e201bc80b003200dc5c48bb5067e1b843fb80890002249400e8074811300045da8b890dc20b1452e80e508720efc04382690a261b3417484fd08d60aea043c001058a297419a4037847200041628019124a01c400e802104be188c00b89b100ce00a41958c8917d20b1c03940178002005c00080e50c720b1402a82c30746333c22b8344803b1784040825b003a0d640008081003a178416288c701ca343c23b83b1083611d401b857e8103000416285e1052501c600082c514ba18e407283bf05d62644134406d82961f42034c001058a00a4195810b12aa113a033c00101ca01560168b2d05863222023c001118e114201bc689006d00960af8000803301ac11c8845108e))) (q (q (ReplayFast.packedGroup 6 0x39c088809f01b1000e0028015001a00041158021000600fc003802b00120b9c00d80110c321b34012804f01ee03ec3d787f313ae02b200ac005000e008c0008353008e00840d1835300720054016805303921bb409382ae805b00545968409005900860258001800201aa006c009000e008c01587a68007000c41940018042003400380050002183c3168b2d0d9200c40708513013100a6014805b0b9a188c32b815502b6000430285a1142221dc1834031996a00c2019c2cd04060152018c2fb05f203843b8402b800e005400481290089000e00382e70a2e12845ba80030d920b34126844500490086002801f800e008c11c800700820054004803d00420d3466c815101420aaa002c00500d5002e025800700ae028c00a805101e20b941768076800b0014355800a803b1abc00c401380260e1a002c00b000a20b435780310033001c00480410002183c364851306d606f429d89be800b0014005800d8d5e0122002c0070016003400c801d0d92144c365830301d2213c0038009008200041b580050a76283c22a8a570dce28e44cf401d8016001c01b80008033183c000400d801a20b4018801c801b001c00a86710016162432b8041126e009c021802b0c1e2834364801f0a26006402680a3034a0034652803a805724dc0298c311676013400f811c804f017407c400b80b2001c005822b05ce005401c835313a600cc02685370872022436486cb004e14740ff802a80b3012c005c00b000e01460218238809300240a9853f109d010e00a8113052200f2005c00b008620b4018822a8087002c4168031003a0252018c51700621b2200ec0070012005402180f119b2007429d808480830d3c0f780468063128428b800705ce1b3425d8203088a013a005c007008205640058027908a2324423400b804e1844018822b094e001c00480150016012401a803906a600bc356804700a2052405582da806319c404a4027804e012c424402f805e0132013c009000e0b9c02c8027006219f2013c007004e183c00480150016012401a804d00a20ecc21580bf072e08e445f810680b3183c0038057002a002c0248035005e0134175805107562bbc1b583b31499015e00380b50069005e00b806c80ab03ec222802a80030d840004053876e0002028c3cd000101360fd80008093036c0004047969e0002022cbe90001010652c8000807b3434000403991ca0002007c00f000100de1518000806b0f54000402f808a0002016c237000100ae0208312804f248400040258082329a011c8db000100861628000803f01fc000401d910a000200cc28b0001005618b8000802705b4000400b85a20002004c001000e0c5c169800914f2026c1078287005601bc009822b019a23941a9800b169e05040d1837c80270064000801301a2001c00482d314f20c5c143809b00de0ed431b8075130e033c00a40138026006600082d3000e0c5c0048287013601bc53c820f005a03a42278ad1028208c200ac0010012001c18b807505a629e4143809b00de0ed431b89870002026c1698317050e29e403783b505ae05cc1cb4009800e005400c8009003a01aa004c00105a60c5c11588e506a62d3c14881a3051a0df403c81410011007600080150032001c68c80a901d2007c05c882d103a211400e8001008205ac00382e7074202541b0860f0d961b2455980ff062605843e5401f80020b4c18b834d06fe068c089401980d600040038d19105a005405480190456007600382e70036023c30b8619009d00660008015000e346400e80b10031007600a80948033000418b821906c1005603580138002001c0668d19015220b433880030002001c18b8043110a213c19c81450dcd001e00980070d5a00ba009c001000e08ac009801f0042005402880190942145c00e817b09760e644f8401580d60094014800100460134003801f004200940bd80a90456023c0458015073201242c24015894e009c5c687f3002a20c2013cc051031009600f80070456009406080cb01ce09944cb86ab01a5009600386ab00020134010801f000e08ac00982ad00ae129c043841101e50086012801d800e1aac00f80130046029c013801d00a20da46a185590c22004c02882ad0041009e000801f000e08ac02680528047012c003402180021b2c6108570803f1ab400340178b5a3352003c021003e005c00980231016167402c8027000e35b43e340278ffa0adc3e8402380d61abc0008027002e213c074806901ca2124011880b165a15141d5402388be005c42780211a42202c1a1810f1059001e47b8007021d0086009801f004601ac0008013055a007c00b802700fa0a240be8ccf01ae008401a800100c60efc48840218002005c00f8021004e03a442782331a42202c19f87f7059201a44e482f2804f007c009803d0d5e00d200fc037007201ac00b802701ae007a01cc01700d6213c40587f7067e291447e884906ee20b200fc0010546007a01bc6af004f004c02380270002011c00b80e9109e06b400982ad051e017c05d803d12aa01a44638243006e26c401c810301ae015201bc3bf045200da02fc001007a25542f4817e808f005c427804700f501260808b2c808f000400b804d0176213c0d6828f153200e201ec095002f005c023802f806a004a00bc013008e009c00b802f000209642ec810506f6) (ReplayFast.packedGroup 2 0x1abc00682a1000e0b9c0048b730a2e2dd401986c8801b001400080df000e000c0098035005e0ee4007842b063d001602580030d5e0124002801d0005002600c8002800b009c001c0050002000c02580168007000c0118006800b007c001c12f000300043558003002a034c0038001000a00e4011802b018a)) (q (ReplayFast.packedGroup 1 0xa5c0004003800e002400180290d5e000a004c005000205ac025800b00560124004400b800a00040b580030d5e01240054005800e008c00280010006) (ReplayFast.packedGroup 0 0x8d40358003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h43 h44 h48 h58 h59 h61 h64 h107 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4094 u32 32) u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4075,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),Z1831,(R u117 Z2736 117)⟩,⟨(R Z468 u66 66),Z1306,(R u71 Z2002 71),Z2896⟩,⟨(R u70 Z661 70),(R (R Z1480 u89 89) u125 125),Z2304,(R u96 Z3294 96)⟩,⟨(R Z894 u66 66),(R u96 Z1636 96),(R (R Z2589 u113 113) u122 122),Z3689⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4107,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R (R Z1876 u5 5) u53 53),(R Z2777 u53 53)⟩,⟨(R (R Z522 u67 67) u107 107),Z1356,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨(R u7 Z703 7),Z1513,Z2348,Z3351⟩,⟨Z931,Z1704,(R Z2643 u113 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4137,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1176,(R u6 Z1921 6),Z2797⟩,⟨Z569,Z1395,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3096⟩,⟨(R u96 Z771 96),Z1549,(R u43 Z2395 43),Z3415⟩,⟨Z981,(R Z1741 u66 66),Z2662,Z4033⟩⟩,⟨⟨⟨Z433,Z4157,Z433,Z433⟩,(R u57 Z1225 57),(R u7 Z1965 7),Z2839⟩,⟨Z616,(R u96 Z1420 96),(R (R (R u43 Z2196 43) u59 59) u171 171),Z3231⟩,⟨Z858,Z1576,(R u57 Z2503 57),Z3524⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z1794 u67 67) u107 107),Z2685,(R (R Z4055 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1839,(R (R u117 Z2750 117) u125 125)⟩,⟨Z477,(R (R Z1319 u89 89) u122 122),Z2011,Z2901⟩,⟨(R u70 Z670 70),Z1488,(R (R Z2323 u105 105) u125 125),(R u96 Z3305 96)⟩,⟨Z900,(R u1 Z1649 1),Z2594,Z3749⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4112,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),Z1883,(R u117 Z2783 117)⟩,⟨Z527,(R u123 Z1368 123),(R u57 (R u43 Z2078 43) 57),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R u71 Z717 71),(R u96 Z1518 96),Z2362,Z3375⟩,⟨(R Z949 u67 67),(R Z1715 u2 2),Z2650,Z4016⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4143 u48 48) u112 112),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1191 96),(R u70 Z1935 70),Z2812⟩,⟨Z578,Z1404,Z2161,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z798 1),(R Z1555 u32 32),(R u43 Z2401 43),Z3443⟩,⟨Z987,(R Z1745 u66 66),Z2666,Z4039⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4165,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1232 57),(R u7 Z1973 7),(R u117 Z2845 117)⟩,⟨Z625,Z1431,Z2269,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z868 u2 2),(R u96 Z1616 96),Z2548,Z3583⟩,⟨(R u117 Z1037 117),Z1799,Z2689,Z4060⟩⟩⟩,⟨⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u70 Z1099 70),Z1846,Z2764⟩,⟨(R u43 Z484 43),Z1334,Z2038,Z2906⟩,⟨(R u70 Z677 70),Z1500,(R (R Z2328 u105 105) u125 125),Z3318⟩,⟨Z913,(R u65 Z1670 65),(R (R Z2616 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4117,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u117 Z1890 117),(R u117 Z2787 117)⟩,⟨(R (R Z553 u44 44) u140 140),Z1378,Z2117,(R u123 (R Z3050 u107 107) 123)⟩,⟨(R u71 Z726 71),(R u96 Z1523 96),Z2374,Z3382⟩,⟨Z963,Z1722,Z2654,Z4023⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4147,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1198 96),(R u70 Z1944 70),Z2823⟩,⟨Z599,(R u96 Z1412 96),(R (R Z2168 u105 105) u122 122),Z3200⟩,⟨(R u65 Z821 65),(R u96 Z1563 96),(R (R Z2429 u107 107) u112 112),Z3488⟩,⟨Z996,(R u43 Z1754 43),Z2676,Z4044⟩⟩,⟨⟨Z451,Z1274,(R u7 Z1978 7),Z2859⟩,⟨(R u6 Z638 6),(R (R Z1454 u61 61) u157 157),(R (R Z2274 u107 107) u112 112),(R u123 Z3244 123)⟩,⟨Z876,(R u96 Z1622 96),(R (R Z2563 u58 58) u178 178),Z3611⟩,⟨(R u117 Z1048 117),(R (R Z1820 u44 44) u164 164),Z2693,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4102,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1105,Z1850,Z2768⟩,⟨Z501,(R (R Z1345 u59 59) u155 155),(R (R Z2061 u72 72) u112 112),Z2910⟩,⟨(R u7 Z695 7),(R u96 Z1509 96),Z2336,Z3323⟩,⟨Z925,Z1693,(R u123 Z2637 123),Z3817⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4122,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z1905,Z2792⟩,⟨Z562,Z1385,Z2135,(R u123 Z3085 123)⟩,⟨(R u71 Z732 71),Z1534,(R Z2381 u112 112),Z3388⟩,⟨(R Z977 u148 148),Z1730,Z2658,Z4028⟩⟩,⟨⟨⟨Z421,Z4152,Z421,Z421⟩,(R u96 Z1207 96),(R u70 Z1950 70),(R u117 Z2834 117)⟩,⟨Z609,Z1416,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R (R Z3207 u122 122) u125 125)⟩,⟨Z845,(R u96 Z1569 96),(R u57 Z2490 57),Z3505⟩,⟨Z1001,Z1773,Z2680,Z4048⟩⟩,⟨⟨Z459,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u6 Z648 6),(R (R Z1476 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),(R u123 Z3256 123)⟩,⟨Z884,(R u96 Z1628 96),Z2580,Z3645⟩,⟨(R u6 Z1065 6),Z1826,Z2698,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),Z1833,(R u117 Z2742 117)⟩,⟨(R Z469 u66 66),Z1312,(R u71 Z2003 71),Z2898⟩,⟨(R u70 Z664 70),Z1481,Z2306,(R u96 Z3299 96)⟩,⟨(R Z895 u66 66),(R u96 Z1637 96),(R (R Z2591 u113 113) u122 122),Z3694⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4109,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),Z1879,(R u117 Z2780 117)⟩,⟨(R (R Z524 u67 67) u107 107),(R u123 Z1358 123),(R u57 Z2072 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u7 Z704 7),Z1514,(R Z2351 u48 48),Z3353⟩,⟨Z933,Z1705,Z2647,Z3866⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4138,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1184 u8 8) u32 32),(R u6 Z1923 6),Z2805⟩,⟨Z574,(R Z1400 u32 32),Z2154,(R Z3104 u122 122)⟩,⟨(R u96 Z777 96),Z1550,Z2396,Z3417⟩,⟨Z984,(R Z1742 u66 66),Z2663,Z4034⟩⟩,⟨⟨⟨Z434,Z4162,Z434,Z434⟩,(R u57 Z1226 57),(R u7 Z1967 7),Z2841⟩,⟨Z618,Z1421,Z2263,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z860,Z1586,Z2541,Z3546⟩,⟨Z1032,(R (R Z1796 u67 67) u107 107),Z2686,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4082 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1840,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨(R u43 Z478 43),(R (R Z1320 u89 89) u122 122),Z2023,Z2902⟩,⟨(R u70 Z673 70),Z1490,(R (R Z2325 u105 105) u125 125),(R u96 Z3308 96)⟩,⟨Z902,(R u1 Z1650 1),Z2606,Z3750⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4114,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u117 Z1884 117),(R u117 Z2784 117)⟩,⟨Z530,(R Z1369 u89 89),(R u57 (R u43 Z2080 43) 57),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u71 Z720 71),(R u96 Z1519 96),Z2363,Z3376⟩,⟨(R Z950 u67 67),(R Z1716 u2 2),Z2651,Z4017⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4144 u48 48) u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1193,(R u70 Z1938 70),Z2813⟩,⟨Z579,(R u96 Z1406 96),(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z802 1),(R Z1558 u32 32),(R Z2406 u48 48),Z3445⟩,⟨Z988,Z1746,Z2667,(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4166,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1234 57),(R u7 Z1974 7),(R u117 Z2846 117)⟩,⟨(R Z627 u69 69),(R (R Z1450 u61 61) u157 157),(R (R Z2270 u107 107) u112 112),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z872,(R u96 Z1618 96),Z2551,Z3598⟩,⟨(R u117 Z1039 117),Z1800,Z2690,Z4061⟩⟩⟩,⟨⟨⟨⟨Z161,Z4087,Z161,Z161⟩,(R u70 Z1100 70),Z1847,Z2765⟩,⟨(R u43 Z490 43),Z1336,Z2043,Z2907⟩,⟨(R u70 Z679 70),(R Z1502 u32 32),Z2329,Z3319⟩,⟨Z916,(R u65 Z1673 65),(R (R Z2618 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4119,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R u117 Z1892 117),(R u117 Z2788 117)⟩,⟨Z554,Z1379,Z2122,Z3052⟩,⟨(R u71 Z727 71),Z1525,(R Z2376 u112 112),Z3384⟩,⟨(R Z973 u148 148),Z1724,Z2655,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4149,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1200 96),(R u70 Z1946 70),Z2824⟩,⟨(R Z601 u5 5),(R u96 Z1413 96),(R u43 Z2181 43),Z3204⟩,⟨(R u65 Z824 65),(R u96 Z1564 96),(R (R Z2430 u107 107) u112 112),Z3491⟩,⟨Z998,(R u43 Z1760 43),Z2677,Z4045⟩⟩,⟨⟨Z453,Z1275,(R u71 Z1988 71),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u6 Z641 6),Z1456,Z2276,Z3247⟩,⟨Z878,(R u96 Z1623 96),(R (R Z2565 u58 58) u178 178),Z3613⟩,⟨(R Z1051 u69 69),(R (R Z1823 u44 44) u164 164),Z2694,Z4066⟩⟩⟩,⟨⟨⟨⟨Z187,Z4104,Z187,Z187⟩,Z1110,Z1851,Z2770⟩,⟨Z503,(R (R Z1346 u59 59) u155 155),(R (R Z2062 u72 72) u112 112),Z2911⟩,⟨(R u7 Z697 7),(R u96 Z1510 96),Z2337,Z3325⟩,⟨Z926,Z1695,(R u123 Z2638 123),Z3818⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4132 u48 48) u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,(R u6 Z1915 6),Z2793⟩,⟨Z563,Z1389,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u123 Z3086 123)⟩,⟨Z735,Z1545,Z2382,Z3390⟩,⟨Z978,Z1731,Z2659,Z4030⟩⟩,⟨⟨⟨Z424,Z4154,Z424,Z424⟩,(R Z1212 u72 72),(R u70 Z1951 70),(R u117 Z2835 117)⟩,⟨Z610,Z1417,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R Z3209 u122 122) u125 125)⟩,⟨Z847,(R u96 Z1570 96),(R u57 Z2496 57),Z3517⟩,⟨Z1002,Z1775,Z2681,Z4049⟩⟩,⟨⟨Z460,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),Z2890⟩,⟨(R u6 Z650 6),(R (R Z1477 u89 89) u125 125),(R (R Z2299 u61 61) u173 173),Z3257⟩,⟨Z886,(R u96 Z1629 96),Z2583,Z3651⟩,⟨(R u6 Z1067 6),Z1827,Z2699,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4078,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1086 70),Z1836,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨(R Z472 u66 66),(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),Z2899⟩,⟨(R u70 Z667 70),Z1486,Z2311,Z3301⟩,⟨(R Z896 u66 66),(R u96 Z1638 96),(R (R Z2592 u113 113) u122 122),Z3696⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4110,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1129 7),Z1880,(R u117 Z2781 117)⟩,⟨(R (R Z525 u67 67) u107 107),Z1365,(R u57 Z2074 57),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u7 Z706 7),Z1516,Z2360,Z3372⟩,⟨(R Z945 u67 67),Z1707,Z2648,Z3868⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4140 u48 48) u112 112),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1189 u8 8) u32 32),(R u6 Z1924 6),Z2806⟩,⟨Z575,(R u96 Z1402 96),Z2156,Z3158⟩,⟨(R (R Z787 u72 72) u112 112),Z1552,Z2398,Z3427⟩,⟨Z985,(R Z1743 u66 66),Z2664,Z4036⟩⟩,⟨⟨⟨Z437,Z4163,Z437,Z437⟩,(R u57 Z1229 57),(R u7 Z1968 7),(R u117 Z2843 117)⟩,⟨Z619,Z1425,Z2264,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z863,(R u96 Z1614 96),Z2545,Z3550⟩,⟨(R u117 Z1034 117),(R (R Z1797 u67 67) u107 107),Z2687,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4083,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1841,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨Z480,(R Z1321 u122 122),(R (R Z2033 u8 8) u48 48),Z2903⟩,⟨(R u70 Z674 70),Z1491,(R Z2326 u125 125),(R Z3311 u112 112)⟩,⟨Z905,(R u1 Z1656 1),Z2610,Z3752⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4115 u48 48) u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u117 Z1886 117),(R u117 Z2785 117)⟩,⟨(R (R Z550 u44 44) u140 140),Z1375,(R u57 Z2081 57),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u71 Z721 71),(R u96 Z1520 96),Z2365,Z3378⟩,⟨Z951,Z1720,Z2652,Z4018⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4145 u48 48) u112 112),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1194 96),(R u70 Z1940 70),Z2814⟩,⟨Z580,(R u96 Z1407 96),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z804 1),(R u96 Z1561 96),Z2422,Z3446⟩,⟨Z990,(R u43 Z1748 43),Z2674,Z4041⟩⟩,⟨⟨⟨Z448,Z4167,Z448,Z448⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u117 Z2847 117)⟩,⟨(R Z628 u69 69),(R (R Z1451 u61 61) u157 157),(R (R Z2271 u107 107) u112 112),(R u123 Z3242 123)⟩,⟨Z873,(R u96 Z1620 96),Z2560,Z3602⟩,⟨(R u117 Z1043 117),Z1806,Z2691,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4088,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),Z1848,Z2766⟩,⟨(R u43 Z493 43),Z1339,Z2049,Z2908⟩,⟨Z686,(R Z1505 u32 32),Z2334,Z3320⟩,⟨(R Z919 u3 3),(R u65 Z1679 65),(R (R Z2619 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4120,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),(R u117 Z1895 117),Z2790⟩,⟨Z557,Z1383,Z2124,(R u123 Z3083 123)⟩,⟨(R u71 Z729 71),Z1526,(R Z2377 u112 112),Z3385⟩,⟨(R Z975 u148 148),Z1725,Z2656,Z4025⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4150,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u70 Z1947 70),(R Z2829 u53 53)⟩,⟨(R Z602 u5 5),(R u96 Z1414 96),(R u43 Z2183 43),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z830 65),(R u96 Z1565 96),(R (R Z2431 u107 107) u112 112),Z3495⟩,⟨Z999,(R u43 Z1763 43),Z2678,Z4046⟩⟩,⟨⟨Z454,Z1277,(R u71 Z1991 71),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u6 Z642 6),Z1462,Z2280,(R u123 Z3254 123)⟩,⟨Z880,(R u96 Z1624 96),(R (R Z2567 u58 58) u178 178),Z3632⟩,⟨Z1057,(R (R Z1824 u44 44) u164 164),Z2695,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4105 u48 48) u112 112),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),Z1852,Z2771⟩,⟨Z506,(R (R Z1348 u59 59) u155 155),(R (R Z2063 u72 72) u112 112),(R u57 Z2926 57)⟩,⟨(R u7 Z700 7),(R u96 Z1511 96),Z2339,Z3327⟩,⟨Z928,Z1698,Z2639,Z3823⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4133,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,(R u6 Z1918 6),Z2794⟩,⟨Z565,Z1390,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u123 Z3087 123)⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z1546,(R u43 Z2393 43),Z3412⟩,⟨Z979,Z1733,Z2660,Z4031⟩⟩,⟨⟨⟨Z425,Z4155,Z425,Z425⟩,(R u57 Z1220 57),Z1952,(R u117 Z2836 117)⟩,⟨Z612,(R u96 Z1418 96),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨Z854,Z1572,(R u57 Z2497 57),Z3519⟩,⟨Z1003,Z1778,Z2683,Z4051⟩⟩,⟨⟨Z463,(R (R Z1294 u58 58) u154 154),(R u71 Z1999 71),Z2892⟩,⟨(R u6 Z651 6),(R Z1478 u125 125),(R (R Z2300 u61 61) u173 173),(R Z3261 u125 125)⟩,⟨Z889,(R u96 Z1634 96),Z2586,Z3661⟩,⟨(R u6 Z1071 6),Z1828,(R u117 Z2729 117),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4079,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),Z1837,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨Z474,(R (R Z1318 u89 89) u122 122),Z2005,Z2900⟩,⟨(R u70 Z668 70),Z1487,Z2317,(R u96 Z3303 96)⟩,⟨Z898,(R u96 Z1639 96),(R Z2593 u122 122),Z3746⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4111,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1130 7),(R u117 Z1881 117),(R u117 Z2782 117)⟩,⟨(R (R Z526 u67 67) u107 107),(R u123 Z1367 123),(R u57 (R u43 Z2076 43) 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u71 Z714 71),Z1517,Z2361,Z3373⟩,⟨(R Z947 u67 67),Z1710,Z2649,Z4015⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4141 u48 48) u112 112),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1190,(R u6 Z1925 6),Z2811⟩,⟨Z577,Z1403,Z2158,Z3178⟩,⟨Z792,Z1553,(R u43 Z2399 43),Z3441⟩,⟨Z986,(R Z1744 u66 66),Z2665,Z4037⟩⟩,⟨⟨⟨Z440,Z4164,Z440,Z440⟩,(R u57 Z1231 57),(R u7 Z1971 7),(R u117 Z2844 117)⟩,⟨Z622,Z1428,Z2265,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z866 u2 2),(R u96 Z1615 96),Z2547,Z3582⟩,⟨Z1035,(R (R Z1798 u67 67) u107 107),Z2688,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4084,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1097 70),Z1842,Z2753⟩,⟨(R u43 Z481 43),Z1322,(R (R Z2035 u8 8) u48 48),Z2904⟩,⟨(R u70 Z676 70),Z1499,(R (R Z2327 u105 105) u125 125),Z3317⟩,⟨Z907,(R Z1661 u161 161),(R (R Z2615 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4116,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),Z1889,(R u117 Z2786 117)⟩,⟨(R (R Z552 u44 44) u140 140),Z1377,(R u57 Z2083 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨(R u71 Z723 71),(R u96 Z1522 96),Z2372,Z3380⟩,⟨Z957,Z1721,Z2653,Z4021⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4146 u48 48) u112 112),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1196,(R u70 Z1941 70),Z2815⟩,⟨Z590,Z1409,(R (R Z2167 u105 105) u122 122),Z3198⟩,⟨(R u1 Z811 1),(R u96 Z1562 96),Z2424,Z3472⟩,⟨Z992,(R u43 Z1751 43),Z2675,Z4042⟩⟩,⟨⟨Z450,Z1269,(R u7 Z1977 7),Z2857⟩,⟨Z633,(R (R Z1453 u61 61) u157 157),(R (R Z2272 u107 107) u112 112),(R u123 Z3243 123)⟩,⟨Z875,(R u96 Z1621 96),(R (R Z2562 u58 58) u178 178),Z3610⟩,⟨(R u117 Z1045 117),Z1812,Z2692,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4089,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),Z1849,Z2767⟩,⟨(R Z495 u3 3),(R (R Z1344 u59 59) u155 155),(R (R Z2059 u72 72) u112 112),Z2909⟩,⟨(R u7 Z694 7),(R u96 Z1508 96),Z2335,Z3321⟩,⟨(R Z921 u3 3),(R (R Z1687 u105 105) u113 113),(R u123 Z2625 123),Z3816⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4121,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2791⟩,⟨Z560,Z1384,Z2126,(R u123 Z3084 123)⟩,⟨(R u71 Z730 71),Z1532,(R Z2378 u112 112),Z3386⟩,⟨(R Z976 u148 148),Z1727,Z2657,Z4026⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4151,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u96 Z1204 96),(R u70 Z1949 70),(R u117 Z2833 117)⟩,⟨Z607,Z1415,(R u43 Z2188 43),(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1566 96),(R (R Z2433 u107 107) u112 112),Z3501⟩,⟨Z1000,(R Z1769 u3 3),Z2679,Z4047⟩⟩,⟨⟨Z457,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u6 Z647 6),Z1468,Z2283,(R u123 Z3255 123)⟩,⟨Z882,(R u96 Z1627 96),Z2579,Z3641⟩,⟨(R u6 Z1063 6),(R (R Z1825 u44 44) u164 164),Z2697,(R (R Z4069 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4106,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R (R Z1875 u5 5) u53 53),(R Z2776 u53 53)⟩,⟨Z512,Z1354,(R u57 (R u43 Z2067 43) 57),(R u57 Z2927 57)⟩,⟨(R u7 Z701 7),Z1512,Z2346,Z3328⟩,⟨Z929,Z1701,(R u123 Z2640 123),Z3824⟩⟩,⟨⟨⟨Z368,Z4134,Z368,Z368⟩,Z1170,(R u6 Z1920 6),Z2796⟩,⟨Z566,Z1391,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 Z3088 123)⟩,⟨(R u96 Z768 96),Z1547,(R u43 Z2394 43),Z3413⟩,⟨Z980,Z1736,Z2661,Z4032⟩⟩,⟨⟨⟨Z431,Z4156,Z431,Z431⟩,(R u57 Z1223 57),Z1958,Z2838⟩,⟨Z613,(R u96 Z1419 96),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3211⟩,⟨Z856,Z1575,(R u57 Z2502 57),Z3521⟩,⟨Z1004,Z1784,Z2684,Z4052⟩⟩,⟨⟨Z466,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),Z2893⟩,⟨(R u6 Z653 6),(R (R Z1479 u89 89) u125 125),(R (R Z2301 u61 61) u173 173),Z3292⟩,⟨(R Z892 u66 66),(R u96 Z1635 96),(R (R Z2588 u113 113) u122 122),Z3665⟩,⟨(R u6 Z1074 6),Z1830,(R u117 Z2730 117),Z4074⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
