import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201653272) (lf 155653) (lf 155653)) (lf 129205167038635) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 1387139475112755220) (lf 122609976533143) (lf 25233924152)) (node (node (lf 119309428007063) (lf 139653412798566) (lf 119309428007063) (lf 119309428007063)) (lf 33539064504365) (lf 9298167940976408625308) (lf 3227907)) (node (lf 2617548835) (lf 1613893) (lf 129757943185572) (lf 3473761))) (node (node (node (lf 172037) (lf 15033491552) (lf 172037) (lf 172037)) (lf 12685025453) (lf 5436465223) (lf 62129856897103)) (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 12013854871) (lf 136904298930389) (lf 2072701)) (node (lf 102815008776339) (lf 16980091061) (lf 140202699612375) (lf 3326221)) (node (lf 11611185315) (lf 56629748359235) (lf 1071984270166999238) (lf 3506545))) (node (node (node (lf 79790579942186610048679940) (lf 11275477032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226795) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (lf 1515689) (lf 122610379350171) (lf 141304358887647)) (node (lf 12684861589) (lf 17114325167) (lf 1585320401457250336) (lf 3522857)) (node (lf 11745435815) (lf 127008023109831) (lf 16712016073) (lf 3473791))) (node (node (node (lf 1679493) (lf 15704342545) (lf 1679493) (lf 1679493)) (lf 16174686381) (lf 186922681532436) (lf 1657386792527724592)) (node (node (lf 14429659287) (lf 139652339056726) (lf 14429659287) (lf 14429659287)) (lf 11584834534455803985946) (lf 123709890977997) (lf 141304358904033)) (node (lf 14966579355) (lf 17248493729) (lf 15772475619) (lf 3424585)) (node (lf 92919941079177) (lf 128107132035269) (lf 1062978719843958954) (lf 1785861)))) (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 7315497029) (lf 16175177901)) (node (node (lf 1187857) (lf 128654135607336) (lf 1187857) (lf 1187857)) (lf 103916265447589) (lf 999917878962077846) (lf 141303956185305)) (node (node (lf 7969714099905612644488) (lf 139653681234026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 53332690001951) (lf 3416479)) (node (lf 12013838499) (lf 117111478853827) (lf 1892455) (lf 3408231))) (node (node (node (lf 1220741) (lf 15704580202) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 14027448519) (lf 69826438291535)) (node (node (lf 801725406134829203) (lf 14631256122) (lf 801725406134829203) (lf 801725406134829203)) (lf 101167016493206) (lf 136903762026649) (lf 1711436585126035516)) (node (lf 837756402579759250) (lf 139100905971869) (lf 140202699579599) (lf 3260687)) (node (lf 12148088997) (lf 56630687883331) (lf 1071983720075411622) (lf 3424633))) (node (node (node (lf 7379382255801213173892) (lf 12483436602) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 132505178595529) (lf 140203773452495)) (node (node (lf 6641530511650192507012) (lf 123159530176596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622825) (lf 122060556427418) (lf 140754603065566)) (node (lf 1302559) (lf 17114325179) (lf 141302345490649) (lf 3375413)) (node (lf 127005338427555) (lf 8486466157489772093574) (lf 9150666052579047833768) (lf 1187845))) (node (node (node (lf 918828892453732484) (lf 16643981329) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550840499) (lf 121510330671253) (lf 141303419363561)) (node (node (lf 14429708439) (lf 16107913328) (lf 14429708439) (lf 14429708439)) (lf 103916399648923) (lf 139103053766869) (lf 141304224751841)) (node (lf 8191210140627843104918) (lf 1153025970829394080) (lf 15772442787) (lf 3424597)) (node (lf 128105521160357) (lf 8560262138234951729288) (lf 62129722712141) (lf 15436128358)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 15906480331) (lf 16980484269)) (node (node (lf 663569) (lf 102266661453876) (lf 663569) (lf 663569)) (lf 828761849185206420) (lf 136903762043093) (lf 140754200232120)) (node (node (lf 7969822190145161560200) (lf 138555109113976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091067) (lf 140202833862875) (lf 3547567)) (node (lf 12013887651) (lf 14295802051) (lf 1612349146650951718) (lf 3539303))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (lf 4228259887) (lf 14966972619) (lf 132507192090831)) (node (node (lf 29139004497941) (lf 131953878499386) (lf 29139004497941) (lf 29139004497941)) (lf 31339638497305) (lf 136903761928345) (lf 139104127525053)) (node (lf 6241394717) (lf 11732696719070832476190) (lf 9371954918371161194654) (lf 3473689)) (node (lf 25841275035683) (lf 118210990497987) (lf 15638257833) (lf 3187075))) (node (node (node (lf 630801) (lf 14362001425) (lf 630801) (lf 630801)) (lf 62125695672361) (lf 8265082710607389065360) (lf 9372026984762097385646)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 16711622837) (lf 1810525) (lf 140203706269886)) (node (lf 4228112407) (lf 17114325151) (lf 9445746397716005191840) (lf 3391803)) (node (lf 1384489) (lf 12101424440460528091144) (lf 130307900137643) (lf 11275378728))) (node (node (node (lf 253959) (lf 17046683665) (lf 253959) (lf 253959)) (lf 1466531) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 18143619768329) (lf 128657893703776) (lf 18143619768329) (lf 18143619768329)) (lf 105015911211163) (lf 139103322218709) (lf 17249018097)) (node (lf 10625473221738958618640) (lf 4765294659) (lf 15906660549) (lf 3424599)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 13429788191944845393964) (lf 16644087928)))) (node (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 14832738501) (lf 69826572574827)) (node (node (lf 1712273) (lf 126455917625396) (lf 1712273) (lf 1712273)) (lf 12416606359) (lf 136903762043081) (lf 1024059)) (node (lf 120407194837147) (lf 139100906021037) (lf 123710025162911) (lf 3195149)) (node (lf 29139809902627) (lf 14295867589) (lf 131407277777063) (lf 3375473))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 16040845519) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 1515701) (lf 9150562459341049888920) (lf 139104060407996)) (node (lf 14832345243) (lf 17114325179) (lf 1843297) (lf 3359011)) (node (lf 10847144907794593103878) (lf 127008023060679) (lf 128108608430249) (lf 3441021))) (node (node (node (lf 1417361) (lf 15033171985) (lf 1417361) (lf 1417361)) (lf 11879702697) (lf 8855446076609772716176) (lf 62129722499121)) (node (node (lf 10268893331) (lf 128657222615126) (lf 10268893331) (lf 10268893331)) (lf 16711622825) (lf 68725987057741) (lf 17249067261)) (node (lf 10805829783) (lf 12685090993) (lf 1892579) (lf 3227973)) (node (lf 10920724715757726105608) (lf 1477224663142137864) (lf 129207851638955) (lf 13422862408))) (node (node (node (lf 1695889) (lf 102264782405656) (lf 1695889) (lf 1695889)) (lf 1482805) (lf 188022797295638) (lf 1859763)) (node (node (lf 88520954929301) (lf 128658296356966) (lf 88520954929301) (lf 88520954929301)) (lf 855787295844155546) (lf 139103053717661) (lf 3162371)) (node (lf 15100813471) (lf 13624729795) (lf 15906709669) (lf 3318163)) (node (lf 102816082665643) (lf 129207314784459) (lf 132507057873069) (lf 17046741118))))) (node (node (node (node (node (lf 548883) (lf 11274616839) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 11363464596172608667668) (lf 122060287959238) (lf 25233924152)) (node (node (lf 119307817394325) (lf 131957099724906) (lf 119307817394325) (lf 119307817394325)) (lf 33539064504349) (lf 1826911) (lf 3285391)) (node (lf 1306066984232058915) (lf 46734412128323) (lf 127558517031076) (lf 3490145))) (node (node (node (lf 303109) (lf 15435874311) (lf 303109) (lf 303109)) (lf 15906250925) (lf 6376005711) (lf 62129856897071)) (node (node (lf 12013707411) (lf 109963645616186) (lf 12013707411) (lf 12013707411)) (lf 12819161239) (lf 123709622493337) (lf 8389501021)) (node (lf 120407194820755) (lf 16980091053) (lf 122610245099679) (lf 3162383)) (node (lf 12148056227) (lf 47834058006599) (lf 1071984270166999206) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 12080021521) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 1515673) (lf 121510733373595) (lf 141304358887615)) (node (lf 14832345237) (lf 17114325151) (lf 1585320401323032608) (lf 3309867)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 16712016041) (lf 57349))) (node (node (node (lf 1417373) (lf 15704662122) (lf 1417373) (lf 1417373)) (lf 16174686377) (lf 1531274456545656852) (lf 132507192107241)) (node (node (lf 10671546515) (lf 15034171488) (lf 10671546515) (lf 10671546515)) (lf 105016045559979) (lf 139103322218715) (lf 17249067249)) (node (lf 12819095703) (lf 855787295642878112) (lf 15504007363) (lf 3457353)) (node (lf 128104447402149) (lf 128107668906181) (lf 1071985919098699946) (lf 1785989)))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 14027432139) (lf 139104396091597)) (node (node (lf 139273) (lf 136350717116456) (lf 139273) (lf 139273)) (lf 103915996881045) (lf 122060220711062) (lf 136904835801273)) (node (node (lf 7969822190145161576596) (lf 136355548954736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107381) (lf 69825364418639) (lf 3449251)) (node (lf 11476983971) (lf 13490495683) (lf 196819964190790) (lf 3424615))) (node (node (node (lf 1351813) (lf 16107044871) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 14966989007) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 104465954029718) (lf 136904298930377) (lf 141304224653533)) (node (lf 981871590655615122) (lf 9298010295745849426076) (lf 140202699579551) (lf 3293455)) (node (lf 12148121765) (lf 56630687948871) (lf 16175145191) (lf 3449251))) (node (node (node (lf 7379454313395251101828) (lf 13422362641) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8781505959783715651750) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 7822122132367603810436) (lf 126458065109076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622809) (lf 999920078253801626) (lf 140754603065534)) (node (lf 2214846487) (lf 140200551866543) (lf 123709890961617) (lf 3391797)) (node (lf 15503515811) (lf 8486466157489704943750) (lf 1925227) (lf 1089553))) (node (node (node (lf 253969) (lf 16644186232) (lf 253969) (lf 253969)) (lf 12148170915) (lf 120960776315076) (lf 141303419347177)) (node (node (lf 7895918115861830975622) (lf 16644784248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399583387) (lf 121510733455517) (lf 17249050873)) (node (lf 1318945) (lf 1153025970560958624) (lf 15906709731) (lf 3490133)) (node (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 62129722712109) (lf 15704563818)))) (node (node (node (node (lf 1597575) (lf 14227767303) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 1187977) (lf 109963242962996) (lf 1187977) (lf 1187977)) (lf 846776247694688404) (lf 119311441764505) (lf 136904768684216)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 103916399665325) (lf 123710025195679) (lf 3383707)) (node (lf 15235113123) (lf 117111747322053) (lf 1612349146650951718) (lf 3309933))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (lf 7449485359) (lf 16040714443) (lf 132507192090799)) (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (lf 66524279119913) (lf 9150593986187843240136) (lf 140754468831452)) (node (lf 10805813403) (lf 1564859) (lf 9371954918371161129118) (lf 3490073)) (node (lf 56627600613411) (lf 127007083520195) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 630813) (lf 14362484822) (lf 630813) (lf 630813)) (lf 11215841098488869093392) (lf 8855378520966094717072) (lf 9372022478413690945710)) (node (node (lf 47830433718291) (lf 139652204838996) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280873) (lf 53332555767885) (lf 141304359002361)) (node (lf 6375596055) (lf 12819341497) (lf 9445746397716005126304) (lf 3277119)) (node (lf 26940786663461) (lf 12101424440460528091144) (lf 131407411962059) (lf 12080685108))) (node (node (node (lf 9961593105864873607174) (lf 17046839422) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466515) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 10330428896601853558792) (lf 136354475212896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 102816351084699) (lf 139103322218701) (lf 17249018081)) (node (lf 10625756950164884652048) (lf 13356277955) (lf 15906660517) (lf 3473751)) (node (lf 8560118009301034107016) (lf 129206509478091) (lf 16175177963) (lf 16912449541)))) (node (node (node (node (lf 873787397950718084) (lf 1785863) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992683) (lf 15906480325) (lf 62129856929871)) (node (node (lf 1204243) (lf 128654940913716) (lf 1204243) (lf 1204243)) (lf 12819308711) (lf 119311441666201) (lf 1040491)) (node (lf 102814874558611) (lf 139100906021021) (lf 140202833862863) (lf 3244301)) (node (lf 29140078370853) (lf 7822338331541218279556) (lf 131407143526599) (lf 3441009))) (node (node (node (lf 1368199) (lf 10200743953) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 8781650092566125297862) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 117661166649416) (lf 99516339626131) (lf 99516339626131)) (lf 12416622761) (lf 9150593986187843141784) (lf 1153060608667254972)) (node (lf 10805813397) (lf 1564847) (lf 53332690051153) (lf 3227941)) (node (lf 96218610196643) (lf 118211393151171) (lf 16712081641) (lf 3359103))) (node (node (node (lf 1679505) (lf 15033573472) (lf 1679505) (lf 1679505)) (lf 132503030849705) (lf 1744981) (lf 1657386792662171728)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 16711622809) (lf 68725987057693) (lf 141304358969585)) (node (lf 14966595743) (lf 17248526521) (lf 1925347) (lf 3342661)) (node (lf 10920724719606218145800) (lf 119310502125765) (lf 1071986469458690250) (lf 14227767301))) (node (node (node (lf 1302663) (lf 14630977560) (lf 1302663) (lf 1302663)) (lf 33538661720085) (lf 188022327394326) (lf 1851570)) (node (node (lf 84122774184073) (lf 131956831289446) (lf 84122774184073) (lf 84122774184073)) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3187075)) (node (lf 10805813401) (lf 15235342531) (lf 15637979301) (lf 3375457)) (node (lf 129204361732267) (lf 120410416439491) (lf 16980484331) (lf 1187847))))) (node (node (node (node (node (lf 548899) (lf 11275395112) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 1053955576194228418) (lf 16980517101)) (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 103915996995749) (lf 122060287959190) (lf 25233924152)) (node (node (lf 119309428007061) (lf 136355146301546) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860085) (lf 53332690001999) (lf 3326211)) (node (lf 11208532131) (lf 11953832472922519257092) (lf 129757540286628) (lf 3514795))) (node (node (node (lf 565253) (lf 15436144742) (lf 565253) (lf 565253)) (lf 12684992677) (lf 7449862223) (lf 69826572574767)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 104465954128038) (lf 136903762026697) (lf 8389500989)) (node (lf 120409073901723) (lf 16980091037) (lf 140202699612367) (lf 3211535)) (node (lf 99517413531813) (lf 56630151028807) (lf 1044962122311188646) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 12080783412) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 62128917192781) (lf 140203773485263)) (node (node (lf 117110136316053) (lf 117661971955796) (lf 117110136316053) (lf 117110136316053)) (lf 2039993) (lf 122610245001371) (lf 141304358756543)) (node (lf 14832607389) (lf 12819325103) (lf 123710025212121) (lf 3211569)) (node (lf 15503532199) (lf 8486430125394151096454) (lf 15638012073) (lf 1089543))) (node (node (node (lf 1679517) (lf 16107044881) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 121510599237829) (lf 141303419363565)) (node (node (lf 118208171532435) (lf 15436824678) (lf 118208171532435) (lf 118208171532435)) (lf 105016045559963) (lf 123709890977949) (lf 17249067233)) (node (lf 14966579351) (lf 1153025970829459632) (lf 15504007331) (lf 3375445)) (node (lf 128104984289447) (lf 7969930299079227113608) (lf 1941613) (lf 15033475168)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 13758980293) (lf 139104396091565)) (node (node (lf 270353) (lf 138549740404776) (lf 270353) (lf 270353)) (lf 846777897163571364) (lf 123709622509781) (lf 140754200363224)) (node (node (lf 7969822186296669536392) (lf 138554572243056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107373) (lf 123710025195735) (lf 3482023)) (node (lf 12013854883) (lf 117111747289283) (lf 196819964190758) (lf 3457383))) (node (node (node (lf 1613957) (lf 16107233392) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 16040730831) (lf 132507192090855)) (node (node (lf 29138736029715) (lf 126456320278586) (lf 29138736029715) (lf 29138736029715)) (lf 104465551376534) (lf 123709622395033) (lf 141304224653501)) (node (lf 1286173) (lf 1564735) (lf 9371954918371161194702) (lf 3326223)) (node (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 16712016103) (lf 3473785))) (node (node (node (lf 237585) (lf 13422960712) (lf 237585) (lf 237585)) (lf 1450033) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 7822230220957683957892) (lf 128657088397396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416622761) (lf 120960977551514) (lf 140754602934462)) (node (lf 4228128799) (lf 140200551866527) (lf 9445746397716005191888) (lf 3473717)) (node (lf 15503581351) (lf 1646665) (lf 131407546245323) (lf 1187973))) (node (node (node (lf 385041) (lf 16912449553) (lf 385041) (lf 385041)) (lf 12148170899) (lf 120960776315028) (lf 9445818464107210014928)) (node (node (lf 1253401) (lf 16913219708) (lf 1253401) (lf 1253401)) (lf 105015911276715) (lf 139103053766861) (lf 17249050865)) (node (lf 53328528793625) (lf 1153024871049330848) (lf 15638225093) (lf 3359063)) (node (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 68727060930637) (lf 16107217008)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 14832771277) (lf 1957999)) (node (node (lf 1319057) (lf 14631206964) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 136904298930391) (lf 1040509)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 123710025162959) (lf 3227913)) (node (lf 8338730055520019054755) (lf 13758963909) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (lf 4228243495) (lf 14966972615) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 138550948364346) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119897) (lf 8265118743802991411352) (lf 140754468831420)) (node (lf 10537361557) (lf 12819325103) (lf 9371954918370892693662) (lf 3211553)) (node (lf 56628003282983) (lf 118211393167559) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 9887797121271134814212) (lf 1785873) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702701) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 47830836387863) (lf 14631485526) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280857) (lf 68725987057749) (lf 141304359002353)) (node (lf 6375858207) (lf 17248542909) (lf 9445746397715736690848) (lf 3350935)) (node (lf 26940786663433) (lf 1477220814650114056) (lf 131407411962027) (lf 12482723845))) (node (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 10330428900450345598984) (lf 138553498501216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844221098) (lf 139103322218653) (lf 17248952545)) (node (lf 10805829789) (lf 13624713411) (lf 15235326117) (lf 3490135)) (node (lf 1400875) (lf 120410282221763) (lf 139104396091627) (lf 16912523388)))) (node (node (node (node (lf 1089541) (lf 1785991) (lf 1089541) (lf 1089541)) (lf 15906218155) (lf 15906611405) (lf 62129856929839)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 12819259559) (lf 136903762043033) (lf 1040443)) (node (lf 120407060603027) (lf 12685058221) (lf 140202833862815) (lf 3260685)) (node (lf 10773096719422698307588) (lf 1630279) (lf 127008828350631) (lf 3457393))) (node (node (node (lf 1630343) (lf 10201735192) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 1712209) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 14631370824) (lf 117108525670547) (lf 117108525670547)) (lf 12416622745) (lf 9150593986187708924056) (lf 2089087)) (node (lf 12684894365) (lf 1564831) (lf 1585320401457348688) (lf 3227943)) (node (lf 11342766243) (lf 127007486173379) (lf 16175145161) (lf 3383707))) (node (node (node (lf 1286277) (lf 15435874321) (lf 1286277) (lf 1286277)) (lf 16174686383) (lf 186923151433796) (lf 1657386792662171696)) (node (node (lf 10671562903) (lf 136353804124246) (lf 10671562903) (lf 10671562903)) (lf 1531963) (lf 12839492372788570325020) (lf 141304358969569)) (node (lf 10671579287) (lf 17248526513) (lf 1859779) (lf 3342663)) (node (lf 10920724719606218129416) (lf 128107668906183) (lf 1071986469458690218) (lf 14228168788))) (node (node (node (lf 1433735) (lf 128653061865496) (lf 1433735) (lf 1433735)) (lf 1387141674337476644) (lf 1540282755446259734) (lf 2039929)) (node (node (lf 119307280507029) (lf 136354877866086) (lf 119307280507029) (lf 119307280507029)) (lf 855786745484361882) (lf 9298167940976811278492) (lf 3195139)) (node (lf 15100813465) (lf 15235375299) (lf 15906414757) (lf 3408225)) (node (lf 102815948431523) (lf 129206509461699) (lf 15906726093) (lf 1187975))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021511) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 1679437) (lf 16175177933)) (node (node (lf 927837191354318982) (lf 14631108648) (lf 927837191354318982) (lf 927837191354318982)) (lf 99517816152213) (lf 118761685827734) (lf 25233924152)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570810925) (lf 69825498701911) (lf 3350935)) (node (lf 11476967587) (lf 11953868503918561476612) (lf 129757942939812) (lf 3359079))) (node (node (node (lf 1122437) (lf 15704342535) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 14027448523) (lf 69826438324327)) (node (node (lf 12013756563) (lf 117660227125306) (lf 12013756563) (lf 12013756563)) (lf 104465954128022) (lf 119311307448473) (lf 8389369917)) (node (lf 120409073868947) (lf 139100905971885) (lf 140202699612319) (lf 3244303)) (node (lf 11611218085) (lf 56630687899719) (lf 1071984270166769830) (lf 3408249))) (node (node (node (lf 6198790635083801870468) (lf 12482723857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 117110136348821) (lf 14631469140) (lf 117110136348821) (lf 117110136348821)) (lf 12416524441) (lf 122060556427466) (lf 140203773386943)) (node (lf 8117414157133615939732) (lf 12819325087) (lf 141302345490653) (lf 3309873)) (node (lf 11745419427) (lf 8486466154191170060422) (lf 136904835670185) (lf 1106053))) (node (node (node (lf 1679533) (lf 16107315312) (lf 1679533) (lf 1679533)) (lf 1482931) (lf 121510599237781) (lf 132507192107185)) (node (node (lf 14429642899) (lf 15705260138) (lf 14429642899) (lf 14429642899)) (lf 103916399648939) (lf 121510733455565) (lf 141304224751857)) (node (lf 14966841503) (lf 1153025970829459616) (lf 15772442819) (lf 3391829)) (node (lf 128105521160359) (lf 8560226109437932765320) (lf 68727060930667) (lf 15435874309)))) (node (node (node (node (lf 1204359) (lf 13422362631) (lf 1204359) (lf 1204359)) (lf 1053944578930204834) (lf 14832738507) (lf 16980484301)) (node (node (lf 401425) (lf 139649252048936) (lf 401425) (lf 401425)) (lf 846777897163571348) (lf 119311441764553) (lf 140754200363192)) (node (node (lf 7969822190145161576584) (lf 139654083887216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107357) (lf 123710025195727) (lf 3514795)) (node (lf 15235080355) (lf 13758931139) (lf 196819494158374) (lf 3506535))) (node (node (node (lf 73735) (lf 16643981319) (lf 73735) (lf 73735)) (lf 3288719399) (lf 13893198023) (lf 140203907735787)) (node (node (lf 46732801122323) (lf 128655343566906) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 136904298930329) (lf 141304224522429)) (node (lf 2214830101) (lf 1432179320012783646) (lf 8265145767599913156766) (lf 3277079)) (node (lf 1368103) (lf 113812943986883) (lf 15638257865) (lf 3506553))) (node (node (node (lf 368657) (lf 14228267092) (lf 368657) (lf 368657)) (lf 62125695688745) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 7822230220957885309060) (lf 131955623329876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12416622745) (lf 122060489179290) (lf 1153061708313116862)) (node (lf 6375612447) (lf 17114325167) (lf 8302034753247350751392) (lf 3506485)) (node (lf 8486285992611741450374) (lf 1477224663142154308) (lf 131407546245291) (lf 10201636888))) (node (node (node (lf 647185) (lf 16912621692) (lf 647185) (lf 647185)) (lf 1532083) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 18143619768341) (lf 17047437438) (lf 18143619768341) (lf 18143619768341)) (lf 105015911276699) (lf 139103053766813) (lf 17249050849)) (node (lf 53328528777241) (lf 1597507) (lf 15638225061) (lf 3408215)) (node (lf 8560081976655523119240) (lf 113813212455107) (lf 68727060930605) (lf 16643981317)))) (node (node (node (node (lf 1597587) (lf 14362001415) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 15906513101) (lf 62129856929895)) (node (node (lf 1450129) (lf 123157382692916) (lf 1450129) (lf 1450129)) (lf 12819308723) (lf 123709622509721) (lf 1024107)) (node (lf 102815008792731) (lf 139100906021045) (lf 140202833862871) (lf 3178765)) (node (lf 1351717) (lf 14295834821) (lf 131407277777095) (lf 3342703))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 16040714439) (lf 132507192058063)) (node (node (lf 99516071190675) (lf 139650460008506) (lf 99516071190675) (lf 99516071190675)) (lf 66524279021593) (lf 9150593986187843240088) (lf 140754468700348)) (node (lf 12684861595) (lf 12819325087) (lf 9371950412022486253726) (lf 3277089)) (node (lf 56628003266595) (lf 127007486189767) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 1286289) (lf 1786001) (lf 1286289) (lf 1286289)) (lf 132503030849709) (lf 8855446076609906933904) (lf 62129856946257)) (node (node (lf 10256524826167014998022) (lf 123159664394326) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12416524441) (lf 53332555767837) (lf 141304359002337)) (node (lf 10805829787) (lf 17248542881) (lf 9445746396616225063072) (lf 3178821)) (node (lf 10920724719606218145828) (lf 1477224663142154248) (lf 131407411765419) (lf 12483338298))) (node (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 188022797295686) (lf 9445818463007429755056)) (node (node (lf 10330428900450345582600) (lf 139653010145376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855787295844221082) (lf 139103053717709) (lf 9482770506747171700960)) (node (lf 10805829785) (lf 15235326147) (lf 15906709701) (lf 3277149)) (node (lf 10994736881380318609451) (lf 129206375243971) (lf 132507057873101) (lf 17046683653)))) (node (node (node (node (lf 73733) (lf 15033171975) (lf 73733) (lf 73733)) (lf 11879686309) (lf 8707854109071898132676) (lf 69826572574823)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 12819259543) (lf 123709622493385) (lf 876603)) (node (lf 120409073885339) (lf 12685058205) (lf 122610245099727) (lf 3293453)) (node (lf 11342749859) (lf 47833655337027) (lf 131407143297191) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 11274616849) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 53331750412361) (lf 140203773485287)) (node (node (lf 117110136283283) (lf 136352864600136) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 122610379350219) (lf 1720444884026638398)) (node (lf 14832378013) (lf 2089151) (lf 1585320401457348640) (lf 3457321)) (node (lf 127004935774371) (lf 127008023044291) (lf 16175145129) (lf 3441023))) (node (node (node (lf 1417349) (lf 15436226662) (lf 1417349) (lf 1417349)) (lf 11879686313) (lf 186923151433748) (lf 1657386792661942320)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 4094124075) (lf 123709890978005) (lf 17249067257)) (node (lf 12819095707) (lf 17248493745) (lf 1859747) (lf 3375433)) (node (lf 97318121824421) (lf 119311039013061) (lf 1071986469458493610) (lf 14362386518))) (node (node (node (lf 1695879) (lf 138548666662936) (lf 1695879) (lf 1695879)) (lf 1387141674337476628) (lf 122610110881943) (lf 3080313)) (node (node (lf 119307817394327) (lf 138553901154406) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 9298154428528259072156) (lf 3219847)) (node (lf 8264866511433774596240) (lf 1017924579749298371) (lf 129757943185604) (lf 3440993)) (node (lf 129204227498147) (lf 129207314800843) (lf 15906726061) (lf 10200743943))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1db423b4a098e121d2c4c24a078f7a1db2502c16b021d280e2748a018bf61ae2197c073065e1d4e39487950ea527fe1d3858a93fb156c33d472d84d20c2c146470780e61c1c39649fb888e15024fcc7870f7a1d7a4fbc127099d27d6199836693e70dcc1e2459d8b3a19ea18bc3170d7127c609382fc93df181c034474186421ada388c7110e8127b62f9867093d70e5c2bf49d78c16275a4f4c33f1375279e2e1868e939b0ccc4e649e5838a168a4a4c26f1291278e32486c893c30ee42d049df848a021a4eec70b0efd276e168869093b31edc3a549d78c1a01a24eac7af0e671e1439945938c4e164a4e9c70b0f5127462ae839107de0dfa4e7c26f054e0d6c17b49cd84de0a9a4e5c28b0b090086012802108c11cfe386873e93930c444b549c78c2201a24e2c5b713870b6434749c189ee1aca4dfc7a70f6b1edc3da49bd89221a424ddc26705720a9a4dcc48d0a2e12124cac99503b1268e4d1873e936f148c24549b58802133a4d9c4df099126c619180688e1f1c3c3b549af8f6e1d9a4d6c7bd0f7526ae34389a98b16260c3d249a78f521eac3cd49a58a42122a4d1c79f0f592686139827100351cf63d1873c933f0b143474995932a1cfa4cec6d90d65266e162869093330e5c1f649978b5a1a324cac70d0f5a1a1a4c9c5fb0d6926461d58477084a162a4c7c2b913112636247848693171a144a8c9510e952626190836c930f099c15f82a8930b0c1413e49838f7a1e1a4c0c6dd095e1a424bac40f12e925fe248848492fb160c2c0841b0c1201a24bdc5830b02106c1cd4971886e25c24bcc64b086e021a4bbc2090bc525c6124808692b31b6c36445d18aca006a172c5d111e21a6c47b895905ca25be1a486d092bf15744b749598ba223c434b88f50d3623dc42d88e305ca20844af834b0db21b2a172c5d111e21a6c47b82e510b61a5c47a89590d821adc18d87e5063201a44b3c60f0d650b964ac85d111e21a6c47b869711ea238c42d882112e21b0c4b3843309960b9435b497588221aca4b9c2e9099125c62e888f10d3623dc34b88f50db21b324b7c55f003525b60fc82f892cf0d341a5808692b309bc2e888f10d2e23d447184ed10b61f942778069063220844ac82f505ee07f4093801b12cb157433d496188ba0e741c0837e92b31744478869b069223da4aac55f0cf525463db87a692971e7c3c646fd8dfa001a4a4c34905ed17464a888f710b620844a5820712ce021c1a6896111ea25242eb85d90ba21b44365895f02ca1b4c479867f0f4e1c243a589650d720bfc4aa82e7062e100c44b840d12b209f40cb858492d709bc17b496792c223d44a589490ba2080442d87e507e601a418d896692d30d3429586d092a3258447a89491296081c104820110b620843f2895111c610041ff83f90036021c034812704ee13bc4b149678d7225964a5894912c2259447a49619292252c10382090402216c41087e50d2a23dc471840107fe0fe400d808700d225840938277069a051417b49658402216c3f2840f00d213bc471496385ee059c26449619292252c103820910b620843f2869511ee238c200895f0036253e09384c88ecb11e422f87650ed925264a582070402216c41087e5129e252447b869511ea238c0928127023e021c4a1892f00d2176c2768439098d25264a7894b040e080442d88210fca238c0928127023e257c4a4894300d2131c20e85da929f253c26788e2929f252c1038201129e238a2e7c5cf0d821ad24a7c85b10421f94266895f11ee1a5447a894f09de01a24afc5270a4a021a4aec5610cf5256615782a68ecb1c4c3b249578b0a15fc2e181ac929f13b4266494b90b61f944a5894f0cf20bec4ab895911ee1a5447a88e306360c64266895b89da01a24acc9571296253c33c82fd10b620841a6834b010e238c29284ce92af252c4a7867905f60bf442d882112a223dc1a6834b010e0ffc471494f9042216c4a788f712ae25242f1894b0fca255447183ff010e0d2c4a982fc92af253c47b894b10421f941a682fd04ea09dc00d895511c6149c267494f9296216c41087e50d2a23d4471894f0802254417d895384ea09dc00d49518d2a23d418d8950929f178449784ef0999252e42d88210fca252c09b88e3024a049c4a1894d129223dc34a895111ea24bc4a7494d8bba178c114841100d1252e4a687e51042250c4a982750036238c42d88210fca049408f8945080224bc2f188f50d2a252a4a9c7e51042250c42d82f502be254c2ee85e30822255400d88e3023e0ffc0348087044e09140ca49558802238a4a9c15f10b620843f28249010e191421988f7129e1a5447a88e3023e24ba4a8c85b0fca1a5447a88e306320fe4034494f90421f942f085670ad2006c4a6c12711c5252e47b89498c8e191404347258e4a1c6602a86ff8dfe1c624a3c6170b191be637c8006928b159c20085e09287159c2b4801a9283001c02a86f90f621c5a49fc6d30d9124f613782f492771b4c365493988ee24de3b689358e2624ce3d2867e92630d2417a492f8c061804034492d87fe24ae29284c6925309a418582f6924f19e448f47b387f60dfa37ec0730dfa1ecc39249258e4a01ca491c37706ea176a490c0e1090d247e0e285a4923b068c136828700360e44237491b8352160a48cc129001201a248bc029014204d4094807500d1) (q (ReplayFast.packedGroup 6 0x21023d4c6d914491e0e3c287828eff005c0938a7a8bab0f9442644fd84de19ea0c9c4fd020217540c9876d8c5e1b420c9c93d00ee01640c9820c8e27064433d45d589fa040403b807500b2015c368826f05ea0bdc389812b002a175433d4713824e1c4c33d474b937e1aa227ec26f0d5e040403c805b00ae1b8c37284fd0da219ec3898017024e133c17e85d708091c4e03c80770ffa1f342e889430c9917562ea820c82032ad4080870990d613c636f8097012a0cfc162836a820313c44378ab514ba01d43fe8709020227a407580a5067e24a4385c699109104063848acb10ce040428184d1012a024c06282cf022215142538ac08e132b1455a84d109e219fc3d3870914ce1ea4385877f0e961e94389876d14ba214c281807900ea216c297853f098221bc422869910922b3c161883d12920bfc23c80ef04fd2b3e19f8097012a016402b836b159e0d8a533c67f0f4a1c4c3b684f114ba214c55a8503012e025403c807500b2015c1578a670a8e1b14297836309822b3e19589cf01a211e2565cab50dc613c45658ab4959b281c3bd4acb90de0cfc3658ac98c5e2b1e34b886289e32974080807900ea13a4278852e958b0404561c4df10ad2b0642d8aa510992afe3de8798957b21bc55dc69510e5297652e8ab590e62ad455cc69510dd2ade04a809301c20b2c0874ab5820201e403a84e909e214ca559c2710cf52ac630b858a944302fc14944ff81c22882080c05b00ae040427f85170a4213ea381c097012a1afc196869d0e050b5624e82d492d71afc34e832d12d62122557c86315571a6c4394a4d8132025c33a86ab0ce113fe02d8057149a13ec25f887309fe2aac556c69b10c52aae03b80590bf6156c2f0867b04de09c41054aa990922a9e13789fc954b2a74551c9dd0cfd2a861dc85b509320faa54fc0b305012a76223853c949b2934080478b8f561e2a54ac5f50ca5263e07089618586043a3b2c097012a263a27fc10100b6015c280850d09fd040603c807502021d9429a410180b6015c08085010a2213fa080c07500f21d9429784bf109e214c2818101152a09c443586790a0613443fe87cd04e6006c4b0868315370abc54c49618f4a1e9c38987090eda1d9c4b08476952b216c16286d30d1e214c26885ad0b8216ec42f884d10ce29161d3844708ee1db4389877b0a7912de02c87cd031206b2080c67b00ea01e43b2852f09822a5404b80950ffa1f3436c855d0abe006c54d84b7148a041408080a895370b1454cc6d914cd2a5e19f86ca8ba31ff43e685630ba11d962a28764951b099c52dc5590cf5276e087883c8ecb2a3442789db10d61d942688a5b107a19fc04b80950f4e1c243b3845f0166211415c836b06da0ccc19088490d3221ba54aca8d109e276c435876509a201e403a853514b620f454786830f4e1c243b38a9388be02cc4f48844951f025c04a82af1489296e04a809314b52a3603c807500b6015c2a385350db2140252dc10f02120abc0558a47948e1a0a4eec9dd0f51276e03c807500b6015c4cd85470a6a1b4c2804765909e140c268807900ea016c02b89db0a6a14043b2886b0da6266a3b2c85301a20254049876508f202ac3b68a8f0e2621143d280b314b620f24edc0d1109e214c28184d1012a024c2a389db108a2a3443584790eca1db405580b30e2620f43d28a5a951b213c26885030a8e276c42280d110a62a3441e80b30ec92a3604a809300ae1f3406c82cb019a04424edca8d151e276c4354a8f81a2214c23c876d0e261e945474a5b94b60442547ca8f04da036441e8a5b052206a44208a91856e1a12547c095012601d43fe80eb057a0442546c0d110a602ac3b24a8b940e1e92544c7130eda11e20c9c191032619ea543c099012e18bc2fa8672950b14442a94a3d812e024c1648a3c95070a0c17f86b885a70b4c3474a818dbe21ca53fc09701260abc51e4a7d8396169253dc405099d29e636a86b294ef262c1414a758c4e162a539c4470cb51dde22386608e070da4188884889bb015438e87030eee1372538c5e50d7129be135826d003529b6526855294d70afc1484a69880a0df433d47258e4a01ca4fcc9f9079d299e04b809514892996274885694c702c413f4a618166118249ac9350f0d297e271885694bb148442b47178e2e015252dc2af0d092966199836294af0ce41b44a55896220f4529c0b308bd294615a8682949f0e041f346fb90e6144442b46f98df61be2526c50d10ad292e1d38476949319fc0598a478f5e1c3c22f4a45867e0daa521c0b304fd29061f3884c93831bb452089b10c162702520c6b70d6a13e44eb4a3f858228f60e281f093630c944d84a3b882e104c2bf4a3985820a9251bca3712cf13cc4b34a37938e1acc35a84f51361285e1e08a16946b10641cd4a33812a0264429885b092a1552516ca290c1e18445164a318ab2160a517ca290c1a182c516c95b00d228ae19286b694531acc35a832312b503de158803f01ed289e26784c709160294277812892b713bc4ad4a25867e1b32511c321051d288624984868fb71f6c50e8020943f118450ec7670e121e9c33f4a1b8f7e274e4e9867e8ec71e7c3b14a1984ce0a42386c7630e1a1eb433f4a178c6e168250ac5e50afd16762ce848a942726bc3d34a11844a01a2507c2cb0d210b5616a8690941b0b543474a0b8e26) (ReplayFast.packedGroup 6 0x1a74424491d8f7e1eec3d587bd0ed21dec52a876110991e2603b807910c6193449f8aaa8efb2b043b3c76710ce04044378abb10de2b244ac47678532217c08087670c3e2a043c4476783260a643b3877d10de215c26f885b10be1f343fe897f109a111c4f687870f7a1e643af86970cb62b6c43185e50ab624742bf49ed8532217c0c9897f13fe213248ec5c30cf6161448e84b692ff25fc3b345d58132024c1ce83a70ba9254e25b867a8efb0a6442f8767094a21340c983a710ae137c42d8447095220f408084d10efa254c2c5861f1501261e133828e92a70e9c4a9477d8f0e1e343de879f0ef61d7c3b983d708f603c42a1476790de064c14c885f0202026404a805700b6134442785010de6155425784ab107a21341d3877d10ce1d9c4a9c58b0f13185430f86c910e51d9e03b87fd0f121e343db879f0ece1dcc22f847b015602cc0688845130e099c15f868f0522170c0d181ce8efb026404b85bb0cee17cc56347658b820fb41f5838b0795174613782ac8543026404987bf0f761eac3de87710ef611dc54e839d14810a6614c85ad13da1d9442d856110ae064c03b80590f9a1ff426885d110de13a42fd884f0afe0e0422e87670f6e1df4150863f10e61d84426838b0d3a21244a9867a8543158415045d1853216b42b08857020219ec34a88730c7e17442d049ed8132025c31689ec92ff129456f476582020a6442b876510e6255e2718ab88ed71eac3b447658dba2bea3b0c86710e6141c54e42998b5a0a6214dc4fd10910a6643182990a720a6c34642998ab20a6443185398d2e21ba14ccac110c60a6414dc6d315550a662d6868f057e1344080819310ae138c274884f0b5a1a3c157847500ee01e442282db107a12d40598a550ed61e143a782990b060f6c2d285a10c9e0a6c3664299832e0a020c9c7cd00ea040442b88530a72064c43587650cf61d8424589a104de289c1ba829904e2099c04b809500b2255c35886ab06d91d96429810110ae1d844bf855d0ec925fe08088530ec2122c3e687fd01ce250a3b2c48b00f2016c5858b0c8ec3214c0c9886b0ec212643fe80790eca0dec2ac83c48ecb215c0808b088ec3064c435899b032621ac37585388ba32c044d08379099d14e60c9886b0202174429c86f314651746429819310d6040402b805b0a0212444bf848309220b143498ab701ce16b456f80570f9a1ff403c83c513e60dec2378af70191166e3d587608327214c0c9886f14d22aea150c67b0bb61774200819115ad064e429819310ce0404150848b090a17441df89a10cf616542cd8a4c8ba329a442b819310ce04043fe80790ba22a541ee83c506f62c1a2e8c1930dda219a150c85314d2064c43380e701c220f4150839d0ba21bb442f887315d21d944d545d18ba20efc57242a190a60384073885709d2138c0c988670cfa040424184bd150e17442d985a5054219ea543c85710a629a427484e301c219f40808483097a064c433807700f22a1c32985bd14992a1e42b810101ce01d43e687fd12862bfa534c19310ce215c080807500f2016c58186d5150e2bc436686c910be185433f87ad0f3e1e342c5839d09160d2414f8a69144d2c0e437819310ce2b245814b0d8f9a1ff400d89a112a92c2e00b80a514f52c0e080819310ce1b8c364470b8c7e167619f86d08327215c2ce84e910de2af419f81930e1517662ec82fc95f3187c30c885f0ac2218a0c9c10103261b324afc07500ae2bf22cec85715f204042ce867f0f5a1e7c3c6895f16062c265728b0786f2133c580867a9607040442b8af90b3a19fc3d6879f0f1a257c58188630cf609bc582c69f10912c0e03a87cd0ffa2bfa572c9a10cf5257e3e687fd15ca122c073895e95cb217c1ce858b0c3e1ea4439459d90ae040403c805b15ca038424583bf1342167433d84cf0ac210124d0c7cd0ffa26822cec0e11602167416182a8960301d402b826f15fb09cc0944ae590ae2be42718ae50cfa040404b8095097a0ee424580e70ba22bf4357867b053e0a641b14afd8202215c572867d15f2138c25e83b90916039c2e8865500ea1f343fe8afd15ff19ec24580e704de09c4513840100352bf603b80790cf60a8414f85a90d9a193a57cc84f15ca015c02d886f0a02125c57c883c95f718fc3644af989a21a5c431855b15ee29244224af784ce19ea572c10115ca1214073886f0f9a1ff434b869910c621244a184fc94df1f343fe8a6f0cf52bce16b836295cb04042428af310e6040433f87ad0f3e1e343e687fd01ce120c1ce8ae510be0efc00d8af584e22552579c1010f512bc636a86350d912bbe23b858b15db252c3b94aeb8132024c3fe807907d60fb41c483ca95d3026404b86150c4e19cc2fa8862952b026404b807700f2293454a867695cf042441e4ae58c3e162a571c26913f92b862d685a295bf17044cc4add831216124ccc099012626623cec79f0f392b6e1c08397109a2b661d38447079d2b5e4a9820a95ab1b4c35a869106a61b324cbc07700f21aac2fd89970c992b4e088883c95a301dc03c855b0ab21932567c67f159b284c22e4acb959a11da562c26d0cf52b063028099012e1b9c55ac5bb0ced29fe2ac81a90b62160a4c4c097012a0b444c44a678b6215fa393c72700e526a64d4867e94bb16ac2bf4765856a1d9442249bf81a2041a49ec2b714fe))) (q (ReplayFast.packedGroup 6 0x266a505ca0b0f492dee1d38aee96f316b44cf4b778ab216b42d04b7587220dfa5b9c2b30d012dc62548a0e96df111c1eb4b6d8b6a1a325b5c091011a15025b4cb6309f213dc5b3c92f13621ad23b8c8570ee1001e1c280070eb52d9634e88ee96c71acc35b8325125d2d8613881ce96bf05c45aec7050e6d2d6e34e88a896b323bc471850711a92d5e294852b00252d561048a7c88831114220872496a7031c18f828e96a3056c0bf4b4f8486091c0ca41c9839216a25a6c0850862178c408820a96971a645a4c697115d2d1e21a843106fd2d1603d807f0a5d2d0e01e8039090d115e215845696831a5c4734b3f82c204a23d8c02b0f61245e006855b103a245a59ec88111ee223c4618447007e0f5a59dc4390ca22ce60408534966f00ac0148290966b15a4298c26b0cf514b629880830a592cce03f807b0a692cc6334866b0bb52cbe34c8695116d2cb62b3867a965705940754b118ac61682025c0930095245e2ad8391080211c42ed8811099a17f448b4a37805a0e4441849c988de050c235481d8202139c40e483981ce0a9a41ac699115120c601c803b055520b601e803b0b5120a62ee88258b0a20360c3880c9043156c2ee85810322203240ec4bf09d6204403448198ab60e4440ac40106fd20462ed821d0bc5203610c81ac90131bbc51b401b8fda006a402c7df101120063ee88048feb1fd440047fd8fca1ff23dec7f10f791ede3fc87b68f471fac3d147958fb21e523c2c7d30f091de63e787788eeb1fa43ba47558fa21d523a8c7d70ea11cee3f1873a8f8f0ccc4e440878f9a021a39cc7cd0e7100de01380368097009c0254047804e011a024c0270091007e045801e8087022c021401f805e007a021c02f0085021e3e380868027004c04340118022021a007c00f010d006e416801a9013206400d4805902a006a400c83500351ff6410801a8f7b20c400d47b79072006a3d1c82900351e56408801a8f0b202400d47799002006a3bac82500351d56402801a8ea3203400d473b903a006a39cc7fd003501f603e801a80f701ec00d403d807a006a01dc03b003500de01b801a80ff01fc00d40398072006a02ac75500a9001e3aa800680e71de4039471d8f2a1c72382c7950e091c063d187008e571e8c39d47158f461c52394c7b70ea1060e3de81828e431e143ba41838e72060a039c72b00e51c76394807280ab1c8402a471b8e360152382c71d00a9001e38280068e031c0400349778ad225da198c61f066128be3768a2e949b156c58849cf8c2e27fa4e1c349139d25e62e189c2923b09c452643ad85862472129c03d12f105c6046817082e702340b9419d811e094a011c023033906e601981b8870f00d41d64385804a0e12020c025070d007e00f80408087007c0214b298dd62c0256bc2cd15ad262637589888f5702643d549f3807a27ca51ac02d146928f62db8a3c88af026422b43cb807a0f2a1e1c03d07850f1e01e83c6879300f41e443c5807a0f12025c0370095116604c845888a30264228445581321152229c09908a5032601480c8819700a406540cd80520332132c09704c9011e01b8046809300dc024417f812a05fa4b8c03d12e103ae01c80ea873700b41cd40cf8052033a0e7c03b039d06b601581ac957f025455f4aff80522bfa397c40d0e5d2c9e2e18692964b09bc52a4b2387fe131a590c3ff0bc12c7e1e085a8963b17d435a4b1b8cde10b433b443b87fe10ea58cc1a70b012c5e0998366962b0e2c1bf4b13872a161a588c5fd0bb610342bf45f982c20bda2fbc5f70bf201a2587c20105e91c8e39180728e3f01543bc871e961b274c3cd4b0b8bca1612584c12f0a852c1e0ad836a8e8b0e7424146ff84a6015437f87448eb31e8c3ac4b0382ba133a580c3110d692bfe050813501992bc60228106831b06340c582f495d318fc3684ae5950e19fa3a9c5e50b0d0cc6310862300e61d4c1984adf8822184a56dc20905e92b5e0d4872c95ab140c2414acb8a421b42564c58d049a06bc0f54abf82ae04cc0bf4ab78cb61e1e55f8786952b0ff41bf4a898a0e11e2543ca890f491e7e3d6878d8f3e1e342c64a81872a15fa53ec2fd05ea04dc4a64a698bca19824f7c60913dd29560e282a4949b072c1564a4189d21adc519c4c9098e08a409b897500d1289e1d3867f151611f24f6c56514f9277e27c84f700d1265e27984f500d125ee1ad8355054925ae22386170bce196a4a1c291051a0504065491d867a037415347bb92f61ec601685828f57105c22847898076277a3bec029005a11ba3b8c81d010d1da62dd85868ecf20c404347658a561d861a886cc8e471ec4391472f86ea1012381c029005a11c206bc07301ae1ca43ca872e85430d24156429985421df40c988570ece138c42d829910be11d404c80930ffa01e42688765109a0e9c38188730ec2141c565470385421df43b38101127e265c56a42a189e21344080819305321d9c42b84e310b613a4427877d0f12219c03b87cd00f2016c43986510a0e1c0c35786ab0d1224743df87bb05421eac3de838112460e6c3b487710ef6118c25884790a7e03bc41e491d8532217c3be88670c3e215c3b384e310b6064c28387cd0ffa25ac34e84c31092176c09389428e070a6442f877d10ce21cc30f88570ece138c42d81930a0e1344274884f13121c0c48e884492ff) (q (ReplayFast.packedGroup 6 0x196a5d3c0b301ed1a4e0488692974b025404c81930aa5271e30789c69747156c2fd8b9b805600b42c24a05940a025404c81010aad125e0be8496940b025404c855493c300d4018847a931f2e9c40d475d974a215239bc55913c1125e24b898e82e71cdc0b94729893e137c5de471d83661632356c4c90c3b2f9c238404180821a74450461b8b5e2f42020cbb70d3a2eb448a86eb0081101e1d383ce822714f40a7854280831a7448a8bad0dda1a7448a80410c36140c47b888f12262dcc3d6879d0f4e1ca44d788d317362ee44398871106e1fdc3fc8bad121e044c26886ab0d3e2d9422f8a4908ba24244ad80ab11020e042ad8b97101a17742f0861505c21c7c3c985f1088214245ed88e085c31114204865a83eb065c5d14113911e243c2818b9b177224544398871106e1fdc3fc869f16ca24242fd855b14020bfc4d8840707f21c7c2f085db09961e4c0fa8615022617c417081550881186e34e8bad0dda23dc447891311a62dcc3d389af13b21ebc3c1861d10e61fe416e890f0e3a1d74268861b11de1ab419189b10d3e24242ad83f90bc2176c26384cd0486058428f801104151d764408a9d0a7e230c0b5849b0586038408580ab08bd1c7648788f7111e244c4698b730f4a1e9c4ec87af0f0618744408a0717362ee4159887310e21fdc3fc88e108f203440b884d10d3e24242fd855b14020bfc4d8835b04fa28140cb88c3072a161230eca4305fe2924268861b94020e7e34f890880831a7448a8bad0dda0102181c39f08ed010634e89150082140c34e8913111e243c47b861b11020c0c5fa461b8d3a244c487861b09d223ba30dc69d11ee223c15986810f5a1d8c5fb80ed0a0611c45f384c911dd010634e8913122a010434e8881111e243c47b88ef06070acc34087ad12961d8c3d389d910e61fe427483030d72183c30880690186302c249861b11c10c0e27482ff136209fc1cc83028c3713a443987f914021ae4484860f0c2201a4061817b181611c40a384a707020e442bb811d11861edc22383cf139e0e744f6890080831a7447b8913111e0acc48786810f5a1d8c3d389d9122a2eb45fb804105fe1abc13f8303815611c2020c69d111e243c48982b30d021eb43b187a713b20c0c5c487af0f061e7402044dd891e11aa020c8f7111e244c5fb80ed122a116c15988710fee23bc274846b08e2280435c80ab17ce24242f2860f050213242668197086210141b7855d0b0601040b684dd0a7d01064478871106e1fdc47b84410c36187430b87070e3a24043ad875d0e6e16bc02084ba981b15642e44bf787020e5c5fb88c2981713a42364c098b0216142e0839a94870ac45214c07872e11ba602c5ed0cb51a4e047865e8b6b111c30f865a896312c42da82cb0d25300e223865e98031aac2634a7194e219725ffc4a517792fbe5f784c697fb17cc2bf4bfb8b0a20342f04a05879a111c02584b3140a15025fcc2730cf52fde2238b9496bb17945d141718a7e14f40a58171088a2d72098c447153a04c42a044dd8a82111426e4bf5870e2d622f4c4430bd2196a5f9c2710ad219ea5f8c03f07a92fbe0b084cc97db05c438e873697d707342d44be9891e2ef25f3c135014203225f2c13508e12dbe01a802f16de203a4f0c5af13c12f6e070848517b6122a5f1c3d710952f6e24d8379085e012c1e280e10586041c1ab8bda97c306641404a638bf61612181c30314c52f7e0ea859097bb1eb44a5859097b7038415382ab123a09cc0e68831046e0efc4db4b9b85661a0c4a88b9a97730acc5dc4bd9894e2ef25ebc845001e004c00887849043208433d4bd58dfa16325e9c4d5118d2f462ac89ea979f1a0c475498b931609fa5e6c71b0e56008a5e5c0110f792f26341882e978f027423c4bc58b76267a39ac735124a05c421f854097870e5c2c34bc181c204325dfc3d910952ef61cb846a837309f40dc89418332250251bc49301c20a9c1388273146e11aa5ddc39108d52ee64c58b88975b2eb45dbc2dd165d2ed6057845e971b13a43598b8d0d6d2e7e35b8b9f0d692eb65d68bb38d3a24525d8c55b0b012ebe0c5820a975b2d9434e869f121221cc3fc8b66975713441c08ace975309c413987b6846f08dc0e5848b0a3e2e6211bc1cb07822e620eec08b011e0772029c49b00a5075e119823703ad0e0e34187a7135e0e0a5d3c7c50ff628b25d2c7cb011228b21c1c7230e4e249438b8b8b07061c040578a4687070e0c22e4ba3870216125d0c5fb0c0a1fac30c87ec8883197432d824f08812e7e308895a973b15a40ff85dc97370c0c05a827e82b7056c1b44b998026003c01d4b818b0615fc0c28b80972f156c2ff8584972b00fc1ec4b938ab216ac2c04b918bf62ab25c6ca33064a26c44ba841b099a2e342384a338d6e28cc3594b6796c613b42778b66948313a435b86b304521c0c52085fb0c1e01a409b8141099a11c45c7c4310e5d2e360508b3e9717135c269871897130acc0dc4b878b5a28c2507c49d141d2cf622386190cb51c9642e88230e490e1e249805381c21212020c8c3088e223c22d8475070e0f5c1e78b3d007e0104268805302e2150a37ec1b503661bf259ec8f71186111c1e78b3d0702124c2354b858cfe23aa5c1c5830afe2e0611381ac947728ec2284b7f81c20a9a0dcc301033609f20c0c1dd03b606040dc4b7d8922) (ReplayFast.packedGroup 6 0xfb42f28ba09867021c014802b05760a423e8c02d00561f42531c55b14c51c3e016802b0e1d0a5e006800b0012179c14b855b0f452cde1a582f49517124c2374941840e0bf2285c20706960bf20cdc19b12810e8e28583a294871bb435a4a31951611ea3d8c7b10fc924662c386130ab6160a3e9c4e908e11f462d88a308f9b0bd42ee82ff0bca1aa23b5c3a70fb11c0e18882f4853f2cdc3e940f7898e1cea043c0f709a20a7c3f2876b0f5e1e0c3e680870cf2017c016802b12321b643d4833f1486140c29f816b0fa22eb43818368975b08f413247d1853e1f943b587af0f0603dc26887cd12321ea4281853f02d60cfc36c8679005a00ac16083670e071ac42c245c7986a1f5a07bc0f70f9e1dac3d28a070f9a1f443fc87030b8e290c16187a9067e10e46194a438f9a254636c8a968b8f034407085c68e071f443fc87cd0a061ea207bc7030fba1dac3d389d9001a002c00480f70f7a099c3c2826f0fae1f3415a80b304fe0bfc35b86d918690a7e006800b001203dc3de82670f0a1f3452187dd187630fc35b82ff053e1de424bc2b512a10a7e004800d00161f3461d8c3f0d6617943b587a5140e1eb43ce8087003600a401382c3092e05f43ef810701a20a7c23c836b0a062eb261fc6ef0f9930ee5e887cc9783126c2424bb985ce082a3e6c00d001600243e64bad8aa62e86126843d0cc12e6e28886cc8cc7198c2644b0b83820cec1554a43801a002c004802d0052290c2384297805a00ac58540878012002c00682970fea1bb40434297852e1a543fc4b07840e17723d8c00d0016002426884d50e06200214bc6e3010f1ec4006800b00122c1c3fc82970c7a18ec043834318821b3214bc2970d952c1e006800b00121a6c34a869d0f461fd43a885f51601290e26f873a8f9b1fd434c8c3a8f631ec43fc87cd067e1b2c366863d0c76199c58380869303149c04347cd8cf22e6a3a4c5bf0e911ec60058009001a1af45d68c3a8e93009c01587488ed70034005800901ee19fc3de474f82ce058417c474d940e140c23c474984c607ca387c5f30b09171e23c87de81ef310c07b800d001600242e387f50cf200ac0308c31181217ec3f5826f0d3e1f5a2e3c00d001600243d885c70b821e522e3c70f0b8e2ee43f245c7801a002c00487b10b76006c2d687750cf200ac03080f7186230242f284470e92196c2e3861f0dbe1fe23a4c00d001600243d885bb003603dc61887dd09aa1e843c18699153a1a543a885030b361fe2387c7b101ee30c43ee800d0016002424c8689093a12543ec87790fca02cc26a85ad0b761dd400d84470b8e1e6c3b5845e8b8f19e4006802b00c203dc6188c090bca196c30a861f0ff21b24365852b0a5230fa252c029004e2f0207bc00b001200341338785094a1f343ee89810ef21f7c2e387f50cf200b401585830b8216b42e187d90eea1d5407b8ba1148503de1d3803f01661d343a4874f0ec6281c387873307ae292c22f80f7087a140c268816b0aa61a242a74ba1860a30ea4c0c2cb094a260448cc7f90fa309bc34e87d68f9b12843be45c7894a1f7c006800b00121ba42e387030d661adc3ee82ff058a1a3c34884af09561de43ec82670f0a1f3415889e70fa11f36059800d0016002413f874d129616b42dd85fb0eea006c4e787ea8b8f2f44252c7df0f9a1fe43f280090016003425287f5123219e42e38ba0988b1bac3474ba197421ec2621c2670fa51ec633c87b097430034030802b181217045d087d88f9b09bc3e645c78b8e0024005800d094a1fd449fc4e90e751f36004800b001a12943fa87cd127e3106293873a927f0034004800b094a1fd43e686d3127e1b2c21c87d7010e191c34f87ea927f0024005800d094a1fd43e68167127e30fe1a78086927f003400580090a4a1cea3e6c26f001a002c00487cd0e752466006800b0012140c28387f90e761b4c49f86cd04921f341a682ef187a021a3e6c93f0da61b3412487cd00be01740308351010e246461ec433099d166e19c86df0d9912963ef87e50b8e134402e80610d4214043be84a5001a002400584a90b361de261dc26f0ea1166e2cd87d8987318f43c0c34f0d95166e33c802d001a002c004802b0b0616142d685c30b761a242f287750eaa006c1d3803f088e0f5c3b1859b0f021e6c54e865b0a06141c30a86c90ff1171e006800b0012171c3fa826f0d321f5a61bc33f0a061b322e3c26f0fae171c61ac69d0ff12e86006800b00122e842d68b7b0ee9198e21884cc8b8f1c0c36986b30f520b1419f899f13361b2c33184390b8e30cc06e80ff010e08f41b54c338052009c1558107048e05dc04345c7858a017c02e800916562d4425a82ab06d6171c1238264986312443be4c2f891a11b2616c5ff0bfa01a2615c0c5051d30a6193832900d1284635a86b30b0205145084c27823e1332612c2f704360bf2611c65b1843269c3404c1f8352160260ec1a90bfe17f41468291028201a260dc2e51155306642d8011001e1ff260bc2bf0549305624884828de31bc45e24bbf8022004c01c43a3874611da52ec39914b91f8e27188570fc5265e048808b177d1f8e3f189969827027c0644c118156262a607c2610ce525460598a5112a209fa5fbc0b301e5282e505868097eb137c2364bdb85fe09f25e8c4e30fc513d627a86b697731bcc4cd4bb78f3a)))) (q (q (ReplayFast.packedGroup 6 0x514034444f889e127c2a64a118db21e06325878093f3113c37a855693df168c2d083b3039600f23bcc83d0022004c007877893cf111426981d693bf050406449d787c628d2387c6d70e1d00260048c28938f00245df49c18012271a4dfc009185926c60048b689303002460e497d801228424adc009146525360048b9e928700245b3493f801228a2497c009173108de0048236923300245c6483180122d8a416c00916a901f6004807c903b002459948098012207203dc00900f500e600480388ff30024418407f801201fa01dc00900751fc60048b42807b002401e47ed801220b23f5c00913bd1fa600489ee8fcb002453e45f7801217da3efc00912851f7600489d68fb300244e047d7801228b23e8c00910111f3e00489b08f9b002451747cb8012256a3e2c00912f901a600480688f6300244a64785801224ba3b5c5210ee11d563b8870f8132025454246fd828a04e417c4537926a273a250cbb70f5903de004893f0dfa01fc2fd860f080a128429b80f68943002449f87550f7a2ffc3ca870f100a1bf42fd87a30c0a006c39c89c70cf200ec01e84a10ffa111c3b58471070215dc2d287750efb0e9c4fc8ab08ed7050437586b68eab002403f86fd0bf6183c2028739138e24fc01c803d0eaa14dc3b5898d072e127c2388b45026a133229bc00900fe1bf42fd860f080a1ce44e3893f00f62d0c23681350282133435b8b450dae14da3b5c0090f2a24fc37e8605003617ec3d185e50cf200ec01e867f0f5a1e744a5876b08e215dc2d28775139e185c402865b185e111c3fe476b801224fc37e860f0eaa01fc2fd84050e72271c03d81350282133435b85490db214ca3aac009127e1bf4307807f0bf6101407b4749894e0322387c0090e1d1bf649f86fc8e63086c5dc46fd8d661bf435c470f89222d0a37ec00906aa0d6c41846db826e04a2335c6150b5119a6108822a8b8f086410544a582760da20ebc5070a7906d60da81d70b190e86160833316490a7e16082aa852f12ac5b642458c7e1b2a0f2c15d01d504361e2848a81ff03a41564087889619b202fc6d50d99017626a845c805b131c015c4390bb500a632285250da1009e36886690d990076161800d81c22732005c2ad058603aa004c02d005600743f8802700121fb43028768801300743f880270012311400e82c50fe1002600e87f1058a002c00e87f100be01742e180ad0b821f640068009004e2e8c3f58775010e0aa4375800902c603fc068861700521a44086849d0fbe0e9c5588aed08f504363f2844702c60344006800b00121d543c2877901d60ac401f8c310fba02cc07987310f3a196c2f28b29067e01043eb40ff8dd21a4424a84af01d502b612281ce80bf00b40158b8680bb009c00e87f1010e01740058009058a1bac15282a713ce1a4434785ad039e020411d836b01fe03ac24a817e804f009c08687f8804f00743f880270fda1b6c5e24027867e002c00e87f10caa017c2d68027010e0b1436f82a50d96018612381ce8053021c014802b14d5017e02f802d00c200ac48c402785921b7c4f3401d803a1fa42ac829e803b00340058009004e1d540f2802d0056129434087ed0f5a1ebc4a587330b8e1c3c2ad858b0b1a1fac33585870b7a1f641d383a1074a201400e833f0d361fe200ec1af0016002400682970f0a021c3e587c5005a00a400e82a5055a0b0c0688779007e03cc07a80ad01661bf4400816d08de12343f2466b801a002c00486050cd51c3e006800b001212943f6802d0056161438786050fd619ae34b87f48b8f12943f6802d005618542e385850b061c3c33587eb0c4e2a5c3fc45c78c2a156c3f586270ff212e63718a96894b00340058009004e1d540f286810f5a252c043810d0ff20cfc252858d035e0a9415682c3053e156c3f586970fea1cec3d485211655129608687f9067e00340058009004e1d540f286810f4e1ed404386150c2e30ec36886cb0f461b642ad87f50d321ec43a887cd0e76081c2928980853f021c33d4297810e00a401582b90521079604382af05660a7a086c00d0016002434d86950f462e8c3fa4027805a0034005800900561f443ba82c10e92006c33f87ad0f3a252c61a85c50fb2043414b87df074e273c3d1855b0b0a17941608027005607940f581af0b1d0a5e3ce8c350b8a1f64006800900161f443ba80870efa1234564410d8016003400482c10e92006c3e887750cfe1eb43ce8c350b8a1e94503867d010e0434252829701c20a9c4e6833f0b8d0a5e33e800d0012002c3e8877505821d2400d867f0f5a1e7461a85c5021a252c14b84bc894b1f6401480270fbe12e425983a702fa26fc23d410d8016002400687d10eea1d2400d867f0f4a281c3d6879d058200a40138bd10f9e129408687df01a22e843b5847a97a3002c0068009058230cc3c287d10eea29443d6879d0e92006c5d087d9010e2f44564c7e5088e19ec4a5879d004e00ac2ad87eb0c2e2b2432f474985821d225e8c00b001a002461987850fa21dd452887ad12961e741608c35052f30ec61f85e5052e1fd43778bd10d6530fe1608027005607940f581af0b1930ee30a861f0ff21b9454b41e5810e09340f2865d1472187c19f87f8986b0034004800b0fa21dd401680270056161c2c181f30bca156c12687eb0c2e19725d0c02d004e00ac2e2858703e6) (q (ReplayFast.packedGroup 6 0x21cc3808425107a026404a847901a21bec2a984d115251bee37d875784fe2ae20c5c18b05f91ce61608a548e0309fc380886e8e470e0450a442584fe21bc21287018d2a1b9443946d583a6132433d826912bd10960c988530132025453644238846109432d427f8dde09fa2a4c401098d09fe2a4827f172221ca2ecc5b1123d15ce0e98af684ff297c03b807500f209fa2a4ca5f0d6512ae03b807500f21dc224ac291013e1f7a1bdc37b07890d4e1bd83ca83a7016c03c855b0aba101403b80750a9213445a285030a92134425587bf0e0221bc0e9856b0d661d5c36c872310cd074e2a484d109561efc3cd849510d6156442f80770ab6218c380886f012e024c03a80790daa219c56886170bb221cc54d86d90d021acc35b86cb0e821e9c3d685e50ae60bfc1a98bd713b2252c32e827d03e616340e988408a93156403b855b0e0221bc03a80790e721b54568878b10a615243b5c8730db21dac364476f87021dba3c5c5590aba01e423a83cb0e0221bc2ad87390daa219c24a886b10be218c04c80930cfe1e9c3d689af1296273c42683e707020e5c3b7c45d109d1b5604c809700ee01e430286710cee1b543294739892a21ac2ac885f0ab6218c380886f0132025c2b5867f0f5a252c39c88670b7a21343ab8193074e162c53a861510e61b5433947578ab6218c380886f14f22aaa39cc49510d6156442f84ab0cfe1eb44a587a7135e1e6c2af855d0e72026c2ad88630e0221bc3fd87c90c2e162c3b7819310ae138c4e783a909d2216c426884f08ba1714170838510821d5c38e86f88edf1c04437856b0d721acc2ac885f092a21ac33f87ad1296156c43186170b1a06bc33c897a8eab049c17d473d943a117a393c0e70915175633c82c1054d12ae24a89d310d5125603a807900b60a642ea855b0aba157c43184050e721254426849909561c9c29784cd024e2c12393c55b0aba01e414c805b080a01dc03a8b44892b016c03c855b0aba101414c807700ea125429cc503168912562a488730a72219c24a885b0ab2217c2ad886315a2175414c872710de1b4c35986cb0d6e15ac1a9868e8e4f111c4b5879b0f421e2c3c189cf0a7a214c26a8491109d15262ad8aac892b156442f855b10c614e4433861700b601e42ae84050baa0a6403b8075092a15245a245398ab6218c5608538892b0a6404c8095092a154c429850316f50a0e17f82828e4721cc2eccaf90d36218c34e88490ad2159c39c867900ee01d403c86bf065a1dc409385d909991c3e09384cc8bab156c43185390dd61752380c55b158d175614c868d0ab615ac43186b30a710c0e04b809514ad034e06986c884ff1c3c3b841b185321d520c0c8530a2e2e9206ac36b06720caa069c5110ee102c604b8093038a0b1c0f8409d8baa217c3b7884d12ae034454185b11082258434387af0e4202745aa8302813b2a0c4ab80d10baa217c2d8884112c21a1c3d287ad0ec61cfc2d588670ede21343fd80950126022403b80750f9201e406980ab013a042441e80d5007e0e8c13f873d13b61c045eb81b1016202cc3918181109e09445b384730e2e0e042218b9484ff175442f8a8312ae03442d8884112c21a1c3d28b550e4d034e541895701a2175442f85b11082258434387a50f4e26bc2d588670ede213449e8a8312ae03442ea885f0b6221044b086870f4e27643fd8095012601dc03a80570f9201e434d88630e4e276c5eb8be10e02026c069827f107a1a5417f81090ee221bc50180cc93b703444dd833312fd06c612781b103b51c9e4ab80d10baa217c54185b110821c9c4b0c0950126276a393c76f109a175442f8a830b56219c1d189ad0b6221044ab87fb01121a1c3d6873f12c2035401f87270c4a093c35f823503b5258606880950126258441e493d927a13445b3845f109d0e8e50383a29507175442f855915722e443b785d510be255c0688aeb0d061eb439f87a713b226bc03b807500f215fc2c08381032e2db45eb8ae7109e2da4055846915052b9e04a809308c202ac0598ae696db16040cb857f07020344575884d012a024c02d8c1f034621045b6884f073611841b980ab021220f401f81d9035e16925b6c3910e7202fc5b4cc0b10ad2bae04a809315d5255e03b807500f219fc3d28a0708f22a2449e877112ae216a5b3c4d110ae137c42d8ad38a0e2a924edc2af056e276a49ec099012a140c283854f10b51dbe2ea885f0132025404985af13320fac1f6884f073a0e045b3876f0e4226bc3d784610d0602ac157893d15a52d9e2ea885f01320254049847708f6140c28380d110b6153c268845d135e1e9c3418aeb855e043c49e883c8bab1fec04c809301121f245aa867f0f4e1eb43d289af129626b45038b63109a2bac427847908ee0e741d483ab0baa0fac1c085c50b7a11844208867178e187c35f815117a92d8e5038a4a95d7162423a8aeb0b7a0e5c43385d50c3e28b25aac50710b601d403b80790ee20254281809912ae153a5a2c4c70ee107be062846c837f06fc0f74b438bfa0e3c2ed843706fd2cce1998b25026a24a2592c2b9051d2bb615480ad054d2b2600b80ca950b08242f04a3385220a340a08a3294fb0c4c18a806894d709ac2af8291051a16042c18141083628ce11480688f2f1c1c3cb4a2f840e0bd412485dc945b260c2c54a29861e047c0a3449f883a) (ReplayFast.packedGroup 6 0x64a044c86b04f2247c43781b110e607a40df8867011219fa0dfc86f01a6026404b807700f21bb433986770b7e16ac020865310920c444c9408990de06c443981e901a602541e681d300ee016402d8aad0112185430f85dd1246217c1cd8a650d720c44424820b037e0102044c0d310b602541c087ad0ec6111c1ec87af0f061e944d6879d10de06c443981e90ff6022432f82870a0e0e8c54386bf0a8204c4078823102a22fb2143c86f10e6064c35c831112fd07a6069885b0bca0a6c0f1886710c6111c33f8619094106c6069885b012a0e040e98a9b03aa267414d85770362219c30a84470d0e1eb43b183cf073a078c43186170b42217a0eac4d114ca1a0c566884e8363034c42d85e50536219c2238c2281631cbc2634095812a074c02c805b0afe179414d81e310ce218c30980b110d612dc0d8885f03a602542bf829b10ce02c443580d310b6111c2f285830cfe1eb43ce865b0c2a168c0c289e5170506c60e980950afe0a6c43380b110d6034c42d844703c6218c2f28617029b2c3432d40b183a602542bf829b00b2016c0f1861310c6160c0588193029a2aac0e986d30d6e1a3c1448952829b2aac3698978816302541e680d303a6016402d84750afe0a6c0f188630c2602c40a68aab0da606c43468a0d096905361e6809508ea053442f81d30b0602c40ea8a3d170507560e98079003206141e185a48363016402d81d30afe0a6c0f1861305321b4c35b858308d611c4254867b01460a1c4ef40b181a6216c0e980950afe0a6c4338447029a217c23a83cd0362016402d81d30afe0a6c0f1861314ca160c238867b050e06240588b828363034c14d886710d6016402d81e30c26179423a81d300ee01d403c84b30cfe2a0c3d687a510e61e74503865b0c2a16841ce83c308ee0de428186c918021dc20a6c09501a6216c0e9857f0bca0a6c0f1886710c603562238617156e273a04ac1d301aa214c04a886b053216ec2e185ad10ce210442f83a7029a06c42c281a303d211dc03b80590ee6281c4a589cf03aa1e5c43141e980ee01d403c85030daa1dc20d8c05900b6078c4c48612829b025443580d510a616ec43385c3108216b442f814d10e6074c03b805900f2016c0d8858503c6184c32686d3152d06c62e181b083ab034c42d83a7088e1d7c1eb879903a6273c43185dd0c2a2f7c32f414d874e034c42d84470ff602243e485070c3e28b43bd87990ebe04c42a0865f0cb60f5c1e7824f04a2102401f81d50e32164439a894b029a1f0435f409581a6035442983cd0cfa02542d885ab10ce07a42bc853910c61f7c439809d096612ec5b387bf03611f7e0e9807700b218fc2ee880d030e1e5e571820a8a73065c42080d310b6111c1e681d300ee01d402c80790ae62f5c0d682b316e600640c287a70f5a0f0c4ec879d0d3621cc2d486150cb6179c43786d917b61ad20f4c0950b6221042d5886703a6016402d85850bca078c431861303d2211425bcb0d01a6216c223865b167a185443987970db2040436441e981a6216c22382b31846185430c8538812b035442981d310be12dc43380951266260c4e788630b0a078e2fd8424812b034c42d84b70cfa0f342e4885f01aa214c0d481e303d219fc3d287df012a21cc2838b62812b025c04a805900ae2a6c19f89a112ad1f7e06a885310be12dc03c807700ea19f41e685c903522f5c33f87a713b207a40f181970fbe21cc4d08849130a2a6443749a184de0d2415244b7853616fc0e98573096d1f7e069885b0a0e1a1c5b187a481ab03542b988448ed7099c07082bd0551035606a8867053616fc13c81d3096f16140d8c4b703610a6e302842481ab035443584f1053621ca24ac2670fbe125400a8aec81ab274c06a4425923e21ba06ac76b0bca268443785e710c60f344d0886f0caa074c04b809500ee01642c2869510e603542ee818704160ce44fe82e704d20d8c0f4880c81ab074c2c2867d012e025402c80570c7e172421281a901aa1b0c1b184fd06552686069865508ea064c03b8079133a280c50089a106420c4432888490b620102501c4750326267455749db802e04a23b5c79b01a6216c2238475032601dc03a8079123e196c43786151342218c30c876a9343074c03b80590bf617745008585030e0c4410543038db20c44181496181a22a224afc097012616c451f495786560d8a4a8c9a1036124f615d828c8163034c2d880b108d506fe2d880970126067c0df40b1816212ea48fc6970d322aa443148578dbe2dc23dfc0c508e1035604b809500b2015c06a836c837b06f415247a1802a03323cbc6d90e8114e64a8887287970e7403b807500f2214c1e5847706f214e23c5c26712b918ae3cb862a8eaf0cfc51c470186221ae237dc097012a0b0452c44af84ce305a14dc1d30d3a0a6a255c3790789034e38080d284ff19442ee41b183a619ea069c0d304fe21bc04c80950aa612ac2888aba81a7034c561884e81a709fc43780d31575044604a809300ae0444087809f0199034e37280d283030a9c5b082aa81a706c413f886f140a060425784ad10d6213434b867f10c61e9450380d310be30dc52544258afe16140f485c881a701dc03a80790c7e034a0d8c75710e61c0421281b110d62a3c34141b18eae21cc380807700ea01e40d844258e021d5c4398c370f4a281c3d389af0eae))) (q (ReplayFast.packedGroup 6 0x1eda50ec43902ce09240084a15867a01dc13382b90676102c1544a0d8c8619042054a0588021dea501c3bf0782003c01e49d5839615940088649163d271e009800f002220122cac84100f2165424549c58c8a1b424e0c5650ac600e2343c2b7007e1a1c4ea80f2937f0adc01f89949363087c132499983460a424c4c6490c96102a087c04b021d2616424848a8e13144c384498384b619c22fac26d04d61eda16dc23b04c9088e20e86eb04460da41b2813f05b601a410e82f905ea2afc0ab827709c604aa111c41d044601a409c86fd05ee08e413a82650bea083216cc2d906ca0d9c12f813f00d1260616189cc92ff28c433f497d838a0aa218ec31f063a01a24b8c4c9098e047c1fc806892bf0c64587495b8d3e22a24abc34f0b8d254e0cf858292a31bac4374205840a00424a6c64b0d95250e187830d00d124fe35c893386360c64034449f83fa0bd202bc057093d24c602b8a32925f015c535400980ae002248fc057138d246602b89c090e7015c4df486f80ae26c2435c0571301219e02b897c90c7015c4ad485f80ae253242dc0571481214e02b8942909f015c49f423780ae08da426c057123120c602b8830905b015c416401180ae0042007c057001d004e02b80129093015c5ab47eb80ae1faa3f4c0570fd11f9602b87e48bef015c2fb47dd80ae1f723ecc0570fb11f5e02b87d68fa3015c3e847cf80ae1f3a3e6c0570f991f2e02b87ca84a7015c12947c580ae1f12023c057008d012602b8048908b015c4b8406980ae01a23d8c0570f611e1602b87849083015c03a800f0026004401e85a6907b015c27584e700d120e61638b7e905315742af87bc9043089c14947fb80ae004c5e5476780ae149429387668fcf1b2c14382ac8fbf015c3f586128aab015c0d48c1f0b06106c51945518aa2155420a84528f93015c53e47c180ae01a43e583f5098d1efe21984cf134a131c3ccc139084917e61a582f504861b4221fc1670bf10e961d2843f07ad1e5e27384cc8f1b23bc34a88ec8f13243434a890e8ef717842ed824304151dce02b8011001e004c3a8476f8482082a39ac057072e2ef42bf85831392107411380688e431e3c390850714951cc6217837908051c9600c83fd04191c2602b83f900d2139408c84c88df7039c15646d5833e2d3a329c01701d5171e32586d0884b0574212457382ce13c229cc5af0b4513c60af84c8896f18ec36444b584c20db2255c2c5054912a620784048943133c26381390251126e0318500884b0294094440b80ae003c4e3440997a6238a1f7c3ef099e131c09c84150a010fbe213840b08a90c0e1a78302879714a432286c88607191c36542d18492193214dc0570022004c00787f4853301140f94287848e01d602b80748507015c2958b570022003c01d8039055907962b381e4846309cc41c417196d605c20f2c3ef1685078e0468bec83af1f9c39241d38c0e29720e4c439169906c62b281c8832715a4542419185822c2a088c26f126104062ae8b7481a708fc5d7409d885e12aa04cc1910e61025e0c385c68127015c008800f00261dd2044c0a503c901e602b800f002600443f6407780ae1e2203ac011125d016e26a8acd0d0d016618886b680af0224426805710d6170402c8873133e1bac55c40598e12015e03c807700ea15cc5eb8089109a074c02c805b013a21042e28057109e0e5c4cc84a70202160c41e829b03c6065c15a88630c2619fc53287a713b21a6c43984710db202ac14186b680af0224426809d1082171404b809300ae21bc0c9886701a60abc54d81f110e606bc0e2885f013219fa069c09d1082022442685c500ae21bc0c98867012e024c4af82c110be2a640f8868710e606bc04cc7ad0c3e1e3202bc05700f201dc03a857317ae1a644248089109a171404b809305821bec0eb81f280af034c42d84d500f201dc03a857317ae19fc3d387a5140e26bc02d805708b61a842808089109a171404c809701260abc15a81f1107a0714088849b0796293c22e409d813a1092080c089109a074c4f5409d813a064c4338101036221220ebc1970d0e0bfc3d389d904f906c603c807700ea15cc5eb82b303a2075c0d881e30d3e218a0d8c1d30afe06c44ce41d78ae6034c02041938132025c14d86ed0ced040618188730622027403c807700ea15cc5eb82b30d021e9c4d78101155a022442681d303c628042bf861b09a21dba080c65510e602740e8857303a601dc03c86510d36218c0f18820813b01e403b857303a2022442680d30b7a16bc08088730ca20104424891f10de0c4404e819303ad0276044884d0ae6074c34d809d10c60f8c0f188288203109419f8089109a16bc2de807700f21ea436c81010d661b2c0f1864c83d30e5c23841d584ce0ae419f82a48363022442683970702034c02b805b03aa140204ac0ab051d02264a88089036202543758424836306c40f18aae812b00640d88089012a074c03b805900f207a411889230ca216b4347858105a227140d6423183622aba0f4c099012e2ad20d8c4f1011302540e98089108a06c41c88a6e8363034c42d886b036221bc04a8381109e06fe26a8ace836306fc0d8886a837f21ac43981e910e6022442281bf10ce2af41908a42837f21ac069885b01122114223867f0f5e1e0c0df84250642075e5008aac837f034c42d84d103ae) (q (ReplayFast.packedGroup 6 0x225c56c8898842b197c10a865a98531a644534c2394ca19ea058c527010602c260ec2e3004d305e007811d17aa01a23fcc2c10ff12c5e09b8b16982b1b041b444a582821292608c56d182219ea5b5cb6b10b1304613882730fea1a643a84c0b91ae13544624c098e5e2f4429286ce8fdb01e40d887ec97ff027c01c4bed8bb6090c2f04be18382092a530c8d1113e298443f4bdf810219425edc69911612f5632381fb0bb92f4e091807a94cb09cc53241a5834a0a325e8c4330e5d1fc615782aa890f121c04f87f0840b15a410285dc978b04640918bc500d12f2e2638bbf09992f165ce807a977f05845554bb9875211da339c25d0ce523ee00781288c4f189c30f861911f1189e47d862712052e8e60a8ba3090d2ede10085e0975f0ddc27e42e396ce0b8a5d1c51f08152dc62b6867a88771494322843a94af1484241454d84d21532400caad040217742f083ff0ca10bbe0b1840a85c70b8c20c856d0af60bbc556833f17462dc46048469107a2ab4400867b14ae2ea45d2c2730d3a1d425d1c01905da07240b3801296e30b8c5d184df16e12e8e171833f09a20e045d0cb6d159e2c3a4ebc46513ad2dc619f82ef0ada15ec1718b7108d213a441e8aad15ee2e844008a570582097c33d8273053a00dc0f54ba180822cbc45a4b718af610641c08a350b8a13445cc42ed802e100417647d78dd61f5a177c2ef15790f86272806885df2dc417783e096e30b8c5b88b9f89d22aea5b8c2e30af615b420c84d1070228d460485c516e22aec2718b9995362dd25c8c26b04da1fc25b8c4d107022c84541857396e219fc3d389af0d32117446843e185c615cc1f04b8d961e2d2434e8b70970f2b3c4684b7b8576286227ac31d09e90f862b683e105c52dd6587804116e32b3c4524a9b84ce2a6a1f0c33b07c12db6452869d11a52c8636c87d6952f0af450c43e187c213c433d4a5783fe00442b48b2090032fcc0b1815f00f609cc0544573802e0dd417644f184e209cc03f43e187c21cbc00782ec87c3020c0af872f099d0bb617684ce85e32344567891085df149452b42ed8272057c09442e395ea2a5c1f0856d155a0b8c17883910ae60bb41778b690f910bb617786c70bba0bb433d42ef89920bbc4fe42e394020c6418d82e300d210342f042f1952e15b455683e115ea13c4400816716d20bc41c587c885e320040b383e1152e15b455684f1167a0bc421c8a3316471a5414d480189e22a5c1f08af50a92253c3e4c7b70d2a1fd22a6c7c9052513c61a483e085e3177c17884cc87c30f841cc8aa907c20e4457a8573152e15b4556854d0392003c27887728a9b2ab4264880102521d4409b86b909e31a643fa43e1952e15b45568af507c2059c0e4801316da0e542788aa9053513c60b383e38d321dca1f0ca970ada2ab457a83810a922db41f183e1072a1704278880115521532400cb23001d153640087f500fe1ef456784d51832153c1ab854c96db2cf41cd80670ef52a5e5b38a9696d3003c218870e96cf15b427e4a97952e2aea5b1c8b316c31a644884b579212230c48789010a6e23825aac31d144309b45104b4d8d3222b25a4c8b7168b1a6448a4a89951224525a1c64f00f12cf6206837507352c3e4598b0d8d3a244a585c31d05252c165fc807c95f32ecc45a4aeb9212179c48749cf939e2b9c34e8b4895cf010445b4ad18e5e0dd403f4acd86e60f0a563c3e108261142561c7f11039288e1338a2295831b6c35c4abd957a1a7434d88ae957b0e7c45b4aab81422aaa55dcb4b157322d434f890695072a0c4884ab786960d340084ab5868a0042549ca8f15252abe597869d11692ab612482410bb92a4e5498914955704d409447218b76170c02088a3116e229c45688af11561c8445849cf808222d23bec4470ef91e1e4e7878712d52aa63e786b895370c7454cc2b905192a5e35c83550d652a4e34a869b120d0b3e1678c2a837f244c48a88d3037e23da390c721139d2a3e34a8a898d2e2422542c8f700ba234a541c697120929f62af84fc94f30c6c03447d18b7a27aa27ac1a9059a0a520b6c6ef09ea1f420a9c16d0a7e054c07a4a31802228c2537c33b06d529b6331872f099917d62fa829294d730442384a0388320c724eac67905210396072848a8e471e743b1865b0e460f3a4c2c12f03c521260628a8a8e7715642d885a28d872fe403d459f82c209bc17e843f04360832240c59f01ff14ac29486c30d8a1b0407f82830cf201e207fc52b0a521cec0e680ff0cf209c452085a881ff073415680ff090206c239dc273001e073437d46c38b3e14a429586c301ce09cc007834f0fcd1b0e54b859f0a4214ac325884913aa1cea2cfc59f0d8628922cfc0150e4e167c1a783511405167e39382730da2167c37d46c38d861b444e0891d1482122a48fc03b05591b0e1a783510d862754501891f00fe158c4c282a30b51247e48f859494cb09c403d4a5f94b20bf24cec99d0d6e0c9448c4a5d81c20b0c1554a59847e0ab252bc34f06a2004a52ac1c1055503f623880fd08d5293e2dc83b3124d261600983bb1309038e1a880e30559290e1a880dd055529061df803c938303a44c440ff81fe0ab437d8989138228f401c40ff86a203fa51fc2c700960422519ca1d146517662ac85d8947b0efc2d44a3986660bda519c16708720924518c00f0026) (ReplayFast.packedGroup 6 0x20f42f084c305d104fe10d85e0821306fc2e0813f0212148c28f85210a1a06fc1088133098212fc20c82e3073615b42d68b71002622641c7823b0f950e3e1378af7071d04fe08485210a1a04cc26082e308ca20f409f8389013230940f38277158504fe09f810886ef250c17c413f826620f428f81bf09820b8c2d68b71072227cc04c8ad303ce09dc03e4109837e12bc099841905c606fc1bb8109049614040a2813f00c608442e18452895f1bac4274377842206fc09984bf08320b8c2b685ad0b820ddc59d88970bb615141cd8baf095d151609984c105c60e4441e809903ce309413b881c86ef06fc09985450a8e266a108c5bb037f06fc108852105c604cc26085570f96295c390823b8db62af2108c7c90266155c27187cb049606fc52b837706e6140c26882e3070215ec1c582110a4a149c00988b90c9625342d486af047e08ea45cc8b911e6237447e890b148a22fa45ccacf119e233445c88c9118a1df44654211837e1f24099855709c6225c1c082e30832295c00c824b071625b4108857b0f9613443e7822b04be17245468b7492db1f2c26082e88f931f342ab46db863225b22abc24b037e04cc26883810aae01765418b870cfe1e9c4d7869700b9155e0df851115250bc6260883d05d309bc61241bf94ae0ddc00c8133097e10642688381128a00ac5f685130026149c12581bf0ef6025c031821b0a020ba444c83810b622e62174cb310d6906fe29384d104021f2c0df869505e1092e1c88a5683cf09d40fe82fc8267295c00b837506ee079c09984c683cf1ae42668bef0cf60ba436d413394ae0dd41bb82eb03ce0b8c3e4824b0265114e36f8369175a1b2a058cb2b01621b2a125cbd5002e1b7c1628ac082671f241258a5706ea0ddc17581e705c62b6c0428081072204cc29a857b0b5a170c1c782bf18810e3e2e189ce82672b6c1ba801707160e3c0428453099a1bcc59f8ac102661a2c2ab4adb8a2612bc390c51f0a46004a257c0190b8616b40e7838b095e1c82569c52309222e8a289c50f0a26004a563cad311e12b0658b8b3e849716ec0f3ca5706ea131c52b8375002e1f240f384cd17de2b020f3c7c914ae0ddc1ba82e305d6092c563837517de14940098019002e133459f8063041e04cc36d81e706ee0dcc1c58adb0b91079e0f3825918292b1e12585110a4a2b1c52b837517de19cc0094b6984b62f82125ca5706ea0ddc1758a9283cf09641b181e704952b6e3258bea847708ec11547c9975e295a175cbef005a2fb400942e784ea2b6a13fc2eb098a2c2c016827f05fa0804103806902821f245b98b6884ff09dc173807d04fd2e4644c84c505ee09dc3e442eb899a0bac2f04b0b84ea2c2a5b9c165015106ee0dd824a8ce718f437186728fe300e401d87f096ab158427e4b5186321ae25a1c1fd03292ce613a807d00fe01ec5a14ad995b2006a24fc069061a127a585c20905f92c0e134830b059d2b6629b87a295a713544664a9d8d2e23e252bcb670131275e0c9807f1133176c5f6865081d730b40754897810a2ce23a2cbcb08d91a260e682a48beb2ffc57645918c3e16421b2c0831555026644c809905c615b433d86df13361b7c4eb868b0bea0d9458b84cc8beb1a2434586cd0d96302429385250c8e30fa27ac3650cf5101e60588de86cb13345f78afc82131b745cd40998af6026408484e9146a17141b284e309d213441c08b7508322a6a1b2cb210213026420c857b06ca16bc2d88a3508d2137c08484f502120d942d580990b5e28d426f84690b62275c20c84d10af60e04203804115ce228c44288ab116222445b98447154a1eb428185070ec6229c3a283ce880f101c5aa831d161617d413588050ffa1e54569801a82132d8c171809913ae0d942b685af146a225c2d584df08d216c4268867f0f5a1ebc3b187831696012c1c0888d121a23d44608a9d088e140c5ca85430da2171c43f816b0c922f4414d8b030211225e574863f101115ce34b87a289eb22cc0208b55161609ac3de440797222c2a1b2cba516c60b8c04c89d7188e15cc1cb84f5107a13ac2b684070cfe1eb44a588970c2a0d94626889391fe237c4ff88c086cb0984371836911260d9244bc6e3181e1b3c2158ac691270b0c5a88a24880f0b8c04c89d7188e15cc1cb84f508d210641c084070b9113d652b8acb086e0f12203c4d109ea19fc3d387ad0f6a1d8c4a58ad917b6101c6148893060a225a203cc4b0d52195c34c88a3115a101c4534c4d8436312c30a85dd16952b6647f88df121a23d456c88c098971a6445188ad13fe229a2b9c38116c613442b94c4785c6311a624c0dd0815311e28886e50d99310e1cc87ce9883099c5bf849480bb241c478805d119930fe03a840b055530ee28684c6986f1a744584c358d3a22ba619c0a5007130b60b28c2c986305742454c2f96ae244a616c15d099530ae3b9869905353046061846c805b0ffc0164099813222662b6889880570ffc0154ba99156141c453493d84ce24f244cc8990cf52e965978af891332ea41388ba481630a1c15540998ada304435c8099016222625eac4c9099a149439748998cf609c41398ad10db6133204ccc110d721acc2b6892d1132149c360867b040a177404c827300f922664968c110d7215b426484c7026e10340348bd5184623ea44bc8a311562b6445648939126))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8e0d38b96962f167404c4205840a305c03e4b0789d620f44398b9704321772408c3ff10212b061608a6505492ad61a08ab485df097c1b1413391a2294c44f402785de026401387670c7a1b8c56086ca804f0bbc04c8133004d2b1e31e83410d9d009e563802706a2151a563c34f004d04ce04c8ac702652c164e48471018612ea569c34d0aae01ea24dc55b09350bbe04c82ef0b7a148429385250cfe1eb44a584b90c2a18f44e3800f012600440098ad285df0264177802695b706ac41e821a85df026456382ef0b7a19fc3d6894b06a20d3c56d4ae3881e133a56dc1330d92271c00780930022004c30a8ad393fe1e52568cbd7060a1dca563c6e301312b0e264847102be2aaa0ccc277033104f61ff813c95830d441a781330a8d29ee3718a2494af18f425c450d8c2a12e2177c52105de14320ccc4c103310f76563890685df295c1ee8133004e18f417748fb91f6004c53d450d8a42295c09980270c7a14340864ab586a20a6a286c52102c6057c26783dd0a1920b61a5882d00f929e62648aab08e129d61a4876c85d7159c20082ea8ae7018c2b94a578a421b22522c3430a4e1b3a51cc62f0971036e06d80388227188c32b8113124927de10089f7128a1eda50ac059109928165e5847093ef08040ca49d7824e01fa4e7c4a708d525c63c286b892db11541f2413d902221da09dc13b027a0a3a0f7c4a703dd253613a82fa82b7059c0ad493184820bda495c1f905e91fe60098c18846306f411887f8837b09c40de492392861fea48fc07f0809233e00c85671409232e34c88aa9193159c2008810918b0fe40c9482d8ad209d441648b983260b9c449c3f91285155e13b85568c5318a41d5858a90ef20f44b8484f839e0aaa412c7fb12be29e240ec0090d711fee17b82f5023e1fea40ac69d183520062b388148ff7080403447c9806a00cc2c747898f9625c2227c4df089d19a649a8a748ca328541534633817e11c204cc1570cd21f242fd855b0b0a0264319819f034e1dec3e583f9155118ce0ab86690f9217ec2ad85850f1218cc3e6880d0bba17841fc83ff155219443e581a116091f3619081ab0f9628023e4c09915791e263e68669813219a45a4474985761d223aac4cf027221ca3a4c1a90ab621ac2c2472781b200e22fac2670b0a0a442ae855f0be915e62bc85fd12610f7624583dd09091876229883d0c391c862ad8af68ae7031c2b9466981322aba318c2b3056e21da0abc57702ad0ac615880f2813302642b584fc8a8b250c1378a3888a720f426442e388a624aa099c525096d026627e81330e021f2c18c83330cf20b8c04c427f868e2ad20cac2770ea904ce02e81331526156c3188669032a18cc3db8545005609fc5568167146119a6334802b04fe2ab40b385468c63156c13a8193041218c41fc83ff0bba06840348651023e2ab458546698c6615143de41959526156c0998195005609fc5568167164509fe01588990802131425f83f9161609fc5c84195952604cc02e867f0f5a252c3c4869511fe187c2c681af0ab618cc2a289d70fea0fe41ff8275041206540d085dd12e201a43288aad0df9151613b81270aae253c2678801155a0fe41ff80690a8a003a319c40106fe176c21b88988c63064c104819507fe177412386508ae720f4238456d8992131c08f83f500d1155e093894f184a0bdc267883d07c2051420785008133157c2ae86790132247a21fc4710e9211aa144c30d031a2d0a099c05d0b7e2a4c0998ae30ab6126c2708a31024a0d1c58585850213203408481ac826704cc549855b09c216fc02e855704d216140d181cf0ada059c0b2843f05120aaa2b6c55b09c2126c59145578ab6138424d88250bc21314591816704de0bf2099ca930b7e01740998ae30aad15160b185448aaf156c24d84e10a8e1614092880d128a155c0d683471615155e11281a105f609dc3de4547801e1fea099ca9315c604ca2a2c143015104ce54985bd0b7e0174099855b0cfe161440685dd0c2a1eb44a58695112513863198b0687c313841f0450d813a122a086c0130816043224dc3ff0c62176a10dc46b08e2031425d41338b7a13f42ae855f026606ce393821a8333309441e4183833206cc0c1445387f601fa1c7c3fb00250b8e09382f68497019c24d421b8132122a0dfc0990cf504ce04e89f70079042611282f8813315742af803880bb055c2d681bf02120b8c36686d905c6055c08481bf15d21b445e886490d9a171c09984d10702086c04c83910dca017210dc4190efe08442678b71024a09d42b9829a8423004c09284ce837f042409982e30ada086c41e83910132092c2618211040206fa125c1330436055c1c880990ada20f42d58109099e2edc0938b3916e1086e2b6813309a20e0427e8ba082af055c257821a82af04cc20c810904962d9c04c83750716086c2dd801705c6133c09c812900d2140404181570de61544345836704420daa10dc21b16422d9c04c80170266086c27783750212133c094808101061f2c1c580190af615b420c87cd0f9e172444c825f0cd1086e5b3809906ea005c12581090266106417184cf027204a40348501010602040ab838f08a614344a2821b042e1b941b4450d8c9a1b42229c109183a0e3e5b38133049613441c08b8c85d31b94512423b8c5e248a108c4cf03ce309413b8ad0837f) (q (ReplayFast.packedGroup 6 0x12ec0828a42972b00640c48b990822161202ec57700b91b5e36b886295b72b0c368414d829a16ac0d846c18dc61e020d8c5250a4e06c42ac8adb07222e520a6c14d09d2314455d43fb921a23d455288c0829b1444292852703620fec4eb87f9161a003c00d87a3088e05342ac8c64829b02c43b385250a4e1854360885b0536179c0a643fb8ab2192c292852718a219ec63383c307f61fb2633c39108e22fac1bc8bca87f7028c05383fa98cb1494293807897ab02fc2a647b38ac61ecc00941998696066403e41098cf609a453e839100260d34092810906ee08742c240f784ea03da5e9c30d04aa0d8a522c9190d72291420f43bd8ac60ef23efc55914fa15fc113867b0fbe15b413b803a95e705dc5794adb8a22149c29280b10ab2089c2c18b9518b22b6c0d689d704a6070c39d44258f321014254806508492e56292852718c91536134854d0626086417d4b118da2057c25484cf15670de458849598c6a2562044c0890559275e29285270025215e292864507fe04f4267856713ad00de0078013006d166e2ad873486fb11c45e580c906fa2e52255c9df05f10fee5ea847081631b7c0588525144902c605883fb0cf2319c36f800f06821b2c14384aa8163319c36f80b10a4a166c364843309410fee5598bf918ce02c4292807f07f6166c25040b190ae319c36f8bd3067e0b1429080b098d30cfc162818098cf1b7c293876098cb0f0c62c4c6398ae0de462c4139899e131c09c8b748363006400883c30c9606c22e3c34b0b8d0ef632483bd0b412ee621a84390b412b8e5dc82fc8eff049c4a78ae30efd16962d6818c80ef316403b88450b4500ee01d803d0b491ece1de87b298c31bac02c4c5f8026004401c4c5d8396315262dc5a50b42091c3274c598b4a0a1c2d04c4f8ab20f0c62787ba98af10cc21785a098ab168c21b85a498a70634628c55909f9313e5d785a4967710cc53e84cf024e312c59d423984720bd2626c55d0abe01f2625c55d0abe01fa4f8c27713e113862f9855b09c1080e4a7820303f215b403e4c478ab6080443985e09883089c2bf841100d1089e2c182270afd2ad655a81250aae2c2c03d4ab58102020c55a4c3f86921b3214cc29911012b7e2ae8af6926310743094039807a00e4245420d81060204092807b042208342078376882724c417d43eb87d60fa420984548953133c25484c8883f1ae420f8932948b0fd449946f189de1f2c48c8b1885b30894517422385b2088a152c3ff09990636378867d12ce063415286df0672291436686cb0a4a0a1c16289a0861f1f5c54942a58fae2a4c0c6c67d12ce156c199826f058a2cb45fc89cd054a00e40c688b9061e21ca569cadf15a60a8256fc50b00222adc56f4c2d8c0e2a02611c06500c6184a60ec06303561f123dbc70f0f6d2ff62c2805d0b010a8603a840b04de0a825dccc2504192c9e1648b26976709bc1524b9b8752162a416c34d15bd142e4168277024e142a56fc12516162b4e040852715a62ad62008210905b191c103882d0ace10042f14a558ab62ff24b3cab512cd1eae1638a548ceb19d43d5866e956b2b7c55a8b9b116e1f5c5194b9b956a1f5c599c69917652ad62938525156a1dcc36f83410d96191c3eb8aba956b149c29287d70dbe1a6414d8ab50d96191c55d4b0d801e004c008879495f3097c0d3829895bf2be44b3c9671165135e05a84d708bd259e34c891116422c322cfc1670b3d088e1118b288adf19542b740e384e6038a37dc2730df50c5618a8b3282db1bbc0b689670f9d110634984408d63157456f456b951a15aa2fac0370be90a2613a82888b2b102c2ca459f8102167a111c6b104450a0e2948282960f156c5834ac1867a2b0251fca3f021508de0e68236905b191c416456f8b1215ba176c2ed0a9114e62ac85388fbf10743ef46d58abe1b52599c26716652b1e3718ac6955f157c5cd4a238572288a4ccc26b13311c96042872483a715640e94a338d7a2aba363c6c71465015e114805685330b5c14c43838e2e0e0c37c85091771306e1708384976317ec5d841b78c4606dc2c64c198c42249224dc5f3093530562ad85fb0afe30542c04af995f21bac58b899e963719dc58d845095bf15fc56f837e925f068c4974c17883215fa57ccb17133e1b7c57c8b17133e1b7c5974c15967a303e5f68c0b812e178209ac67b03121602065c0a1026a032a5f0c41d082a19da58bcbe10fae2c5a2b5c5c3057e15ac57b4c098d3a22b25a6cb4d11fd2f8658b8bd317492f7e0418bde8a63157c298496d80f601fc03e88fa8beb00f403f896c8adf189c30b89088ad715bc2b585f497b704e457e4bd38dbe28925d7c18500752e8e2428483013a1e621b4c21f044a0da2431c4e910c5291659c8a448f33131c3cc84ce974315245e984c8973718440d08584973310cc20249cb93961ae25cac06508092dee0d48b7a972313a453c4b8d88be22925c3c34f0da12dd6041801707f604a42674b7394021324112813700d12c5e58b8b2101312dc6074840a90a71b644294b4387f2176a59dc43708660dfc03f4b3981060204326470987c21c2426347bf886e1efa58bcb1715751d561258754962f2c5c04c86470c8a156c0ab8b391676308c14d4b3b8132055c58b86450c8e0f8c59c855b18452ce63aa85ff172e2cc610c89448eab10042a48755119d) (ReplayFast.packedGroup 6 0x48c2ff80fd00f5081606480f1012e2c5c052855b0036137c263892d0dae26cc5558bf50946081432385cd05361dcc5eb87790b02294415a819714121e9a102c01b01e2137c263809713661b5c052892d07f2152410883e30ab60814439811d04772bd403e42118ab60a6c1028873023a2bd43fa409781e2006c05284df125a26cc2858102803703c405280c90162006c31780270422096c144855b0be6126c52a8c1d149a16042ee823b08a6081404b428981060a24275883d09ce17dc5ce84510ce2085c110821f128a288403d425b8036084406480b1004e0294317825a8513152426384c907f204642fb8bc484b7156c2f9849b147616042ee8671012e096c406421b82be1b42108c0a501e229d209cc1ab172d04362ad822681cb19141ff897710ad006e10d80f1014a032412a8b170512006c17186150c8a043433f87ad0f3a04e4072821085db152426483c502ba2692072c0a50c8a185406480f1162e1a6445580e5116104e647a88c1121a0396223865b0bca156c2bf85810cf627cc1c8818901ca01ea049c37b13e615fa00dc0c9014a03c410d825502720b8c00d83c90ab62bd440c86c28037185458b8093161a003c00887f90026271c250801b074e19fc2e984470e461eb209cc0f1014a032449683ff0272139c1e3845908750b8e078859c851303240788b17014a13a40dd8bf31741095610d80f1014a21dc12a8339061a2ad4173885705410956274860316a1086e07880a503cf191c2ce41bb89d22e441cc8b73176103c605880f1014a1d9c28588b303422d82078c0a5147203c20d0c6d910dd03c62938525014a06841768c2b014a08b4290851103760684176850301e2079c108c6991145079e28185210a2206ec05281a105da08b407886990cfe1e945038a4b114d03c633f87af0f061eb44a58763106623d446088df121a27fc1d38a270262111c31083d70a82052c07881e2837703242938525014a024c28582ed16990686293852501ab142c15040a581aa0ba40524135835618242c34101907a0d2409a40a5814a13a40808aba82af28844b6410181920354052883d09ce055c27483390aae0c342ce826f022215142fc864d03fa130c21b810100fd055e19c86e30d9904d6137896f184a18f431d8103824a0a82052c0a501aa29ea07ec55f03421602052c10301920354263809d099203f424580a502ba102c171838f09e2255207ec0d5098e04d406480d5098e132408180fd02ae066653c8b3915b5055e19c894f023e04941c7841f04ea00441f8849e826b2f442ce4109923201a435c82250b01040e06a84c7010a0204397834102062b2c3668287048629e4082c26f12f60442081c0d5098e0214397808114f2035426380850e5e02c410d80fd06822b1c26480c90efe047c1018c4d08e211ac6208be70b920414081825917a60d8c2b68973083e1b540dd40fd8db2218a06ac0d50a22149c29280c90162009c08480d5019202c401385210a22149c29280fd0126271c58683a70cfe1e942868a2c8213151c07ec63d0dc6097433a40d58162148428880c90a0603f426884e901aa04245a583fa821303f4260883d0a4a042455b81e6821303242908525079203f425f810109d21444293841f0332003a07ec5210a22042407e8a6d07320e4406481571642149c2928135014e0474052800f0cf601a42ba85710682095452c822b0fce0d041ad82a6826b2cfc20f8c230abe04d207ec10908e22f2c29280fd0032157c202867b08222b7207ec4710a4202c4288846b097602e406180fd02122f2c59080c901aa107c108855d188217241a787aa82131444292852101920f0c0848b8f07220e64536870f023e01a420f81a1156e157c144441f8f46006c3fe88050f2a1dd43c387f481ab241448589110bce0352084c4710a4202c4288846b097602e40648a7d021208443b3410994fa14840588511019214941e4834b0211084629385250a42275c0498211138d0426238846b097602e403e8c4d02110f0e28884570a420324058885b0d8a29f41e18381171e0e4438787a300361ff440287950efa1dd21e1c47108d612ec06180b91232291420f80f700fa131457142ed8db22132108cad91619035645f88dd120a23cc48580d511f904261bf84c507ea0ddc0fc8b0500d103260648109042214840a68ae90ac224b42648ac302be017403b42118c7e158429085c7027a25a42ca4109819214842ac81090c6a16ac5658a17162201da084c5590192148417686490c960424108883d09d20f0c5cf82270f32119424243c381920bb429085971382122a108c5590cf6131c2648bd1172a029c53c8a41186104262ac867b0a4229f413b8269148200e4245839104220fd400980df0fbe18742d8810885db032414ec5210b3906c609184a8819303240d8814d019231440d88ae905da18fc2b0892d15860f0c02e85a0836303244ae863f0ac231442928527101206c448b83c30fda01740518470829b18fc5748561107a20444ab8079868601e2064c14d0192156433d8afd0c6a1b4414e85a295fb2c842ac867b019205346288b9f098e133c275883d15fa089c1c88a64973f156462b872f0afe308c6204b1181062c42521c5630aca01ea064cc51173e01742ac867b029a314405884c9014e2b0c53c847108d61b4408c85991486128c54680c89487))) (q (ReplayFast.packedGroup 6 0x140c08680630cfe13543d387a50f5e26bc50387830d32117c23b847913c22dac29f88ad178e0eac0a580ef01ad018e28180270036214c01b850b12ce027c0868647097208b4486886d11fe1fcc41988b50cfe1e9c3d287af135e2764503878308ee11e41ce83ab0752034406a89e90322018c44f888d09ae0acc5c4812909a606e41c182df030504a63f9813302e10436429850b119623d201bc02710a6142c5b186c10036009c42985210c8e140c08688d711b6101c55280371175043601385610c8e140c5f580e3873a24e204fc0270036214c285809b91a21a6445240638cfe1e94503809b178e01f450f83811001009e013818d0dbe1e02013c0e300c6259c0138a8280c7148404f88d91642018a04fca5701c6006c1a0822d0a06027c59081011206040e34b890c8203040441388f111f20f7433f87a70f4a1ebc4d78a070f06117c23c84770a7e03bc1d5814b1309040633f87ad0f4a252c503847900c21a5c55c406181a21a5c03088fe804f1b641a08311004e1ada04fc01b119a2c8404f40e38a42284407180f180c62362071ca11150619fc28187a5140e11dc1ce864b0ab22faa058c8cd013f1a5c46840638d2e237a030c947035e174201bc1cd0a71009e3e584c10db5006e00d8061004e1444370844e804f009c51c8060804f006c1cb8037107a13ac03180b10036018401387e901e100de00d839700c6006c01b84c9098e02c403080270c6615cc04f863d0c76040c620855f0aba084448f409f806e027c56d406380360e5c031409f806e25ba031c0e3013e00dc058801b00c2009c03184eb107a139c3f480fd044e161c2ae821f12da040431d84490ce104060d888fa81cb095426740e3806e01840808062813f018401b8ac680c708fc01bc037072e006a013c5b3004d00de01b8061003616f404f826d0c6602fc41e806301e1027e00d803700c216f42928527001e18f404f84eb107a1fa412b86e30cdd027e030801b0b7a18f400b8015013e11c405e8bcb0fd210142c38067089a260c0d6409f802e018400d870f080a11342088672806f006c1cb809f0a4e1494030801b016215cc07189d700ea004401e803701ca009c1f3844d026a01a2078c1ab0b0d039631a85b30b4d038e04f857300c2006c62687e90fa1027e00d8397013d03561a781c704e20ab204fc5270a4a140c030801b0162027c3b389d70ff200445eb803d006e16f41f483e7094e10f42268779080a29443d787830a7a13442668be5087d027e2928061003616f462687350b0630b411384a7107a11c45f389df099a101400c81ad0a4a20f42388be7099a101400c8061013e083c31e834f16d1027e5f3894880c3006c1cb806080c7015c410406180c2018c04f814d107a035458b810c81ab0184031809f01aa13a40728ad281ab079c030409f80c6018449685490992027c2b9863301aa040c53c8b3500f50356040850b0251027e11f806380c2027c03184bf107a13ac2ad8b0710e62e5c3238c0a80c7027c03080630ae611c45e583f9027201a2051c1c10ead018e04f80630a4e149400d80b108d6129c051876705362f5c3bc8ad101e102962e289528147018404f8471179610042ad867b014608ea04fc5270a4a035403040638342018600d872900360e5c030809f00c6029400d80e3162e15cc2988199107a139c0d582270b0e157402b815681c708142d785590a62038c562803a814b018404f806309d213245c8821b09d218cc5c88a4315ed018600d839700c6006c05284e7107a027c12d8b17044e157c2ae86790b3a2e643cc833f055a17540304269834e07b212dc5af0ab2089a12ac42f06f212a211fc0a50035086e59c821a842301941fa807b025102964e786ac813f018c00d809f072e15cc05284e912320c5a101c34b125506ee1018b36813f018c00d8397013e13a4052c0a500360e5c2ce826f069219ec59d864d0aae3132052c01b072e16bc3ef409f8992253c08f843e80c702c40318905013e1a7c459409f8162018c00d8397013e0294319882915ed027e04f80b100c61d9c1a581bb0035029626084e7107a006c134854d17aa0c4c20984670421018e03184e9014a2aea108c5270a4a275c00885f4814b018c04fc34905e1018e00d83970a422ef425380630c662cac4f4406380360e5c2388bbd094e14945f384cd16420814108823f00c6028c04f80a51136241c457887d060a03c615a8a6a814b0d0415680f1035e1a0c3d6894b04aa22740528a6a84ab251c5a640a5921a227418288b080c70e5c2388bbd094e2f9c266843f014a0df40318c23080a27ac2c280190b8a06b211fc01b072e11c45de84a717ce133410885270a4a0d2c11f8277013e270c3f3423f872e11c45de84a717ce02942a242118a4e149400d89d7001e029420242058b5e2e7a0ddc397037608fc238820504ee027c156420580362ef4253839708e22f9c4ef8948837727c42358471094e2f9c25540f1855e0d0415340e387660dfa064c04707cd02960328393087d025e2b1856500f9006e058801b04aa03240788b17014a025c040855b037613ac41e887301fa089c2c08391034e1ef40e780e28377152426384c907f20464091806910e603f43de4097819203c412a8b17014a02c400d81bb16c5006e00d87210149006e05280f10036137c2a489b30192025c58b82050e12) (q (ReplayFast.packedGroup 6 0x9561a2894084a7249c4be42518b9e1d3a125c52b001d088e4a186eb044502f605e807a848311ac236839317ce250c17b417f893a1a2c24885ad092a15ec2b5413b827605fa11fc209129902961cb80a4847b16042bf81ab073201a211dc5590b5e08b65dc8c58843f0b34133886a84231904321800e841f1dbc1208157866e003a03ec26700fe106c53f407b80f601f203fc2cd16a60c740ab407d80fe01f4007420d8c7218dc00742058dde1f3c1b341ef907a07ba0b1c0f1007607142ec884502c60aa41df8a64840720f450241f18b8a27aa0e1c55b0bf61acc2bf841910cd01d635f861f11d1004636f830307961d940e1400f8026003c00881f100ea1d420f8c1c30d3a28c203ac40b00ea0ccc2e841c19376010201ec5fb0ab62fea01bc0110026003c01e80370381071e162833f0555070e0058770838306343b841bb8dda2c720dcc8d309aa24520d8c2670aa900ee2ec83bf038a16c42ac8c5501e21bec01d8271123a1b545b841a58e9619fa09fc057028a159c20c8375027e01a20ccc2eb0f6d065600588e91472239a0c0c855001621c20b8c5651486025c03f884081ef24cc07b82f682d31a6c473415f8b1623920abc1a500d105360c688ee829306ac03440f784ee03da09ccc57080904d60b281028267118446941298ab227942ec833d1089048e03489191501043633c837e820b0cf457941038a5e002c29a4101883a13ea04cc00b01310396049845e8163070c12c81f08127102447640798ab216bc2bf403989d222a2014cb31119d009e37784e3142900860d58580803716c460f400b80161444174400b804e0084005818d005218fc5bb8079031a0edc00d4029804e002c0c689590162314c2d68559173e19ec26384cf00522f6a00dc01b031a15642d683bd18aa1eec5fc8bae8053006c005818d016216b45cf8559004e131c267824b1262046460b80688017002c01380290072024a04dc6090ce1024e3df829c807300a4013803880c715642d585a0807325bc1378433020100a60058021004e018c0148039105a024c58b835101d21b344d2848501ca026c1d883db14ca0a9c15682c106c2073c0b48185023221cc2c340e5905a006c06f80e5134a0bb43aa83c48137006c25e8ba28073009c005802100c60d440138021001600a401c8093162e018c00d8acb0d9a026c2ad8c150afe19ec1c58a6481cb037c5e0409b8b9a3002049c027004201e4014c0270042002c031802901362b2c36680e5162e193433280e9134a121404983b107b612a4532858702462ebc15640e58902002a04dc16302be03944d24063801e317a01cc7890c06080418c8195128a026c17380388053002c01080270efe026c56586cd00c600a4371864c8053002c01380210efe026c565801b0052049425484c90032092c106409b869a2adc009803880c7002c01080271596017c3268029024a133c12a80e9136d00a620582531349002e013800b020600a438589668053002c031833f0051018e00d80b10206002c010802700f20cfc3b686d10c2a018c04d8b17169a041446584d50d321dcc33f87a7135e2e34055810d10f2294c3908890821b0b0c06e81770216060457884b2820b23d445a829b121a19fc3d387ad135e27644a5810d0e420412086c71d0b1a162c44681af073a04345604105913e135c3ce814910661fcc436855b02521344269854914ca0eb443f8a61056a02cc24b8a9f0702041418081970ea61102094c89f12962e6c3ce88330fe62b3c5da82e1000e111c1d3872280f32ba431f856100f104362a48bab1001040e0058021004e040c1a48029156a0a82081c00b0042009c1a4826f0052257c41282a10f960fe409284ca8017002c0588a82801702c40058aba812b0ae413380948017040c0138a250dc60cfc3688b390162155c00581290cfe009c36881af0c2a1e7a005c26f067e002c4d041038042009c512859d0c92040c5a5810c8207040c150410d804e02c40108a250b3a192414d8abb02070cfc137812502062b8c0e5897a820b262c14083011799040e092834d05ed040633d84cf024e312a06ac3ab01a903c60e2873a81df00d4018847b102d035e2f582510cb903562828476813f00d4018806192fe205a010c02101ae0632010c02703ce009c5638027010a018401080b101e202044ab8b87162e0b44143823d14ba1bec250872f013e021421280d500f9027e00d83ef013e120c25e83e7008e0b0413486b08163009c3d4406180c20d2c28580210102021401380f115961b341438243020901861a5802712de09bc12180ef13e20c6c18c87c114fa01f2010cb2101ae00844b3850b1505008601381e716422aec0108027158d008659080d70a160d2c058822d02520b9403089030a16006c33f87a7135e21843d28a0713c200843d6894b0f3a009c1a5822d13222e1c30a8b9b13fe043408040618252040c33f87a5140e1eb44a589910c2e14dc5cd867f0f4a281c4f087a7135e00843d6894b0f3a1a4c086806108f104a654e88fe81632c84285801b016104362848707124a1d6c60d8acf0a7608545c540ef8376080c3e540d7804e255a04fc379094100de2d6855918b1009e2938525004e2c8414d82a107c5009e0138037031a158432381cd15c100de013850b0a42214c01b80639852237a01bc027013e142c01b8967045a) (ReplayFast.packedGroup 6 0xb40c38219041e01a4252811d0992140c4fd816b14522e9209ec381122604f456788d2827b2454487891313a61ee4547855b11ee23bc0c486a905fe2cbc3cd839107320e5c06e87fb118628bc19b8aa506ea003c281861502790ee64778a8f076e156c0c4857e876f16bc04c43b38aba02da1d5c68918920a9a1d4c0b908dd0e9e34c88b6803300642b4837c8727119c5e580a10cc610121b6c25502ad0a0620a83e4829b0534450872106090536182855b04f2053212ec28106d905360a684fd04b90e3e27e8ae6829b1bcc0a6899e87071ec411f437d8bba1784219840286f70bd41bcc347068a003a1bac90f14e623da0a6c5ad02990db64778c5316910ca606e867a864f15bc480431991fe243430b8906846708cc20984c9099a10c40074233824a258a087c65b0cc2084c11986fe818f031c3f58327021d031e1b68919018e0ca4238857d07220c621b6c37506da272c171c55f05c50dd6238836d87322072087c4f90fd624640d5836d052619e4087826a86db1fac0d584f9123211a42c28aaf05c50dae3118c18825704ac06e427f867e09fc182436186662eca125c52904950b1e291851f001d09760208276810f1bd41068087041a003c12e866e84a70b1c070825312fa0efc05f435984c619c21a8c381168d0cf619d833d001d05761338650802b0d440ae801486a330cc0ae812a869f12341e08482869716c404c427791521f5c1a54029831209dc014858084ef158413b434d83622dec49782e38aba01ea16fc2df05c50d2e45a8ba5001620d21a1c0bf0cf50c6e5ad8a3309d21af455e831b0fa62f2c1fc8189065713a4554431b89d22af40c48c430d710c661358292862f0fdc3bd430f8b6204a6094873885bf002c55e42d1891e1cd2072c45b01c90666005819884e7002c4fb41a589aa069210dc1610435030613380c08447088c630425584de0952066ca4f017f09c4066407b817e01ea08dc11b00f5045608a807a8243048403d40e781ce01ea05cc0b900f502de05b807a824f049c03d40a1814201ea066c27300f5005e00b80cc8257005c0954015802a04aa0f3c0850102040c0f342cb8dca0c0c16f4287850e23ba14dc69511dd0a5e2ad869d09fa22a2143c8e911ca238c2da88bc806f1b7c18186c90d9a19141a1803684ff1b7436686cb0c8e0a1a0dcc1b911ed09de5fc8bf300f5096e2d88129007508b626a8a52831317ec00580fd1749047608e807a82e324bc05d828e82732c2c50e897681fb21cc2fe80fc8233133420080dd13f903f608f854481d70ffc13f40dd84ea09da06cc3210e821ad40a18918818b06fc57640a781ba03640754097818613ac2364077818a2a5a032c07700ca13b427184ef0f960994187818d0016314c2d685590c2215fc07e8097008e19ec0538bb90232316c16883731469029e00580a706e62dd462d40a7827201ec05384ce8233225c5dc800f18b60dcc53240eb8f6601ea03bc06500ee13bc3e58265061e06340058c530b5a1564308857f146a0dcc62d8bb916e9025e2ac86f080cb019416585a5188901de258818c80cb01940c6855917f101960c68171012e314c27a818d0b5a05c404b822d18ba0994187818d012e08b400c81710536011c03285ad052e115403b867b154206243dd4077812e063411685ad02e203ac12d84c9023201dc48e425b812e0994187818d02e208b400c82970b5a313c005889704b50a5e0c685ad18761ba414b8c4e845b16b40b8807b099a2fbc2638137045a2ee442f83bf0dd2040a0b8c5630aca01ea04bc4af04ca063400584110b5a025c55981710271025e219864f1732020404b8c62861f1bac42d4305860a002c187430585c60c041828313968223b2182c6d300b22ca419c841d04450c060b488ee85db189410a42e9810605e428c855085cb14a425b40a9815201ea171c95b11cd099637385bb0c0a099434783590d69099630285bb0dce19dc34686b30d6a152c5f08145163601a41ef82250ed108e63668343001d08de133876b01c20eb411b42058b7a30b2087c3910b09012e025810f110e002c020888504de081444683110f8e047c093826512be1f2c11c42658016223c34d888884731e1417382eb0fe1088633f89dd13f50816443800b0409085e14e86ca8097220c15782b500961bbc44686e50409050613783630282085c17a414184de08e4132404b90ea05f4025810f06d60d9c0878221175a0b6c0a086cb111d0506087869d17662212087c33f0666223c34e8884809721d40be804b021e0ba43f1410f90ea05f4025814106da09840874141911a21d40258141067e081634a888e828321d40be836b0442043e1f08886809705f4171820505ca003c19e80dd06ce0dac110810f095a012c083814113020caa087c17d13f2043a172c17d05c908160be82e3040a003c172c44b05ca154a174c32309690b962878886840b05f419e820509e6182c35942e384ba29ba16fc28714490b4e2c085870aba28d435c41018d6e040435a42d18932170455083b90e6e10b41f541bf81b206fa136c5c305a509ae135826d00f5030606082bd051d02ee05d807a8043184401042878a360a1a162c6cd05431b2c59c829d8872040a14dc6eb12f10a260a4828c850f1474007427784ee01ea140c7d711dd096e00a89ed13de10dc32742598c822c7a12bc2c11399)))) (q (q (ReplayFast.packedGroup 6 0x219452d867901921814436869909fa211a064c10710ca06fc43480c9031d041e0df88690192296c33c808f012204a434081070b5e1eb40cb879d0ec619845ae8996837f2de436f86eb10e206e634a886c8193296c0cc80c910d10666159826710850326064830483270abc190828c81931e2c064418f9726065c0834129811e02440838681032e1eb42c0879d14d103ee35e8180819303ec06485610b02062442a40fb90860744406818f032e03ec43680c90ac204a44348b810b4618fc34a825c831f15f407d886d0ac2215400580ad128a0ca40a6c69d108d03ee0648bb10386065c375886901f6210c094c2b3020f1a044d181dc81f71f3442a40cf8fae2152064c0c90b5621942d688690ac2023c04580cf10860acc34287ad0f3a1cfc0ed81af0cd61a4a067c5ad0b5e212c2d580fb0b5a21a415b80cf107503ee43288690ac2023c04580910d0a1eb43ce873f0ec607741ec8197070229a42c240cf81920abc1338579075a03ec2cc81cb039a033c0078291051e06ac185831d04160fcc2ef40fb8ac216a450682a8819f15842cc81cb039a02dc00783fd0bb503262d7884b0b5616b42b080c915ee210a064c39d10d21584159886510d2023c04580910d021eb43ce873f0ec619840ee83d30bca07d2056c0ad074d02c61338b24815b062405682750ad222e40c980c9066e0ffc51840ad8d42097405680b100cd02b606780c507c2037409380ad112608ca067c30d04e503162b3840105d62edc1f040b1802e126c27082eb015a28c406e83f9066e248a056c1930331029e119840101b9026e3658c690c8a04d202ec00b10350086377886e8037099c3b580ad16fd005e005801b122a063c00d800b1226245400b84d10042019c34087a7135e2cbc547826f0ab6138424d8a31068e049455a8b0b0a0612fc17882c7026a234c4708a85148e282c1c080ab073a0dfc05440218016006c5d2800b00362a2413784e507c2311c10084c307fe0db417e401b8016138c010801b0ab22a342d8838e804306e43e58aaf09de138c0058107004206ac0d38219044a19e42ae8ae7024e0bea00dc00b013207840a64017803601740a1800b11420314157809b002e176421b81c50bb2058c2d8833d025206f414f80cd182603ec56680b1014d005e04d801b00ba050c15780cf0f422bfc00b86c7187a0cf204dc05d0286002c00d88a1018a0abc07880cf0f42005c19e801b0016228406280f1019e0abc02e81430f42005c0ef809a819f002c00d88a1018a078402e8143107a11a426f81a7037e1fa42c34017819e005c39380bf054d077e005801b114203140f0805d0286143c21581bf0fd20d620dfc00b0036228406281e103be06fa0f0c5c30131077e00584ed031a019a0dfc05d0286002c00d88a1018a01a40d381070a02019c2338b26820f06e448c85868137017404183331556002c00d88a1018a03c40a182af099e2c5c20783ff084e10bc034825f034e09a4151848b01360c1448982b505322d5a02ec00b00ba062408383051225041e02e800b0036228415a8881020e19e42ae855f0e4e02a44c0811d116e24645a241078016006c45080c50cfa0d2c0c486f115250176005801b114203140838bfd034e1f2c48a818f12260d2c02e857e831f002c62983a6820f002c2ac8107031a244a083c55f0aba156433c800b00362284157867d056a026444081bf01520a9c154811d020e161c0dc805c820f002c00d88a1018a0abc0d381df03c21f2c1f08069020e019c1ab8be0818b053444782b31225006e157800b0036266410181ab03521f2c1f0814d111e019c48982b7030e063c0f6888100ae0a1420c857f0ab20312101c9d5052a015c5fe401b8016080c489814d031a156400d821f0609080e0a1800b0cfa080c0d181ab03521f2c03483e1111e107420c8067056e061c44083b30afd080e0a182af0016080c146867917fa062448c8a88840719f402b8bfd0ab20264501858683db0c740c7c2af130d017620c805d0cfa0abc00582b5056622044478bab11a60e5c41e839108d2119427584df034e097c05f806703da18243e2818f16361c9c1538357147d06e61c084d1001613a446981b90ab20634567891283730174010c7cb0016138c3788021071d061e2d5809882d70c841338a98827b0c2426d86a8808f123c42484dd08de2724023807b00d20ec4140406780ce2454575855b09fa0e9a064c33517da0fe449140a1935e135a033c8ef00ce028409e89151226243c47b8871106e03244618a89088e1a5c552855b0cfe083c2bf87ad0f5e02641a5879d0f06162444783750846150c127814f0c5503261dc8914814306245444067827a134447781b908e211ac0b588c3076e03240c48067030e184c33c855d0abe08a410e839301420bea064c57f0ab62a4a033c067037204f426888ef08d605ac46184a709ba0edc2388411082e1e5c10184c7044e2f9c21a8ad70191089e5f78103098d083e33f89a70cc105ae47788f70dee244c487867f0f5a1e741ba8615041e05ac5498189168505ae487891309a22a4c0c482eb02d5061e2bf82270c2504f637b8913121e23dc1c0813d11de06e402e839107320e5c46184470cfe1eb43ce876306ea0f3c0c3820f8ab2156c1934187873a18540b585a1064d05ae33f87ad0f3a1ddc12687af0f0613440c48bfd0bba) (q (ReplayFast.packedGroup 6 0x9c403807d100600cc01781d9032e00740138807005e00c415c807701e62862013c027013e200a013c029105e0acc34080350ffe00a441782b300e220ac03080271066007405d8823006600bc3d686990e7e202c0ed824d03a61fa419982c3128605ec1b14035805220bc4078071105602ec4118033006a2a444df87ad032e1d8c5f8855901dd01c6407809f100601c404187fe813f009c41980bb022a208a041c02710661a64405809f130101c600d8029105e033c019802f00e200c43e18035056e1a1c54889bf0f5a1ebc39f87630e66076c1eb80f50426110c097812080c300a44178031006a018404180e1106e009c08e40e1901e033c40f80e1003a123432a80bb10461b944dc851705d226243678341001d045634c83a11015020e041882a81c3007405d88230a2a0d3a043cac7001d020e40780bb104600bc01a85590b562e4c2bf83810106207c070820d028e021c21e8a3b07a2285c3af881700cb281c0324087803a02ec41185590b5615fc1c88b9303a6021c3368671029a098c1af8069035a09ac0b840e182e6007405d88230ab216ac2bf83911726074c043814701c2201c08a823c81c3065c00e814701c2200c0d38069022b05d408a40878176208c00e81d3004e05fc41940838176208c2d58173003a15642bf83911726074c0138833010e05e40418069028e04540bfc9430d32202a0a3c197033e068c40180e1100d045605e8115028d038601480e1105d020e0bc80830dea0cf41b44173803a02ec4118b93029a20f440d414d805220bc0cb80bb104616ac2ac8c1d034e201c40180e185660382013c01d0176208c013814d0c3605cc41586ed03a616ac3e78b1b0d7609843f54173804e207c05d8823003a053430d80cf101d05362fd8827131e1b6434d88368253007440b80bb104615642d782d0804f0074013881a820f00a45e440ef870216ac2c140e1805220bc019802f1329027e00e8029105e00bc018803501c2205c33f87ad0f4a1d8c50383d507ae019423e8381087a207c281881b0946137c2a780f908e5007600e88030176208c2d8801d100602ec411809f0f4a281c12d80ee813f02ec4118559005220bc04f87ff003a200c5288683100e0abc0d8409f80ba007440180bb10461e9450380ef0b62094a02ec02903010076014882f013e00a441780bb1046007415b82b30ffe201c11b881a803b00a4417868110261ebc3998107100e04a43ff801d1016017434e8836825300bc0188bf6820f017441b81070d3a202a090c70502e5041e01780330f5a1cfc0ec81970176208c1858267057200341b0831506660a5415381cb1592039a067c029019e20ba07dc72910350196018803508fa141c09440298176208c2d6881b18a6002c2ac802900ca2e9205dc7c90f221c4407d8817020e02ec2c48033005e0484403826d100605340ec819705aa0afc4de8494829b02ec07d8817020e09b4157868f02fe1a42090c78f0e6604844098107017603ec40b802f0062283c4bc87ff100602cc1584121820e02ec07d8b7d102d041e083882e819f0f3409040bb817606343d6894b019e04a2090c70d16dd02ee090882f105605344038033005e02dc40181870332203c05d81970356064c0d4838b072a09ac0348171055e26520d4c6e3106e0484417803514aa19a44134193829a201c0cc880f024220bc01a831d06ba181c22686710c2a26a205dc199101e053440381930175061e090882b030e206a05dc14d100e066440780bb072a2a6a05dc5830b0e19e42af855d0fd202ec1494199824220bc3718837006600bc01a867f0f5a1d8c4a583d50b260e0452a8826816f06a449e82cd0b7e06a413181f3125e0c7418f86070f8a161c2ae89d5072a02dc0244193863a181c589418f891e301a079c0ab01e61ffa0a6c129029a063609081818cfe20ba037c4ff00de0ec405f414d824220bc0a682af01f6205c15a87ff001a202c01980350f5a1a644a588330dda1644415414d806600d40c0882b0dda20cc0a687ad0d32252c405859304de27f44134181824220bc01980350c3e2f74340414d97920486090812980ba20da090c6eb023b1a5441940fb81f6206a08bcbc3034e1faa07dc0fb105e00c401a897e820f00cc01a867f0f5a252c2c740fb8b120632067c033006a1642064c55f0aba0ea2048c11d0151023e41a88ec809f08241008121022e0fdc034401b8036013c0838868803706040dc801b107e013c43485b7188a006c41f804f059221a2046c48f072e2722045c11b00d101be0708839131a0e1c036c435067901ae15d85c5069901460d4816a809f0144432867f03021eb43ce8763009e1a4a028c0fb025221b2027c615003620fc04580910c32187c430885d038a15842d489e5073a16e45f1404d819a0c3a00dc01b10a2033c4348181011a024402688590a0e2a8c2a0404d819e21a40c782b7107605f41598843055e19fc3d6879d009a219437a804f061627d2027c14d030101360c0806b00da013c037804d00a203240eb808f0122187c32f401b819e21a40c782b710760acc4218199055e060435e80c903a21dac00d800d030a211c0c98b32831f06040c781290371063e0c0806b00da013c037804d00a203240eb80cf10d2219430f8c210d2504a6376875c819f03ec067886c81f703ec34a8870820f063442a40c9820e) (ReplayFast.packedGroup 6 0x44475800d00d61a043d7878311c61f842f685ef0d4600cc03b4095802201ac00688eb11c604f426d83090cae029a044c04703a22d0400888eb006e2254006806b0d021ebc3c187ad12961e743d389d90f6a238c04480990146025409e84db06121964053cb091315028e183821304f902662228c04812b1f8403e822f0b19022603588e30cba300c2f288bd0ab607c2023cb41008e06bc13783330b122fcc04482ad165a039a044c26f066601ac34a88ef01120ab404a8a24808f09bc00888eb001a1a043d6894b128e27f4473401584de0ccc2c4806b0c2a187c477896f0d96011c04482830a52081c00a408984de079c0e789a112f60b0c044404786661b2c4b7826f139a0ab41ad81cf0132021201bc0370e42239a01bc69b11de00dc4768a230db2036201bc69b11de07540d7803f11ca011c3d6894b128e23a405b8036804f1b8c0138c390495009e3718761004d01be0378886813304444b782070495023e36c899c80ab239401fc03f18a222a201fc03f011e03fc19f86d9048a239c03586d9067e01540b087c712b502560b28054811f023c45487a9007d023e1a48ae902e1022e0a8815508f10056137837b002a0bf2040c24900f7059c21c800e80d702bc053404f840e0804027800f07e61c940454047801a02d201fc69911d900de035801111d6003401b88c70d061e9c4d7803f012a117a01fc0370d4202bc04940378d4200dc43d8b03011d00de00888eb001a221c01b88bd007e1a8403d8197132a06bc023407b857201ea01bc2b9006e01ee3968834806f00dc03580b0806f1a8401b8185008f07543c64037851603b405782b904ce2d4c03d838905c603ec0d58205008e026419e803713620b6c0408653055502661d789d0806f0ae4133833d06c604ec0ac815c801b1a840478037001a2b5c00888eb110e0adc04c887a806f003401b806b861620d201bc00d002223ac035888704ce0adc43d82af0d420a3c16780ab118e0394509803680d7003400888eb00d6231c350809316f601fe055873c80d701ac45e800d0022238c4758267014623a433f87ad0f3a041c2d8807f11ca25ac47340a382160032035c06b001b225400888eb056a21ec15780a3001a20d2051c6a10626004447588d5056a21ec1598887055e1a8441a878d066609bc05189cd075a19fc068800f0f4a1d344e240b98b8a166a001c34904de18ec14e813502c2000a05ac011179d02be3508b4105961e32053c16d11d902962ac80a5019a19ea052c5af0ab20e5c52d826704e22e0a04dc55f014901965dd846d08d602e406183990abe042202ac2171449000e2cf818b05590006001800100a900762c4801d00ca196c210815e813305f415e830b06660d9c37a814080c301843a3405580aa0e1204bcc530021005609b8014806302bc05a80308043254404b8311014e23ac04c8021102a1f644a8886f0132025c18880a70cfe036c3f588e904021aac3d6879d117a2394223861f0cbe0934087809b034e172206dc7d90042025c188867f0f5a1e7405381a10e02179414340a789d225c408f80a7184d025e04c809716b502660d088ef012f254404c809a807308d40a8808680532d945ad88b6803321bc0d080210926044c2ad80290fd613dc27486af012e00640208038812f08045db837d0e620ff408b8482805321bc08986b906aa0d6c51b40198ab6006435c846b08da1f3c1c6840d01721c4c2f0401985ae156c04b81a1004221bc3f584f700321abc12f802908d202e406d8105001e14cc5568bed05de1cc407c848881b70eec54a402985ae2a2c01480db06e6248206dc0db06fa07ec00781c90909025e27480970e8a25c41fc87ce8137156c2fd8bb10afe0e641c887cf06560df450082190fd5006627b87eb09d207fc00c4037970a004600886df0dd61e32008c979025e052401b814700220c0c13f833f0135051e0a4812f11ce051c0a64037825e00dc0b8c8e70f52053634b88ec825f097433e812f0f19052633e8b7911d504be0978b5a828f09fc132833f0f52266c49d82c5049611fc12381c6825f23ac5948c61083a0ccc111410d821a0372042c0850102040a095c00b06ee0bd410d812a80ff1d241cc807e80ab01543ad4129817e039c5764121872e0fa41f6842906a61cd208ec05d0f2617c208bc74f0a6504562e284f9022902362e28be9011a045648c811681130d24044894882271aac6088784821f1ae411587ea821716fc083c2bb069903ee0a48a9a81eb1614606858681e7156c607858481df15a42f040e18c2a03c431340cf84de003c1a38ae2817708041bb4071824e1332018c0710061006e00d8b5e813f006c087401d803a006c1b54087803a006c1974083803600740cd4007803a001a03ec01b0dfd01de00e801b022501ce00e81e280e3007437c4065803a006c4924061803a006c039405d80361c7a02ac01b00a900d600d871a8067006c38c403180361c5a017c01d00360cc2014c17701be042a013c6e305ca021a00ec02f004e00a441780bb104600743ff82b7006100760198267003a009c03b82cf044a07bc40d4033805e009c014882f0176208c40382b300630134401402f804e04a4017881f020e01943d2402f804e03ec00e402780ba018400e8027100e01c4415802f055e099c5a987e8805f1ebc39987ad0e7e02ec4118061003a))) (q (ReplayFast.packedGroup 6 0x2c008802b0d2a100426689b50a06159c5d282fd05ee3094103813f00ae0f84163837f0bb6019c470839d0c2a18b457789008027002c008802b0d2a003420084cd09a226d42b38ba50102059c2f18809040e234c0098351159d00460058ba501ba00cc0088233006e00ba008c00b006e00cc0058ba512860fe44bb80108067002c5d280dd00660ffc2e985d70b9a0bf455681568067133c0058ba501ba00d421c813900e213441f0883d01020bf410382c7026a02a401980378d2a02b201acc25049201ec267402b880200ac266403180162e94018802b024d00c6261800b174a08240c480ee805f00ac0058ba5005e049c2618976805f002c5d2802b01ba00c40a2814309d608fc01780908063002c5d28011041215a41c1402b80162e94014801f0062237c200856700162e9448889b50a0600ac0b3826f05ee04fc071837e805726d40058ba5006a23241f0802b020500d614e83e10a260314100822904920be2018c00b174a00c44da8255058d00c60058ba50053049408f84010ace03f46238bed00d20794007401180162e940148119002200be468800b174a00bc199801f00162e9406e891112520bdc44f82ff092e1c9c43f402f80162e942b38401136a00ac0b28379006a004a014c00b174a00c4008802f0051004641e801109ce02ea017c01f01561344488873d11a100a60058ba5005e002c5d2826f005100d61038bed083a0dda014c00b174a00ac1bc89b500520bf410382c68053007c01888df00162e9448880a9136a00ac1bc82f7027e24dc014402b936a159c0c4802a8067007c468807f122100c60058119174900be06e80a88053140c25f8477073a200408680a8804f129c090401f812e09dc33e869d003d008e2748002803f003400ec00b000500666138002802b049c001401186f20a941ff84e7107a133c4a1820101020bec33c8810801b09744894009857a099c00480c10511000e001800d0f19000e0018054801b000c47280150032235400681670076005400681610006239400c88d5003a00dc03580410f8e22a2006c00311ca005400c88d5003a23bc006801111d601ac4718533078210e4031823b11d222f45ad8aa5062213445008168803b28441254019802a000c472806b08ea00fc29640158006239400888eb006e225400a88ef00320acc443800311ca0e845ad4019802223ac01b800311ca1a0c00c88d5002a23bc006869b11ce15845ad8311066609bc1d087c705ea0b9c4af81ad009e00742ed8a8701a20ab42cc8bb0803b000c472801511de1a6c2fd88e6803301ac00188e5006e00544778019008222a434d8b5511cd0066001825b11c9003600188e50a0600540068300802b1b6450889e304710036281800311ca003414b88ee801b1b6457d40058ac2071412c833d0e720a7c05f80e9141a28f2001c00d0666000c476800500d60054006801906020c4436c86cb187e092c12186b70dfa040200ccaa700190016035800311da0034002801911de0c440dd816880331bb4188833900be1b2c14e815b0cce2c02002c00311da00342c4806b000a239c34d88ef0db20ce41508c3e800b01ac00888eb11d219fc3d289ad001a000c4768005003223bc5ac807480330c4436c8339187e1b2c128829c800b235403588e3002223ac33f87ad12961e94503808b001a0b7401780d5000a163200ac01111d624d400188ed001a1f644748589003a23bc30f801111d60b74035858d0b160e7400a88d516b218a433f8ae50f4a26b401c8074802b007c00188ed0b120084006801d11de1f6401b8019091e00543d289ad15aa01d4196826f12be1fac120401f800623b40068589060200763ec831103421b6419c80590d6a1fac27b84f9043a04aa00ac01111d600dc44a8a510d0221ec159806e801b000c47680290db2023c4ad88e70bf6264c3e78975083203ca001c83500060a6a002c235010d000e00288e9004e1b8c0358195097230fc2e58002800b0044035800d0d4223ac01b889511c61a043d387ad0f5e26bc3ce8783003a231c04980a1000a111404c853d0a861884311814f045a01ca002c01111d601ac4718037112a0074463801f001a1a043d389af0d42024c34b88e701421eb44a5873f0f4a0b742c487e1000a0174443874300460bfc34a88ef0672117c22e82e704f606d40fb818300620dc400a815e80471f8400888eb00d6238c00f800d0d021e9c0508033135e2ed43d787830f5a252c4ec858900b6069413e804301060dc40af401f860e17bc0d24005802223ac01b8895001a01ac34087a711c60074463869711ce156c350878d0672024c4d7845d08be08b40e880a10f5e1e0c3d6894b0ec61e744ec85890fc200d438a872b003e0014018802306de0dc413e80dd02be0bfc17b82f50c2a0b9c027811b10e6176a002c0350eb200cc00281b7070a01f41d28c0300ee1dda021c62100ed007601b8895002223ac006806b0d021e9c3da87af0f06011c0e88b410112025431186210e661eb44a5879d11c6027c18386a50d4e007422286610a8614f40ce814f00c100760e8806b001a238c3f08035006601f438a801d0eee010c45e81530172129c43d409f806e225400888eb001a01ac34087a70f6a1ebc3c1804703a2022404a87ad0f3a276447187e1131609f405580a30d52134426c809f088e07a445e40a38c42) (q (ReplayFast.packedGroup 6 0x1eb44d7879d1296288c0b582b90156068c0d5806f00ee280435c8a8d11c204cc48480891232240455883710a6e035c049871d025a0004003400f80a20012004c0c7000b000c0b6800515ce00d400f800f002e01a2002c003114205b447b890f0026004433f87a70f5a26bc3ce894b000a003c45b8009008601bc012839e8013000c0b688a1121e23dc00980110cfe1e9c4d787ad0f3a252c002800f008a0b7a002c8d31202074447b890f0fee230c00284471212022432f8947045e0022008c2c1002a008c00c80310056011c03188b7007611fc0088038803300840134013858203c42ec8163009a185421b88c3011a17940434009888e300c2f4821509ae01f2001c00300260c84004860f00f5004e0098019006a30da009ca1b0036000c0b68013001e00bc020889100521a043d687a51296281c029869b006e30d460485fb005900de30f82c30d7e0cb42c681af14ba0aac4b088a6805b0b0c0168079067a0eac1c580be805f05b4009800f0006010c037802505bd004e00d802f000605b401b8041003e229433f87af0f06004c16f4037805e05b400282df06220ccc3e3826f00ae016448c870100de016c0d381fd00e100162fd855b006a001401b80258bf600142ad8a0100ea1f3c1918325004a019c44c8bdf053a012a00dc16d1029004e01a855b01da023c4518c150036004c45386430b2e025c108402f8006008c5ec816d002a0c6c00bc0230e02019448c8493002d0056011802114021f3c1cc80250079000e0018015064205ac0d5806f1402006200ac003002a00bc61b801f801e007a017c003002a011400cc69b12050056001801900d20b7a001c16d00e600540288a2302d60ae406581a3035601bc5468077000601842188135010a0cf44274015805e00fc16f800f8f8e09bc02c805700aa2464380806f00ba07e40fe800f002a0ebc040403f80e600fc01782df003f0c443e3826f00b2015c406891905a62d9c00f403f805e03840b6867f0f5a1e7401f82de805f05b403985fb0ab600d4022802f00822db43418891115621e405987a70f5a1ebc4d7879d0e6601240278a0109a22922027c2ff0f9e0e540364049910a224405987d50ab6172c350808f114618545d3844714e6024c0b782150239011601a855b0bf60b0400280490b8a2ec40d3806f008901262fd806b0ab6012403f8a01006f01bc02f804f16462cf41cd85db11322f7c21c89db006d01fe3e7832306ba025401280d3181e07aa03ac55b09fa0b042fd883114021f3c1918355046206f418b400581e200140268641010d01ce0638069063500ee011806117ce11c41c88091007501a601180750f8d006600c8c36808b011450040218ab617ec0f8807f004100ee01d86b9081a1f3a02cc3330e05014e2818053175100fe160831106661f1c55f805706c60bbc034824d009e29c201ac31106661f1c13782e712be1c0c103803f00aa015c00a800f0f0a01a42b385db087201ca00cc311004600640458970805f18c4017402b95ea09bc27e855d006a005402c802b00720d1452f405980b21abc04140978072037c2454073809e01ca047c5fb0bba176c4068b3d14c5016602c8b0100be2462033c785011d005e02b806708e211ac0618016812315c41a1406588d601941cc8577127d018e031846c80cf000c5c7806080c7019c031846a80ff024403f83990fd62aa2036c585032e29da023c387146e01b427f401980461ae44b8860100ae0064218804706f203da025c04b0075025601285e08127134c170846281231564533402d8ac21904016408f8bb60094034408d8cfe269c539408b80ae0182039c025007501161928122805b012c2ed401b93ce141c33f8447026208843d687a5005a1e7450383a308f2052c00d82ed00e500a613c82b3005d009e0528029004e002c08a81e90b8a0e5c022891b17ce1f1c16f4045801604540f4809b0aba02f45ff89190d661ae41aa85d4804f17140528045004d0226193890e805302342e282d1031e0b8c24783970192026c2ae8487073a2ffc0148257169500a601488ff113e21fc18c82b51355021e2ac85d90b622b342bf402b802a0182006c02b001901c6043867900e20bda043c67b0b02161417985c5167a00da041c26f09fa29f40388413019e00e40d98037076a0272040c55d162900ae34d802a80ff15642d88b1880df017c037407b809e1ae203bca8d15be04a203acbe708e20e4453e801480e3259400a406f809e01a2035c6b50d66013c3e7406780762efc0014063971e1cbc1b280608007133400140618992000a02fc4ef00050176261800280b713040014057823e000a02ac1250005013e276800280970ffc00140478802000a012c3f90005001e01280068087171457c403f8412013a016c7db005900be025802e8077131c0014039858e000a01bc4cf000500d62ae855f01cd007e00f80f48067007c5874031803e30ba017c01f111500b600f87ee8057007c4824029803e244200bc01f0975004e00f85c88023064419d81c080170044189800b15250046001800b174a004400980dd024e08242b480170bc603ac3f2401780162e94008802b002603740938695024a047c00b8028805700440058ba50026049c06e8125023e00c4014c0fd0ad223140168069001e0b645a7401380162e94014801180162e94137801f0026) (ReplayFast.packedGroup 1 0x160004376806b0c1a1f740378a2a80030074000800d000200d40194001803a05b4001890f11ee0014190800911a6003c447867f0f4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,Z1895,Z2787⟩,⟨⟨(R u71 Z311 71),Z4031,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1293 u25 25) u58 58),Z2214,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z563,Z4157,Z563,Z563⟩,Z1486,Z2381,Z3321⟩,⟨(R u1 Z795 1),Z1693,(R (R u114 Z2589 114) u122 122),Z3761⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3964,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),(R u7 Z1965 7),Z2812⟩,⟨⟨(R u65 Z399 65),Z4062,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1362 91),Z2261,Z3158⟩,⟨Z618,(R u96 Z1520 96),Z2420,Z3380⟩,⟨(R u114 Z878 114),Z1749,(R Z2641 u123 123),Z3831⟩⟩,⟨⟨⟨Z162,Z3982,Z162,Z162⟩,(R u71 Z1150 71),Z2019,Z2844⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,(R u96 (R u91 Z1406 91) 96),Z2306,Z3245⟩,⟨(R u70 Z676 70),(R u96 Z1569 96),(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨(R u91 Z929 91),Z1789,(R u114 Z2687 114),Z3884⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4005,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1204 96),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u91 Z510 91),Z4131,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1449 u25 25),Z2357,Z3298⟩,⟨(R u71 Z727 71),(R u96 Z1632 96),(R u121 Z2525 121),Z3654⟩,⟨Z980,Z1837,(R Z2751 u125 125),(R Z3921 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R u6 Z1924 6),(R u114 Z2792 114)⟩,⟨⟨Z315,Z4043,Z315,Z315⟩,Z1306,(R Z2221 u123 123),Z3095⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,Z1500,Z2389,Z3331⟩,⟨(R u65 Z826 65),Z1721,Z2594,Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3970,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u71 Z1991 71),Z2823⟩,⟨⟨(R Z417 u105 105),(R Z4081 u45 45),(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R u91 Z1372 91) u123 123),Z2265,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z627 u69 69),Z1526,Z2425,Z3386⟩,⟨(R u114 Z886 114),Z1760,(R Z2646 u123 123),Z3860⟩⟩,⟨⟨⟨Z189,Z3988,Z189,Z189⟩,(R u71 Z1156 71),Z2043,Z2849⟩,⟨⟨Z468,Z4115,Z468,Z468⟩,(R u91 Z1410 91),(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨Z686,(R u91 Z1573 91),Z2467,Z3563⟩,⟨Z937,Z1797,Z2698,Z3900⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4009,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1249 121),Z2161,Z2890⟩,⟨⟨(R u91 Z519 91),(R Z4136 u45 45),(R u91 Z519 91),(R u91 Z519 91)⟩,Z1460,Z2361,Z3302⟩,⟨Z735,(R u96 Z1637 96),(R u121 Z2532 121),Z3710⟩,⟨Z992,Z1849,Z2756,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1056 u69 69),(R u70 Z1941 70),(R u114 Z2797 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4049,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1319 u122 122),Z2252,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z579,Z4165,Z579,Z579⟩,(R u96 Z1511 96),Z2411,Z3339⟩,⟨(R u65 Z835 65),(R u114 Z1727 114),(R (R Z2619 u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1118 7),(R u71 Z1999 71),Z2835⟩,⟨⟨Z433,Z4086,Z433,Z433⟩,Z1389,Z2269,Z3204⟩,⟨(R u6 Z648 6),(R Z1558 u32 32),Z2431,Z3436⟩,⟨Z899,Z1774,(R u114 Z2677 114),Z3866⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3995,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1176,Z2059,Z2857⟩,⟨⟨Z474,Z4121,Z474,Z474⟩,(R u96 Z1414 96),Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z703 7),(R u91 Z1579 91),Z2484,Z3591⟩,⟨Z951,(R Z1821 u44 44),Z2736,Z3906⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4013,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u121 (R u91 Z1257 91) 121),(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,Z1468,Z2367,(R u96 Z3308 96)⟩,⟨(R Z760 u32 32),(R u1 Z1644 1),(R u114 Z2573 114),Z3719⟩,⟨Z1002,Z1880,(R Z2778 u50 50),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),(R u70 Z1949 70),Z2808⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4057,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 Z1351 91),Z2257,(R u61 (R u57 Z3112 57) 61)⟩,⟨Z610,Z1516,Z2415,Z3373⟩,⟨Z847,(R u114 Z1736 114),Z2627,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3978,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1139 71),(R u71 Z2004 71),Z2839⟩,⟨⟨Z451,Z4102,Z451,Z451⟩,(R u96 (R u91 Z1402 91) 96),Z2273,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z668 70),(R u96 Z1564 96),Z2435,Z3477⟩,⟨(R Z924 u27 27),Z1780,Z2683,Z3876⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3999,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1194 96),Z2063,Z2875⟩,⟨⟨(R u91 Z503 91),Z4127,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u96 Z1419 96),Z2343,(R u96 Z3294 96)⟩,⟨(R u71 Z717 71),(R u96 Z1624 96),(R u121 (R u114 Z2516 114) 121),Z3635⟩,⟨(R Z975 u52 52),(R (R Z1825 u44 44) u52 52),Z2745,Z3916⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4018,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1269,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,(R Z1478 u125 125),Z2374,Z3317⟩,⟨(R u96 Z775 96),(R u65 Z1679 65),(R u114 Z2580 114),Z3756⟩,⟨Z1032,Z1886,Z2783,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3945,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,(R Z1900 u69 69),Z2788⟩,⟨⟨(R u71 Z312 71),Z4032,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1295 u58 58),(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z566,Z4158,Z566,Z566⟩,Z1487,Z2382,Z3324⟩,⟨(R (R Z814 u25 25) u49 49),Z1698,(R (R u114 Z2591 114) u122 122),Z3762⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3967,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1099 70),(R u7 Z1967 7),Z2813⟩,⟨⟨(R u65 Z402 65),Z4078,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u91 Z1365 91),Z2262,(R u61 Z3166 61)⟩,⟨Z619,(R u96 Z1522 96),Z2421,Z3382⟩,⟨(R u114 Z880 114),Z1751,(R Z2642 u123 123),Z3854⟩⟩,⟨⟨⟨Z164,Z3983,Z164,Z164⟩,(R u71 Z1152 71),Z2023,Z2845⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R u96 (R u91 Z1407 91) 96),Z2311,Z3246⟩,⟨(R u70 Z677 70),(R u96 Z1570 96),(R (R Z2461 u44 44) u64 64),Z3524⟩,⟨Z931,Z1794,(R u114 Z2688 114),Z3895⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4006,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1207 96),(R (R Z2143 u44 44) u58 58),Z2886⟩,⟨⟨(R u91 Z512 91),(R Z4132 u45 45),(R u91 Z512 91),(R u91 Z512 91)⟩,Z1456,Z2358,(R u96 Z3299 96)⟩,⟨(R u71 Z729 71),(R u96 Z1634 96),(R u121 Z2528 121),Z3656⟩,⟨Z981,Z1839,(R Z2752 u125 125),(R Z3922 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),(R u70 Z1935 70),Z2793⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4045,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1312,(R (R Z2222 u105 105) u123 123),Z3098⟩,⟨⟨Z576,Z4162,Z576,Z576⟩,(R u96 Z1508 96),Z2399,Z3333⟩,⟨(R u65 Z830 65),(R u114 Z1722 114),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3971,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,(R u71 Z1993 71),Z2832⟩,⟨⟨Z421,Z4082,Z421,Z421⟩,(R (R u91 Z1373 91) u123 123),Z2266,Z3198⟩,⟨(R Z628 u69 69),Z1532,Z2427,Z3388⟩,⟨(R u114 Z889 114),Z1763,(R u114 Z2674 114),Z3861⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,Z1158,Z2045,Z2850⟩,⟨⟨Z469,Z4117,Z469,Z469⟩,(R u91 Z1411 91),(R Z2326 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z691 7),Z1575,Z2472,Z3564⟩,⟨(R u91 Z939 91),Z1798,Z2700,Z3901⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4010,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1251 121),(R (R Z2164 u105 105) u122 122),Z2896⟩,⟨⟨Z522,(R Z4137 u45 45),Z522,Z522⟩,Z1462,Z2362,(R u96 Z3303 96)⟩,⟨Z739,(R u96 Z1638 96),(R u114 Z2568 114),Z3713⟩,⟨Z998,Z1850,Z2757,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1069 6),(R u70 Z1944 70),Z2803⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4051,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1320 u122 122),Z2253,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,Z1512,Z2412,Z3341⟩,⟨(R u65 Z837 65),Z1730,(R (R Z2620 u49 49) u59 59),Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z2836⟩,⟨⟨Z437,Z4087,Z437,Z437⟩,Z1390,Z2270,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z661 70),(R u96 (R u91 Z1561 91) 96),Z2432,Z3437⟩,⟨Z902,Z1775,Z2679,Z3868⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3996,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1184 u32 32),Z2060,Z2858⟩,⟨⟨Z478,Z4122,Z478,Z478⟩,Z1416,Z2340,Z3291⟩,⟨(R u7 Z704 7),(R u96 Z1614 96),Z2485,Z3610⟩,⟨Z952,(R Z1822 u52 52),Z2738,Z3908⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4014,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 (R u91 Z1258 91) 121),(R Z2169 u122 122),Z2909⟩,⟨⟨(R Z551 u44 44),Z4144,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1471,Z2369,(R u96 Z3309 96)⟩,⟨(R Z763 u32 32),(R u65 Z1670 65),(R u114 Z2574 114),Z3721⟩,⟨Z1003,Z1881,(R u114 Z2780 114),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3961 u45 45),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1091 70),(R u70 Z1950 70),Z2809⟩,⟨⟨Z368,Z4058,Z368,Z368⟩,(R u91 Z1353 91),Z2258,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z612,Z1517,Z2416,Z3375⟩,⟨Z856,Z1741,Z2632,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1142 71),Z2005,Z2840⟩,⟨⟨Z453,Z4103,Z453,Z453⟩,(R u91 Z1403 91),Z2274,(R Z3210 u122 122)⟩,⟨(R u70 Z670 70),(R u96 (R u91 Z1565 91) 96),Z2437,Z3491⟩,⟨Z925,Z1783,(R u114 Z2684 114),Z3880⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4000,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1196,Z2117,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z504,Z4128,Z504,Z504⟩,(R u96 Z1420 96),Z2345,Z3295⟩,⟨(R u71 Z721 71),(R u96 Z1626 96),(R u121 (R u114 Z2519 114) 121),Z3641⟩,⟨(R Z976 u52 52),Z1827,(R Z2747 u125 125),Z3917⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4023 u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1286,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z555,Z4154,Z555,Z555⟩,(R Z1479 u125 125),Z2377,Z3318⟩,⟨(R u96 Z777 96),(R u65 Z1682 65),(R u114 Z2583 114),Z3758⟩,⟨Z1034,Z1889,(R u114 Z2784 114),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3946,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,(R Z1901 u69 69),(R u114 Z2790 114)⟩,⟨⟨(R u71 Z313 71),Z4034,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1300,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z569,Z4159,Z569,Z569⟩,Z1488,Z2387,Z3327⟩,⟨(R u65 Z821 65),(R Z1716 u50 50),(R (R u114 Z2592 114) u122 122),Z3763⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3968,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R u7 Z1978 7),Z2815⟩,⟨⟨(R u65 Z405 65),Z4079,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 Z1370 91) u123 123),Z2263,(R u61 Z3167 61)⟩,⟨Z622,(R u96 Z1523 96),Z2422,Z3384⟩,⟨Z882,Z1752,(R Z2644 u123 123),Z3858⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R u71 Z1153 71),Z2025,Z2846⟩,⟨⟨Z463,Z4113,Z463,Z463⟩,(R u96 (R u91 Z1408 91) 96),Z2317,Z3247⟩,⟨(R u70 Z679 70),(R u91 Z1571 91),Z2462,Z3546⟩,⟨(R u91 Z933 91),Z1795,(R u114 Z2689 114),Z3897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4007,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,Z2154,Z2887⟩,⟨⟨Z513,(R Z4134 u45 45),Z513,Z513⟩,Z1457,Z2359,(R u96 Z3300 96)⟩,⟨(R u71 Z730 71),(R u96 Z1635 96),(R u121 Z2529 121),Z3707⟩,⟨Z984,Z1847,Z2753,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R u70 Z1938 70),Z2794⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4046,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1317 u122 122),Z2250,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z577,Z4163,Z577,Z577⟩,(R u96 Z1509 96),Z2409,Z3335⟩,⟨(R u65 Z832 65),Z1724,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3972,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u71 Z1994 71),Z2833⟩,⟨⟨Z424,Z4084,Z424,Z424⟩,(R (R u91 Z1374 91) u123 123),Z2267,Z3199⟩,⟨Z633,Z1534,Z2429,Z3390⟩,⟨Z892,Z1772,(R u114 Z2675 114),Z3862⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3992,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,Z2049,Z2855⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,(R u96 Z1412 96),(R (R Z2327 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z694 7),Z1576,Z2482,Z3568⟩,⟨(R u91 Z942 91),Z1799,Z2729,Z3902⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4011,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1252 121),(R (R Z2166 u105 105) u122 122),Z2906⟩,⟨⟨Z527,(R Z4138 u45 45),Z527,Z527⟩,Z1465,Z2363,(R u96 Z3305 96)⟩,⟨Z746,(R u96 Z1639 96),(R u114 Z2570 114),Z3716⟩,⟨Z999,Z1851,Z2767,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),(R u70 Z1946 70),Z2806⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4054 u45 45),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1321 u122 122),Z2255,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z607,Z4167,Z607,Z607⟩,Z1513,Z2413,Z3353⟩,⟨Z840,(R u114 Z1731 114),Z2623,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),(R u71 Z2002 71),Z2837⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,Z1391,Z2271,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z664 70),(R u96 Z1562 96),Z2433,Z3470⟩,⟨Z905,Z1777,Z2681,Z3874⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3997 u45 45),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u96 Z1191 96),Z2061,Z2859⟩,⟨⟨Z481,(R Z4123 u45 45),Z481,Z481⟩,Z1417,Z2341,Z3292⟩,⟨(R u7 Z706 7),(R u96 Z1617 96),Z2486,Z3613⟩,⟨Z957,(R (R Z1823 u44 44) u52 52),Z2739,Z3911⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4015,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1260 121),Z2170,Z2910⟩,⟨⟨(R Z552 u44 44),Z4145,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1476 u125 125),Z2371,(R u96 Z3310 96)⟩,⟨(R u96 Z768 96),(R u65 Z1673 65),(R u114 Z2577 114),Z3722⟩,⟨Z1004,Z1883,Z2781,Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3962 u45 45),Z35,Z35⟩,(R u70 Z1093 70),(R u70 Z1951 70),Z2810⟩,⟨⟨(R u1 Z370 1),Z4059,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1359 91),Z2259,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z613,(R u96 Z1518 96),Z2418,Z3376⟩,⟨(R Z868 u50 50),Z1746,Z2636,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1146 71),Z2011,Z2841⟩,⟨⟨Z454,(R Z4104 u45 45),Z454,Z454⟩,(R u91 Z1404 91),Z2275,Z3211⟩,⟨(R u70 Z673 70),(R u96 (R u91 Z1566 91) 96),(R (R Z2456 u44 44) u64 64),Z3501⟩,⟨(R u91 Z926 91),Z1784,(R u114 Z2685 114),Z3881⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4003,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u96 Z1198 96),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u91 Z506 91),Z4129,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1428,(R Z2354 u45 45),Z3296⟩,⟨(R u71 Z723 71),(R u96 Z1628 96),(R u121 (R u114 Z2522 114) 121),Z3651⟩,⟨(R Z977 u52 52),Z1833,(R Z2748 u125 125),Z3918⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4027,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2195 u44 44) u59 59),Z3052⟩,⟨⟨Z557,Z4155,Z557,Z557⟩,(R Z1480 u125 125),Z2379,Z3319⟩,⟨(R u96 Z784 96),(R u65 Z1685 65),(R u114 Z2586 114),Z3759⟩,⟨Z1035,Z1890,(R u114 Z2785 114),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,Z1905,(R u114 Z2791 114)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4039 u45 45),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1303,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,Z1499,Z2388,Z3328⟩,⟨(R u65 Z824 65),(R Z1718 u50 50),(R (R u114 Z2593 114) u122 122),Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3969,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u71 Z1988 71),Z2817⟩,⟨⟨(R u65 Z411 65),Z4080,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R u91 Z1371 91) u123 123),Z2264,(R u61 Z3168 61)⟩,⟨Z625,Z1525,Z2424,Z3385⟩,⟨(R u114 Z884 114),Z1754,(R Z2645 u123 123),Z3859⟩⟩,⟨⟨⟨Z188,Z3987,Z188,Z188⟩,(R u71 Z1155 71),Z2028,Z2847⟩,⟨⟨Z466,(R Z4114 u45 45),Z466,Z466⟩,(R u91 Z1409 91),(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨Z682,(R u91 Z1572 91),Z2464,Z3550⟩,⟨(R u91 Z935 91),Z1796,Z2693,Z3898⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4008,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u91 Z1246 91) 121),Z2156,Z2889⟩,⟨⟨(R u91 Z516 91),(R Z4135 u45 45),(R u91 Z516 91),(R u91 Z516 91)⟩,Z1459,Z2360,Z3301⟩,⟨(R u71 Z732 71),(R u96 Z1636 96),(R u121 Z2531 121),Z3708⟩,⟨Z986,Z1848,Z2755,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1055 u69 69),(R u70 Z1940 70),(R u114 Z2796 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4047,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1318 u122 122),Z2251,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z578,Z4164,Z578,Z578⟩,(R u96 Z1510 96),Z2410,Z3337⟩,⟨(R u65 Z834 65),(R u114 Z1725 114),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1116 7),(R u71 Z1997 71),Z2834⟩,⟨⟨Z431,Z4085,Z431,Z431⟩,Z1375,Z2268,Z3200⟩,⟨(R u6 Z644 6),(R (R Z1555 u27 27) u32 32),Z2430,Z3427⟩,⟨Z898,Z1773,(R u114 Z2676 114),Z3863⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3994,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1170,Z2054,Z2856⟩,⟨⟨Z473,Z4119,Z473,Z473⟩,(R u96 Z1413 96),(R (R Z2328 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨(R u7 Z695 7),(R u91 Z1578 91),Z2483,Z3569⟩,⟨Z947,(R (R Z1820 u44 44) u52 52),Z2730,Z3904⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4012,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 (R u91 Z1255 91) 121),(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨Z528,(R Z4139 u45 45),Z528,Z528⟩,Z1466,Z2365,(R u96 Z3306 96)⟩,⟨Z752,Z1640,(R u114 Z2571 114),Z3718⟩,⟨Z1000,Z1879,Z2768,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R u70 Z1947 70),Z2807⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4055,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1349 91),Z2256,(R u61 (R u57 Z3110 57) 61)⟩,⟨Z609,Z1514,Z2414,Z3372⟩,⟨Z845,(R u114 Z1733 114),Z2626,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3977,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),(R u71 Z2003 71),Z2838⟩,⟨⟨Z450,Z4089,Z450,Z450⟩,Z1395,Z2272,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u70 Z667 70),(R u96 Z1563 96),Z2434,Z3472⟩,⟨Z911,Z1778,Z2682,Z3875⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3998 u45 45),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1193,Z2062,Z2862⟩,⟨⟨(R Z495 u27 27),Z4124,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u96 Z1418 96),Z2342,Z3293⟩,⟨(R u71 Z714 71),(R u96 Z1623 96),Z2487,Z3632⟩,⟨(R Z973 u52 52),(R (R Z1824 u44 44) u52 52),Z2742,Z3912⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4016,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1261 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2911⟩,⟨⟨(R Z553 u44 44),Z4146,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1477 u125 125),Z2372,Z3311⟩,⟨(R u96 Z771 96),(R u65 Z1676 65),(R u114 Z2579 114),Z3746⟩,⟨(R Z1028 u5 5),Z1884,Z2782,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3963,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1095 70),Z1952,Z2811⟩,⟨⟨(R u65 Z396 65),Z4061,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1360 91),Z2260,(R u61 (R u57 Z3123 57) 61)⟩,⟨Z616,(R u96 Z1519 96),Z2419,Z3378⟩,⟨(R u114 Z875 114),Z1748,Z2639,Z3830⟩⟩,⟨⟨⟨Z161,Z3981,Z161,Z161⟩,(R u71 Z1148 71),Z2016,Z2843⟩,⟨⟨Z457,Z4110,Z457,Z457⟩,(R u91 Z1405 91),Z2304,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u70 Z674 70),(R u96 (R u91 Z1567 91) 96),(R (R Z2458 u44 44) u64 64),Z3512⟩,⟨Z928,Z1786,(R u114 Z2686 114),Z3883⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4004,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u96 Z1200 96),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,(R u61 Z1437 61),Z2356,(R u96 Z3297 96)⟩,⟨(R u71 Z726 71),(R u96 Z1631 96),(R u121 (R u114 Z2523 114) 121),Z3652⟩,⟨Z978,Z1836,(R Z2750 u125 125),Z3920⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4030,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1292 u25 25) u58 58),Z2203,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,Z1481,Z2380,Z3320⟩,⟨Z787,(R Z1687 u105 105),(R (R u114 Z2588 114) u122 122),Z3760⟩,⟨Z1037,Z1892,(R u114 Z2786 114),Z3943⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
