import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101717107957927) (lf 68725718605901) (lf 3440961)) (node (lf 101715094446217) (lf 8389107757) (lf 1876195) (lf 119858847760436)) (node (lf 123156108132508) (lf 15369674949) (lf 15906676941) (lf 123156108132508)) (node (lf 7315365933) (lf 8781650092566125297862) (lf 140203773386943) (lf 7315365933))) (node (node (lf 1695919) (lf 8120639543) (lf 123709890928845) (lf 3359079)) (node (lf 120407194820755) (lf 1564735) (lf 130307766132933) (lf 138550679928886)) (node (lf 1351717) (lf 14027366537) (lf 140203773452495) (lf 1351717)) (node (lf 11745452199) (lf 1744981) (lf 3219847) (lf 11745452199))) (node (node (lf 46732801155093) (lf 136351858475160) (lf 69825364451407) (lf 3375481)) (node (lf 10805813397) (lf 140200551833759) (lf 131407143297191) (lf 138552693194836)) (node (lf 56628540203047) (lf 13893198019) (lf 17181909176) (lf 56628540203047)) (node (lf 3691405347) (lf 794709) (lf 3260687) (lf 3691405347))) (node (node (lf 3691192343) (lf 102816351084699) (lf 1843297) (lf 3441023)) (node (lf 10671579287) (lf 15235326147) (lf 16040960171) (lf 138553766936676)) (node (lf 11745468587) (lf 15906611405) (lf 141304224653501) (lf 11745468587)) (node (lf 11363464596172608667668) (lf 121510733439179) (lf 3375413) (lf 11363464596172608667668)))) (node (node (node (lf 13020446866) (lf 855785096552530086) (lf 68725718556749) (lf 3424599)) (node (lf 828750302635262088) (lf 103916399665325) (lf 15504007363) (lf 1474612)) (node (lf 2885984291) (lf 56630151012419) (lf 139104127590605) (lf 2885984291)) (node (lf 12684992677) (lf 1728595) (lf 140203706269886) (lf 12684992677))) (node (node (lf 1812127763) (lf 8120639541) (lf 139103322218653) (lf 3539303)) (node (lf 981871590655615122) (lf 4228309039) (lf 1062977070778040516) (lf 123157785346106)) (node (lf 6778429477) (lf 127556637982856) (lf 1007667) (lf 6778429477)) (node (lf 16040452263) (lf 121510330785941) (lf 3449251) (lf 16040452263))) (node (node (lf 117108257235091) (lf 94905178124558541550665754) (lf 123710025195727) (lf 3473785)) (node (lf 14832345237) (lf 1144019321196232862) (lf 1071983720075411622) (lf 1785946)) (node (lf 127005875364007) (lf 1679437) (lf 8389615707) (lf 127005875364007)) (node (lf 12550840499) (lf 794649) (lf 3277077) (lf 12550840499))) (node (node (lf 100615582834835) (lf 846779546229620890) (lf 141302345474257) (lf 98966247473176)) (node (lf 14966579351) (lf 14161633475) (lf 16040878251) (lf 138553901154406)) (node (lf 102816082649251) (lf 7449731143) (lf 140754468700348) (lf 102816082649251)) (node (lf 103915996881045) (lf 122610245066907) (lf 3522869) (lf 103915996881045)))) (node (node (node (lf 1417373) (lf 855784546461073558) (lf 123709890977997) (lf 3277149)) (node (lf 10404224882845128286226) (lf 139100906021021) (lf 1876069) (lf 102266795671606)) (node (lf 11476967587) (lf 15503777987) (lf 69826438291535) (lf 11476967587)) (node (lf 1433647) (lf 6107586627) (lf 141304224751841) (lf 1433647))) (node (node (lf 10403111059) (lf 991289) (lf 9298167940976811278492) (lf 3309935)) (node (lf 6241361947) (lf 8523341855) (lf 1062977070777794724) (lf 136351925076026)) (node (lf 125906229502117) (lf 50033081294923) (lf 1859795) (lf 125906229502117)) (node (lf 11879694508) (lf 120960574963860) (lf 3178765) (lf 11879694508))) (node (node (lf 117108525703317) (lf 105016045559979) (lf 140202833862815) (lf 3375485)) (node (lf 4228128799) (lf 1441185969646010416) (lf 8121032807) (lf 126458870415456)) (node (lf 126456052433063) (lf 13758980293) (lf 8255135803) (lf 126456052433063)) (node (lf 12282388643) (lf 104576584825608357357961290) (lf 3277083) (lf 12282388643))) (node (node (lf 100066162573463) (lf 8389107771) (lf 1153045214564843680) (lf 123155503644696)) (node (lf 6509830175) (lf 55531042086981) (lf 130857723052202) (lf 2080894)) (node (lf 837765199746654370) (lf 14966989007) (lf 1720444884832075870) (lf 837765199746654370)) (node (lf 846776247694688404) (lf 999920078253867162) (lf 3473719) (lf 846776247694688404)))) (node (node (node (lf 385055) (lf 31339772813337) (lf 139103053766869) (lf 3391845)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 13134568226422339960868) (lf 125356540198966)) (node (lf 12013854883) (lf 14027382981) (lf 16040911055) (lf 12013854883)) (node (lf 4228243495) (lf 14295916691) (lf 141304157634784) (lf 4228243495))) (node (node (lf 14161240211) (lf 136901614297241) (lf 69825498701915) (lf 3391859)) (node (lf 10805813403) (lf 140200551866551) (lf 13208337187768711561254) (lf 125358553464916)) (node (lf 125356406571173) (lf 120410282221763) (lf 2039929) (lf 125356406571173)) (node (lf 3959857203) (lf 778263) (lf 3293453) (lf 3959857203))) (node (node (lf 954848893111279762) (lf 103916399583387) (lf 1008928926708908190) (lf 3539325)) (node (lf 10805829787) (lf 5033730115) (lf 16712016103) (lf 139653010145376)) (node (lf 10920940896786848202788) (lf 14832771277) (lf 1711436586065690684) (lf 10920940896786848202788)) (node (lf 1482805) (lf 104576584825607806998102042) (lf 3162411) (lf 1482805))) (node (node (lf 84122774184073) (lf 68723570860077) (lf 6778806339) (lf 139648178307096)) (node (lf 10625756950164884652056) (lf 125907840311491) (lf 68726792429645) (lf 10625756950164884652056)) (node (lf 3288703013) (lf 16040714443) (lf 14093884496544365527102) (lf 3288703013)) (node (lf 11437260579666835947542) (lf 1810525) (lf 3440955) (lf 11437260579666835947542))))) (node (node (node (node (lf 1335443) (lf 105015777091751) (lf 68725718605853) (lf 3522881)) (node (lf 720660063086346376) (lf 8389107741) (lf 15369789635) (lf 123157382692916)) (node (lf 123156108132504) (lf 125908377247941) (lf 15906676909) (lf 123156108132504)) (node (lf 11611234469) (lf 15101206735) (lf 140754603065566) (lf 11611234469))) (node (node (lf 13825851550) (lf 8120639543) (lf 139103322218709) (lf 3408231)) (node (lf 120409073901723) (lf 4228341815) (lf 130307766132901) (lf 139650191573046)) (node (lf 3557072931) (lf 15637979273) (lf 140203773452463) (lf 3557072931)) (node (lf 12819226795) (lf 6241820693) (lf 3227907) (lf 12819226795))) (node (node (lf 46732801187861) (lf 136351858458776) (lf 69825364451359) (lf 3408249)) (node (lf 12684894365) (lf 860289795624386718) (lf 1071984270166999238) (lf 139652204838996)) (node (lf 100617059360931) (lf 14698537163) (lf 16712007864) (lf 100617059360931)) (node (lf 3691405331) (lf 991317) (lf 3326223) (lf 3691405331))) (node (node (lf 3691175955) (lf 855787295844221098) (lf 6510338141) (lf 3473791)) (node (lf 12819095707) (lf 13624729795) (lf 15906660555) (lf 139653278580836)) (node (lf 102815948431523) (lf 8707854109071898132676) (lf 141304224522429) (lf 102815948431523)) (node (lf 101716973740181) (lf 121510733439131) (lf 3391797) (lf 101716973740181)))) (node (node (node (lf 1245321) (lf 855785096552530070) (lf 68725718556701) (lf 3359067)) (node (lf 1269787) (lf 103916399665309) (lf 15504007331) (lf 136351522422836)) (node (lf 3422871587) (lf 6912794691) (lf 139104127590573) (lf 3422871587)) (node (lf 15906218149) (lf 696403) (lf 141304359002361) (lf 15906218149))) (node (node (lf 10134659219) (lf 3825639449) (lf 139103053717709) (lf 3195245)) (node (lf 981886983818403986) (lf 4228309023) (lf 1062977070778040484) (lf 125356808634426)) (node (lf 99517413499043) (lf 127557309087880) (lf 811059) (lf 99517413499043)) (node (lf 16040583343) (lf 117112149942421) (lf 3482023) (lf 16040583343))) (node (node (lf 117108525670547) (lf 94905178124558541550600218) (lf 140202833862875) (lf 3539321)) (node (lf 14832607389) (lf 1144019320927797406) (lf 1908841) (lf 138553095848026)) (node (lf 100067236438178) (lf 6241755205) (lf 8389615675) (lf 100067236438178)) (node (lf 12148170915) (lf 991257) (lf 3162395) (lf 12148170915))) (node (node (lf 100615985504407) (lf 855786745484361882) (lf 1153045214564942032) (lf 100065759117336)) (node (lf 14966841503) (lf 8338874188302428700867) (lf 15235375275) (lf 139653412798566)) (node (lf 11745452195) (lf 7449862223) (lf 139104060407996) (lf 11745452195)) (node (lf 846777897163571364) (lf 122610245001371) (lf 3359031) (lf 846777897163571364)))) (node (node (node (lf 1679517) (lf 1515577) (lf 139103322218715) (lf 3318163)) (node (lf 10404368998033204142098) (lf 139100905971885) (lf 13134568226422340206660) (lf 116560447045686)) (node (lf 12013838499) (lf 15503843527) (lf 69826438291503) (lf 12013838499)) (node (lf 7449485359) (lf 6107586579) (lf 141304291885304) (lf 7449485359))) (node (node (lf 12013723795) (lf 8120639513) (lf 9298167940976408625308) (lf 3342703)) (node (lf 4093911069) (lf 69823216705591) (lf 61029808365607) (lf 138550948364346)) (node (lf 98967590576290) (lf 113813212455107) (lf 1859763) (lf 98967590576290)) (node (lf 1450158) (lf 117112082825364) (lf 3195149) (lf 1450158))) (node (node (lf 117110136316053) (lf 105016045559963) (lf 140202699612367) (lf 3391869)) (node (lf 6375612447) (lf 1441185969646010400) (lf 8121032805) (lf 1835104)) (node (lf 3288653861) (lf 14832738507) (lf 2072701) (lf 3288653861)) (node (lf 12282388627) (lf 104576584825608357357961242) (lf 3178785) (lf 12282388627))) (node (node (lf 100066162565266) (lf 33539064504365) (lf 1153045214430625952) (lf 1245208)) (node (lf 2214830105) (lf 14295802051) (lf 129757540335786) (lf 138555109113976)) (node (lf 3288703019) (lf 16040730831) (lf 1720444884832075838) (lf 3288703019)) (node (lf 846777897163456660) (lf 999920078253801626) (lf 3522871) (lf 846777897163456660)))) (node (node (node (lf 148439304618014) (lf 66524279136309) (lf 121510733455517) (lf 3424613)) (node (lf 120407060603027) (lf 1135011022429913244) (lf 130307766132963) (lf 126456051843126)) (node (lf 15235080355) (lf 15637995717) (lf 16040911023) (lf 15235080355)) (node (lf 7449600047) (lf 14698569923) (lf 3162371) (lf 7449600047))) (node (node (lf 7748434236364146507923) (lf 136901614280857) (lf 8523620447) (lf 3424627)) (node (lf 10537361557) (lf 140200551866543) (lf 128108608643239) (lf 126458065109076)) (node (lf 1368103) (lf 13758980291) (lf 206716307046456) (lf 1368103)) (node (lf 3557187619) (lf 6376022039) (lf 3162383) (lf 3557187619))) (node (node (lf 954862087250813074) (lf 105015911276715) (lf 1144037465621479582) (lf 3359103)) (node (lf 10805829783) (lf 13356277955) (lf 16712016101) (lf 126459138850916)) (node (lf 1400875) (lf 15906513101) (lf 1711436586065559612) (lf 1400875)) (node (lf 11363464596172608782372) (lf 122610379350227) (lf 3195179) (lf 11363464596172608782372))) (node (node (lf 101715094462613) (lf 4094074925) (lf 6778806307) (lf 100067638165556)) (node (lf 123705863954589) (lf 125908377182403) (lf 68726792429613) (lf 123705863954589)) (node (lf 7315267629) (lf 14966972615) (lf 141304358887647) (lf 7315267629)) (node (lf 11437233557518980268054) (lf 53332555817045) (lf 3522875) (lf 11437233557518980268054))))) (node (node (node (node (lf 1597587) (lf 105015777091735) (lf 68725987057749) (lf 3547567)) (node (lf 828746454143238280) (lf 68723570810925) (lf 15369789603) (lf 125356405981236)) (node (lf 1335331) (lf 1026937276964839618) (lf 16980484301) (lf 1335331)) (node (lf 12684992683) (lf 15101206733) (lf 140754603065534) (lf 12684992683))) (node (node (lf 1543675923) (lf 466997) (lf 123709890928797) (lf 3424615)) (node (lf 120409073868947) (lf 4228341791) (lf 128108474179749) (lf 116560715481146)) (node (lf 3557138469) (lf 127557309087940) (lf 1144045712428351662) (lf 3557138469)) (node (lf 16040452267) (lf 12544200348022960848916) (lf 3285391) (lf 16040452267))) (node (node (lf 10182981046451145187346) (lf 1531963) (lf 8523604047) (lf 3424633)) (node (lf 14832378013) (lf 1144019321196298414) (lf 1071984270166999206) (lf 123159932829786)) (node (lf 127005338427555) (lf 14698504387) (lf 140754200363192) (lf 127005338427555)) (node (lf 3959840787) (lf 696345) (lf 3178773) (lf 3959840787))) (node (node (lf 3691241495) (lf 855787295844221082) (lf 6510321697) (lf 3506559)) (node (lf 14966579355) (lf 14161600707) (lf 15906463915) (lf 1884262)) (node (lf 11611234467) (lf 7449731147) (lf 140754468831452) (lf 11611234467)) (node (lf 103916265447573) (lf 121510733373595) (lf 3424565) (lf 103916265447573)))) (node (node (node (lf 368669) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3391835)) (node (lf 50031738724379) (lf 139100906021045) (lf 1859779) (lf 138550545711156)) (node (lf 6644129827) (lf 6912860231) (lf 1135037413527748780) (lf 6644129827)) (node (lf 15906349229) (lf 6107603027) (lf 141304359002337) (lf 15906349229))) (node (node (lf 10403094675) (lf 8120639541) (lf 139103053717661) (lf 3309933)) (node (lf 2214830107) (lf 8523341879) (lf 1044961022799544484) (lf 126456320278586)) (node (lf 125905692565667) (lf 127557309071496) (lf 679987) (lf 125905692565667)) (node (lf 8781505959783715651750) (lf 121510330671253) (lf 3547567) (lf 8781505959783715651750))) (node (node (lf 117110136283283) (lf 94905178115550791936065562) (lf 123710025195679) (lf 3187075)) (node (lf 8117414157133615939732) (lf 4228358193) (lf 66527500755045) (lf 139652607492186)) (node (lf 126455515504802) (lf 7315628109) (lf 8523833435) (lf 126455515504802)) (node (lf 12148170899) (lf 6510256153) (lf 3195163) (lf 12148170899))) (node (node (lf 86871620378770) (lf 1548349) (lf 1013431976714698912) (lf 102264782405656)) (node (lf 8191210140627843104918) (lf 1613893) (lf 130857723248842) (lf 2031736)) (node (lf 12550791339) (lf 14027448523) (lf 2089087) (lf 12550791339)) (node (lf 846777897163571348) (lf 120410684874907) (lf 3408183) (lf 846777897163571348)))) (node (node (node (lf 1679533) (lf 3825655861) (lf 123709890977949) (lf 3514795)) (node (lf 102815008792731) (lf 139100905971869) (lf 13134568226422340206628) (lf 119858981978166)) (node (lf 15235063971) (lf 127007486173379) (lf 1648386740299874350) (lf 15235063971)) (node (lf 4228243499) (lf 14698586323) (lf 141304291885280) (lf 4228243499))) (node (node (lf 14161207443) (lf 101717107974297) (lf 1826911) (lf 3482023)) (node (lf 6241394717) (lf 105015911309487) (lf 13208364209916567371846) (lf 139650460008506)) (node (lf 125355869642914) (lf 120410416455883) (lf 1728691) (lf 125355869642914)) (node (lf 1466419) (lf 990909030104334484) (lf 3244301) (lf 1466419))) (node (node (lf 117110136348821) (lf 103916399648939) (lf 140202699612319) (lf 3416479)) (node (lf 2080595991) (lf 1441185969377509408) (lf 136904835916005) (lf 136354475212896)) (node (lf 7046832167) (lf 15906480331) (lf 68726792364093) (lf 7046832167)) (node (lf 12550824099) (lf 104576584825608357357895706) (lf 3277089) (lf 12550824099))) (node (node (lf 1253401) (lf 33539064504349) (lf 1859683) (lf 136349643374616)) (node (lf 6509830173) (lf 15369543875) (lf 130857051963562) (lf 139654620758136)) (node (lf 3020251173) (lf 13893198023) (lf 1720444884831944766) (lf 3020251173)) (node (lf 1499191) (lf 990912328639266970) (lf 3359035) (lf 1499191)))) (node (node (node (lf 1433759) (lf 466999) (lf 139103053766861) (lf 3457381)) (node (lf 120409073885339) (lf 1135011022429847708) (lf 128108474425541) (lf 1490998)) (node (lf 12013887651) (lf 13356277897) (lf 17114718415) (lf 12013887651)) (node (lf 12819243183) (lf 14698569875) (lf 3187075) (lf 12819243183))) (node (node (lf 1220629) (lf 101717040857240) (lf 69825498701903) (lf 3539315)) (node (lf 12684861595) (lf 140200551866527) (lf 131407277777063) (lf 1736788)) (node (lf 6912598055) (lf 14698520779) (lf 141303956185273) (lf 6912598055)) (node (lf 3557187603) (lf 5570617367) (lf 3211535) (lf 3557187603))) (node (node (lf 954862087519248530) (lf 105015911276699) (lf 1144037465621381278) (lf 3383707)) (node (lf 12819112095) (lf 13624713411) (lf 136355080093924) (lf 1867876)) (node (lf 1342097980676988962) (lf 14832738501) (lf 1711436585126035516) (lf 1342097980676988962)) (node (lf 11363464596172608782356) (lf 122610379350219) (lf 3260715) (lf 11363464596172608782356))) (node (node (lf 88520954912905) (lf 4094074909) (lf 6913024067) (lf 102266661453876)) (node (lf 123705863954585) (lf 14295867589) (lf 1639370194458083372) (lf 123705863954585)) (node (lf 4094009381) (lf 16040714439) (lf 141304358887615) (lf 4094009381)) (node (lf 11437260579666835849238) (lf 68725987057755) (lf 3375425) (lf 11437260579666835849238))))) (node (node (node (node (lf 1597603) (lf 105015642742935) (lf 68725987057693) (lf 3424597)) (node (lf 828750302635278472) (lf 68723570810909) (lf 1892579) (lf 126455917625396)) (node (lf 2617548835) (lf 1630279) (lf 16980484269) (lf 2617548835)) (node (lf 15906218155) (lf 123159329751244) (lf 140754602934462) (lf 15906218155))) (node (node (lf 1812111379) (lf 3825639449) (lf 139103322218701) (lf 3457383)) (node (lf 837756402579759250) (lf 8523341883) (lf 130307497435301) (lf 119859250413626)) (node (lf 6778363941) (lf 114362498449544) (lf 1007715) (lf 6778363941)) (node (lf 12819226791) (lf 121510330785989) (lf 3350935) (lf 12819226791))) (node (node (lf 99516071190675) (lf 94905178124558541550665770) (lf 8523603999) (lf 3449251)) (node (lf 12684861589) (lf 1144019321196298398) (lf 1044962122311188646) (lf 126458467762266)) (node (lf 127005875298467) (lf 981897982156300482) (lf 8523849851) (lf 127005875298467)) (node (lf 12282405043) (lf 991329) (lf 3227925) (lf 12282405043))) (node (node (lf 87421443301523) (lf 855787295844155546) (lf 141302345490593) (lf 3539327)) (node (lf 12819095703) (lf 15235342531) (lf 16040878283) (lf 136354877866086)) (node (lf 12550774955) (lf 6375989319) (lf 140754468831420) (lf 12550774955)) (node (lf 101716973625493) (lf 122610245066955) (lf 3473717) (lf 101716973625493)))) (node (node (node (lf 147339658756124) (lf 855785096552431766) (lf 123709890978005) (lf 3490139)) (node (lf 50031738707987) (lf 139100906021037) (lf 1859747) (lf 139650057355316)) (node (lf 11208532131) (lf 13893165251) (lf 1957999) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 745555) (lf 141304358969569) (lf 8707709976289488486564))) (node (node (lf 12013707411) (lf 466969) (lf 8265136760400524181660) (lf 3285391)) (node (lf 1946378261) (lf 8523341871) (lf 1062975421309026468) (lf 1523770)) (node (lf 125906229436579) (lf 1663051) (lf 1666398938913718322) (lf 125906229436579)) (node (lf 401455) (lf 120960574963908) (lf 3383707) (lf 401455))) (node (node (lf 99516339658901) (lf 105016045559987) (lf 140202833862863) (lf 3219847)) (node (lf 2214846491) (lf 4094042145) (lf 7047274597) (lf 125359358771296)) (node (lf 126456052375714) (lf 14027432139) (lf 8523833403) (lf 126456052375714)) (node (lf 12550856883) (lf 1794139) (lf 3244315) (lf 12550856883))) (node (node (lf 100065759912082) (lf 4094124085) (lf 1153045214564941984) (lf 116558433779736)) (node (lf 2214846489) (lf 55531042021443) (lf 130857723248810) (lf 2064508)) (node (lf 12550758563) (lf 14027448519) (lf 69826438225983) (lf 12550758563)) (node (lf 828761849185206420) (lf 999920078253867210) (lf 3424567) (lf 828761849185206420)))) (node (node (node (lf 13691617436) (lf 3825655861) (lf 121510733455565) (lf 3375461)) (node (lf 120407194837147) (lf 851282596235411612) (lf 13134550210374361710628) (lf 123157516910646)) (node (lf 11476983971) (lf 126457663250626) (lf 17114718439) (lf 11476983971)) (node (lf 7449468971) (lf 14295916739) (lf 141304291852512) (lf 7449468971))) (node (node (lf 12013756563) (lf 136901614297269) (lf 6510338139) (lf 3359091)) (node (lf 6241361941) (lf 105015911309471) (lf 13208364209916567371814) (lf 123159530176596)) (node (lf 125356406513826) (lf 13893214411) (lf 15168323762) (lf 125356406513826)) (node (lf 3691421747) (lf 120960574849172) (lf 3260685) (lf 3691421747))) (node (node (lf 810733705035423890) (lf 103916399648923) (lf 1144037465621479630) (lf 3441021)) (node (lf 6375596059) (lf 1441184869865881632) (lf 15638257893) (lf 138553498501216)) (node (lf 7046832165) (lf 14027432133) (lf 1711436586065690716) (lf 7046832165)) (node (lf 12550824083) (lf 104576584816600607743361050) (lf 3522857) (lf 12550824083))) (node (node (lf 88520954929301) (lf 68723570860085) (lf 6913040483) (lf 138548666662936)) (node (lf 6509830169) (lf 117111747289283) (lf 1941613) (lf 139654889193596)) (node (lf 7315234859) (lf 14966972619) (lf 1720444884026638398) (lf 7315234859)) (node (lf 11437260579666835947558) (lf 999919527894007962) (lf 3391803) (lf 11437260579666835947558)))) (node (node (node (lf 1695903) (lf 3825655833) (lf 139103053766813) (lf 3539301)) (node (lf 102815008776339) (lf 1135011022027194524) (lf 128108474425509) (lf 136351656640566)) (node (lf 8338730055520019054755) (lf 15638077637) (lf 17114718383) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 981901281160872082) (lf 3195139) (lf 16040468655))) (node (node (lf 46732801122323) (lf 136351858475188) (lf 8523604059) (lf 3252619)) (node (lf 14832345243) (lf 140200551833775) (lf 128108608413863) (lf 136353669906516)) (node (lf 6912663591) (lf 120410416439491) (lf 17181909224) (lf 6912663591)) (node (lf 3959873587) (lf 1540282755110715414) (lf 3244303) (lf 3959873587))) (node (node (lf 1237015) (lf 105015911211163) (lf 1144036915530023070) (lf 3408255)) (node (lf 14966595743) (lf 14161584323) (lf 16040960203) (lf 136354743648356)) (node (lf 102816082665643) (lf 15906480325) (lf 141304224653533) (lf 102816082665643)) (node (lf 11363446580124630417428) (lf 122610379350171) (lf 3309867) (lf 11363446580124630417428))) (node (node (lf 101715631349909) (lf 8389107765) (lf 15504023779) (lf 116560312827956)) (node (lf 88521290514584) (lf 15369609413) (lf 16980484325) (lf 88521290514584)) (node (lf 7315234853) (lf 16040845519) (lf 141304358756543) (lf 7315234853)) (node (lf 11437260579116744491030) (lf 68725718605909) (lf 3408193) (lf 11437260579116744491030))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1432315c1110c551956094876c8c9f13b4317850d06be0d841db464d87ba106c31780168c8f013431fc1ef03da062409a463d8372089409481da8c770a8c10e82d08c730d14175463789b6150a317c4ed030e13d2315c1830265049e093876a8c2b133c3f7401b8c5e006a2d1c62f0b45000631f80008b8f18fc2e3460f8c9e18aa2ecc64d0bb116de32385b68c1b195431c460b8caa18322fbc6550bed16d632e85b48c0b197430545fb8c0a17ea2e0c6150c1d14be31e852e8b6f18ec29745b58c6e14ba00dc5c10035003e2da800e8b4716dc00740018b46000242ec48110b9210626b8840908f0744423479783921e5a38cc54f0e3121ce2a3871690e3151c2b9486f81ee089c169486d802a0a7a435c34307dd21a61a184f290cf0d0c243851909d921961a1838090c708643a9486189ca0fd242fc1db0bcb191c2f2485d8a0213b41a884a890b71c742b3485982ce098a2ddc5bb0035184e05b81dc8b73003c30985b890af151c2ac47b78f6e098a42ac119022e098a429c16f04c521460e48262909f0bb424b484d879619ba425c26b04c602f439b4849837e0acc1244847828e0842422c395083215a43ed884387de063405e875d002d210623f82c78626131a162c2c7003a0b1241fc4470ae900e60e7853704c609a415b8038907b17740ed483b885a10ac00b4839884e10a400b48378026005414b483583de07ac0638058906708740df8831854607da31cc6390a5d209e10e813f104e12d2417c1b9036e1a423f7c129105e1fba2ddc64d0b7520be3bd81da905b16642c1482b88261bea414c1b903b5209e2f881f6904b162c2c148238a8e155a0f3c1e70959181e32386069043145c2c1461b8c8e186a40ec2ad1039207e27583f6903b06dc3ee82150cae17bc0fc45f38c0a17ca40dc4eb04d500de01b80a69033073c29b48178a5215ca40ac7790ae1202e40585749027136429f481189b2150a3c2c7910f0a14ea407c1c90f75203626a84c490171de429d4809839214da403c1cd0a6d20161538572873f000c003839e8b7f16fc00d48038a6a0d14394826107ed20062a582770ab51e462a587908fff0ae42c247fd8ab604a432c877d03b51fee29284ec8ff3072413247f78f86156a3fac5570f8615c22cec59d0a751d8624787608fe706dc0ed47f1809a07c2120c23f00a609023f7c1290ed51fb609484968fd713a413547e9827e12da3f3c1f70fcb19842f7c6470bdd1f8e33086258c8e18923f0c48709d900e601c80a88e1f051c2644603882615a22d6c5ad0c051686387861a80c3018415181f88b3f1684177859e8e571cac00d47df836e07e2388c229037209bc0ed4645824213dc3b545b18b62003a2cec7110c89166e2ce859a8fbb09fc2ad429b85ba0d4418242998536004414c47db872a0fc23ecc35b06ae12a23ebc14509891f563ae83468fa70d7418247d188fe12b23a1c41f0e851f3e18984c28f9b14c41d947cb80a210941db45e98c9214ea2e1c5e90b8614ea3e4c54d0f811f1e18083b68f8b155c3e1c7770ca11f0615685748c13191c30447bf847615023dec23b0a851eee24085368f730eb40f845c38b5a192a2d3c01b0b4e170a3dbc53309dd1ed605283f68f6708dc2a147b1851a15aa3d7c0a504d5175e2d685d68f5b14442b847ab8f4e156a3d4c30109511e9e38785e48f4b11dc25c47a3839e0ae413247a1887615d23cfc5210b051e760d380228f3708dc2a045ff8bfe178e32a85e28c33195430c45fd85fa0eba2f5c5eb0cba17f22d4c5a90c89172e32685ca8f3315d41b585728b9b193c2e645af8b5e178232dc34507e916be2d7865b0ae91e5e14682648f2b0c0c00b4793838e08dc105479184e2156a3c7c34307ed1e3617b83ae8f17142c00b47898bc216bc32d85708f0f156c3c2c6430ca7195432947838e3e17823bfc3950efd1e061a283f68eff103c1f8477d8b5a17a23bdc5ab0bcd1de632087778cba196a310c6210c811dd61fe855a8ee716742ec815c8ee3091c2fac5af0be918d626a853e8bb713fc2b345bd803616f42d085db02b9177631a85e28b4b17442d285dd02b91dbe0e3823704191db60dc827703b5188632e86208ed711dc24a4769819610c41a9836109e51d9e2c785408ebb0d4c3ae476586fa1d7a3b1c52306fa008a3b0c16f09e91d7e0d580228ebb0d542b242578a6a095c1f846358caa190a2f8c5f10c4f18d4313475b806614da3acc3990a6d1d5e06582648eab099407583f08c3b02941f845ab8b5618723a9c06103f11d4609f81f68e9f11543a6c45300451d2e24385368b3f167c000474987ea1d1e1ce8745873600223a1c41d002d1d06148871c8e7f0a4439ec28f002d1cee0ea873983ae002239bc4ef09ea06341aa80168e6b027438e47338b16161a398c33d002d1cbe28f872d8a3a008a395c5bd0b67003c2d085b28b37166c0004729891a0d142794727891a123c00447258002003c2cd864d0b611c8e0fb87218c821c7e32e85ea8e3b141c28280168e370d0c22983ee8e330acc2b9471784fe156238ac0010036167c32785bc8e2716f400d47118aae1c3e2d486568e1b0b8416e84ec8e170bec1d9470980a60eca383c301075d1c1610981eb0e070884114867a8e031bb437fc6dd099a1b9237ec3c70d9d1bee37d83c3078e1ada37dc6bf07821b5237cc0bb002d) (ReplayFast.packedGroup 6 0x247e132818504d5247606c846c912b09fc11281291053186c2f284950f2b14ac0ed45af884615942b4818d0b5e005c3bdc35b0cab11ac23980df01fd16be06180c70b5d18b615c82628bf311ec0dd85b68beb08dc10445dd87620ecc06587948b7b14cc44a444189a614ea139c4410f59065e3bd861082eb190c29d41578bba0772058c15707f602c415385bd044a09dc2a781b904e609dc2a781b910021564204840b02ea16e42d9862d09fa19542f085f50eee091c12485730f32035c0cb87128b7b089413b854f037211842fc82738cae19442f285f50eee1db413985bc8bf3153c21f85f8816309dc2a781b9054e15d4330865f0ca617dc400855911ea092411280b1069a16e431685e50caa13f21d1c3a303b917ee1a685a58b721692047c5fb0cb10116047808d008916be2c88423076e11cc18f853e82af055c1fd85af0dde164421a82450faa202e21f86c88fab104c23785650ad2030c0c682968f170e5420783b08b5f055c1fd86ef0b22153c0dc8245054e09bc11285af0aea1b7433086670bca17bc2d6882903ba0b440a988a50d3a22d433980410d7a21143ea45c38a121e2a0abc3fb0b861bb4112854f054e202c2ba86610cce17940ab491b884615a248cc3c30d79245e1db85090a16014400b45bd849216f412345c38dda08b413785c30dba10fc1e186c912261af20abc5ad02ad244e207891282af055c376446588ca0b4a47fc1d111fd0fee1fd8688922b04fc45248ed89ae23b2489c3950e0d242e01e87cc81e316cc07881af0e251f3626d83010f9a12b21fdc3fb0de123be20c83ae91d30e5420c87068037006c07c43fb87f61b4a086c10d02b9233e2f281dc8b7b1e642b9812301ae065c2de47718ca617b21fdc3fb0a9e0a9c467854f11d208943b848d589b612aa468c7a710011e863d381dc8ee70e5436c45c787fa20022d2c62d09f90fee2e383fb07821b021fdc5a50a9e06e435e86c90f4210e41c683fb054e09bc32f85af0c1a17dc30586dd08ea091c1e8815b065e13fc27945a5879e1dcc330865f0cce17dc2d685e50a9e06e435e82a704de089446882d1105209241238273035e16923b9c54f11a9171e2e383a1121623bc330865f0cce17942d685f70a9e06e4153826f044a0b4c16881dd10520924123827301ea06bc013877291df153c15388ee92171e8433385ad121524461b783868f430a9c2a7857508721b222e3c3a1079e0a9c2e3854f0f41223644683f4921f09b40ee45d58baa0fba486c4af0c5613ca40ac39d10291dce091877292170a9c437c26f10dd055e13781568b8f153c11285c692130744483c48f0a6d241647e83b0911f153c44749038c160f622eac0e507e9006e00d85d49203052426448ff8286082247ec0bb005a015a47dc0bb07691c86268813f0a761c844524275837209d2309c4ff0ad509d613a861291f30d342d948f782b613ba47ac2790ab205dc123412789f6049a45dc1bf117523ce123824b038a024a391c4d1027e1c8c29d48f184e203dc16948ef8db215d2476c47f0f5123ae18087d091d30ff421c880101ab1f0c2ba402981aa00a4049461188ee133c24b45f9837209dc4008559069a05d420680b1016e09240ee85e50bf1103620685a30c211dc62e387a082eb06e43b84109821205d40ae48e786020eca472c3950761238e17d83ae8ee309cc0bb87710bc1233e20288010ca21ddc3d045a5919e048c2d248cf8372233c0ee803f012523862b485670a161d0a46fc48109fe12aa46ec11702e1236e15186a291b3074446bc1d30011235621d888e91a7123c0b284ee91a309bc07882d2919f06e413a88cd80860772465c4810a0612ba2e1c12909a6170c41448c9818e0ec22e3c6670b5a197c2fb86610bca06e4153826f0b8d210e2b4856510860fc2422c4190ad215940c68395108a231c06380170eba0fd4016888c918f0e5420c83b084e706e4139481583a614da3c1c7830c790e4e1c9800090170a9c118880a8e23205429d41578e22055c16848c5895a12a40c5813284e709cc09281da8fab13fc3ea88c3907615923eac50b0902159c0c48185095e13bc27982fb06f21f52460c6c107821b5a45fc7a110de16b433348bd89b614fa2e3c1dd049221bc16980ad004e033c04980450b8e173a45dc2b303f117162e28044917311fc26a84c28ee701143b985c4916f11fc25448b584721502367c08f0e491ae636786b8916716d42f0863c916306e430648af8d520f0435248ad8a9e154436646cf87821b3a455c60d0cbd16be15385af0c7b09bc31e48a98a9e222a36cc6d9114f10ec21f86c48db31b6421b86cc914b06fc0fb48a382c213c2450c37106f60caa44fc16f109508ce11182330cd5227618184ae913706940d4811e91330514264489780420ddc44ac4f50c5e05c2449c0e900e122461bd83169117222c447c2a70ae9223607280a691171f043484889856615d2443c37f0a4a007422e445b891e072c29b445788b6007c22b48858a96151c35a4883872e2206246853690ff03a4036487b85fa0c9a36ac87b0da921f6117821d0cd521ee1e383cb0ce121e643b8431075d21de1d980c9075d1d660e687588c9b105c32648758a92152c35347ef85ba0bdc32e46478006073432346d58daa0f2433a43bd8d060f1c34541fb88ee04fc30684b9077a07ea32ec4ed0c5e)) (q (ReplayFast.packedGroup 6 0xe7400445ff85a217fc0ed48598472002a0fbc28f10b105e62118994820f159c2b2842b1255009613f8215036e15cc330865f0cce17942f786530b5a07dc0fc87dd0e2e05e40ee8107016e0d340124a2b8a02135445c84c513f2045c27a4a29825e12ba513c16b00452896211895a913b289414982951139289629a81f114420ea42e1856a944709a407180a8944314d402a81f0943f098c13482bd01510e9e29884af06060e9c50ec73f0ad5227629880170b8622724cbc5310ec213bc3a0818d06aa1432120c1eb048207c20c0c181132d286e054801701c60a3c0b1826294331c742b547798ef220123bac3cf10ea1dd250bc04907612596134826301c6259250ac477099a124a509c41b082e005a508c0530186031449685350761283e0c581f0941b11540114a0b8a620d7c1b083b4939f0ab437841f3831a062c0f9477d89b20c9230fc71d09dd175e148828f04a6005c3a1833d07e50b3610684c7139e13120acc217027e133c23b8129092e185c30f871f0bae1df40fb8159059a076a210c421084a005a2bbc5770fc612da504c41707e91b3615685768d971b2c37b85490d991b2e2a3854d0d95281e37785470de128160b7895c82e313cc27681a502e1280e27684f1091e28060d181708aa31abc2a886c893ff107420f892b10b525e64bc856493fb0c0438384a9095a21dc1b089fb8316005a4fcc37505c60d1a4fbc33d002e105404b83f093eb075400449f38a4616224eec0e113b927c606080fe93df0ffc41143d789ae13120d8c09d04d1035e1eb83d101ae06c22cfc0e7007507160e2859e83ff0acc0df81fe8feb151c3fa49ed900a1f0c4d049eb829213124f4c9a113cf1f0c44749e58cfa06fc33d49e381ce0b0a4f0c3f707de02fc05349df802210ca4eec031014d23c610f82a311e10db623b84cf09690d661b683f707de02fc1ac843286db0db41a7838693b70a6c1fb83ef017e0d7421949d9818e0a7a4ebc26b022e05324e9c2bf13a5275628e858293a7147c2c249d189ee13b24e7c0e70ec923d60d4802283f7133c0fd40b18ada02c217cc48d05f11d4e10f87528163076405843338a9623d217cc33305f11fbe17087ee8c2b089430a489786fe225a4e2c54b1389049e267812684e71534139489989162262444c54f111121262a788489303123c4c0462d8a2e25820bbc1cf0c5904360bb810c91bb068446e49678222259a1b7c32906de0cb23e7c7cf0045255e0188956939b012401d49cb847218da3f9c2150fe527260e782b90411271e001805685ab152c13b82d4887b10f43d649c584ee15624e1c1cf0f75270608c814a937f13542a149bd822204d24ddc16f09dd26e602981f08bd316ac2f448718b1614fa0ccc51310e2066425b4863836e218a4dbc00500ad205e2f181e085af05ec0c082d6896f11dc25b47c9847201b2331c1c70be918a608781348be708741568477099e04fc25b86290c4e17cc3318817126d10e621c87c8936b02d416949b384fe26c60db81dc8fdf0bec3f749af8506102c2ad49ad8472150a4d5c23b102126a6165811704d5269e1cd8536934b01040f0461d873a18724d1c12f03e126862a582710ab11d4e1568752933f0d141f7499d85be14da4cdc1ef005620d24ccc2e7062d265e0bd82d0932b16342b44993814a09a24c8c2e10609263e05283f4931b1f8c2b9498b8c1a17b43a948ab871e22ac4a9475b806a1d6a4c4c27f05a9261e1cb88e2930b014c1d849838656248419642f98a020be4276837d05d521461468850929b08344a6820a930305bc279463383de07ac063863292ff07240f5897d85120a2c00b4633831a005a2d3c5a70c65199611d800a8b831704332439386c2032c00b439187220e4a4bdc1c9125925e638e82950ad125de30d85e50f2a125a3ccc5730f3203440c9871290631acc41886a092eb013402a80a892670e5449987da90ff00d443f4973836e08540fb49718a6a082410680e700d91c561968715065125be06580bf04cd25b62a6843f0ae125ae216885a92d30d441a34967830605c24b2c0bf015120f610d81b7107a14ea4b1c0c912b9258624384c892bf0e1c193495d826a07c24adc58d0ac9157613f855c91a323443b64939890e146c49c49598a2e16124abc0e100d925562c8853e8c2b09bc0dc8614888b11143d64947829a06a44a349538a9a10fc2ba495187de253e1bf84ec81a71474229858881a303440698574929b069c0a6410b83520532083c10b020e076a012c0250e49252e14681f084f70ffc2a4855a82f309ec0ed817905a125260b6826a86cf0d9c25a4947834213ba4a2c1ab0595250e0b682bb04d5250613f82ad036e085433086670bca17bc2d681db03ee054c49fc27f05a1233613e88cc81b7036c0394623827e188a16ac7a10ab106c60138090833f067c0d840b385aa02cc168493d8b1a160a49dc44b0b0d24e60b684ee926f0ab40fb48058a9e201249ac5470fb9244607580e504cd0bc621f87c885df0ca4488832c8087010c17882ef0e4924ce1bb83f4915310ec45449318a06140400b492f847624b602981ec8e2b0b941b78316861b0c2c186871492570a4c14a801692530a3c14889288a5f17cc29749299076005c1af8564924f211420c85690aca0a3c148835f002d249604e83f492470f1433c492185b60c5a311c623096d) (ReplayFast.packedGroup 6 0xe6c501472384461c8a559c53708b62ac60e68008940700141a28a029553105400b4aa1847619ba54bc91507862a4253ac0c9019607c2528c30100e1278e08f8008922b1a9436180b10cfd1afe52886be840b08d45414071866a01c41ee8a9701d60b24075874c80e30cd41918aa1072a103c20d83ad0832284c1798071058a245410289e311a60b245348a97001229d455849e383560b22434c1650046123c43449159212039c071800903a600ea038c33515420bcc1d6831f06460c6c1ca8aa9122a01c40d5857d0586278c2a080dd01c6020c11e83f708b6139c047c759001101c650984190836103c1ca83f90542234c2c1853d00e2039c07180090076191c29981b509de056c37786890d5e09dc400854b011e091a038c101058602245348a97001201c4558c53307ca00ea48ac419081e16642c181ab12292abe01d800895530b0415f872d10ca008a48ac2c313c62aa2390c6b30d421ba439086f28dcf17bc2d4853b0d621b9c48a869e9553037404186d4840b040410286d495430a6c3e9839b000a280e50183f695331b041e186f2940702fc07180a6866b2a6424e8a6914060cd455480eb152a2a2254fc97d03e12a6654c8a7714062aa454f8a95066a0bcc0044a9f955210d454c839514060cd415082ed03560aec0d182b514d224e454f8aa10a66029419e826912fa0ec40258017051e296c37885470aea2ab634e89410d112aae30e800895530cd45018aa78c3a267c0044221844214ea54cca03066a0a6c531898f15322a7c5508aa586fe008a551c4d90a492a8627684f10a62097c1fa4a9f83561c340044a9987de0fcc298825f09e5280e501849d14d20cd454c8a9d912e2a6e07580229533280c24e8a69066a267c547800910d70e744358022951f038c004839d07e1280e5478335140629dc1648335140629dc54783950e36008a53fc39514fe0fc2547c335140629dc1ca80210356068c0ce8a69152e1c34299833d00120c7c50b83b10d6e013402587db1532117454d81370caa16445474a9b872a0ec4162802b009a069c121820c953301340ce81a30afe159409b8a8e94070a6c5318a9700461d1c1f7889706fe264400a8a02952f06ac4518a02952b008c1bb898f873a263a3f8c1cd0fe12a4e37e8a918d621bd4058868a951f01340258299031e005a546c6b30dee02c43464a8b846214ea544c2f500112a1e1e5866c840b020c1028088950b00841614a83838e07ba540c04d001129fe35b83b0932b26541fa8a7d814a002253dc229042a1a7a35bc02d0d6d29e600e802108b9293e0098015053922360ea88f8866b0cd44468a77149e008a53bc0eb01c61f6a53ac20514e716542a04a4f891e29a2446c335111a293c24284a514ce29c40b784ef09ae1492538c1d5034e29be0b4811e94cf0aec15e8022949f293c4464a51878a19d2446c00700062944298849d060a0a6c009888d07dd294619a831f14ce136c534802314a21bea536c8850a9e1aca535ca570ae929a60d581a309dd299e19a829b14c6008c0d584ec94cb0f0c3614a6381d6038c1f94a6185820afc0114a5d87f61aba35bc0bb014d0cd635b8335003e000c49980a70176239235bc3430d6d27c60f581f1046a27c23cfc38b0d791ade3cf84a5090a235419a86b714b9297e1c586a494bb007c00183f3014e02e418f846d0df51e7e19a8021003e001c00183050536004c05382c908a60fca37ec7030a750e061e386d6866b0cd41bb8980866b07541c083951266094c04e825f07de0cd400b879f0df9296e37086e90d421a340acc1b702b110ee37b843b0dad295e378843b0da50e061c084db149d29560a8811e949f0a6c4c0479f822a14da1c0c79f06021adc1c0831f13021bec52a846a8f3f1e7c499825f04a626041ba8335013a005c1bc84dd09161bf408784c88dfb008452746df8dfa1b7a527c1b3031d23e624585368f3f1adc1c08007060a0d5c52b86fb0b2611aa35bc4490df50e063cf84db08a6000c1c08933072a027447c83ee8703001c229879f057207540108305053600541ab83ef07e60e0426c853104be15f45278151023e04e43df866f94b619bc1e486b694b70f041e2867094af295c19a8a1c94af0fcc129856a8f3f295c252848508a60ae40ea802114b61e7c0a8811f04be0fcc1bc858294b7114c2be831b063e219252cc229036e1c8a52bc45314ae1e7c26e4a5788a6001c2be834307030fbc1ca830506ae0c6c1c04a55866a001c0018a5507e2027447c4a55872a0c1426d8a1d0b25294e148801694a3113406e846c949f06ac3af846d01ba008c1a18980949b072447e4a4b813a031c13441b192fa06c2524c0e701c209aa523c1a7059501ce070803100e5188626684b70c4214ea4cfc39b133d252e0e4894a948b145c2c446cf8a6607ba046c08d0d9d290e16084510b11015e1d9887700ad2906227893c947f0dec2c44a3d84fe0b4a3afc37f01d61d7a51dc34502e128e606180fe946f14742c44a35802e0c0c1d74a338916122400445238a42148c0114a31826218cc2574a2f857216224fbc44d13ed24fe02781ec91f3007c1a180a8896712cc1f84731872a1f6c259c3ef013a1cc20a9c27f05a2054c0ed40258a8e0ab4259847d004905ee13f85470c02195c330893f05a621cc3ee817b0f3202d447c4a2d8a6213d431788dc932b))) (q (q (ReplayFast.packedGroup 6 0x1ac402e856b052a24ac1a880370526159429e819702c214dc54f8b030d9d05862988160822b017426c811491172a4c0364115832e2a8c52e81971546017408a83f90b2a1e6c3778a570de229b4445865f0ca62ba208ac11505fa0e541d88055002e0134551819713ca002444388d295472a8c0cb8af395c61bc2566cadb12992a8e08a878b009a04d61ca8b04822b065c08a813514b9058626c8acf0ff613b40b884f3073a2a8c00f8160826b045402e8af109b20c1400a801305360c7c3e9819700e204d441786f1159a245453684750a620fbc1c584350b6e19844454acd8ff613b40b884f3073a2b340b04135960200dc1058a9313ba0fcc1fa8449073a1ada08ac05d15e20c1400a801305361f4c5278af315f2045409a4af38fa60a6c18280150026293c5798af896131f944b94b078fd219ea3fdcacf12a21fea582c45b00112c0629e82390ca92be601b8aef03e20e7454f419780ba2be426c8196957f0e5455f4af980ba162c42285650ace1f4c3a18189093a23523b8c6d7079219da0cbc05d15f22bc43b882ed0d5e1b9436e86890252065c31e47718dde0e543578b0107f20eb454186e50d3a20cc3b887909507071c11b8a830a6e2c0e08a863e96030e5457fc3b115fb116c5404afb8a3e008a57cc07100ba24ec57bc6bd15eb0f043694405880a1af2579c135022213ca578c4db00b9101637784050da52bbe0f881eb0476016201bc53507ea175401b493b8b1e24ea576c4190df52ad620c882a93cf279c3c8408f87861a9202ec08f00ba2ad2419c13f10652bae2ad82710fba19f202ec05d0dda103c48c4ae98f221aba54bc54b0d5d1296109808680bb023c02e84a50ad60c0417f892b152d2b9e1e1891495cb082403d821095c71abc0588688806300c400448db91b61ad2559c2a70d592a4e07480e107e5129604784d70949296e02883b092a30d0c4a844a5811e0c0425286fa93c7289c4f144a580ba023c25282230b2612742658a5b086a11342248ab30a6e2ac454986410eee2b8a559c3e713e32b3c011494f8686253a252cab300ba023c252831f06021bec2c9847308d6113454b81c713e12b8e442888b0de12ac60e58ab0956701742c9808f06021bec047831f0532127452d847301860a740c284f307ce2aca56fc34308920fba4f1c4ef11ea278a07ec02315c2002202ecadf08aa01741ca86fb063e11b407e86bf8d7e21361e1884c849b152c126405d95be11541f880a1012e023c07080d9093a2acc180805d06460c7c041846d0da92b7e0478301011e129424e80710df6112c571839d0b122b7c57283f306f2008a572c0a701720c7c2364ae38df6112c047849d07e20c7c23680b9006e14da570c5350286084256fc53511361d1a56ec2a30d39226601188990011055e0ab853a95b700ac004408f811e14c41ca839d0fa60c1418f829b0026005427684f302e2058448e8acd889a2b3248ec3950df505860538a2706fe0fca047c08f066a058422683f1063e24720b0c16109b92b3e27681a509e505860478adb08920cd456782fd0046121c28d8ac309de058455283b095b7023c19a83ef14fe0a6a56cc69d11121aba56bc51f11452b56561800895a70f1c34b49e587de0d0c1d88a7f13ca2b4600e85249597147c0b084ee90cf0284004408f80e2137418d8acf011e219c522408f89ba121c52e8acb011d219e243886712b211542bd862d09de06840114acf890e219c3e983050536005427985d5144e05c2566c3f308da03640534acb839623e2564c18503e12b1e2cc8584958b0ab4348424d84ee0932561c48f144e13ba560c48f02ca13ca55fca9f076121fe04b80a110fe005a310c13f0c412a9600b804b8096002254fc3ef0af20fd24f2c3f10df200b443fc8d3001120be41789e48fc714d41088209046a21fa35bc2090012050c011457981ca1ada06dc7e30af10216044864701b6021252dc31f08d51ed615386aa8e430a9c35946b188321f4a19ac40f0fa5088e35986f30d42088c151872080e301c455286b1066a127425288d4866b0cd41ae86b100e20fe415082ed06360c141ca840f0832284c18f84d902ce2a7c5288533091e1ed41a183e504d209b44be8a5b157b0adc15a802294b7296c37885470fee29aa3dac4f103562a8c1bf87b500112a7e15d82bd153e008a0cec1a3033a063a358c0710d622a9617082dd073613cc534870d04be0fdc0758aa49577059c27946b18d620c0403886b1072a13742438ab98e7614da55bc533091e2aba54fc4530a3a219254ec1c9153d1ac619a807106ba1f4c24e84d70d621bec20a801714a329a40b388d789de13cc43ec3430a4921a607380228d630cd43e984a5093a01c41ae82bb03661bec20a801702ce1ac427983e10f751ac612d824f031d01c619a8071093a29a443484db0d6121a60038a9d14051ac6038849d066a0d74358839507c213cc3a38165002e105437d46b194a21ac4038849d15662a5a373c3dd09da0dfc29246b180e2127419a86e709b61ac2373c3dd0b0213b2358c071093a0cd41ae83f90996280c55b8415081e104c00b832309ae1ac41ce83e109e6059400446b1802e0a84559886911ae039c06e823f010e21f439086e70cae1ac41e186a5100219fa358c6b110021a2a46bca69058521a653482c110d2235c29b4ab780e22ad618086fa9407) (ReplayFast.packedGroup 6 0x724426c26504c60274426428189f60a0442b4639891a18e209ec13d0a2612da426c167002d208e32585ad0c86194c14189b50ab50d2e329861909f228541a588228e671d0c2594719830626f205cc0d9017203fa119c0151461065e37789ed0d5d05c637684a1046613fc24084af032e13fc4ee81890e8615942cb891315ce062427f8481025e24ac19e817085c30e544774197846613fc0cb423384661bc214dc3f7017e24c2119c6ed0e321ccc11981c705c21284265829b0a76084c3918913109a1204251856f11ae04c40978a69140205c443e84ee91af12044a7856f028604bc107877980d20022391c6fb0e121b522b7c1c7095e07bc241848515990a6e53686ef0c821ddc321865309421de4391888f0a1e10d42b7829b14d51c8e27b89a0853712044a784af09da04c4097833d094a00243a3829a8e330b84357429b9536005a119c73305c2128426586af0e3214ec11987090536132c11044a38946140431947198c821ddc38c8ad90ade1a740df87230dc91c6632087770e321a72384c3950e111cce1708ae28287251c399814311ad2a6e04d83f0863f0e5418f4733822e251a367c2770372091a079c0f30e5515761ca840f13091286250807285c3132c0cb84f7094614044988503013a1ccc17081cf0d9e157413686ed15161bc4321865310ae1bba367c41b0d9d1cce04e81c912fa29d42aec26909ca2a6a170c1971262140c24d86ed09ee132c37e86410eee0b84378809d0b26296421a84b307e629e429a84df09ca030c4258733054210ec2a38a6a85c31bf4321865307f2157441186a1055a0b8254dc98f07ea14d41cd8269152b05bc0044a7989660fcc29a84e504d1296650389f1910e15d22aec6f70aba1a3a4efc395075d1f4e58186f48d7f284c3ed4197806e1afc24084af129e1f4c3a186130522005c19e81968fa712040c48a510fa6184a4eec56b11c2104c2cb499383ae264a4edc7b102621d0a35fc0370902276c35f494f8736277235fc94f0d7d276e24081d5130205bc4ed833d068613bc09680170a4a027453486b08d7f1d1c4ee86bf0011253e4a789df14d22a6a4efc94f00ba0d141f383dd067a2a5458046bf83ae0294219861d07ee2944534833d0686005c35f802293bb0d1417584ed06fa01724edc98102de047c1a184ef035214924c8c7c50ae50ce61cd83f107de027419c80168867029430e891f04ca0fdc50984a501960d4c219482b94260eba399c4a508dd1b3e25286fa8d7f039c064803a8d2712cc252c411155111c648f8a12863f103c1d74305802a277a170c6e90de61a8452c868c80e3062414f403780e6136403982e100e2291401b42f58736008c05183f6806f1b3c55a82e10d9e0bd45788037000a0e6c16e83f7017e029c06c82f3063e276c2c9847085370f0c349407385c201c425286bf0e66129417089f10d9e0d7417a830507360a6c1fb841f000a264453c82e113e21b3c1ae82f5060a0e6c35f84a508260a6c1fb841f0e860c8c4c8828f014620642b3810100e614f4043866e8d7f27c4367882b094b1b3c1ae89f105ea0c141cd82e100e2129435f893b13b51afe57889f10d9e0d7417a8305073600144c8829b05c2276c1fb841514f112964f882f50d9e0d74182839b000a0c8c14d82e107f2132c4ed83f7082a2bc44ee80a701b22a64376808f0f22195c2d4853b094a1afa578c9f10d9e0d7417a899105360c141cd82e113b6105458a449d854e236a17ac49d05ea2bc258bc53507c6247a58acabb002d2c4e4be81c915dd127617086cf06ba01c424e8017013a032c132853503aa075c1fb8b0b868a002224ec0710d9e127417a87d294f3029c00f805c94ab2a740e4818316151f4e3e98aba93e30bcc3678071006e284c0b389f10a66123c53e891e93e3284c27987d387ca1f4a2f8c5f110650f6e37786dd0d5e1a2433981290456234219ac8b50cdd0b86170845508a61b3c1ee835d14aa2c4c4c889f085c30f6c367835d16260b8453c8a551322136437342e196261b3c1ee833505c22b3c5884b1389b60f6a3e9c7d30e72247a551c8950cad0f6e1ed82e10d9e0f745678b110df6295617983da8fa707540b1826a87b71b3c038803715461ce41ef83db04d629540b38a130fa51b3e36782dd05c22542588c449161f11340114b0d8d7a0f14339473d8ad60bdc39e4b0b92fa098a581c2ad0d3d2be60a589e492a30e6c2ea895113e12aae1e086bc94ab127429b49e390322952367c6cf006e2aac57c861d07de0fc42598257014606241a18009091e278a57cc071006e2a8c4ca8071006e2a8c367881b14dd2aae01b807110a62aac038803710a626541f5873904c92a8e4c083eb0d61206e29983eb1035214e0ea8852952b2be41f586b10e7209ac0b3816d002e031c0048aa315292c0602e83eb0e760992464c8c9002d2be61fa825984b213ca358c1d50d612a8e074803a95270a3c2b54a6f801229760eb853693cb0dec1bf84c8910f273c34e4837855a1a6a367c39d001200dc03889810a6a0fb4358c16f04d5065e4c7811482c3028c22683f282b329bc01141159302002202ec4ed159e149201bc2ed00ba065c57881150d6215942b5853d0b2200dc41b8305072a231c26c8a9f018e27941bb801702c21a241fd86ab0d5a05643484161910e117446988d901d2253201bc11515e2)) (q (ReplayFast.packedGroup 6 0x212628b858f0b06112c243844f0b0a03ac3ce84c90046068c27a8a6906aa27e241ac8f913c520c6430801688670294219482b891628aa055ca1b0155209e4c28688904b05bc4cb4199899a066209ec4cf02791ef600a8a548f3f03ac547470f8a622ada0acc1d502b10b560dc82d48d4b0914454441b88362c52348c51f163109360dc824c8cff280c4cf467d8732285a2fac48b0e1d0f5e23f83d68bd70e644e6449d872a28221e2c245093904b6242812c87270b744b44141831a0e4a089c0bb0226255405d879f028217d21acc5910cdd085e1e4866883c721bc2f588628283044c05d887082271bbc05d81e30f661abc08982170282221437886e5054e12041e28359100a19842f78380878b14ac53643598a1e18342f6838083c702ec33e89ad03c619b41e286a483c70d6405d867d135a078c33f83c50cd1078e4d680b103c519f61ac8885105e20943568a5f0d6a19f434882ad0f79209634487d581621bc23dec21502f617bc2db802512e50d660a08216843f085410f8668842f230410b80bb06b21e7e3de866e86b30d642fa4783847618da1acc8af02260d641d1c9cb0cdd0dce11b863686b3044c05d86bd0c6e084c1ac879f0cca1a2441782710a960e042f686530bc60e8c575435986b214c43ec838706e61e0a3cfc32b065a24841be87838536162235dc483095107fe2f580608227044c377414181761b42089c1130db900a62f781bf109216dc1238029021a05040ff41138d5e044c3724061837e087c0304113822602ec35d85f10b1e150c11b8af28da3163c29f46bb88ee152c53645f1817614fa089c6ef0be22a8408945f18be21b9235cc5b702f518561138041093f233c0bd4335911e22c432f4197838e0e741cd8971137a20d2089c5430177065c089839508320ec43ed83af01761c7401b41138226136c08981970c2a162c24f83350826180c4ad818d052e02f42c588250aca137c1f94335893e0cd4354c6af0dca1b74344878307010cd630a81970226162c19a463991c2232c4954623818611ba30ac49f0226065c2fa85910fa917d648a83fb0d5115be23b856e894316443cd449f8226065c4ff859115ed065e0cb86e4842f1aec1e086d0832f044c26d86ef0dba065c10b86af0d1204a41ca82250c2a23441fc84f711dd085e0cb849f105e17c435986e10d421a3410b813f0f0620c224fc49f0226065c250858f0b06147456945f18dba11dc357879f0d12152c2b7c1b91165128646086b90d5e10143448129044a234224fc19715e5126e00f8ad084670d8428641e392461b0a0cbc11309b608cc0cb81e3072a132c22d849b006e0bf4179850d031a062c3f8800889370e5422d83af076601340048883140618e40da8589060e143c35786dd0d3a2b7423b882683c7065c1ca81e3006e0bf4179850d031a062c3f88b0483c7044c1ca83b3009a0c7c22d80091106078c5394233832e0e540898237038e17c4250849b046620aa24dc49f093615ba2f8c113032e0e5449e41978226136c0cb444795b618fa0cbc1970ddd07162f887e8832f1b7457b81130996065c2c7879b0b06143c35784770a96188a0cbc11309961abc442847714da24f42988389073a0e6c00481050bea13dc44284770de21af40cb89e91342144c28884470cae1c4c30d85b7038a124a2fac1c702861dbc2fa82c981ce29a416446238d3a0c3431146a987821aa2536c69d061a17b4419408580a608ec04249bd821e002249ec23708b6071c5418537129a123456d491d8cae215a421c3950832210a465c5091569044e08986ec90cf1d0c1f085071581142e4cf886707e104b6285812d095d1376372838190661a7219fc5c30ad612bc0c482968537007c5424171803e001419f80a707ed044e089817105361634209846f127a147428f8a6d07e6137c4ad429b923a0a6c1c083ef09be00dc56c438195da044a14dc1130df60e5420c83f114fe267c1f78097067a1c7443f4113822613744898918843712944fb83ee82271bec1c0817109ba128459084cb0a3a147c011829b072a120429b88d904362a5c3218653137a12bc0898009005e0eca14dc3950536140c46581830e5126f627b893109be155c04b83f907e50a6e1a2899f053626f2590c82d02e12c7e1a1862e95a7161c0d58b1a877b156c13886ae861b1e7c186869c843714ec39183bd04362b4a58ec2bd001216861ce85a094db036401146cf8a961b3a47bc34314d91836138854b0ca617dc4d0824709ee23da186c1bf0c190196032830c88e30f7c2384b1b8582008a58cc2bb113e00224a8c48d068a254240fc531014a207c4c94639873618e258ac05111c92c0e38e841f16031d042b44af182ce264a573c41d0e7e159a56cc9df0df522c62a788b0956b10742b24aa9867a1cfa54dc0510f15218604e8861036127fe4ff897894db18bc39841f383e6284a039c395130a014c38480731425294e0b7811e94770f1c368417182e21372039c1f300e528c60ea826893db068c132415f82be098a40bc8170c8527761478167157614cc134427989f609e442b49bd800e123451d49b5891a0d14317459f867a2602219c1d70866167c011494f83620cf427941b1839206c400b489f891e075444f45a183ae10ca140c1270b420a02398ca130e6123be01b83ae909b21340fb8a5291af24ac2b5487d92fa) (q (ReplayFast.packedGroup 6 0x1c405c814314061a7435e86ef0de2151c1c5841304360c34344871704fe195c2f285ef0fe604a4148430d89ee29a423a830d0d11086e21a86f10a8e0b2c00f852513c60fe434483b91039050e05c807115ee1e4437786f109020a840a181ab034629a427a84f70a0624c41a284a5013a056413687c310ae10d432b84b30bca1d1c53886890242102a0a1c4810596054400f844d0146222c292814309ee140c252821b126e29e43cf853509ca09b408f88570242195c2f2868908171fcc34e4159920e264c4fa4143889a29442528a16817301c457b82b7056a05640a1840b0046112415b82b50046073c15081910d6e0d0c05c8531073a1d1c101811502de265c08f440b82b2002c03882b5056e136c31b8203039e12043dd8191102a1c54240802300120d0c0b7811f094e26020accaf700e20ad415b82a1116a08e42c88023089202e635b83430a621d1c3b089a70a1e13dc37786f10a8e15cc32f865310ae09fc344407182b202e457b840b0d3a1bbc37882ad082610d403844138dde2ab452c42918db60094342407182da151c2d0807110a6098c0048533068a267c40184f507f213dc287899080e316840b68071094a050458b8729052101c62d0899f04ae0024038848f1136227a205ca0315ed056605c815915ee280c34e81510dde1bc415681b314c6008c22485a108160754429816f091e01c408f440b870611242a38009026e0c3c246899f10ca232c1fc84a50a1e059c0c7857309ee1f1205ccaf7017203f600e8021039e05b40c8826b014a03f4148c6150011050e2c884130ad20a4439f83850ca902e60e7814314061054011844907061684036840b0422027405c814d10aa043c08b829f08da046c58b88348287073c45a82390b2208241058415029a215403487c9023602744b481428d230e0c2364415889a1a420accaf70f22136c5318415004212040b688c10352056453587af83ae1eba0acc15910a529ae54488c4918305b4240884b03ae23020acc1d500e20562460c16d0902227c27a88c505ba002220ac41511791e462098790882b1644531802308920d0c49b841514121292038c62b118201c2531c44d13b5297e4be825302820d541f94a5583921fe4131809d014a1c645774a2b84da1f0e2a385750f86215a4abc95704d5286e0c58b12942f028c30e816107e2043429884ee941312040b3893109e5280e2c886b893ff17843f947918b221e442b449ed8a8e264249bc99f0c3a045449b83f291970d144cf84a502822aea3e4c1cf04d605a408b840b0f92232a35bc1cf0322185400480a50b420fdc1a18abc81fb14d435b80fd0472255a068c0d105a527a6256818b0951278e44580a30c3a298c1f8879f021a14d4412826893bb06dc10a87a093b7222c05185a10d620022445c01d003e0bd2348c0a3003a073c15b840b04d6247c2d0806b094a043444546038b22104c30186910e7e0d6c23549d78a7a0cb24e6c01300221432483c9ed04d1238647084f08c2b07544834357836e1852195c32b06520d5c1c344dd89ba1aba3efc2150fbd26be0c48138934f05bc0a1898109de232c1a181ab0a49265e0c5813892e3154c2a387f714b125a60c6829e92870f9455d47e78fce15ca3d0c7a10ab5248e38c826280bb248c02e4937813a24c202ec74700b9248e280859e922b070c000481f814a14c440f88e107ed1b362b885470d99019e023806700751b3636686a091df14ac0114831851a20c4578800890631d0c3d885051061238619e897c919f115458e47fb890207240978a528dcf08ec467405d8902140419e8acf00ba1fec37382f907ee029408a48cf839225f44bf81ed0262013c00b44ab890213fc4ed84af006e12aa1f2c3e504cd172e22380d30b96008a2d3c5a70a29232e0e782088d9b1bdc21d86cc918302741354025836e0854012830c9103115415e85868f23232c39f46b996061a4657385648c73008c306c2bd0b9517660118447888e075c05289428b97028c358852b803a115458e82f5868a0bd2223c51f02da1a442468305868a13d2119c3050465102e0e789d704210dce2ba857105420cce287889e861b151c0db82ad042a1ae20c8c48d134d03562a380d50e2d04361a28a9480531abc34480290322043437241918b2218e2086c373061a044c46786bd086a112c44786610bde2204224810d10661a82086c3c5086a223c32f85f70ca614ac19984750f22268413889af0c1a1024123852503220432186c373022610d4467844b111e197c440830c80531b9434480290b22104c4bc40298226112c44086bd086a0f3c1c5844708ea14ac23b86e10dc609c44f389e9054e223c204840b09ee198432f86530bee0ccc12385b102b6172c2ec84f300520f9c49e86989103152c2a786f6888f044c2258449089a10d446088cf0dde071c11b802313ce27a41fc84f7110225440d381ab0ede2b0c22348cf8226112c3784881838e082c47f84470e8e2202460c6f10a9e27c4186865e910b221457b88c10d5d04362dc85df0219230622587d49167026c0664025804a24da458c00b130522be2c588bc91570d6c1c348a9804607445308ae10a6d221608986ec856716c42cd803f044a0772014c2b30051185613f8614906b075441a48718ada29aa055c003015521be2a688aa8b5f16442d748618a0e2772387c48d0e1d) (ReplayFast.packedGroup 6 0x2841fb42018a3a0d0c3b0831483ff271440084f707f213b44cf83f1067a21fa0f9c4190a0e2a4a0f1c2350415075e49485688067145c2c1802b0065034e2c68842806710642cc402b8056136429f858b0b1e0e5440880d3090e145c3a584c3098a0c44189820102320024017875900660ecc1d8831d0c9a2914150879d01ba020c0ff81e283a728bc0a540d380560e543a58615088e075c18a80090e9e0bd2062c1c9153a0a240c1826880ef074447c402b83e601dc2c5858f072a0b0c069893d005608e429e8859018a042c0e9871a8217248419540c583e600ac42c80770a7a08e42c782c3072a24f4484813700ae0f8c1948005112100ae03b858b0b1e07cc1618395127a24240698543021611542bf857b018a102c01582f3006e002440a84e3157e074e1fc83da80570ecc02b81d30056082a205c36f05e60c8c004804901110dbe1ca83af07661934024848d00110b0e31b84db060221641b782c2821702ec51788191392046c08543e387ca0e5403b858b03e6034c14c83b300ae23f440a83f709ce138c2758589031e0afc0d940d38572111c30a80d311dd0e2e13f89dc83e707cc03b858b02030e5430a8100862b0e54229851d068623dc1fb848d14f904061c58447072a0c54011848d08a6147447b40c58202030406283b08717007c2954315888e233c0048023014a0c520f9c38b03e61aa41f180bb072a0fa624089fc87cb0e5435f8a1312090f8e03b858f08a60e2c0f986a909b60b0a1f0c049076507ce1ca898500a608ec0f9823b0e1200dc2a1438b80ee163c2c581ff0ee10b0e1ca8707060227f420b8999070e0c920ffc6730d3a1b4c35781ff11e1078e35986d70d4219dc0f1868c80ef01dc4e982c30b0e034c50642c393a60b04161872d0b050b0e160874c80ef0b0c35c85cb088e220403b874d0b050b0e161844b0be10b0e16188bd0d510b0e1c582c30cca15021c5c5870b0a034c22a8afa85870e5422d8845053614fc05d84550b020b0c0d1838b075e0ec43f78a808717284c20b83dd0c9a0e1c278853313320c9c0a0818b0f710ce61ca80568633249c170431588a61e3a186c39b068a278212cc51b09e905c61fb83ef017e05c210dc0290286086c22a82bd1489086e0a1821b08a6176210dc1430052096418684d904350c36014814304b20e74052878f0045096615d89f28437086c01180290916050c29087ce8437050c01484870012086c07e89f30045086e2908315098506c64248028828700a42438142832f17bc3ef41698a8e1fdc2b8416186f60dfc261414380ba00a40b0814303aa23e41f481688287065c3a281b1032e058402e821b014603ac00481430cb5086e02e8a0308b906c60b0805d0052086c29a83e9036205a60b480eb0d6105a6011816904d6136407e421b805222340d8c02909b2086c014816100ba113407e8b0f0a3605b427a87af161506960d081a50989058602e8029004227940b08537103227020b0c021003e14d43a383e9028e26a202ec029090e017205cc68f0d46218c33c405d8052017405c82590686146458f8747094a0fba02ec02909b200a405c860300ba05840b781d5036203f415b80a304d20c34287831914be167c4be431985421bbc3788547155a15ca186c16f03aa180c0b080fd014609a406e87610986131441283e1021e1f44148c31908d905864ed816083630a4402ec02909b202e430180290e8e0174349830d01fa16840d880090a060d14011851b0cb90c363a3888b14dd0bfe009886c84b30d0c12c429183aa23e401442598a321d8212bc37906ea17d2119c16304d102e601484d90172086e2ca853e81fb03f43ce8765098904364838432817300a424380b9005204340ea88f903aa175c433816f0ad61cd4134410d832e1d140cb853704ba0fc420f810d0011065e1ce8a5c817300a405c85330912122c00480a50b42187448f8742817302e40148021003e136408ac5190f9d02e608a80b90052065c11981b193b624e40114197822a168401489db133e00240b0c89f0a36008a08ac029090e04540a1c41d0e7e1d0c20f871d02ce250a08ac1150a6a2134282833d0ad609641f941158a6e1ccc12b81138a0e15aa086c71d100503f626388f5098502e605c85950c6a00a205cc02909aa11fc25586b909fe237c05c85630c560f9427940b989fe184c25482ff0e7d00a60148af70896044c49d858f0b0601de28e8a6680e308ec3b3405d802a1044259402995ee14e402e888500510176038807701722bdc501805d01fa04344be850d00222bc450d410d88220cf40b0898f128a0b2c3b081a30012123427a40fd839203f4247848d0012029440f8449089a008c4a281a311c2241a02ec48100ba03f428184a5036205b42728161059503f65348a510286253c16584a5073a04340b040b980ee01c457b80fd14aa09b4146897d05121044377833d131e045427b86f10d3a151c15680b90ab210d432883390eee00241998572822b0cf44c7859f12a2002207ec07100ba21f203bc07115ee128411b84150c6e03f455e838315ee112411b81c9127a06441a1839d032e1d1c08a816f14be07ac13481ed021e0f8c3b7807708d903f657b82370c6e0724104820b14aa25f41448411070a18a44cd81ef00ee11b422480fd0045050e5348a510596129422684b281730ab43e1407195ee))))) (q (q (q (ReplayFast.packedGroup 6 0x60c00480590192111c0f684830a7a267425440598012016400b81ed12ba0d7429e86ba882b0a342b48415086600ac225c419028510561468569082a0724001885b088f00444b14433851a159c2b48361082a07244b281871076005c08080c90222257220fc1c9051a08ec4bd81eb03da086c02780470836060c00b841f0ace0d842b4441f83920a3411d81ed009e25ec10d8047083607ac08881830b16107c213801d0e3a00242468017003e0cec2768525137e1c62213c1c90152241c16587f888370724146841a883f08ec146897b0b220e8c2c886d3051a08ec4bd821b0d9207bc36e441d83920a340f581ed0c8e1c6402a841b9446214220ac28d0bb5054e2c6895b02a6159a16ac4ff09022432161c2c30e820b5211fc2ad042a06dc11f44119412005a1f5c58f11790f960bc8423031a256a1f0c38510f50f7e21183b087bb108c38343c586ba07c453a83ad085d0dbe3c3853a86db20a448e4339802210c2195c4f710ad0ca6134826301c62512190c8db078a2b1218ec2ad0d290c5643b8016810b1e0c029823b076e150c1918084861b247c4ec826483af108c0eb41978f820ab40cb866085eb241c16542eb910e1a243ef869c8467075411942d58ad2141c41c42c38ace15941478838847f09fc24f41078282041a0f7c23f0dde0ff42a48491038e08e41c7843708c20b0c0018007091e2aac49788b500a609b40f7855b137a194410486050b2a0f442be832f0c9d0b0e24881c7047218fc0298aaa847f071c3df8aab041f24bc0298563125606be17e83b681e70b4416981af01e5080607481f283f314cc29a82ea83e71164015845c83c715941ad847283630e5c1cc80088113015411d8a11011105c62c885670aca054e213892a829707240f6897f00aa27ea08cc5ef02f5033e08c85350a660b1c262851b09be175401140ad8af615f4076406782f2256c06385c28057019c056802b036102b6376802b1231029e52282bf014d006e06780ad003504d63c1866e8207054c4b9410194ea2bba069c1170295029e58d8a448143071c03581e2810f1bb426986dc80cf2bd401586bc80af00740108a45090e03f201dca2709e900ce37f853a805700cc225877f005600b43c5402b872a00cc225840f133e2c14019844b0efe244c0698395081e1c6c4cf803b00ae008c00480d908da0c84019844b072a103c3bf80d9005603841d8890911fa08fc0434057863e00ca01dc01d0a3e1074004848f082100ce015839500ae0c0417e80330076029c0e68103020204d40f981710142019c36a4171804621ac28e8171142507ce02b82fd0066029c01d81030056147c416413583e61432081c003072a10642858102807700cc02b82fd00560e542298455014e073402680230a3e040c18a81350cfa224c01d83eb0136005c45181f3831a062c3f8413594260f7410788a28207013420c88d7125619f408188b30e39029e02b82f3026a00ce0f981f9014e00ac1ca82d5006620b440a851d09ce0b0c01140338056015c0fc803305da0c0437687010402143c37e86430c921864313831d0dc90b5628f820183e600ac0fc882c80670e540198a45090e145c38d8a770f3a03f418d84c883f300ac36a802b00ae0c040f98453014e1154011851f088e0bf4176841b0cfa005c1ef83dd0c9a2b5c23a8533090e13dc0a0818b0bd61c04376805f00d220bc2cc87050b0a14ec15086430c82186438f849303f21a620f9c02b014e106417a40a785aa07cc05341ff8c221b820f9c39504020db2053c02b0daa0e5402b82f303e6002448480a70c1a0b54186802b06021c0417e82ed072a106c00b86ed0dfa190c32486190ca6189c37281ff0a1e0c7636e84770fda2c1a0ffc48f11a613dc50a86850d5607fc37041f38656015c17e841b002e00ac18082d5061a1c0417982ed072a0024247802312121bb456586fd09ee190c30c86e5142a1b7a053c02b00ae0b5418682f3072a10641f880a70146025c004871d121215ac417826d120a0e5420c83010e022394413803d14f6055c37640a7872a0b5420c83f100ae0bf4053801108360f92053c01703e6029a186c2f3072a00cc52284870a2e1c6c53b80fd0636226216ac05705e60cac16a800908aa114c24780230a3e193216ac02b00ae0bb418082f3061a0c74194870108aa114c17e83950836239400b803d0012123c01189090dda2b2c37e870309ee190c30c86e5142a1a1435582d50dc10ca6223874e863b00ac02b86d508320bcc22a845308361c742b2857b15a90c3622a84530a2e22643a7800906360c72107c141141d015e194802b072a015c1f086d480af0e5402b836f13be0c340198419082e284c015839507660ce405d83e9041e0db600f834313c1083e38080bb070e260c192807901020c1c18b8999000e0d1433f814d0c5e083c28786ed0dfa192451d86df0c4e0db219cc2010c710c3601984170042111c1c380bb061a001420a430d80420074223833901760e541d9832500920c3418b441d803a111c0534415862e0c921b7c9df06de0caa209ca7b0e061a2a1b7c74f0a3e1934247836e8823004c008865d0a1a0d1456a440b87060dd4236807d064d0f8e26b847f13d10cae01586d4865300ac391431d94661f5a18ac2bf158d0bd633e86d482e3234c1ca8021068605c400484f10b7a01344b38ac88587) (ReplayFast.packedGroup 6 0x6c378802b0d92050c35782710ee9006e0a186af04e2152c03180750112137400d87e50d49022635780b10d1208ec03187b301121b24039c073005102260a1855313961abc05886890f6608ec21f89e707f20ffc35e8053053a0edc191808880371abc15386e50d3a13740df821d027e1f9c2f685ef0a22144c2fb86010492006c16941558fca1d420a1c6ef00c61b940a18689083e1abc3df858b0b221bc43698a570782223c35e8661041e17bc0e383808287018c0ec81430d7a0f043698591098e0b5416186a88287076403181430dba055411c88b5098e150c2c586f114ae04a457181cf00d2073c2c586f109961b944418727001209f429b816f09ee15841ca876b04c6185c02cc2a10eee0162034c00300d2253213ec1cf0e4e002429b816f093e13bc2928abd11fd05560a181d900c6055435481df832e0a3c3a088c2832f25ac2b441558d3a08540db80630dca050c36e84770b161644378888714ae21bc36488c705c212ec01e82fd04da1cfc0ee86af0bc20b9c19a414380c61b9426d89cb11d222bc4aa869d110e1bc452b813f16120162031c81302061bbc2c886d307821af4408857b04721a7403186dd11da0c042af89168207040c378854702aa15ec0ec81430bde13644d68887155a0bac1dc857482ab204c08185530b2a1bc426c89ab135a1a24571888702a9050e35e86570d1209fc13d86c902061bc40a18ae282ab2ab421389530d91018e08188130d7a0e64377859114ae1b4c11281290de201d40db89cf02aa09b413e84bb0d92153421c886f032e198423c847b00c617942cd85c503bd12ee20c88c700a228620aac1b7044a04a43f985ff0bce17842d587770e3e10e43e089730d92149c0aa884f05c10e6611281291026040c37881d915c6154c2a3827f0b2a109c364843f07321a7455687c0873308e44d681cf09960db427b8487110620641cc8009028e05bc104849f1579109e08186f1072a1e2c01e823f090e206434e4201825214f20a4c1b7025216d44ff4103820622d408184870a2e2564424882106f6134c15d842703e60ddc3b0410380561b242c5858f0dde1b4c2a483fd020615f411c89c9039e0ae40a489bf097612f410584cb0dba16240f782010d120ddc3ee89d1154515f634e86c90dde1b4c1fe854915ee15f432b85e513561a2413f89dd0fe600f409081290f9a1b722bec7dd0ab61a24136823b12f5148e13f81b70ff905264e481cf05720524105806900d6148c0118a33147e130a081c58b0dde1abc01586c90b1e1b4c1fe85490af606e43ee86570cb217942f785ad0afa1b744df821304721a7456e81028afb00ac364858b0dde15242c786d307fa1abc2bd87dd0cae179431e457b93561a222b3c7ab03b514f60bd827f10bd14e607580fc87930f2433940d5855a035210fc21f0cd6089c33d452f855a1a3a295c59110251486063818903d20a5a28dc1a702a1079e0f383d28a1708bc1128668895719a433c80b10cd90dee24389590a2e208407581f3018a225c1bd85f485470a8c25544d38b0a03ac2c141718a1e1cda080c979020205040b842d585aa134a273c5c107a112162428132885f00ac2c6842e82b3113c0ac44e3847624fa269c48109fe176c2b280cb002e062446a42d58a0a15943ae835d05a905662288022823b0564483811d0e71131e2c888b48043007c01044b3839209a2255c1bf0a5e229224fc53109de0de4279449389de13d41aa834688e709fc4d2446986ba0eca15ac2b512911176134826301c60b2a219c4330762238c025445b839e116c01486cb0aea15c41b982a10a1e082410580690012123442581a10299116e0e7888308b61b2c2ba837305420024034820a88b7220c1ca878b12122b3222cc6eb0d4620cc35a429d838e08140f6863f02560a7222ac39b0f01114e0b78a3088970f2c33941ad80460514513851b0359111e245814511361312219c421146910a61cc8397001204bc475442795f2008a20ec535075d106e04b83f4882b19cc1e2c3c90da50eee37286210d390d6654f8a4d07e90b9e3bb871f11120eec45d41e78c0a19420c3c571033615d20c1c023089e27520b1c4db0c6e0c0445e8665065a11a438383b70a62079a080c5690852216a062c29b0b0a0dfc2c3402180420b2a02cc1010ae90136062816300b20a341cc804d0fe204c441d83b082c7107c1ac8414818b10542c8858b0306016420f828d018a058a0c1c059000a000c20a858b02860e54418416380b2000c0e4828d0f2e00b43de895c818b19bc0028003039201343f881ed12ba08dc00a818b03060314194809f059600840a5c34709e1016620a80590b22107c33741018a9a1b2202cc0590f6204042e180551296042e25383b68203040402c87b103920a34085814b002e0154502414b882a107c1af835b05c2002c4eb841c8217105408080590f62162c2c881c9051a214413480e3021607b40a5897506be0b82085c1c904d2038c11b86650a7a0ca41658a47004222ac0858531098a260a085c3af07620d7c37c410180b21ec420a858b0b22107c0e4828d002a00440c3814b10a209a420d800b046e14f4051839505c20b2c29b80211466042a02cc4150b16164420f81c9051a157c225896500b220ec216842b0306058c00581eb03e20f1400482370752109c29b801f05ce257a02cc1010222)) (q (ReplayFast.packedGroup 6 0x27e418b837d09e901be3ad806e80eb0144041407187f20eda034c9d30582060a01fc03f07d601a40e581cd001214d4498813500aa1c2a034c03f0a021204038806900ea25f40448097010a120409787fb113e29c40a840978a3e14742708023057a098a044c58f00f20af415d818280eb136c03a408580d619ba03cc58f0b0e161428f815880eb00fc368806900e200fc280807300ea0a6c45840758a0200fc038807300d2002c03a88a1130501d6034800b007e28dc4c14073870e0dc414d8a3680d71d64441800880d308ec035403f80d2072401f8071846e128c3d9403f80d214043738931007e2c3402a842502162a7201fc48100d214044be80710dce01cc3378759007d01ce407806880e30724240816f025e214c538845c80d301a427f81630b2a22f2034c4ff00b613dc26d80690a8501ae251854280d31b2c11b86ef00d21af41ff86c880d3155c32b85ef09b901960008b0c80bb2054484800880b7140c02d839514261c1a02dcaf71226016c35e83c30dd9016e28184a500ba24c427f848100b6000c1ce809b07e210cc01488070a6e204c01784670532033202dc503094a120402d80090736267c1a28b11086600a426a81a504b1016e02e802b12621404034805b039604bc319823b046e0b14032802900aa1e2a032c12f0396120429b84d5088e01c4037806501f603b2034c503094a0174498850109021be404b878b00521354067853707da01ac28c8a2d058d016e28184a51262120402d83950052135403883f30686137c40688b900d2043c01187d101f60a42038c44d08920f9c035c023144e096202dc503094a24c41fa8adf13ee137c011806900522a6c02d878a80d305141eb405b8a061294383805a80bb0174034821a80bb0174498809d0056140c03984a5089a1124011816d00e20d1439d8a4b00d61bd41e1878b0d8501ae02e8073089a1124498809d0a0612940118071068a1cec0b68a4b09fe10d403586f307861e2c360407180e21d22039c0690df501c6358875f0ec101ae27b834509ca1cec1358269054228aa034c931013a140c1ca8a1307ea0d14272873b04d2292c2ee405d9262027401585030d7e017437d8931013a01a422980cb005613fc28186bf00ba164c31140699262027422a873b0a0613fc553806900120504064839d021901a6553874706860fdc05f80a5002e0be40044065822a008a031c4370086295a02fc509060610ac1b1404f80561bc43c5803d047e1bbc2c88318808f1bbc2a48a07008700ac364403f872e002201bc0530409006e1c686bc8003050c03186e5006e1a74021802b0d92152400086dd08ee006c1fc83ff0d7a0214344827f071e052200dc0630dca000436e84cf028600dc34e804705520aac150804300561b242a4801b027e00fc344823b0392013c35e805f04f609b449181ea80bf15b432b8625096e1e941b485a6807f08742914001806e1a7402382a90556050c021802b0d92152410e801b048a018c37284db0f061b4434486d304fe06dc1fe89dd0fba159c01e86570ca2048409281230f9a179430286bd071a233401f85b708fa0acc00085cf0b7e0cc406b40478286010c01586c90a92018c37280370d3a04fc10e8553008e1a2413f81b712e617b432985e30fe607740908129007a1b7426d87cd0da210143ee40478286010c01586c90a9200dc34e801b00c61b9411d8783039201c42a186dd0da6132c1fe805f12fa25fc0f684e3008d017e0e4802b00260d2402f826d03da07ac023c0470e32287a02fc477027e08742ad86570cb2186c31285ad024e1fa43d282d305a20da407a80f0809f08ec0e48783125a014c042897d0c7e0d841a989808087018c37280370d3a04fc10e81430de2221c021804f0f061a22027c11912e5010e01b888702861bc403186e50d3a04fc10e86dd099e17cc28980430d1208ec02f8073009e1b2202fc143006e1a7437888870dba154c021868900c61b942f98513099e04fc10e85450b2a013c364855d0051013e23b895310de19840e081c30bde18940fe80650f49010e10e81b7040100de00d814300c608e44e581cf00d2013c344805f135a08e403586dd0252089403186e5099e00dc02186c880d7272415c858f0b0e1614228844f11e9010e2a486dd0252089413f80630dca133c378828106da13dc03586bd071a09ec1ff86570ace17942fc8977037a010c0f0406b839e08e4031888304f900de13f802b00520c7c378803709ee0db202fc04f0d12050c2a989cb0dba08e403186e50da6017c364802b14e5017e094822504fe133c2a483fd0fba159c32b86510a5a06ec0de861b0bca22544bb8605024e078427c843707a60f4405782d90e49013e4e586dd0472018c3d980730d9207bc03181430aa6006c11c87b300e61b241c7807500d6017c37289cb0dba133c0e7806900e21bc421f845b0cc218241df8307127a022431f8009009e01e416f80a9064e0ad41c180228113198431286e5011204ec1038333096d022600381cf0dca198430d872702de09f4322811e80eb073c11c820d129a043c08d820500a600a41cf85368037006c378802b0d9201d411c89cb0dba0224344876703df07bc36940898d5e006c378807513961b7401586c90286152c03186e5071e15ba03ac06300361bc403a86d300e21b4426d86a880eb018c26e85ed0ca6) (q (ReplayFast.packedGroup 6 0x6740af42bb876e0ecc41d812d03610ad626786e48513020400542458a6228a40d840a381460e544458345091a175450981671576063448840e987f208b2051c0a301d2091439d86bf123e039c1ca8615155e012420a40e98e760e5407580e908e217540518265123e0cf43588289002d016e1ca82fb00b5036e106820b0276036a10ac8d9025608d43bc894c81ef0e5407b417b871e1a0206dc2a101b5009610a817b0bde00920d2c837034a1b1a06dc0db096d0ace1bf845e855f26041a98238838708340e182088557298410442a589ea0ddc249429d87761b7213dc4d10dc905d6558853500a605d2014c591005107060e0891484ef132c2548700812b05bc0b3809f012a0cec00b4275802a2372097c079076a0c0c17d892b025d0936004801684932364179841c845b0bcc1d7417585e60eca00cc019045a05d20dcca8107610656246834512a22aec25241098212100c20085b88213156c2ab828309f216e2049c017084217f2022c3450e7500662fb85e30ca6152c13b81b9138a156c1a6829d04521db40ee827502fe168c2dc85d10b92177c0ca80270032024c13d82ab0089006600c82a502121b3a0cac54b04ee06e4124824d032a0422155c3cb053b0a7437642a9807a0e241d842a386ee13c20b0c1610a710a7605886530de200ac03486d30b8e1b22038c0710fb90a6e201836e853300ac378429196021592144c7470196031c20d8345155d091620780a3089a1f6a11cc007091e06aa115c189018e005a113c74714fa0fd455480f6844b15c410d8572827b04f428982af1319018633980610d39086e21f831c843313043be4213872e0ec41d780510e3a1cf20fac0490761055640c81cf110606c40b781ab093e05520ebc0e3000507160e4806b02de1cdc22941ab89de13cc1bc834682ab0bfc0aa401b8a7e136c26c86af00d222b436486dd0d12006c14841a784c60ca422e81a7098900a618c802882ab2af413140cd8ada07d43438681019a05544a940898d2e1b1434180890ce1035e2c885410846075c48d82390b5d02261c78219036e262a03bc089046e1a2202ec0771505013e1ca890900ba073c0c181910832284c53e86ef02ce09a402782890d110176064805d081e0f1202ec3951212000402e8883091a267c1a288970baa035c3c581f280bb0e5402e802b0de224f45714183839e06441ca881912122a9c53e80a907ea24cc011879f103505262c882c2828b135445b40f781ee241c1f883f506ee008a07bc0a30ea9013e13f80f70bca01cc10d83950192089c3c5804f007a1a740f088190252120436e40f7843600ac37883950192089c0ec80010aa6180432b866102f60a841588887039e03dc3c5813191fa0c3207bc1cf04fe154c023855b0e2e0d3437886d301ee101c0a2843d0e961b92044c0c90d5e06e404480690da60f3435e827f03b2154c023800104261b241fe88d10f42060c1ed40898faa1aba03cc83b052610b441d85c3026201e40f8853315620bec2574079907604c421685c3075a12bc096814880d30fac2c7881300f208ac04480690d5101e6044858f0a82084c36884cb102601e428786dd0d5e01a411286a10dd211dc0e2409b835621a203cc0790b1e09f404d879b0da2150426c86dd0426089412281010d4109162c7827d01361e6c368854109b21b741098225048a040437442458b1e09f435781bf05421504109802b08ee154436480c9071e262a112c02b0d5e21d4364869d0dca0e3c23b82248137163c2a0824501350a462b786e484fb16142c182bb02b109162c7806884731cfc1db807f03c508ae2c78100844b04fc15140e1890e073c40c8939036226040b78257157a008c524884681a30ac40684031846a24b2002c00501c2000a002c03101c20012107c7ad0a220d9a100c2cd041107f622182b10ae907be11e881080bb121c02e41ed88420eda0e6c237038e051c0e64077838e01dc29b848915010736104876f0387039c03641a59282254a099c10f026501a60348078832f0c0445583870f5212c400a848483070484485414989062a020a2c22710e628f416b82af0e55041e0cb810712f1050e2a786ae826b0dac0c985ba825f2ac40f84127913a04bc0d841198a260462092c34b03321caa091c2b1107d04661578572822b163403489d302b2161a088c3b1130e0122086c58b0b09042e0d8853681e708bc07940fb8ada25c207ac56d0d9903c62b689f081af14d41ac40678846019a054c1cf0569026628b87e080130264004409f813e0022024c049001100be0178008805b00b40044035806a0022002c0050151000e00180a880db000c03640cf89a214ea052c051084a1f1a039c0010829016e39d87ba807f0294042803e8083223c357403f89fe1bbc01f868900e6029402d84f70902272c26d86bd016219cc36480cf008208ac1ff89ef0cae181c2f283a505da12b40908472819f0e241c688190d4d0326000867280e701cc37840a580e613fc01f8931014a0322066c52f0cf5032637786f100021a24339869d139e0d5c35e40a5860218dc45e823d0f961652039c4db00e600fc2a1809b800208f2039c3eb074602140394097812a1ac2042c9cb09b60c0400580838e2a0fa2039c3eb007e016c49885010902136c31b830107d208f446284ad072e014408883b7028202fc2298073064a) (ReplayFast.packedGroup 6 0x22d4150826d12fa19cc45f8688800b009c032800500b3162c0ef400580ca02140d88059004e0ae403481cf002a02fc06580910cc61e4c00280ab04d502fe15c81cf02ee1e8c05f8005042202ae0d0874b0299021602c8027057201a403281cf01560212048c0cb053d0216429848f02de1da202cc0270572073c07e805901be214c358816f0e5e02f45248793007325a401c405980ca009c0e7888301fa0ae403481b1005e1d2c3dd893d00b100be0d881f4804f009c377802f010a01940e7804d026e03ec147850702ce063c0af81b2810b01940e7802f021611fc042402f804e1bbc03281cf015600bc0058288805f00bc03281cf004e1bbc055804d0107020c4d781130271020e2478074805f009c377801b0d921bc42a68065039e051c08d81170a6e0e243b9802f00ba0dcc07b865f0e82182c4298453040e080c04583d9065e13d428786e501b61b7202ec2b50db900be0138065039e1bbc0a380ab0511009e01385530da6165445a83c8804f009c01786dd00160192017c0830dba009e24880650d921bc42a681cf0122040c02e850b087e1a24094827f01c21c5c3e1865105421ddc302896d004e143c1fc889f110600ba070c06509ee0382048c0910d12154c37880010dca202c15a823709221bc403281cf127a14c40d882c103860b0c09d80f7021e0a842bb89cd02e207aa07fc2e5097e00d410840fd8b160a4207dc83b013503961da812f0606129c46b40d3891e26ea05cc2a70f320b3c2e685b302e623ca054c2a70152118c44740b183be157c3db8167107502ae21680aa815f1c742b08a20815b214c35880e5017a000a04dc1b1045a02c2038c12900e1025e0d8822d015d02560b68167012a008c19b83410499020602981ae80ff06c43c680ae80f711dc107812480ef05642cc407583aa294a033c6570ca217bc3bb85750171002e26b847f13fa0c041f184d70fa211fc3d48429072a04cc31583d70a1e002c15d83b708420d8421885170a6a13dc1fc8421028202fc3b983fb04d21ad43fa86b28017135c23f87a9015a14d426b830107c61f44214813307ae019c07d88410c560e540d8800b138e23f419680c704d2065c03a85af048501d628b807500ee1bba03aca91079612aa033c30109ae1f44214862b0a6a11fc3d4807500b614240f7800b11fa0bbc209809b04d6019c16a8a9080eb135c214847f0f52025c31b823d010201fc03d80751261025e18083e309ae1f44214813307ae067c01e8841072a06c429a847f0f5213dc209809b01a61b2c49881ad012e20bc54689890d11034e26b80d281370ea418083e309ae1f44214813307ae210423f87a902c203f404d832d001602b6028893081370374071809b0c561f641c3822b08de09a405682c481f7135c23f820109ae11fc0a381b113f903de27984ef09360de447a402f890e06c401783b0816306c41d783b105fa2a92057c1b1037101160ef8419008a1cec1134045883201142b08950804f15343ee87a704fe159c46881e10a5a06ec1e983d102d202bc1b280268153199c2d684648123009400d405b8b86014415d4027926a194430285470aea0ac40c3827f01ee16fc2e6839107a6009c02d405982620ec402c83b280b71e840de809080b30d7421880bf0ead00e60b7885305fe08e2012c6e500d21bc403280390d3a06a42078024807301a437880b10d5e016c03281d90aa601642988395036205540b789cd12d200e202cc06500d21bc405886af034a01a403286f101621abc0e788830c2a206402c86f114fa202c07d4059839e07642a9877f0152202c02c83b10092012c18682b7004603fc34841a5903218540e7888300d21bc413f81d90aa610d407d80a900b20ec41d7818300960c3417e82a1056e005c3e180230566059c27b82a280b30fe4210840f126a247c02c865081f7151c0458a7d005a1b24166838f07f2079c49a40258de20ab4364838f0049016e03280690de207642a980fb01621abc02d81d081f7019403486f101621abc02d80fb034a1a6a02dc05b063d03ee03486f100ca09fc36481cb07f210fc07d41cb8de21a740d4c2ad047e0aa4012414f83fa09cc2dd4149829e054428d81a9113d04061978980804f009c057809080530e84032401b80021bbc08084a10b2214ac01481490b5e006a080c5910a82040411e40f783fa061c389402f805e042a041c63710b2020a069c02b090e145c26284c306260c4424981a101a5037e15c889e813b072c4d140578902135428b8a4500ae22e4406885d13f213b431784f51056074c500406380c61b4a022c3950832286404e8925008a03da03ec5610846031c0c6801703c60d6c23580df06be0ebc1cb8a3908d6037c063801700a601f414b83e104fa1d8c44842d985b2076c211856a85b31c74028844a85ab076c16a80c707ba170c2988127075612a4265823384661a2216ac1db0846184a119c2bb007a14c41d484af0ad6048413688170a7502ae215883b08321cfc0558232859b14c41d842c783620ec20edc3c70da501c613f81e10f2a076c01e84970a520bb4038408380ca136c04141d1890200fc0aa4135826a16c20e1c1d103850b0e4ab879281070c0404142c1839205bc0854289860218dc38384db0e2a0a241db41cd95ca0eda00ac015067100c60e3803080bb01740e681b0833b157c52d871c82bf)))) (q (q (ReplayFast.packedGroup 6 0x14c400a800500060d7c2ca8517076e07a40a480748007004c00081b10d620e544c08853017a000c00f83930a62013400e8015000a0edc0f281e90a8601d425e81508043004c00081b10d620e5442980bd0006036402680ad01ae11b4004897d06b60d3c4c040098d62214c05e80388003005428780130c2a0004010873b157200240168a7d013e121c274872f04c6009c01780d708421ef406d402f87f209b437886d9005e10ac0b486ee805f1cfc21840278c2a0004010802715710086000801311061234130802f09e60b74010896f11f50086000888304c2123401784f305ba0cec19786150042022c01f83af0d92005428783f90862016437886d90a9a0f542e08570807f00044418261091a00bc27982dd03920ecc01e8057136d00be000888304c200542878013000a13dc116896f06c21c7401f86ef07f200bc034878b0de21fd410d89ec807f004c000888304c208b44b781c90e3a0d8427b80150a1e00f44db83ad005e0c7c025402f8dde0fe403184310fea0a62000c015002600fc00084e104ce06340a083af05ee2322000c013002a00fc441804500020ecc17b802f002d00060098015007e011444181c9000226da010c0210e51015e44180150a1e0654025c6c901ae01a436586f1087e1e24002869d043a01a4378801b039206d4002869d13660334081801a808b004c00a803f05e621da01fc73b0fd62ae2017c5330e760b7455d4015802a00bc39d85330026227c0b381b1007e13b4386833b062900fe00a802f04c2095439d85330026227c010816d036200140258023008a0b6c01f80d7021a02c438e8457076a084c060806f01d900fe017873b008a0b6c009889f03620ebc017873b008a0b6c00a85330026227c01081670362108401f404b805e1cec1878045802a1394017873b05e607e201fc3af10f20d841a984ec805f004c44f801502ce026c009802f04ca227c0d8801502ce032c00b835d07660054009889f02ce20ec01781b111062bf4186402f802a004c44f81b11106059c004802d002e11a4009889f0216220c013c02d059900860b6816701461cc4509802306ee24cc4ca826103210056009889f002a008429983050e7500864418a7d04d50056009889f002a0084441802d04d500860108013113e06c4299873b09ea0b741d74021802a00f43648013000a1a741fc896f004e005c010818d0e3a098c37784310a66072403484f50de200bc297804a8043227c3db84ef12fa1cfc299848d005a0c3200ac021002a009e1b0835309e10056009802112de0052010c013113e0b1a00ac013113e06c400a8ab90c3e1fbc1d940158026005c3de8533090e07dc16680db0861004e002801504ba097c0718883002629f4016810b00120214166802700b21c7421580210295009e00a825f00260974441802d021600140718085059a002453e8027004201a42188337141613c2013c005002a097c12e8883002606c453e802d0012038c04286ef0216121c129869d14ce1bc401384f109ee282c00b818b03e2036c34488a701a9009e1a3839306a60ed2009c01504be18541ca825d1106123c0eb80130356038c002808509260a940108059007d00560138045002a1854247816f08a6013402b82391302034c534849f06a20d3c53382ff0a4a051410c808280af0054229874109ee09b40b7848f000e011401382a112d202240488a670a3a0a9401fc9cd00ae00fa048c6ef00c61f0c3784089802a114c3a0804512d2009c0b7848f000e001403480210926021424d800b139901360b78141055d005600a888304b6093c24680270d920a8402680d703be016436c86f10a9a15d432f860b01120fe42af84f3065e0e3c1e840899432019e00880fa809b0054441825b091a06c415080050dde013427a84f30a1e021427b82bd0de203a44f6404d8dde005444181b1008a009c15080050d3a0b741a08a670de210741d983f9007a012e19786c90a9200bc0bd843f09ce254a017c549071500560d88045004e0a8439d8ab9009613ac134802f009a0052017c26d03622ae423a86c9000a1a7406b81df00b21cfc2b186f106a200bc2a68871076a087c0448661007a085c2f289b08097012c026c06900e5012e02681b115721cec0028021002a218441d80670046039c387804b0e3a286412884f080cf068c483874109e1005600281b11572121c23a8045004e0a8437780db002a1b24378854d00c6022403383fd0fba085a00ac73b03620014024802f155e0054073809105e9036e01286ee809b06c455c8487000a021415e849a808b009c364804d0dde15241508005008a14c41c481b10582114c136897d05160714287875f010a037415e86f10ae6197c329860b01560abc4c0832f069e11b403183d1017f0ff436940ab86561bba022c1c91106001430a8809101e2bf455780e7008a0214055816704a22572055c4b309e2282c4be40858e5e2512022c4eb096625f41a983510769009e002802b01460b2c01381a3096625f419e849c804f0e5430a80450dde028c01582a1000a00841658945004e1f6c1fa83451572121c0428025804a1a22042c0a303e5009e01586f1072a185402286ef0a8e0fe42078a13136a0474136855b0ca21ddc4384005839e0194002802b072a1bc44418183121210642078417142629f437781670b2a1b4c48f854704d2) (ReplayFast.packedGroup 6 0x2c01280290dca1344006868900321a740db827f0002009c2488043044201cc00e86430802194c028807b0b4900660128919005200343448229004e00640e782b90086220c4e181b101be214c358851d00e202f403a8410801b009437880290d1201bc2308229004e1244372800d019d01fe0d8811080f70a1441e817f0075006637286af09a2006202bc05712a500360068642802b00542ce4077802a048a039c01506dd004600881fe80e3004417f4067802a208a031c01501e1017e008843a805b0044016405b802a1c4202bc0110e4101560088a4e80a3005438b404f802a07ea025c0110ced012600886e8808f004437b4045802a091a020c0110a1900f600886e0807700542ac403980221aca006c0150ca6015c439834d0c82192c3bb85ad088a048c08c87130b76183c2e984fd001a0b5c1e580f8805f005427d855902fa1252015c0150a7619043bb804b0b620a0c14d40278dba00443448027007e1bbc22086430ca618642f1807080530044377402792320092011c01501a1008600a807a803b0054143836f016e055a002c011000900560238011804a004448c40138a9e048a008c02503b6005408a80150846004412480130a6206c400e8301076e04b401080a500b60cfc00b83a7070a043c02f8ae500ee2af2010c423003a0c041db8013036200444e380c70c25007600e8024803f0484427401d802606c402c8531002a108c010844b0de2050c21f801f008219842d4801c803f10fc1248147007e08c454587110c82143c3bb8961098a254c18d801e8043004c37881b100b20054211854d087e0dcc33085a9003a00440a3808280270044009802b002200540098423075e0bcc1ef82490896014402480930e96286438e848f02ca148407b811e8027108c1ef80290025007e15081cc802b00542c6842307ca05e402180fb009e0edc166800705fa24a4062801700ea030c23784510e5e00ea00ac0250de2005400880010846008c0138021105e0c840178059003e254a017c42307be00f40288a1904da00fc0ab402180220004109873b005214c402c81b10a9a10fc0b783730cc217942d4853b09961a7402e81a7036e1cfc01081ae8053077c2fe819d1439009e00886888047004400083dd00160c0405285c30a62008a010c03d121e0b6200fc6610b5200fc29d4015802200042258027005e1bc401081b7003e108c3a985ed0bde178c330895300b20f7c01e8013002a0772011c0390465004e47e8013018e0a3c4e380fa802728642298066802300a4495842b010200a400880230829004620a8013038e00a4495842b052a0a4c17e809300fe0edc29888830a0a07940088147022e03da01ac9530de1004e20a80130052008e495842b052a16343bd8152802700a4146832100261bc44a986610bde0182009c92b08560a3402c8063002610ac0114029804a00a421181da805300a40ba805303e204840228025006a15ac1db84f705da021a014c02908461052014c073143201542b584f70c26041c012803500520f7c1db80af05da0484043c03f010b1b742f4849880e705e420a406f83b60092030c0610d5d00d61188085045e007c01b805300620624495883b035d008e02c83b08037062411581ec802b09bc357401380de15e40394011838600d4106400989ee1a240e384870a2e13bc00489eb057e24040b580ff0e95002627b8517090e002400887ff0572004c3cb80148023121c28b84ef0132071c021837b002a14dc174801114c2029c03a82750fc50046243851709de02640e38377146e0cdc12b8a0111ae01ac008842e801313dc243851709de02640e3801b148605640048023145e0dd412b8a0112ce13240c2820303d5006e28b858d1482006c4ac408584620874013407d80b201a403740798a920422027c04f144901de1bb840a8027034c0094045824e011203ac3cf068d01ce1fa86c880df0fbc3644069881e1b22032c3450d91018e19e86c880b30e5436440578aa6011c3ee404f80fa05e2026c29d0049012e2a6814e808b01e407240018002104a01fc001010d00e60008276805f00043e9402d8002088a015c001152100a60008596804f000434f402580021bb2010c0010d15007e0008674803b1bfc545401b8056121c41080eb02b21e740d1862d04b20b8c249401580021662009c4ef012a13b2004c00112b201dc522400580022a62001c241000301cc0328001045e0322000c0010d5e006c2a580690de200244088543054e000c2ba84350176202a001c01b00d21bc400180091022000435786dd0dca0a042a5813d08ee032413882a70a86132c00286610cbe199c2f786250ca617dc2d6838113420ef4169804f0d920d341fc80ef0212025c07985df020a14440ae84b504960c240464009800a08dc11d80010d5e006c13880690de21a74190854b00c217b42f786530bee180433089a1077a18ec169812312a60d3405a80b8800b01a4378800115c5000e00d816300160092000c0290d7a001400980150a1e00041c483950d9206c442986b1017a022c010800300b21c74378877313021534112832f1206197a001c013000206c41ca800900421bbc0318001072a1b242a4801303621ac4429808b04da02b41c480150a1e001400185870de203d432f86530c1602ac08083d88007004c00081b110a625f40108395009a)) (q (ReplayFast.packedGroup 5 0x272415c820b00361cbc0698947091a1de2007c0170ada002411880330c861924320864b0c4e1c7c2d686530dba1b9434e804d09f613e403c804f08ee04fc31884b906d20c2c28a81c10326066c059800e800f076c0038002802f002427b8003001a1bc448c843f046214ec008805b0c82143c3bb80d300c6002c00b400983b6002448c40138462004a000c9b90001006e0508000803325f400040178c7e0002008c053000100360e48000801708d40004009800201a402c8984800f000401b803103120a2c00840038462000c01440058002014c04e807e80070014001800b1231000e48c80010012005c0028517090e00fc29d86430ca617dc57483f9003a001c558800d007609b40018719025613bc27a83550081003627b86af0aaa13bc56e869d02b606fc0224009801a001400b85170086002401f853b0c86194c01d802104da290c00c8001038e145c243806b006217d403683131151005e48c80170642006c01f853b0c821ddc01a401b8002005c02c803f0a76190c32086530e3e2ba41fc898500c1005e48c8001007e14ec3218653002e00ec13680310895005e002803f0a76190c3298ae907f200740a3848b09ee112c00081c7046a0824164820c802700fc00a4011800210840408016800b004c00f8013000a00040ed80130092008c0168033006e00c4321812100aa186400882ed0035004e48c800100260c0437286af09a2033c3c2864307f2194c38389a109ee0912009c05d0a76190438f84dd00ba14ec321865315d20fe4009844b000200740038ab1006e26140408215046a1c640878041093e0aaa011c0010602014c47383b7036209140a0809c804302fc57440199342023a009c0290de21b9400984910d5e13441538018803f0f2c02540138026012401c8047007a133429d86410eee223c02b843500be0014000805900d201f40328afe8027004c53280130dc61bac266853b0c86186435a87850c821c7c1fc80010dd6133423b83cb0cf2014c22c83b7003e0812009c0130d561ed437f80198a761e14321864b004e194c2d689a1030217ea009c0130d5a2acc37f82710a761e1400c86430c82009c05486530eee09e44d0895309f21032009c477099a14ec32186490c82186432986270eee00bc0108013011d0086266853b0c821ddc23b86490c4e190c30c8653005e008c009c0130042009e153806680470004266853b0c821ddc23b86490c4e066432186190ca600bc1a580770056008402c828300e60fe44c28a86803b025c000401984e214ec3c286430c82192c03384090ca61ddc2d68279111e2014011813505a100360ec8001804a1a2448c8229004e) (q (ReplayFast.packedGroup 2 0x14007400789ee00240058003123208c429d86410eee001c34e82f10de20034243851701a6042a005c91904f6002c0018011002608c400a83f9000a0edc18180188027004413d800b00060034009823107f200cc1db864305da194c01d826d0002003e09080848017246401184f70006003400b800f0016) (ReplayFast.packedGroup 1 0x94225802912320004011803e800324640038003001a0044118853b002a190c1fc8653076e00ec176826d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h53 h56 h58 h59 h64 h84 h96 h100 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u20 := (R (R (R Z4044 u56 56) u84 84) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have u117 := (R (R (R Z4158 u53 53) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1350,Z2337,Z3616⟩,⟨Z567,(R u32 Z1496 32),(R u121 (R u117 Z2519 117) 121),Z4054⟩,⟨(R (R Z789 u72 72) u96 96),(R u100 Z1733 100),(R u117 Z2785 117),(R (R Z789 u72 72) u96 96)⟩,⟨(R u6 Z1077 6),Z2005,Z3257,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1382 32),Z2366,Z3784⟩,⟨Z619,Z1534,Z2579,Z4075⟩,⟨Z845,(R u100 Z1838 100),Z2849,Z845⟩,⟨(R u71 Z1148 71),Z2117,Z3320,(R u71 Z1148 71)⟩⟩,⟨⟨Z437,(R (R Z1426 u84 84) u96 96),Z2396,Z3858⟩,⟨(R u70 Z670 70),Z1579,Z2639,Z4121⟩,⟨Z916,(R u117 Z1890 117),(R (R (R Z3101 u108 108) u122 122) u123 123),Z916⟩,⟨(R u57 Z1231 57),(R u44 (R u43 Z2224 43) 44),Z3386,(R u57 Z1231 57)⟩⟩,⟨⟨(R u43 Z484 43),Z1471,Z2435,Z3883⟩,⟨(R u71 Z723 71),(R u65 Z1676 65),(R u117 Z2730 117),Z4151⟩,⟨(R u117 Z1034 117),(R u70 Z1951 70),Z3199,(R u117 Z1034 117)⟩,⟨(R Z1295 u58 58),Z2307,Z3563,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1370 u123 123),Z2346,Z3719⟩,⟨(R Z579 u108 108),Z1512,(R u121 Z2528 121),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u1 Z798 1),Z1758,Z2796,(R u1 Z798 1)⟩,⟨(R u70 Z1100 70),Z2064,(R (R Z3263 u123 123) u125 125),(R u70 Z1100 70)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1388 32),Z2371,Z3792⟩,⟨(R Z628 u69 69),(R u32 Z1539 32),(R Z2588 u122 122),Z4082⟩,⟨(R u20 Z860 20),(R (R u100 Z1849 100) u108 108),(R u57 Z2925 57),(R u20 Z860 20)⟩,⟨(R u71 Z1155 71),Z2150,Z3333,(R u71 Z1155 71)⟩⟩,⟨⟨Z451,Z1451,Z2410,Z3862⟩,⟨(R u70 Z677 70),(R Z1584 u96 96),(R Z2646 u123 123),(R (R Z4136 u56 56) u120 120)⟩,⟨Z942,Z1905,(R u57 Z3111 57),Z942⟩,⟨(R u121 Z1249 121),(R u44 (R u43 Z2230 43) 44),Z3417,(R u121 Z1249 121)⟩⟩,⟨⟨Z503,(R Z1479 u125 125),Z2475,Z4016⟩,⟨(R u71 Z730 71),(R u65 Z1684 65),(R u117 Z2739 117),Z4156⟩,⟨Z1041,(R u7 Z1977 7),(R (R Z3207 u122 122) u125 125),Z1041⟩,⟨Z1312,Z2315,Z3570,Z1312⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1374 u123 123),Z2357,Z3746⟩,⟨(R Z601 u5 5),Z1517,Z2541,Z4063⟩,⟨(R u65 Z824 65),(R u100 Z1775 100),Z2823,(R u65 Z824 65)⟩,⟨Z1110,(R u57 Z2081 57),Z3302,Z1110⟩⟩,⟨⟨(R u65 Z405 65),(R u32 (R u20 Z1393 20) 32),Z2379,Z3824⟩,⟨(R u6 Z642 6),(R u32 Z1544 32),(R Z2593 u122 122),Z4087⟩,⟨Z889,Z1854,(R u121 Z2942 121),Z889⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R Z2166 u108 108) u122 122),Z3372,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z460,Z1456,Z2418,Z3873⟩,⟨(R u7 Z694 7),(R (R u32 Z1609 32) u64 64),(R u20 Z2656 20),Z4141⟩,⟨(R (R Z949 u67 67) u84 84),(R u70 Z1938 70),(R u57 Z3124 57),(R (R Z949 u67 67) u84 84)⟩,⟨(R u121 Z1257 121),Z2297,Z3446,(R u121 Z1257 121)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u32 Z1485 32),(R Z2486 u108 108),Z4024⟩,⟨(R u32 Z749 32),Z1710,(R (R u117 Z2750 117) u125 125),(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z1051 u69 69),(R u71 Z1993 71),(R (R Z3232 u59 59) u64 64),(R Z1051 u69 69)⟩,⟨(R Z1320 u122 122),(R Z2325 u125 125),Z3577,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1378,Z2361,Z3776⟩,⟨Z612,(R Z1529 u96 96),(R Z2567 u58 58),Z4070⟩,⟨(R u65 Z832 65),(R u100 Z1826 100),(R u117 Z2844 117),(R u65 Z832 65)⟩,⟨(R u7 Z1127 7),(R u121 Z2100 121),(R (R Z3316 u96 96) u120 120),(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z412 65),Z1411,Z2385,Z3835⟩,⟨(R u70 Z661 70),Z1573,(R Z2618 u59 59),Z4116⟩,⟨(R (R Z897 u66 66) u84 84),Z1883,Z3052,(R (R Z897 u66 66) u84 84)⟩,⟨(R u57 Z1223 57),(R u44 (R u43 Z2177 43) 44),Z3378,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z469 u66 66),Z1462,(R Z2430 u107 107),Z3879⟩,⟨(R u71 Z714 71),(R u1 Z1647 1),(R u100 Z2681 100),Z4146⟩,⟨(R u20 Z973 20),(R u70 Z1946 70),(R (R Z3180 u58 58) u64 64),(R u20 Z973 20)⟩,⟨Z1269,Z2302,Z3517,Z1269⟩⟩,⟨⟨Z555,Z1490,(R u57 Z2496 57),Z4031⟩,⟨(R Z761 u8 8),Z1725,Z2770,(R Z761 u8 8)⟩,⟨(R u6 Z1069 6),(R u71 Z2000 71),(R Z3237 u59 59),(R u6 Z1069 6)⟩,⟨(R Z1345 u59 59),Z2329,Z3593,(R Z1345 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1353,Z2339,Z3619⟩,⟨(R Z575 u108 108),(R u32 Z1497 32),(R u121 Z2522 121),Z4055⟩,⟨(R (R Z790 u72 72) u96 96),Z1736,(R u117 Z2786 117),(R (R Z790 u72 72) u96 96)⟩,⟨(R u70 Z1089 70),(R u100 Z2042 100),(R (R Z3258 u123 123) u125 125),(R u70 Z1089 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u20 Z1384 20),Z2367,Z3786⟩,⟨Z622,(R u32 Z1535 32),Z2580,Z4076⟩,⟨(R u20 Z847 20),(R u100 Z1841 100),Z2850,(R u20 Z847 20)⟩,⟨(R u71 Z1150 71),(R u44 Z2130 44),Z3321,(R u71 Z1150 71)⟩⟩,⟨⟨Z440,(R (R Z1427 u84 84) u96 96),Z2398,Z3859⟩,⟨(R u70 Z673 70),(R Z1581 u96 96),(R Z2641 u123 123),Z4122⟩,⟨Z935,(R u117 Z1892 117),(R (R (R Z3102 u108 108) u122 122) u123 123),Z935⟩,⟨(R u57 Z1232 57),(R u44 (R u43 Z2226 43) 44),Z3390,(R u57 Z1232 57)⟩⟩,⟨⟨(R u43 Z490 43),(R Z1476 u125 125),(R u44 Z2436 44),Z3884⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),(R u117 Z2732 117),Z4152⟩,⟨Z1035,Z1952,Z3200,Z1035⟩,⟨Z1298,Z2309,Z3564,Z1298⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R Z1371 u123 123),Z2348,Z3733⟩,⟨Z580,Z1513,(R u121 Z2529 121),Z4060⟩,⟨(R u1 Z806 1),(R u43 Z1760 43),Z2797,(R u1 Z806 1)⟩,⟨(R u70 Z1102 70),(R u57 (R u43 Z2067 43) 57),Z3291,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z396 65),(R u20 Z1389 20),Z2372,Z3811⟩,⟨(R Z631 u69 69),(R u32 Z1540 32),(R Z2589 u122 122),Z4083⟩,⟨Z876,(R (R u100 Z1850 100) u108 108),(R u57 Z2927 57),Z876⟩,⟨(R u71 Z1156 71),Z2152,Z3335,(R u71 Z1156 71)⟩⟩,⟨⟨Z454,Z1452,Z2411,Z3864⟩,⟨(R u70 Z679 70),(R Z1585 u96 96),Z2647,Z4138⟩,⟨(R (R Z945 u67 67) u84 84),(R u6 Z1923 6),(R u57 Z3112 57),(R (R Z945 u67 67) u84 84)⟩,⟨(R u121 Z1251 121),(R u44 (R u43 Z2233 43) 44),Z3441,(R u121 Z1251 121)⟩⟩,⟨⟨Z506,(R Z1480 u125 125),(R Z2482 u108 108),Z4017⟩,⟨(R u71 Z732 71),Z1687,(R u117 Z2745 117),Z4157⟩,⟨(R u117 Z1043 117),(R u7 Z1978 7),(R (R Z3209 u122 122) u125 125),(R u117 Z1043 117)⟩,⟨(R Z1317 u122 122),Z2317,Z3572,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1375,Z2358,Z3756⟩,⟨(R Z602 u5 5),Z1525,(R Z2562 u58 58),Z4066⟩,⟨(R u65 Z826 65),(R u100 Z1778 100),Z2824,(R u65 Z826 65)⟩,⟨(R u7 Z1120 7),(R u57 Z2083 57),(R (R Z3312 u96 96) u120 120),(R u7 Z1120 7)⟩⟩,⟨⟨(R u65 Z408 65),(R u20 Z1395 20),Z2381,Z3825⟩,⟨(R u6 Z647 6),Z1547,Z2607,Z4088⟩,⟨(R (R Z892 u66 66) u84 84),Z1879,(R u121 Z2943 121),(R (R Z892 u66 66) u84 84)⟩,⟨(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R (R Z2167 u108 108) u122 122),Z3373,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120)⟩⟩,⟨⟨Z463,Z1457,Z2422,Z3874⟩,⟨(R u7 Z695 7),(R (R u32 Z1610 32) u64 64),(R u20 Z2662 20),(R (R Z4143 u56 56) u120 120)⟩,⟨(R u20 Z952 20),(R u70 Z1940 70),Z3158,(R u20 Z952 20)⟩,⟨(R u121 Z1258 121),Z2299,Z3469,(R u121 Z1258 121)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1486,(R Z2487 u108 108),(R (R Z4028 u56 56) u120 120)⟩,⟨(R u32 Z751 32),(R u100 Z1721 100),(R (R u117 Z2751 117) u125 125),Z4165⟩,⟨(R u6 Z1060 6),(R u71 Z1994 71),(R (R Z3233 u59 59) u64 64),(R u6 Z1060 6)⟩,⟨(R Z1321 u122 122),(R Z2326 u125 125),Z3579,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1379,Z2362,Z3778⟩,⟨Z613,(R Z1530 u96 96),Z2568,Z4071⟩,⟨(R u65 Z834 65),(R u100 Z1828 100),(R u117 Z2845 117),(R u65 Z834 65)⟩,⟨(R u7 Z1130 7),(R u121 Z2107 121),Z3317,(R u7 Z1130 7)⟩⟩,⟨⟨Z417,Z1417,(R u43 Z2388 43),Z3837⟩,⟨(R u70 Z664 70),Z1575,Z2624,Z4117⟩,⟨Z898,(R u117 Z1884 117),(R (R (R Z3074 u58 58) u59 59) u64 64),Z898⟩,⟨(R u57 Z1225 57),(R u43 Z2183 43),Z3382,(R u57 Z1225 57)⟩⟩,⟨⟨(R Z471 u66 66),Z1465,(R Z2431 u107 107),Z3880⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),(R u100 Z2687 100),Z4147⟩,⟨Z1004,(R u70 Z1947 70),(R (R Z3181 u58 58) u64 64),Z1004⟩,⟨(R Z1291 u58 58),Z2303,Z3519,(R Z1291 u58 58)⟩⟩,⟨⟨Z556,(R u32 Z1492 32),(R u57 Z2497 57),Z4048⟩,⟨Z769,Z1727,Z2771,Z769⟩,⟨(R u6 Z1073 6),(R u71 Z2002 71),Z3245,(R u6 Z1073 6)⟩,⟨(R Z1346 u59 59),Z2330,Z3596,(R Z1346 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1354,Z2341,Z3620⟩,⟨(R Z577 u108 108),Z1499,(R u121 Z2523 121),Z4056⟩,⟨Z792,(R Z1744 u66 66),(R u117 Z2787 117),Z792⟩,⟨(R u70 Z1091 70),(R u100 Z2048 100),(R (R Z3259 u123 123) u125 125),(R u70 Z1091 70)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 (R u20 Z1386 20) 32),Z2368,Z3787⟩,⟨Z625,(R u32 Z1537 32),Z2583,Z4079⟩,⟨(R u20 Z856 20),(R (R u100 Z1846 100) u108 108),(R Z2857 u120 120),(R u20 Z856 20)⟩,⟨(R u71 Z1152 71),(R Z2142 u58 58),Z3324,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z443 u2 2),Z1428,(R u43 Z2399 43),Z3860⟩,⟨(R u70 Z674 70),(R Z1582 u96 96),(R Z2642 u123 123),Z4132⟩,⟨Z937,(R u117 Z1895 117),(R (R Z3104 u108 108) u122 122),Z937⟩,⟨(R u57 Z1235 57),(R u44 (R u43 Z2227 43) 44),Z3412,(R u57 Z1235 57)⟩⟩,⟨⟨(R u43 Z493 43),(R Z1477 u125 125),(R u44 Z2448 44),Z3885⟩,⟨(R u71 Z727 71),(R u65 Z1681 65),(R u117 Z2736 117),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u117 Z1037 117),(R u7 Z1974 7),(R (R Z3205 u122 122) u125 125),(R u117 Z1037 117)⟩,⟨Z1307,Z2311,Z3566,Z1307⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1372 u123 123),Z2351,Z3735⟩,⟨Z590,Z1514,(R u121 (R u117 Z2531 117) 121),Z4061⟩,⟨(R u1 Z811 1),(R u43 Z1763 43),(R Z2805 u120 120),(R u1 Z811 1)⟩,⟨(R u70 Z1103 70),(R u57 Z2070 57),Z3293,(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z399 65),(R u20 Z1390 20),Z2374,Z3816⟩,⟨(R u6 Z635 6),(R u32 Z1541 32),(R Z2591 u122 122),Z4084⟩,⟨Z878,(R (R u100 Z1851 100) u108 108),(R u57 Z2928 57),Z878⟩,⟨Z1158,Z2161,Z3339,Z1158⟩⟩,⟨⟨Z457,Z1453,Z2412,Z3866⟩,⟨Z682,(R u32 Z1589 32),Z2649,Z4139⟩,⟨(R (R Z947 u67 67) u84 84),(R u6 Z1925 6),(R u57 Z3117 57),(R (R Z947 u67 67) u84 84)⟩,⟨(R u121 Z1252 121),(R u44 Z2236 44),Z3443,(R u121 Z1252 121)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1481,(R Z2483 u108 108),Z4018⟩,⟨Z735,Z1693,(R (R u117 Z2747 117) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u117 Z1045 117),(R u71 Z1988 71),Z3211,(R u117 Z1045 117)⟩,⟨(R Z1318 u122 122),Z2320,Z3574,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u32 Z1376 32),Z2359,Z3763⟩,⟨Z609,Z1526,(R Z2563 u58 58),Z4068⟩,⟨(R u65 Z828 65),Z1784,(R (R Z2830 u53 53) u56 56),(R u65 Z828 65)⟩,⟨(R u7 Z1124 7),(R u121 Z2096 121),(R (R Z3314 u96 96) u120 120),(R u7 Z1124 7)⟩⟩,⟨⟨(R u65 Z409 65),Z1404,Z2382,Z3830⟩,⟨(R u6 Z648 6),Z1571,(R Z2615 u59 59),Z4089⟩,⟨(R (R Z894 u66 66) u84 84),Z1880,(R u121 Z2944 121),(R (R Z894 u66 66) u84 84)⟩,⟨Z1216,(R Z2168 u122 122),Z3375,Z1216⟩⟩,⟨⟨Z466,Z1459,Z2424,Z3875⟩,⟨(R u7 Z697 7),(R (R u32 Z1612 32) u64 64),Z2675,Z4144⟩,⟨(R u20 Z958 20),(R u70 Z1941 70),Z3178,(R u20 Z958 20)⟩,⟨(R u121 Z1260 121),Z2300,Z3472,(R u121 Z1260 121)⟩⟩,⟨⟨Z527,Z1487,Z2488,Z4029⟩,⟨(R u32 Z755 32),(R u100 Z1722 100),(R (R u117 Z2752 117) u125 125),Z4166⟩,⟨(R u6 Z1063 6),(R u71 Z1997 71),(R (R Z3234 u59 59) u64 64),(R u6 Z1063 6)⟩,⟨Z1322,(R Z2327 u125 125),Z3589,Z1322⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u32 (R u20 Z1380 20) 32),Z2363,Z3780⟩,⟨Z616,(R Z1531 u96 96),Z2570,(R (R Z4073 u56 56) u120 120)⟩,⟨(R u65 Z835 65),(R u100 Z1829 100),(R u117 Z2846 117),(R u65 Z835 65)⟩,⟨(R u71 Z1144 71),(R u121 Z2109 121),Z3318,(R u71 Z1144 71)⟩⟩,⟨⟨Z421,(R (R Z1422 u84 84) u96 96),Z2390,Z3841⟩,⟨(R u70 Z667 70),Z1576,Z2627,(R (R Z4119 u56 56) u120 120)⟩,⟨(R u20 Z905 20),(R u117 Z1886 117),Z3096,(R u20 Z905 20)⟩,⟨(R u57 Z1226 57),(R u43 Z2185 43),Z3384,(R u57 Z1226 57)⟩⟩,⟨⟨(R Z472 u66 66),Z1466,(R Z2433 u107 107),Z3881⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),(R (R Z2695 u84 84) u120 120),(R (R Z4149 u56 56) u120 120)⟩,⟨(R (R Z1027 u5 5) u53 53),(R u70 Z1949 70),(R (R Z3184 u58 58) u64 64),(R (R Z1027 u5 5) u53 53)⟩,⟨(R Z1292 u58 58),Z2304,Z3522,(R Z1292 u58 58)⟩⟩,⟨⟨Z564,(R u32 Z1493 32),(R u57 Z2502 57),Z4049⟩,⟨Z772,(R u100 Z1730 100),(R (R Z2776 u53 53) u56 56),Z772⟩,⟨(R u6 Z1074 6),(R u71 Z2003 71),Z3246,(R u6 Z1074 6)⟩,⟨(R Z1347 u59 59),Z2332,Z3614,(R Z1347 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1365,Z2345,Z3710⟩,⟨(R Z578 u108 108),Z1500,(R u121 (R u117 Z2525 117) 121),Z4057⟩,⟨(R u1 Z795 1),Z1746,(R u117 Z2788 117),(R u1 Z795 1)⟩,⟨(R u70 Z1093 70),(R (R Z2061 u72 72) u120 120),(R (R Z3260 u123 123) u125 125),(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1387 32),Z2369,Z3789⟩,⟨(R Z627 u69 69),(R u32 Z1538 32),Z2586,Z4081⟩,⟨(R u20 Z858 20),(R (R u100 Z1847 100) u108 108),(R u57 Z2923 57),(R u20 Z858 20)⟩,⟨(R u71 Z1153 71),Z2148,Z3328,(R u71 Z1153 71)⟩⟩,⟨⟨Z450,Z1450,(R u43 Z2401 43),Z3861⟩,⟨(R u70 Z676 70),(R Z1583 u96 96),(R Z2644 u123 123),Z4134⟩,⟨Z939,(R Z1900 u69 69),(R u57 Z3106 57),Z939⟩,⟨(R u121 Z1246 121),(R u44 (R u43 Z2229 43) 44),Z3415,(R u121 Z1246 121)⟩⟩,⟨⟨Z501,(R Z1478 u125 125),Z2471,Z3886⟩,⟨(R u71 Z729 71),(R u65 Z1682 65),(R u117 Z2738 117),Z4155⟩,⟨(R u117 Z1039 117),(R u7 Z1976 7),(R (R Z3206 u122 122) u125 125),(R u117 Z1039 117)⟩,⟨Z1309,Z2313,Z3568,Z1309⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1373 u123 123),Z2356,Z3739⟩,⟨Z599,Z1516,(R u121 (R u117 Z2532 117) 121),Z4062⟩,⟨(R u65 Z821 65),(R u100 Z1773 100),Z2806,(R u65 Z821 65)⟩,⟨Z1105,(R u57 (R u43 Z2076 43) 57),Z3296,Z1105⟩⟩,⟨⟨(R u65 Z402 65),(R u32 (R u20 Z1392 20) 32),Z2377,Z3823⟩,⟨(R u6 Z638 6),(R u32 Z1543 32),(R Z2592 u122 122),(R (R Z4086 u56 56) u120 120)⟩,⟨Z880,Z1852,(R (R (R u57 Z2929 57) u58 58) u59 59),Z880⟩,⟨(R u32 (R u20 Z1168 20) 32),(R (R Z2164 u108 108) u122 122),Z3341,(R u32 (R u20 Z1168 20) 32)⟩⟩,⟨⟨Z459,Z1455,Z2416,Z3868⟩,⟨(R u7 Z688 7),(R u32 Z1601 32),(R u20 Z2651 20),Z4140⟩,⟨(R (R Z948 u67 67) u84 84),(R u70 Z1935 70),(R u57 Z3118 57),(R (R Z948 u67 67) u84 84)⟩,⟨(R u121 Z1255 121),Z2276,Z3445,(R u121 Z1255 121)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u32 Z1482 32),(R Z2484 u108 108),Z4021⟩,⟨(R u32 Z745 32),Z1701,(R (R u117 Z2748 117) u125 125),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u117 Z1048 117),(R u71 Z1991 71),Z3231,(R u117 Z1048 117)⟩,⟨(R Z1319 u122 122),(R Z2323 u125 125),Z3575,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u20 Z1377 20),Z2360,Z3775⟩,⟨Z610,(R Z1528 u96 96),(R Z2565 u58 58),Z4069⟩,⟨(R u65 Z830 65),(R (R Z1798 u67 67) u107 107),(R u117 Z2843 117),(R u65 Z830 65)⟩,⟨(R u7 Z1126 7),(R u121 Z2098 121),(R (R Z3315 u96 96) u120 120),(R u7 Z1126 7)⟩⟩,⟨⟨(R u65 Z411 65),Z1405,(R u43 Z2383 43),Z3833⟩,⟨(R u6 Z651 6),Z1572,(R Z2616 u59 59),Z4115⟩,⟨(R (R Z895 u66 66) u84 84),(R u117 Z1881 117),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z895 u66 66) u84 84)⟩,⟨(R u57 Z1220 57),(R (R Z2169 u108 108) u122 122),Z3376,(R u57 Z1220 57)⟩⟩,⟨⟨(R Z468 u66 66),Z1460,(R Z2429 u107 107),Z3876⟩,⟨(R u7 Z701 7),(R (R u32 Z1613 32) u64 64),(R u100 Z2676 100),Z4145⟩,⟨(R u20 Z964 20),(R u70 Z1944 70),(R (R Z3179 u58 58) u64 64),(R u20 Z964 20)⟩,⟨(R u121 Z1261 121),Z2301,Z3515,(R u121 Z1261 121)⟩⟩,⟨⟨Z554,Z1488,(R u57 Z2490 57),Z4030⟩,⟨(R u32 Z758 32),Z1724,Z2753,Z4167⟩,⟨(R u6 Z1067 6),(R u71 Z1999 71),(R (R Z3236 u59 59) u64 64),(R u6 Z1067 6)⟩,⟨(R Z1344 u59 59),(R Z2328 u125 125),Z3591,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u32 Z1381 32),Z2365,Z3783⟩,⟨Z618,(R Z1533 u96 96),Z2571,Z4074⟩,⟨Z840,(R u100 Z1837 100),(R u117 Z2847 117),Z840⟩,⟨(R u71 Z1146 71),(R Z2112 u107 107),Z3319,(R u71 Z1146 71)⟩⟩,⟨⟨Z431,(R (R Z1423 u84 84) u96 96),(R u43 Z2394 43),Z3854⟩,⟨(R u70 Z668 70),Z1578,Z2630,Z4120⟩,⟨(R u20 Z907 20),Z1889,(R (R (R Z3099 u108 108) u122 122) u123 123),(R u20 Z907 20)⟩,⟨(R u57 Z1229 57),(R (R u43 Z2196 43) u59 59),Z3385,(R u57 Z1229 57)⟩⟩,⟨⟨Z474,Z1468,(R Z2434 u107 107),Z3882⟩,⟨(R u71 Z721 71),(R u65 Z1675 65),(R u117 Z2729 117),Z4150⟩,⟨Z1032,(R u70 Z1950 70),Z3198,Z1032⟩,⟨(R Z1293 u58 58),Z2306,Z3524,(R Z1293 u58 58)⟩⟩,⟨⟨Z565,(R u32 Z1494 32),(R u121 Z2516 121),Z4052⟩,⟨(R (R Z786 u72 72) u96 96),(R u100 Z1731 100),(R u117 Z2784 117),(R (R Z786 u72 72) u96 96)⟩,⟨(R u6 Z1076 6),(R u71 Z2004 71),Z3247,(R u6 Z1076 6)⟩,⟨(R Z1348 u59 59),Z2335,Z3615,(R Z1348 u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
