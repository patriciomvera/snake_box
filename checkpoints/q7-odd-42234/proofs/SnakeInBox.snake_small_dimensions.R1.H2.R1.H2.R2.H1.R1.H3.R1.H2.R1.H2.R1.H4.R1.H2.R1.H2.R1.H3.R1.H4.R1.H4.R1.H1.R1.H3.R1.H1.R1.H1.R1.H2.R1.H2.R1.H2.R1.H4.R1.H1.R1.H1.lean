import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2455912 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2039929) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 57349) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022027194524) (lf 139103053717709)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 10200743953) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151012419) (lf 15369789635)) (node (node (lf 10671546515) (lf 3260715) (lf 10671546515) (lf 10671546515)) (node (lf 11215841098488869093392) (lf 12482723894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480325) (lf 15638257833)) (node (node (lf 14832345237) (lf 3490139) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 135254830006422) (lf 139104127590605))) (node (node (node (lf 873787397950718084) (lf 208915598639164) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 14227767301) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 12913153249393756454942)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 15638077637) (lf 13134568226422340206660)) (node (node (lf 101715094446217) (lf 3522869) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 13893198023) (lf 61030211084363)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 50033349713947) (lf 16040943791))) (node (node (node (lf 1368199) (lf 210015244632126) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 17046683653) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 17114587295)) (node (node (lf 12013756563) (lf 3227927) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 138553095848026) (lf 103916265447589) (lf 103916265447589)) (lf 1843409) (lf 131407411765419)) (node (node (lf 87046200935750735069642768) (lf 3309935) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844221098) (lf 53332555817045) (lf 16040960209))) (node (node (node (lf 1286277) (lf 1153061708313116862) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 14630469639) (lf 92919941079177) (lf 92919941079177)) (lf 55530505150531) (lf 1153045214564941984)) (node (node (lf 117110136283283) (lf 3457315) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 8781695141208057757862)) (node (node (lf 6241361947) (lf 3211601) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579116744491030) (lf 139653412798566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 51132995510293) (lf 13429788191944845393964)) (node (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 8389107765) (lf 105180088500219139439820828) (lf 1153052362061512880)))) (node (node (node (node (lf 548883) (lf 141303956299961) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1089553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 9298167940976811344028)) (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 15503777987) (lf 15504007331)) (node (node (lf 1677910037) (lf 3178801) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 15301640246) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436465227) (lf 16712016101)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (lf 8120639513) (lf 8120967193) (lf 69826438324327))) (node (node (node (lf 303109) (lf 141304224653533) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 15033171973) (lf 30239321546787) (lf 30239321546787)) (lf 139650796044462) (lf 123710025195679)) (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 114362498449544) (lf 13134568226422339960868)) (node (node (lf 828746454143238280) (lf 3473719) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (lf 16040714439) (lf 59930564976683)) (node (node (lf 12819095707) (lf 3178857) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 12765561280206010400794) (lf 17114718415))) (node (node (node (lf 11342651529) (lf 141304358953183) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 10200743943) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 53332690051105)) (node (node (lf 46732801122323) (lf 3195163) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 102815008776339) (lf 3195205) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 128657893703776) (lf 846777897163571364) (lf 846777897163571364)) (lf 6107586627) (lf 1071986469458493610)) (node (node (lf 1008894837821505680) (lf 3391859) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 855786745484361882) (lf 51133398294605) (lf 17248936113))) (node (node (node (lf 1679517) (lf 141304359002337) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 15301640199) (lf 101716168319113) (lf 101716168319113)) (lf 13758931139) (lf 1859683)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 1908841)) (node (node (lf 4093878293) (lf 3227987) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 138555109113976) (lf 31339772813337) (lf 31339772813337)) (lf 120960574849172) (lf 15906726093)) (node (node (lf 12013838499) (lf 3416479) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 139103322218715) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 140754200477880) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 11274616837) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 1826911)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 12482723857) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 1876069)) (node (node (lf 3825410069) (lf 3309873) (lf 3825410069) (lf 3825410069)) (node (lf 3557187619) (lf 16912449590) (lf 3557187619) (lf 3557187619)) (lf 6375989323) (lf 136904835899561)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 1794139) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 140754468831452) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 15435874309) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196232862) (lf 140202833862863)) (node (node (lf 3422773267) (lf 3490067) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 127557309071496) (lf 130307766132933)) (node (node (lf 50029859676187) (lf 3440955) (lf 50029859676187) (lf 50029859676187)) (node (lf 29140480991253) (lf 136353669906516) (lf 29140480991253) (lf 29140480991253)) (lf 53331750412365) (lf 13355929156955920744490)) (node (node (lf 14966841503) (lf 3457387) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 121510733373595) (lf 131407411994799))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 12080021511) (lf 31339370061861) (lf 31339370061861)) (lf 13356277955) (lf 123710025212113)) (node (node (lf 46732801187861) (lf 3359007) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 13208337187768711561254)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 126459138850916) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241820755) (lf 68726792478821)) (node (node (lf 2617548835) (lf 3252619) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 68725718605853) (lf 17248919729))) (node (node (node (lf 385041) (lf 17249050873) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 15704342535) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840311491) (lf 6778806307)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 66527500738601)) (node (node (lf 10805813403) (lf 3424597) (lf 10805813403) (lf 10805813403)) (lf 8120639543) (lf 120960574849172) (lf 130307900350637)) (node (node (lf 12013887651) (lf 3539325) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 121510733455517) (lf 1859763)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 442373) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 69825498701903)) (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 14630469649) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15637995717) (lf 55531981545509)) (node (node (lf 101715631349911) (lf 3375413) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691405331) (lf 123157785346106) (lf 3691405331) (lf 3691405331)) (lf 7449862223) (lf 1908905)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (lf 136351858458776) (lf 51133398278171) (lf 13503584176538449985582))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 16643981317) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010400) (lf 14967070879)) (node (node (lf 10403094675) (lf 3227925) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 50033081278531) (lf 1062977070778040484)) (node (node (lf 50031738707987) (lf 3375425) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 125358956118106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15101206735) (lf 130307900334283)) (node (node (lf 6509830175) (lf 3309933) (lf 6509830175) (lf 6509830175)) (lf 105015911276699) (lf 999920078253801626) (lf 140203773452463))) (node (node (node (lf 9887797121271134814212) (lf 140203773386943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 12482723847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235342531) (lf 141302345490593)) (node (node (lf 99516071190675) (lf 3211553) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 1053962173398221003) (lf 131407143526599)) (node (node (lf 1286173) (lf 3293515) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 139653278580836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 46734814781461) (lf 68726792478765)) (node (node (lf 2886000675) (lf 3449251) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 68725987057741) (lf 1153052362330144976))) (node (node (node (lf 647215) (lf 1157564759124410592) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 16912449543) (lf 58827831877675) (lf 58827831877675)) (lf 15369674949) (lf 7181459523)) (node (node (lf 10256632915856673923078) (lf 3522857) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 15638257893)) (node (node (lf 10805813397) (lf 3342681) (lf 10805813397) (lf 10805813397)) (lf 3825639465) (lf 14899789974) (lf 15906676941)) (node (node (lf 29139809902627) (lf 3441023) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 139103322218709) (lf 2040055))))) (node (node (node (node (node (lf 286727) (lf 8121032761) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 1089543) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 139103053717661)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 10201735192) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1468216364241534982) (lf 15369789603)) (node (node (lf 711652314142883974) (lf 3309867) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 14227767350) (lf 11879702701) (lf 11879702701)) (lf 15906611405) (lf 16712016103)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 8120967253) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 1711436585126035516) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 14228168788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866543) (lf 15101321435)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 14027366537) (lf 13134568226422340206628)) (node (node (lf 6789122479188201341064) (lf 3359031) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (lf 14966972619) (lf 61030211084331)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 17114718439))) (node (node (node (lf 1630343) (lf 210015244501054) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 17046741118) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 9371954918371161129118)) (node (node (lf 801725406134829203) (lf 3277079) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 12175328513094859710530) (lf 61029942616163)) (node (node (lf 102814874558611) (lf 3424579) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 139652607492186) (lf 103916265447573) (lf 103916265447573)) (lf 6107603027) (lf 129207851638955)) (node (node (lf 123705863954585) (lf 3342703) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221082) (lf 53332555817037) (lf 17248936169))) (node (node (node (lf 1417349) (lf 1148553160883421374) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 14630838362) (lf 101716705222823) (lf 101716705222823)) (lf 55531042021443) (lf 9445746397716005126304)) (node (node (lf 99516339658901) (lf 3522851) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 128654135607336) (lf 11879702699) (lf 11879702699)) (lf 6241755211) (lf 9076843046387410583718)) (node (node (lf 2214830101) (lf 3244369) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 136355146301546) (lf 1515577) (lf 1515577)) (lf 12544200348022960848916) (lf 13429788191944442740780)) (node (node (lf 87650737709102135901454371) (lf 3219847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107757) (lf 105181121531399715324264476) (lf 1153051262549885104)))) (node (node (node (node (lf 548899) (lf 141303956185273) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 4228309039) (lf 9298167940976811278492)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 12080783412) (lf 129204227498147) (lf 129204227498147)) (lf 1695943) (lf 15772442819)) (node (node (lf 2214797335) (lf 3211569) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 15435874358) (lf 1466419) (lf 1466419)) (lf 6376005711) (lf 1908965)) (node (node (lf 2214846487) (lf 3342687) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 189122443116568) (lf 61030076833871))) (node (node (node (lf 565253) (lf 141304224653501) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 15033475168) (lf 56627600613411) (lf 56627600613411)) (lf 139650796044446) (lf 15101321423)) (node (node (lf 5570207763) (lf 3260687) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 15704662122) (lf 4094042157) (lf 4094042157)) (lf 1044949476048404616) (lf 128108474425541)) (node (node (lf 828750302635278472) (lf 3522871) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 837768498751226002) (lf 125358553464916) (lf 837768498751226002) (lf 837768498751226002)) (lf 16040845519) (lf 61030076801067)) (node (node (lf 14966579355) (lf 3359083) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 12765570287405265141786) (lf 17114718383))) (node (node (node (lf 6198790635083801870468) (lf 141304358953151) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 10201653272) (lf 26940786663461) (lf 26940786663461)) (lf 5570617411) (lf 6510338081)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 128653061865496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 61029808136231)) (node (node (lf 120407194820755) (lf 3227973) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 136354475212896) (lf 846777897163571348) (lf 846777897163571348)) (lf 6107586579) (lf 1062978719843958954)) (node (node (lf 1008894837821472912) (lf 3424627) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1548349) (lf 68725718605909) (lf 17248919785))) (node (node (node (lf 1679533) (lf 17249067257) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 15301927012) (lf 128105521160357) (lf 128105521160357)) (lf 14295802051) (lf 6913040483)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 12080037940) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 6241361941) (lf 3277139) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136309) (lf 139654620758136) (lf 66524279136309) (lf 66524279136309)) (lf 14765695124) (lf 15906726061)) (node (node (lf 15235063971) (lf 3441021) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 123709890977949) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 136905708339384) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 53332690034767)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 12483436602) (lf 129205167055019) (lf 129205167055019)) (lf 15503777987) (lf 59930430972003)) (node (node (lf 84626873552489231146975240) (lf 3162419) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187603) (lf 17046683702) (lf 3557187603) (lf 3557187603)) (lf 7449731147) (lf 15638241449)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 52233044189259) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 140754468831420) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 15436128358) (lf 56628540203047) (lf 56628540203047)) (lf 4228358193) (lf 140202833862815)) (node (node (lf 5570256915) (lf 3522835) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 128108474179749)) (node (node (lf 32437539397651) (lf 3473723) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 138552693194836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1513254010252525584) (lf 13355938164155175485482)) (node (node (lf 8191210140627843104918) (lf 3539307) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 122610245001371) (lf 140203773485263))) (node (node (node (lf 368669) (lf 140204310388959) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 12080701492) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 141302345490653)) (node (node (lf 83417800140907063963435012) (lf 3490079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 13208364209916567142438)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 128658162139236) (lf 34638307680295) (lf 34638307680295)) (lf 5704933445) (lf 59930565189709)) (node (node (lf 2885984291) (lf 3375481) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 53332555767885) (lf 17248886993))) (node (node (node (lf 647185) (lf 141304224751841) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 15704580202) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377182403) (lf 7181492323)) (node (node (lf 30238247673875) (lf 3408169) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 1621361843598311464)) (node (node (lf 10537361557) (lf 3178841) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 14966907031) (lf 139104127639757)) (node (node (lf 15235113123) (lf 3359103) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 139103053766861) (lf 16510632114)))) (node (node (node (node (lf 1335443) (lf 68726792364093) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 1089590) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 69825498701855)) (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 14630920282) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277897) (lf 59930430971973)) (node (node (lf 101715094462601) (lf 3391797) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 14027448523) (lf 16712016041)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (lf 136351858360472) (lf 51133398212635) (lf 16040943847))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 16644087928) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3277077) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 58829174300739) (lf 1044961022799544484)) (node (node (lf 10404224882845128286226) (lf 3408193) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 126458467762266) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15101206733) (lf 130307900334251)) (node (node (lf 2214830105) (lf 3342701) (lf 2214830105) (lf 2214830105)) (lf 105015911211163) (lf 120960977551514) (lf 9372022478413690945710))) (node (node (node (lf 1286289) (lf 1153061708850118878) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 12483354682) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235375299) (lf 141302345474209)) (node (node (lf 117108257235091) (lf 3244321) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 119858042454056) (lf 7449468971) (lf 7449468971)) (lf 1053962173398212802) (lf 135805726941351)) (node (node (lf 2214830107) (lf 3342667) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241820741) (lf 68726792429645)) (node (node (lf 3422871587) (lf 3473785) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 68725987057693) (lf 1153052362330144944))) (node (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 16912539772) (lf 58827026554915) (lf 58827026554915)) (lf 125908377247941) (lf 7181459491)) (node (node (lf 87421443301523) (lf 3162411) (lf 87421443301523) (lf 87421443301523)) (node (lf 26941189365801) (lf 136351522422836) (lf 26941189365801) (lf 26941189365801)) (lf 14832771277) (lf 128108608659625)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (lf 3825639449) (lf 16510599318) (lf 15906676909)) (node (node (lf 55528088969251) (lf 3473791) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 123709890928797) (lf 17114783975))))) (node (node (node (node (node (lf 548871) (lf 206716307046456) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 1106053) (lf 55528894341157) (lf 55528894341157)) (lf 4228341815) (lf 9298167940976811344076)) (node (node (lf 1433735) (lf 3260675) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 11274616849) (lf 102816082665643) (lf 102816082665643)) (lf 1468229558850871302) (lf 15772475619)) (node (node (lf 1253401) (lf 3326251) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 14630469686) (lf 11879702697) (lf 11879702697)) (lf 8707854109071898132676) (lf 136904835915945)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825541145) (lf 6510256153) (lf 9298226494919463764140))) (node (node (node (lf 73733) (lf 1711436585126035516) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 14630469637) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 123710025195727)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 15435874321) (lf 4094009387) (lf 4094009387)) (lf 15637979273) (lf 13134550210374361710628)) (node (node (lf 720660063086346376) (lf 3408183) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (lf 16040714443) (lf 59930565173323)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 16040911055))) (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 1187847) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 1843297)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 123155503644696) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 57731273482279)) (node (node (lf 120407060603027) (lf 3490115) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (lf 5704933443) (lf 1071986469458690250)) (node (node (lf 123705863938201) (lf 3482023) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 68725987057755) (lf 16040927409))) (node (node (node (lf 1679493) (lf 141304359002361) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 15033171975) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 1153045214564843680)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 9076870068535266164902)) (node (node (lf 4093911069) (lf 3342673) (lf 4093911069) (lf 4093911069)) (node (lf 3825655861) (lf 138554169589866) (lf 3825655861) (lf 3825655861)) (lf 121510330671253) (lf 15906726117)) (node (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 8389107741) (lf 123709890978005) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754200477928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 10200743941) (lf 99517145063587) (lf 99517145063587)) (lf 4228309023) (lf 9298154428528259072156)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 442385) (lf 129205167038635) (lf 129205167038635)) (lf 15503843527) (lf 15772442787)) (node (node (lf 18143619751945) (lf 3244337) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 15704342582) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 15638241449)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 189124053729304) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 15301640197) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196232862) (lf 17114603743)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 127556637982856) (lf 130307497681093)) (node (node (lf 828750302635262088) (lf 3359035) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 12819095703) (lf 3391851) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 122610379350219) (lf 140203773485287))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 11274616839) (lf 31338833174565) (lf 31338833174565)) (lf 6644392003) (lf 6510321697)) (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 13208364209916567371846)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 138553498501216) (lf 828761849185206420) (lf 828761849185206420)) (lf 12470404363979179180050) (lf 1071985919098699946)) (node (node (lf 1008894837687255184) (lf 3506547) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094124085) (lf 51133398294557) (lf 15906709713))) (node (node (node (lf 918828892453732484) (lf 141304358969569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 15435874311) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369543875) (lf 7181475939)) (node (node (lf 7822122132367603810436) (lf 3162407) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 7315628109) (lf 57731273498665)) (node (node (lf 6241624093) (lf 3375445) (lf 6241624093) (lf 6241624093)) (node (lf 3825655849) (lf 139654889193596) (lf 3825655849) (lf 3825655849)) (lf 14295793812) (lf 139104127639781)) (node (node (lf 11476983971) (lf 3473789) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 121510733455565) (lf 2023651)))) (node (node (node (node (lf 1204359) (lf 1153058410315186360) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 12080021509) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 69825498701915)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 15503843527) (lf 57731139264549)) (node (node (lf 88520954929301) (lf 3195187) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (lf 6375989319) (lf 2040041)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (lf 101716906541208) (lf 52233044189211) (lf 69826438291503))) (node (node (node (lf 73735) (lf 140754468700348) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 15704342533) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4094042145) (lf 14967070927)) (node (node (lf 82814444134824463330082835) (lf 3178773) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 17046683665) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 50033081294923) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 139652204838996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448525) (lf 131407546245323)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 122060556427466) (lf 140203773485231))) (node (node (node (lf 630813) (lf 140204310388927) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 442375) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235326147) (lf 123710025212065)) (node (node (lf 83418980732527781374738436) (lf 3522847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 11274731560) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 13208364209366475784230)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 30239992635415) (lf 136354743648356) (lf 30239992635415) (lf 30239992635415)) (lf 5704933397) (lf 59930565189677)) (node (node (lf 3422855203) (lf 3408249) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 68725987057749) (lf 17248886961))) (node (node (node (lf 385055) (lf 17249050849) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 16643981319) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14295867589) (lf 6913024067)) (node (node (lf 30238650343447) (lf 3424553) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 14832738507) (lf 15638257893)) (node (node (lf 12684861595) (lf 3227993) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 16577519767) (lf 139104127639725)) (node (node (lf 8338730055520019054755) (lf 3383707) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 139103053766813) (lf 17114800375)))) (node (node (node (node (lf 1597587) (lf 208915598770268) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 12482723845) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 69825364451407)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 15033171985) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14027382921) (lf 59930430971941)) (node (node (lf 88520954912905) (lf 3424565) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 1925227)) (node (node (lf 86441664369572614550798358) (lf 3539301) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 52232909905995) (lf 17114718443))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 16912449541) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969377509408) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3293461) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 10200989720) (lf 15906218155) (lf 15906218155)) (lf 58829979639883) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 3440961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 128657491050586) (lf 103916265447603) (lf 103916265447603)) (lf 1712333) (lf 131407411962059)) (node (node (lf 6509830173) (lf 3211631) (lf 6509830173) (lf 6509830173)) (lf 102816351084699) (lf 122060489179290) (lf 16040960233))) (node (node (node (lf 1417361) (lf 1153061708850118846) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 14227767303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1017924579749298371) (lf 1153045214564942032)) (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 9076870068535266394310)) (node (node (lf 1946378261) (lf 3490125) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 136354877866086) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241820693) (lf 68726792429613)) (node (node (lf 6644097059) (lf 3506553) (lf 6644097059) (lf 6644097059)) (lf 4094074925) (lf 68725718556749) (lf 1071986469257216176))) (node (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 17046683655) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 15504023779)) (node (node (lf 10268893331) (lf 3195179) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 138550545711156) (lf 3288719401) (lf 3288719401)) (lf 15906513101) (lf 16712016103)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (lf 8120639541) (lf 16510402710) (lf 16980484301)) (node (node (lf 55528894275619) (lf 3506559) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913244) (lf 139103322218701) (lf 2089207))))) (node (node (node (node (node (lf 286739) (lf 141303956300009) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1187845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 8265136760400524181660)) (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 11275477032) (lf 129204361732267) (lf 129204361732267)) (lf 1630403) (lf 15504007363)) (node (node (lf 18143619768341) (lf 3522861) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 15033172022) (lf 11879686313) (lf 11879686313)) (lf 1695823) (lf 15638257833)) (node (node (lf 1302559) (lf 3211615) (lf 1302559) (lf 1302559)) (lf 8120639529) (lf 8120868889) (lf 1957999))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 105015844126878) (lf 140202833862875)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 15436226662) (lf 7315234859) (lf 7315234859)) (lf 127557309087940) (lf 13134568224772871192612)) (node (node (lf 828750302635278484) (lf 3424567) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550824099) (lf 119860995244116) (lf 12550824099) (lf 12550824099)) (lf 14966972615) (lf 59930565173291)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 16040911023))) (node (node (node (lf 9739988966106397196292) (lf 1720444884026638398) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 1187975) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5570601027) (lf 6510338141)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 5704933395) (lf 1071986469458690218)) (node (node (lf 725166411895472272) (lf 3359091) (lf 725166411895472272) (lf 725166411895472272)) (lf 846779546229620890) (lf 53332555816989) (lf 17248936145))) (node (node (node (lf 1417373) (lf 17249067261) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 15033491552) (lf 97318121808009) (lf 97318121808009)) (lf 11953868503918561476612) (lf 1153045214430625952)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 9076870067985174806694)) (node (node (lf 6241394717) (lf 3162451) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 139653681234026) (lf 31339772813353) (lf 31339772813353)) (lf 14765695172) (lf 16980484331)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 123709890977997) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 1153058410315186360) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 10201636888) (lf 125905424130211) (lf 125905424130211)) (lf 8523341879) (lf 9298167940976408625308)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 1187894) (lf 102816082649251) (lf 102816082649251)) (lf 1892551) (lf 8634112179769926238370)) (node (node (lf 2214797333) (lf 3260721) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 16643981366) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 16712016101)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 189124053827608) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 139104127525053) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 15301910628) (lf 56628540153895) (lf 56628540153895)) (lf 139650795946142) (lf 15101321375)) (node (node (lf 5570224147) (lf 3326223) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 127557309087880) (lf 125909316706469)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 128657088397396) (lf 33538661834789) (lf 33538661834789)) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 14966579351) (lf 3441003) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 122610379350171) (lf 131407411994831))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 11275395112) (lf 57727649128487) (lf 57727649128487)) (lf 97322144410151951708749891) (lf 12986944728738600452128)) (node (node (lf 46732801155093) (lf 3522845) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 138548666662936) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 13208364209916567371814)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 139653010145376) (lf 846776247694688404) (lf 846776247694688404)) (lf 1744981) (lf 1941613)) (node (node (lf 1335331) (lf 3539315) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 68725718605901) (lf 17248919761))) (node (node (node (lf 253969) (lf 17249067233) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 15436144742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747289283) (lf 6778806339)) (node (node (lf 7822230220957683957892) (lf 3227943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 100344827939109294114947140) (lf 66527500754985)) (node (node (lf 85837127663781805736280084) (lf 3391829) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3825655833) (lf 120960574849172) (lf 130307900350669)) (node (node (lf 12013854883) (lf 3506557) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 139103053766869) (lf 2023603)))) (node (node (node (node (lf 1335431) (lf 140754200363192) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 12080685108) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 53332690034719)) (node (node (lf 401425) (lf 3211529) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027382981) (lf 59930162520101)) (node (node (lf 101715094462613) (lf 3227955) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405347) (lf 119859250413626) (lf 3691405347) (lf 3691405347)) (lf 7449731143) (lf 16712016041)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (lf 136351858458792) (lf 51133398278219) (lf 13503516619794991923246))) (node (node (node (lf 188423) (lf 139104060407996) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 15704563818) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441185969646010416) (lf 17114587355)) (node (node (lf 10134659219) (lf 3195157) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 17046839422) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 123159932829786) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1712335) (lf 131407546245291)) (node (node (lf 2214846489) (lf 3195245) (lf 2214846489) (lf 2214846489)) (lf 105015911276715) (lf 122060556427418) (lf 140203773452495))) (node (node (node (lf 630829) (lf 140204310257855) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 1105974) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 141302345490641)) (node (node (lf 86321931657363) (lf 3178785) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 135805324288167)) (node (node (lf 981886983818403986) (lf 3244363) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93694038668630720082395158) (lf 138553766936676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 51132995624981) (lf 68726792478797)) (node (node (lf 6644080675) (lf 3424633) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 53332555767837) (lf 15638077617))) (node (node (node (lf 647199) (lf 17249018081) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 15369609413) (lf 6913024035)) (node (node (lf 10256524826167014998022) (lf 3457321) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 126455917625396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480331) (lf 136904835916005)) (node (node (lf 14832345243) (lf 3277145) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 16510599366) (lf 16980484325)) (node (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 123709890928845) (lf 16712130791)))) (node (node (node (node (lf 1597603) (lf 208915598770236) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 12483338298) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 69825364451359)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 15637995657) (lf 59930162274341)) (node (node (lf 101715631349909) (lf 3473717) (lf 101715631349909) (lf 101715631349909)) (node (lf 92484965266054652776169490) (lf 128655343566906) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040730831) (lf 61030211084387)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 52232909905947) (lf 16040943823))) (node (node (node (lf 1237127) (lf 210015244632158) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 16912523388) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 17114587343)) (node (node (lf 12013723795) (lf 3211543) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740197) (lf 136354072559706) (lf 101716973740197) (lf 101716973740197)) (lf 15101206733) (lf 131407411962027)) (node (node (lf 6509830169) (lf 3285391) (lf 6509830169) (lf 6509830169)) (lf 7010609527555859234970) (lf 1810525) (lf 17248936173))) (node (node (node (lf 1679505) (lf 1153061708849987774) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 14228185172) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 1013431976714698912)) (node (node (lf 117108525670547) (lf 3359011) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 5436448843) (lf 9076870068535266394278)) (node (node (lf 4093878299) (lf 3178833) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 138553901154406) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5704818709) (lf 13429720636300764741676)) (node (node (lf 3422904355) (lf 3539321) (lf 3422904355) (lf 3422904355)) (lf 4094074909) (lf 68725718556701) (lf 1153052362329948336))) (node (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 17046757502) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 15772459235)) (node (node (lf 10671562903) (lf 3244331) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 139650057355316) (lf 3288703017) (lf 3288703017)) (lf 14832738501) (lf 1908967)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 135254830006422) (lf 16980484269)) (node (node (lf 29140078370853) (lf 3539327) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429847708) (lf 139103322218653) (lf 2023655))))))
set_option maxRecDepth 524288 in
private def p2455912 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24626b2c3cb106d358e1c7880e9ac32f2c3514d5f8bd220d26aec4d70b69356e26b85bc984f1ff46134d5993fe24fe21c8893912624fa6abc7890d99355618a835a96fb2df44cc4d538f121b3a6a8c7870d9d353e2df856e9a9b0d646a5c24b086d3526202835a9a8f21d441c4d458b7e350e22f856e9a831d3c41b4d3f8ea2207a69ec22f0da134ee1918325004134e6336875308ca1a8269bc3631a6b103c1af487f93c621fa482c1bf087d226e44d807a91172414260888b12b534ce050809f00be01743d18c0d0f0a1f72698c2af055210fa697c30d06b534b6399872f09ca1302695c78919d934a60dc840d0879349e1c782749a4b032c19a4d23879a10e2690c37d1a3f0c3c1e683329a3b0c3c5494c0d8142027c4338c0c90fb226402c487b90fa21ea68dc3e11041346606783349a2f01ec3cb88ad1312270268ac27904fe16942d18135027212fc25b8b9292a727844a943fd88a613cc23e43fb87fa019c1fd4d13906a20cc3018ca29a2319ac3368b5d0f362d8a687c82113ca22544f98b869a1b02fc08144fd89fa13e435b4d0b8f4e08fc36f4d0997ae135267ac49519e9341e281806d0bfe1e12682c01f09261b7437187a70481340e27f847c9a031e9c3f04cff80ba017c05087850fc533f633e86ba974f17d45d349ab904a279444a89ab138e1cb42ce87ea99f7123436e4cc38dfe1b7a490c92119862012644c17d0a06322267cc5410cb933de11c827099eb1e9436e4cf388f215c2678ca350ea228b2677c2c500d933b6207884099d719a411386de99d30e444084ce78722203a672c3631021338e66f881c99c30d8c4094cdf9856279266ec6b71052159a66dc3e118493366207884297532ea441f4cd599aa28c266bc64b087933566118a2c99a71fb4668c21b0e1a1ae2667c77f199b0fd44194ccb8cfe1fca664c5ef106d331e10d870d0a1b19fc3b286b88a17142c2864cc5891e12ba661c89313bd22be03d888b115d33061eb83a4997f1fc43a34cbd829e16f265dc7f9102132e63c9883e996f0c3419b4cb58c22210a659c3ef106d32c60a783c8995f1de403648f9912623e2656c7650fb932463fc8c9091eb276447a4cab98562652654c7f91901329e6508820984700ac0148c22994b11e435b4ca38efa3222650cb7d1239327e33586d091e7322c4794c9d8c7e326e3db885a9933123c36e4c97907e2636615898c992b0bc40474ba9975227ca649c7091019324637e880c991f246c49d450d8a1a20fa48dc9e912353236311857a991727a44cb4c898efe01b2462c9931189321e3fc857a990b1ff46404c8398de2012640c715101931fe247857e98fb1e2436a4c7b8bee31e623a856698ef248c4fa893898eb223c4eb4c73908231c63638804918f27844634c6f93ae276449e4c6d836210ba635c8430a322102453c07b027a229c464c9e3119131a6616884298cf22544f9884298cb0fbc1e14c6388f601b247bc3d11041224644888f698c31fac48c89f5138d317e31a8c5d89a216f262dc46f0acd31663c1806c98831ff46204c578f46217262ac82118a72754628c9e913cd313e6158918989b21ac4064c4b971a2462624c7171861311e30a8842988b18442bd4c438a821992620c62d0af5308661088f6987f18e42c04c3d879a0e8a61dc4d30b7930e62f285b6986f224c4904c358ff2301a619c9d513d2246c19b496f93d225ba618c38f102530be4cd891e985b274c615c9f513e530a65fc89d2984f18dc2c04c258b8a2082611c66b0d4930864e289da91df27444774c1f874624b644a892c983b0c3c60dc029004e0cda60cc47f0af9305e23c84b0982b1db44194c138c5e1992608c48f0dc5253e4e8894e981f19cc3f54c0d8f461f825e4cbc91235302e2a18a2098131bf4603c877101930163ff8c03891e15f2600c8cd120326fc4804bff861e0f5c1994bfd861a0d9c117833717f71b4448c8bf993ea267a5fbc4ff00d92fd633586a297af13d45eb4bf3861a27cc4fc8895111e246449c8927066a10e4083835a928f254c4f0894697e31aec35c85010ef601b25f0c52917c12fbe3dc8529011d2fb614a874c97d71e6c3a64be98fee1fca5f3c66d0ea21cb25f2c66d0ea22e143968be393ca27d44d54be185ea023a5efc7f510d6216a5eec68900412f6e336873297b3219c4304bd789ee20c25eac3b30b6d2f4e14283c497a3219c42f4bcf90ce2f363d4885a9797265c5e4c9e913a92f1e56280cf15e52f164948bc3938a26925e0c23104662e065c0800c977f0ccc0fb86bc977b1ff4212864110c52eee06283369773060c1e14bb7878606c42db4bb5829e16da4cdc89113352ece11783589763140c3a24baf8ece1d125d6c6850fe52eae3f68744975322544b64ba78be601b25d2c3f30ee52e8e193832900412e863a3874d059213dc0364b9f90ce20ca5cec767106d2e6e3ce87469733219c418489b914e220602c8881113521ee43d800c972f1a2c269874a972b1a2c34680209727003402c887b13c222625c8c359171f274c5c6c9f512451dce3ba877300d92e2e2688b898c7616d25c3c41910812e161f0881e9707123c2bb4b8180f621fc4f188a696ff229c03d4b7d911e27aa5bdc45508a61d125bcc47f0da12dde070856c96eb039c2b64b73870e2b525b8c37106fa2baa5b7c02f017205cc0a8807d00d9) (ReplayFast.packedGroup 6 0xccc6b3899e9b47268c6d18a8e9b2322642fc8a9f1536185441d8e1f1bde2a8c7108c91154e19ac41f89f913b2268c6c88e03151d3646050809f00fe02046d98d910fc5380e37487171c053886050809f0f0e1f7c6d88767154e1e245554e1f90e2226270ecd97107d226644a80a1013a016c02f860b0cca226470dc8771ae22aba44cc8950142027402d805f0c16199443b8aaf11321ba40508def1546026c70cc6eb198a2a9a70bc0a1013e1d3c3a887dd0f362aaa44cc8950142027402d805f0c161994704889500b6017c3058def15462acc2df80a1013a199454d8a450122281c40289d513ae27a44ec886f13ce27e455b8d1b103a208447b8a8b0eba1d6c3a883e51526016455583211132278470288a51082210c28c861f00f61e545538bad8ffe2eb2709cc53100937be6f7805b00be384c3064e158dd2305a6c7c40f13aa275c4f489d913ce27e440e8d2b10821d3c6c74e138e16305a708c7ff170534de04f809b04361ae413a826f0e9e089c40e8a8f13d6366469b4e0f90ee1992706c3211995382e3878c169c1321dc5574def9bde1c2c6d94e07985a2012702c40f151d380e6bd86ce9c031ff42bb4dff864a1fca6f7c8950142027402d805f0eee37bc33f8dfb0c0e37f63858ca49bf721d43324df98eee028404f88710e121f8a6f7c7770142027c02d805f1bde19f437a86b70fc621d423c86069bef2a1c1c68a8a9bdf1ddc050809f00fe02043dd88671bdd37d620488409be71ff442d4df1879a0c3c19a4def8e161f8a6f4c66d0d4522a6454807a9af31bd435b4d778eee2e7a4c8c0a1013e1ba46bc488f9b360d6a446c9931321213e02f805b109e21bc305484f90de2acc6ea8a8f109622542df8a4700be016c505860f109e1fcc1858ba306420ee454585bd07c20d94229882113d6223c48e8335018a15b2427c05b00be183c6ea8a8f109e212c44a80a101362f7c5578371111a20143748577091e12c455384791aed223655987f10b7e291c50589d5111a279c6f48aab103a20843a883cb154637bc3418681078e053c0104de993aa22344f387f1156622542df8a4714162e540a785bd0e86378c1e34de7803a053c6ad4dd590d637a444a805f00b62abc433886f1566183c6ea879d1bcd375644a85bf1bde0f0418587ef0642218c5478a8b06e2346c1f089eb1baa223c062891d066937be03f805d053207cc0f88ded8ffa1fca5f1cbe30e5d37a6416805d00b61004437886b151e016c02f882d0c1e2a7c55983cb155e37a40738dc69bd71ff42bd4de986e222542df8dd51bcf1ff44314dd58f462a9c41089e7111a275440286eb1baa15b26e8c09d01360e446e84de58e9e1ae26f1c3cb1041376e1eb882090a7214c3a24c178142026c60b4dcd8e2e20326e0caab0f3a1f7a6bfc7a30f3a2a9c3398aaa932f1bfc3858aa70cd62a8a44acddb1b9a225465d8aae912b376c54789971b822acc55b8d7f0c2216fc6e988949b9b376c4cb8dc115662adc30885bf06c632a455788958142027c6e686e9100a274c4ea8895111a27cc4f3883f103a1e1c3a787de9b9b028404f8dcc9bc319ac69e4ddf9042080c6eec9f1186e0cca6edc9971b8218442df808100fa194c32185af15662a3c55b807f00fa10bc66c89f3112a279441083cb07c20f445458a931bb30c841e14dd78142026c37486f10962375623c8aa29ba7027404d836306d60ddc5458a831ba3039c0964dcf99be20826e6c7e30fc21d3c3c38dcb903a372666f883e9b8f16245414dc58e2a204a6e1cc51131d37066bf808100fa17bc2fc8642983303c460c4dbf861a0cca6b5c47f1ad536f60628dae933f248c4cf83590d9e100c3c3885c9b6f03841a74d7186e22a3a4cbc05b00be18b431b860b0142027c4338d71132e1f8c3ef87870f462a9c5558db70ce61ba438c8a87070e20144e98895133e1b3c1178a8e990b039c54149979afe18b46428aaf153e028404e809b132e1624541812b025a15cc2b284a8932f0d8c02d805f0c5a18dc30587771546321455788671ae22aac3368d7f0142026c4cb8db3181a1e1c55386eb100a274c44a899f0d9a11fc257499786c62abc3a786e9100a275444689970d42117c2b687191b770e5c073839a990b016c02f862d0c6e182c4338c849b5f117c2b64d8384062fd26bfc05f00b635fc31686370c0d35fe6bf8a971b0636bc54f4db984061a9239fc73f079136de38a8aae9b6b160c5574db38142027c3f088290fb936c6050809f10e21bf43f04daf8b062abc6d6c871195136ae3fc880c9b531d3c3504da7891e1c0c2574da5819e0cda6d1c6e90e1e1c6c5518a870cd6368611786ce9b07194c6c18d9f99522aba6cec3591b3727e46ccc9d9124d365e4fc8d9593b2268a6c9c7eb138e225448c8995066e157c3524d918ece1eea6c7c7871b1b1d145554d8b912a27cc6c4ccd9151d361e34287449b07188c54d8a970b7e2adc2a18a8f06e218446c18d85912a27cc66c4d839b02274c4b680a1013a026c40286e9095e12c42b9845f024a03142b14d818b0e2a0a6bfc05f00b6183c311860c9afb006c00e868e9af708bc5434bdd948e282c3438bdc9af31f843f187a30eee2a9c6bbc6eb154535d6101833a9ae701fc03e83ef084d35c6050809f0f3a1d9c3ef4d6f8f0e1f726b6c1eb0fe535ae3c386cc9ad317bc2da4d6793ea)) (q (ReplayFast.packedGroup 6 0x17145934e9d8cd62caa43fc87f001932fe65f83c0929727444a54e9b85a60b441ac4e9985260f0274bc0c5066925264f189489d2b02e40b980ee9d27079c1124e9183de07b41e04e8f8b8a2072746c0490961279e4f489e7103d3a2e15c83c09d131e1c4314e878ffe1c1c4094e85846219dc3674e838a76197a740c789107d39fe14a83c09cfb121c2be48158ff2205273dc321078139e63fc8e778e36204a73ac3cb03ee0cca739c7f9102539c623686b69cdf121c2bb4e6d8c6e218a40ac71b102939ae23b86b69cd30f241e08175174132be3bd8cae9ccf1a8c354866f08cd268e4ec89a30d9d399618a84190749398e2f788351cc316dc2da82c902ea2f5c0364e5f835a10ae0d8857a885310ac04484289cbb2f241994e5b8c061804036426b8bfa17fc036426984d609a42584e5980d201ac1fc4e578dd6201461486d09cab0f4458f4e5380661aea728c86b1951393e1b68e4d862a10141ac4e4b86161fca724c7171ac5391e4e487ea9c8b083c35c4e4390d6324264ac041192939063d5842310b938f618287ab0fc1344e6898e39805e00cc2b64e33835a15ea717c7090d7d387e187830d160136e61018db91b05383e0d685809bab19ac3368b5a914b27844524db9985e0cca6d1c45309ad367e017817f194534ee01780330add34de1878332989b1fd46264cad8ea220725d1ca0b148e34ea5cac0a1013e1e6c656497193b225c24ccc9d91331248e2c28a82909f248c557884f10e2248c6cf484f951e2acc4918aaf0ff222542df857b01e236e4545884f172a2a4c2028c72972b16fc44c8923155e2a3c44a87f90af603c42bb8a0b148e2e8c22b85bd0772375455b89f3881e31ca427c5bf1132248c5578ab3112a1fe42bd8d371b7215dc050809f00fe01f402e805b1416291c040805f1c1e03f43f989f317ba2e540a88aa71556382c55187850ea220744f589d9109e1eec38a87dc909f248c55787f9112a213c4068df30f0e368a4f9c9f30fe5383e3fc857b013e026c03f807d00ba282c523808100be040c05b856d0ff215ec00d85770fe638fc33f8685044a091c24c826f1ba30e544094db9913234dc2f28a9f12462abc44a87f90af601fc03e8a470102017c6e88a830206343405e8db9156e1fcc71f85bd0e7a38ca6dcc7f90af602f4547808100be383c20184191b722a4a707c7f90af602f40788ab3151e20ec03f807d0102017c21781bf06de36e454983d1062a37be21c8c7706b536e66f383c90fe6363e3a185bc9a6f22544918aaf0142027402d805f1c1e183a639c30d1a360d9471c49f3972a11646ad49d78e12204a4d2c66b0dda36e2491ce1f124524ae03f805d1416291c7174923934a2adc55988950142027402d805f0b7e2a3c4918c7312562a9c4eb88051c7627ca4ebc0a1013e27544eb89e913b2279c4fc881d0e9e1f7c3c38cec98e7248c54788950142027402d805f1ba627ce332860e924722547088922925722547084923951e0dc44d28ab7081e248a493c6730f123682491c92301e22a9c54789a5156e2acc050809f00fe01f4493842f125627ac4f289d913ea275c4f98805108234ac37486eb0f0e2aac6568aa292571fbc3f688990b7e207441088f71a361d3c1e58a9315160f0c2d88d8f100a1bac3778aa319a62a1a493c8950af5248e5538a8f134a2adc559889500fe01f42df8c73085e0dc42bd8927151e0dc471e8a930142027c40e88211a361d3c1e58a8b1bde34dc1af8923125627d44a089d313fe201442086e91add34de553809f0136089c1178a87071a1c641394c73951e269455b8ab31002226403f807d0b7e10bc43c83710bca2a5c2c38a831c7a2a4c69b83cb1042249e4f589e513b227d449389d713e631cc1af4e3d91ee0c5471cc9eb1b320d6a69bc3710fde1fb44d28ab71132028404e809b00b6282c2df83c30b62053c6c788050dd21bac37784af15462a1c2ba8d3701de049270fce1f113138d64a0892a934b22644d28e1f8bd217bc54f8d7f8b062a5a4d2c9a5112a028404e886f0cc926963fe889500b6017c3078e351c72276c4e289a51c7a1e1c3d18d7f1c3e2a9a71fc01d017a356a71ec8951566016c02f860f1c6a38e44ea89e913ce16fc6f988f7109e2a4a71ace3b1c6a2a9a71dc6eb1c2a2a8a71cc8051c6f374c5474e358ffa225403f807d0f4638ce4318df3109e109a718c743079138be0f98b950531375644a8dd510bd38b603e805b1c5303040a84e219416291c69d87f29bdf01f452381031a1a02f41e14899912a028404e805b00be22643038dfb0c1936462b28124913322547088898933f219c3d187fb10b522664cf8aaf154e37bc55186eb113217e454f8a9b1c5238843fe8a8f156e374c6c84e2b985a20fa714c99f155e37bc55186eb113217e454f8a9b10ce2adc30a8e051ae2389670388429c43267c5578aa71bde2a8c33586eb113217e454f8a9b112a388455b885b0f0e3892713c32b0fe538964cf8aaf1bde2a8c33586eb112a388c4ed89c5134a387a711cd711009388630a8db3107e27e44ec89a31c3f1b34701c47f0aed36ce050809f0f0e1e243ef87671555364630a88051ae7275c4ec89f919b1359e38c8396933f22646f78aa3112a387c6c88ab70fea217c408880d10b60d8c37487a31afe1c5c3de8aa7150e20cc1e58d731516080c547830d045e) (ReplayFast.packedGroup 6 0x3cde3fa885e9e6b23044544f339dd63cc64a089f6989f10245028c4f10853cbe4648b7e9e5b3cb41ba838115d53cb6569836b15a928161e68a049e570c541ac4f29850e1d22793cb4b0b8a2cfa792c51d0a4e12ba791cf0508b215f2790c40507a210da734c2951cd13c7e78f8ad507162af278fc37706ea2ae278ecb0d0ea22c2278dc1ab02a53c665a785c516853c5e040807d0c853c565ac86f115d13c4e17782f303e908fe11f86e69e232c3c5908eeb16d53c3e14a8eb50e8d3c3675a87449e1702342918f098e9a278c14b4f078dfe1b72782c043007e15f2781c1bf0c9d354e3398d529e033bbc77fc40910853be677c8efd96ce1d445ac4efb8356054277ccb671dda2d6277bcdd51deb1d443504ef396ce2d64778c3d11a7d3bbe66c8b009ddb19b43504e538062394a775c41910853ba658e8b0b062a10641d14de196b22ba45b08de116253b9e018802f06993b963468ee386461fca770c7c30f961d1276fc68b0fe53b7623a84a89db711ac2544e938d0e1b7272bc34b06a20c8c1104e47862a19b411481fb04fe0d740f189289b7336e456a836f157136e61c2836d1579360e2b5856701d2368c682c1510b750cae0078011065529fe5a28589158d29ee5a285c5167129de5848a5315d529ce537860b0acd29be2b681810acd293e44a85ed149d29ae15b874694cf25742e289b69497006c1928a4a94c701a40a84a5f806200bc1a84a5b8086010437349d983ce276252bc67f0e8e1ae40f889d894a7080c5ff4a4f8b5a17c44f1806c94970384523c34d06960b141104a3f8e06204a502c30f06f227d6101833293d310141b6843693c71d1415e874c93c306fc1c2843e93b30ae410f49d1862a10141b6822f06b231dc21b49cf84022fd24e6c6ed1b71272e3438d048043288c01049c5943627124dfca3f137d26de51589b6932728ec4c94989948626224c0ca37130125f650b897c92f7283c4bd4975946625d24b5ca2f12d525a6509896892cf287c4b3495d944e2572047ca0b011d24de5058936807b00b401e49c780623a4a025c02d0095009604980350049023e502808e803300640474017802e023a00ac015011d008652f8020938b295c01049bf94f600824dbca670041264e53b8020931329fc010498194e600824beca53004125ee525802092eb29bc010496b94d600824b4ca4f0041259e52d802092bb298c0104937948e0082042c0850041020e04180208087010c01040418082008201ec03d0041021e0438020807f00fc0104059926e0162006c937001901ee4c4807a910f262444349599312256245ec9891179227e4df889e911326fc4444885937e2212487c9bf121d23564e888d4919f2744467488393a2220a4aac9d112e923a64e888e89183274446048b993a222e218fc9e3063d25164f189b69287278c4aa48fd93c623f2473c9e311cd22de4f188b691bf278446f48d193c2234247dc9e111f523b64f088ec91c72764471444f93b2113a4a0c9e91c8d24d64f4897c925f27a449748e193ea2382458c9f5116122ae4fa88aa922f27d44bd42b592820ad2459c941116506764a0819c82df25040b740b5928202d248ac941126913be4c984ee91a7264c46948ad932622b2451c9931145244e4c9898083c727140f147eb939e1faa483c9cd0fd5238e4e587ea91c3271c3f5454d92d6153246fc9670a9923564b4854c89df2574277444f9286113a469c945089d0c7e48a831e91a3244c18f48cf922e0c7a15ac9070569078e47081e29167238c0f148b191be078a0cec8d5033922b6469819c915723440ce416f919e05ba05ac8b30169228e45880b480f722b403d489f915601ea02cc8a300b1227644e80589113227c02c400d91120032443c88700192216442800c9107220c0064bed8d1a2fb25f9c36917e5341600c8d04978300e45e04c89813a3222685c66b1cad33fe04f8cfe98fb19cc63e4c578ff6315a632c32118c92fbe3768d829323219c4c84beb8d12342a299c04317dd03de01b80f6890b1a145f54301812e0c020e0c0950381035601380d4840f00a410342098052082207cc03701f108de01c8236846b00e411a44838076120a233c03b0909011e0158466804b00940234099813214ca069c02701a53b663878e729d270ae47494e5f8ff2397a5cac6f51729340e0198d029a1b00fc68640eb805e03aa076c02f01d903be01780ee8613027c18441c7813a071a0e5c09d0395012e01e804a839b02740e64be180862f82081c03f0205091602082448483010412041c9813a0722121c0410485091e020824688fb00cc23e422580620892110c0310441088e0188222843f00c410f4e95805e3a526d1c4f31b450ff601983fc9daf1c444094ed5837e0dec21c4ed38306183c768c06b08013b3e26885b4981f18d42da49c993d227246074ecd8ece20ca765c7db0a3e1f8a764c049095d26c64e289b09d8f06842c04ec58ffe31fa761c049025933d63ff8cf499331ffc64c4ec1866624764ec891c9d7f1ffc3f949ad93d226b275ec48f094d3aee14282f69d7311dc35f4eb783560f0a644c833191220d275ac7690ed601b2759c28d07812296452807a9d630af414c4eaf8ffa18b442f4ead8bb63aae1f488209d530b8416f83589d4f1084752c61b10853a8e06583e906693a860b58334914301644c488a09d3f))) (q (q (ReplayFast.packedGroup 6 0x1ba409b82b51ece2d22513cadd061e289a7e2c41b0f222102513c5bf070215745134fc38702150c18786f1100a27544a086690cd619b45a38b490ffe123c37f8fc18f361b727a1c8df05f62ca459b85431e863efe7b78b449f7b24544ff4f4395ba0c3c502891911c219ac7a14a27866a0f2c3bb883885f7237c17d8b351686289c2c18b6a944f2cd42a18ae9144e3eee7b78b589f3716145684a278ff20c3c4068a05123223843358f9485f7237c51382fb1f3618547dcc583164d174e2eb85d311013ede1c08f73861e3dca7cdc5831f35156619b87e50ab21a927cdca2707022ccc7cd8fb5900a1ba437886ef16562cb47d9c7ff0cfa3ec62478c990eee1e9c37186b91f43079412042fb85f62d045b487f90c2a313c6498b5685f70bec77f8615167e3e847d74fab8b0a2b0a7d0c7f90c2a18441878fa08e4b312c50242fb93ee24d44fc830f073a3eac5988a3914ea2ab459f85430b82185447185a50b4619a409a8139026e12cc6278b55056a2d8c7b2876d106620c43a5818305760bbc303829709fe079c35e42b5889a27dc49a89ff1a2a19ec25b84bd0e4a21fc43d887d16fe0f4c0ff82fb05693eae7d586151f5e27e448e8a049f5f3dbc59c4fad8a8a151c43d4fab989e1fe44ff889313f2366448e830f08120f341bc84371a6e092c1ac880d0e122c22513cad9144e3cf62c18ae4944f2b6c56c85c10a861fe430a8a4d14220c3c20483cd108627e44fb89ff1b32238c497893511260e941d185a31daa04e409b81e1089a21fc45f881101ee0d8c1ad8ad491bf289c46f8b4d15ba2cdc5a28af31e7a3dac5a54f3d861e2b745a787f9102236ac79e8b49081228141e68c4f123224b461583a5074621042cf82770f0e1d9c47086690e8d3cf63748363061e2b74101866d1f2627dc79e4f818c2203c46434f3d969e102442087891e79237e5138f8111be2bd4578861515a632a457d86f11f453ea62a588829f4710241c38e2491bf3e04513830f11be3e8c1c08f6b1672185420483cd108627e44ff891d18ea224c1998f7f9efe20127b5c3810de23daa7d3c76100b226ea7d1cfa316722d5430a87f91dfe20444fc89ff06c624746cc889308120f3421b8d3716123e961258f2a9f47313c18786110c2a2cfc3fc8fa19022321c1b180f10812281448c8b8d06b62c1246fc8df061e3e04513854f15be2b6c571861508120f3442189f913ee27fc48e8d9918ea24bc44983a507463b5409a81391f422b9479688050dd61ba457086851ef13e861e6830f0ff220441b184371a6e0cd456a82a91d3607f406a8f258506240445d48df9f02289c46f8adf150e2b6c7d086e91b562b943758ae11c2230147bc81af0d0e1a243218f2512d13e8630a8fa115ca1fe44088fa319222b827d1c3630ff219b41878789107e27e46cc8d950d9a11fc2be80f11ea22b527d0c6151e5a2b544028c2d1dd53e7641f89f918ea3e0a46fcf81144e0c3c46f8f9d0c22185459c8b3f0cda080c3fc8dab0aee2044374847f06c63e4c4d08d5719222cea7cec8df189e3e727cfcaa514da226a7cecca916a9237e187854f07023e7430a8b39144a2a6433682030de220144ea8c8b1236250435186a506660cdc05587530eaa111c1ea88df10f93e767ce86e90de21bbc6eb8b511c2230147bc81af0d0e1a24321896b1e4b3c9407e804a9f3b0e044028f9b93a630ac77f4f9984063e4a7c0ca2715fe3e046548b6a9f2f27a45894f958dfa2d827c9cc8b12361a946de83369f032d645748f1507023dae40289d512362812513cf6f1f0218445138b4f14ca2d345148a9d14562a7c56e8b3716962bcc7b583810c3a187c5a48e111f262d1a54dcf8b0d71289e7c086111ede3e5430a8a2715b62a6c5788b41167e0e047b58b3d1c222cec3778789100a274c6158b8716093e567c086111ede290c5b58a4114fa2ad455b8ae916da2d0c57f8f6b0702184c30b8b671c222d847c9c6ef100a27540f189da9f2319e47c7c5491281078e5e1830f0ce625042a585491f0a1b3c3c688a9110609fc0fc81e29f0b08b41158b809f033dbc7c08b6b15d22bfc1c0830f1f0a2d84377880513aa246c23c856d018a3e361e683349f1707dc6904f898f1238ae71588049f033dbc7c08afd15ce2da41c08f8516be1bbc40289d3185620fc3c48b651f0f19fc3b28dfc9f0b19f437a8f789f073cb44024f818e1638e423c8c170ace396c3c186bf058a20ca7bac3cd16ba2b847ba837d1a423dfe12984369efb19f47bc4f7b83ee1afa7bcce11180a326429581af0c853dde35d86b7058e087a7bacb5d15c20e044024f7387a63dc60ff83329edf1fe46494f6b8eda3dac72d88309edb152c2a4813717013dae3c1867f10660b1415d86bd0e8e1d2c23985251a113d9633f876d0e8a20c44198bd71ec93da6498897f1a2a0e8a7b3c67f0eda20c441986b709fe3d960c186069ec7224c4ff4f6185fa226a7afc7090d713d7637b87f710193d6e20c8bb29eb327e44fb89ff123a24bc4498f57866a0e9476a843902b6029c0c48f55827a03547a9c8b911953d4620c835a9e9f19cc3c4894113ee20fa7a6c67d0d6d3d2e33e8ca49e931a8c5bf875311013d1e20e841b11353d1606a88851175203e37e880e9e8732445a34f4182722e4a79fc8b911393cf637e8b469e772a6c00c8015002e257279cc30f1281) (ReplayFast.packedGroup 6 0x3ff47308833174e0b0438587da97532ea45a543d39cc60f4c7e68b6ca02b161456750138a8a151c43f50118cfe1ae2807c1ed052d3f36573837915ce0c3c2c18b6908123e545028fcc9f2b246c3fc8b11188b24944fb835b108603c462243d39cc6078c1e98ae906f23e527fcc3cd1ff13e568068ae90b062dac18787f91ede20345ac8b13140a24645c68359045e3e52806c40516253fee47089950d450f4e1e98ffb201a3cb4572500d86f23fea801c093012e0972800c2d505be095a7fed0031ff93fee2c883d31e7a3fec30d86190812347c4209001061e0f347fc85831fff0c3c53a8aad1ffe24645c6892d06b6401e79a80ad07493ffe1878fe7066a03247ff4d4d93a6277c5c688931a993ffe53a8aad1e6a3ffc4924f3586b63aa479a80f6a003160c5874fff925e0e947e583a29ff7164468f8efe9feb0f2c41a4d1f93f224747b98fe7061e306c4ff889313ee24bc20483cd1fde10dc1d283a31a6e0cd417e81d30192160c09e8a751196233444189011fda0a0a1e9c3d306f2347a6fccdf91545347e1e990011fea0c3c1ce90031ff6184441e90071a3e24c47ff883507960e94805c12f0b6d402632584389fff3ff43a7830f0bea0f344e68fff1945401e1ce8787106620c42fa83f905821c543ed4ffb87a63fd468f89f91dfd3fd67fd8203073a3bfc30890031ffa3fd2801c05b00ba213c1fc88349ffb3ff473085f519453fd61ce8833106239642fa83f910660b0441885f5109e0f2c41e861104061e1c1ce9003123624ec76a8ff4a00720cc16088310bea213c1e582030f0e0c3c1ce8335019e3fd68018ff4a00b04f46008282a0071c243ed4ff580c63fd45634ffb9ff610748014ffb8b223fea800d0011bea27e468fc91d1a3d40066fa83d32002186430d840913f224747f382030b2240144ff8893079a10e404a8f2f0eee29a2802c9f9123a3f9c4fb892f03fe07e4101830f0b220e7441988310796213c2fa8335074a0e8c1fc80c9027a018c46688c9120227fc44989f91b2a07dc21c8437012a0bf4125825316fe0a0c6a98a6914da19f437b8bf0a00320fc4ff8893200210747f7500393fe224c7f750018b220f4c41f8ffb93f227dc49789ff11263fea7ffcc9114653ff63bb8a2e9ff724747f3830f1836366420483cd086e34dc19a83a507460bf417f824b03f2032409e8f2b1196233448082831fda29544414fed8a8a19e447143d38ff233945438a1307a618447308ba70bea17cc187839d1fda1e1c41e83cd1fea2ae47fcc0cf1daa3fde64783349feb1fe42bd857701fe03f40a885bd0a42115c26b8f050ee63fce3468ff185161d1a7f6ca8714260f4c3088e61174e0a7c30d8a4d150a16442048fed10810f4e20488431fd227fc44989f7125e27e448e83cd0812293454285911a6e3fbc1e98fec9fdf0f340dc843887a70f4c18782a308120e8a7f6c9f9123a3f9c4ff889313ee24bc1878409079a3cbc21b83a5066a01e47f5c0a7027a233448783009fd30d9456a4fe7861e0f547acc0d106693cbe4ff889313ee24bc4fc891d061e10241e683a507460cd421b80a7027a0b3c7974e6383c632a47318f5916d93f9600c801500813f8e19a815d07493f862c48ace9faf1cbc27287329eb32da457385911eb13f1633e86f50d713d661c08ab114f210247ab884110861464308861b1fae20143778e1116bd398e1ce8e6314862adc5748b3516d617bc1c08835106239841e582c912422d643b68fc507f1398e7318f5916613f7e33687530e5d3d2633687911e913d6656c838114ba2a547ac861b0c323f6e7da8fd793aa277c48d892f11263f261878409079a3f22731cfd706f23f5c2f7883510620b241e58d3b073a3f6c77f86111cc616dc2da805f01022abc5b789210ade2a8c3b68da29243080c37889211a6d3f7610186a89fb717bc41a83cb061e3f667e989f89faf17bc41a83cb061e2b947eb89f91e5a3f4a7ebc5ef1a762a1c7308fd58c223bfa7e9c91d1fa30cd47e7c0c50ad53f367b78b569eaf27fc44989f7125e27e448e830f08120f347ab4fcb85b6229a7e4c335074a10dc76a8439014e056c17e80d5117222a2730c8351cc220c27acc30f0b2210241e683791eb2210a7aac0a71ea93f1e3b988329f8b05d40bf85bb0ade3ec62918da29ecf3ef41d24f658bde20d441882c91a76398c46f817f00da2f5c2dd80b91df5237e2f7856a83c7237c0f18aef1e872bcc654858315f50bee4af809883c7237c17d8b29169a2b7459b8f4316960e047e18b4503c62ea661b89df144f3ecc40241e396522b7459b8fc3168a0e042a18a9d145229945a7830f144e2ea430e861f1eca0cdc19a81f7079630545a48fb3100a27544ed896f03c6158c5a3845f0df233f27b2cb370c3e18745948add1f862d141c08543153a28a4532830f01923ec44fc8fb3100a27544a08fc516923d947b387870df221045a3841b0cea19dc5c04fc58c3e18747c88fc49f672b7437486ef1f662d1a7d8cadd18ea238c40286690dd21bbc5a387ff1f613f1633d887f1f8a2dfa5d4cb29166e2b747e18b45144e0e042a18b4f061e3f1c19b833503ee0f2c60a8b491e9e2d1c33e86f519fa326422f87871752158a7e3cb29166e2b747e18b45144e2d3c77f8b29019203441c08b370a862a745148a65061e27e44fb8c7511c624d440285a50b46)) (q (ReplayFast.packedGroup 6 0x2b6c20489a49f5f001418781e307ae3ebc59b84091f7e246461b892d185627c41d288430b2a376a7dfc4091f7e2cdc18783d7169624845a2905320a2376c8228919125a4152828c9eb13ca31d4615880510821ba437787871f9a414282acc2b074a1654421505396960c3c59485cb0a86376c4f589e518ea238c61588050cd2210437486ef0f0e414664c8b46a07b11e467e50399f9a1ae27d7c00503c610247f189a5144a298454c903920a22cfc7d78919186e30ac4f8903d10853ebe4d28a531f5d41461eb8921100a2ce437486ef1efa2cea827c17d025926962e286151bb6337c4214005800a2ba41bc89a4a09b0644056813ca08b0f5c1879043866a031460f8ddaa06324845ac8f3d861e410a60fc5bf0ad5269679e800515d20c3c0f183d7134a27ac48e833514a62d64062902f1669269659a8ae91fa22dac1eb8ddb183e247c4cd8b350b7e159c22f902719222d644d28b60a03f19ac37686a4983f16fc60f4fd1966a0c3c1eb892116b241141eb892116b2407c59a4c1f861e3f42002cf3d0b22078c0028add08120de4453ca9d1452299418783d720622d2c60f89eb13ca24744968c2b066a0e94420884318d605740538de5032a229a60fc30f07ae376c40f84ed183e411c0b0816b074a412e19a9049923a24c2823c5e11112260a818cb29061e0f5c4908b45206241164f5891d20870cd481fc0c5205d40c659483d712422d1480fcddb1ebb16fc81340059e7a16440f18409000a3d741b18f2d203d40ae00b8968a03f32ec5724f5d94222a1418783d71fc63d7442189f913ee2474628892f1a6e0cd46ed83a507460a8c0e980a70bb22274450888911d2240c4668209027a34fc03a82829ebb3f8c5268a85061e0f5c30d8619208627ac4f2891d125a30ac19a83a5074621040538fca800b0de400248d5802e264a002d01f0b220c3c1eb8fe320563f644f589e5123a24b46158c1b1a6e3dcc19a8a53074a0e8c420884303f2029c16d861b027a232c46688b91202035414187890e56238c46a8005207e2a847ae8aa49fb30c3c1eb8ddb0b7e410c7ec88429fc70c3c1eb8fe2a057164418783d7205627ac4f2891d125a30ac60d8d371ee60cd41d283a31082210c0fc80a705b6186c09e88cb119a22e448080d505061cac47188d5000a40fc2c48aaca0570c3c1eb8ddb103e16fc2ec8c1f2056410c42189f913ee24744978c1b066a294c1d28889018a029c45d80d50b1240c2821c6471bb5407e80f904186f20c3c1eb8b0320823f8e75689eb13ca24744968fe2a0832a545108591061e0f5c820884313f227dc48e8d9918a224bc1ad8ddb074a06442ec9020a083297454a8a210b220c3c81e8c510ff2311281fc6190c360c3c1eb903d13d6279448e892d18560cd41d283a31082031c7e5503d8c32186c18783d71bb6207c2ec8c1f110222845bf89b9207a21044fc89f7123a24bc81083a4a07b0c3c1eb879105b60e8c3af8931123a294a60fc30f183d40ee79f80d4a03f2a545108a23152e16441eb8b31070224845959039100a162437486ef1582407c5965039861e0f5c4ea89d318a2246c4978c2b1bb63ab41d288430bb2186c81050378f122d7281ac727050540ce23c86bea0632cc45aa902f88f215b2816c56b166140ae1eb8aad152a2484550902788f2159a812c4730acd40861878f73066a222405388cd02791536003800b0a993cf60f18f3d169e2ba47ddc3790baa376c4f5891d0b06294c7dd8b6a9e7b078c2048f3d15ba40848128379061e0f5c813884313f227dc48e8c51066a15746ed5027861e0f5c0ca83a5126224747dfca531f7d40968108add0b22409c1bc8a9d14520c3c1eb8de5204a21026f2c30f07ae1e443ca82db16922d1c1d186850dfa24c448a891d13e234dc529881f03ee37945a2502795ba2a745148a650b220de48135029861e27ac4f2891d11c624b41d283a303c21cac141805303fe04f40648338a04f0c3c1eb902318d640964fc89f7123a31444978fe71ee6376c1d285dd07a6231c43e5023861e0f5c44f88a5119a408c6ed881f0bba177c43e8c1f9ee60a9c60f8918a0470c3c4f589e5123a24b41e983a4a0432b7418783d716960e044908b45204227544e98c51125e30ac40f83a310821d3c39182770f0e3f343a38b48a0432d2c56e8a9f1456201437486ef0b0e2d1c562901f8cfa1ffc6018cf5193203fc07e89cb0f4e005c01f4f3d8b220c3c1eb85d51bb627ac4f2891d125a30ac1d283a31082210c16d861b0c323cf480f8a85149a227c3fc88cd19ca0f4a80fc9eb0b220f5c1bc82db123a0c3c69b8f73066a0f4c0fc8555119a238c4808f658e560a0a7a1c0d106713cf630c861b1e7a17546ed89eb123a16441eb858314ea2ab45bf88c907a60d9c58743d3861e3f9c19a80c90279078e1ce81e307a62a2c57e8f431eca2bba80ec66d15f1406e2c28aba911f03c444750198b062bca80bc6ff19313ff62bd80f11aaa2baa5d4c6710cde21fa1e9c1e307a62d345a78add153a29942c88ba91cc628147df4fcd8cfa19fc5a38f7f8f122d22731c3cd08120c3c48c892d18560e941d188411086065416d8519131722bc4c5862097532b745a78379079a10245a58921168a2ea46908e6313f227fc63a88931efd398e5a78add0812210c30888410f0e0f341bc8b4b12422d1454f8a2b073a) (ReplayFast.packedGroup 6 0x3f0e013802906713ed62e28dda9f2b27e44fb891d18a2410a7b9c37b1ff13cbe094812b02f207226a6cd4d000a02d44388ae69a9b02d418780051ee621c453c8ab1166610241e683791f6a185430d86191f2a1fe47f38b111e5e2e1c622892f1a993ed61bc8409079a210c4fc89ff123a36644498d37086e092c7958b109ee70c3c2a78fc31f6a29e451e8b410c2a10241e68379108627e44fb89ff123a24bc4498d37066a3dcc1d183a51eea10dc0fc813502720bf47e44a3f8fee28fa7e4c0d5116a23ec43d8f9105053f0e05a854f0b2210247da906d156229e42a7830f108631ac308861b0ff2321c0788b1106ce0d6c6228f95171a24bc49c8fc89f6b02d443880049e4b148426b4d1f9f8616d205ac005016a206443c4a9b8eca1ada45ec8b901a90ad615d8746816b02d44fc891d18ea0ad45a68add16960e0440286e90de21bbc5a28b470cfa1ddc54d42b5816a22f47928ae506f222f400280b51e4a2cc45568a7514722da457289f7126a27e448e830f1fce347c8298b3f0a8617044a085a30b4a19a42598139026e0ad46278b6316aa1db43a5874513b21f0c35c4d1f816a22f47928b3115ca164468f4f259e4a160c5994f2593f231d47ed83810b063ed245ec0b50a9e3c9430a88bd20dd3c9605a906b117a2b945b48b3f1efa41dc5ae8379155a29d42a789ff112627dc49789f91b2a24741878f7308120f347f78fc9074a0e8c21b8d37066a01e409a813903f2094c12580d51aa63c9283bcae513f224741e68379189e34dc5aa81f720eb1bd433e87770d713f2e2e38fcaa0e72d8c3368b549efb27fc4498f75881233761e68ed4917b41ac05a89f918ea22f45738381100a1ba437886ef16ae3df45af48bd816a41ac2c4854f19ba2b6c4ff889313ee24bc4fc891d061e3cb420483cd1a420e941d18437066a0aa409a8139059e0c0406a88bd1221337605a89f918ea27fc449891d000a0e0440286ef19ba2c2c20c8f7499bb1bc437483811b320c3c66e840906b641c60788c0499bb2c2433e847919b941ae2c8854f016a41ac837cae520db0de47ab506b8b22153c7968f56816b02d456e8b4b07023bfc3088b07083238446388b46a0d31a343f950678b6e3ffe0f1856a9a830f2c6a04fcb826a169205ac0b51dfd3f0e0d585ba9f67227c46e4a2789661d120f1c173017203aa05ac0b5061e0e745138ae516d210240f14f5b925e24ea0f1c615167e1844587836703c6246448d8b8d188a0d643ff822f16b9289e30880b5144e2b9c1c08e1116222d7c20c8c718dde08bc4028b8f1e55289e30a8611061e0e745138adb1e5a078c7088919186e2b545708b8d13be10645c38c7106b1289e3088381144e201437784091eb6384459d4f5b861e0e742f781e31a7616dc2da85670ad6246409784f302e624b41d28b6f079601746518836944f1844187839d13aa274c48d8b8d03c638445828f5b1675078e2f78d3b0ace15ac2db85b5018a05cc05c815108a613cc19a808b00fa0f2c26b8773106d03e61878ffe816b078c5a68b4b1dfe2ca42c38b29144e2cdc30e861f15ba3f0c5a2854307022a745148a65061e3ecc40289d513a6277c4a08b8d0cd23f2c420878720ca2d1c3ca86770d9219d45bf88a906b221fc4608139019203e405a50658df232627e5c419160d35361878335074a0e8c06481951f95289e2c88b0708322b741c08a9d14ca0c3c1e68e631a4228146a68a271689078e0f18eff20a718545938583167d41363b688369fff0f547504f1189da22020f1c39d03c63bac78885831605078e82690530c32186c0f186190c3616442c18b0f08320d9c5c383cd1ffd41563b686bca0a716142c48b309a4b0c3c1ea8d249ff30c3c7fc504d95ca3f6e2c18ad894af09dc3a341e396662a5452e8b3107023f6a002c1e3000a2bfc52b8af315e2171482a8af315e23ebe30a8efe94af00140f18aff15e616447d78a5713f227dc6cc8c51125e414c57585db0bb2413282fc3d9103e0a9c1d1504d88320c545448a150ff236ac408905f06c621f41e8835b118e4134732505f87b2207c3ae870915e9295e00281e315fe3ebc579905d14ad416e3ae89ce9ea30c547a84ce58812414252bcaeb08323bac5c38a5718a21fe46728fbe9f5f00140f18aff1f5e2bbc82d89f913ee31d462888f70b7e417a830c5891575417e57d905f15a63e8c3789060a0bf2b4c3088f830dde417a82dc00503c6416c57f506387460e9c18e813ca0bf384457b505b95f6417c4f58c5118ea416a830d02715e9416e5698aeb1e5a0c5420c8805188a1bbc82d505f95e623dc82ec6471dfd416e3ff8af6a0b31ba437886ef15ea3d2c57b4faf9f5e2b4c82bc36d15d5295e410881d07b20f6c52b505593ee414e62888f69f5f406457d84091f5e31447df505187a240f60df84389f7f1fe4575831518893ebe7d78af29f772a2c00a8019002e25f252bcaf30ff2186430d874f1512294450a87871f762dfc440875b0eae2bd457c87090cfe295c3f94fbb8f0e1e543c88af715f21a1437e8c989f5f175447b4cbb9e562baa002c1e3000a32ec574837915d20f5c78c8ddb1f5e2cd44f58c75123a34dc52981f716b23eec7b78b6a9f77201437486ef207a2d827d7cfbb169d32ee00281e31f7e3ebc1b18cbb1f5e0d9c1c08b0e9d3f175474f4faf800a078c7d78fbf95ba)))) (q (q (q (ReplayFast.packedGroup 6 0x271286ace3914461fbc18580130022003c1c983e1066a24744f590c70b7e172c2ea895d1456188c2db90871919434e1c88a0ea1a304b409481a10391433e0d28124a19b38e430350cb81a2432623284631725431e0098011001e23dc4b383211a3625f2862c8e113c9430e29185ba834b06940e450c18fde204285fc75d07c6209a6f4c2051bd142f63b8876f00d942ee073834aa17301a40338784a16f1c5425850b587ea0fdc0364bf7906620c41fa83f717ed33be41988310d72060c67750b39c6a1faa858c585166942be0a385baa15b150425750ab82ee0f1a854c7ef07860f2415d8400a14f0f0c15d83c8a14b0b5c0ec8280a14737641e382ed1d61428610d86b8a13f0f841bc820321314276334909ba0d61a8284cc999123a1a8c84bc7e7066542562708046a1272a7c00b8015136d4246338831111c53f063428fc0a11f0f9c3ae881ea11b19c41888940a11700ec4409082a1132e34470835b06b219d407980f51781421e0d38102a10b1a1c3448980a10714540cd8b7ea1030d6c16e835ca0ff031c189833498c715ac2b6818318c541f6389907b809212b2784c7f11e1141e63788804a0ef005c00c803ea0df187465c492187022482836c79b0dbd4116628891b208941ae22f8566a0cb11ec6bc50598c3a20fa82bc45f114d414e43a8830a097161c56350438a861692820c0b701d540f64ea8804a07321d441a4bc997920cd281ac1d305460a0a0ebc1d7041140c60ca82db16fd40a633a88e2a047157419a502193ca245c2d14ffd922a27c27f8c139026a035268cc37b1a313fa62f2856a9fc718bc3158fe49fb7080c12c4c598f02316279ed00304062a8244acf3d013a028444a86669f7f17e42b54f438cda2382451c543061e032409c88a29e7b0274050866496df0c3c1ea8f4293d319f4832424d9ec6210a002c9e915fe2b4c5798f3d000a3f6c30886150c36186457887f908122a24528824d108215dc2478af70f121e5457c8b7f16de314482b8fbe96df2a2450a839d11ee3f442df85d90baa16d42db888115de132c14f8b6f0ad53f6e2048af315a609344214cbb8c9a10e2128c38519c909364fb8c5111ee175457785d90b7e0f4440f8fd113fe224c4fc8d951b3226642048a89142a1c548138af50ace34fc3ae845f15f222041288cbb15ee1bb4335901f0d9e092c126843699771c543cd8cba84a310245448a510f0e32ec57b87930f2a407c5bf81b90872094421d4cbb8fee28fc34286df06c6089c65d4fd18bb60f6c41040059e7a206443c80049f870b5416f825a9e7b27a40028afd10e23cf26b2c5bf1ac93ece18e83a49f4b0e147abc1bf08793cf64f48afd15e62bec79e858315dd3d2e33b822b0d9d3cf64f48afb15a63cf457a86f113d22bfc5798ad3073a3cb42048fa3100a184430a89d315e22e3461585ef0b6e16d470888410ace114c2798af711be1e1c5b7878903c6036c3bf8af91ffa25f43f68ff09e7b27a457f8ad3000a2bec57990270bde20a457890590c2a3e8a779c409207927a605a8ae913d20de47794dc39b86193a779cae91eae2dac1eb8b4f1e7a2d641018a53123e30dc48d899b13e224ec6ed881f1de61d3c7a58ad1201a41427a5cb4f0baa2cd42df8a43183e159c06d845f203e2d843fb879b0d0a1fcc5bd874703e2296a79ecb4f1e7a30dc4f88ddb0b7e17548138b349e7b2ba41eb8b4f17fe3cf459a85d51bb627ac4f88d9911263d2a79ec3d71e793d2e5898f4b080a3e927cbc88103720bf45bf4f95911a193a7abcb4f0702160c7e849e9816a00145b6887113d13d2e7cb8ae89bcb06fc06a49e9816a2d3c5b589e91a9b160c59a4bbb8b122d3a4f4c0b515d22dac1c08b6d079a24845ac87771776275448d89e89777201437486ef1e962d824f4cae916d60e041e69030914f03142b743d3814a03da1bfc1f7177502d61878005016a0f4c5328a29153a2b744388b4d07ae10241bc88a7165227a44218c6b108237941bf8d4d13d627944f8891d125a224c7f383a508720654731cfb3038135362048a29153a27a4420837907ae29946ed881f0b961d3c7318a0517fe2d140fb8709207127a61bc83d7061e27e44fb89ff123a314449788931fce376c1d284390b9617740c49020914f0de420483d70a9e353430888a7190e27a40788c73160d35361bc840907ae0c3c7ca884286ff0f5c187837f1fb6246461b892d13e20e946ed81950b96408a0f0c1e1206927a618785bf0b2a15ac1d280c52095269648e833487a70c3c6a683d713d22a145268f5715b217546ed89eb13ca24744968c2b081226941d283a3108631ac420819505b62dfc4648fe907a53d5e4f48d4d07ae02d41878409134a3d5c4218611190e03c456a836506b631cc5c68649127210e27abc54f1fd23d5a7aacc51124927a66a683d7016a0c3c7aa8409134a40a42ea8ddb13d627944f88d99125a30ac44983a5108631ac42081951fc63f0c04b89e9151940a64d29041164d3f8e01b803906c229527e1c30f13ca24b41d182db074a27ac48e8fc300f6227c5bf8903119a40a42a39013027a07e47a14ca19942376a7edc37f1a313f6665083349eab35341eb830f0a9e3f6c30a861b0812410c1bc8fe31fb227ac4f2891d125a0cd47aa83a4a0870dfc7ec837f1ff327c444990509fb7153c20489a520da210a7e4cc511889) (ReplayFast.packedGroup 6 0x217c42e89670c6218cc3138f1aa2230a4c21183c8a21f0f84207830d06ca27e44ff910d923a3664449833306b2092c885c3e1086d3d661ef8f589a470d942028d22811f0bbc04787b3053144264848300a20f210c635898aa1cb004c008800f21ca264c844ce39211144160788c408a3f147c04750e580260044007910121ca28aa78dcf1b011e0bbc1e45103836a1982880c7f921ff21dc64050fd9022203438d8394a1f71aec87cc7ed101943de7ec881ea1eb1e3c4525031806600c437486ef20611086210835b21e706644214fdd8eb63f74878c4e9103943be053813a9427284c51550e9884203d41ad50e58b0a438a866c58912f5431e22284c09bc7378c1e150898b0e288a818ccfd14653fbe0098011001e1fb43fd89751e8700cc01886e90dd61aec5174e539bc60d3a707c4071fdd2fee20e8ea482cb10f40b2843694bf21a442d433d8fde15ea16fc62710bd01960098011001e019416f89bf10ea0cf451547bd840a0f7419942df8026004400790e31c1e2fec4ef889313a62e3461589d5125e246c6288a5f0f7a290c0098011001e0c2c5048a030046394c4b3832112fa286c1f08d1b170a103c1ad8359066610e40b385dd108231ac0c582df0562226a729ca091406008c20483d11bea23dc82f8c6b074a0e8c21c81670bba22048184e0f97f6274c61587bd1486004c008800f19b227125fdc33d1456297c0098011001e2fec6b3c993100a299e3748541218d297e0098011001e2fec4c98371138928de20f8ea910810cf60098011001e0cf250fc2930e8d284e0098011001e16fc2ea8d3b00411ef6032800f0022004c4378a2b067b2fec195c9930b06438a032ce0f1426290c0098011001e27546288065137e1ef43f7885d10b606c40098011001e18b431b863f14ce023c47b8e4112cd019652f87bd0fde284c521885d10b606c403080650c5a18dc31f808f1c820cac19e90cd1069284e3de8a5f06c6004c008800f0fe2282401980230062383c4ea89db13a631444d68bc318562e347298a13145e1aec35e870d0dea1d3c3b2877712d225d451b89bf1aa619cc3c4872d103e20741f1883f045a355c42083e509c6422a509ca5f06c6004c008800f1c1e274c5c68c2b13aa31441858a09140600cc0178a131436103c1ad8d670642287c7808b8718d606647548b7f115e270c7a180210ade43942df88f7137d3d0e1b18b8d1d520d6450180130022008c007908912d208bc114879720263d0a844c3631412280c00980110046003c380838d12ea25ec11890132111359e52f8bfb1acd284e0098011001e2714009800f00221fbc3de87f114be383c4e98b8d21d21b7c4ba89df112630ac1b1830b005a00c4207835b06b208bc509826f05f210f40da80f117f61fbc017802d024a0e64190857b21db184478050eb836a03c4017802d0216049450750e986c60c2c8744e53802600440078bfb13261fbc18587f10dd2394c51786eb14661b7c874c2271436439e20783589c1f1ef452f8363002600440078bfb13261fc440286e91ca628bc37590e68f7b297c1b180130022003c5fd8993006600bc3de88050dd2431c2b68a230b06150451547bd8f7a290c3c389d3185633b450d47bd8f0e297c1b180130022003c5fd89930fde1fc401980310f461eac3d4879d12ea023c51b86730f7a1af451786eb100a276c5e186cd08fe1904707885e8f7b1ef43e090c7806600b42584a5f802600440078a5f21c537be2a084b094bf153c0098011001e2fec4c98a5f12fa00cc016837d1bde0f2c1f083cd137e259c41987670eee286c51b8a2f218e290c87488050dd21bac256848f146543a620787f113a630ac4208d2b0f0e439e80b8a329ac31bc41018d61100943860d890d4a18f20cc3b388350fde018c0088e410532431c047842510be43560d583c4a18f01840328bcf218e18ec30350c78c622f3a091c02f005a070c0d681229bdf0044007801314be25f46f78a43002600440078bfb13261fbc5058033005e00b42c38583141e28ac2a0812d1d5e18b425481c317c2216a6f7c0130022003c5fd899306fa161c50789c50616103c017802d1bdd297e0098011001e2fec4c9830b00c60184017802d0642297c50d83cb218e435452183ff21c20dc48728a230b0e283c6f7c12d025206d40788deea1cb00cc01780130022003c2b785ef0bf2257430a8a2aa1c738e401050e1802600440078bfb1326286c185802f005a0dc478089f913fe3664449835b087203c40da8123021625ea86ad0e10c5a28ac87190d5141d438e0098011001e2fec2c48992a1c31fbc42f885b0f561ea4719808ea1bf1eac3d4808ea18f286c1908a1f0fde100c20c8a4310ba217c3d587a90c82023a5fdcbfb142e0c848638a5f21be018c030887107fd437e86390c0a1bb3eb486dc8e5040d436636e90d78dc61e9c12050c7a18e202c65450c78fde203443b8e3914461fbc4068bfb142e286c1908a1f080a004c008800f06c60c2c515887110d626fc52185d5188a314486350d580c200bc01690d099c319bc338887a97f7004c008800f17f626fc43887ef19012fee38a87ef19c21fc47298a2f1c72288c3f7830b006600b40098011001e12b4409847f091e25d433590d5019e283c1c989691436080c37683e1045e2fec19950d58cd6004c008800f21aa25a410186ed17fa)) (q (ReplayFast.packedGroup 6 0x13cc26a50d382ea0542829c5f920a53c6e0078f1aa1130ae414b505582ee054a72ec36b061a397440250318042408e2c189b69feb1a143fd86e69fdf0d2c1a7838f04413c6e3f78f049dcf1ffc3734ecd90d220c271cc3e1104d080633582011c72394c7664e3997ea273c71c4ecd9f0a2dfc12b82ad1101394e11690010d9d08061008e3983f62e4a6b3c30d138935460fe8311066d32866508bfe9a771a143d88a1e94cf1eb442e4a4390ce217251dc48f095928be1ee8205067528ae0dd80cd02dd288e1e6830f1399286e1f285d11041285e30f884294271e244204a0f85f21f72504c413113525762da852b0e890b463d9863b10c5023e0c6818f1085019643187c310bd018640f803398a224ea018c313128100b616e802c805f076c0e88332805b0b4421b40238cfe4152009c3190a8e2502008c0a51725003e0078011002600b450b8a1b00660c544b38a67137e28bc032802f0062023c521840f004628ac1a6834f14260f2c41089eb13e231d44498a0f087228ec0df90d2804700b450b8065005e00c41a783cb1436023c521840f001e00440098033062a259c53389bf145e008c41089eb13ca27c463a8c2b1126283c4218439147618440da88771885008e0168a1700ca00bc018834f07960d3450d800f0022004c019831512ce299c4df85bf1a76288c2e5895d004628ec1c888770c46004c007801114360c544b380610cc2071c501c14d0b6d008e0078011002600b450b8a1b00660c544b38a67137e16fc69d8a230bba177c0478a43081e28bc5048a030046283c4ea89d313be31446158893103e21046358843087210dc16a818f055a226a047c00f0022004c0168a17143600cc18a896714ce26fc3f38a2f00c2023c2df8d3b144617542e58a2b12ba189c71c83cb1ca6264c50789db13be2f0c4498d6708060d4c4378c571e3621844ba8fef1aa1394e3fa886d19d2217c3308425038d359e3138d669c7300b450b8065005e00c41a74d67945e10e40da886f0cc1299e032802f006228ce1f7834e811f004c008800f21c600b450b8065005e00c45338e53145628bc0168a1714360194017803113d627c46cc8c751126283c51d8a33069e359c1e5808f06bd299e0078013002228bc0168a1700ca00bc0188a6713d631d45078a3b1d9a0d32533c02d142e019401780311ca500ce0168a171436019401780130022003c0188033080a259c533834f07960fbc4df8a131042299c0168a17001e004c0088065005e00c471c8a2314560d3451789eb18ea283c51d8ecd872216144bd4a67943600cc2078a4310de00cc50d840f1486100c7574a339436103c52187f510da3c6a019c033145f00b450b806506c63b9a019c02d142e019401780130022003c0188a33124a24a46cc8e35191625bc5e1893d13be283c51d834d069e0e3c1c883cb12d225ec21c843705fa0bfc0db81bf037628ac6b3887714ce32444ba8033145e19ac8718a091406008c36886cf0a2e2dfc4408465203e1a840fd84ed2026043c2b14033806600c438490fa9467004c008800f1d9a24f463a8a331326283e0168a1700ca00bc0098011001e00c41a69089141e0e344b488050de240c45174a3394360d641ad80f1005a285c032802f002600440078031069a0e3c4b4822f180a28ca7b8c5cb10413d0e4388c909d9b286c1ad802d142e01940178031069e0f2c0474d67805a285c50d8065005e004c008800f00620d341c78969045e28cc6a5c877192134f61ee8f7094170f7419982a9855210da447c5d51bb500b60098011001e00b487141198baa346a016c0130022003c08c89bf1b5a00b451580130022003c447432b8e021b7a08cca1b0656290c207802d07c2284c4108c7313e2224c08c488f8b06264a32cc89d11d208221abc5150d990cae0168a2b002600440078e510655046650d8365011f43ac21c4063861a0d944f589f1123a366444983331a960d5a016c06300c20cb408c84010cb2290c3fe862d21ca283c016888f1436019403180130022003c201840512ce0f040478862805b00bc01681c301fe0492447ca1b061a0d940078011002604644df83e10cb2290c62080f106b631cc49285bf123634ec8118a228cb3003c0088013023226fc1f090e5141e286c18683651412280c017802d081e19641ad80f1024a06d421c893d127224746158335108231ac21080a51e6919661f08a091406008c4928d9918a2246c49e89f9170a346c199910b0872210c4208c6b056213b40b382d5031e226a08cd0e5141e286c1868365005e00b408c8a43081e282c3088d3d0cb2336444781249a7b04645218a0b0c22286c20790e5141e0c341b2802f005a33644fc89ff1b32224c1ad80f1024a06d432a8ff50871282e43a8a1b0232290c20790e5141e003c0098011061a0d94017802d14161fb43fc87ff132625d47a1880513a6277c6158b8d112634ac1ad898101e204940da843907963b32505ca1b0232290c20790e5141e003c0098011061a0d942bd80f106b624a471a8bc313be15dc23f848f12ea359c03280130022003c4088393101a1fcc4b486e90cd234f228fc2930e99048e17a842e8233439450787fd0c5a21a442d885f05ea048c505811901fe147c3324a0b941600bc01681250afe070c5f04123a1ca283c09190de9e37286c0328061002600440078403080a) (ReplayFast.packedGroup 6 0x1a3449b80b70afa1ce4551808100fe01f4427856b17ba1154601868d126e03847dd866919022abc3428aa70dd6117c06d8a83070620144ea8c8b0d4a080c543805d044a027c04d847f0932342c113826e98072aac60187391546320455780a1013612bc2478aa70dd611fc6428bc313b6388a642c7391546320455786eb08b22acc33480a1013e355c3668ab70f0e219c3f04c03909e15ac5ee8c81155e1fb437484990afa15dc05b8719150e300c4cd89db100a0e041c58c851515300e5ee845f0e722a8c22c8ab3109e19a403e80810d421a943a78203106220dc5cc8a8b10ea190c1f78d8297bb213c2b3492b88063b5239cc67d0cfe1164559870b0142027c03f80810eee1f743f188670f751b660db843888b3213c22c46ab829e0f1a22ccc81155e1fb4050809f013a026c355865f153e1b642c18589152e2a0c8138e110aee15ec2b380db15462a9c23f84590932045c54789371ba607ac68582751af51b66355809d0142197c54f8c81155e15ac6bf46ad8ea21a8a355c7390d56028404f807f01021b64551867d0e161ab48b246d992562a7c39c8aab19022abc40c805d00be1a443a887850db245846408aaf1336276c2c188051c6e2a5a495c7391556320455786ab156e184440c807f00fa0174040805f0c46225479d892b204e2a8c3c287511c361b644028bcb21391b666408aaf0142027c04d86e90dd61f7425786d9154d24ae6408aaf15562a5c2a185cb0fe2161c5418c0317ba24ac5538789107e27dc628882111ee0f2c8998a9298072aac40c87f10fda027404d807f00fa017402d808100360a6407e812501b2300c74a8fbb08022a9c1e38d1d1e9d1ce66408aaf0d0a19fc5538aa30dd61ce444a86ab156e320455786111c36362e4028d8b13a51ce6355868b0d1a24dc3f680a1013e2a7c78b91510ace15ac05c80b70b7615f439c873d09321f728a8cc811afe2aba355cc81155e2064355874f22a22a9c3568aa30dd6453c54f8e17103a27ac4cc9161a13a35fa356c0a101361c2c35684b0a2a3017402f86850cfa1e12355c6ab229e2a7c8a88c811b6945764b080989c2f01fc03e80810c6e18b479d85c5153d1aae3168a9f00fa01fc04086371e76171422a845f0fda017c70b86e90d562a8c8af84990dfe15ac2be80b7126e1a34555875122aa3bda70bc0a1013e1f7442687e29c0b0f2c19d4c81909e457454b85671902028404f807f010221ac7028aa30cfa19fc35586ad22c938166408877153e21ac55b88711566213c8ae8a970ad61fb438a881306c645845ee8e171c0945863f6805f109e457454b856708aa1a4438a881306c6320443b8a9f10d62adc4388ab30ad6028404f807f00ba02048b08e05126e1a343c291658f761f72702cab300fe01f404080db01c22a0c7dd81bf07c22e147029163806610e28b0c7ed0142027c03e80810e9e1d443ee8aab0e7a1a3449b80b9016e16ec321857aa2bb028404d805f0a9e457485b915f88aa11f28aec67f0cfa3204050809f013601fc040886b0e121eec3ee86ad216d456e0a785baa2b3365c4204c818fda32026e0c0a1013e1d3c3a88dc0a2af1e745555155933627b440e51539ca22ada8a8c567152d453e43788948dcb1fb4372514d81ce15aa8a5c6a50fce0cda8a4c4570e89451e1f78e7a94cf1fec533514596022c944938b1ea2873d6c1d15141852a1d2a89cc34d069205fc89c513f86420d2489ec3eb07da01b289dc3230d060d341a486b90d7605fc2809139859201b289bc7ef07860f240c182bb00d944d61c78391009544ce1e083c7080604bc4239131a08644be48989fc9fc71a0c35e4fa98a06060c0364ec78a923ea275ec7ff091e301480b86e51d2603f434480408aff150437f8a8f0ffe123c75e857f225e3f8c898847d07fa14048999135223e18bc763865ea26b1e94315852ca2671e9c37282e50fb944c654786ff091e150475e8fe3225e1ffc6028e11035e18ac88f8beb138a02dc2b5512f8afe2a3c37f848f0a823af47f184ff1a0617ec6028e1100da06bc329862b223e0c0c680457f951e1bfc24785411d7a3f8c25787ff0cfa27a467a86e30f4e447c317857f01fe0404025823b00793f8e3ff801f08aa3a4c2bb86e30f4e3f8a896d1290bfe09ac651912b87e220ca894c83510620fcc65151278ee60fdc41a51258ade1ad41a751239332247484b86a4a24308f436f511f951e005c00a8019138944767088c05035e040a804d0090c8e2082804c9f11126402288dc323064a3c6a88cc84118d6023c16a8b7e9e130c9434287ef0646296c1908f0908ae1b7437391178e02090288ac02b00521aa2889c05913761d7a87dc697212d43ae07080e902a5430e86185b6a1cb0c345fbc36506b1003e0078bf6a16b003c85a4fe3801e3f8a83bc00f20ed31660078c58a17b003c85e4fc7801e3f1a677c00f19dd318e0078c629cc3003c7304fe5801e3f92787c00f1e1d39a60078e68810b003c0424f0d801e3c32527c00f149d020e0078082807f003c01f4087801e021a020c00f00813c160078f048087003c0214a5b801e296a791c00f1e4532260078c889cb7003c72d4caf801e32ba135c00f04d53ad60078eb49a0f003c6834ca3801e328a5d3c00f174d2fc60078bf080db003c0364ba1801e2e823b9c00f0ee52e960078ba4a1c7060c0bb83c4a1bf))) (q (q (ReplayFast.packedGroup 6 0x20439c8a9f0b8a3cec2df8aaf150e2a3c1ba880513a630ac02e8aa30dea320402e8aa3172a1bd4040805f107e18443ff89cb1ab9320641d87391032028404f878710f21f824c8c05d1c162a8a02ece4b00ba2adc4c88867190133fe0f3822099032abc6408a83229e2acc699807f00fa02047dd83e1155e33fc38c8a87040639745474dc1852a1d1a699cd3319fe2abc6408a8300fe01f40408e2313aa31448a78b851f7534ce02e8ab70142027c3a7875122ae1f7267fcaaf00ba2adc34886e90dd62a9c3fd8d33181b123c7e04991955e017455b8c0d0dd2264467f4c0d955e32045418c0d1b82453e39c8a9f0b06213c8a68a96a13f039c1a74dc19566370403f807d01023eec711909b93aa3d866288b849e130f8484f8edb93d6207a606cc0d155d39ee00d80ee9aab10146aa4e1b871a039c7614c0d9c362a9c02e8ab70dfe303270dc05d156e213c39c8a9f08b201fc03e80810d82160c54b87fd1c3620d470c87f30ad626741e5830b1746031461b8fbb06fa0cd26e0c05d1b822ada640c739153e3204725c05d22a538ee39c8a9f037e0c845498a8f07a20dbc2029163103d388622c84d31c4138de21c843f05a60c0270dce1b00ba2adc433884f10621d3c553866b0142026c62684b1155e117c71d86a09c37213c02e8ab710ce20c43a78aa70cd61ba484d4cff80ba2adc34880a1013e1f843ce8cfe9c3311ac2b34e09861a0d726eec67103a21a8a661c7fb0f46330a6d9c79510820b744cb4d1d955e1ce468e4db199161a826c6c01d01d535ee6e788409a83175440e4ced855a0acc21f4cc585560c024cbc66b0d9d22562e28cac86ff0e1c83c405d951e0dfc543836d112a268c553805d155e41e44e98c2b132d268e207866b0dda08bc8ac86ce80bb3d0c02e489580ba2a3c1bf8a8706da1e1c44a89f918ea41e455789a31b622a9a4d1c8711b6522564278a8f00fe01f439c8a9f08b202046c58f3b112a2a9c4d1866d19b22aac30887ff0b6a16dc2698e1b0fe5268e44a8aa700ba1e1c6d88aaf151e0dfc543836d0de20174427807f00fa02044d18fbb040635846a08e5c934701f403f80810e722a7c6c58f3b19b218443ff8e36912b01f403f80810e722a7c5478d8b1e7601743c3837f150e0db4207883b085e11643c4822f155636cc3b388710e8a1d1c55784d3198a36344e98b8d21ca3cac5458c6515250176547837f150e103c39c883b0142027c559805d112a1d4455589a30fba1f7c38a8878912b0174559837f150e2a3c207807f107601f42178ced15162254555866d1af621044fb8c51135a207c39783cb07a209dc73d8a929af720ec39c80a1013e1e1c3c487dd0fbe2a9c37e8878912b01f403f80810e722a7c5478ab31b4a3cec1bf8a8719da2a2c02e840f10761164050809f13461f743ef874510f2134c4038e2080bb2acc547837f150e0db42078739153e1a44522809100ba281c02f874f0f0a268c44a8aaf198a27544e989df18a230ac449881d103e3a9c66c8c6b02da176432483e31ec210f244aca8f06fe2a1c3a78ced1516103c4d180a1013e225438a87e099db0db4101830d07c237745c2489580fa01fc0408739153e1d3c6d288951e75268e3c3879b10822a9c4fc866b0dda08bc4d148958f7e33b4427845900b6007426985b50e9a16ec77d83bd112933b622c8ba3112b1fe43f9437f951e1a4422c80a1013e026c03f805d00be22543c38ced155e1c5c3f087dd10e21d3c3c28ab306fe2a2c1c782731af6091c7848be89b4b17146718d8a86ff103c1bf89eb170935ee04f809b04ea07941394ced951e22543c38371198a274c5c68801107633b4553878915561c646bd4d8d80fa016c6c6801b052a05426c6c07f00ba24dc0a782969b17185466c4d7b8e72028404f87e10fba1d9c43c4ced88b21ffc38086df044e392c8734cc588b220143759017154d225654780a1013622545578371132e27e463a88050dd238624cbcced151d2256547840f112a210244cc7671061225638b8a8f081e27e43fc837f18622a2a1bfcd99123a213c04f809b06ca0c348728895044e2a5c137837f0ad522566cc891d013e026c1b2830d21ca089c137827303ee0e4c6d28a828e7322547048d71198a2a5c44c809d0142197c8a78ab70c221ce42478aa71c76362a39cc895198a2a5c44c80a101021ce48138aa31af62acc22c809b00be12a476d84af08be135437489970f961f0c40289d519161a843a88d8ca2d3059c21c5167818a0cd40738a8a9e2f0f846fbc30d066922666628a970bca22626c4c3e51b03177c4104cc5a29e2adc050809d109e197c3088d891af62acc6c0914f156e3c5c557809d0142213c32f807d00fe020439c8f3b0b96150c8b38d7113f227dc63a8c51198a201468d8aa70dde37da8b3c6110142027404d812d025603142b98a8f19b227e4254897108be158a662c0a1013635c440286e9198945961b8835ea2c3168c40e84b30e9e1d128a8c215069d44ce3ca8840a13b27e441f4d819b022abc78bc877112938de22c85b70fe60c847164e1b818238b419389369ba70f4440f4d8387c610da6bfc4d30b6930b661688408e73028404e86230cbd116622c8ab30e722a7c6bdc875112934762c18a9e99031624557473999022abc39c8d7e990b0ab421b4c0390d220d239cc84f0fda2f7422a856b1806) (ReplayFast.packedGroup 6 0xd348d7c2c5235b060c1ff51ab85920b1c1a851a999ca469e0198dd291b322dc46c51a58baa32b28d1c05b0ee61d1a815c05b003240aa8d0c05b216a1ddc735519f8a4a46762de8c270b6a466e0bb8df8a33315ec75bc0b7020526760d88eb688670d9c11786ed0cd6080c3528995133a2e3447c8c3706b2095c2198332a32f1fbc3f886e31d260bcc120519580b617dc2fd806ca327365c4cb51918bda16ea8c7c74b0e8a0bbc14b518d80b6005c00a801912cd461e3a291870e91462e45b88bea313016c3ce8f0d0e9221748c3c68d230b0bb414b518380b617cc2fa90b51f8d449e02d91271061460602d8479204e1adc35d8a6f0a060b1c036517f8a42115c26a4c118e0e30426fcc1a71bf145f633087cf0cbd45ee0fb82caa2f306c48ba51778b9620728bac1a90b6d45ce0a383c6a2e30a343a3516f8dd62bda8b6c62b22d7122c2bb51678f122be2139c71904e534f669e812a91db150432f48e591da23928abc22f0462081a877c5a90b46065487751538e321f8a8a7c3030fbd45060808082a12b06b4061508985420c02843c9f7170d421620c831506c1420e07d8082a0ef00145765065903a337c66c505b856e0c22807c0b102753fd66fa8cdf1ba53f9611d82709fa725044fb88469b9337246564f9f858a0f020efc1df05053e1643e88fb05013c8e6e98f0b99be3bfa77bc78913453bd63368ef49d3f2bb418a8aea9c9713d426b4e3b86ca3522716d0c51039388e58d820315ad29de53b8ad49c430d941bc8ad49c2f06b42134e158b7a16d40bb81509c17019c3074df9817a054267dc05b10be33ec42d4de995d62aec5768dd786de10148284dc780b6005483b4dbf968e36d62c28ac89ae33a7c59485cb166d358624d849d0a0935761fe85bd0b6a05dc27f860e9aaf03fc2bd4d3d8392072c0bc8049025134ce0bf84009a4f016c00b8019002a26fa68ec4ad095e13e423e4cfb835a2f82139c04904e53276179805d80b6017205ac32d0169325638e8ef699031d546f446e58fda3c8a370c05b02e601b2304c6e50dc1181630280690c1102d641d80b4982f00e47c24bdd870235825d1ca311f3d288e1bc8a2295670de469e4aaf8ef241924e7c6ed139d2aae2958f0a954719cc6ab49cb8ffe272a54fc6ed20b52a5e3fe8c9c952700ec841423f8d1208fa547c68d22812a1e3d68ff4926f111484a41e1854e0782491c2eb201d1ede0f390888e7302f484345338d0a421222cc05b002e005400c8974813f33ec03f408180b61edc299807d0dc501fe02d80150032005c52d407d80b6325202ec0171fc9016e02e8aa30e16016c02e8aa3182e027a02dc937010201fc03e89231f7601745518739153e116402d83e10e9e2a1c35c8a9703ee17545478ca701dd2a1e02e8aa308b23292541c4031081281e20c8f2a926f2acc02e8df8924701745518739153e248c5578e0b152e161454183911db1248e39c8a9f0b12453c541436987c203be1b28dbe81770c9c3f940a18626035202fc01b01d5016e02f8a970e722a7c6da805b0ff211643f9409f9a3a2a5a02dc05f152e1ce454f805b1b69026e1eb90f680b70c2c02f8a970e722a7c2ea807f00fa020402d80bb065202fc1928a931f762a3c1eb882513d6247404d8a83013b033c1b483348137027404d812480b70174551870900b638ec5418063872239ca02dc739153e017c54b892300be016c077809f010201fc03e8fbb150e2a5c39c8a9f0baa027404d83e11c720494547805d1546028404d80f100c610145498327126e11b424384a8813f020403f807d140e3eec02e8aa30e22017c54b8739153e0f845c289eb123a027c1c98922813f0c2c04f809b04ea07dc1998365151d2a9e31b85b480bf0174551805f1c162aba545c40f17e63362503c05d15461c4404f809b140d017e39c8a9f00be371a427c6191971017e545805f00ba2a8c553820f126e036c6b8884e954f020403f807d15563eec02f805d1546027c04d8aa71746017455183631c2a2a3c40283e1061a275448d9166954f2f741b1884f951e020403f807d15563eec18683e1154e27ac4278fd2954f020403f807d15563eec553856a97bb017c02e8aa3013e026c5d1c70d04e92aae545805f00ba2a8c10d8ba315562ade073838d06992aae39c8dc7153d2a2e02e8a8b15452a9e2df8e38951711cc5ee4a458b7e159a503c21b1a4d26461eb881e85570e4c739405f950e017c4c88dd7155d065e3fd87f28123103c872405f950e1ce454f8091140e2644557805f154e2a3c1178375100a27544ed89d318a222445e18b8d1516291436886d3103e20743f382ab0bb2176c1ae83591102065c55587fd156d291639c8a9f151e0dd440289d31856276c44889d518a208bc5228091140e1ff455b881d1d4e207c2ec85db05562204555883f1082107c8414aab948a02443ca879316fd0aae15782ab04ad2a2e4c88aaf00be2a9c39c8a9f150e2a3c1ba880513a62e344ed8bc313aa3144117845900fe01f4040881f103a1fcc2df85c506163cec1ac840315162aac3398d530d9e2adc3c38e1710c52a2e22c87f3151601745518329064e409449b405f80be2adc3d1807f00be2adc3fd845900ba2a8c3f981ef172b1bd436f41ef83de0902545ca931c5a0f5c2dd8e211515017e4c88aaf150e2a3c1ba880513aa314440e807d00fe)) (q (ReplayFast.packedGroup 6 0x4aa468290c3075e20dc9468da30b6a18440a39179002e108c17382ed0806117c37486ff256e319c8a68c689c0f0dc47034c698dd2117c23a871900da45ec94a4c6798ce31a45b64c67a4164b1495889d318ce3be2634cc6925894aa694691792552005a968c9990d494b3e5a792cd8b122b42965cf6304a14aa695492c98d1a4aea954c0891a0a006c95490c29a0b1c2c68252c7864e0bc4917c28f03e93416682928d003e11f41fe84f90b6a1c540d8801705ce108c961922ea58b482c40252c3906e0ebc2dd522fa45e4ad2949cb6d16b24a4c95f52c195be2d445a98b091426365c49352bf86fe2ba2682c70b1a094af60028f8316414aee17a82ed0e8d4ae658a85831631341600f847d07fa4abc0348d04882f105c59a52b799562daa95ac7df2567188c43c52b1932a266c61589db108620145b552af836206a42dc4d0580363412956c17302a14aae0028b22a55305440b9856aa54f0c3c66052a58ce61b3a951cb47163a2bdc66e8ac8a5432cbc3398b2ca53f46d456e529d893215da93ed27d16554a6e93f92998d4a325457c820315c54a5e5b18b551dea2da2946d28d25214a5693f928519563cb493f880513aa274c6458c2b0d4a4a3c4204cab96c62d545ae8b69142632ac64a529397963be2948c08d011610ba81bd03716c54a3e5a9878916a14a3631d8b890a423802945c86f0cb94a265b59269a4d22cd2942d28516d94a1e18488790fbd4a165b58ae916b23bf45ee8afea5072d5c5af8ae716222bf4219c30d08654a063448be8a4ff37545a9867316a149f62ea8b448daf1b5c3f9527b87fa16d293cc37d24ef0c345c84c9b8ff6326a93ac7ff0af949ce03684cb1e1949c619087470ed23ad48b9d13d22e549be178842ea4db17c42b5526b96be172c59d425984060de412c4c298dd6265c6148804a4d3160c5a744178b06188c5a74415882a105c5bf5267845a49963c686cea4c718bc3159231802e48c2519c3211465430e8618da30b75498686185bb1b4615ba7f2c20d1fc9497e38691b8a4bb1eb4431525b8fe60c8c1928042a4b31fc41a652578d0a1eb464c525596ea039c2b584ff1cb642d4929c21706a1494607f8dc69e8304d47a0521f891e487a923c641248d493e7088c050c8218fc6e34ebd8dfe3af2926c6890d0e2712925c8672411492607e80c2a48f18fc02e52458c5a267a921c67d0df24602920c3d7132248fe7fe83a494871eac52140eb8ada29bc075523d8ca6159a195c7a3065548ee2498042a4730f8421c5237993a1b8a91ac4930dcd48ce17387dea07320c48ff9038a463005400c8988a45f14ac0d882f5002d48b63f087d905860c22915c8e9113948a6269918ea44f124c24a80150085402e47b83a50b7e402a901c3d120a2480c49d522580da11ec2b352238d121a1c01f522198a23a3a90fc7070c1148768ca856aa437122c2bc52178f42239618287dc85af074416b82a311c9325e64b864ea1eb1e4487a482f905e485a90cc3ef1966485e1a580e3194548563ea87cb0595484e1178b08a42315ac2b3817f0a0201b2907c5b70b6a051c265806c9e230f8401684370666282c12588e5846e23941044011881e1b2433a8010855b0f8449e89eb13f2442c21c8b851a360ab488c81671e21323e6478332a41b1fe42bb4eb387e23aca601c5f91805482e1c483711579482668991ff240f20cc4188601216900461f08365061a21044fc89f713fe24746cc8c5111260d641ad8d1b170a282c19a802f02d613b4008429b85760a6a902c20f0d7538763c48e1d1aa5480e6288c24a40320d441891ff8efa42d28feca050cd631828fdc291002d47e60da8e1aa3ef197c3e98660a3eb0f1c0d48152a3e70fcc8f8c3f100d947be41a883107e631628f6c4b7113547ae43391e71a2647a61f88e5aa3cf219c8944dbb869236ec1a7512d90ea44b25f1c66d1a7e1d445f14d17908231ac68b4c8585663212154c2af055147961b683170452439a8f1c92f1cc947860a9806d03520fc414483c0a30b0eec8c251df86c60d3479651dd8f3e1e8400a51dba3b61a2c3468968a3b71d143a582ef0f3e40aa8ecc7ed1705475e06d856aa3ab475456f86ef16a1475637586f115c13ea65ab86f115cd016e02d8fa8a26b016c89a513780b644da89cc05b227144fe02d913ea25b016c896512980b644a289dc05b2275003e02d800ea16b016c85a4c5980b6316285ec05b21793f1e02d8fc699df016c6774c6380b6318a730c05b1cc13c3e02d8f0e9cd3016c7344f0d80b63c3200bc05b002d005602d80148033016c00c4e5b80b6396a657c05b195d09ae02d826a9d6b016c75a4d9f80b6367a689c05b1a25341e02d8d069947016c6514ba780b62e9a5f8c05b17e1012e02d804a97c3016c5f0406d80b601b25d0c05b17411dce02d8772974b016c5d25055878e0f040d49054a3a715142a38bc097231bbc1178b9110094746375820517ea0acc19951cf80b6017400a8019002e010c30451cd8cd61bac35051cb8ece1d228e4c05b0be217b403651c781ce47160be856a8d5b19b435651c3858a089283fc37b20fd47064378eaea37f016c85a8833237b0b1c1a748d580b6006446a51bb8a02140c2b751b980b6086c85086bb0a0244e28dbc7e706b946d6583822f168d46ce341867d048546c63f69180a27b016c89e50bba176) (ReplayFast.packedGroup 6 0x4c5c8efc5b5261e0ff28a2d3071aba1bfc38c8c7124fe117c374929d0fde4c3c2df8565132a27ac4f289991b2a31d46158ef9228a477c9478df4a68f102459153458f1237d29a1c409163d4ade5908b0f08324ada99ac20315f94ca62f78d02a64700540a853178bca340a638cb2316d22b9c5888375080a31c28efcc950d4a2d8c57181f723be41e2987c5b51556022c6d147d58faa0bda8ebcb2f1cab160c5a44995a3ae20846568e54900f2c8c5a68afd19ba2b3a3e2cde915e514b6312852c875f1c541d7442d86424ca21d7d323085a4c3c95789950d66201c3e28ba707e24ad400c845108a618d41d752b585da0b9c16547c5932a1acc2169323261e4abc2288453100e13fc95a85eb00da4c5c1d7c5bd07760ebc16587d70f894ad64ca880709fe10b4991845308a24c3c9578473256a108c99a80190a3a14e42de81770c1d4c3e22a84530e964aec5bd83bb0b7a06c498753418ffe15da4cad32308d62652996cb0906d62bd295ac879265a10ba4cad32308aa114c2168807256a2e9c4ca9327851a1d2a4cad2b5085a201c5d385e90e321bfc250932308a2114c22f83f1266a1ba4993840305da0b9c16581f7132a4cfe5aa8b6b16c62b9499ecb5d26773bdc5874995a4fe49a496086a5132a266c61589db26260dfc99bc58315b94ad640384ff0dfe10b4991845308a2128499a87190b7e117c37492b51aba16f42f583bb00da2e5c99b47c5a42a0b2c91987c5267314b400c5337875e0eec20192b7252649fc201932725820b9c16581f70d4a26544cd8bf913b627b4978837f195a2b8a95ac42d2646114c22884a1266a06c431a92b500314cd62118425003218ec3d4852ca55f06c495753338ffe4cc63f9932f86520c9c782527796b62b8c93b8b0ca65b1284919532b93aa4a6e645929aa647201c2508499260e4c8c2f785e510f248cc9935329864e088a985c7f10d1a4c2a993c42f035a06c42bc53258c6e10c45f08df294c70c845315323900e4c863858d02a63f06b46e3530d87a24c346ed531d8b5a21643a2531b86ea2e4298cc7f31dca0c9404152f3803a134c97953178c4a194c328923300314c562f5806ca6272cbc59a8a1316594c460c08183069d10b6385842ca61f14ac00c530d9ffa0e8a985c0c3010531c65918b1116be2da46388ae6a3af23dc58d442d893210b4218c7fd0c6e15da216c42d100e475c0d885ad171210c28ebc42d093215dc2bc87ed035a4aec218442d8e2a4c2c0d8880723ae179425085ef260e10b443c923385ea48ca985c80723ae12642f89307261215e46d181ad011a10c2984c5791bf216f2983c63709323802957c08b0352368c2de51d7900e13fc1fe8d0322be00748eb92af0b7a10a400f801d10a2215c41990b51c4d4abe4038d0309420ff4957930703624c2431a8018a6131c5495ac2e705ea4ad2983c80707fa340c00e92f3a3ae16f2957c01d23ae18dc2de51d782ee06a40a84c678f8a0b2a403c70b100d298e89e834e900f298c8bc8807085d298e31b8a62900f4abc8bc880718ce4aec97987ed0932475c2b58eb70af94c168878cd894c7298c4038c67260735fc5da9301807e010c2bc52ff86e22012957ca63100e319c1fe92af22b616d497992fd0a56006401080870e2a2354311858321254bf63a483bb0b754bce17a8b7b0109298e3858a629d9f3b3c00a4a6394c645e42188c67100e45e45318b8b00324bb600a92dd80864b72555cc0f0b6d298e633880714c60bd495d8b7b0fda021424c92f30ad5298e1fe92af1712298c2da8aab0a56457c035918694c70ff453185ba97130bd47949186900f201c23c88070e122e22975cd9714252e2663388070d662e2497692eb25f2188c31a8019002a4bee8188992a5f32ed497185b4a5db023417682e71b46456c2dd8085075e051c23892eca5ef0054291915a9e2300bc78852f58ad61fe4979c0b70af936de1928db6a5e32d945888b5f124e2b9a8a2cb1d228a2b5a5c4cb8908514bbe5908afb061e0e92976c2cb00d92e2631b8b88a5d7022c6d192aea5d30c3c1e683a4a5cf00145924c1d983a28725c4c5b70b6a06a46d18aa7811a109a403cb8918ce430c0a792e30b6a0ebc41b83b922f22a9c217812305ce201c04252e58f12211a968d2d113f14b8e6d18453010d3d6e1d28f5b1de54b867118aeca2cf459c57b52df96260dac57f52cba5963bfa96dcb650f122d7a961c38d06952e265c490c30352303e96b856a9713303c1fe92c3171149ee4fb884297134b6c38a8b8907fa4abc201845f0dd249ec3088635002a235438c9297070e40aa5c4c3fd255e12645c492dd9b8e309a96dcc0f07fa319c17a842305ce16ec2da814f075e0ee40428837100d4b561be8365161d201e22a84a10fbe201c95952b186e22c0a94bd2b11df2210c4fc8c75100a4a5a403c8070fe5303e96a83fd255e4b6c6078a62a5b70ff42dd4a6380320054531847ca5b3434c41b52d587fa4b542da842910a220c296ac3fd25aa16d296bc0b925594b5617382f509421f7c38a885125694b4e2c28abea5932ccc2c18b4c9df33be45b652c796462bf45028ae6a5532cac94ac58316894a3627c87de98cf4a348bc801725524a549648c66a52b1a0c35992c698cf1c54633517b87c22bd2682cb5915fe2c4c5748b611dfa0c341b383e1139931a610882ca98cf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c1c580fb275e3ec468f86ff1f120c9c1d786e9250a0f0474889d903e64ec2942d27f250a184422f83cb274a4edc5b193a916d14ebe37f930701f63e24193870b24fe0e2c1d7845f0dd24ebc38c828907820f2c1f8936725094ede7c189d5191649fc9d2929925f61a929b3d28b25064ea49b353b5966a4ece2c38ad0a76318d491753af8b6a16dc279814700d94eb62078b0c9f131bfc07d838b0dd24be43088fb122b6264c4be897513024eb431b8f8913114eb61b589c4a7570ca43f953a7870238aa9b3cb6316a62be45718b0d0406397299ac5270a561b9a990cb5915d22bfc2198b12a13b080c1bc87892246427297dd33515cd4b062078b0a9d1726b439746b3852a0f221c5c0fb075e0c84359838b09fe15948e4913d1d16298a1c5c71507154a2e584840f258143363c38e2a92f711ec531438b81f61acc1d7914d0ad603a4070838b08ea0c8489e806d07820a244c990cd136d0e2e35980fb075e1bfc2b580e101d2453419086e9094211d438c928b227a01b41e0828d0512264c4c092f912f625d44b489890c220e2c7c446b3a6421c5435952e38baa2cba359c6ff0e1603ec65983af0d66456c190845f0dd24d9c38c92fb151e4c1c2da8d1f0c2218d400b828f07820f2c94993a5274e4b8c9d4cc9516fa34fa971cb6915ce2d7c3c492e2a74f475c5b153a596aa2b7c94792e2a7472d8c1bf8ae29def2cb456c8b2f1dee2c0a655ccab2743103c587522fa45e005a9b3c0fb075e1acc9b352e3870e38aa945c627251549ce3ce92728d670c8427983fd227a1acc1e08dd914c6053c370828d05124b8a07dc71501f54e7e5698da115d54e769a590c31b464e6e04592d6a7332d445708a0515ed4e5e72793959eaa23da9c9c40516154d86596936116bd4e461a78349072203b216fc7f510da0b7a785cf0b11ed4e3e47b8cdf1be9393e1178e4ea71b20841e88d1b15d92e461928b90a7170f441f08aeca68b2d1c9a28b18a7132cb49c3c583168d4e1642193430f124df29c1c36306a14e0605e803ea01b4034592537f96462c642ea8b14a6fb102458e40fb8e1603ea9bdc0e50ad52576268895ca6f301b4074921ca6ef134431285b4a6eb064c09e428387520e9416c8282a6e74a5c0365371983628525c8c36306160e5c1918b90a6df019c0a28085052d214e42985b4a6db48ac103536b880a2c0a9b4c315161d08fe03f823f14b52f265e48804a6cf188c2da5365816e00fa9b1c39b148d4d862ea8b46a6bf1d14177874aa6bb2c6c5c38b08a6b72c747758b0aa6b31ed47945357847207d2994cb0915ea0dac19a53198392049294bc7b5050e1d1a92ec7fb24b92aae94b92b691bf2c0c2c18b06853b14946d140fb853a126407d9329113220dc3e1931908ea237c85a817f07f23fcc15d8aab23454d3e2078b00a6334ca49ac53179f7a0e8a8eec3d707512aae3f68a778afa02dc782473d8d1a47ec3a340fba60e0a7422f86e9155613fc681856523924c5c38c84a10dfe47740448a770f0e4d3c2d8873d0e824b8498c93530fde020c0618a4701f60e6a9a9c32326a54b860028b2116362b5c9708b1d1e5a4d544025353842209140fa534fa69e020c0a585bd0c2206bc9ab832501854d3e346828b0e9529de8ee8879228a1f7c15b82bf05821d1c3f8930b069e03c40028c7114ee2c828eec879269e1e848ee879f002e26244df896912ce264c4db935307a20e1c2049008a69f3fcc3ef82b7057e0c0c16087470e921fc4268834f26a12aae38c8aaaa69b4d2c2b551df9a3e132c04491450b6e06bc31480c323be4a1a8a2c1410296477c0364aab89322aac68f83fd0ad618e42db81731bf215e2555c29d0dfe2aac3c387a123ba1e7c00b902b08b2235488f896b070e08bc6144aab853a1bfc9838c7109320ebc374935908ea15ac555934b0c2213449a6934f0d1a1d0c8a28d49048601b418182f6a6b311f41fe80690b761d146fc87ed0af94d5e0028b211f3a2c929aacbcb203d4d4e3d091dd246240ac8c68fa311a94d3e3a3934d23f64d3c14393519a92349a9a7c06d052e037c042534d81d203840368ff3131225a44b38fa313254d2e2da90bb0b75352600a902b231a23547dd896b07a2248253bca4b1e5a3e0c4ea89d31916246c5c68a7716362b5c970901f163929de6a48a76a3bf3fcc041514580d211f42b580e501d2037c6dc8a4b172325d44b48967132627142028b909d3f10145884a4b9c3e3a7a3eac41916050a76525932923be451423e806b07fa16ec0348efb00360a7437f8719075e090c0d58635264620c43e187d4a57b105c5b55145a186237c85dc1ab25ad292e8a2862314953bd694b836306a23cb26cbcd97108d292e8a28611260e117c37484a50dfe1c6493f934d26964d3c95b8ef5257a20148a680e706c642ec5258129064600fa9a7cef90b7e4d3a9a5c45f0c224d3493f8d0308fa0ff49a780690b764adc77a8efb1bf2201405c836302514a5e94b880513aa274c6458c2b107e4a3c9a59342a5274a4c5b5534f96d64a148a68416a69b4d349678b6aa69b4adc77a8f1f10094d2e3c48c9516bd4d265a58acd0b0a2cc277ac9d513a6322c615930f10864a7420c8ef49df32d645b38b6d1df22df4656530f96462d7c5b28b110f122e1a77acef516354a7694e8b089deb3bd458f529d961a3c747765145a28a) (ReplayFast.packedGroup 6 0x135c8ad52f7a5ee2ed293cc4030846109488f845911aa40ac93c8fbaa78736648724bcd8c762f329e0c3c30b5e01929dfc3211bd949de3fe80649e273cb478993ad24ed1aae19486aaa77b32cc10e8ba6a4ef49dc57c53bba27a0f0a9dcd2bb03624d52671cce310814ede8e4856ea75f121c22e53a7a6ca15b29d2c5bf096616d29c2c14f176a429c1e185bd23924c540c184f50c1d4e0e8e48566a6cf045435e438b93b20e2c10f5355802a235299fd315241d287e3d08a1ea6734aec74c53158bce4c527cfcf9f043d4cae268879f0e894c263ca88a4a60f429c8e452e3858a4722970c1151c1717942b344cd899a0062655c06b1c1512867968f8313a631d461584a092eb37641e382ed0531128642091670942284c5528a6d14620ab45af44a1955229c451a82ad16c912665af8ae716d22c4493c8afc88670b1420043af92fa27144ba899324f225a21c5c2c5078907be3408683007d04b600c814d0b79045624c80fb025a4d0207dc0fb0e160ff40f7812d022a17d41c5849926110e2e07d870b07fa07bc27f847d025a04542de814d174e0fc42508499075e1c641c58832885b2d74572843316a90e2e3e1838b0859045638a8499086207bc07d870b025a35742f583fd09320454984452d87c22bea08ac1ef09fe03ec385915f07fa11f40968d5d0bd601b49938499075e117c2bc85bd0e72007c37487192526090c655928b0a5a1f0c62181150dae4a0c9958f82a5b310248064ebb95b208bc58147d79a362be2296c5bd029a1f5c2968ebb003114b629c852c8faf1f5c181933881f703ec096849924191b5e531832105721b5a07dd30701f53a7e74f8b22a56f19cc36840fb88d603ea1c5c285267103ee09681ef09fe11e424c85770fde1fb42f791c90b7e0ebc22f86e901f60e2c38c9137029e16c4980932705123be41e083cb26cd2f4e15d874a95572b8c1178b0c825b1c5409644a5969a3c2c58c412da5b212941d781ef0b5e04b45d392b725662aac97186e926aa1bfc38c8bd3267d4a6e5aa933b15c9453e4d18b0e97a7184420b91df13f231d4402837115aa3e8c5804aab87e22f4a252c1ef025a2e9c95b863b0c7a219c25080190f56453a219c433161d04b60f784ff25c6188c307818302fa060403392d9256e114400f801d0b5e18442df83af08be1ba431b863926aa3be425286ff0e32088409692e127062aaa096c5bf226e37642be8103250604b41b1929b16c62d745aa87891b914a6e7c18e2b13aa4a6c947535588da4ada971c46b256d4b6695b845503de16b49af92b2a56f07bc1d780fb09fe4adc385847ca56f13fc2d7913723924adc85383291e094ade193828907914ace31a863900314a3619087f2a50b2ccc8f8d0151699434e58385d516053bd69718b4883df1c540f743b1907e1e247c441ef8762114c2da83b108a600740f78ef50b76347c96c4ef58c6e3bd277dc40516353bd61d881ef08a611545ea846d0b76007477d80671a3e434c9a58611003e117c37486ff0e3247c41108ef5256d47c65928b6d07a24a128efd385107d11a6577820315b107be1d8846903dd3c4e40289d3185638ac4218789258107be1d884530b76051c0f791f1106d07be31b81ee885b10b490a46d7a27a0f02216c42d078107be95981ee89f3336458441ef8762114c22a8bd50b76051c68f8451075e477c38086d7064207bc89e83eb09f23c4c3d387df05ca3b9a5b9c37116e53c4e00c8309219907be22a83c103de0b8c78941ef803e07bc14c46d7a3be1c041d884530b76347c22a8bd508da051c1d7928d1da2477c1d884531a3e16ec0a3845517aa11b438083af251a18d400c87a7076a0ecc03682c10dae0bda946c01f04461154228928d00da13e49aa87a70fbe0b8c17283c10fde1b9a9aac01f00320a6412083c10fde4cd2946c45503de0c0c78982ca83df006486682b707821fbc0f79334a3bf0ec422985bb1a3e051c1d791df064211a4036913d07820a1415b90cd0031477e1d8845308aa2f54236845f0dd211ac38c92bd0c224edc65550cd8a3a14ac3ef4f8999b22c32789c28505de4a340364bd59a3e25749af80188b671fd44358e40877b0ef43a543b18e2a1c6486683af01f63e245ea85b30e161bfc1c586e909420ec22d9ca8f0b661aca1d8c3cb076238c48ad899312fa25a44b582031cba2712718c7f10b6638c21d8c45f1e2613cc8f993a51e2616cc30883b107920a34149874100da05fc9aa91df25ed43367c480fb075e39fc38c90cc9cff0c9c73f50cd81f60ebc86687ed0fe20f0c0a78f04a19b1bfc385849917aa3e2407d838b075e1ba422f90cd274b319c9aa50cd8c2243342d983fd078615ac3f78a76a19b456c68f874523b6264c4be89890f0e4e9a1d8c3290762264c4c48f2d219a1d1a789c5bb076a1d2a359c3270d65319e31e8329029e444497b4bd58e321c2c1c58f8901f6483c14685b7029a16d426886ff075e117c3748bd5078232fc2168c6697ab2ed45ea82c526aa1a347348f13002d4d564c9897d12d625d44b48f8304064d5284ec3090fbd3e2638c8f8901f64ebc7d885bb028e1bfc983870b07161ba441b861108be0f2c1f8806d08ea4af49d28afb16c62b945aa909d16b94e967c189d5191649fc7ce93a522ce1a9410193b195c21e245714f898e323e22942cb5916ce4ea45b64f89a60e)) (q (ReplayFast.packedGroup 6 0x164418f800891a30a34036400999162a7c374866b2806308c6288d89087a10e4440887d07a225347a48fad12822344051800909061b4412586a30e9e2c0499f828d1fe62e5c4e254058ed2132c2f385049b53274c61589db178636cc322866b0b2236a41c39400a2d3277c44989d518a20f948b48820a80318449f58b029b532a5433589db1786500c41e8da8a1e33144645875b21e24732234c6e90cd6276c5e1940313aa322c61188910e3a3cf42348afd00622cca234c6e90cd6276c5e19403280211a2a01c03b00721b42a00c9d31856164432281db18d6276c5e18db3171a3cb418f89d51916308c63a82ad15d54ffe2c38aba83b719ac4e98c2b13b62f0c6d9883d0336265c366803903b53cf654483811e7911a64e98c2b0dd2276c5e18db313aa322c6118c5118ea19ac5778a5d08d22a541c08fdd0d4a252441e82ac8d9f1c2c5a886cf15bd4fe67278b08a0732e9c9074e558bd221d444c46cf8dd239544e98c2b0d9d3956402837516111b3e59586e913b6274c5e18b8d0d9e4a549fe859127f2395481c53fd8f2a4fee20888409cab146472a53f98fce066c0cc88410d920d8458450398c8a29a4550898a8d9f2cac94a83870b221ba45508a690c8a1b3c81c53f7899614126c1c2ff1b0540e630893eb16111b3e4ed8bc30d9d36061f48d809cab145490986d28d9f20f40cd86cf0d9a08b40ed4da983361b340edc5151315074638586e924fe07440ed8b53207239549d189d5191603ec5ba8acb1c1616245a440fb8dd2117c6d480fa9fbf220404c85db037a193a72acae316b62d4c93f8b2f1fbe381472a53f5857233fa7efcfdf13a630ac5978b65108620fc3ca8cb9146a29c455489d51916314454f8f1314133624504503983b62d6c385927f20714fce64289cea7df0e1c18f50398dd240e45718fdf9fbe201281ccae31fbe18444ed8bc315c640e457186e9161a4fae4e98b8d13b62f0c11786d106be4f5e23f80f10af140e6374883d1b422c327efc37516193d26005822b09061b42789c4650eb61a8218fc22f06be06649eb41db83a21c2c0ed8ae116a20c7c729d2c11086305e4fc8c7506fd0c7e5a8927f0dd2164454989d5063e2d7c60b8b2d270e38162f488752071305e2f793e724112a4e402837516150c7e3a88a31154a322c62889ad0d5a32546568d3f055e07ec274816d11420164481895b04022f9c398879107a20a02100c511218d076e0e8870b24fe1ba43c48201063e076c4538e2a83b72a1452681db114f0dc456a41db8f12201461489d513b6274c5e18c2b1546284c69585150822066c03d88a911e2253c11a844b03b6250218fd27f070e1e241968591100a30a471589d513b6274c1178bc318562a8c5468a13033614544d6822b045e08b401c8789152622a447e894f1bea112c4a0831f00ae0a047ef444b8a2a112c241431f928623f418f42018e162b7c3c4927f0dd20e1c40289db17863c4a0e8c70b24fe1ba40e88819114e2aa45388a3516a62d6c57c8ae317ba080c1c0874f100a04544ea891b1c0a2cbc018c203070220144ea8c8b0d4a118c5ee84eb13b62f0c4488e5313be224c4e98c2b123600c43c982010826305a100c381114a26d43b0805323a20c4c1004c17990a1d844da89b9114a228404783df087100c61018381100a275464586a508c6276c5e188911ca60e0440289db17863d2c36686cf13a630ac4ea8e2b108214540cd8a93182e404c01848a78e16074493f86e9114e2b8457b8b5117ba080c1c0874f0eaa201408a89d5123638145968af715c20e045a882031e9138162f7856f106e03147024f49900a274c61589d51236322c5188a6d154a4fbc3c793eb1086104c7a480d107be0cea9f5c78f0f2220144ef889313a630ac2c8883d27d6023c30d8439168e0f2c2f48d46a7df20144e98c2b1c5621040cd841127dd4fc60cf8171038d4fbe308859127d618645a385e927db21d467c53eb94da2a949eb53e9861a2502453c78903a21c2c3748f9d0c22229c2f78e6127cf1f2c69cc1150acd229e7c189db1786354c4e98c2b14260b743c48f9d1546145401c889113aa26b448d8c8b1e5a49fc2c8928b1846229c5448ad315de2a4c4938f4b081234e447e89432026250418fc31f0012130439687330eaa4292453c2dd0336145401c8c81114e2a1456c88a500f6103c69c887d11e203446a88234914f320416e85151e7a10245ee8203114d4f968528732a74b179467c4949900a274c61589db178638ac36688411526110c4a48046a533080c3564f1395be368458448a795261a943a988fd1286110c85284c117b5222e453833a8ac326b46288cad274a2f9a08ecc390a82179467c91f70f96067c0b88115038e12a408e856883a31c2c374859103a112862b0833a83a33e0c4e98c2b13b62f0c4ea89ad18a2322c250927f25163c4c20493ad25824bc494c8db30d5a20f43a88d53154632b469f844309d20abc0e88be70e5e14544458280a7c72c743c48b1ea7c303842b7518fa31e08745d3904ca31f0b143b6867f042a42d4265918ea7bf37d458a53dd8c5216da9edc9b113f54f662de817721794f5e2c1898aa7ab05dc2de53b781d24eda9e9c3d7061e0e8a9e8c1bb11354f3e26e806ca79b140c2da53cb935a1cb29d0d3a116d54f262ea8b4ea78f47242db5279884a108c00a9278a78b) (ReplayFast.packedGroup 6 0x19ac6118f83179603ea7efd1c91f3b03a42b54a938cce05e47f4488b8896074400486e9022a4b847ce8ae116be3f7c0028af7163a080c1c088051c5627544e9878718a2246c615884308062a4c1f0888a9fbf2d1c08a8b751f4716245644f9d83a20024970811508961c2ca0786e918453cf62c48ab89847308c5088a4d150a2b9c56e858915722dd47c18f2d1f3a2b4c4ea8c750f261e541568c5121e2104c18f8ead1135308e3358fa31f063cb47ce89d513b6274c4ee87930f2a322c4488bc3185622346118f3d2806210c66c841316fe22944af8b111236314464590f1153e22047ef83e515e62084101816b06753e8e5ba837f13a630ac421840328163e8c4a4c9491631305e5ba8fe0952716fc8e48821051a0f2c65f444b83a20024a078611182e0744004940f08962d7c3088031168e2b841c38a93163a4df41e8900895270744004940f08961ba45708a9313aa31441c389d3185631d45188a6d154a4b0408e540f8ed2132c29e84750bda1412225c1d1001218442258c178ed647249e386e10ad5112e08a81d10012184401886e908962b9c56e8a85149a284460b85891f062dd455c4c1793aa276c4e98c5121e22f0c615831f1b664faa225cc1708960dfa9f9c589150125262c48abe889704540e880090c2200c4374844b129210249a74949870e19ac4ed8bc3280627546458c2313be224c63a884127e61e1c9bb8949000a4aac1568aec929318445ba92ad0b7e25229bbc095012e10f2956c5b71afe4f842b79145255925264ed8bc3281a19aca0189d51916308c4a491f79fc22d324a4cc5121e223dc9f58b1888970e1c4ef889313b622440e8870b0dd2112c04a80971e7a10f489e83210806501a225c3870dd2276c5e1940d0cd6500c4ea8c8b1846314463a89d303a2002430880310a9e0474201883d0336103c36685151152253c22588e10616501c89e8b11153e43c44a493eb203e080c579411d822a0744004861110821e1c729811d1afe2ed49078ff312fa0ab44df411d8b7e472414687470fe204741e588210931394e89e83210ace04768e4828d281e1d22018c5e5187233e48fb93771afe1f2c3e18171033e045408e81c70e7a15a406d804280131c2c004803115c2394c5a844a1a582210a0edc4a10d4900c6004870b03a2076c0188b2b1caa4a52a08d1f3173950160028b1a806339540189000a057005481540319caa1ba40189404a81f16c41e3540586fe274c6159404806319ac1bf89d513b6274c6458bc31856308ca01940f006126f63b384cb0a7a17cc2824031908619ac3b388190e3a00c44de53ef8996229e29e85048d9f42d441b41db80121c2c0ed8adf0dd20e1c40289d3185613e20edc0090d9e2b9c3748ad9150a293450888a7100a38ac4ea89d30f261e546288c2b063e076c42153379fa23d1a7a4c0b9069d1b3e7a4866b00121c2c0e886e906fe27544ed89d313ba322c6288bc3185622346119403281a503c3678b3316520c7c8788cb91086104c5bf88a512be3f7a367c87906fe0e1c71586cf0f0e01ac3b484cb0a7a4a1e94387df05c61d227a4c3871e911b3e33589db1786500c4ea8c8b1846274c615871d10864cdc54f86ce9e931c2c374880513b622440e880091e924fbaa05d13d0642501e1e183c1028e23429f7c6e9100a274c61593ef280b33645815401972e00829f7c6e90cd620144ed8bc3280627546458c230a82188438e93ef153e1b3c9f953ef8dd220142a08621266f276c5e1940d0cd6500c4ea8c8b1846274c615871d1972210c0ed86cfa81600c457e41db98a243c4504400983a21b3c0048e55271239540ed9001a66e2b620edc6e9070e201437481db20024e1e2078b02a00319aca0041db9caa501c0ed49bd8b0626f457941db9caa1d9c374858313b62f0c335940313aa322c61188190e3a00c45798583137a274c6158c6b03b526f6201840916320c846598eb3174d076e374858313b62f0ca06866b2806274c5c6859127de2c1a004c6cf03a21ba40048ae1165a2d7c54981db270d261e800884105a60b7412b41db870e076a310c769022a50120edc9d3171a30ac4ea8c51191619145968a3114da2a9438e86e90b22362418f8b0b2582210463589bd00ea3aa431087e703b6261a4dec9d3171a30ac4ea8c8b13161e5c21089bd0fce076e789888080131b3c0048ad915ce4cdc56c88a70c8a2a145268a110dd2164440289d31856276c5e18db313be224c4ea90f118a2362418f81db11422204635891116fe0c040c7843c863f1d741f1881e80131ba4004831f2822201218fc0090d9e0c7ca08c37511bd0c7e964831f281f2a54a03c58315390c7e4ea8c8b153e43c437489db1786503433594031846274c5c68c2b18a216449f58b2903b631ac18f8b06a7d7186430d8b7f110211a62ed83e510410026367837f0e161504367866b03a21ba44ea89db1916224407d8469065a5014a03800928160e1c9f5540d845a1e544cb540b88064d1c190913d078239fc1e1828d04421b841a753eb8cd618449f58b10a7e7277c44989d519164fcaa04c4ed0d4136a62c38ace80131ba40048da8a80f0e1c7a4c09701261ba44e2c25b045e2a32004c9d521e2274c61586e913b62f0c6d9866b280619142c881db108231ac3c3898b011e0e1c30889d50dd219ac4ed8bc32806277c44989d3171a))) (q (q (ReplayFast.packedGroup 6 0x26242688cbca84f053493493c7051a1aac1e383271311509684a923113120a4c355541d8bd64c5475a941d051a157c3cf87a10d5648c44c4814d28470c9c1e354219dfa20744f5941f98ea1c6495f541d851a157c7f986ab131130be3528c2f01dd506e186866b04060d9c49385591341506617683c2a82f0c3c4705139858e44e2a0ac9a71c6a0d7aa09c285078150464928358a4c317bc68988991062328c6cf817524c1424e00c9092a80b3ad43d08f28a7c31fb42bb45599916246c2ac8940a757006c0764d7d9afa4eaa9dcc8fb21494ebe8528d2ca70b47cc41c534b87e20a3499387f1078d4cf61e6837d086d4cee58c830f15e54cde54e898aa55b059c71b48d5a7c24ab43cf87a122f22352956c56f27c203a49a58eb51fd2132c26892ad13261a349dc53099dfe2bb2970c1fd0505002638c8008a53732045be908ea50f17643ad881c80631dac01852298c32186c7e8933710fa4c2442051738eba0f6440f514fa11e21f284ac68d2656425400b509b803e1a2c91450958f421cf27f4c68b09a611746b58f0c8417082c14582ca9fc31a2c26989e29e9323dc58e4e55864a3d226a0c4cb151d34e62658c4f830201b2541c0210baa26da4f0c403079122de1949385212a0052310c0a109961d2a2afc68b09a64cac50f812c889701b489e818106a1077e3c3884081430c848b9806c80630fac183828d042e0b2a004c03101421d9c00489e0806300244f0800908962c845b4870b01421d3c5aa8b5d0ed63ad4791815916422b9430881df1fbe00c400241df96d22cc45908dd3116e27942ee8c2b03bd112e004870b15ca2d547f4800916d202843a78ae50e162d545ae876b1d6a112c7ef8afb1fc22fba225c70b16ba2d545728b69089605643a7866b155a29d451c86e91662157c5a58d410baa308c4b289eb13ca27bc4408d95185622344b0940d197234e22afc623267d112e0a381590e9e19ac5568a7514721ba430893c716624cfc5a586190c363504611896513d622046ca940d16fd10b64b0862081431c2c0048b5d01424a6c5b140a1814204540048ae50e162d545ae89bd1caa10b42f788370d9e15bc57d817f189e01b41f88b20885b00243858b5d01423954572844b001202843858115137a2a0c57d8ae506f22d541018b3116ba2c3c9d0842d045e0c3487289251236157c19b4a83a16a1b3c4198ba70f860a347f98b971505395608a8e55207317bc2b34e5596aa2cc43088e55022a222c5a5861b0c322b945568a750dd240e45908b0f0cd608bc72789a3062a2494494879512822f0c4548545193e253c2415039a0720fc414686ab132639fc1938ff3078e053409140a1801202844f04fe9a67a2d8a4f0c9e115c93f865be8b8493c32d743858b5526762d8a050c70b001202845728b5515f6080c5b48b0f06ce2bec29689e09cd3053c194938518be0f2431c82930029378e34683271cd134e65bf8099011e193a634c32927092f2e4f582ad1413104450449e1955a29d451c8b0f274203bc48e82ac814300245b4870b022a2d545ae8ae501422dd47058acd1696278459092cb0c22222c2b3911b0ada472407093010d1a0a2c1088ff303ea1e8412249e1a81e394c3c3914e814300243858b5501422d724b2ca9f0eba2f2a050cb3115ca2784050844b9642112c77f40a195ca2da44a2866b0dd20c840508b4b0baa308c4b2940b00d6132c29e8c690f0e1e7c3d0883f26aa27dc0a68c511bc531a643c928692cb17545568a751472100c42189f913ee27f46ca8c51111a50346c48059110225943108793229d18865bf80990372193a050c5410c4244f4a0580a10c5218949aa93b905261a343458a838d56264a4f0cb69022a18444f084cb0a7a14142df888b0b7a04bc5418b2108120f4447b938f13ca1e1c496874904ee0e9a541ca8f029e264a4f0c61116d2251459881150cd62ab453a8a390dd227845a585d50c32186c4458c231a7222dca058c69150534e64a289f913ee3654628940d27d531a65568a7514721e1c3ca8b7f11020564036860f1fe62ed44c94c238eb63c4c5e5cb7d1a81278630880a1164222dc2ef85dd03be112e22589f883bf0f44204871d155a29d451c8c6b10821e540ef892503a1251654f8b7d063d077e645892f153e2284440890316fe06541d381df074922de59083d1104227ac225cd9903a3393c58740a1a27a0c840508bb51afe16d44c984d10d1a0a5450f83c7029a2352050d315051a2e5c35583c7132616c454740098e161ba40e8800908962b7c050874f0ece1dac75a8b571fbe2bd41c0811da1362012050c44b0e160744004940f014217bc72a86cf28225012050c70b08962b7c5a88a69154200242a781d10e3a1ba45ab92e1168a2f2c57a8381100a27544e989df18a2246c61588931d5a04747158cb910861e542098b7f170a0f8468d88b7128a17643af81ff05fe2acc19d89e1014119268e4920e823b1c2c374844b15be2f2c57a8381100a277c44989d3185627546288c7503a20024970800516362d145ab8a69154228b4a07811d170a346c20886490bb233b49f54bcb88961c2c00492e1022a2dd453f4a93851631a2445c68b09a64eba225c1d10012112c2f787671a71112e0e88009281e1ba4225888b0e9e1dac3e587cd1d6a47245498fdf17962b845af8f0915ed2f2e3858fdf0dd2) (ReplayFast.packedGroup 6 0x1f4e05086e91f062754628891b052e045400487d310ce26f45d393848fa702843748f8313aa314448d8297001221243e981470ffa214a42bcd6713e9214e004863710a52126004879d262a3b4c4248857179a49e442e4857801221243ce885700d2132c6a092730e921fc48c293c090af0024424806d028e214c42885ad280e1fc477048538012019462e927890931e743f687ef26561d1493c84f5280d0a5e004879d1fe60ad414b8867075e2f3442d885d0c7a21242d68b9890932e247dd8019002a46348ed8a0512d50ebe033879d0fda468c15d8b9e852f00241d782b50f3a3fcc11183fb1956212414b8bcd10b6217431e92b50032005454142978f3a3fcc03587ed10a64cac3a3929718e2134c42b82971a91212600483af19560ad41fd879d1fe6088c0359215050e2124729863b0c7a349c00c8d489ca735fc0328a8322ea3b3a424c79d0fda21249958c711afe16dc8a28d48875f1e74313886f0a82216c3ef87ed14d50ad6004879d1fe60a345cb87470e92134415a84030846109400a83ae856b1fb471880648143028415a8eb50be23e7215ac7190569188603393b6856b0284a0782b51fbe01b215ac0090c42028408a8b7523122754628940f0f3a3fcc72982b50ace16fc84e885d10b62f3498e863d23050ad63f682b52045462637492c4a13b16fc004879d1fe60454310909d05a2019431e8a4f230716b43459359002a259a84ec5bf001221449798b7712cf259c4df50238fda1fbc3a382b91b750286004879d0142395e3e58cff8c6e37ca14bc63d10c1028667f806700121e7472b87470142426c0348297204640c684a863d228a16da811d36f1ca9395e0508cff00ce426ca1587ed0d1a5074a17800899ff50ac67f941c9cab18dc2db4cff8e32028467f8b2b165a2c5456c837f13a62e347278b0299ff00243ce8115052e4fbc0368ff3014250ac31086e9286227546288cff26561d1c3a2929705760ae42698e55150726fc54189669cab395400a863d0b6d259e47b896690af215ca1385b699ff00243f6868b285d028614b942b00121e741908cff00d2019c0a3940b0142444421292fd052a4bdc26990308fa704543ce927300da1fb426593f725fa1f4c42e4cff852e0454004879d27de01b489e8ff3051a4e0ca00800928561e747f9828d07d64e0c5cb9022852f002414b862190ce460a225c0fd007d0a5ea158cab00121e7438c8297089618840c0818328661d1c67f839b06a11886655800924e6183c72b87ed09964622225c71919560024310909d1cae01a41cd844a9caf32ac004879d24e6183c3f6868d09961d248c28e6c852f1c64a15800924920a5a5c8c8f716310a5e655909b0f3a0a5c0c081831cae50cc3a38cff17220d3aa19c7f10d1a088498842979956426c3ce92730c1e0ffc3f8868d099608843a4834f052e0364042509d86424c44655879d24e6183c3f6853d1c824272a18c8050b060dc458352498e3250ac65586210642002498892730fda1a343459248a30b21448c285bca85f18dca16d30101fa15ea924c3211e0a03640a79248a8570024a14c86f0f3a189c6f95427a28a0eec21354259ab2284aa10c56b0ace078c861541f9592161c596541da7922b042c18ac4a79316242c38b28a0c341845795383851a1aaa99fc2eb03da091a95ec14f010d4a4e26591f2a5131dcc41b51ab9336276c9624ec3871a038c0e28ec2a307460c89351a5842e01b24f1c9e30c9140e68d591c89f473e8c5a34e0ba0962caa702c36b1a5d357e14a81f49a9f0df455d455f8fde39bc88d4417957e23dc56740098e3200243858b6b082e2ba45ac8b610cd61ba41c3880513aa322c07d90390abd35366cf8830882f1c6420b4a03815603522afc55f00124af220bc70b00122ba45b6855f16b22d843358b6b283e4afc1c389eb13aa322c48d80fb14062d3c20b858915a22dd457f83e104060cec0628cbd9a9e346a501ce0b2579209e8a692cc8f9b11fc64f46638ed23502310c22103d6079c310455f80121c2c5ac87cd104e2c941e58b6b0abe2bfc4908cbc8abf00242af87cd0cc642d43be81150ace157c0048e052511209e2af8009104e157c3e683f123e61df408a9382904f280c8968b4e8f9b157c4138009169e1f345018d130f9620da501cd4d16d5209e43a8d5e8f9b0024331cb6b0bde17a4934455f80121c2c5ac941f13d6198c3e68b6d079634fc5b388270c921dac2af8a031f0a2db2413cb6d079634fc5b38b35234a4a4c3a782c9104e4cfc9e4529396da0f2c69f8b671afe280e5da8989140642528d2cb6d07963e162df8820997b1c6457446638cc61f36385800916b22c945b08b6b0e322ba495f89d3171a393c58946638e1600245ac8b610cd6507c4f58cbd135e2db45b58a41156a1ba41ce94211dfa2d9ca0e8b85103e2bfc1f1816d06424a4c3e587cd2172469459a85b70b6a053425984f717ce1cc4036878d058e0d241a7836301ce20140e389d50cc6322c5a786ad0bb23e128d2cb6d16ce2d648d2865d169d4a4e3858009022a159c9494f8583a63e12949d41d0dd22cd438c855b252550865da8d7f13120a541938e7f078e06a40a38eb5212932f65b68b6b0b7e507447b8cbd1649507e385800916b2507c5b5541d96da2d64a108b6a997b50745a78cbd0ed619246a64cbda83a157ca139095284a)) (q (ReplayFast.packedGroup 6 0x42de1bd80cf134b26941564dbf86ca3112660cb1514422a5452e8b2b15de0c3c20485b7025e3304920892f122a1d6c3ae89f713e248a477f4d6da5fa39ca429c09900f20c02076c0b902e603b2252c5bf0b2235b44298b4d14ca2a7458c8b4f094a2e441e88409271e14644f28795125a36fc18a8b069b7f0e940ca898a9adb4bf43fc8b2d1ada4f046df8ff98726204a6b6c7f90b7e204c1b183911801214e3fc85bf25fa15ec2bb881301e211fc4298b25163635b46398aec9adb0d8c1c78ad716021bb4207822f282a327a429c7f925fa204c1b1857b01e216fc2c88d6d000a3fe4639839315fe3bd44294d6d8ff24bf44098577195646b489a855f090e340c85b84fb0c1e06049888d6d1fdd388e37686ac98e70d8c2c88ff918e62c8c9c683e113d624742c28abf0726292c711833298e73fe41b1800507264e14335885316da2c4c8068c729ff32c549db839327f1300658e8b5f16c22d1c9be8ac91ff23d22429c40910a62b3c7b98afc90a71024525938d07a227ac4f289f1123a238c615892d1126151c5098bfb10820e8c1d28de910a61e5481a8fe718014fe65998b3515822bbc9c680331ee94fde5998b3526d62b64560896718ee09429f7c36f20a14f9e5a28b29169e2bcc56e8b49160e1bb4a0d53d98a0613ec3f153d5a5fa36aa9e0c00516394ede0028b14a70b2c6c57a8b5916562d1456384091ee52e9e4388ccf174e48028ffd1ff10694e0e0fe9004a3c704bc8f1482593ca20929b7c2f1048d4d765918b3316da2d345678afd268e3dca771c6831dc54d460418087010a25f2991d35d16b14c7615f82c1069d350600a8d40a62b31dc72753079b360d7a97ec71500114a5e00e81028fab1f5458a52778a42466a939d16715fd49869478b58a4a32cbc3c48b34a4931e042f98830a47f2f3c9aa519b8b6a466c2de521592620e928edc31507a2374c202923ea33f23fc81a51898f06084c35e5185843a1af28c1cd2115f145d629284d6a13b2d6c5868e4f15c52a9e0458aa6a13705d40365005886e10e4167818920093006600813ca06300fc2bd502396063fa62c28abc9fbf13a4a044ef595ea19ac57b4e3f880a447a05ec0bd1c7e16f427a85b68a5314a48cf4ef19afe32ac2698d7f27b2426a736c48b0861395e97f911e87ff2e8415d83fe9cab49442bd4bb189962ec2729c7fd22d507460e88b5c9c4f219c9304d8f94de32ba6b3c42518d2020a004c70b0011356e0cf81712645305e9b5896693c713d42de4967962a3aec7958b0281432e9c3bf912a8013002431b8009014249da46ac4d111aa4f545c5456989a2278a050c009014215a4211842526aa1ea460b45698ad200244338064875f219c3ce8767075e216a46aceb5265515a6004856910de259a2b4c0a116ba15a45b48b3116420f445a585d5104227ac6cc871903a22b922b4c00900ca00243e1856910971ff473645698ad21ba40508b6916aa2c841e88d3f13e2224c62893a908be2d2c00488511096100c5b48b211ace2bec5ba8acd20a20e1438c8ae48ad300242b480648c430f44628892f1ba60e8c3a78a568ad3002431b80a116c6356c3e58b4b16d2268449d811500121e740508b2116ba2d5433586e90ffa39b42018569212a359c57d862111aa2dd47f491c9159a264c8288dff064a03841b19259042e291a6b3c925061e15ec58780f11c75356e5908b6918a223dc2df93e69a930c544a04a538702294a050c009014201926a0c017003225aa032c63700c9028600486370141319e3aa89ce98bb16bc98340a180121f0c0508c17977a1ff4736857b084645ac6e343558da20d544704bd59dea2d92541c35b01e215ea527c08b011a1ea4213886093eb007400f845b1c4d25f699180191ab5259e4b38eae8143028400484310c6e1ff44b4ccfb0af501963fe806512cf4c942b4c637056b06b46f540a181420024433886f056a15a44ea8c512592215e4ca937f24fa3bc477a42b5856a4f9a424d3f915bd0ad6050800910ce21bc2df82b50ad227546288995259115a643786e9100a50c495842b58142002443385bf056a15a44ea8c51132a21bc5a687cb022a305a2b4c7cb022a1ba44028b7524150ad600488670f96045443780a1056a275462885690ace4b244ca937f24fa374c3a88af91692223c5974569923631442df899516ae2c8c57e8a050e322b9a15ac6e90e323e0a14bc4231bc60212050c0090f3a395c004879d19fe002443380a1056a0fec14b81150f3a1c64424863b0c7a42541118857137a4d44a07808512ce01b406f856892cf0a1c90a48578c7a18ec8e485ad149e4d64345935090930a5ca0782b5022a00243ce88491afe16dc8a292d70add21260049277052e4724004886701420ad41fd87190f3a3fcc1119215050e16fc3748f8313aa314442592f312ce212471980149093045426885bd017215b215ac00910ce1c6414b80a100121ba47c18f2d056a27548e4920f1236319c4de863d212a25f44b58969137e0f8442b43af875e21224dec68b09a62f52429cbff0f890a5e38c82968fa7053c6c786aa852f028400486e91f062754628891b052e1f4c424cba717311f4e004879d19fe1ba400480a10fa621247c189d518a2246c14b811527de01b484d879d10de214c8188a8290a7051472a48498dd202843e985bf1f062754628938d18e1) (ReplayFast.packedGroup 6 0x50bc4105023881e50923ebc32720d108961129426894b207468d87d70ea22bd208cc717055650d438b82ab094a1fe4624932f28e6184408c84a18762128208cd0b713ee3144811840f2902161455d8119159d52065608b3315de0f845f954738aee15eca34848b28e54cbe3fc9443199611b499750b7965228a45328a9d169a2c1c5628af3081e0c3485b547f881e0d6aa3ec7d515822bbc66e8b14a8f7155419a547995820dbc58154779a5e2bbaa3ac299078951ce39c8e4b8b7a392c2db5471895a115468e546fa5d62a8aa36cb5b13462b8aa35c36506da2b4a697c3651a5d51a62bb857b08ae1ce42de546788e21ada6cecd9d108151967ec8820a8c716d42de81470c1d51862078ea719b22dfc9f5888113e206f41f2893ea8bf07dc353532b96da4b6c995545b8ea24192938c3191105198e190868d052a516c938879f002e05341e386632279515e0a787d328ae16f2995cb5f16ae2db457389a316214bde0a7842f002a4bdc1e1805b265551761e58dcea8b71e841499270a8b34fd411082c50d552ec65d8806ca8af132c89e54558ef239aaa29c67f064208546af545180ce08745f8544f8ef211dc717544d8e220e3c8dc544b864244f489f834b043a038c03653bd8cfe1db49de94498d7a045435c544785023f5aa22d0a70531510e3848a9a80230c341b280112451510631e943f884a217a6b3c4251acd0a5e14b8329029e44426b3c14d0d66022431e943b1acd3fe638d8ff8a877134c09642978f6a0a4c14b868b2253134c3a640a190e202848945437908620fc20187871bc548a6186840f06ca48a245bc089029a16dc2de84f51da632ac30783c7030222dca1b84d7003e0a62a1bc4d3052a020a799c3151e6550ae10d942aa3ff47fc5cc4a9b8cfe2a6a008c01121cd205e38b8816a85f155c19a4f4586ca03bc19a81fd1e894d2e33f876525751296438870909493b262a08ec8a63321f444e887b11d2032419a833906f20822985c40725d142de1f090b6a4ab012498c41578036055a908c6450169468638591a08eeb1dd49a54cff8d164c2a533c38d24a91b9e02d921080ff1eb467f868514ce2a5c3fe885b0c8201fc176874d257613dc03e917f0dcd503643a8ccf04d6480245bc14f116d4d4e3f69352802300e4008530d8de23c2288cc0972231399e88a8e66a3c30c3c9864157a3c2055a99bca65266d437601490dc92eb0c844ba5219864248628dfc06b237d50163758db2a1470c8485148d58c7623529f7c867149d4f9e376940c8daf01ac36b539d8aca4e72917c327245d499e3399266a32f007c8cb519d8c6e4672040c7fb0101026e187809a9c770c3471d537b8be24dea9eac06728090a5e3da8296a3bb0c3c8ee52f3a5e635fa908c2c924210cae3fd832a98231ffc6084f0f8d1a3c3a96cc39d25b1462634191888403138410052638c5a498a863c4e1218d2abe33e8aaea1bf114c86f405b8592016a987c095012e10fa808c76d202149262088795108943e63c6823325493ef63bb88309de3029c1414e03881237d47de92e8817f36b405f4d6da7ce2d1a252d0f90949330619a941712311296924877719dd02fe97e87f9180e35b49ea8e03226a1fe425292fd10d602fc6608b2316da4c3c6cd942e99834bf425287f91ada4f5405f886b0af603c47019135071e0e441b193ef198102fe77880be998333046b653efa4824fbc5928b1f16022b5c207822f260e284a9f7d1ad27de2d24a1d8d9b26894fbe2ea9437262b23dc0198ce4a483490459451ad969e2b448068b1315d24c548284e038ff215dc24384a525fa20346b6886b017e46b45918b33169a2bf45b692ab268e380a05fc57b0cfe1d943f986b9017e07a498051ad9ada33043fc857b01e246b41c992e720ee00149bf89f3160146b65259435235a50fc58c93ef158950fe2ea8585286e2afa8d6cb1514422a5452e8aef16061f548d65435a86a2cd2a17cb5f285e50f65888e4f15cd50ee5a3942f28732c1c7278adca86f2b2c3c4938ea86b3e6c5a7513b842a44eaa19c789139227dc42054318b0a2c62a17c21b071e50ae89d942784ea09c41828246902f0e4c40b53f788124fdaa0dc36506de2aea9afd35f0f6e1d2a9f7c3d11452299454e8af327de2d3aa0ac39113ad50265538862839706140d181caa80f101455e54018726275a5fec6ed17f921b62bd857710da33ea8d6c31506ca46b29fbc3d1061e42da252d3f709494fe63f187e10ed61eea9fbc87727a94fbe20490b6a78327c44498dd6a76f4dac9f78b02a72f161456344a5894a4bf46265385862a42cc7274f73862a414455e4c7386c60e3c1c8938527ed12962528d6d198231cc5a68a2914ca2a745948b19169e10241e88f7315e64cec00290b707262b127b9cb4f071e2c1c56e8e4f124a478c2db4cc18ff20d8c5af8b6126c24df47a48c0118a20e445258c45161531ce6b68c7316462ccc5ab8b6d268e330457e92ab1c073dcc1c98ace998319ac59187f9071e2c4457386ed1c9e08bc4948bc31c061b42639cd6d094a4e5c6608c7325ce16141c98ad098e717549c689eb1b321fe41b1857b01e231cc5768f5115d533066608b34a72f1fe41c885b70e7215ea9c2c5d5270a2c4c9cb8ae8a70b175447b89eb13e236644498ce5157a393c55c5241a7ee2c52914c8e3055946b61568d991c75)))) (q (q (q (ReplayFast.packedGroup 6 0x21ac4074fd98f462f7a032c86b00c93b8e3f8845c9c730f84771463b87c238e418683651fb115a631d87b309a215a42de868b25793b4e00a8019007938fe0e481792389379e33f9180996338fc8c64bcd81b615b25c1d14d01ce0e4481c839116ea0454409406580ca36aa4fac35b18ee48e242cc42710b206a42de89f51c9526de9cc8b1c931311cc0754865864a2fa23d8c7b1224118f63fb8b828a671ec43a642dfa65e1fdc05085330c7a1094a20925d05be2194a1e88b7829a109431e808918120c842db8de7195651d2299c0a1265e1fdc37e886b0b662f343d191ce825b0e4451f40a1a65e04b445b86870d121a14050814d03625112050d46301424cbc37e88b70d0a1a2434387f1025a18443fb8533029e515c04687a70fa626244db860900fa32c24dbc57301860d0c4094989987e3b4c9e2411b8cfa1fdc24794710afa204c08d804a8a6719f434486870a6649344db8989004225ac4df85d528b5518e6a5932ea8bb366469753dba7b61ccaa2bc42f181132c61758cb0a88b0224041832918112fae5f580169b9f373c41f5439a7ea0f1a45bc12d265e1fdc37e8ed1116e2fac31c8016a833103c58848b7a65e04b431c88b698d3024457e48b78fee1bf47688a5b18d2010400a88b7196131a63fb86fd1da200746344ed18a4e14ac36e4c69a47650ba604d4450791278e17482e50dbd22de17582ef0dbd04b699787f7181204b2198c9990d4e0cc447144c5851a1dac3a3412da65e1fdc050812d0d121a14a1c814f176a12442de8cab011a13146344491829e278c5da412da65e1bf467a932f0fee1bf42488327014204b445b8a5a9bcf3b4c2db4c3f80d23b42248d32f0dfa1fdc61f87a528321b742de8491257930fe050812d265e1fdc37e8a5b035a053445b85bd0652020c22b8c3e98d3183c14c81830d552f8614483c693c7278c6f348b7a65e513c45b4a5ba85e01f45f086de847f1cb49ed8840825b4cbc3fb86fd014231a4a1c8cf5287a0284634932f0dfa1fdc11f804114b6515c22b812d0b7a1e9c0a386df0c1e0b9428184fb0fb9010602080430dc5296e2da85b7029a50bc22b8042847f31a411f879b1d6a296c0a38c3aa8af0284655932f0dfa1fdc37186dd0f4e327414c814d289e3b4c1e2544f86422fa2a1ec327250150ee00c8017206150e63438689206148de57a830d161108fe6348c011a76006400b8043246e08fa8cbc489232d50be3718c9d0db9506629285210db9205e43b8816a6c31484253532fa20202fa959c6730e5d4aae3e986ab064e0212941c30d1e6132c61948cb0a4fb09dc17b52519086337c40f5241881e3c728f8d1370b6d46b648c80eea2b741dc35b84f700d90276186809ca16f023c21c50778d760b1c35b4ee3861a0d94a324c0197fa053463486b301052ff6044808b287502fe3fc80bf10d601944064ba7a4a22cb21a0ca3514e22aa444d4119945a29a4550889a817f046405f861106822e9c6008bfc98e72db46828d9b1e012ff638a87f900c62ff44098363248247c46398d6da35a2c92639cbfd06c649048f88f0113f236646398d5da8722c62639cc7325a53416a1e8b2298032fbc1a04bfd95c22b249b0838518012fbe3fc8c488683046405f86111b5a0d0423292ab25ce001483b8ad71602443c78044658e2e0aaa1a0d43526ba42dc78089f713fe3144449938d0baa51f208cc71502321fe4050881308ca0c8489a83910fe60d04a38848b090e1294a398d7d26561a3c3088639002e07ac5f783cb227a14f4258845f24fa2d845748b6716b21bb49d44bef86424e440a387d2894b0c843f987d70086053ca2b86390ae6005406183430fa50d061c883210ff219fc771868128e63c1431a8639029e00543e9913d0682513a232c7f90e2a204c0508119072a11945f7932b1ada34145fe8611094227dc62884a51dee2caa252c5d509492ff63fc8715102602846ae857b0aee046c2458487096214f426b946297df028438a87f903de18d431c8bef01763c14340846d1eed02ee34180ba97df0ca40a780fd002a030c06b8caf0fa63b4c219915b1b4638ba3e9d419078d07be2bd857701fa121c0f780bb1e0911963fc8715102604641ca80a106c64cbc3eb888b0c2218d431c851f1e0a0ca40a780fd0fe615f4061866908fe03142328b6115d22bfc5898b5904062ff2232ce6908061c7423287d317de1754869884315b2443c577451f8d16134c95987a10a3d2fbe734801508060a4c421945d0d55222e6ae857b1116112a232cb3316be28f457e8ae715622c449418b57061a08bc23290e7124a322c48d8bef1eb22acc7d354278fc61f641748308a60b17d46514f9b9e0a03f42be47d3960e2b749828af28233046459a8b4f0e2e3e6a08cc7d302321fe438b8c31055632a44389473216e184480a9427165a2c0c1d8840f2901509e93f85d5272e3fa4834906525ef1d4457c47d38ff21c5c61882ab0fae32a443890b7202a1f4c30886350c7239f47348329029e005420182ed078e210c1e589f718a220842ea948121a539f678281031cf91f4ea349301176a3b4c3e95015a02a2cca3e9c57b28d24c040808e6906521f4c97b82ed0d553e6e1558f9aa4fb2f544f28c2b09412f56410881f17aa1d4493e502396be2d345678b1116ca06fc1b79022a0d30c341f0840f06ca3114628891b1282) (ReplayFast.packedGroup 6 0xe341a44569871a50aa248cefb161110c631b806508624cbc3dc8bde886310c4032856916622d2c5b485d50c6e1ff44cf8423164223dc4f8889313ca24b44f58d9907a20bd46f9840301122c3c18a83a51bae04bc56685b7176a4bcc248934b1a064bf40e88ae50092222c25887cf21292ed6a4b85bc933f1eac43144318c6e019421887b5109637cc248934b133e2e565418583168e2c1c5118b4495072cb45818b2b14471bac97f499f80ca52ac95c84310f6a15a431b884b08062754628892f14462a0c2c1899f160d2a0e0328b03133f0c544cf4a2393a62e343da884b08061ff4588831506e22a0a248c68509221f2c95d499f87a2402a4bec67d172915a631b8568928f085c1a74569933e15a2218d4ab011a18dc21848d59f162bda42cc3011ead1ec658c8405160d10c63fe84310af6121c6fc46b1809250aa324cbf1043201b22b4c7ab0012219c2b482e70fb64c1473045698f562f62219c6850e0a1ec21cbc76d26ce404214bc3e302310546a318b1882030be493e40bd8e0e4932032c0650c4e21bc9d24065852e472405e879d0be23ad47f98fe102a218dca078e2702020e5c0328083228a0c9407080c3035a218c3f683ff0e8e1edc6db4065817a1e7403294a5052e47242f88eb50c923fcc7f0815125d90e5e08080bd0f3a0194a528297239217c475a86491fe63f840a8940f1c4e359ca4e83971da6010c2b284ac82030a5c8e480bd0f3a17c475a8ff31fc218dc21980830ffa04042bd4433817a0194a52863702a20a5c219879d239217c475a86491fe63f842df8569002a40c2324c53709a252022b4c79d1c4e1fb446a874719623eec8c68d2704ee4782219d1c90f3a17c475a8ff31c4e01942b486491ace0a348e787ed0fe20174769874910c616c493c83c7060e10cc1374297817a2e2c0a886370f3a521c7678d7f002e4b720a8c63700ca529405e940f0f3a022414b85f123923ad40a88fe1060642543f687dd1c0215ec24b93a6852f18dc2db80bd052e02246074491811202343fd925d0d0a296a0a8ceb526e5052e3e882e30e8d02f631b915b0c6e02f4a4785f1239217b40a8846b0aca0e5c0a5829d0f561ea42de919b1ab6049424d919c85374754402414b8c6e02f4a4785f1239217b40a8846b0aca0e5c03294a5029614dc55388630fde46f498e87dc829718dc05e948f0be247242f6815108d615941cb8065294a392c2488089255e1ac40a5819f0106218c70d832304224d4c14d834e892311ac6fc8e4b0aca17b48e485f1039238a44be8125237a0c0c25187dc872f0194190913d14c64484a48834b042e08440a781c9073600f401f812482a302f45ba8150817b02f423c86371c4e0194248939d072e1e8c14e87ab0f5216d42de919b1ab616fc5118151099b0124092439782a202f426685f109224e74235863700ca216443192af154e37e41cb4859817a17c42df8491273a11ac23c863700ca529471387fb1446012442c808b0a6e0e5c93b84ae90b3392c6fc8397033e0492248c0bd0c6e216414e87ab0f5216f4248814d1db9216605e847500ca18dc26685f10aca2ed4963884b0846394c6e344cd8c6e251c05ec0bd02a318dc8ad40bd8ace17b48e485f1099a18dc03294a5017a32bc1099077179a1a049a840bd8ace16fc26680bd0c6e0194a528e2702a21e8c3d48a23009212c43e387fd10b2217a0a8c5670bda17c42df84cd017a18dc03294a51c4e05443588a2320f6212c0d48e15a92a16f20a8c97d02a22f3470a44cd817a18dc03294a5099a17b4a569361029a10945da85bd226e217ca4a87c7094d52b6248814f02a216f29b0c637017a394c76ec019002e4c025dac14d084a44dc43144cd8b6a16dc5da814d099a054400b84d700863b4c29e8edc82a314dc9b040bd80ca18dc04680890ace17c4a558151003a02f472592d7258f0e5c8adc7fd28e50e5e0e4839682a352ac2b385ed0be20224046863700ca529470a84d708b6456c03294a50f5602342b385ed011218dca558e1509ae17c40a89495295a16fc7138a2320f6040c6134a23a58e288aa56c7fb1d2552ae3d584231095288ea038a22a953125c3ee54a7809209baa52c6ff0011288e57d8b2116aa2d745118ae4a9471e8c37f8608a58f47547c192c713a90e5e92a8397024d528691b93289093212458d49059632241455f51bd80b646f2a4fc1f714c552762b48d670029526e3fe8d56a933022c2688e1487330e641364b71a5aa2dc457d52058e264812a4bd4950aed251e4a385b4a92b148422b8e4a9fc708547f154938fda217aa48c425029a429aa47c6370b6a159c4a3ce531b4524de49b8947218d52361908c5ca9172d943368b56a913359c9aa4649898a1922a43cd7f0b6a16dc26581411d6a4512a42c67f20ed15a63d984d117da15a29bad3750751520e3f483a4a9031d2415b87dca8fb0c1c10b827484271a0c10986b8a3730e348dc547596ae2bf45ee8ae6a8d3052c7255039892a15da358c7fb011640e208ac6b102294b1e48d8c51132a4b1c5ab54639c9a2c1a78dc3271e35516e33e847301761fcc1948040a80f2d8c5aa875116d14ca65ab917b26514f16a038abea733122425352bda186159a6fcd19b09ae392c0348df8a49b08f430451c5837a10e2890c32114c60fac15c83c6a073218c0d48e4b0b7a115c749480f8fea)) (q (ReplayFast.packedGroup 6 0x311455e4f43907640348284f1996da18545a0498d931a3362618cf1916d9267e37e87f71862267a736d0d3162130366158d8a97ab1a1c5ea499f8b7e267c37e87f71396446c2b580e125023c125eac45121b1267e6a586210b7e019443591ff22b518867a184178dfa018c99b8417202a39b46a5915b21ae1bf40318621157a2b045638ac30c2a362c2a18da513ee1d3c3a8893526e62b2a310d0d70c42161458146218dfa1fdc2c28b2b164e36943a88c0d165d105e99b86fd1a96435c03189cb05be1884432899f13d6105c4ca93a4933f40545ea899f25a5219637e87f71f821a1477288650085267e8038b13133e2b42803cd99201a36e41e888f7264a4c5468789e5062a3d445248a81185624b4785819918d6401a5eacac1166a51e498a8b148c431bf416f900d266e352c86b806326fe4e9c8699391062a24ec1e88c5117aa1a143cd8620a74f4cdc37e806320294e962c28b32a72317549db8ac0a66f1bf43fb8d4b21ae018c5148a65153a2d3c56e8ac5160e2ca45a28b4d06de103c9c8859105be2c6418a83d1266e17749d28931127a27e41d28d831e0231ac0ca900aa74b2c1c58c8315158a0dbc6cc907119614cde583831506de1b7c785938f13d614646cc90e91d524cda9c8c6fd0fee352c583840f169a435c5a2915b0dbe279461588410f0e046c80b46df97222074656874f16921a143cd8d3b0dbe2f343a353738b461a143cd8a26a6cf05dca1c534f878e0f040d48122a01b403496c934e9e3b3c745884efd9dfa2db29a8cb3916821d4459e52fd881e2c1286bcc9121ae08547e287bf8f7e27a286bd351092619f437e87f71c524bf486b536194de01b29a9d2d91e55435e33e90d71c514d4637e867d0fee2194020482387a2208a992cb0716262c4455e931516014c161f683bea5fb39243df90a0a4fb18b432e4ff7861a3fda833d0a71a660f0a0e4c17b033e0722625ccd9081e51744fc48079496201c3088c8701e249f49c685bf0ad6419c0628c4b258e4b76583921b8c2a2c12625d21b18964b7293ec9eb24fa27c2403c807018a15ac2df8cdea5e72db45a68acf16222bf459192c71ee94bb60d785769f1b2bfc5898f1716d9201e5258807127a4b1c48e8aeb1f1a2c02403cf0113f2247496e9347100d4b7652587c507c20cd2963c939185624f46cc8f011f0251fa951c7d328ad49f66cc889324353fde1e68ff71a4549e68f992779e360f0a903d207160d486e525921aa49b1f4c217523f9bea4d3c420521ba3e251fc903caeb157a3dd458051f195e62c1c2078d2e97c30c9c5f051cf8e2e21c46d5519d8d0a1e6c262921ca33708740364f1b86523c6a8c6c91d166a02745894827904e2d3a8adcd7116822d342e08b32a28b18ac90d5137906620c41f8826aa21b19ec4a0410b821610e24d2c3e1134942c602d9206a06311d42b8500b886e10e417e93d09cd701b462c8e6a9fe7140c3034f57891618fc7004f53803e083489d8cf7002e122c68e432f99161ab40fe8c8118a219b46568d3f1fbe0cbc1f489411df7227476390469af319f46bc4b93815205a45c94ee781d240ba76ec1830ad53b4e38791b09d9f150c5a14eaf81fa488c91d8ee69c7721cc646ce87265d21ce439838f07263232439c8731685323657f8b13061a2b4459a87f901422c941e68d1912322e3471d80f1191a50d2439c7f918622c4c1c98363101a2bfc1868b3515a2033c7368b4f10e62db41f085cb28c939b68588ad099bf3c0466f938c90db18b44364e6387c2103c68d82ad221a27c2713c32d271935fe6cc82ac9ab72c8404d8afa985b19f475f418d881e30b497f418b831a062c1ad4c0f85021cc2168c36f15990196168942900c929ae3b58a6b0fb52fb610e86b89097428454446278df64282294c9c92821056e0c4815b1cc50b46032862705a22fb442585291be5212e168884b00ca189c3fe8eaf1ab6303a5f6c2d100ca2fb49928eae99d71d5c3ac889c9303006400a80171301309e39383a297db01943138425029a51048f885e70b6d255e47f8957275d2e2e10a86b8916f250467583589097019431382d10c6f3abc17a8df28c1f1fec3dc885a85a321bc032c63705a201947ec932e8863247407743afa6224e42168c637075e212c45b84310ffa019416887b309a2317c5c59499028a32ac30793cd230d10c62188d7f26aa2d2c0328b31075e2da42ea88b716421ff431b8b0f11ee27c46ab88931bae2b324c9cf5301a5212e45b8637109635fc58784311afe4d545a5806516620ebc5b485d5116e2c844c98c2701fe2b344cfd3c111ed264e6bf88b716420c5431b8b4b00ca2cc41d78b690baa23dc1e8840513ca24b41d2812f1c290ebe31b83af0c6e264c3fe8bce932735fc31b87fd08624d546ad8bd0916f267c6bf87fd086222dca4487b309a2317c1688bed028e053c1dd8e27132522de4cf87fd0c6e45ac6bf84310c6e019445b9354933f35fc3fe84310c6e219c4cf4e4b829a392a730c77b0fb938a633e86f50db9389e75a8b96909714a4553884a9aff39b46bf4df9a8ee2c0a6bfc63708621ff4607806529365072195c23b0655359e9c992a29abb35745a34d5b835a06a470a8c2699632c1c3d8835a981f0054a1d48b7829a22dc00f8e4a97b31e744314bcd83da0902523c689148d2ed615c8298933f510491f488b8436) (ReplayFast.packedGroup 6 0x447e437862d10c119560248654a23b150c716509389fe41560c1860a9ea7121c7a94bc5924e2f144c0503b83fa001c6a8833302d240ea192c91713c901061c680490e26086c8dc913b285633f43f7832508da0102815c1b11aad408e07f8c049f77190431f80149cd300dc01c8e0914a90b8641f82e11085395e3898ca49c8719fc3b688310d6e371e27f8cee9b4f20d42ff8fc69b232b6c5028b3888b71d245d087df08b614e426a48499b32238c335884890e32a9c42e852b10bd02164388084875f023426a40878ace15ac28086e0810b0fbc41a8087010a01942f780a0810f0fbc41988350a0635cc190801b010e3f1c03690a3017246fa043c06703023fba042c3ef106620d42818d730642415415e8e5b00da0ebc0c081e71fdd020e0438085010600526bec32107de47d48a34d7386420fbc4198835182a31643c18177262208544ba46378c5a18da6a0c6f125310f9e3ac83e7103d349e2ee8c698eae20724c0c375045e281a4b5c5a909ca2072372c37d055919562a08719095d12d64208f632215116618791fc80bb184477540438a86238201ec5f9113100662078365061a269200bced313ad005600c8015002e00843fc8f0480434d54634801700320054021803d1b8e017425a80210b06424c37293010dfe1c2c38c896b0c22498c22c847d07fa40ac034911f0caa0dd471544b5802e006400a80431b8e49d402e93550032005c00a8009096a4c0478287fd0c8512d600b8019002a010c01e84b512d7150425444b588b231a400b8019002a371c22f90df096a1b94980870b0e321844931911f12d640ac78f822f100a38ac70e89d50f0e260464587450e9e473225ac4591a4e005c00c8015008600f46e384b50af1349e86f914d1f7631a400b8019002a371c37293010c22498c88f856b06d6039471586558f0e1e247868980896b19546c8405da6aa005c00c8015008600f46e3805d095a12bc2a090930b064c04693802108b211e42be87fd096931a600b8019002a010c01e86e91a8211646b98c6926a935ce00b8019002a010c6e387f90af935063748017003200540218dc700ba349e37287ff0dc531a63758d41095a12bc23c85410042160c84949bf8a821bfc257498d8eee2e623e6c067051a468a355c7ed0ee245c225ad23126aa006400b801512d61bac72b911f0c2235ca1d8c38f147d03ee23f857881d74a1407587cd0dfa28fc4c6911d0ad503ae3fc8c4901d62d343fc8acf037e2c441b78b6d081e2ac451e8afd25e60c341ce87091ce60e54124932516be03ec6cc8c691a5e08c411980f1190e184425a8b6525b6408c1d88673188a0f741ef89ff135a224c21e83011212242c47d9447110112d63848de681f72d7c57e87f9159e2c44207893d13f23b546c58a1307962d045b28d270d5503ae0758b5f264a3a1a075c7f91ff22d5c33586c116222bf41868365169a2db42078acf037e4bcc1ce8da7044e08c411984b51c862d948118d7d142631141e580eb13fe322c5bb845101f6224c4df843d064e126c17c87f303d609ba25ac30d06ca2db42078ab114f228f45a08f191b1631144a08c4b17e624d40578ec701ea0f741ef88cb1152227409d85c3096a169a721c7d716ae19ac3608b1115fa0c341b2840f1a4e1aac1e58c3f238610e449e8999123a366419a8d2f018a03c42b6926d0afa03ec24d806d058209ba693ce5f0c723002355cb7709161f5c69382930d5639f26d3cb1115fa0d945a692f3159e2db42078c691b3224f44fc8ed51b16284c1e58b4116ca1f5c5bb8487137e1aac73482931cbe10ba5bbc5770afa18e431a87391b8e34343e947cd8ff21f34432c3951b891f363e6870916ed1f365af87f916ae4cac3e683210fae3b7c43289bf01c231ce721856c96ef4604340868308f22ddc4df47cd95ce1bb4588822f18e634143088929241a2f0c3e648658ff244f43eb8865137d26365a687f910262b3c2df8b6d16224c940258e111b4e1844297898d1e054c9637e8b11071e2bf46268b6d180a3844078861118954bce5888afd061a4bca88ed11d01c20e52741c5f71d054bd665180e91f7d3d4e024838d01fe03f47a9804297d72cd42ea8b6c807f03fc07e8beb007d4bb63ff8573035e50ba969ced1285e06bc93a528187963dc28ffc7f919d1469e1918d0d24764bb28a4c9f91b3236541af8c190da944968d38f20a1b31fbc0749124a1a713fc1a793110aca181a828c7ef2775405632e866502fa071a3c5c4bd0f161cb2803cc5510092f4e02d81830d162f4a7b9c05b03061a2c35e8bd389fe114c5e9806c9e8711cc2b7805b0d793bbe54c806515693b6e31c85769c8713fc2b54db7a1323b6a20bcd4b0dfa105c6db8c4d169d36de6c28417147e44d44cf90d71b6e390c5ac81bf1dde263c62888f7195a2c947b98b669ddf193c2978da69b6f28fc1c884171c862b4220bc4171b0b184470848658642006c0708db70ada15ac7f784ff0dbf019c30544178dbe28fc1c788191076105c648913507220d8c6a586fd0fee369c708848f180a447429b87c70c1206bc97a807d0c86523443289e51e8630ac77746df947e0e3c4cf8d4b21ae1bf43fb8b45160e1b7c70889e50c2236127b9c685289d36dea2c8db690cb267c86b86fd0fee20744ca874f1f821a143cd914910c93d0e41d900d13e231444498f731e86))) (q (q (ReplayFast.packedGroup 6 0x4f4aa22c21301b5402e1c2900a9aff0d946bf53ed903253426b3cd67163927d618689f49727009c5c94827904e2daa7fbc3651fed2f5600f8bd4978b1bbc5e2478b8ce61e2a0a5c2e902954c160a494449b0f0c8ca6a43bf864e0efa310c5f927d90ec6190930482a70ec431040e18f5a361a041c0e10105050e0a180828293052404140d781ae020a06dc0db0105036606c8082829f053c04140c18182020a05cc0b90105028e0518082803b00740a9401b8036054a081c01b020553c65608ac31ee22b3aa77c587159153b63fe857ca9d706d432f54e981ca17ec67954e79e36332aa72c7111bcd538e0bd817120415066a0c8b6ca9c31f1457554df8fea53767dd943fa87e0052a6dc1b5087d53665a681bf159d535e2029202a9ab08540fa54d396662c9c58a8ac124062ca276bc38f1dad49ae9358b2ca9a3374c9bf54cf97d62d3aa66c005160105160a28082a99744ec06e834aa73311b49cc409f802a1ebc04f4d7d8302396c2f780e1057235f2436c7f510d950462e29410a9930c3433583670dda3e627edc22f06ce1bb47ed54c7921a38da6efc36d1bbd3e5e335822f06da20844f589f1133236544498a9f1b42327c21c84370a2e06f47cb4d7f9afe4392a34c36d061a51a2865d0cb067553166cd8bb2a9871e5c1f88ba51cb620c23cbc8350c063f1a03bc07500ee1e5aa34c203237d46b6186820311c246b27fdc30d04063fea6efc3e1061a377a911c703180a18f407ec0fd2445329e6538332a37f0ab41f08ec099331fdc381848f19321b8c3c391be94b706c452d541b823618f29aed1c90ace15ac86184750dc14b8e07390d09eff2d1c7bf8b4ea40f0e3c5c180e7229a1fbc96192e306993a1e7408aa30c2211fc9064c8da462182242bd41b157a0dec57547c5881e2bfa132c2650f8a1e9c3d2885692b32bfc77e8b848f8b2564132ce870e0a1f1413288570c790996246860904ca2fde29b84ae90af530ca3480148f8b08f490f40a181420e4c646463d92b23262050d32f014218f490f86392461028603280a1265e53148068a4b0e0a1fdc6d68227180e50d49ae885713d627c46cc8893240e2fdc3e24e3b80ca38eaa34c639003a022ca3454c587624cba867d0cf0af5530e343868901053cde2498e92993705fc162834707f1183e79b8c9b0c1e109400a512b878e1f4c14c4783a3de396c3c1912a85e30bc412254c18f3a52fe3168df2a97b0c34731c3791cc552ee31f87a91be51ece3d987b5002939f600f801d0ff2121c2bb857d035e39f2a5cc6151d0152de11d8c10a96b184c2d151ed897a47b2a59c00515ad52c62028f60a64b4c9459347d58faa2cd222dc2bb0582116a6a6cd130bf235347df54af811602243dd54ad88122c5a061c0c3010552ae521863117a1407680e8af4a94b21740d8885aa93b2c941878afe9d9f3b3c59a52e588324b92424ca4b123a21244db4dc79b8e20c29b9c2f305ca1f6a4acc703091e18f4295937284031444140890312b201ec30f8200a8ab1c2ca2a549b95c61d4456f549988e61af2a4bc7871af5351e2fc8d469fe720d47f98832a09f038c827512fa25e168aa4ac47100d9524618487dca91352241fa83f718b23b32a44c86929113b361358ecca91f434c41b548d93761d8aa44c833106a1e0c13540dd81ba020a319c78317d918c63188632a89b1fb43f7944ca5571fe49464f5f8cfe1d947af46338c660052194d2ab0fa607c41948082a9031abc2b7498996b2262419687f92901262619687f916b250043eb8ccb0652262404154818cfe1f5c6658f77065211cc0415477a8b63ddaa31c79f0f420052230c87f08c222021ccc7190731517619083c69ec30c548598f2a9e0b3d844fb44a58e8e14943a5442b894a10aa5f4c68517d112963fc832105261f4c1e082f50e723c141a784a506954cae3a3874d09ee1352252c08d06421f5c3f9857d04424cac34584a500d613547944f0586421f4c3fc80b91dbe1f5c782442b8ff20c84a3193f5052a0d3c3f9868b01064d9405c83c328ba10ac00a545d8ff2022ca2e842ea8c71fe41e083c7287206a439c801528bb18fc2bd5459a5063362a27c85b10ba3904a23c1b10029510689e834318e550ee27f856c9dbb039476e5439878e0f040d4842ea8530e4c74354238e2e36aa7d5cfab166d507621284230029504630a8dca81bf037c04153d196c22c4c5748e4f16494f3623986baa0430a54a11441b8f2a106c4204f8f8b8a408474746758cea3e3a9ddc47924094ede24493af88d6129a9d3cb6916d64e3c59053918d0e124c9a0862b26e50efe0358289227a0efa9b9d27525da4d02912d19524494d5635c86b7043a11ec03651a781d217ec2b54dff8ffe19f46168dff234d02de3ff848f0afa4d040d780b724461bfc91d5349a83a4d2205bc48f0ffe4d042be81af003a02dc99b86ff246248ec68e8609009609941309258a66f19f437c923aa6570b1c110523b9da250ba8d3d1a724751cd634284f722fe1cd2992c615165148ee3ff8323247615f2980c5010a06159a39ac7350db94bce3cd8685202d3d569a98f551ba54a160a085baa4db172c59a526399ea00524e3c9c704dd48c63d387a5002947f62468f0693872dfc4578881138643c43cb506d8d0a41b28fac63f0c82123c05e80148733529c1cc51bf844e36728b8c7a3202d) (ReplayFast.packedGroup 6 0xc1c21e919529d5071e17286eb16a6206478e8d2b13ee31443748541238e446c41d81c7275e10bc00a862b228a45b432f8e830e7216fc8288994a75f33c417286eb154254cc5a9875901424a3c4019241127e220448588191e3a34ac4ff88930dde4754374883b0e9e0b3418283010fba10dc79082ef07964d3ca9a4efb8c8a153c77d51c7890e4eba868c6450a9e01248688efba2f64bdc5a9875901424a3c5508a6905ca49fc678953310323c749209521245235ec49f82311df54346073838d28fa487270dc819100a0d8ca89838906fa1c64a8892f71c36012407391c728fa43448ca914ca9bf54648b1c62d0ffa21bc4b4c9691c0142de20990b6a2a7206478e92411f922082882d163104141ee43585b32976537a811c46529353cde243846b20f53aae3ac8e811426422c5514ce7814249fc172940319e254cca8e951724ce2d4a630d19519f1183e2a091528a73174475542e58142549a04ec30d18c20272050c8191e3a02843d18efd0f0e0b94a03840f108214e497b83e1221e2fcca4d94292a2114e640c82e5082e501a050c81905ca501c78e80a11dfa183c43b951919ce4d442e28d8b13ee314468d853899cf206417294070dfa1fdc673881304ca105c1ca4ce790320b94a03860f10ee54640508efd24823c7437e87f72852204ca4d839125ee0014887899f1b16210c9a886111e6e4834a1e814f1c2922de60689e48c1f20641728c91280d14e620b92f68143206417294070dfa1fdc3a7806510d64d443ec85392a3214744cf80a125ee203c67388b72a21147643587f70c1e1474a2748b786c62064a6b8f1c8a732064a9682e590323c74811951905ca3bf43d187fb2a7654d420290232a3220641728efd0f461feca9d953507a23c7418a806526a20dc429c893d1276366463a8c51125e4bfc4ca83a50dd2166445b4539aa3254eca9a83710a721ba440289d3171a44146aa553b90de3904318885a8a7321bc3a787db0fb20be429c8f21289e54d249fc3e5108235ec4ff8167127d0b96811951910323c743a7953b13f231d497f86e905ca18ac70842e58a82123c708862f246200543ee82e50c1154f6180843caa774904420878710323c7466c95398c2254de8ec9016a0471624a9b9511204648c2a9bc5891d7a5442a9acb1f0ea22c6aa99c75b0eae2d4aa98c62b0c5e0052a97d23100fa1822a96cd4b280d54ae681865caa5318e431a80149d971f6c76587ba81431c5462680a0aa4f2d443a88b5a8143028419686450009028640c839d2a523bf4a939351100e0282a94c81900ca4d44a93c4652a4e0deca8855278ff217141eb830f073a5194a939515019e3fe4a885527903239444038efcaa4b2064a8991d5200d1fd6400846529362064a038b511e3a1fd4117839125ee5484a91ce511df9548640c8f1d154228b453492411afd1fd640c94072a423bf443587f51021548640c940725161ba4739551f8ff2371293ac005133d443618b910c81fb1ffc93a857701fe03f491d403f892612543ff803eaa3354645a2551daa362d4c3ae8340aa371d643a88118aa331d445a455178ea21d74554889b16b5545659787511655544ea8a951315cd5456a4d951386da3c7297bd2f715e954465658751158d543e3188860aa1b54340d3801aaa1b4e040d3801caa170c1c8a955098ef637f265cc0ab1bc90d5e65c879306ad00f643a803c8df71bec004550786d60c342104ea1861a0dac1f48ea1200d541620786e49c4f187c209884299d30f847b8499f99d2352ca828dad16464e2c5769507157e267c58c8e2713e2224c76a8e512019541e674942915ae54145768b01133e28745488a591b5a2c8c6ef94bd16362c9437b8c4caa0b33a46d6841716454dfe7728082933f33a46a58b01163236b459185c5162e0194592937f162a33a44cf8aed0b7e28745488a590ad6031400c54ff88a6159aa7bc1e5043d4dfe2a794f70c8a36b49bf54f58e0618f2a18c48f0c464d02674cce90e1e53fc9978b17162a36b4a7a8b230b9650c47288b2500c6337aa18d4ff162a2afca188ce92a071fe4a80c709180d53fe6748709189a540456b8b012a062bb41b6900d164a33a43848b1d045e005c23c9135288612b458f847f29fe31f2a81cdad16462c74a808ad7160208bca814ed39da6324aa81cb25160228745488a59201a35faa80cce90e22473c5918c4d100e2c92858c68101051e5e3cb90b1224d33a67288b1b1b5a2c8c5928ce9163a201c56b86ed2a01201e3fc8dad08ca312438b8857180e201aa80cb1d16362c94580822f0e2a1fe44098363201a53fc64f847f241a15f430880f1260e3c02a7fc9a7178638d44fd835f1f023c02674cce9157e2c542c294f699d34cbc7288b25162a2c5c2a18b1d163619ac3fc8b0119d22c6430a945915da53f638a806299d32c743358a1d152229646d68877164633a49148aec9ceb1c4ca15455983fa15648464dfb8e3238f22ffc1a31bf5116e03287670f3a22642ff826b0bfa116c6d343978cfe0e5c73a904ca9f7146416a88a4a9f3446c1a754f5a9ea53de8808b18a9eb18547288b24a9e718bc07f8ec4a9ab3624693887d141243d4420489ba1e2501444d48f18626032419b45598fca1fa42ac485f8c62217a11bc8f1046d2ea65d486a30d4207f423054d18d0e1a249b25445a88a01b27fec9911ffa)) (q (ReplayFast.packedGroup 6 0x3c4377822f19f60d643f380fb0da133ee20187c50ffa218c3c380fb0da533c6377822f06be0d7420187c50fce1ff46738e891b41339e316858915e532a6318943e937f30d457d804b15761624579848f137d30d61ca951e981f4c1c6c549a99b1a017c53b481b861a103c7e48b8490134e443429332857b0af41e247f58ba22272379c2f5263d0b4e56180cf164d0a765848b0d0cda0934050829d2a3e0b4c1ca841716163944589863785ca27dc4d08e868c57394458942e599163144350881d08be2912169d51f06c60a741268abd14aa28645468b0d161202841248717071e2bac1698c35160d0b4e1f0866d037e4a6c5c289eb13da27c44cc891d213226c444986a120fe07f476a8e37087e242448582d311f621ec5d484451a4a303a14ecb09053a0b9456a86ed147e2c2a172ce79053b0934584829d1ca22c4c65480a1071e2bac5c289f11126279461583e1157a2c3443b8809160e3b541728e810c2251cc96e42e58822104c1248a55151a2c34584880116161bcc13289a9160a43d445284bd17c90a761ca8ad50dda105c585424d81422c24586866d2a3e0d8c1c9839115aa2bac1f08b85040608964f58999123a1a9c6de833a8143206478e881902ce501c1268efd01420894a8887f50ea22aa45388cf1081e0a7497b946920450a7640c8167280e0894a7e9510849b20640b38e51280d089640c8167280e548c40c8167280e0b9478e924106de071c43b9519037e1fe414e92f71892526c117824d0c560acc1f28225142627e46cc8d9506be306463e422599e254cc112888112c20b940508a7116a651b43ca879328c20d0404c89fd0c363e52315c2e519e254cca128a7115522d4c3768f96849b206c323824d08710a7640c8167280e071c43b95190ff23c741b7924101420f841868bf322a6191c25041c79032059c654940682cf071c40c81671dfa1624a6f42578ffa18b46208cfb0aed071e0e39510844b54cc037807100e654720e3c81902ce3bf40e395150b065464437862d0c6e52ec14e8014838f206405081c7044a277c44989d518a2544c0b38efd0e9e18aca8c854110de095c97b83e11a3616fc32e86670c6206d43d58c39987210fa12bc257132b16fc8a6425781ce20640b38efd0c56546443785410142071c11289db178622444ea8c5123aa544ca4d82e524fe1d3c803899507960c841a781f71e3a3684117878704ae30e617c87de8c57206405081c7044a275462881671dfa01949a886450b8a346ca92899525ee0f2c1908803229a2dd43e984ff02ee182a0e3c1c71032059c77e806526a20b94050927f19e254cc38c862b2a3217142c485832a22545479b880314360e3497b8f1d1a3627ac1f08371061a38e480388e3194e02ac37582b101aa2a8479f4a1b860a022402482730472112c69e48038ffa3eec7298e548c571c6440c81671dfa1d3c2a0886f1c7a542c3ec86310f52318400a9515053b20640b38efd10de15042c38665038654420e3c81902ce3bf4032935101421d3c1f285d1104227ac4f88c751126089438c829d038e15044378e3d0c1e18c417c94db0cc9071e40c81671dfa01941f293510ba220844f58c75053a0b940e386eb0142089438c824913e2224c48e815900a6546453f8583037a01243fe95151c6e3cdc48588e708d24bdc78e83691c72082406281cf0896433a234c38d25c50a7640181c79032059c77e806507ca4d442e8882113d631d4315880482cf200417280a124fe20640e389d513b6274c6288bc31856059c37480090e320d5c9a8949b1c4e286c673416788d254642a081c713be224c4e98c2b13b62f0c4ea82e5014249fc3a788191872526ca8991d502ce0d5c6738413011e210421e8787141d059e0508c3923aa2064a8984692a3215040e389df1126276c5e189d518a20b9493f874f07ca20842df85d102ce4d4421f82f90fba1e1c71586cd0c2211fc2da829d094d30e63158c3888d30b940e389d318564ff44ea8c512a66213c67b84692a3933de2098ea498730b940e389d318564ff44ed8bc313aa26b4050927f19e254cc67b86eb16a62a84947875914263a046fa8413187221f4a8e908b11f614449f28c7c987354cc67882e519ee1bac5a9875914d22a840e389d318564ff44ea8c511d024faca8c85410c2220641f28d89104254542df85d10cbe4d4461c90d127e133de12482e5038e274c61589db1786028493f835724820b940e389d318564ff44ef889319e254cc9bb9169190a2204a8e890b011e54f22bac3e50bb6401a0e3c0a11032089438c81c6844b544c14d41c7838e54542c3951105ca028493f8cf1103218ac40286eb14d22a84112838d1e3a4bdc9148555003108960e395150b0654642a085872a2201242588ec9090e11f403580690142200401092f70aea04a473d82248aeb071ca8a80a124fe20642ba90691e390086243848b00923d4c094812b01b2070c1068cf7004118ae40c83711e39071e70d880301420b94375928f15422d4c37791d50dd220ec4008819038e21e453f875910760b940508cf12a661d3c40c8f1d248234ac49f89ff1102224c485862b1d960be4885843d23f24bda315c74f059a0c149b9830104e6442c1c692f6838f200c17286eb16a602848ea86e910761d3c40c854121a23bec8d38f1d248234ac4ff8893038e52bc31787dd05f2) (ReplayFast.packedGroup 6 0x314468d8b850e9e24bc20493d304ee23ac34880a1111e246c50292a702c213b482f883b1dde0cb41ce89850b22306c50890470c8a52ca60dcc51061e346c2df891b07ae1c5c3fc89b7902615ac1b18e96930b314468d8b850e9e24bc20493d304ee23ac34880a117fe4a9c4c289b68f3f1d1c3a5879f21be159a4dbc69112360c3c196839d1b224be44db4985873a201a447c91b18a20f5c187854f111e34647b88985265e2ffe3428e88930b246c62883d71032364459b881729e123ae6288d1b125e10249538161170a13b43a7830f20be3bbc48d83d71032388460d8bff066a22840fb89b90ebe1c740508fc511d6153c2ab932f286649aa475cc51170a0c3c497840920be346c2768eef254e058448d8e21183622844dc875f17fe4f4c39388eb03a608241248059130a39b66288d1b125e10249538161170a13b418780b5128219142cc85e09c4338846288d1b170a1d3c736837b06ca16fc187891b07ae0e7438b8abd102e2c0c5848b071f6a4b8c5824e6d86f60d9440c854f1c422af440b8e6c9ddf3bbc54a809518a2346c2df856b018a4b4a97cc66b25ef16644a052e38ad6031419c81f728921afc33f939c9ddf31446ed854f0baa172c54e8a991dde2ab499787f725c6033c54092f72a022a8297bc91b102e281454252e3812a4b4e7fb8a8c9ddf246c1eb830f1dde155c9714eef9dde0c3c1eb85cb12364b4c06492e3866a0dac54652d3861e2504628899100e201bc026892f25a6232c47f813d03c24772969c30f1282013c48d88e91a42075e34b81d69ddf31442e58eef132201c4037804d125e246c1eb830f0702102419a93d3254e03242ab813d1282233448081e0a52f17448034e139c262072942c065044a1c5c71d80650bca2d3c2f88dad16da08942df8e7906c60e4c1c78ad115fe06fc1f09285252e4034882529787c216fc78d929308064412949d1c918ba429c39c8c86a50b11ac6c6856c9cf3019473c8224a483086481951f987a2401a8cdc14f078d465e78d83c6a31b0d945895189844a2ba41c08b6aa2db513476b5159a5f23ec42dd51558fd21692081ce11180a06bc08144a996ea159c2b68a6f0096020c03684870951454e22580c2a2471be400450d98906143c28a85a2977f1fc41858bbea1a330c44108b6ca197060c0bf928509a6030a858c5e5029a4f72845c0db0ad941a600f868d0a493aae3ab8eaaa0b30b140bf806c9fb7053c2dd9293176d3b9e9f3879508224562767c75b22aa3c4a48fc67f0d72247c35b410986be04242b14e2f8cfe4aaa617c53b08ee12c25bcc49b0249247e4ec847708da14923dfc67f20221db49af86b721be11dc236808d0f6e1492112c2250e1e1efc57f891f08f2005c7739135195e12c4717853d2335247e11287bf15fe1c3c031910128691efe6d68b6d044a44041f0891f299e346c4f5918d15a22c4c18687bf1d9e33c4997491f9b5a2db482c8b12844b2de457f82251b5a1c545b6804587c22d645b0866b15d21bb41018b1306d230bc48f845f11222f0c7ed8de1008a11fc256495984060de41f08d1b1e12329c4f5875d06260c4448e90cb224508965748b5916f22bfc8808dad16da0894a678ddf162508965bc8aff1b5a2db41f08ae906f22d64101906916ce3bf44ac866d044941a638187f71f821224342910116f24cc49734b7996f236b420b8b6c9adb465c88d4b7996c244045748b1306da53f45bc8d6d20d12de6845910116b22d843358b1315d208bca7e804b0ff21bb40428b6d1b8a3be40508b7905ca16fc61889a10ad61b441a18b769df351042154b7996da2d6433580a11df21c54172845f13422de4256508ba20253f4a1a44a989f612a2631c0e718c541468288b12a0ff036c2b548db91b60702834cdad16d914963a3874b0a4a13525f5c06b0a06509a3dfd5030e1e31343df806315fd1efe3878c4d169e36b46d5836507c21efca218f5f08f207dc5f58ca68f7f0f841b28b4f1b5a1c3c5b3905917d6208465389eb03ee238c33486730d721efc5b050599eba40fc71c5051861a2382811c0d901853f2633e90a09f2b020c1a54a478fe21a243438083148d2dde23f8b769efb47d47084f4d825e030a7a1cf7d1f5d3cfe343868901053c7620981b7247132d670d8663080632d49814efb94da2a945188b0b258251a2778c7f9241a15f431792969d4b1bdc7a644338e0a1fe434284330f3633d4a94948700293a263cd87469d0f03740614bb7976e1f4c2db85bb0a4600525dbc14d176d12d60468239245d0bf61bc82fd08221e4425a4e839c4e229487a90589cf7078c8334dbd9a7a40ba631c351043a318c2b6834b08e6446a1a8c34d1b7a0d42729c0d5000e3bc270dd40b0cc6132c3b485ed0b7626f40a74dbd8fe23d0c88d4d259a4a33ee72d83f519f534966928c5901d20fdc2b786b508e653e2692cd250acd34f634190b09a4b11ec3674cfb8c06396c62c821d19f60d3c3f89499223533ee72d821d0c0631642b28cfa8f031e0c19087811cb617bc414821d291e0d3c67dc6bd231242c23c0c321196631643c080e921b2298ca4087f299e3123c708867d0ffe1be49694ce78ffe301407f9337268130d634487f2937f272c78d40fb95a630d457d89bf15ee1bbc5758abb28d64b144e98c2b15f603ec3088ce719b22bfa07dcafb13b62f0c4e98b8d19e2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a046ff8119180a0dfc07889dd118a044a3fac0970fea1ba43788aa10cfa1ae4a2a874f0eee298c5468ab1224a2a423fac34f0796320c98747bf81421bc470946978d2e20123afc38120f11a5e61090028cf740443df93bd231d178615d826a8a6311ac2b644ef95a2064c5b5858716690fee33f8bec8753020c2b543839e9608ac64f85170905089614683c6841719fc3b29123194907860f085d10b9e22820f0c821103a0f943ad88a083af01b48ca8c788327064c4c282248327064c112871710e639ca0c9c2250e2e0aac0eb819315fe0784942942083c308945688b13061a36b45b683e106f62d3c0df819316ce09245208a7d156a2d0c618820b03c243448828ca7019627bc4f8840b081a224c21f8d310ada0c048f6845f1212242c45288810a621d5c2774193844a36b45b68717169e09245208a7d03262d0c618838315a2075c0f081bf15fe031c1bd83e11a36441458989e513e24034205830d1126329c21f8d3106022624484890d03fa3384763905087071194112420b818a07866d68c3116da075c57f8e391625075e5f78224832708945a792850ad603140c98b25269a132c26981d715a206fc10581e115fd082e7fb8b1283c30e3c73c41d79b5a481c9bd80db07f63ad403683070415064e942856b044a064c568839326f639dc75a87ed0fde26f44ae8a1f01b6005414a814d22f20f220c9d2850ad61fe4589822506de041406292851b5a2db45a78c490fae2bfc0f1930307c216ec7c684d312364cc449d892b1c6103e65db84d31e3502ce3fb832d1d2e0e0c5b580b3000a191448d83d7061e462419a81e115d207e47db8a5314fa00a47778c5113222084276816b1112444c4c1867b0326178433c931881673a5c3fb838316d60cb412480f901664b7c1d440b381f2092474b838303c200a4777892f18a20f5c1878b4f184a264441082b109da22240eb88cd12821d7c059800703a64dd207cce9707061fdc5b5891b18a20f5c196882125be03e21c1c8eb0d2e31441eb882112360cb49088f2d016a0e0c3fa48eb8d2e31441eb882112360924475837d01f123ae628899107ae208427681e100523bbc18781d7128210243afcc5107ae20840f0892f27a64a9c0e9859901651a5e62887f713220f5c41084ed03c20ac40148eef125e0c3c53a840927a64a9c0e981611142222443e89b913061a5c4a085991f5a02cc1248e6c8d2f0ac434b87270ebd064e0f0802918a226441eb882109da0ac4777887d1d2e0c3c196867b128200147d688ea81670784628899105620f5c41084ed1dde00a44508903113a23a444488cd125e0c3c1048d3f050602cc09e807503263ed2447c58715891fd607c83a9861e3bbc0f0802918a20f5c410899109da075c4a082b10c8a246c19a8557208e0ea48228a5c87070784628899105620f5c41084ed00523bbc497891b061e294c2048381254e0cd407c9113229e155c1c143a983c231444c882b107ae208427680291dde223c3fa43838b32411a0f0c91b061e0f5c19c80271a6e3bbc4978c5113222084276816b03c21a44729905f1112444c46688bb211a0e0c4a0872707460ea40c980a71c7604f2846ceef18a20f5c410899109da246c1878339004e0784348816b20be444c7298e970fee24bc5b58b0f12821064846514f98a22644497830f12821024846c72727a5417e48d830f07ae0ce462888210aba246c69087f7166231444c8874f03c21fdc3ac8b63205b19fc6fe4e5392360c3c1eb833918a220840b585bf1322031469b87f71dde24bc2ab80ab205a0a9c82f83a90326166409e88cb1172394a816c0ab0aae05ac2df84ed018a009c44488bb1ca703541c1902c83c3246c18783d706723144410816b004e34dc0f085570156394c08880d49ca731441eb8821132213b474b8eef125e0c3c45a88bb118e222484782a720be2d641d4841d0b3204f20f0c91b061e0f5c19c8c51104205ac4c884ed004e34dc3fb8eef128207841c180c714ea2d54670914e83c30c3c628899101421c7448d83d7067234dc3fb832d03c24cb45aa4e3b9ee203520f0cc5107ae20840b5899109da009c777892f061e423c84688891142233445d89031ca60a0c2e581e091d7191482341e198a236041eb8821132224bc18785570192250409e819327a64a9c47581e0911f31441eb88210ba226442768eef125e0c3c71d888e9f6b40d49e9488f83ae250233dceef18a20f5c4c888210ba233ac2768eef125e0f5c187867b1c76250233dc67b0eb2223a768cb2b0b962ce274bce970f52388476886f318813b468e08e20970329d451c8b809d2f388443794be973719fc5cd4e898f5218fc430488f925e3e44393888e9c77166476381d323b938860328c5107ae20843fb8f2706fa019462883d71042246c1878335018a206460f915a911f3d041d447f79ca21fda0ebc2b12456075a3fbc7f7111e31441eb8819044a26148684c1b8fee223c62883d718362d0c7b88b3498371fdc628881910da456c6ed47f7911e01941128c1b0e0a38ec4478065044a306c38287f7250a246c1eb830f136d306e4478065250a246c1eb830f265e15ac062918d0669296e7688a5a97ff07dc1b4498590ee508a475c0750279223e4978c51061e2e142048d1b0e9e4f4c953827711d61a44050888f17fe2614596932f0cd64bdc5934985861e) (ReplayFast.packedGroup 6 0x144037807100e601340308119012a1bac55287870f461fd455a40958c66201404a89df1126262204ac633100a274c5c685ff13be224c55a88c5080607943d1809483cb082c319930f07963a4499f824707821fbc1908a4303c917fe1058227151a18cc7268a9083cb2a2412a8ab0812b082c0498a85047a18cc04b80950ff60794201843c83cb082c92388628227123c6734061951a18cc0498a85012e17fc54a81130e9e1ddc3bc8caf1562018489283e115222a2410d80e914c5044e0898093150a1c341058227151a18cc04b80950f7e2ad40f28403087a24f46cc8e4d21ca2a445448cd311e91efe0498a850e1a2a34039807100de0144026804f13722624544893921423f24615867f174634ac1a041e590de4dcca8786310f46524c0f282468ccf1f0433345ff8226024c542870d00e601c40378051009a013c2c38a811d92123c5d185ff0fda010454487bf1373082c1138a8d1312103c9e1893c82272a740898a9d137e2ad40498a850e1a2a343fe89b9080a2a4405d8093150a162454084791e6e422a4dcc20b044e2a343198093150a025c04a843d127a3664872835915120c2c4dc49bf8416089c546863301262a144c4840f127a366487290e70b062a241858a951373086c55b93f2932311e453741e583ca1ae24c4ca8d0c66025c04a840f0879082e0498a8504162a94608921f0d121a1c475d2312282301242fc0f11d891fd65468633081e4ddc7b1884084171fd40498a850e3217fc54e885f0fea17fc54e820b156a024c5428719151a18cc04b809513be224c21e930f080610141e58a910b062a5447585891502012479b880314360c143d582f7071a271a475c0bb08f246042b687f10d0202e41e1485f8c66024c5428583100a2a542c486eb15022a84425cf37230211e4341908a84172a34319880100e601c40378051009a013c2079377127230ac2c18d8b1a562a5454c8aa9041623aa2ffc093150a1c6454686330a82212c55888750bfe2ad42079377118a24e43758c2b154234ac7218aa88bff024c54287190a82212c5588875295638f447a84270c6217fa425c63301262a1442f893d127624e46cc8c7518a230ac402884b156a21bc71e88f50c622a4432e895d8b7e23da425c6eb15422a340498a85081e34ac4208aa90d8e1d9433f90e5109523d6437953b1c821ea4654485f951a18cc04b8095087a3c84201840f15222ad44378e4110bd23ce8ca90268feb1efc3fa8a910ffe01bc038804f00e601340288ba3151a18cc20c9377118a24f449c8d99185639343638b8691d723143758118918b2a3431988c48feb18cc04b807300e201bc0288095009a013c3fa87ff174623ac49e843c91d7024c54287190fda2a343198095123a31d440286eb154246c454a85830b0e2a74540912d00822ac454483e11e2e157488248c5a5fe31bc9bb47f5951a103c3dfc7fd15691ad638991b08d2f039c55b8217243918ce1b88a8c86a71bbc40241138b062a52049c093155a01bc038804f00e60134028811317461bbc1a9838710090d4e0498aad070e276c448806f00e2013c039804d00a2044c5d18093155a1bbc1a9409381261fda12ac3e1261d024e049836d1519024e049930f26ee0f445488a8d081e41ec55a409380de01c40278073009a01440898ba3012e024c49e893911ea30ac31986e90dda2a846268ab50d2e07dc546822f04a91a5e0378071009e01cc026805102262e8c7af83411a562a32319c8f500de01c40278073009a01440898ba306a7025c04989c48447346c2df9101204e4cbc8ad411380e601c40378051009a013c979834102260c2c34b87bf1512088c5568dad15620f84319930f06a624f40fb8ec084471efc544869704461ad44628fc515621d3c1f080608d6b1efc544869702260c2c0fb86b515620f84647930e8d6b1efc124811303d2087c16282230dea1fc47bb86b51b8e2e7c43a8005137e2a42111c7bf1512044c027807300a201c4026806f25e60d04124811911e62ac446281e904451efe08982490dc71bfc6b646978d2e1efc556469786ea2a32089c6e30fea2ab408981f7009e0144037807100e6013408c86f1070e1a5a3fad2f3009e0144037807100e6013437183411b5a2ac4a8d8dad1562105c3198a888dc71ffc1248113091e1be433e8f070dc61e9c7d0463d8cfa18f2089c04f00e60144038804d00de4bcc1a0811315121fd455688eb156223cc4ae8aa091e70e0410186f11a8223cc801495d8fea2ab437a8cfd08f22a542c18a9d0b0e2a04495d4f310e523ae0898a890fea2ab4462c381009e01cc0288071009a01bc83a811904061bc434b47f58fea1fde6d68ab08feb4bcc0898a89009e01cc0288071009a01bc1a083530c651efe1b18a3e8c670f841bc806180c24c3a1a9c07300e201bc028804d0e9e546c33e86f70d71044e0898aad1b5a105c5584113870e013c039805100e2013403792f30682025c04980950fea03143df8ab10c660464378866d20f227544ed89dd13be2244462889304b60d4c540907102250d4e04b809501ce2a545468583153a50c454c854312820d4c21e46338cfa37fc37c80e30c6639aa3dfc7f5018a4bcc3fb80e7152a160c54e943129e62a642e587bf10e748c44f447bf809e01cc0288071009a01bc3df81188fef024c039807100de014404a804d009e)) (q (ReplayFast.packedGroup 6 0x160c4958a6486eb00ec53a8a5d04b7161c5244119807629d408c837514a9046601d8a75100a046452a42598f0e54e208cc03913a62e3408c8a7d006e34d208cc03514da046453282238c5a47648b841198076088c53a40958e0e013e24780fc807700d45368c911b5a29e401a8a6d006e21ac20b8a7d14a200ec530804f149a099452a84330b7e27ca027c03514da105c37e82491ce6488c1ca403b90ee299401b86151896295201ac03b009e00d43748daa806b00ec3fc804f006a19ac6498a68806b00e401a9403134e23e408c8a6904b2025412c9403134e38d401d804f102a0d8c734425980761fe40278a511c922944a0189a7149a2954027803b23fe292471a8039006e0dcc1ae835f062a267c207907b14f9046601d804f1edd00ee53a85ff06ee292453a8039007604645328d0b14d2096452a89d3171a1b0401c803704b61ba43778e09149a2944024856884b300ec01c8d0b14d2160c12c8804823329d408c8a7d0ffa013c01c8037007618b447a8a5514b210148b286d3125229e45e1845a86ef29d42c48a6514ea046453e91c10806295453a8377006e29d4027811914fa0e2401c835f12522f0c3fe803b0c5a23d452c86d314f2116e52f845b0f0e29c433986d48da700dc01c835f1b3224f44928c5111ee0f442df910308710dde2c48a6484b700e401b87c08233295408c8a4906ee096c52686ef0fe9096e1bb87f714d200e401d825b14e231f45e189fb1a55096e3868de70b0e297208cca5504b629941b880390076342c53486d3149a1bbc402858313b629745e1870b1bce0462369c03b0072342c5348a55006e1c3469a803b0072342c5348929178631f453885830eca19fc6528a5c84b7295402786c1007200dc01d854104b61ba437786eb149a29a402486d3081e0d7c4948d99178627e463e8a710eca077c3ec46d394aa0d8c1b58e7514a1096e12d89db25fd096e0278039006a00ec4488bc318fa327c3698a7114d21e1c3b287df0fb20be43868a4d06ea096a3fbc03b0072342a319c713132211e491282190ef61afa2b0c6bb0d7e1fc43418681195e03741a742238b062972027c04f14ea00e401d82230bfe342a111c04f14ea17fc5348a550ac229740278a750446294401c803700761fdc37486ef0c66293453e840f22ca24a46cc8bc313f231f466c858714e21844524867f0abe46e23fbc04f14ea1fd601c8037100a1f064ed89d317862e348db94028c67013c53a886f0b0629922b0c04f14ea088c5288039006e00ec3198d0b14d215844e98b8d14aa45946aa840f14b229f43fe8dbd251918ce53a85ff86e229522b0c22314a2013c53a88050dd20e5e6de91808447013c53a822314fa0194530886f10ce299453c85c506fa346c4f58c75072d0ffe3898de6872f00ec01c804f14ea342c5348589100a160c52482598dd21bbc52e884b1499088e1118a65007600e40278a7506fa342c5348a551cd224944948e3512362f0c4ef8c7d25fe29c4374867f0eca21d435c8bff14f1088e01d8039009e29d41be8d0b14d220ec322887914aa39a418689251252366448d8bc313f231f46c5858314e2298452e85ef072d013e12c886b044629a46d6887714ca29e453e80390076013c64f89a71c6a024452a404f8ff200dc3768a4d1ff2292452a81bf081e013a12cc86b14fa088c53487f9007200ec528887714ca09643c48a7107fe327c3768c4914990ffe53e8039006e269c5e18e3513f60ffc52c908514a90ffe19087f90d821f5c3f9868b07fe29846c58a5487ff4cbc65a814f010617b489091c884b336b453c866b0d8200e401d86d513422f0c4fd8df5108220fc4cf84030c221854530932f0ac2386c538425597420a541ff42238bfe096412a8dad10761fe401c803b0e12301c002899f044631f4538876515363d7c4ec867f0e96114ca73422394a229e436089a118a2088a12cc2591b5a29e212cc2590bff21ac53e425984b221dc53242598ff21b0412c8a61265e2e0c52485ff1016275a2ffc7f9007200dc01d8e7306c62954207835f125236645e1893d18fa33945388e0d133d096601c80370e1239cc1b18a55081e303a12ac7f904aa3b5c52842559b5a29e44358a7d0d82095452e932f14c2172c6d68a79006e27cc52a42559b5a29e438887f9006e39cc1b18a551cd20c344f9892507c216fc48d89b6801f086c00786be841740cc10c8e5a83cb01342e28e8f1042168c2d282b309ca057c889411998fa29c204bc0932301025612c8a4c81271a0c340908a80e70c5c93840718dfe34041738c5680df3eac5934061811250e2028cdad167d01360268aad0fee024c542804d155a01441c78a89151a0c341c98a8106c60f8412a893d1276247462883351a32031454a8f850ad501460268aad0ff2024c73b8a84809f0d944fa404d809e0144037807100e601340308119012a1bac5528097153a123c37480fd27e5025e2ff8ab1009e0144037807100e601340308119012a15043758aa50dd22a34319809703ca082c55a886f0f7e1f64548874f2249082e027805100de01c4039804d00c2046404a86eb154a082c1138a8d0c662624207893d12723664615835f19b203c43088ec48f7f1fec47a45ffa25a013c028806f00e201cc0268061023202543758aa50416089c5468633152249147268ab51b3224f44c441e5809e) (ReplayFast.packedGroup 6 0x4f1c43c82c105921f6a27bc04517fa134c3458d1f23920a3499382c921c10af608b856c822b4754709408b81422072022c14d09ee16dc2f78115278e019478d90a7057a0a3403082c1058a016c1e590b1035a100c2df808901161bec43c87110fda1d1c3c3804503ea089c36d800905e24fe42bc849d04ea0d8c1238d7b16d22d7c6148b56848f2dac5ac8c2916c1011615e814d09ee4f1c14685b700ca3c6c853806100b61c443f687470f0e1bec2f7811507d60b0416283cb035a100c2df80890186036c9998009048e0e6407d84991af60112388c14d09ee3c6c9e38e33214d1bee0a684f7278e3c6c72f90a689ef0af478d81b1035e317437d8d1e857b3c6c0458e4b036231740a692bc84272da469f8b54822b053404582bd022a084c78d8711214e0f243f691c9278e347c0d786fb09ae4c1427b81e728911bee0a683c3214e132c35990cb00d9084e1098765172e26f414691c8842711cc340801f057a04540a6808918120c84109838b278d084e83b86fb04250e2e00f808923920a6468f856f21c2131c8f98d32857b053404487f901760af48e493c71a3e06c41c5856f0e22131c269806d053205fc87047118176539c982438b88e6539c86142bd8ff2053415e84731e36539c95790a6857b1fe405d814d1cbe429c3f8832120ee1c44109c38b0d7a0b2415e411597da15b40a681b1278e06b408a92af08e61d9478d821301852fb60a681b10b6e4f1c2b29123011641dca4286811c952f2e25388e097831d643ab880a976f16ac2d389bf0b8e212a5d4c01500fa0bb46c34ba1a992249248fc765123d2e4e9fa87469707220c4504b8187be47125bfce9d16592ad61b282ad1b320042558c87b101527ee4d08bc318a227ec6c48e27132f227c40547c19da21fd20f0c7c116a101ce6cb89968007000c039404d809a0782556c04d17012aa60269112954b000c0269504954301347554a9d800601348834a99800601347414959809a000c4ac4a95809a000c8f64a91809a000c5d44a8d809a000ca7d489b809a000c44d4a89809a000ca344a85800601346bf4a81809a000c8df4a7d80060134a5e4a79809a000c7cb4a7580060134a6a4201800601341004461809a000c2304a71809a40ea4e1c003009a270a536c003009a2e4a372c04d00061b92534c003009a432200cc003009a00624d2c003009a2692532c003009a402a530c003009a398a197c04d00060cba0adc003009a056a52fc04d26d929760268cea94b3000c026931894ab000c7a24a53809a3e9a528c003009a5182526c04d000648a2008c003009a0042524c003009a4fda521c003009a2f2a51fc00321b910b6001804d0859262e026800313152826001804d1411286e026800327d5280602680031a2d10560268003082927d6001804d1e810ab60268003055927ce0018ce0938f000c02690f4938b01348e949bf80063b1a4dcc003223126de0019012934f000c7d645d3809a174a4c4c04d00063d1a47cc04d208d2316001804d1e69221e0018886801b000c00648858006221243fc00310fd22be02680031ed122a6001804d1ed9220e001888290f7000c43d48a5800601345bf48a180060134454489f809a000c452489d8006013445748898006013444f407b8006013403d4881809a222243ec04d1141016602680589097013444e4815809a2202405c04d10f92026001804d1a291fde0268bc08feb01340018af5161248dc5168adf1cc62d5a3e0caf715c23bec5af47bfa7da20722b4cb5516622d7433585430ad1196632c8b548e0f2dcc8fc46d3951e13d4834465996ba19ac2b48b5c8bff36b4588456996422b949c28b0e8a630fbc8558ff2894f4da4590445ba6b62d82219c719094d0a965b58b2116ba2d54587866b1e65096e3a685232655049e343868922810466a86857c80770364225812680730134001892f062a2e1c77584191ea228dc21085191e6a01ec05780ad1206250473283ab054a3d9201bd11b01ce14c201ad11b2995000e01d8a7514aa000c2198a65007200dc2c48a4922ca103c53e803514da1e8c75e4003807629d40018119006a096c53644338006046401d8a75006a29b4219825b9c6a277c1bf924314d1000e0018e3513be116a001c03b14ea29541b88a4d04b629242c48a65000629e408c8039006e39a48b28d5514a2103c52c8a7d07de300a22dc119000629e401d8a75149a096c524858914ca17e401a845b14d9000e01d8a7514aa00d45368039006e000c530806514fa103c8b28d9913f20dde6c28cd88007013401d8a7514aa0dc4526825b1492000c500837714a239a418683e1124a38d4628891b13be20845c283691d464b142e782b10d3a19621bbc119007629d412d8a490b12299401a8a6d06ee10cc71a89df08b74b14374856b0ffe040c247939114ed10ce01d8a7514aa0dc401a8a6d007200dc8b28d55081e29643df8a7c86ef04642c8803b14ea29541b8825b14921624532803514da00e401b85bf0bee465410b837722ca0d746aa8403081e0c2c52c8a7d227a298c0cb8dd90d0e1a240a490ea86ef00ec53a8a490b12299401a8a6d124a38d462889df11ee20749628a590dd237fc404816684b700d404a8a6c823300ec53a8a5d0232096a1bac62f2461046601a8a6d02320254526411994ba00ec53a803514da04643788a6906ea))) (q (q (ReplayFast.packedGroup 6 0x24d4185881d1ee24a1c2d282b3079604bc0af83c30fa62054217818711490e3e30a8dcf107e0f2c4fc89f711c624d418585a5025e0f0c3e9902b085d0dce38180d30a9e506a069c11b0a9e034c16f82ab06e6064c23281cc81a70dcc08d81930a9e267c60d89f7071e1854069932f04ca1a14a7a438f9e02064a1b9c7f91ff2046c5f7901a839b175468d88b71fd1046e38a8e7306c631340c98a290a9e1fe4583840f02362bcc0a99135071e4cbc5a38add253e0aac6b881cd0fce0dcc4fd8b451f9a452442049fb8a9e1a443768ee713462514a388ecf0f2611fc4fd8c9e86e72c1c0e68315133e046c9558af2839b153c38a8c4d02362bcc0a9932f0556150c6b88e73071e2b745a38063158a064c583840f0ff20dcc4928c5112822e44334928c82371c546268193160e103c73983631452153c3fc832d00320c345428bc71ff24a7c08d8c9881d705e40e6406f9b5a01460288d4b00de2b3c911805080df2d345d093a480a31fe487f8ba1265e39445a68f19166601442a1806f16ae2d7c3358b6d01d6238c4fc9419108503ae6bf871515fa018c0754d7f861a2c426b6ce2705c222926b1cd6303812e865d0871501d535a64e3880a8a17142c17d49f393e61a926b1c88911b92e86232871516222b9c0378b571ca21fe4409941906c60e4457e863d24462d7a31ec30d17422eca05fc70f0c7a02fa037c7f90e1e301c7288b11283203ac0378d4788f2025a037c7f9282a2bf41868ff915ce39445b68b4d0e1e39cc1b18b33000a2c8c16f806f1e3232442a1945916be19a464c4d41995e024a63bcd2318ee35525e6c2eb179934d603284230526438c3a484f50c1534ce34093be9a631a0422986b69a3f0c8c8a846f7a87a1fe433e86f728ed345647e88a4910f03240688ab0846f221c11b40f98bde4a240a380f9215d343670887ff091e18e491d4cbd8572396a619c6031945055e3008e5b0bde47cc0ab8be0812711e40498dfc9847180472d85ef051641a21c0c381040630cc83c4bf78e3214f42584a79824a05c4061446980920e348a6904f08d1294643e8910891b12345fb496587c20cec84b80c50d4a117c65e48178dfe1e8c038922c84ab1a3412a42ab9ca201460289101166d05ce190834b06924fd4a2e806101da05cc00d801d01b1014632282ab102e267c00287f900a22b0c169c3911b8901460c982d3167220040288b41082e2cec40b899f05562b6c51292cb128a3b9c1c2886da62a186430d85d90bb6265a40bc193100201445a0881715e20b4c59c82ab15b6289458292fd1511205e0c980d3164e20040288b4105a6105c59d8817167a0aac3fc8dc507223be240bc2ab15b60b4c59c878913462c12069c80100a2064c5a0854f0c8a456c58282d316720aac56d8a2525fa29f41b68af102a62cec33586ed12ca3b9c4d18c230f121e4c53c8b3d14a20f2c1e883e513f227dc4cf884b12e23664009842b11722ecc8f28a69020a034c3f48562855720040288d150556456c436819316822c9c3fc8a250e2e21dc40b8d6315862bc40678d0c9a2b1fe46e68d1517de2bc268ac2ab0b7e28948e7856b1682031443581931a1b006458242ab8ff237345f78af11b5a1c5c43588771682064c59b83e11a3627c444982ab15864bf476a433fa3262102169cf6f00de21ac0c9406f8ff228946868b4105a62b6c97e806f21ae2bc4582910f150a2104113878712f901be384806f05a62b6c6868b411676018c68a406f9ede21dc037924300de343456182d315b62d0459d833f1a2b34545784d1793b23e7a68aca25160a4bf41178a84867f2cec38487f9160a4bf44098d150fe2446c19f93cc9a2b0b4c56d822f070a1fe468a8d991b2a0d7c0788ccb0afa2cf423f8c7c9a2b1fe44fc8a131a290b4e6868b410ff228947fc916d15e22c1400c80c5205e0b4a68acccb16793436400805091df3b8c78d43f783020fdc1a54235914223bc11a4d018386420c092437386e62eca67eca8d10151e9680b8e11180a1bfc3d292ec99d74bd46a3477d8efa20e2673c27d04f22a52672cb5f168e2b249658ae099c32b1455e8ac919222b0a631c39118c532d64a9880a99534384321420b8e26082a652c713204e082e4c88c590415324e0738e5b105a320a648c22f181d0bee44f82fa8dbf01ac36f4c35864630d2641c38d24a531be41b82cb1cb5317684180c298634ad4a094c2188e63c6a453c6010efa11d44534c119696184430a8d69167d0d46073838d04360d4227bc47b09ed137e78184df0a1220542164c0f9b16366c873426988f2140c27d8269206503ae3fc880d10ee313407542bf80ce398415f8bf09813112c0924c0382b610e25ffc0e91a7a46140364bed8e1640ca3bcd30915fd061607281848e2306bc68646fb95e2451c58b46db8d021a0c06c44f78ef21afa1b5c36b061a1e4c3ca89eb13ca366463a8c2b100a1624a8386c70d86228470488e3118202bc07b438b948228c43c48a34808b44f43e9400981120534022801f09ee00241908c09036206b470a8578801313dc022801f029a00242f78d1f0b6e4564263838b23e61dfc41b400989ee053404480092a523854906400980ca13dc8588045003e053404488792a524f1c70a8edb0fde1ffca5780090db60f1c75882b70fb51b6e27b80652162053404495291c2a3b6c3ff8009295e) (ReplayFast.packedGroup 6 0x366478b8555002121de2a0886f0c5a37ec62181c3002921b61558b3f10562014374886d15b6012404a838d167650ac3758b3890db0aac59f880506fe1bbc59c892b167520ae1558b3f0f830dc4582469988c61a6400188e08e2b2ce40328b588c570c9c6af40818df219f43fd8a5b13d202040d68c7e8bff078c82c83c68a271a0c9dd43938ace15ac23a80df00d903e6a6185ef01f23c6c7ed437398422efa14ec5cf12d509363fd897c83f318ac2ff87f921fe144c126839316160a74584837315aa07e455e87f914322c1c38a88131b720e544a28ee70f823be44cf480d8ff216fc9bf856a8f8321b49654513849a07e41b984ad80961fe438789d708f212b41ca84871b7a496a1c9c37303f21fe46d686fd1622105c6e840f98bde03e441589bc86e70dcc6d68b1101a62c0c9218dad1622034c581837325e60a721b9cdad162207e43fc8c4915d6394438d41f98e2a09343fc81f91025093658180d30bfd07e63fc880d1b5a2c440fc8877049a16fc5f4937b1a8109369bd856b0ace36b4588824d204a32bc23d9444849b01941c98391049a3384a6641f99b5a2c442328ad5160a1fe450c8813101a31341b1839110ee2c4c5758b0725ba17143e089eb13ca247461589170a2607e41018b0883f307e40fb8dad162228647af8b0d094219f47e28bf10e9e05641f08f231b9e1e3c1b9451387c2329c650833b0fd20c442d285a31b9e0574289837297d3394440c80d316061fe47fc8ad516122c4c6e2836307222bac3e083e1040627ac6538999123a0c2c126833b018a367c5f481e09b3f080c6d7901e9ae71a1494648af91c622ba553cd9f0ad518f66b98b211866396c1608aa70c792f4686693ee8c7b2c3c202920916e2315c5ae8afb0c7a1eac3fe8fbb17a11c9639281d08c7b1f6c385871916aa18f45724aa79cb60b049048d7318662dc45538e33002a385c0d88dea9c672c3c2018afb0f561f6c38c870b0dfe2b945aa863d16b935ce8f491e6979f109421180150f521d9c7198bcf0a4635cc3a44e338ece1fb43a38d73875a20ca417c7fd29763904a6e4531a40201946b983ef06422e7c7f9882f0a624c441c693f49c6301f470dc48f294538565988543139125ae4bf89eb12d5302e60589be9c1308cc20583589b9b274c615840f18d64ff465d931b1b7f228418c88c101ed32ee1c386ef045e20145c79164973b1b6c92c48bd86e20c344ea891b066a277c44989d3171a282c7028ed51096029445e483986e2103c2b8864719b115c64ff88931975076e0ed8dbf16b9076e124832d23aa076c48d89d51f05076e12491d5173a1d3c5a8820306f216fc83c857113aa2d7c6458dcd165a160c5a3887510720f2c84b81da9b9b20dc1e590970676415c352457186f241e44ea891b1916080c2df8a3107c21d74199909706760c4418986a5018a05ac534845f0ae22cb26dfcb51220236b45a38b5f0b8a0aac0328efb16c12e762df8b5104060de4124832d173a42644f58dcd1236275440f8f831b7d37361018379212e2f747848dbf96ba36b45af4b9d96a20f2c1f08b5f1b5a2d745ee8b9d24fd36d610f90329b370c348404d978e1611e42a088f3096208640254d718b122d1a670c00901ca3ad4a07909528c601b47f080da99bf038c36d8bf09773198c98145c9896e17242d1422993a62e3461589d5140e08a401c43739a36279448b884308260b841f08d6d114223244df85a506e65194545c31302751c6e0c9910107c2034c38d932f15822c0c9928a8a8e372064880819307c20cb440384a3032620643fc871b100e39f478d8bb908064a4472f8a7726ba51cc30892510e9e49040504a77802a190c2bd8eb70e7215ac2b690930fa5128e73e8f1b0ff253943eb8bb926de4a4472f801528c60c141498cdf0e361fe48e186e704de1f7424e84a314ee15b266fd19b0fa632a49c0857a977339ec2b5856d252613fc3058177177131a62ec8c68993f06dc209942499333f3c00c4c1b96063aec5e3c40f15092e86713906f113d27ee001896292b302941ad491f8ff221dc87e40d3a202034a178c30d081e36fa122c243048a0bc41798de2916f221445d47038056009c2b1450ba9ae2ae21c7c8bf0c26185c45280f72101034e72880d286e7029c0ae813a839b04f446488a482e7142c327411b872205ca069c11b01a60dcc38a81930a9e4cbc1558615039a1a4476c8363071e018c381891f09411c0e30a85430baa27e44fb8d9918a224d440e8f710b46169415984e502be1f0430a83e1081e28545698af717660794381884a8f83346c575438f82363fa40e68ed901a60e5408d837306c6064c2a7932f055618542ea87f9071e3c2c4cf438f8d2218542a185d506420e3c4fb8c51126a20747b885a30b4a161415984e502be283455c8aa910963384381c4bf00050e3e66584a0839b046c0698373071e4e5c08d80d306e60e3c6da811b01a60dcc1c781930a9e4cbc15586150a8619ac0e687031e66267c6c58da513ee0284628928108551c0e08d80d306e60e3c7f441cd82360dcc0c9854f265e0aac0e6901a871f1c540c9854f265e0aac30a8543103217543fc806303c21f0466f866b071e1e543c98703004e286471c8a148e0719ac2ea861519be150c381884329c20f847b889eb11c60c3456a86ed12b11c0e30a85430baa27e44fb88e318a2)) (q (ReplayFast.packedGroup 6 0x2d045a183231dca2bc2191c2ab167e1bac415880513a630ac0b88b37109e276c5e189d518a2289484780b31d5a2c5c44d861b286d05d60ba81f18d1a1d9c611879e82eb05d41558b3f04762cec0118b390dd609dc14a81e7051607c458b8e5b16860aac59f815b15e21d9c41b83cb06460d8c1c4834d01ce2b0a191c40902e22cdc1558b3f100a27544e9892f18560e8c77f8315243505d643394c30f2e1ea458b40238d1a008c0ba8b1702b62bc41918dec82eb008c3ce8de280471a3400f8023162e378c14a8e7f0d6605d485e85250da601ac23d862115361f0c3c1840080472d0c2898b410eca1ea461182150d9e11ec011451385562cfc415851313aa20143748de68a2720ac1558b3f04762cec34680b315e2144c40289d3171a1d946688adb13022c12289c23b16760aac59f8c770dd62b6c2898b38902f460459c47ad8f5a39fc35981ab02ea006a3d6c7ad162e3b943d447ad962e08ec59d82ab10562cfc30887fd16862c1418a841926360ba456d86eb150908ee346801f04761eb440b925d04b60a447dd481784761eb43fd868d003e205c708423b84763842295ca37140108ee0b887ff0d1a007c43086430a564cd412d823b179921860d78c04902f096c0d881ed266a47ea0b3c2ab167e2ce459e81671dd91ea60ad8af08c67515489e42738142374a0b8c1711609071e2a0901482e318cc57882ab167e071c2c38ac30a8221b44ea8c51281a2d040b88b4313ae21bc93e895d162d05c60e382ab167e161c561886d13be224c4e98b8d18560dc40b88645081e210466c87872a6e2cec9fe8a9d011e066421e8cbb22ca0be456d8227071a09ca319c15b162e33840ad8b1705562cfc1b881c702e228944eb840f154a24ac6cc8b3b10be34ba310d13d08f61af41a3856e875f239c10441c7964e05c41558b3f144a205c59d8b0506e218845a081c716864bf431989d513a6277c63a8c511856224c3728d2b10822bc459e87870f5216fc2fb9195104223dc3b583cb162e0c8414684c528721d2434583ae8f5305c43108b410a8213a432f81b508720f4458b94e31e1d18ce1558b3f100a1bac63b8b390c662b6a0e3c1710c422d041558541167e21bc67c8c610cca16fc43087ab0f521e7400a81a3292654240e38b3918431bac709486182e221bc33281b50b7e218420181a3220a40541e883e1162e2bc419080e7263a46f43ef4a8587fe2ce21c9ce19072521de3899240902f05c470847a78a8221bc40b47a184062592274ce19075104064ef889313a62e344ea892f080a04020b8c7a1168220ac1558b3f0c5a2d0ca9881710c221e9c3748b0525fa33644fc89f713fe266463a8c51112621dc1f283e307c22bc44368ac30b0e2c9c63b8adb09d20c143a7865689d32c9c1558b3f0c8a289440e85bf11f2409c61084e91672473459d4877903e10dc3a782f90caf1f6c32b87dc82030c541e88e4d1e420e8c11381008f4f20ac3168b430c224bf417447a1a81a2bc40ad912d162d0ba61558e25167d05c62958d9f1b2205c456d82ab167e0e1c3c386111c561bbc43b41718f4e1e1c3088171162e20fca5689ff11260ba45a0882b07a23fd421b874f0ccf0be430742e982e22c5c0ad940d15e105c63d087a7160a18443c392fd108a27e463a82e90dd227fc44989f7135a314448e852b167a05c48968b410cce2ce49a88d3f0cda1cbc91883cb04ee4352333c2ab167e1b041b88a250d2219f41d88af11bfe0c848dc43b187c22a141868f1085d30aac97f8b3e82e30aac59f883b16761eec17482ef25fe0aac59f87870dd62ce4896860f16821d3c6578ce3170a16fc578866702e20ec23d0c7a12a611e9e4268b430f0e18441558b3f107e27e463a882b100a1e9c59c86eb10ef0dd459d47a785562cfc43a8b411056201432995310f4e2cec3778adb204e2c9c2c38ac310da21dc5784d9f85ea511a292c8d10a4936465a187ab0c611fde7a890e901e61fda16ec19b05ba262a6afc5410e161f62670d12d168131fe59c86eb167531de1558b3f0dde1bc459d92431671316e3ad881498433844602856b0c5e3ada5f8c0e720612fa662d83a8977f11a452dc589158527a633583571135010610d8b9d0081275e5a189bd90de20ba4bec40d1149243e6ee831706b11ac61c687130d61056e1558b3f121e2d0c1ce94ad12d637d41e6837d1dfe31ac0e6815b087107361e6830f127a24ec48e892f066a0e8c97482db032a029c0ae81cc82b70aac59f890f16860e74a56896b18d637d41e6837d011e25f40ad893b086e0b5454e415b879a0c3c48d892f066a0e8c974810f05b6056a4b5c3cd061e0df44fc89f713fe247463a892f1126348419a880507464ba421c8a0b086e094c0b182cf03123faa487c39d12d61844487862d166d25ae4b581b5073a25f459b886f188525f6325890e92d71ff41ce82ab167e0df48b18b37121e18442bd80f118ee2c12487c2ab167e2c5c1e6837d121e1624402858315861ba4593896b123230ac77f8b4310061eac75e8b3b0dd6351c59c496b861e0aac59f8335018a40bc59c8d910dd6025459d490f85562cfc58b83cd06fa0c3c4ea89d313be246c5c688931a420cd47078b05080a39346aa8a0b086e3374125802d014a03dc180890f118521de1558b3f144a2014374809516763b24245887716862c14495caa5123a) (ReplayFast.packedGroup 6 0x1d0c1e3832901f21eb461f84231f7645fc70042ed85da10942118f5700290bb625187f926623c6c94887ad0eea396c1768015035a33fc06f877325120eb43a442ed85da1f4c5d287488f5b4a443fc8f1b065203e488087ad1cbe29da3d6cf1b01b641fc06186df035a100492644a39cbe048a194c7f906423b7c3eb928d1c1a4dfc06181ad0652048c251828d075a3fba251d45d0e9246ec89e41238f66048a194c74328ba44f427a84f30add03e60328009085e03e4176945d227a132c8c840f98ff21f5c0048065085e048c19485bb09a64cc483f8685123e1fe43eb80f900ca128a194c0650ff21f5c07c85e523923f8499883290d0a016c79485ad190e112c251c4a310c910060c184008c571a343154637a4fe02845a28b49168e2b7437686368f533a3c40f83e115e51e7e187813711c648523c1c1b9082610e237dc02700520cea36ec99f16411b4e0c98b6a8d7b12fc25b8ab08d67162404a8ad08d5f274c61586af11c219ac5b0937d188d1abe4ef889313a630ac4ea891b0a8626fc2a4854b121a21fc44288bb0d5e2c941e68e37066a06fc0de80d48d5f1854623883f26fa1e4c6b6453187e20a340b845259cb60e4a1b5cf371e36036c22584cd0186067c71f42aba67250e20f8c37d0f7905c618382ca82b720548ae402382b62bc40f88b4107c20aac59f802302e22cdc1b5883916090dae0b88b3705562cfc2c48ac302b62bc40f88b410a4a0f841be80231a36401c63b8adb012a2c14298836b167515c642085711af514c60ad8af103e22d041f082ab167e008c0b88b37160a4bf441c8d7a85d31a346e0423b89d6294a057c0af118907c60ad8af103e2274c615802304762cec708861125fa210a11dc2ab167e05c459b85890046056c57881f113a630ac67b823b15b63734582423b85562cfc0b88b370046274c6158cf727fa213c44f890913be224c4ea891b02b62bc41be8249160a4bf41868cd914160c0466b41f185562cfc1be8171166e160c2c48805164e2b0c63b8adb012a329463f415b85562cfc0b88b3714b6056c58b8321065a008c41d82ab167e05c459b8105160a07c41f785250f02191c6dd8b3927ea2b6c1bf86fb269e01844e9929124de30ac6548cf71b9a2cec3ff8c351d5e15ea114c0a912b107c61558b3f02e22cdc7dc82ab167e05c459b802325fa2d045828371020a056c58b8321144a039c8a68b750b7e13fc89e8a630c8e07dc56d8c7704760ba480389d513b6274c30d83e318a222446158dcd130e2cec50d87ff18d235cc59e415b85562cfc3e081f116820aac59f8171166e056c57880230b0616245938ac308d2453456d8cfb16720dfc1148b04886b10244dc8435119220541509062807331ac18a8039000e2312195c4090ae241720f8c023081205c459b882b013f0f4480488430ae23c2a011c52500462ce404f8af105562cfc0b88b370b122b0c073902e82eb34f4357897a82cf219c298402385562cfc0b88b371f720aac59f8691013e2bc40b88175168220ac011832b15b641e437889d5191631440f880e70d660f2c1e88b170642059c1a78b3b03ee088480f86df1a851ace04f8af103e20aac59f8175168220ac1958adb0de22654803464781ce4b0a195c09f0655059e5a187fb02ea2d0404f8af10d220c846b981970116059c79f8d4486572bc41558b3f02e22efc59b402396860aac59f802318ee1bac56d8b3b0d120caa011c69102ea008c9a88b3d013e2bc45a0882b05562cfc11d8e1313aa16fc6458eed08be191c2b741759686027c0ba464782e22cdc1558b3f01ce296a04fc09f16822d0c0ad8b170c43219c4174373a98620a41b943f3906e0dce65f828d1cb50d3642e8bd71755087e3ce88670ece2e7c5e7885d23e60fcc3f68bd71e19027e5a186470a4a2cf401183e110320aac59f815b162e0df419686b313aa314448d8b850e9e087c3ce834d16761fec34286ff23fa038469d809f0dba1094244917f187e18821a6c171166e0aac59f8525167a1acc4ea8c511d5a289468d85d91672423c43e891106fa2e143a789df1126246c64583e1069a0dcc3268e368d570c4c441437396720aac59f837d0f41087e196867f08f20dcc72b86bd1996087c68b88550d550d361558b3f18ee1bac1a68ada8d670aac59f823b0dd2495c6f38c7e8c8f14941f08b4305562cfc0b88b370c8e2cec3598b390da608ec2c486e91a8e2b0a369c9d518a2346c29283e11686191c59d86b31eba2ce2359c2ab167e1bac69f8c530475191e38e881905562cfc3d1864716724d449868f7d15b5191e92185248c4339fc78d83c3078205241498f3a8a4b0aac59f81711f722cda289ce6f08950d3659c867f1cad0c8e20f9132852351743a481431d6908ee1558b3f105620120f8c171166e0aac52d8b3e82af180c0ab4175a4962bc2011c0230d1a007c0b88b3705562cfc2c48ac31eae200c3da82912655008e011840304762cec3468171166e2d0c0ba829503e22d0419189d513a631446158841286e1e1c3a3874f0c8e2072191c82b05562cfc40286e90dd6205a0f8c175052a07c20bac429004708ec59d8171166e0aac59f8a2500462ce43758175168220ac40289d513b6274c6288bc318560c8c5a1884f069a2c5c8b98bfb1fa2226a1a6cb431bc61e1c97e884086471ff43d68bd900462ce411d8b3b02ea)))) (q (q (q (ReplayFast.packedGroup 6 0x244cf8dad00a2034c1e88b291ca2064c2048153168e07e4256929f062a27449638b451b3a0bfc21c8f550f2606dc3ad8a6482a701bca8f8087020a0e54096cdad04c901be03791010012034c5948717189a201c0c940879b5a44045628153010e2d1c0968009133e1bf4626800482a744042328ac4810f440402886c10012021c08dc9251ab9021e8808ac50012267c3fc80b305a62bca042c1e71769018e68a8280802f4ee463e40098012021c0fc87f9002e49fc0a98dad20f601440c980a1010a018c930928b15be2d44207836d0dd208bc67188411036204c60385bf13f22bd41c88a7b0ad636541a18b770da9018e0428087002e36b402880a120f6064c0a9800903f21fe40d4825316b6078496087910f1e0c8408d86e9180e018c31b8ac91b4a06fc011935d28e60a7c1f586112a52336483287d313fa176c2ec812f174603d4456411b82a6021c83d8193001206a49d881f904a60db45ad878f0f224b046d6801703c20e2c0288085014249fc3fc82e5124a24ec4fb8c4523ca360c25083190c22321c078835f0236266c4f6881d0b7e15ac2b3914d01d2466439c847509d2397c1df806c82371a8c350824b087a0594047811a84a7054c043907b032600240d493b1010a005c6d68051014249fc0fc8789045e1bb49d682e506da24944fb835f1f023e220d4c1a91b5a01440428087002e0284004907b0326054c93f81f9081e268ca368ce3108208fc50885bf13f227dc27185671932266462889ad08be207c18f872f0d4e05b40e98a5e835336b40288085010e005c050800920f6064c0a9927f03c22b849608ce3108216fc4fc89f713fe159c8a6899905ca224c22f8ac90d4e44041298fa50c6d054e0d48009002e02144c28087239e0144050927f03f21fe42328c4920f6215c57c927303261f140a98ce3047e008c2df84b31ffe16ea0d4d1cf00a200242328268810b440413182df00462ca400b808703f236b483d8051032602846d240178352005c00480851b5a2fbc02880d315de09a683d871a810b3b641b181a9002e0b7c0118009010e07e41ca8085220201448ad80d314422cbc5968ad9165241ec0c98ba728224c94a5c8c910eb2373c4fb87e9062e0c641f289350d7a168a0d4c0172a061fe4a0082df03f22004a0a8dad00a2456c0698a2115b22bbc1868a6120f61b4a00bc7f9002e007c34084730352318ca0087091eed06a600b84730ada29bc34087f9251a363200bc7f90176005a0a9c0090326021c0fc87f9103649cca088af2802f005c9b2902e802f054c78d8087190e030c04180df01b63b4c00b84790e1e36b491e81a926ba12b43bd88768353409c36f860b04d24c046da415382a602e481741538ff202ea004c0090e9e06a433e81530ff23a9423993308353021c00480a100dd00260048153057a06a437b40098652008c3fc86fd102606a415e839502a600249188ebc86530af46d68051065220744f28c2b0dfa352c0d481f9189a064c3fa840f1b1628a45798a8915b90ca62c88dad00a21bf46a582bd035207e453d85c514522bcc56e830d04060d9c6268193081e2a02176c30d14a90af60428265882e01420d4c70502a650a404391cf1b5606a4a7a81031c22301473e87f1024e0994a68938118e6515c2b587d30ca641520a9c15304c7034c037415380de054c0d4c7f90dfa1e8c7ec886b0b66513c28e922d101e1f8429382630c11054e40c82df004607e40c98d4b1652456c6c589f718a2054c68d8aee810f440404341238d0a0a4c69d87350a65046e23088a4810f41ec043411995de0d946fc8b8104523b5406a80f9a31603da043cdad00a2034c04382df22b607e40c9932519b227dc6288d1b15de20841e587f91c5e312404382df023610aa043c1a901f21fe43eb8087099e050c1764087810e1fe43eb81a901f204640368c7302460af4176cf1b0e7e4cc215ec7f9023201b476f846f0992121c477412381723b7c34584c90779046604387f90fae03e414681190ace15ac19487f11e36114c99341198ff203e4043811907e20a340358123214e1fc478d9327172e2f4c22b860b0afa15dc77882bd0ca62042091c7f901f2021c08c83f1051a01ac3eb83b305da048a08cc28d07820f143f88f1b264e2e5c22b8118810f06a407c87370dce0f1475a806721c6021a0d4c1a9051a0ee43f88f1b09464c0403684cf88d629ba251c74516f613249b043b981f2378c0d4828d072603e41dc83c303520a340c1806d09fe15b40d487f901f20a3472d83b91dbe4dfc83343b983521fe407c8de31dbe0a340a180b900da50ec3fc80f91bc63b7c05c856a835303e46f187f903520bb43f891291e350bb676f814f079106a607c8de30ff206a417683299dbe02e41e442ed85da1fc478d94ff0e990bb60d480f921c60bb475a8de3197e1d1c89e91f30fe21a2c05c9066835315ac0d482ed8a0613d43a441a981f215ac871806d098a03e403687f11d6615ac091d1010c1503e607c83bb0ff20ee476f82ed029e02e40a181a902463ad43a48329075b135486f84f50add0ca6948852317bd0bb63fc87d681f31fe43eb832901f21fe41768edf0d160edc72f81230e9a114c22b84cf0ace29bc2b6920d0afa26a4a0e86430ca6045c86042ed9e361fe499882ed0e860f1c1d694c323e620b42798566875b3c6c3fc933105da) (ReplayFast.packedGroup 6 0x314403280232716309458c8e2115e501fe3428cc280df01943b5825b00de1fec03f87cb0e6a41b4491848480df002412d8eb502b21d3c10f839506ce1e74032802301be0fe40378b4b16d22d545908b5d1e4e098433589eb13ca27c448e8d99112607445e58ae50a860edc2348b3080df01bc5ca89d518a21efc964406f82b2019401180e500de09844f589e518ea04b45808b1b14462c72096c00918ea24741e884170856292c5b8884911c220140968ef516a21a5484b4417882e10ae01b8dec882f002403280230a92152c3f483d10a9e04145b89371100a0a6c0968b511616295457b412d8dd20194375812d1eae3cdc2488ffd04ee4caa037c0090a9e041451e8b2316ae2d7c5888c710dd619ac18a92ff08d2275457e891b0cea25041e6806e87f30d9c1ca821f0e9e096c17bc00900ca008c17b87b1278a3a7c910858912762c841dfcdd7161d0bde16882f714fe47dc13089eb18ea09be40282438dd63e8a06fc0091d6a0e54346868b0486037c06b9348848700243ce87fd048621742018395043e096c346868b0ed21d3c1b38065004609bc22582d105ee4d24539845f1f4629fc37591ab23990bde0048b4b16d22c849018acc84df1a2c34687f11d6a0e54061817704de15ac169426f9d6a1fc4345868d0f3a1ff4121885d10b63eec17394ed14f2127424f87e084871e7412d868d0d1609bc3fe82430c7e5022137c7fd228219042bd424380121a2c346866904b63ad43a7821f06ce0194011824316d22c8c5ab8b5f0dd62c4418a92ff13aa322c4a091cd0a86117c59980df0ad9090e3e787d10f96096c3b48eb5043e0e541b3879d00120194011874f04c227c444989eb123a2794345868d0fe219a40ac824316962d545908bcb1e4e2c3c1db91db1bae03740979153159909866e98e8f1631090e00480150d161a3433487fd0e9e090c03e88510af638042258eb705a229fc9a4856b0ada16fc22f849b103a04544f5826f1332517a121c73b0d161a343fe806510c60bdc12183bf01be09840bb856a877f00248af8e8d2691098634682430d161fc43a78a7301be030c2b5844b0ae616fc02d82d114fe12bc40e8e1304c227c437590d31126359a12dceb50f3a01943fe8bbd105e1f2c3e887cf02463d5ca0e801504b6378c14987f10d16050c1e4425b8f3a2ef43fe8065283a0054431829305ee096c3a6824508ae114c21941238d0a048a1dec9410cea2ecc2a5887b21b50ee61b886eb100a275464591cd0cd61a8c4ef889313a62e3449a830d17ba07f410289410cea38242a589bf10fe232c486884b0602170c2c484e11a520e3c09d85a68247048c93143b780122c3c2a4854b0a861fa451c852d15f62dc46ef836914aa07f410281bf069b26fca6342bb9f76214474c421f8ece2e7c4338899069a1d9c10f879d00ca060c1fc82c105762f448d1868b1a12472a1a6c76710ce087c3ce8ccf1066449c85a834d09ea461a1d9c4b30b4d064e0c9914c85a3002490582d1161d0e5643794c08723031409243678f3a19fc3fe83670722218c1ca83b71bd90e563fe879d0722218c9a587650cfe0d9c3db870b0d710e463b2879d0cfe1d14032863f21be1c2c54d43818b122e421b3c76517350d7e180888312190d0e004806518a202cc36e88f51e4e208219bc46b08b90ca605087a885cb00245b48b6316aa14b49d442dfa4fe0a6c4ea89ad0e5e2b8c5a98bdd15f10b4e0049348857b01940118b3322b6410a148c3130d7909a622f8db084cb035c06142638d163f845d841b1836206b42de8d390185094e88f8e890f560052125c00914722c845b18139026a1af20f5c0090ada0d2c1a7845503d6085c225839a83f30fac142945c83272dd427f8647156e299c89e91ae825b1bac8178af481a72c4c5b6912d15a21b4c520837101a62d640968aff061a07844ea891b135a07c40c980c501ca0e0419b8d51066a328c57481f707960f7c66488370046396c298817116ce09dc33689410a9626fc35e884b0ea61cc20f0cb4f0da6201495f86eb0d662d820c9c56d032611ac78d41938ada11ac5b68ad10ad6055c2b6845f0c0604b4069912d0896030c602814916c24954990412d81a62d6489686d3064245345ba83ef0c8e039c0ab85ef0c02396c301845f21a63c5495f93f522421b5c0fb89d5269e01849488c8b003a437c35282910cd2405c6ea40d38eee024a043c31521663552037c54b14a901464fa81a8801301bc37e8c4d0012267c0439101000a064c6d6805101a600244cf80870ff204b457780b305e22c0a096c193001236b4403805080df00246d68051010e01bc7288193025a11940fc8a4b10ae4b1c38d8de8825b44047288087001249d2043c7f905a6021a05fc0650045021e5f7812d220236b425680bf010d04b60f0812d004507861258009133e1fe40328dad032601446e280a106c607e48068315188a31446e9412d8ff231242c8812d1b5a39440f0424b825a53f4125932f1b5a021e028808701a651e2125c7f9189253f4004899f03f236e40db83151b5a39440288193201a31146288edf101a23da0f0c009201a44040c98051133e07e418a8db900de008c30a8ce51e02531428541b7a236157c24387110af906a65db85c30b4d054e3978ce70e59021e02880d3220200244cf936b29a501be043910100de2b741c281051452)) (q (ReplayFast.packedGroup 6 0x10ae004852c8847002496a441780124bba1fcc00918e10efe00493a2876f00246dd439b801234421cac00907350d9e0048ae4864b00245a542eb801228e215ec00916c50aee0048b0e84c7002443c426180122da210fc009166107960048afa83630024566419580122d72096c00916a9040658e8d0b16350386106935680b700240328b4b16d22cc436985d525e62d7402d8b21274e3c2c20483d111ee14643ca864b0c3627ac4f289f1113e366449688931212129c0e8843b21120e8a02dc00916622d2c9798b5d00ca4d245b4805b0046002436980e11b162c3a070c0090da618542a1839d0baa28e438e89f913ee314449a8d1b104236240f285a515f60f2c1f192870cd604bc1908dd91016238c3e988c7016204ec0c3842e80b700245a58b691662175403286d301c214b441089e51856040402d93a1292d040630895290a3e50dc4218293029e3c6c4f040e18642198c070851f029e03648a940e18cc60c8402d8bb928c632ac070405b832a016c981812d020232ac2008c3b24ed016e34682e91e1e0a5419384c5028e0f1c02d920e82034c0c0968cab080230ec78d8100832b0c845dc8663195604b42de84cb281644f4080412d828e098c0a7410198be1f4c61d81b100290386600814d17fa06c2046ccf705c2227a03fc5a30b520654807406f95fa1714579406580de087c1ca879d04c2040415d81010f3a01bc130882f025a023403f821f072a0d9c7ab806522b60c845de87fd283a005443191110c2204bc07082bd16ae25fc63a82ea85772ef41748f5709d234d400a410180121e74037826105d220bc1ce812d011a092403f821f072a0d9c03280230e3a2dc4192810113aa20143748b9505761bac1b58a7e857700241b38395043e01fc3ce808d049204b4130882f0e3a0194011839d064a04044ea8b71172a2014374806f05d20dac7d1410180122dc4032802318a20aec0808b4719b62bda15dcaeb19b62c1a080c065004631443d4891b10761c7408088210b8a17442e78a7b14522bcc3ae90fb061a013442589c1076d040662887fd00ca008c41d871d07960f848bd83e507c6285477a875b009a212c4e083b706160aec08043b78dd620144e98b8d13b62f0c4a08e09137e0e3e1188e851a16145c3cc432580122dc451e8b4d16ae2d7c5888afd0dd619ac186880513aa274c4ef8c8b123624d44a08675171a224c8e8854b1c120bdc1ef83b914a6162427284eb0d4a07f44df887f119624341c78301035234a409d42f78a96150c1868e5d03fa26fc4868e37037a06fc52a4261801204b4046807f043e0e541b3806500461c741308a4b16e20bdc51e8b2316ae2d7c5888e9f15fa0f34375866b100a39744ea89d303fa24bc4a08b8d137e0e8c704919e85ef00245b882f700ca008c9c580df0b8a3094492893b13d624741c08b1d16162bdc7d18d551c720c94691438180122dc49c5900714961bac58d8491161229fc9948d55220a0c9606280f1036a133217bcb4d168a2d1c06f86eb207909861b38395043e01fc046812d04920194011832505d627544e989df191631445c68893075a1bac66a82f704c20e043ae8b190f622c1c02683d1062a0dc448884371c120c0217bc39506ce087c03f808d025a0194011832505d627546458c51075a1bac66a866b13be224c4e98b8d04922c8c5888e9f062a0dc41ac89411c1208c42a189bf166624341db82f729b23214a9e4381872a0d9c10f807f011a04b40328023064a0bac4ea8c510b8a23dc95c839506ce087c03f808d025a0194011832505d6275462885c511ee0edc1c08abe876f02341ca8468875b2d1c5af85c51e910bae1758343968e16242c18ac908d22cb2175c6eb05d64b12192cb5716362d145848a7b11ee0dc44f594d718ea2b1c175c469172904b6004808d04921ff403f821f072a0d9c032802316962da45aa8f27025a14b457d834312760024296882113d6247457d8b5d0cd628e45878b71061a03bc47181fd040a0edc4df81bd298d04b60048065072a087c1b38b55011a01fc011812d00122da47938b4b164223dc4f8889305d611a41df8acc85d7002459088f713ca2d743358b310a862f2a096c7fd0f3a04b43088100825b00243ce821f072a01bc5b480651e4e20bc19080e10ffa0406431916b2839038603280231f760aec149911107961d24097882109660c942d3408d80121ff403f806f043e0e541b3879d00ca008c070808d01121cf409688630c2204041498cbf0e8e1d241e587f10d1612cc26a911100d630fc09780b904420eb492c915b06c6169c4bf891318ea27bc14d882116d104063fe879d025a218c30880e100fe087c1ca836700ca040401142b5a3aa3e0a12dc00916d22c8c5ab8f6b15cd040600482cd18e2096c79385c516e60a6c58c8101160d096e12d800916422b949ca81d084b747543838b730536045450e8b1916362c7456b8b01200e27743ae875b045e0f9444688151a1630a428b842c83db00242b4412d80120384046806f0f3a022439e87fd072a019421192bb17121a2c86f84d509ea13c491988510af6159c22593488247002432c40e18ffa1e747dd886301c2122c15a801481c33eec700407f80de1e7403287fb00fe0ba469d8bbd244e048c88b8a8680ff01bc070879d0d0a1d1c3fd806500fe248c17581ed00d645fc88b8fc081bf) (ReplayFast.packedGroup 6 0x14436e832500fa1b4c15e87550ea61d3c1d0859b08660c940de86d30c2a21144fe89ff111a193c17d83250da618540c38131033a03c43ff857b092a15f22cdc74f074218541758815114a104c42289fd111a10b21d0c61505d616fc2e38837196620541e588a5082606e442283a11ab10b9e3488461043e014436e832500fa1b4c30a82bd0eaa1d4c175874f0f1e1e4439082e70b361ca42d385bf0b8e210c41b8cb3102a27fc1e583a1114a224c3c14729864a185449a927a8b371c843698791064a18541758413138e202c2e381bd0b4e24d44c789f702e50b9e15e872100fa1b4c3c880090f1e1a44230821f00a21b743aa8753086604bc19286d30c2a087c3a7884313f227dc4fe89ff123a24d4446889305ce32cc72d8709074f3cfc3d242e78c2a0bac0f283a117020b9c40a8ed5079620dc2df842c8743108c0f242e78c2a00045c08815109622944df87831aca168a028c32500fa1b4c3db807d0da610241ce83250c2a1a4423082bd0eaa1d4c33682eb0e9e24bc49a87c100a21ca43e587a90b7e166c41b83cb074d014603e86d308120c9430a82eb057a1d4c3aa87c1135a24d41ce869108c219b43a787330f8a09f413f85bf0b8e01440d48837102a110409b83a1114a0b9c28390b509b6229a3e0c935125e18543c787910e461c843e085c7102a229409b85ab0fd20eaa3d4c5a50f523f4a3e5c7e90b420eaa3e2c7330b4609fc2a480508f831e3c3c887210b4e04dc09a89968f7f10ec13e83008f7b24d44978fcb026a520a173c6d30dba10243aa87530cda0c9417581e5061e0b9c3de892f07464ba439185991fa51ef636986dd0f6e0c9224ac4950c190b9e20482e70f6f27dc7d742e7861e24bc49a83a325d2202413f854913e901f634884610e9e219c03e821f1a26142c5cc407d817e1a4423088670e9e153c2a182d30ffa20bca5d87b71be62174a528fbb00fa0b9c70d87db0e32048a3dbc86729761ff43d58fbb1ca91ea636e831b0495183e49a860f097e168a307c9351282410c18d89f4877b21bca87406f877a2bcc437806f0f4652fa1dec06f0f46191475e863680df019403742c186b208c415483bc80df079457b806f15ea1bac05f8af909c20b0457e80a1100a384c4ea85bf0b96322c577906b19290b0605f806f09c2219c57c81e515ee2bd43758a15100a27544ed89d313be24bc5e18b8d11260b043f4854315de47ac6898aed07962bac3d684051c9e393411883a3086e26fc13c890d06010b060f28af700de2bd437584e1100a275457c89c910ce0b044178aec85830e74525406f95ee01bc3d482c10c1e1dec57747ad8ce600b4932477b8ef653a46a0477b9b2e23cc3bd8bec8c1f2bf49c5806515f219cc05f8a4b0f010b063d4886f15da019457c8673017e1ddc6bb8ecd15d6414c1608aef0a864e143078ad28f53079457985830c6e14c4577406f8f5201bc3a787ac8f6b24d488689c90f670c6435e807e8f5b26f429947a9a25a1ddc299406f95ee0794270806f0dde2b4c3d48aef0b0626f457947a98a621ad447a863680df079457e80bf1c2626f4037479d8b96150c628893522c11e6604a8af68a672bcc0f286370b0614ca3c0c543218a3dc21b6cb7305760db41b34775861e33023b8c6ff009d08f611e8c8c838b07142f5865e89471a2c25143838dda0e0a000c311000101fe3f4807e8df318247c64643a94204b2305c7ff0df116462c8860a8c1b164432146078b221832302c5910c0d006e2c8801a803b164400e45bb8b22181226cc59109b113562c884d489b7164426d41558b220552011c5bb004516d62da80228b6f16dc011414f829e008a0a2c145004516b62d680228bdb17b401145f18be2008a2fac5f5004516c62d880228283050401145af8b5e008a0a3c147004505360a680228bdf17bc01144c7898e008a2f9c5f3004518e631c80228c5318a401146258c4a008a311c623004517ae2f580228bd317a401145e78bce008a2f2c5e50045134626880228c6b18d401144d389a6008a265c4cb00451d362078ab48707002c1c14021871a0082000c00114e10d565fc83548e874454548410182021b720dbc037036d0dbe1b794d68e7f34347bc473d86da324239dc37b1e391cde43a8d4c8e6b2a0c10f4725a8ea098238dc5bd1bc1192638686488b93150c2e44717804e221a27dc4fb17d51c461f78780805700ac534470f8052297a384c06b22411c1e8c182bc8e0b4afc369448d8dfe123237ec68317511be6343923486cb0d9478b44b5811212d237bc67d148d1b9e37c93988dbf1a0c9024663a3ee0982020c38d008109363d1824c864f180463c4157864e055a1fdc77107f519663418d868c831a24a5b46278cfa189a31ed2b90db918de83081e48c134b7c36945c39f5209822decf150da516e653f812c8b6711b483e45738b72008a2b4c5bd004514ce0498aee8a63024c23c8d8e8a5b2bf41be82608a4f0764802426588960992291c231134d147e1e693168013002481b451d80121c92285c0090c79138e0048e1489c300245b842478012091a267c0091821084e0048212899b00245e544ad80124d8a253c009094d127e0048aac854b0024152449d801241ca010c0090041126600493a6873300241cc44858012209a232c0091ab51186004940683a300240e8445580121262219c0092741))) (q (q (ReplayFast.packedGroup 6 0xaec1b3831706320a4400f8d0306c227e45098d8b02b606521b0c9711b2a158c34d8927032a1bfc51d4291818a0c9417580d9088221fc14889f912e236542b1869b05f607e2148c8410f220762099c3630dba07941f7830b068a04cc042836102ee04bc2df86d3064a0aec148806d0be618548988d8a85231b4c36b8217085e0b34148436182ee006c10883398be601b2148c2bb06320c5c0bb85bf0fd21a442a7832505d6088403586050b5e16c40a78441000621fc42581d9037a27e44ff8971112610e453685631cde121c22f87ed08b909ee00686dd0d2211843a78cb30b7e0fbc15e807d000201cc219854f06160d241a583f702660214076827b00da17cc00e801b01b10216a2e87d3010909ee15d8319062e0c2c1a580c506921fa4369832505d6085c15c821106ce50e406c82cd088221fc0ec89f912e236542b1869b0ee207e6493819483b333dc63588a482670224042806080e701f421982bb0002076403e86d3026600240ca800d0dba0af434884610eaa1d4c192874f03f2186442389f913ee36646ca89ad04f601cc1b0835918fa1bb4078836308fe0d9c16884e1009204ac659904f034a15e213dc6d3064a18642a285470012065415e82eb0462269c441880b11fe175c8528bdb0a1206f464b41f98a8a151c336815f0eaa0c9417581f90c36211c4fb89ad04f608c4441895684f70c9430d884713f236640c3807306c20d6437680f101ea0d8c1b381b100923cba0fcc15f05d6271497585450ea619b463e8d530d3a120c4a68951128626dc44e84c104f62f6c45989b283b301f43698133032a003400082bd0eaa19b447189f914261b4c19282bd032a00247a786190c3619b44a089a111c626bc0af840f0822229445088fd129e07e414081d90016120c63e41f9914a250c3368bdb1a5a002c2248aa318fa1bb411a415f864a18542a18f4e82b71ffc6598321186a1fcc2fa85f30d0e01b40a7870903f253441bc8ec482670bec000400d8d22000415e807d0da611843aa87530cda0c94175815f0522184430a861b0c32124c0f28507081204cc48e851f0672229413e88e30cda151c2a2800d00b222044ad88cd1a5a04f40ad89b2801b15142a3866d07aa2dbc1d181fd126600344d8895b1a590ce648e85d3102a0ce45b781fd136d147e48e866d0f22238c7f685470a3d04ce0f282bd05d624c44d78133074616041ea8d6882671ffc0f2839d057a0bac13e827f114a20541ea8417025e04cc2db8569093e17cc220903909ad141e0f283250da6186430d82bd0cda0024283458187561ccc09784b30ad1147e17588a5093e20540fe8b6e8a0f37d420483cd13f227dc4718fed125e151c28f83a289271b4c19286190c3618540af82bd0cda0bac2048493032a002450989f913ee238c7f6892f135a151c283851f84fa09fc24f4507874634b41e78cb489271b4c20483250c2a186430d86110d221ffc61a82bb0a0e446c249858101e2147c3c39231108203fc4fc82d11b32355228fc49308820aec3ff866d1d26182c380822704820d9c1b68f61059a391c2a3849e8a0f3b143ff87f30d0e30d4225938129a216dc25685f50be642d44a3806c8523000417d8290892b03147a643798c7218d400a433981a225c448e85630d3e2dba19bc2bb08320e7428f8f0085f7153c173c77105a50a4615e87530eaa01f4000815f0da619b419282eb032a002415d92e5083227e44fb89ff1fa63654497889305ce0cb44d182fb052226dc4d3890b10160f3c0de87bf07450a4613f829085f71a747428a3e85cf0aec33692e513f23fb448e84191fa627fc3aa875305d6079417389a70e2e202c1ea800685cf19b413f81fd052308c4459419d8b0a06c20afc39d094d056e48a83aa80a306ac0aa40018d22118410f874f000217bc02880798ad604c403c8566826316d485d802280f33ec46d1939b0b6d01462f78837064e47ca003c1e5057613846fb40018d22118410f82bd00fa1b4c3aa8753064a0bac3a7861500a20b9c0038079082221144fc89f713fa27fc6cc8935111a224c098815f02b60b3400a86d30c2a1044422821f13fe224c4fc891d0dba0af433681b1000232cc1f78321213e396c15c806082bf0c943698615082221144fb893513fe224c4fe888d13f2366448e86dd0cda057c0d8821f0da64a440008cb307de0c8484f8cbd228d000615d861505d60794270945900022e044df884a82bf01e419282eb02b704140df8f0302b60aec1688439087a057c8aa8e9a82631b4c30a8411108a27dc4d6893513f21b7415e82eb0b7e171c65988811096079446685c70cda04c42cb90910522238a098c0750e6609ec4df81a91516238a003c2e70d22118410f80510dba0c9403e86d30c2a0af43aa87530cda0bac3a78131097a20fc4fc89f7123a26b4399819d0b7e171c41b8cb3110221f41e581e51176240c14080070622074c199833906f603520cec6dd057a12f42838615107e27dc49a89ad0b4e1ccc0978277064e47cc26c83c70fe23c6c243833682630b9c10f80510dba0c9403e86d30c2a1a4423082bd0eaa1d4c175874f05f6065474089ff11260de41d08c9702b602644af8963113e2554098858d0826067407a82ba874306f40dc899686f30bac2df85c7106e32cc43e88150796079448888a5082606e43c1843b06f20c0217dc69108c2) (ReplayFast.packedGroup 6 0x309ca0b44958ce64e12239c367043e150c36e83cd057604b424e91ac86f700041bd940d08c110ee1d283a3026e04d4391827d1016211c30e889e86f70aec36e8405094e0afc10f8001057a0bac3a7843b1f8a06541bd867306ce1c34668940d19a6058435f87f10d02098422f83d108e602fc43788710b96150c45784cd11c618444b689312926216c2b183a50de61252239c26107a20af40ca8673080a1b4c0048a131a1e1e044fb85bf125e188c1d2812f0b6d10ee10d83670dba0afc10f82bd06f60d2e1a5911b18590dee15d8405032a074433993851b32150c4fc80bf14261b4a1a5c6f51395082610488e914b90bd66d18572857f00043a782bf20a6118215fc77b000107e641b8c9b0add01f62c28324800301f43698001001e07e43a782be85df2dd4239911b16ea453427f8591262205dc10a8264857f04b404980bf064a090413085c50a1206c212fc34b069e086c1ca424190ce26342858d76801f0af412081950ce601f436980bf000204b43a7821f0a86097c1308867131a35dc0c18605105e0aec36e8e59270a0d9c386800e84bf07e403e86d30482097c0f282bd00fa1b4c05f824103f200040968759064a087c2a181950ce60bac48389410f02244c49283cb07a20f9436e8bc106420afc44582d2857f0aec10f85c10a860bac1b3836d045e14a4704840d113e2a54a5a425f817e087c15e81950ce60f843c04241800204b433e807d0da61fec3a782410dea3f1412687a30d6e38a424b82bf0fba097ca7b4241800204b403e86d30e9e189c33e87fb0dea3f1412687a30d6e08541208e2913c652a209ec67d0dea2f5435b407d800204b409e807d02bf044c169413d80fa087c41d81f9000204b419282bd0e9e065400484db02be04f4142826104c6175417a830506f60bba17ac325043e20ec00482bd032a04b40af828504c210ec38685d504c63b2c183829905ea0dee1e5837a887704b4386816085eb20ec17a837b886635ea17ac42b064250e2177c70d0fc63b2c3ed82f505de0f141e081470fe213f432442858ce6133c386816104f618441bc8e81060a27dc4d682a706f617d42f9882d00da0864142817086f720dc01191f3096634c427887331e361f7413b82f507910a9e2d7814f106e1a04a3391f284f71c340b0827b028e053c3408d310d6e192427f85b484f71c342db85690bea17cc69884d722ea01b428d81b9860e398209ec00103f201f426d815f0012065410f82bd0dba0aec1248673107604b419282eb0e9e0dec6fa881913f227dc4ff8fed11c624bc4d68893027a0f2c1e682b3079e20dc0f285f50be6086c036817104f609dc7eb413d8832151c1d183a504fa0a9c13f89a7110624244da88cb06021d8c21d8055037204f20afc2bd032a057c10f44db801206540fc84a986ce20ec15d84330951133e8f788330be647ca254c22f05760db46ce437b84c2175424c41618d063912031c2d900c504ce34084730d6d01f6000807d026606c203ec58104c20004096810502c2079467d807c82c30c9441d84cf02c210cc76a41618b0209841bd86dd000204b40b08325037e0bac3a784a909b6139c72d85ef0c2a325c004867d0dea1ffca2d9076899f0af4000812d127230ac2678a1324860652267c83b08650dee15e8001025a1604130837b064a06fc0fc874f1eea10241e6893b127250944978c2b032a0e8c33e8aaf0dea1c8c35b8cf5108a11cc26b84ce82c300040fc85810a3e07941bd84ed064a06fc130812d05d61d3c254816104f60ac46478cec82c307941bd85bf064a06fc15e883b02c220dc2c691f3155e065421994248b1b079436e8f75081224ec49784168a3f13b4130812d064a1c4436e84090a3e16340b0816d1eb51636175858d056609ea2c6c40905d6147c13d8ef3054e450a2c0c001025a1d3c2c085bf0b1a041403e458d8b1a04b22c0c001025a1d3c2c0858d812606c22c0c001025a07e43a7850882eb1c340ba451f820a0b42284d02f1bfa031469e81e508560deca3241f9800204b43a781f90a0e40bc69e8dfc89b70f2c1f0883704c112a61ee83df04f505d610d8cd102ea1afa147c4790ace3f8c5378cfb095201ac2c841f985a60a3c0fc821e8523039c6f681750ad90a3e1858001025a1d3c2a78509017e1ff415d84a7061a079402082911a6616ec3858361105e00ec0d281170896347c3418632834b37ac69987fd017e21447dd863f09b606941478658834b3e6c06c86d70186050c0368d61219d00ee89d944b0076144c03481a48a131b4c3a78001025a044c00481950fce0c2c15e85090fda0aec2538433061a284c0f289f9008236541b3851f1b421ba435c945128aa0854036814304c91426369874f000204b40898009032a1f9c15e85090a26184441f89f91b2a147c7cd847f18fa0aec186822f03ca01041b3451f82260654340846d090e16cc35b83670dd2368415d45138a2615ea284c001025a1d3c38586830d720854283c00d03c9130627086b106d9124e35e83f7918e01fa1b0c7fd23664a32148c3ef1aed09ee02c948c83f30004099c12d0e9e024a090c6e90dea07e203ed02705a501ce25985b4800301cc000800d861a0aea000c74f057a1d4c3aa869108c201f4000800d00e610cc2a786dd0da60794659827b02660b4c51980c50e9e32cc2df87e90a9e1a44192838d0242)) (q (ReplayFast.packedGroup 6 0x16fc000918104c232bc340903310ee4d94036857b0a7a2fdc308826727b21f743c3884d1b961b4a15bc24b10ea4b943088cf88497092c0ca826b0efe17f443a82b70cfa1bd467742b78ade092c0ca85e90bf209ac3bf88750a7e087c2a184a70e3a1274470891911c626bc09682bb0dba0004175832d056e13847f384730f0e48c40c3815288e71dfc43a87db060e11ca2b7c26b0efe21d489b42b78dd21c047fd836684971e2433985e90bf2087c2a1826b053e16fc38e800105d615bc4718931135e1cb495984bf225a1b7420482b704fe187c125456f84d61dfc43a913704d61b74187853f999a079229ac881130514a64188835059216d42db8bd72135148e26885b484971b7415e80010e5e09f439682eb02a612f412583cf1f66127a28fc66907361d1a28dc7f10d1a1a2c7ca450989961d2a1d5c92f1f22173c2a585991096220c13f83aa89fb172c88e44f1828e107c787814e883f134c3458744867f107c3ca8233067d139e059908689b71fc4345814f078d135e8f18022898f26fc814888289773ab42ed8dc288771a143d7843a88c311843a244819e1e11c43f6868b285911c63a284c508c3132c0364457aa62395207ec6a10d5219c4157870e807f1ffc07e803f0af5114e0248713096110ee2688744886319f467a43bb80da051c2db43b589a218942da4303899616d217ac78723450b5e2f485b485971a0c5c542bf829e16da15bc5430812211c4fb89350b92183a104c06b00ce181a0f3c5e70bd601b208fc70d05ad00be0a686290b6d00061048001005e44b4230402f8576047c2708303017e10cc15e86d304120afc10f80010d2200bc8968260805f079418682eb0eb21d5c21582ad178e006448e8fed005e034452c411f860602fc21982bd0da6082415f821f05760004175874f064210c42308261023e16fc2f385eb227a01b410e8fc5069e0d240ca8009018a0d8c6bd82b707ca1fa45e085231b39047e3a7800104120c0c2188461017e09841908433057a1b4c15f821f05760bac08f8623185a16dc2da81950012284c4fc89f71b2a31446c48bc1134e073c742814f0dd234c208fc74f00020824181843108c20c840f3811f018a0d3c68f821d059602120f3c2bd0e9e00041048303086209843ac8461017e0c8421986d3073a0afc10f82bb05d60f2c89e853f05ea11dc6bc8fe30a0a079c0ca8009098e50cc6bd814f062e177c1e485b7178231b447d82cd05010bd689e853f017e1b4c13b83b503ce13cc01141e7857a35e42828195001212cc33993db1425047e3a7800104120c0c218826108c202fc21982bd0da60afc10f82bb05d6079c2ef8a5d087609dc17a8d79032a002433994331426000c4fb8441135a047c39984b300450bd615e80bf08760c842198453023e1f4c6ec929118da0bd208fc3210776051c0a7814d0d06085468f93ab1d220a249178349023e01b429a86250cbd114e05f86d305760bac220868108a611440018cd1004650cc5e6814d032a1bd4646443b864202fc21986d305760bac1e08061078e4a4437e814f0882000ca1981950dea35e4228952e83cf1d3c0008209060610c42308321017e0adc0f383c100c20f1c94886fd0597051c0a7806d098e14fc238850483cf0adc3a7800104120c0c2188461064209dc1658fc51af2079c0428147292a053a165c303017e098421982bd0da60afc10f82bb05d610ea15bc74f00020824181843104c202fc230832108660af436982bf043e0aec17582b7043a0b2c7e282770877065400486732866284c6bd8317063227e44fb83e512e226b45e085630e66254c43d84bb218d10c62f48cb2860708242188261225a000215bc2b7060650e2218c45708621b4c15f821f0b960af4050854304120e74175874f08660db421d80090e4235e422f8481178236241f289eb220a25c40b1856289031e444e38a990c3e44ba21dc4330da6172c3ac854305760bac3a7843b1af621040ca83e513f227dc6bc8bc112e2366449a910d08be231c2b182290d7a43ba22bc4310da6028415f821f0a860aec15e82eb0e9e115c004871f0c4e29340f24457814210c436982bf043e172c3a784570c4e10cc2158d7a88af10c415f821f0b96150c104839d057a065421dc6d30eb20aec17584331af621041f289f71782231c3da4431841226f4000437b814e158a16bc12106cd093622b8f2484130dec27081e505761b7420282bf043e0af416b846104c21a44059893b13ee10c405f8543016624943ac8691079a0aec20282eb21ca089c126819503a219cc11894170eea2464068820906d110c613082bb05d61b4c1568a13123a0ec216bc0010e9e21d416b85e910610b5e36e837b03ca0f3427082bb080a129c15f821f057a0bac3a7854309ae0b5c0ca867309c613343cf877511c6021c7b089a112320314068893101e208cc11880ef082e0e8c0fb82b1025e1c8c21887530d3a1c5c40586cd0902227a218c12d0e1a058435c87f10d02030a16bc4d704920afc10f85430dba0dec0f283cd09c20aec20284a700020af417586c1248a1b4c2188f39282e238c7b089f7123224c407783a305620b5c3a9843a88631b741bd81e5079a0aec20284a7057a12743939075074607dc218893089af0afc10f85430dba0dec0f283cd0576101425382bd06ce11cc24a819520ea07dc0778919125a) (ReplayFast.packedGroup 6 0x1a3414582f4818700f439b805f01a6036c07284e10a9e030c07c89f913ee27fc48e8c75125e224c60e88050b1204041878409079a3484974933d066a0e8c0e98139059e3fc445a88fb10f63e4481a410196362afc83c86eb15ae025458e40f9807a1cdc02f80d301b63c02072c4e115ea2bb43bc800513f231d440286370dd61e62061c4e126762d1458c8af301860f3477f89f913fe247463a8893066a201421c86eb021e2d1c3b88ac481b7138430886151c224cec5a28b1915e6030c5a386eb0cd620144ea892f1282167c97440d381a618442f7856b00be43b44fc891d18ea00f439b84e1100a03142f7856708d6017c03c80e50b1203e46f88b1b157e41e437580db15ae190458e40f995ea1bac9798af681cb2c6457980c30881034e2f7856708d615ac02f8079064e00f42708e110b6e04bc96b81e301721b840a081a71aae1a34145860f0af2292c80687ef23460f2c64d847f0f0e07d411381011ece37d202fc05f0da61cdc5a788190b12034a02fc03d0e6e017c0968325064e47cc07280f90c2a4bcc3b381950a7e20dc1468157035e27e44fb89ff1b32224c14f866b064a18540f282eb09c210cc15d830d0122516470494c907e208c41b386e9137e0dac4868859036106be421883f08061e1c1f940e58e6e017c192803d093a039430a815113f227fc48e8d991126185415e800103ca0bac270843305762e041868c4b0122516450580f10a9630140ca800904621af411f415199b20aea072c03d0bde054202fc03d0e6e138419391f30a4a017c4fc8c75100a162437480e50e7e1a140d740e5807a1cdc27088050dd20a6c072826f158d0396072815706d506be39f8c051c221a1c34487f1035e112c39c92a280bf0a942928615064e47cc01e8c47107e100c3c385a706e6039402f45a7864e12843d28c051d7a1a1c39c92788a4b00f439b84e1168a14942d389f91b3231d440286eb168e301407891f08b4f184439b835e8a4b1cdc19391f3054a384427894c30ece14fc146852528c61f0c3e38061238e3c6a292c28d064e1f348e587ed0d1645ac26a44f1968a0fd65a386eb07e90a9601e85ef01f20546072856702a215aa072cc790ad647cc072860e81f317bc3b38837048647ca052c6150dba10240f283cd1e020aec1528f4313f227dc4ff8c4b1b321ef444980a50b02383c07c444192d63bfa1f8cf991f260d9c0fb817086bf336458342a5800e0aec606891884af1a2c26487448487132c011819f89e20534a31417f8712353a0aac86904ad017e2b581e302aa05fc1f8805f0a490556944902100ce14920a8c1e309b1030e5a78409163100f6152803c80a31ffc61a403d86be1e5c01e80e700a202fc2e38e5b0c0220a42b6846b1eae200c26a935880a300f401b835f01ce0d3c2e385ef1cb6180c30082110ada16cc235844b018601440aa8579033e2de201ec5c719f6396c314835f0b8e1e5c4148c2301061a2c01e87fd036e37b201ec35f0b8e1e5c4148c230106110467d85ef0bf200f42d383a70ba616e4121900d100a27544e98c8b18562e3466a8151188e4b321afd24b007a169c40c835f020a039c01b8fbf0c8e427c69293f503ee189c2f78e5b042215b422f846b0c66112c60291d507ea18d45ac80d327a22e3c0f04635a3aa49fc62392d1251518ce20191472019189e8a6835f86be34943138e5b0c5315b4235911b0765189e1af856a8c4b1bac5ac44d980463ec42db435f99d6349431285ef007a169c26c92cf074e0d7c4fc8c75100a159612185b889b330cc2b285ef01d20c9c036832102ae35f461883b701061c6424391c70a6e136400a845d133a4f82312c0e90c1d0d7e1af93451691183e65188368c17328c65945fd8fd216a22d9c3211d660a3438480612522007426a85b282a340345a78ac5160e2c640a88b4718d60c543fb45d7884a00721d9c34f04220eca1facb4f1efe063458343b3869e085c256435f8c2a477a152c327216907ae76f937f069d00f60f58797057600f492583250da60a94073914d0b7e17bc72d8603105a324c6c5861506ce27e44fb8d99126a0d7c36e81d10d0a1e6c8d182b90dc60eda1afc321051a1c249a7812f0766472a152d24b08661b4c0f5803d064a1d9c69282bb05d6169c0d881bf07ea17bc72d8d8b0c2a0a7c4fc89f713fe3664449843d25e606542e984a7054a303c33a8e9b0e7a152c118835e8ba71d9c6118797105a396c1908031076e35f425643f5857632cc3678837094e1b741e58ef3127624e44978c2b074a362c09784cb004507ae0f5924b0da507aea0683250ba617bc15d8d8b13f2266472d83f51a4a1274000812d03d62dd422f86a703ee00dc84f41eb85760c942e985ef1b1627fc44989f7135a396c1fa8c33081e349409685a7036206fc21e82f90bae1ffc60287a5036e3cfc0f545d787ea0af4000819500124acc4d1827706ce085c63745d38bae169c8a683250576103c15e85d31b16284c2db81950e723b122ebc2bb081e184442183250b4e174e4ff8893229a06c40df84390796171e41b8f9d194516cea3191ca8b5f2fa403645a785a2299c1b6459b87ea320a2c6cefd170a2db22c0c22901a915ce30b88a48817102c4be456f9c22493c3dc91f48a7f01b472d856b02fe20da239c7ab10ce30cc3ed43ffa04e11e48178713194a0ffc35a89910dbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56e0218b4507ea010c01e815a807f161c4028ac50dd200fa0adcb290ee2223a028c05102b60fbc65181472145092e2f983028483449c2fa85f3216a3f1a0a9c433108104e68f784cf0bea316209bd37d163a2bdc500884105aa4cf2080c91b28f6250204ec38706a501e6375946e80bf2c545778ba7081225ac9ef404390ea010c219805f0ece01e441881010bd101e615d940d03ca0c34270871d007a087c09682a5032a19ac89686dd079a09042a188e30fd652c4043809d0f3e24c461b8233082e0e8c69b813901ee40d448088c280bf010c3698875057a092c7de8043057a0aec01e86d300be065489686dd094e0bdc27189f7056d017e021849d0da60af400082bb086600f410f82eb225a1b74253805f0a86250447087eb11c6249448c8915135e50340f284e1079a3f9c97480791a32054c09c80f38f1e2312021c03d01e6503416b82f70202010c59a8b6115fe2d642a1912d164a116409b8ae8820350343b38875225a19fc60a8831049a3964137826a80870b5c17b80f3281a13843b3871d10ea00f4896900d1496040417a8b0916062c2c33580428203138449c89d30e6a0a6c4028587058a0404333933c85eb30ac5c68237247e31ac71393fd28fe0d6445082310d961b243638c0b06a90b5e07982a58ece1e6c3428747049b21d444c85e11b4d08de6158b8d1c4e14aa079c03d225a403412682f701e62cd45898b67164a2d841b88543062a125433988e10fd62ba47b080871232245411881370d22503457f83cd1a4201e468c877507460f4c13c83af117d04de01e8b3510ea161c2a0871915a219540248487004212c423e8d0305ad03ce12682f7225a403401e80f316062c3458585430ce6284c4fc88e3281a292a079c327046e1ddc12682f7225a403443a8645007a503452580f3100a1ba409b8543054a367491f89f9123a238c33486c50d72235458e42a58f0e357a09bca21165e2c545968aef174e4c4c1e68e0317e636744fc9425026a04dc09c8231098e236a079d00d13aa274c15280f3123630ac334870d247e1ae49f18f8b24e503ce80689d513a60bd46158b8d0fce389c91f8c6b28fe0d6451b93e3071600e40ee88a1213a03cc33c8882864f0934896900d064e2c245868b0b0dd651bc509847f13f231d440292c50caa0db2193c24d05ee44b401e940d1496138493f900d05ea1cd440285870a860b14080894111c251641e6892513ee246430e861f066a48fc06488c485ef21d42f486230a510bd680689d513a630ac989923f0a8635249f1424da25a403443a803d00be093459a8b1316ce2c942a182f705ea2d6217bc3710cda021c7b080f1044e1bfc2478ec50c5e3232126c875049a0bd63bb86f50cfa371c6bc424d80be00f4a06857f1496138412682f71236201437487ff05ea150c2c389410cd233d41938ac7091e53cca1743278cda1a543838b1e85ef292c27087ff18890bd6595837f04b32b647088375017909364e98c2b247e0964780405f90ea50342f4862300be0b5c126934085af39643be42c5a2de2bd2152c9d513a630ac98988410a864fa4939426f858a12943a58f7309a9090643a85e9113108dea0684e084172cbc3368b2a83f30dc458941f5809230220abc53b08ee055a0f0c61d0a1e168a0d7c6230aed069e21e8cc50871055e2658504817b123c05e95311c2105063ff8d7282630dc47264107828a16da061c6451539024e3b9846080bf188c16b403d8126017c120805f007a1db4816403d8126017c92181950da600f40f2873700020af4004867301861b7418784091c0637d411f89f9000a238c259820b19e6168409840938126017c4c68d770eee396c1628bec81f3101406940db91f6202a049c05f0e6e00f43bb80c308f2024c5f681f9041600144a440c380be1ddc01e8dfd01262fb43f8902f064e32944ec85fe814b0c443554079826e4c2a02fc05f00f2219c689850b154e2e6203cc05f00ca017c2a78737007a02fc037807909c2030c3fe80a524fe2c6c1e6830f16a22d14516849116124c6c56f80d3124a24ec4ea8d55086e20142dc80f105f21ba4401857d08e6219c71e84970acd034e1e6830f123624bc33a89411a420cd497483a30a9604d40e98589110a22ec50140c380be019403c803d1496029439b84e100be01bc05f854f24fe030c06980f913aa246c60e80da81f3201414d826f0dd2219c68988031dba1eac1828ca30fb5036e48d81f1017e15242a5854f13be224c06d83cd1a42281419a80e583fa26fc442890d117638dc0de8cb881b7277c449891b03e22c0458e86eb017e15244338d130796397410182f681a749fc3fe80bf1282238449d89d51232201460e86eb10ce2c745ad8b0b272625a41e68d230c22193445740c394522c645a48b07168e1ec41e686eb1792397440281fd13aa274c4ef892f12823e445c6889325d2152c43d8cb11a4604d445a8107140500b60168236814b017c3fd886718ae1e8c54b94a51c6101e68f5805f80be01e45ac803d293a182457f8b25079a1cdc0f089d512360cd406286d31a4207f40f892e704922d3c520856b0bde1abc3b892cc80f3017c39b803d0a9e030c192807909c2029203cc03d0186079402f86dd079a10242f7856b018a01e4308884313f2247400340798bde159c235856b00f20c9c2db812f25ae02e437081411c06) (ReplayFast.packedGroup 6 0xaec01f81e509c20c3402880eb0dba0f34421833713f227dc4ff8277123a24bc449851f01de3d645058e6500264e0a075c00f0ece047c0078767033e47cc810813d01d631b414984db257503ae8f983c5051a03ac41b405181260aec01f81e5061a1384219812d007a087c3698043064a0bac00786110c32186c0ce8051032a19ac09e86dd0a3a0f3409c8931127a27e41d184371bea0b6c1508a8d221104f63b3819f23e604042b4828d09a6465a028d2f3001d00fe04982bb08661b4c0078767007e014436e813d06c60db416881710be6132c41b83cb033a210c26b89f6833b1844125417184821d9c85a86cf0bea01b4183859b042e2a4c1a4817101b21fc499f84d31dc209b209ec0930da6003c02886dd025a00fc0ca866b094e0aec219803d043e010c17582d3027a210c79989f913fe366444993531ea2393c704823101e20d9c4db838d0092242c09581b5034d04f60498043064a00f410f82d30da6003c02886dd025a00fc0ca866b094e0aec21982eb0ece184432586190c36092c2af8139216a1b3c49e89f90bea10f46fa806d05f21e1c549841f0a2603643f6859b17260d3a09ccd9911c627149a9411f8be6090a080c24b0b6e03ae2fa806c8127003c021803d24d24bcc46f8371081e03ac31e805f062a160c5a28b470dd64bfc19f809313a503ae01e804311be49a4207800f008600f497992690202160c5a28b07168e03ac3758e068203010c007805109c21d9c0cf803d25e649a49e482d314422ca45958b03165a1cd457789d513a6277c1868c8b123630ac5c688931c120d6c5d991d1020221143c38793083e0ba478d80a304ca2314240878306f20f2c3e9410193be224c30886190c36034c44484dd0b12230c8f980f70ad2408426980a281d71d9c42088430f0e184420f82e9057e17d42f9806d08e247cc14684da81a7186430d826a812730ac5c6809188422a7202fcb2916062cb439a840f06e227544e989df18562e344498b1527be3bac727841b17f6146401c889f027901463b3819f07de32cca2e85f50be6234201fc00f0ece010c3cd868508762ebc20f87470996446c85a86cf0bea16b42d8809308e20a2c15c828708520d3c00a80d926ca03ac0d9400f808600f401f805f001e0af40af81950ce6074c02f82bd007e010c01e815f032a19cc10f86d300120b4c15d8051098227e44fb891d01220794186810109520f3409c86dc8123017c021803d0da600fc0af8009032a0b4c0488041094e12a2048c03f00be0af415d86d300a227e46ca811f007a087c021832503d20672028c05f05761b4c01f815319b20024308805080bf017c01f8777008600f4169926923ae044c1378a2116522cb49508b03049a02442608bc5081e27dc56c80d300822bba137c5830a862c1c7bf8b47081e063442086730dde27e456e88e300820c342994091a4d20b4c08991d714422ca45d38b2d25422c0c126861509820634377840f13f227dc4ff8ad9123a36644d68893008214cc048830d28b22e0450582310a96302c35e88ff27c909365948d8b1605017e01e804324d2475c01f82d30226093431e900d00be160c5838b471a562f144b58add00822bca02fcb2d1606017c5e2804115b1093601f8777008600f41698113049a160c5838f7f168e063414286ef15b9093601f8777008600f41698113174e2cb4581818d050a1bbc56c41e98eee32cc2fa85f300da087466f8a32827b06fc48481a680a31ddc37a8d79185a1ffc2188da300a104e609c877704f61c340b08379054e04f441b87d30bea17cc3f88648827b0f2c41680ef09b23dea060c7f11ce23c6a028d07503d219f43bb85b50ad217d42f980c10c9204f201fc043007a00fc00782bd093a01440e9c043064a00f410f85c10a861b4c30a82eb08660aec4218f3328b227dc4fe86dd03ca24d44d68013221a22341f785c92086168c09784bf097a517443f8277085a1e443974051807e1b4c15e812d093a010c01e800f043e0c94175824d032a00242c284330576054c02889a313f227dc4ff85450a8e154c4cc8d99135a224c35392b303a60a8c4db8883147e22fc47f84231a5e439407b8e0f2149014602881e50da60aec941815280a31b4c096803d0576054c4d189f913ee0d9c47189ad0616129c95983ef00a209dc1e3814701da182c1d98338849b00f401f821f00860bea01fc043007a00fc934405186420fbc1c692c324320d2407185f3234900fe021803d2552010c01e803f00a2160c1378043007a00fc028858706fe0a942784051965209340288b0284df00fc13785830086274c615835e84df274c6158cd9007a2c0a028ccd913f231d42c4837f1582025456c403f8086014430a8b4507ea014430a8043007a2ca45a4861104de2c1c2078371108227e463a803e84df18545a2861f0c3a1e4444e88a112a22c1c3608b29145209bc2c3837f054b2b1404a8adc84df150c33689d513ba25040018463097e119c469415b9a562c22028c15b00a200f42c1824c84d701ec1d08911034d09365958b2d174e1bac0c68b0280a3056c12680510b06138401e826b13a630ac9c3884080a300f4028923f13f231d42c192b104d509360ad8611007a20f4126858309c209ac4e98b8d10be37e2126c03d00a2160c58a8b0306e20934135c589100a2b04374804e849b274c5c6885f1ea1)) (q (ReplayFast.packedGroup 6 0x440b3c555003105160028b5718a202cc0758ce91636485c01e4141800a2d5c516837d100a31d45528b08827b188c2a0865f27e216da03ec12b019e15040a0807d027a1ba48ea86eb00922d84518814509622c2c48e845f06d20d9434e86950aaa0cc209ec0cf0256050403e837d027a2d843358a41100a27546458c510ab23c4c8478d811016269c0aac941061a2c4a09ec37d019e20144ea89db13a631d46458c51178630ac66a908f027a05165528b0a80fb00145b68b5f000a19ac3758a3d06fa041440289d513b6274c2ac8bc318562e341ab81451282151c4db8b112a0e01f20a2c0051afd050609580cf276603dc0a086eb29dd05060bf880513aa276c4e98c75191631445e18c2b19aa423c2c38ac9027b19ac1ab90f1148504ae0028af515fe033c1628af715fa28542708aeb100a0cfc4ea89d318a243c46158b8d27fe04ac09c8f7122ee0acc6c48ba1101504e657584e10a822bfc3228623038a538475a8841153a1e1c2108481149504ae0028c5119162bf41628ef515ea0284045811f8ab61a8208dc00505761b4c13082eb08662a22089c3d7282e2092080c86f0f46019437f854100e21f843ec86310586341c32e40f98de2080c3af89d51916314448d8559211e36047ee88f1101600ac4f940d78c4615ea067c7710446001406b821f03ca06c406786d304c20bac00c82ba81af035c07c92f3000a2ccc595820b01422f7412c40f9a5e6412c06b87ff01ee02842c3848f0afe2b2c0d7830d0cda13f207bc0051b5103be3118e1081d700145ab80a11709035e9ff8aee8183150c10186f10cda364a021c5490a9621fc45486bd008606a2056c8a1137e262a01ec3790079017e79f8ebe80a316fc2db403d8a4616dc0a68014801f53442b5400580a2017c0028d77131a060c00780bf007a18143108e5880fb22fc45280f71b35017e002800f00de02fc01e805100be0bac10f83250a86170416980650c420af424e82bb0dba292c20283cd0ee201f4457893b0c96348a051c68b08fe3e6a03ec19505760c34271405f800a0194007805109c2001403780bf007a017c93f88df00fa150c5108b29165a1cd431089d501f218f203ec005001e01bc01e805111be0c3402f927f12822754075405f801e0144002806f017e00f48eb82d311be025402f85430b062d1456e866d235a18841e6863c80bf014401e82d3000a01f4310863c801f0014032800f000a00f4056948905a6087c051819500820d9c15d80bf0a860af424a805f0db902b60078005017e00f406080d703da50341698049071a219c900904f015a181206bc03d281a017c16940c1807a021e3b880b68087184c2b9400f800a019400280bf007a021ca4482d311be0104051800f0c7a101418a80c10a86160c021811a81832cb498d8ad8814701041a54087800a02fc01e805105a6237c1b880a324fe003c31e8405062a03042a18583010e52c40788227253e1c641c6804910ce09c4094812b068e3222060c03d05a60014596931b10ce2b649008ccf071a0124827806d015b13fc5fb40a3807a0dc400280bf23ae0b4c007863d00fa150c2c18b450cda52c41138e1a80fb02541b88b2b15b20dfc4e98b8d20e2355202fc005007a059a028c1550009010e5a48b07168e2c6418a89c8801f1884002c005008600f402884e1001e0bac19286d3043e0aec0f286150b82362c2a1830d0b0a312ca2c89f7181e077449a85a3208611340568191110a00fe46180f6801f010c01e926900a21384007803f0cfe00143b38043007a0b4c9e488df0a66044c3859455081e0c3480886b703ee11b402f8583168e4c6c56e81610c92035c0fa817b02fa413202fc30d081e2884594824d165a303c4fc89f713fe19d475d8231123a224c0b08cb71702028c45b80d480a3017c007803f073a014202fc00f007e19fc3b38043007a0b4c31e870b2342030465982ab07f61adc735829508da05dc132403f800a003c3b38043007a01f401f805f064a1b4c10f812d057618542e08faf0a863ccc07789f680bf4b64934805f01270dc446f405f873a1c7446f92f3062a017c04982f513a501f603e83250da6087c09682bb03ca362c30a85c10a8627dca2c80ef926a19a41cd8a270b4501f6934807d11be4bcc66c89f918ea03ae049873480fb138438e861516522d145838af30a860c3403e92f3012501f620789d513a625043358236807f00140078043007a00fc19286d3043e0aec36e86150b82150c6c583ef064227dc49a85a500fa04bc0d88c6520421f4c636842f035a15e42439022807f010c01e863d008600f4934803f001e0014021803d028201744fc80b598ea2e52049d2ff0b062d143758b4680bb09342c1835e807f010c01e9269001e0cb40028043007a185430e861f14522ca45a28b070a860dc42078141168e1bac3358805067e27544e989df114a2284645801312822e3444988e71182000c23193c9239a1a9407b8c8522ae4592002c00f007e19fc3b3804301d6014400281e509c21b4c15d86dd079a02d4386816120221adca2a81f7043211b43248d37028a24640808c2b00b9001601e800f0ece00fc07580510086024c002870d2022058410c867f0d6e11b4a2a8649028a0404308900d24d23bfc4b585328127010c01e863c80a31c2c33d403f812604b401e821f0da6003c3b3871d0866) (ReplayFast.packedGroup 6 0x145af8c8b203e13ac3358b6d06ae36cc96d8b651c562104633819b0152262a023c04f00ca001402780bf008e2d5c0808b450b8a028470986e9032107361878c3c830700140e64047808e15bc02741018202013a023c04f03ba011c37887a303062b72023c1dd008e013c40289d518a202fc032832883bb1e9c0274047809e15bc02341cd93aa06a66bf8940808f0014027806f25f6170c0238b1107be39720a0c3d51241011e00285c300de0194a4592fb15ce41e44ea8c8b0d4a2d9439287550ea628f405f80110a9e212c4a58b11061a3e440234057937e2502027c057009e2d3c359800500ae013c5a78a4116b22db40a080110a9e2ba42de820320f227546458c51211e3ab47ee884b129606a4733404f809e03ba0b8cb07081e0ab202bc04f013605c2029c005147a2c8c9a3830f079a25ac6fa8eff18d6073499e90b708720b5454689090602014c02b8a0b209210d20b8c00502821b040b88a2d16ae07745c289eb13e224744498b0903d3103c1d841dd800a2d5c0ee81a984c606a20eec00516ae06be050874f01f105c60028011009e0504077826302e206a408e87a50ee238444f286690c2230ac5ee8f3d06bd06a63a780a10d0a1e6c37f819d8e8e29ac3ed82e3061105c602780ef024d052e2f8803c824f00143b8866281f31a143cd87470dfe150406887dd0296416a04dc7010f4a38442478c05024e08f41bc404f81f2013c0d480638d662d3a027c0f9028200440278171100a1ba403192f30e7e02543208e11180a04740e983e101421fc409386110e7227c417c83051e46515c449890480c706a407c405580aa27ac4cc891d035d01565c289e51856389c1f089eb123a1bec4f8889313da26c4336817f11ae24240ce8e3700aa12dc0e08be70e62043c3c8878f0136354418080632215074e00292f30e7e3844602812729a215ac2b692310c1a13fc29b859121721f720d4c0bd002105c602789d518a2004408ed2f30f4a301404594d1183d013e00280f90e02004405e804f0cc502f63808541276e190447580bc801f1e940078c0481f300140a080f916ae2d6408e8b8513d631d440286e902e2064602785b882e300145ab8b8518a205c206ac05303fe0bfc559833b087e0c4c0e088d901a905c62bf81458ffe0bc208ec005028a2d5a07cc14101f216f40028b6d15d241e44ea8c8b25324bcc5b340f9828200442a780f902e204743788a11032219141f08b8513d627944f88999123a31d461588931c4e06a446b8909035e38dc0ce80550382043c00c857e835f0a7c1028a2f232a425c0628d430d4d06a60bf92f3077d06764848973101638dc0dd858a82ff389c0bf419195ba50443c381838b123af455c4171800a03e439292f3291503e60a28005028200442a78a3d0b862b9c97d880504b627544e989dd13be0e74645891b126a30ac44688931c4e05c40c88183015206f40b9861501f106460029419190905c602a84eb09da1394352914b0fca19c433790ef0b52232c05388828153001440289d31856389c4ef889313aa24d448d8c8b147a05c40c183df21f635d419986a5015205740b187e9062217f421c85a5088a104430e8b82830700147138a3d14a6202c0bfc9c727f62a620b8c005147a05cc0b8417b8dfe37ba0b9c16b02da0cea0b8c5350bc505060a0817101de2bcc2c48095157505c6002814115d62bfc57a8a1515fa05c40b989f913ee366462889ad063e01346e9890325e620740028afd0ba228542e7884b1b4a2bcc57c901d02f61e1c05e417b8e5e1cb485284bf0006439a0b9caeb06ee2bfa0b8c00515fa051697980a082831dc407d40f985c205ca068c5410dfe1f62008c005002203e413081e5043e016c000849d01a202fc00684fc81a3001407c8011064a09840f2821f0baa346c4f28c2b00b61b4c068800902a503e62708005002203e45948aef16562ccc1698141166a02fc03287710b8a02846108b2c828300145998b2914420b9c59686eb100a27544ed89d318a22f0c615908f1d5a213c67b889a81f3004494a8005002240641698583169a0f8407c8b4f017e1dc42e58b470dd6401a07cc0050b0628a45a682d301f22b7404a8b4711be19ac186811300310346173801189c20042067c00504c21a9c5be881e8023033c008812d032a19ac10f80d1000a0794130842b02260cd4a3289190aa22382089c55d0aaa431468d40d18022141a060c5dd1d9d01661f485df01a25192028c1590a720fa475a8623200e067c0284011800a004459580cf165a1bac5bf8b3315de15040898059166a21bc417927d162a16fc8fc4059800a1bac5998a210c8a20144ea89db13a6277c62890f1178630ac449908f06ae05043f480c100b2226c4bc873b0b150506375880513aa25041868b0282270df457740c187d2401c0b58bc8802300140678011017e019493f80c116ae028491b84fc8183001400880650182028405f85cb0a82033c93f854310de01bc2c3862d105e33e433282091a0e044c0e18a4f04a648cc00a411382262afa060c0050a82004405f886f00ca01bc5b281410c5a20bc67c8665164605f418785870c0e030456784ff15ce01245fb4141800a14b2095c5b700fb051c75a819e8023001403e8b5716b2033c5a88a2d025615040a086e923aa161c56380490caa12c42438d0308fa14040a289251612))) (q (q (ReplayFast.packedGroup 6 0x279481a88e3125a47740ae8a02818f0f5c187875d015e3ab42ed89e528ca329c496815d25c1013e002826103ca1b741eb82eb009e02bc40f84651b6e27ac063820513321d0a057c75d18b5013e1eb830f0bb6032ca324047800a011c0278af516ae02bc0329237014245ec5c290f713d6031448e8d9918ea0ccc40281f70dd21ff40b18c4111ea03c458d8d551611058e00280bf00ca2bd45ab80a1170a27ac0088f5718ea0ad46cc891d16a22d142dc85c510063cdc18283810732507478d933f04720f241e081c903e903ae0028b571d1e2d12057c005009e2d5c8bd80af0c8a2d640238b5115ea28b40b1926124fe2d4c05080eb13da27944f889b11856224c39693fd1d0242dc28888a1131612fc2ce80a511c1058e002804f16ae2d640238b5115ea28b40b189d513ee2014584840f178e1b1c420416b934a043c91c4163800a1c740278af516ae28b4628891b1a362e142768b090c860da40b582b1155105064028e2b1c2627542c993ca815f00140278b5722f62bd45a28b59015e00145a28b5713ee2c2427c840f201102be0028b5718a2346c41c8b08809f001402380110a9e013c05780bf00de05045af8b4714621714032927f011602844f589f11ae22f7448e889316160c34716854b0a920f840f8863b06d20bb40b181fd0699050600280af00ca19ac375806f017e013c02380110a9e20144ea89db13be322c48d8bc3112633540b98b4d16ca060c64087e9033e0f7c0de87ad066610fc10181fd02820c020cfc005017e1bac402866b00ca060c3f489d519162d9464089df1126276c5e189ad126a246c4e9819f16220ee43a9884b137e07f41188e850e4622c20cfc6eb079a34843d681fd008626fc3c58753109505ce62880a11d1e0cbc5a440af800a013c02380af16be2d1c57b8b6107c205cc4fb8b0b2582402466c4173800a2d7c1f08c511a3620e458540af800a013c02380110a9e1bac40289d51916314466a80af16da2bfc5a780b31d5a023c68d858d164a16fc2e2807d004616dc2698f1b06f200144ea8b6d01662c941f0829316260f2420188bc815f0014375880513a630ac4ed8bc313aa3144645866b015e2bf4579812b19ee05a62ba89e8815f00140b48b4d0dd620144e98c2b19ee1624375880513a630ac4ed8bc30cd60d5c5c689d502e61fa40cd840f108202bc702419b800a2c420b9c005035105a60b486eb100a275448d83e9200e01dc101817282d31bac40289d518a219ac645812b13a630ac4ed8bc318ea27a420986e482ab3aa41198246811f1d6c2ec8e1280ab17b43b48242809f458c027405183423102027c051009e191402380110a9e0154375866b100a27546458c5112363354095808f15fe2e1468d875b02aa23e47508b1282ab1bac40289d518a22e143ad866b191604ac48d8539109625940fe89bf02a9023e12480778dd620144e98c2b13b62f0c6d989d521e219ac6458c510256277c4498077011e104c8b48a51034d01de375866b06ae36cc4f4807b07ca2444956900680ab0144023801115ee2d8403b893b0a8201542f286230cbe06d4960923880ab011c0288b6100ee24ec57b83e113ee42dc492804f0492004402a871d16164b04186852a80ab0f84322854f01422d6c02a8b8480ef011c57b8a310c8a00442a78c51211e2e1468d875b00ee23e40b58019161501de0238af718a22e1448d801100ee1a741b48b0a80ef31448478a31170a1d6c29c8881119a01344e0884b102a246c1f090fb1a7e02cc49a8c8b100a25944e989df18ea07f461588930dca26fc85b841112822e8c18980a50c3a201471589d300ee30ac09d8d6d097216aa095c75d103e0abc35141018dd620144e98c2b13b62f0c4ea80a907b64a5a054cc5122e61bac335835721e2226c4c48a1680af1e1c5f34051800a011c5af866b0dd62db457e804f04921914008880513b6274c5e18c2b1b660144002871d0dd620144e98c2b13b62f0c4ea891b19162bf402b80a90bca188c09580528153001433586eb06ae36cc57e8a3d1c4e22844df81a880af001433586eb147a0c440fe8d5103e20ccc5fa86a502d208ea028c00516be2db440289d31856276c5e1835713aa28f496d8e2b1082066c450898b16220c347428056809f0404027804723aa004414d89d51916314448d80510f422ba2028c04f020202a4023829b13aa314484791d5191633544ef889313a630ac4ed8bc3016600440cf81db15ae01441f090b713d1076e628891b19161e820cfcae103b6346a080c0a9009e011c8ea8ef502022bda0c8c80513a630ac5d0880b07ca4a5a080caff100a276c5e189d318560d5ca028ad313aa322c54f8b8d142a1c7457594e101f64e7c66c91690272187c4e140a9809e011c32280110a9e04040544141937e2432086c5e502790406050927f23aa0a6c5ee89d514220cbc57140a98142011c8ea8aff15ee2be45699167100a30a471582df13aa274c116822b191631444d68c2b239a273c40f8be710820e7c100404f800a011c5af866b16da4bec5738afd23aa1914008854f05361c944ea89db13a6277c645891b11222f0c6158893009e001438e8b5f15ce4bec80f84eb0cd60d5c6d9874f15fa19142a780a91646040471385e50c46067c2db4101913a26ec3b083dd05fe33b451780d5021a0972054c005147a05047db8a52809f) (ReplayFast.packedGroup 6 0x77405989f712760f5c18782eb00b229242048df5216e10e463587951ac5014e0638052827332145098aa880a7076c029824901a5031e01685410c46057c9c580c715de2bdc57684090272459c57c938f02e350940b3c5bf29d504e6576802d02ce2b4c377809d23f2274c2df8c2b171a04f420d813882cf001c33f85410c46161c55d8453038a11dc32440c7a71600b40af864502ce05c40638805040202cc102893b13ee2d6c570937d05fa05e2063c9d513b6274c628891b018e02cc4f38bc31856360460e8b1d15ae2c7c9fe86ef154105c60b3938b005a057c322800702e202cc4fb91df016627dc492830f201a077c5858c6b146e541c4c541718c462c540b885870fda1a04341942d157d059e9c5871d02ce20140fe8201016624ec4fb8205216e04da102c20904071bbc56a4201963a027456b41fd82be001c33f871d271600b4311864502e202cc492893b13ee40340ef8b0b2a0e04da0efc0b313ee24ec20d8179a16e2a720b8c541162a161ca2a8abf038a19220b3c9d518ea246c0598c1d154a2c020afc02d0ef6001a0a8ccaf02f245f2016c007005a057c00392430059034e131824a805b00b406981dd028b1b4c192821f0baa016c08dc001001210cc67140d3805a49a401680d3168e2bcc51481a116522c1c072c1670e99034e016858315de06f45108b2d07c22c0c2078bc7107215c43639006818f06f40598b14812f160c0de402d800e00b40ee82eb03ca1b4c0ca83ff06ce0aec027c22f178d00b6003802d009e2bfc0cf8b6115d21bbc1f08f5d200d013e016804f168e2bcc0d08a2915ba027463a8170809f00b4003804f100a1ba42c48479012e2ae404e8ac8809f274c6158f87009d023657c93ad0dc9013e23c870b205e025c8d88a6f208215ec30884a0808f17c4036402d83da001c3868479204e26446578877206601b45fb826727b100468179027018a16fca3240078022458c0034011805a011c00381e503ba004421582eb03ba04b4369804f0dba0aec0638001170a31440a2402d808e065401686d303ca04b40ee82eb05760c342198bc715021b1c34e8f05108100b602381dd08561b4c003864503ca04b417580110a9e013c36e808d0d820aec219811b061a2f1c00c82ad150226646cc81fd0452031c00082bd093a1a841978a4d1276111c01640c785d6077400c80c5233902ae34584d4811b011c0ca81dd025a0794215800700221b4c0ee82eb057610cc08d830d067e2f1c00c874d150208c40558205011a15244df887b121a0c04885893b18a2207c29c875b101502362f28c98809f0c3c0598409127627dc421910b10822a0485b8a8d05aa080c1029108800f011c19281dd000e02fc2e281e5025a0bac008854f00ca000424e800d011638b44f8854b0a92224c21590f7194e080c10280e4800f001c0f6804703ba10ac369812d0022013c04689f718a20a8440f408d8022011c09686d303da001c069804f83ba10ac19281e505d6153c0ca86ed009e27e44fb89ff123a3144449908f250e3ab440f80c711021a7448588bb06660cec71b83131bc9013e1928cf7032a213c376866b0dd2077421581e50a9e013c0468b8513d626640a882bd001252e45098be517c6104449b88a50d4e23f410281fd050105460f28325009e1b741b381510c22185402a807d0b6e15a42f884d31d6a01b478d90a7060e100c0ef87da811b013c36e81dd05d6000434e808d0c22185403e85b70b7e0034653400783da011c0ee842b064a001c10989f70401084e628821325e60af2100c047064a07b400380d38da636140a8404f99ee0774175830f016637d42048eff124a24ec28c8cdd134a0aec11488c4800f011c0ee842b0da6079409680110a9e0654027839d000e000415e800904da2e146db929b17ca2f8c4f589e503fa36546158db304023a02003c1dd08560794175854f01a627e44fb89ff123a36646288893211e4a1c756888111760aec21980071daa1602069c6d303ba213c67b80d31e122e146db89eb13e208146ca88931b66227c48483010866442a069c6d303ba0bac3ae875b011a184430a805500fa16dc2b485bf0be2134c68d806d1e3627ac4f890a71b2a224c2018db30236034a046c75b0eba1d3c67b884f249220fc04683a1114a1e1c40580c7097627c429788931871031e84792871d5a2052027c1e503ba1b7402787510f12031a0e9c1d301350a869798000841302cc49284e70d8e281a007c5bf001d0016002820885270014177428b800a1642142c0050c0d09ee00285ba80b7001402d4271800a0eb2137c0050cc509b600282e484d700142004255800a0952109c0050425098e002941884c3001424c425d800a1be212dc005291509660028c3e84a70014682424b800a1152121c00525b5090600292f0847b00141fc423b800a4d1a116c0050b8508ae00290a88417001485c41ff800a28f20f8c00516c907b6002826283bb001413041db800a2bf20e4c005159d06f60028b32835300145af41a1800a2d320cfc00516d9060e002878482e700145ab4163800a2b9a0aec0051645032e7408e1d13ee429474540c78cd60c3c05983d709ce27344d089f71b6e0d5c6a98db317f607f411a404f800a19ac0f2826105d61b7418780b307ae26844fb83571b662fec450807b114a22e4481804f018e207c2328db713d6)) (q (ReplayFast.packedGroup 6 0x150432a845315d6538423f845f1a5650cc6bd893f19c627e418c831707c6297444186bd089d006601680070ef6005c00c941f00e6034c01680070ef6031c0298587100a03263778ab8818f288460d40738ef601cc07b81bc80e701cc059c5430b0e28343a68abc80e701643bd8ac1165e0f84581840f17e634aa02cc70b0a8219fc3b2813928c6485c3a287dd002a148413384ae804f28844ea89d313be314461588930a72346c5c293fd174216fc2e7874f1782202c5978ced242e06d4a98865e803300b4003877b002e00640138a3103522cb457085cb14fa2c2a013c007005a005c00c80d3000e00b400b8019020a1dec32280270a86014c40286ef14221d3456a40538b9627546288d1a804f288456c83e10dde027480389d513a6277c2e7891b1856224c9fe8e2701aa064200cc1050ef61c2c2a086450492195423f848b002a0b34029802716b628c40d48b2d25822c2c2e583e1055a0c3400c91051af63664064818b01e5009e01381bd04c6066c0f8854314260c343398f30804f01642e58073004e38e450c40738a8633a4072874d13d627943398d9511c630ac63e831120de389c11a405994422c0c2c5874d178e25cc2a58549046221ea029c765242d00a600b802903ba0bac0f286d3032a1b7418780b307ae249449d89f71bea10245408795086e0aa45d0890903a20c02014c029002e00b4003805316c2067c57f8b25293a4e2c05989d5013a2ba43bd8b3509de172c0e180ff00920e44a32405380b2076c02983cd061e08ec0d481ff0052005c01680070ef606f42a18587018e072431784370872070c07f816b0dde058c0248429024a3a540d9405980a6005c016938b00b2102400385410e161dec57785cb1ee24e3c4f8878722ce224c3b28a0f086d01660298029030e005c016938b0c8a001c3bd814d00b202cc4fb893b061e4e2c596937d026e172c3c08df50e56478202cc0b313ee0c3c20d906f111225dc2c585cb1ee251944f589ef004e057a029c017005a01cc576402980521b74003802d03ca065436986450ef6016410f4029805a001c3bd80530b7e005c0148b61033e2bfc592949d166a0f5c650878103ee19cc09c8b66805300b4003877b0e16014c00b802903fe076c0d4815d037a0c3c2a1823b079a031c21c84370b0e06d417c81c902d61bbc0b186550092122c2438c2f002a0a140c081f50472083ca53416b8a860c3c4028bc913aa274c0648f390cea30ac33b887f137100a601680070ef6014c2df801700522bdc5768aef0a864e2c9c69007271e27ac3618a4b11c500a6003877b0c8a01cc18780b307ae376c650946513ee27ac4f289ef03ee00a4496813923be187c0a6861d02be2cb45ad937d0f024e3c39581cc82bf02cc4fb841b02be22820a6c1050b0e05320afc95511820f5c18783d30b16228c3c08677098d04e6385850c811b314461588930272374a029c02d000e1dec2a08017011a2bfc0ed8aed15de4e2c2e584091e16014c882414d816624ec1878a21158210240b5408d800e00b43bd8017011a2d840cf8b25293a2cd49c580b30b961e048fc89250d8a4d4c589408d800e00b400b8073011a0c3c3bd870b0a8206a411d81bd079a150c063933d08720be40da865f0c223d3c0f8876528c6195a063c93d127231d44718c2b100a1b0c6fa408d805a005c039938b016627dc7ea85410cbe06d4059893b201a10e2039c0070ef6057458e8a1d162a150c3a68b0080a71844a754017805a03bc00b81dd0856065436981e500a600b432280070c46077c15e8001001219cc5c2803313da24ec4fb89b1216e210441f872d0822031a019cc51135a207439685bf00e5005e029815f002e2d8459a8aff005a001c3118033124a27544028587013a1ba45688ae90a82071432a8049162632bc2458c2f00da0c1c10c87dd0732089c1798c9d21ca115c0a68403045500ce311819f15fe314468d85bf0b6e01f45b3891b15fe2c4c12e830d0aae272200bc01703b62bdc0af8aef00a600b4003862303be459c57c8033100a161c04e86e915762b4c2a081c50caa012422994e1195e122c2438c2f1b4605c478d806d0ad20f2c10c814d18620052019c9d318565384420401782be001c3488017165a06a451892c116160ab400c891d0aba07a40198d1a802f07f40af8017037a090c0f8802d0c46001c2a0870b011a161c04e81c902c607140248263033630bc186806d02f23672046c9d3185634ac0cd4017800e00b40af805303fa08143118541002e20142c386ef07c20234565878902e2103c55e408d87c21c2c2a08623038a03943c48171081e023456a40e5946a0394586408d8caa0124229848b090e30bc6d1806d0ad208640a6814f002a1a0c25a4017805a057c02981fd040a0e7432289d518a236044ef889313a630ac4ed8bc3135a246c63a84a107c22e149fe90b70df62a744c5808d107a144428a867307ce2f0400b8732840b2e9c59783e10c4615049c3817182e235ea0fec053005a001c0efc76500fa19fc31185b70ad216fc2f385eb03ce134c238828d1e361e1c15583c90796100c6bd864901a5014e0af802d000e014c5b0819f0da62bfc59280b3124a27542a0870b09de02745748623009207145898c2f00da39340bcc219060e089ca53405382be00b4322805303ca065410f80590db9031e288898a80b3) (ReplayFast.packedGroup 6 0x3c0406180ad00722c2c7a483d10b2a3992061c005247e1e1c780861123aa469c2f2914d0ace117c06180ff06064de4274855f04aa08441db40c3963a2b5c58d8b01157e501465d80f5018502b68ea89d5191633544e98c2b13b62f0c58e8ad7163643c4a028a9f0321005e05480170352067c0b9866b0dd605740ff8645100a27544ed89d3178630ac5c6841b06ae066c18a8eeb140e10844a08231015903de0028217041a46542d74017800a02a408980f7234e040437481d70a820a7c8e3911b0d2e403400b862516c1005e0858b511612005c4f589e51b3230ac50386c7247d005e51688f71ba617442e780170141042e1e886eb16162b2418a8119124a24ec0858f5082330f44628892f11ee374c1d2869325ed040606f811301ee20144ea89d313be322c628892f171a224c66a810116c22c4c5ac83150cd619d4095900d26a60b0411883d111ee1ab40694101900a27546458cd513a62e346158c51022603dc01c8b5116160c5420c83d11a7e08da01cc06f020241bc5849323062a106450380390cea1fda089c24901c903de07b80a881ff028493f929d0d424a3c5c340f7800a17948a6813c815303ec07b829b23aa274c61580ff01522c045928d8b163103fe8ea829b13aa322c66a89d3171a276c5e18c5101fe044c5b08b13169e1c54574871b0cd60c540478fd1153e36845d988150a2e1052089d1d5053627546458cd513a62e3461589db1786044c5a88adf13022c22089cc5122e6044c5a38b0b08b6023c7e88bfb062a28dc30c8996822731448b9800715ba260458340ffa3aa0a6c4ea8c8b19aa274c61589db17862c745808b2515ae2c6458d8a9f1d4e05a207dc1a902ba067c0b981a1033608ec375880513aa274c6158b8d10822fec2c4803881ef092407280f7000a11a453f86eb16c20f445a38ac906564c5207bc00507a2403440291f913aa274c4ef91690b7e322c6288c2b112633546e9843708723214276881513721212054c80513a630ac0548b59168a2c2420c8c46815320144ea8c8b19aa274c5c68c2b13b62f0c62880a907b20f6c07b8b6116262d3c3358315011e22540aa8941109621f44df89c1071d03de0808b470c2a116a079c5ed18f102a6402900713aa276c4e985c50ba22f0c6158b4714522d3c0548b4481cb2c7450e8b2500ee2c6a06fc32d000903562ea832481a7173c2e8880b13ea23ec14140b38bce1dbc0ab40818c46079c18183ba80df107450b402f9d1e20742e58b288023003414681e6801b00bc1da8014800b1384002400798a23f445fd89e8800b001c006867d22e20012006c005000e02fc037801100ca003400082bd032a19cc0ee842b0f0243dc81f821e80a31e8c4378541010201c4a8740278a82071c0288c12802300148b18007000a004433e91708023009c137802700220b4a052c5c5165100460138005017e001c008804b009f1c2c8178479204e0604258853d051500460138007000a1ff40378065017e40bc813899107c2078c657828b002221dc12c804e804f00143fe806f00ca02cc052819b03e206a40b1830d0dde08bc04e89db13a62f0c5c68027256d0296059800500de019405f80a523ae237c18683e127120326339878116522b642e286ef200d02ce00380b301770684298809681670014037800701662c2c5a3830d07c2160c0088b2c816700140378065014a475c33988df01660014037830d017e0f843c08b290b8a346ca328ca713d603140fb8d990175031e6578eb900d902ee024800500de0c343fe800703de02ec7dd83050732089c1ae80f10afa433c2438f1b14f102ce46f830d017e4e2c06f863d0f02249449d936b1652383c2e2811928c902962988006809f0c2c70f80bb225500b60de80298b060682013cc1906b9005e38e8aa8800b001401680170c5e384200bc873000d001600b802d000e00140ee81e50da610ac013867f032a0bac0ee8029043e150c3a682ba80530bac0ee82bb009e32641b385f70bf61922013c19505d6077415e8001001219cc5c289ed13ca26c461592b30f161cb47138e8114260b6425f8593114202944d540198ce627544e98c51135a30ac40e872d0b263a02002c017005a001c00c800516c2067c57f83e1033e1504385877b166a172c80385870dde2b4406a8ae8800b00640148017005a001c2a0870b0ef6009ca0f80d50009009e01680070ef61c2c2a08019002e009c06981bd01aa03da013c02d000e1dec3858541003200a400b80270166001407d40b395de03549ff4027805a001c3bd80190052005c1f08027000a031c2e5900700a7161c06440058ef61c2c2a0862f0112070c07f833d0cbe15e4002826b00a6018424d89d915361aec3418298804f1dec385854101aa009c05983e1158228845818bc7081e1b1c5f98840804f0f8440290070b96009a06ac62f038603fc024865f000a014a02cc74f1c25014e6178c4f0249006600c8b61033e2bfc1f08017005a001c3bd8b350b9633a480389eb0dde2474574805916ce2c4c12e8673061a044a00cc029073a005c01680070ef6006450a81db15ee2bbc2e5854300a62b4c377809d200e384c4ea89d307c60f944b7893518564ff48378e2700e7064445284eb09ca2324877856280a700b4003877b00322bbc57b805924e62be49ff8673002e00b4003877b15de150c0ed85cb142a)))) (q (q (q (ReplayFast.packedGroup 6 0x474105813100960e540bd84752272060a098c00502620b1c164909e826300148ca8bf100d90476003806301fe041c92180a10dfe4034072804b091e42b2072c0050a821bfc9db911b2486042c3ee87872462070c098811d0b7e039208ec005002e197c1088611023a427a098c005038646545f8865f00da18440d58185023b0f2c40f925113d62d6463a87048217001407385410dfe4edc88d931d2439041e00291a71d6a03e207fc007017a018a00ad23111ca0052072ce1319c616f2031c00700c6021e043800480c70014031800722e21dc42b780b3872a1bda031c06301230b9c0034063800a001c92187ff1c220e9c08e8771036e040c30889e5095a30ac7808062807304d42e683cf145500de0948804800f001c04880b2800f00e40d480e502c61bbc059800700ca07c4339815d017e066c12993851252150c5e18037037903960598007004e001402080b3000e0326002838d10de150438c8655009237ec258845128fa18c4630952a816702cc01c823c816700e41378039000a02360d08469012d00e604680390123009c003408d816600e60028007011a00e406486e900820242064c039011a001c0328005000e02fc149938900821bbc56b8ae315aa0f4418a80c8807300e40038027007202ce046870b02260b4a04fd25f000900e6002808d000e1c2c020803901231dec2a0886f017e18b493e8c4309f605f41424039800a02340208005000e02fc40289d518a209c44e98b8d052635742c18c170c79009e316886f004d00de00280370a82039c437914d1006487401c91bd24650236003806522c6001400380bf011a475404886eb068502460028b450b0616e42348b2a811b02844028e1313aa17146288273163101be5a385c51c2500e6316911f1ad6380200cd06b2539001e0028019000e00e40de823d0b0e01040e440398032001c046823c8033001401c800700322d8459283d11626403418a931b15d2331c5b386730f022cd41a88ad106de1dec5a740198072001c8068019163a2c2c04f83d1062a1dec59685cb1ee21e049c789e5125a08dc3958ee88033403401c8007003202cc1e8809100de201408389e512723dc46e988f714422c0c5979313190a174418a89f7075650ca048c00507a21a4438e8cc70122027456a8ad9062a3dc417a89e48167001c00c80e50492042a00cc005201a00e400380191f0e01bc40286e9020e27946e988f70e9e16fc09982cb0751006600380b300320236386811280df10244ea89d313be02346288c2b1126374c47b906f142601bc20d8c8509da0d0200cc039143a4f8c58f820115ae276c00c86ef17861d643ab92670321024620483d113aa277c0468c5111263dc46e988f714420242072c039143a2c541008ad70b96150c4ea89d318ea1bbc8038e1312de30ac1f183e520de389c9fe819111120a7427588cd06f604ea059cf87000d00e6002800701ca00e45b08b25166a2c4c806831526362ba42c386b115a102b620386d8807300e458e83d1201a04dc322862301fe279449c8f49087216fc0da88ec8073403409b864501ca188c05980ad0dde041c4f28939201a001c2a0810b07a200e447b410b800a2c5456b85870d622afa083cc2b171a48fc50986c727c604c458640b3800a04dc311900d01ca001c33f8765198e041c4fc8d9918ea042c40286e90dde161c1fd854101662ae40e2806c820f188c322923f1e0231ac3c38795083e1d1c3a2898b099613440c3801523f60a1c0f3810700d902b60038691100a276c4e98bc31856477c05686731aa6284c1ab82dc815b4d0c58f8a35015904de072926901ca027c09c86ef026e400209cc0e5100a274c5c681371aba160c0854137800a001c35882d2813f2c749be809f168d039600380e502531ba4089412581b204a208cc6ef1615044e1cb800482172cb43ea896682031c2c23b94550a7a2a6c33484ab08fe2a8c55586d081f700148138503051d03960038059800a11e4813902f01e62ffc2df805881870c7443d40ad900a47e44ea89d313be02346288c2b1126374c5098091990a13b4554408d881245a200bc4e90009001e00b80fb201a001c5a88b59163628b4595808d0dd247542c18b45000a2cac2c380c3158d001e07d900d002e001c5b08b35164a2c4c33586eb07a20c543c0880513aa274c4ef9169191631444978013171a224c0958d3f07460e942938f2a800f001407d900d002e03940038a3116162cb405686e923aa4e242a080910216030e0108654812319141e886230186279449c8f490073059c21c400781f6039480680170dd620144ea89db13a6322c6288bc318562e3466a9173280a00e400380ad012103968068b1d143a2c0437580e5100a251465d89d513b6274c8b48bc3185643cc4f440fb802e06a40ae819f02e603ec0de819b0cd61bac3228315100a27544e989410a86030e20c831518562e340618eea81ff2c745858419062a30ac5c6845b018728dc63580c281232c0c3ea83150121030e210898a811b20148fc89d513a6277c8b485dd011902b61e8880523f227544e989df22d217746288c2b112645cc77f8df5216e33f421b40a98e9e0284a3187de802f005c05481a902ba067c0b1819b04760c5498d40a9802e475440289d3171a4f4400b91d5100a27546458cd513a62e3461589db178624bc62880a9201a) (ReplayFast.packedGroup 6 0x1ce20782032581019e56c86ef16590116002800d00822dcc40289d3171a30ac01f85310d2204143b8804515b22c0c5968e27081e0c8c5d9906f1b7e32ea022c0df100a274c61589d5126a31444b78c75020a001c1ce85430b961c0c8bb8f710566389c6c4804500a331ac53a8aa9053a13ac272856321de029c4c94045900a27546288d8913a630ac71391771ee20acc2a185cb12de1c0c49a8007073a1044960906f00e500fe00a8007001a00142a0870b0c4607140f787ed28aa51440364015801a14c49348005002a00340208531007e2b643778771165900fe0028015001a01042c18add0dde1dc45a3402d95ba1bbc5a34015800a00342988007002a018c0f6804116e61c2c40290071c2627544e982b30e9e25bc6288c2b049a150c2c1870311be0d7c713840f0c3a29d442091d70f0e3f340ce4015800a07b40208321002a1d9433f809500fa00a406180d918ba518a00ac0050642005434086830db6053c8a94015800a1c2ca2a9451227a01b40a380e31a3e25d2006c00d008a06f40b9801501a2058c83c89d3185627540cf822d020a00b4131819b18d60144713877103524ff43358cbb1112004c01f405181a2058c83c89d31856210c30888410f0e15044ed8bc3038a1dc4002819b02c6001c19081a9048232ec04a8eb500fa107c0789022805b00340168045800a039c0068173002a03440b1907913a630ac4ed8bc3033e08b4003804504c6210442187870c2202f490e91a70482131478787ed0a2501160038045001a05cc00a80d102c641e44e98c2b033e06841318c46804b00142f2914c801b014400a8007073a00345b98067004a29045ac85bd0e0a2cd44ea89db0a86172c6288935178642fc7098d89035e1d6c0578b610e3622044a6866b119a43644a0844900fd00963b88b73020a475414d805d13aa276c4e98115191622445e18c2b171a028466a871d004a2b7c5a88b092426389c191906f081e439c6df9164804b2dcc80382b3020a389c1f280af13d2225c9608ae1140200947e1884080cf001400a800d00a2039c033800501ce00545b980510a82001c19086ff02164edc03c91950bee46f453180f90fba1f8c10880a12462196c32980e50292420c20181b280f345340024067800a2dcc003832105362754628856b0b7e46542fd85f701160fac14683c1287201841e3929127aa007426a405da3aa172c2e78a2115b22cac0778b2d002325147738190801b001c0228051002a2dcc0068a4116b216f45748705166a2c4c4ea89db191631445e18d890ee2188c5b0871b045e19ac54f847f048e3c4c2bc8517102a03c42058cba801b001c0228771000a2dcc003832123aa0a6c4ea8c8b18a20034410808b079601f43e9801128b9003600283210b7e017403e800c80bb4a2c050927f023e3bda028c015000e01445ac870513aa314493480670089014600a805100f21dc40318b7323aa0a6c08a900713aa276c4e982b319162f0c6158cd5049a017494a85830c3e2d1c1f289e880f31dc45b98007053627546288067800a039c2b58b750b7e11d4045913d0516298c033817720420882028c015000e011417391d516e60a6c4ea8c8b19aa277c44989d3171a30ac4ed8bc311be103c66c916918d6014404985831b062d148da8b4722ca066444d4051a3aa0a6c4ea8c8b19aa276c5e18c5115b22cac5948b2d128a023c9f38a1a808b0014073914d0ada17c42f6846b00da298c108814f0e11005600280070642014434b804502e60e3402487190a823b0c32a801528fa12c4036845103e20ff42808a8f1ea60492028c005011a01160028007064202a40284015833e005432a8263035211fc03c4023800a0c84018807d03ce0036011800d09960112054c69700410256002807d01290146002846924d2001423482490126014204ac29520421a3489e87690a11024e2c182e7012628a45a28077168d01460028469049228845958b0306e201dc04a8b2c804f009c1694007800e0b440038b73000a01441a880070152024a028c00716e600140038051019211a404940f381f603ca028c051000d005600287011d86005475a810681ff3a1c0024051a01a07e400380ff16e60b44093805101530b445b98021800a195438c802080a3001434b835101ce45345ba87ef223648742288577060e320c308862f0ca619440548050824f0dc40cd40ff800e024c002800705a211a45b940ef870e2b62069c389158d03461c3816281871c2c0ce40b383260012048c587037901461e5925080531c2c7384007800e014433e917100510146028815d000e00a40cd831500ca096c3d18173012225044ea90791efa058a048c0050f4602fc2a181bd1d7a3df405990168053001c6788051033e05740038091018606f42a1802925e615fc12d8e110c223cca061c051000e049c05ec0050dfe15049db911b074e02f43b881030959024600380ef0122001c04dc0050f4a1dc404d80b2814b295c1d140718ba2173c40580c301a5018e2e580a480a3001c37f80630a8203fc03287a310de014403880d10fc218c41de82c3084e068c683866081ff001400380ff016e1dc4003411d800a19f4a284107800a1504020838d009251f425885010305005600285410dfe0e3402486551fca1234244801501b2340207fc00500c6150400386ff24864edc88d80ff020e)) (q (ReplayFast.packedGroup 6 0x340038f1f05362754628881f0796322c05f927f015203bc0fb80850d461ce462080ea80230044023805c80230174008927f014200540068f1f0186034a02ec0110142005402e800d05a604f42df8f1f0229017e00693b480bb004493f80a1002a003478f810d001a030c2dc40118022017c023c015001a3c7c02e9007022a0acc14d89d5191633544e98c2b13b62f0c1f2806f00ee011c9da4077801a507a037c00d1c15017602e926c80bf001c03e805f0102029c146811680bf003400882d280ab003416940479c4e27a2008c007002a02a4008811d1d6a091402385bf0ad6005c346862b052a287c04e94388023001c00c8015001a3c7c14d89d51916335402385c50b9e2d1c5a28add00222d3a023c015001a0e5478f800701520454803874f0796056499c943927ea03ba00cc0a900aa01f407387d3022e00f41468046802b005400c8023801a009a00cc0150492003416892c513aa322c66a8019001a161c5688ac700ee2b2200cc00d15822cd4595809316590056011824900be0194006800705a202a46f686690ffa02fc9628e1313aa274c2df85c50b9e17446458c51135a2e3400c881f11ea33540378b4516920f8c351878b0029017e011800d00be49fc04b80d305a2030a069d27f001a2d645a9928f01a60502061ce13100a16fc4ea82690acd025e93f80230a9e092400692c505a227544e98e13191630ac66a809716a21c540ad8b52812f314440f816d19161a8c0958fdf01f622042a681d51281017e0118249001a001c02f92c505a227544e98e131916314461585cf0ba2207c04b8b5116b241bc71393fd052d025e70985d10b9e16fc83580de80470284032802281270e2403b4023804601a600682d0804720144ea8c8b19aa274c61580a1000e00c4011874f00d22c2c5b0840f1b1621045a38787232a0ba4251814880d3001c050880513b62f0c018874f04920034054809716b22b4433580c300d203f480383cb0b12024c5a740fd80d217140eb8b4e81870034568806d01a248745dd409793be224c4e98c2b01421c7403b8b09081e362c8b48c85168a2aa408e93ce8127487407b80c3000e02a4049815d0fda0aac14a808308de132412b8d6b08b9008e0508007001a02a4011803100aa01f4073806d078603442f881ca80bf02a4018805500fa039c03687d3029500fe34c88a0802b205407d840b121d0036003800d137a0052017c14701e1005601781a1000e02a400a800d02be025a017c007001a26f400a8cf1000e005400680a902be00fc01780670b0600b2002c05f0009037e06f80fc810b0214002416582ea00120afc291000905760f5800482b3146c002415784be00120aac293000903860708004829f331c002414d88d200120a4c3a90009051e66f80048287320c002413f895a001201ac035000904e634b8004826f1584002413387f60012098cd3d0009049e37b8004824b4a3400240dd81ba0012041c0830009047e88d8004823b469c0024119a6aa001205bc0b70009045ea2e8004821737fc00241079ea6001207dc0df0e1d03e68de8004806300c400240f194c60012077c3b7000903a65ba800481cf44f400240e5a27e0012071c0df119d03666ec800481a303a400240c981ce0012061c349000902ee06f8206816b0d3c00240a986420012053c3eb0009027e1f68004813b0d1c0024093868a0012047c21d0009023610a800480e7086c0024045841a001201dc38d000900be002800d017e001c00a83210522018c01f8b731c26401c3a783cb000a001c1908015007e00340328361017e0a4413d8d33105e1ff4385803b034a045c68f844a802b001c00689bd002a06840938173005e1dc40d4402f8dd620144ea8c8b012e0014003832101ce02cc2b5856d02c6117c27f949f203d00563b8800d00ca028405f8015000a039c0038321016615ac5b985bf02290056050802f016a27aa006c771000a001c190800d007e00540b181a90dde01140cf8541013a276c5e182410eca0252022c01501760032020c00503da0c8433f807d143e030c15583790e8215a201fc005071a086c5ce809e802b00140068007073a01042988b73002a150401f8073008a29045748b3516262d8411785430b961bbc04e90071c2627544ed83e50e9e24d45e1809516ce27249528bc10e420fda039c0050e16010433e811d0dce515489e806d01c6347c0a180730f3625d2039c0050cfa515489e870b023a023c4ba4045800a011401f80150a8219140068041000e2dcc2988105073a1dc403385430b9601cc046809313f227dc4ff89711b32314449a88930e0645dc6c48c850e9e025405386ef23ca2d6c6938bc11102231c46e80a9087a093c3d990e6815307040c781892085029e49a8007073a2b8457189c9221a2f0418c8492812b00143858041064219fc1fd8245011e5154014945328c601b409f8264812700140068041000e01140468073007e14c403385cb002a15043228b730e1604141ce8e2718d621043c3808f27620e2c3778b5b02fe1e4446b88a51192024c4f888931b06029c04a89e4814f05640b28caf141d025648b8b8d03822a5421e807f049e439a049ce2722ee1d6453a408f800a1d9433f8a1f07f65242046c11915a9014606f85cb0a86001c1ce89d513a631d44b78c51126a30ac38191771ee2362471382b300a1) (ReplayFast.packedGroup 6 0x65409686d30046191401083670dda3b9c012821f00660aec11789a30f0e00243c980070cd6041401b861f114225542c74037801a172c66c906513f227dc3a78d950f3a0ba436887ed014500ce0038023005b006c0ca812d0cd61b4c2198014804b001c1b380a9025a1b4c0ca8025019201e490e85f70576029c07c80f113464fd43c38009197e0aac3a4929101550086011801b015204e40104015800e00340ca8623002a0af40008009142600cc4fb4023801a001c00d80a9025a1b4c19280230b8a1854008805b019201e407480b309fe039c145936701e1008e003801b025a1b4c0ca802306ce00dc02d802c806f001c1b38195003200b615d80091345008e003800d064a006c05486d3086602cc10f805b0baa00040048ce28037001c006802306ce00b40d88385025a1b4c0ca8ee70036191436e840907a20aec0e88123124a3664628892f127a27e447b8e65015a166454e402d800e008c00d86450dba04b43698105001a001c0ca83671dce10241e882bb06da07444d189251b321e4c497893d18063992011c007005a1b7400e8195025a092401181b1006e006c0038541027a1c642df81e704c21dac1838d6e806f00340078007043e1b4c36e840907a219ac3c085cb0a863dc418e831b04c23c2c4f589f10f261e5430f8971112600e445088a5093e23a40578463019e158c05d8111055100b6003800d0046087c00d86dd07a20654096866b094e1e0431185410e32195402484b108a20ff468185b48047001c01686dd003a006c011871d032a047475a82d1006d01060dd9104806f001c007800d094e0aec36986dd08120f442a0871903ae0a7c18387dd0f0e098491f8d9d13ee08c4497867500e100b600386dd003a006c0868023819204e403c921d023e15b45e981428037001c007800d0dba0074369840907a20654096866b064a016c00d83670dda251477380230362094496581bf070a24f449d9105133231447ef8a1a8047001c36e8007001a0d9c03c81d10b7e4e5200ec007001a1b4c00080091fe9006e00386d3064a04b40a68007001a003c0d886dd08120aec25382d11bae46a498a893d127213b43ae85db1b3230ac40a8e0903b10046003800d0da60af40048dc8801f001c175400d83ba001e003800d016e003c0068007072a049c3d2400f801e001c006810a801f001c2b78007001a02dc00380bd000e003c374800d03a6040c1838010800f003c00381a90dde008c0b140078046012c011800f001a001c0208f1f017e006c37480a9003a1dec0ab802d006e0f2c2e28c548047001c020801b00ba008a020c01b001e00340038041039206a4377816300ba0242020c041008e012e0078067001a014c03b404780a2006c0a780730082003c37480070152013c05a8137018a117c02c80470a86158c02f858712da30ac025404780b2006c023814f0082003c3748b35174e4e1c671874f02c2015202cc01b000e02a4039804f016a011c00786e90b7e01543418161096a54c40a84055803601cc00786e9009e04dc2368541000e02a405a814f01ba4d9465780c7228a0c1c61887bb1cc1014600d8041008e001c0a78073001e1ba400680a90a82013c05a80ed0fa60364028929103ce1eec0dc4051801a04f2027c00f0dd2001c053809f018d011e020805480531a040144041803604a4007401d81a204c465781188037006c007806f0dd601da00dc00f23aa1ba400680070152006c00e886f0a8231ec71e80e70c624054332842527e20f0a00dc00f23aa1ba4003801d0a8204748e381d701ee01ac0788083000e0a24053800d01522f84a1c80610e72038400d87ed01ad0076007800d0ac9004600786e9000e02a41c9801101ce01b40bb8a6f0fa60364235842f035a03fa008c4750a7a15b48e38082801f003400881c90122001c020800f00ba007407380a7001e23cc0794011801a00440138041000e003c02e801d001a0b44023401d800e003c008800d072a020405f80a902ae03bc068808d003a02142eb80b8803b02fc05483c107860a6405c80890039011e00780070796039c803847b1489010600880070152003c33f8dec8023003402081c90122003c3bd8011008301a4007800d0216011c2a78805001e010402f880513a630ac2c3804b801a2b245658d2b157901062a789d518a21a440068007015200f47b883cb02ae03b41e185870806014402f403d8eca19fc50f814f00fa0054020803d06f215a427a80e6808f011c40289d31856003c006800700c6017402c804b072a0204479804e810301ac04780e480c72cd49c3931280b30164007405d80e61c340b284f7195e03440784047900a276c5e1800d001e053c025867f0eca001c1ca8f87165a2cd43858101005204cc073803500d9005604080a7015201f41128080801f003c00681c90122005405e8046802b003c00a800d000e01743fe88f504dd0176007819f048606340cd4047801e004200ac00701522eb40078065001a07240d48389100a274c615801502c600340e48389033e05cc0cd826319b208bc65d861127ae342a00ac011000e00c48ca8065033e098c08e88411d6a1e1c174801680230034137400f8022003405b80150142004400682d1001e384a00ac007002202a45d64011802202fc00a800d000e01940508f1f022a011c4de8062808f004403280a1002a))) (q (q (ReplayFast.packedGroup 5 0x1b4c008801500020024a08877b064900567c380028023003400380030da60654009803d057a000400486730022087c2198ce3002a0352008c0070da6000c009803d00120af402e836702a60aec4fc8d950021004e00386dd003a003400386d30dba10241e88003032a19fc3b2814f06ce0aec1b684a703a208bc6ce89250f0e24bc05240118242044a005c2770e5d000e003800d001e006c1ce8195025a19ac36980210362006400183670dda251477383850022087c2a185cb0182004c005840f045e008c40a880b114a2e8407a93068017003c006866b0dda150c2e5801301820e147738945002e008c40a880b1096229446389531742187c4fc89f711c6314449a904300fe02c4071800b195a130a00bc00f001a251433584131412229445089eb13e220544a78d9511c60f940dd80cd02de02c41c180e2802741bc3c989f913ee365449a81e10d990046003812d0da6065400183670022008400d80a9023a0aec4d1878700123c3c00b813f01061a2c2624003800e003400780190022008400d8195025a19ac3698003057610cc00982bd000200245098ce3047e27e44fb85d10b2e238c628910d06320c7c35e40138062005a001c007001a09240d8839d025a19ac369821f0a86172c15d82d10866004c30f861d00060cfc3ca823319c6210434d89f912e236640844003801a003c2e580230a86228403d88a5122202bc27e9177000627ac4f8846312e2224c2b1810f034d008e00683e50081004e006800f0b96150c66c906513f227dc4ff875d0eb625c44718c51126a004c4498317009a36248218911005622042b188cd021e04ec03a81a6802f465408e85671d6a01b42798a8f002d0066003802d0023001c006800f004206c409686d3032a0c940df802306ce251477383850022171430a82bb08661cf46c591050fd227dc4fe83e5126a223426f85a28023003400380210362008c1b38385025a1b4c0ca8ee7128a1bb4192801b073a0064003800d001e0654096866b0da60af400080090022104c64f861b19c605b406585d901b50046003800d0da6002400082bd032a04b43358025011600444f589ed0c3226644d888a5192a1cb44a190c6804b003400785db0bb221f440a8903114a18640654023800e0034007802103620c940df812d0da6092401185c50c2a0aec16884331b16369488289fd13fe1d743ad83e5111a224c40a8f03087a242c4b088528047001c124802103620c940df801b032a04b433582d10866008c00cc01900b5008e003800d001e1b4c0ca82bd00020024a128a1319c605b41f189f713fe176443e89ad11262444397843d059e069a010c0070036) (ReplayFast.packedGroup 4 0x34007867309fa0c6418b85430b8a20744f689b10f1627bc44689e5122e27ac6ca8f8f0b9212fc43f894d085a120c3c682330da900460018027001700340038003017e019415e8001064a002405482bb032a171440e89ed13621e2c4f58d95133204b4008836706da1bb4711822f21f232540fb81fb256e117c077844301d20f2c0d8800b037e152c882840d093d0046003800d000602fc03282bd00020c9400480a901660b4415d85c5103a27ac6cc819500161fa470485490a9606c43fe89ed136204b47ab8719283a0044308859d00ae218a008c00d001e001c7ab941d037e02a46f68001017e065415e85c5103a27b44d8878b13de22344f28f030a5e471c34781cf03e621fc24f83c9081603d409788aa801700340038325017e00240ca85c5103a27b44d8878b13d619cc471800d000e06c43fe80a9057602fc2e2881d13da26c47ab941d002218446f588630e721e1c00583c88023003400785c5103a27bc4468f8f1e0612dc25f89fb01310026003800d001e0aec0ca85c5103a27b44d8878b13ca245c49686730dba129c26683d1080a476c1d1813504f209fc13e80428007001c00680110012087c2e586d30236000c0098765029e19fc00a870b0a8251540148133012a039c036839500690056003800d028a002600680070006)) (q (ReplayFast.packedGroup 3 0x1b4c000832505760a846d2809a801302f400040038ee2000600191630006003c0138007000602fc03282bd00020c9400780090576087c3fe800b032a004c38586110a261a0c0469455005d003e003800d00061ff400580bf064a1714032800102aa06c415d800f0dba0494098902e801f00349e088228017001c006800f00220aec00180650002065409683250016087c05f8543057a171440e89ed13621e2c4f58d95133227940098617002a0d9c3768e2321f200fc64a4015800e000c0328001032a0c94005821f0e3202fc15e82bb00261844004882f0ffa00ec0248513003e011468e8275020e1f245de8f2e8027) (q (ReplayFast.packedGroup 1 0x492180010012000c00f8689023e065a001c0090002088c006800700060aec0048001017e06c4192836f0dba02a4002856f027d00260048007001a) (ReplayFast.packedGroup 0 0xc04380008007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455912 : (runProg 6 (evenMask 217) (s2455912,get4 s2455912 0) p2455912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h64 h91 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455912 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3052,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3895,Z858,Z858⟩,(R Z1533 u96 96),Z2372⟩,⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3979,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1758,(R u121 Z2522 121)⟩,⟨⟨(R u107 Z513 107),Z3522,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R Z1186 u56 56),(R Z4063 u91 91),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1950 70),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z677 70),Z3739,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u107 (R Z2222 u105 105) 107),Z2796⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3917,Z894,Z894⟩,Z1553,(R Z2404 u43 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1837 100),(R Z2562 u58 58)⟩,⟨⟨Z567,Z3570,Z567,Z567⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1997 71),Z2703⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,Z2294,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3937,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1640,(R u107 Z2427 107)⟩,⟨⟨(R u65 Z411 65),Z3425,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨Z1306,Z4138,Z1306,Z1306⟩,(R u120 (R u100 Z2054 100) 120),Z2742⟩,⟨⟨Z761,Z3824,Z761,Z761⟩,(R Z1476 u125 125),Z2330,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3261 u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z3961,Z980,Z980⟩,Z1699,(R Z2484 u108 108)⟩,⟨⟨Z457,Z3483,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),Z2643⟩,⟨⟨(R u6 Z642 6),Z3690,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1348 u59 59),Z4157,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2135,(R Z2777 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1494 32),Z2351,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3085,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3901,Z868,Z868⟩,(R u32 Z1538 32),Z2378⟩,⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,(R u100 Z1775 100),(R u121 Z2529 121)⟩,⟨⟨(R u44 Z531 44),Z3545,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1210 u96 96),(R Z4070 u91 91),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1962 7),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1394 32),(R u44 Z2242 44),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3198,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3923,Z900,Z900⟩,(R (R Z1582 u91 91) u96 96),Z2412⟩,⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u100 Z1847 100) u108 108),(R Z2567 u58 58)⟩,⟨⟨(R Z577 u108 108),Z3577,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1261 121),Z4115,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2003 71),Z2710⟩,⟨⟨(R u71 Z726 71),Z3793,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R Z2301 u61 61),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3243,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z951,Z3943,Z951,Z951⟩,(R u1 Z1653 1),Z2439⟩,⟨⟨Z431,Z3443,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,Z2607⟩,⟨⟨Z618,Z3633,Z618,Z618⟩,⟨(R Z1317 u122 122),Z4142,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2081 57),(R Z2750 u125 125)⟩,⟨⟨(R Z789 u96 96),Z3835,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1480 u125 125),Z2334,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3293,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z3965,Z991,Z991⟩,(R u100 Z1720 100),Z2488⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),Z2647⟩,⟨⟨(R u6 Z650 6),Z3701,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4165,Z1378,Z1378⟩,(R (R Z2165 u105 105) u108 108),(R u120 Z2782 120)⟩,⟨⟨(R u65 Z826 65),Z3875,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,Z2358,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3101 u108 108) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3905,Z876,Z876⟩,(R u32 Z1543 32),Z2382⟩,⟨⟨Z315,Z3335,Z315,Z315⟩,⟨Z1043,Z3987,Z1043,Z1043⟩,Z1784,Z2541⟩,⟨⟨(R u44 Z543 44),Z3550,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1225 57),(R Z4075 u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1973 7),Z2688⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2276,Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z3927,Z913,Z913⟩,(R Z1586 u91 91),Z2416⟩,⟨⟨(R u1 Z385 1),Z3408,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R u100 Z1851 100) u108 108),Z2579⟩,⟨⟨Z584,Z3593,Z584,Z584⟩,⟨Z1277,Z4120,Z1277,Z1277⟩,Z2013,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3806,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2311,Z2845⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,Z3947,Z962,Z962⟩,(R u65 Z1670 65),Z2463⟩,⟨⟨Z440,Z3460,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,(R Z2618 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4147,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u44 Z2118 44),Z2758⟩,⟨⟨(R u1 Z795 1),Z3854,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2339,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3301 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3969,Z1001,Z1001⟩,Z1725,(R u57 Z2497 57)⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4054,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),Z2662⟩,⟨⟨(R u70 Z661 70),Z3710,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1382 32),(R (R Z2169 u108 108) u122 122),Z2786⟩,⟨⟨(R u65 Z835 65),Z3879,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2362,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R Z3909 u91 91),Z884,Z884⟩,Z1547,Z2390⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3997,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1828 100),Z2551⟩,⟨⟨Z559,Z3563,Z559,Z559⟩,⟨(R u57 Z1232 57),Z4082,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1978 7),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1424 u91 91) u96 96),Z2283,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3933,Z925,Z925⟩,(R (R u32 Z1610 32) u64 64),(R u107 Z2421 107)⟩,⟨⟨(R u65 Z399 65),Z3415,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1863,(R Z2589 u122 122)⟩,⟨⟨Z599,Z3614,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4133,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u120 Z2045 120),Z2732⟩,⟨⟨(R u32 Z749 32),Z3816,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1466,(R Z2326 u125 125),Z2850⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3257,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3951,Z975,Z975⟩,(R u65 Z1682 65),Z2471⟩,⟨⟨Z450,Z3470,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1902 u69 69),Z2632⟩,⟨⟨Z633,Z3668,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4152,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2126,Z2762⟩,⟨⟨(R u1 Z804 1),Z3861,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2343,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3313 u96 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3975,Z1013,Z1013⟩,(R u100 Z1733 100),(R u57 Z2505 57)⟩,⟨⟨(R Z499 u43 43),Z3515,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨Z1163,Z4058,Z1163,Z1163⟩,(R u70 Z1944 70),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z670 70),Z3732,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1386 32),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u120 Z2791 120)⟩,⟨⟨Z847,Z3883,Z847,Z847⟩,(R Z1528 u96 96),Z2367,(R u121 (R u107 Z3028 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u44 Z3072 44),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3897,Z860,Z860⟩,Z1534,Z2374⟩,⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3980,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1768 u36 36) u43 43),(R u121 Z2523 121)⟩,⟨⟨(R Z521 u91 91),Z3524,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1193 120),(R Z4066 u91 91),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1951 70),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u44 Z2235 44),Z2797⟩⟩,⟨⟨⟨Z35,(R (R Z3182 u61 61) u64 64),Z35,Z35⟩,⟨Z895,Z3918,Z895,Z895⟩,Z1575,(R u107 Z2409 107)⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1838 100),(R Z2563 u58 58)⟩,⟨⟨Z574,Z3572,Z574,Z574⟩,⟨(R u121 Z1251 121),Z4088,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1999 71),Z2704⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R Z2297 u61 61),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z3938,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),Z2432⟩,⟨⟨(R Z417 u105 105),Z3427,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1875 u5 5),Z2595⟩,⟨⟨Z612,Z3625,Z612,Z612⟩,⟨Z1307,Z4139,Z1307,Z1307⟩,(R u57 Z2070 57),Z2745⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,(R Z1477 u125 125),Z2331,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3263 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3962,Z982,Z982⟩,Z1701,Z2485⟩,⟨⟨Z459,Z3486,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4043,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1914 6),Z2644⟩,⟨⟨(R u6 Z644 6),Z3691,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4159,Z1375,Z1375⟩,(R Z2142 u58 58),(R Z2779 u56 56)⟩,⟨⟨Z814,Z3868,Z814,Z814⟩,(R u32 Z1496 32),Z2355,(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3096,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3902,Z872,Z872⟩,(R u32 Z1539 32),Z2379⟩,⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3984,Z1037,Z1037⟩,(R u107 (R u100 Z1777 100) 107),(R u121 Z2531 121)⟩,⟨⟨(R u44 Z534 44),Z3546,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1216,(R Z4071 u91 91),Z1216,Z1216⟩,(R u7 Z1967 7),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u7 Z691 7),Z3757,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u44 (R (R Z2245 u36 36) u43 43) 44),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3199,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3924,Z902,Z902⟩,(R (R Z1583 u91 91) u96 96),(R u107 Z2413 107)⟩,⟨⟨(R u1 Z377 1),Z3386,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4006,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1848 100),Z2570⟩,⟨⟨(R Z578 u108 108),Z3579,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1263 u91 91),Z4116,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z2004 71),Z2713⟩,⟨⟨(R u71 Z727 71),Z3801,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),(R Z2302 u61 61),(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z188,Z3244,Z188,Z188⟩,⟨Z952,Z3944,Z952,Z952⟩,(R u1 Z1655 1),(R u44 Z2442 44)⟩,⟨⟨Z433,Z3445,Z433,Z433⟩,⟨Z1105,Z4027,Z1105,Z1105⟩,Z1886,Z2613⟩,⟨⟨Z619,Z3635,Z619,Z619⟩,⟨(R Z1318 u122 122),Z4144,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2083 57),(R Z2751 u125 125)⟩,⟨⟨(R Z790 u96 96),Z3837,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1481,Z2335,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3295 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3966,Z992,Z992⟩,(R u100 Z1721 100),(R u57 Z2490 57)⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,⟨(R u71 Z1148 71),(R Z4048 u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),Z2649⟩,⟨⟨(R u6 Z651 6),Z3703,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1379,Z4166,Z1379,Z1379⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z828 65),Z3876,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,Z2359,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3102 u108 108) u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3906,Z878,Z878⟩,(R u32 Z1544 32),Z2384⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3339,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3988,Z1045,Z1045⟩,(R u107 Z1786 107),Z2542⟩,⟨⟨Z548,Z3553,Z548,Z548⟩,⟨(R u57 Z1226 57),(R Z4076 u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1974 7),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2278,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z3928,Z916,Z916⟩,(R u32 Z1589 32),Z2418⟩,⟨⟨(R u1 Z386 1),Z3410,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2583⟩,⟨⟨Z586,Z3594,Z586,Z586⟩,⟨(R Z1291 u58 58),Z4121,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z2034 u36 36) u56 56),(R Z2726 u61 61)⟩,⟨⟨Z735,Z3809,Z735,Z735⟩,Z1460,Z2317,Z2846⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3254,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z3948,Z964,Z964⟩,(R u65 Z1673 65),Z2464⟩,⟨⟨Z442,Z3465,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,(R Z2619 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,Z4148,Z1333,Z1333⟩,(R u44 Z2119 44),Z2759⟩,⟨⟨(R u1 Z798 1),Z3858,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2340,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3302,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3970,Z1002,Z1002⟩,Z1727,(R u57 Z2499 57)⟩,⟨⟨Z477,Z3509,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4055,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u70 Z664 70),Z3725,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u107 Z2214 107),Z2787⟩,⟨⟨(R u65 Z837 65),Z3880,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2363,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,(R Z3910 u91 91),Z886,Z886⟩,Z1549,Z2392⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3998,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1829 100),Z2553⟩,⟨⟨Z561,Z3564,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1988 71),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1426 u91 91) u96 96),Z2285,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3934,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),Z2422⟩,⟨⟨(R u65 Z402 65),Z3417,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1864,(R Z2591 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3615,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4134,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z2048 100),Z2733⟩,⟨⟨(R u32 Z751 32),Z3817,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1468,(R (R Z2327 u105 105) u125 125),Z2858⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3258 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3952,Z976,Z976⟩,(R u65 Z1685 65),Z2477⟩,⟨⟨Z451,Z3471,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4039,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1904 u69 69),Z2638⟩,⟨⟨(R u6 Z635 6),Z3670,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u44 Z2128 44),Z2770⟩,⟨⟨(R u1 Z806 1),Z3862,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2345,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,Z3976,Z1017,Z1017⟩,Z1736,(R u57 Z2506 57)⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨Z1164,Z4060,Z1164,Z1164⟩,(R u70 Z1946 70),Z2677⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1387 32),(R (R u107 (R Z2219 u105 105) 107) u108 108),(R u120 Z2792 120)⟩,⟨⟨Z849,Z3884,Z849,Z849⟩,(R Z1529 u96 96),Z2368,(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3898,Z863,Z863⟩,(R u32 Z1535 32),Z2376⟩,⟨⟨(R u71 Z309 71),Z3323,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3981,Z1032,Z1032⟩,(R (R Z1771 u36 36) u43 43),(R u121 Z2525 121)⟩,⟨⟨Z527,Z3525,Z527,Z527⟩,⟨(R u120 Z1196 120),(R Z4068 u91 91),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1952,Z2682⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,(R u32 Z1392 32),(R u44 Z2236 44),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3921,Z896,Z896⟩,Z1576,Z2410⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4003,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1841 100),(R Z2565 u58 58)⟩,⟨⟨(R Z575 u108 108),Z3574,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1252 121),Z4089,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2000 71),Z2706⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R Z2299 u61 61),(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z141,(R (R Z3236 u59 59) u64 64),Z141,Z141⟩,⟨(R Z949 u91 91),Z3940,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4024,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,Z2598⟩,⟨⟨Z613,Z3629,Z613,Z613⟩,⟨Z1309,Z4140,Z1309,Z1309⟩,(R u57 Z2072 57),(R Z2747 u125 125)⟩,⟨⟨Z778,Z3830,Z778,Z778⟩,(R Z1478 u125 125),Z2332,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3291,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z3963,Z985,Z985⟩,Z1710,(R Z2486 u108 108)⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),Z2645⟩,⟨⟨(R u6 Z647 6),Z3696,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1376 32),Z4160,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2161,(R u120 Z2780 120)⟩,⟨⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1497 32),Z2356,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3099 u108 108) u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3903,Z873,Z873⟩,(R u32 Z1540 32),Z2380⟩,⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z3985 u91 91),Z1039,Z1039⟩,(R u100 Z1778 100),(R u121 Z2532 121)⟩,⟨⟨Z538,Z3547,Z538,Z538⟩,⟨(R u57 Z1220 57),(R Z4072 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,(R u44 (R (R Z2247 u36 36) u43 43) 44),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3925,Z905,Z905⟩,(R Z1584 u96 96),(R u107 Z2414 107)⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R u100 Z1849 100) u108 108),Z2573⟩,⟨⟨(R Z579 u108 108),Z3589,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1269,Z4117,Z1269,Z1269⟩,Z2005,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3803,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,Z2304,Z2843⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3945,Z953,Z953⟩,(R u1 Z1659 1),(R u44 Z2448 44)⟩,⟨⟨Z434,Z3446,Z434,Z434⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,Z1889,(R Z2615 u59 59)⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,⟨(R Z1319 u122 122),Z4145,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z2086 u43 43),(R Z2752 u125 125)⟩,⟨⟨(R Z791 u96 96),Z3840,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1482 32),Z2336,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3296,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3967,Z999,Z999⟩,(R u100 Z1722 100),(R u57 Z2493 57)⟩,⟨⟨Z469,Z3498,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1925 6),Z2651⟩,⟨⟨(R u6 Z653 6),Z3707,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u32 Z1380 32),Z4167,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2784⟩,⟨⟨(R u65 Z830 65),Z3877,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2360,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3103 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3907,Z880,Z880⟩,Z1545,Z2385⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3341,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,(R u107 Z1789 107),Z2545⟩,⟨⟨Z554,Z3555,Z554,Z554⟩,⟨(R u57 Z1229 57),Z4079,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1976 7),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1422 u91 91) u96 96),Z2280,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3929,Z919,Z919⟩,(R u32 Z1601 32),(R u107 Z2419 107)⟩,⟨⟨Z391,Z3412,Z391,Z391⟩,⟨Z1079,Z4013,Z1079,Z1079⟩,Z1854,Z2586⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4122,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u120 Z2040 120),Z2729⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,Z1462,(R (R Z2323 u105 105) u125 125),Z2847⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3255,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,(R Z3949 u91 91),Z972,Z972⟩,(R u65 Z1676 65),Z2465⟩,⟨⟨Z443,Z3467,Z443,Z443⟩,⟨(R u7 Z1120 7),(R Z4033 u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1336,Z4150,Z1336,Z1336⟩,(R u44 Z2121 44),Z2760⟩,⟨⟨(R u1 Z800 1),Z3859,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,Z2341,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z3304 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3973,Z1003,Z1003⟩,(R u100 Z1730 100),(R u57 Z2502 57)⟩,⟨⟨Z480,Z3510,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1940 70),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z667 70),Z3727,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u107 Z2216 107),Z2788⟩,⟨⟨Z840,Z3881,Z840,Z840⟩,Z1525,Z2365,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3911,Z889,Z889⟩,Z1550,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z3999,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1832 100),Z2554⟩,⟨⟨Z564,Z3566,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨Z709,Z3783,Z709,Z709⟩,Z1428,Z2287,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3935,Z931,Z931⟩,(R (R u32 Z1612 32) u64 64),Z2424⟩,⟨⟨(R u65 Z405 65),Z3418,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),(R Z4017 u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1866,(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3616,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z4135,Z1296,Z1296⟩,(R u120 (R u100 Z2049 100) 120),Z2738⟩,⟨⟨(R u32 Z755 32),Z3820,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1471,(R (R Z2328 u105 105) u125 125),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3259 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3957,Z977,Z977⟩,(R Z1687 u105 105),(R Z2482 u108 108)⟩,⟨⟨Z453,Z3472,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,Z2641⟩,⟨⟨(R u6 Z638 6),Z3677,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4155,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u44 Z2130 44),Z2771⟩,⟨⟨(R u1 Z808 1),Z3863,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1492 32),Z2346,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3977,Z1019,Z1019⟩,Z1744,(R u121 Z2516 121)⟩,⟨⟨(R u107 Z504 107),Z3519,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u32 Z1168 32),Z4061,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1947 70),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1388 32),(R (R u107 (R Z2220 u105 105) 107) u108 108),(R u120 Z2793 120)⟩,⟨⟨Z854,Z3885,Z854,Z854⟩,(R Z1530 u96 96),Z2369,(R u121 (R u107 Z3037 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3083,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3900,Z866,Z866⟩,(R u32 Z1537 32),Z2377⟩,⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3982,Z1034,Z1034⟩,(R u107 (R u100 Z1774 100) 107),(R u121 Z2528 121)⟩,⟨⟨Z528,Z3534,Z528,Z528⟩,⟨(R u120 Z1202 120),(R Z4069 u91 91),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1958,(R u100 Z2683 100)⟩,⟨⟨Z686,Z3752,Z686,Z686⟩,(R u32 Z1393 32),(R u44 Z2239 44),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3922,Z898,Z898⟩,(R (R Z1581 u91 91) u96 96),Z2411⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4004,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R u100 Z1846 100) u108 108),(R Z2566 u58 58)⟩,⟨⟨(R Z576 u108 108),Z3575,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1260 121),Z4114,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2002 71),Z2707⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),(R Z2300 u61 61),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3237 u59 59) u61 61),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z950 u91 91),Z3942,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1649 1),(R u44 Z2436 44)⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,Z2601⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,(R u57 Z2074 57),(R Z2748 u125 125)⟩,⟨⟨(R Z786 u96 96),Z3833,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1479 u125 125),Z2333,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z3292 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z3964,Z989,Z989⟩,(R Z1715 u36 36),(R Z2487 u108 108)⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),Z2646⟩,⟨⟨(R u6 Z648 6),Z3697,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,Z4161,Z1377,Z1377⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2357,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3100 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3904,Z875,Z875⟩,(R u32 Z1541 32),Z2381⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,(R Z3986 u91 91),Z1041,Z1041⟩,(R u107 (R u100 Z1780 100) 107),Z2537⟩,⟨⟨(R u44 Z540 44),Z3548,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1223 57),(R Z4074 u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,(R u44 (R (R Z2248 u36 36) u43 43) 44),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3204,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3926,Z907,Z907⟩,(R (R Z1585 u91 91) u96 96),(R u107 Z2415 107)⟩,⟨⟨(R u1 Z383 1),Z3390,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R u100 Z1850 100) u108 108),Z2577⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨Z1274,Z4118,Z1274,Z1274⟩,Z2011,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3805,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2306,Z2844⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z3946,Z958,Z958⟩,Z1661,(R Z2459 u64 64)⟩,⟨⟨Z437,Z3458,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4030,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,(R Z2616 u59 59)⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,⟨(R Z1320 u122 122),Z4146,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2117,Z2753⟩,⟨⟨Z792,Z3841,Z792,Z792⟩,(R u32 Z1484 32),Z2337,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z3298 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3968,Z1000,Z1000⟩,Z1724,(R u57 Z2496 57)⟩,⟨⟨Z472,Z3501,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1926,Z2656⟩,⟨⟨Z656,Z3708,Z656,Z656⟩,(R u32 Z1381 32),(R (R Z2168 u105 105) u122 122),Z2785⟩,⟨⟨(R u65 Z832 65),Z3878,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,Z2361,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3104 u108 108) u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3908,Z882,Z882⟩,Z1546,Z2386⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3352,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1826 100),Z2548⟩,⟨⟨Z556,Z3557,Z556,Z556⟩,⟨(R u57 Z1231 57),Z4081,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1977 7),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1423 u91 91) u96 96),Z2281,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3930,Z921,Z921⟩,(R (R u32 Z1609 32) u64 64),(R u107 Z2420 107)⟩,⟨⟨(R u65 Z396 65),Z3413,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4014,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,(R Z2588 u122 122)⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,⟨(R Z1293 u58 58),Z4132,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u120 (R u100 Z2043 100) 120),Z2730⟩,⟨⟨(R u32 Z745 32),Z3811,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1465,(R (R Z2325 u105 105) u125 125),Z2849⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3256,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,(R Z3950 u91 91),Z973,Z973⟩,(R u65 Z1679 65),Z2469⟩,⟨⟨Z448,Z3469,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2629⟩,⟨⟨(R Z631 u69 69),Z3665,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1343,Z4151,Z1343,Z1343⟩,Z2124,Z2761⟩,⟨⟨(R u1 Z802 1),Z3860,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2342,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z3307 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,(R u100 Z1731 100),(R u57 Z2503 57)⟩,⟨⟨(R Z496 u43 43),Z3512,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1158,Z4057,Z1158,Z1158⟩,(R u70 Z1941 70),Z2675⟩,⟨⟨(R u70 Z668 70),Z3729,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R (R u107 (R Z2217 u105 105) 107) u108 108),(R u120 Z2790 120)⟩,⟨⟨Z845,Z3882,Z845,Z845⟩,Z1526,Z2366,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3912,Z892,Z892⟩,Z1552,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,(R u100 Z1835 100),Z2560⟩,⟨⟨Z565,Z3568,Z565,Z565⟩,⟨Z1237,Z4085,Z1237,Z1237⟩,(R u71 Z1994 71),Z2701⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,Z2289,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3936,Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),(R u107 Z2425 107)⟩,⟨⟨(R u65 Z408 65),Z3424,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,(R Z2593 u122 122)⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨Z1297,Z4137,Z1297,Z1297⟩,(R u120 Z2051 120),Z2739⟩,⟨⟨(R u32 Z758 32),Z3823,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1475,Z2329,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3260 u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3958,Z978,Z978⟩,Z1693,(R Z2483 u108 108)⟩,⟨⟨Z454,Z3477,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1909 6),Z2642⟩,⟨⟨(R u6 Z641 6),Z3689,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),Z4156,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u44 Z2132 44),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z809 1),Z3864,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1493 32),Z2348,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3978,Z1022,Z1022⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u107 Z507 107),Z3521,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u32 Z1174 32),Z4062,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1949 70),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R (R u107 Z2221 107) u108 108),(R u120 Z2794 120)⟩,⟨⟨Z856,Z3886,Z856,Z856⟩,(R Z1531 u96 96),Z2371,(R u121 (R u107 Z3039 107) 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455912 ok2455912)
