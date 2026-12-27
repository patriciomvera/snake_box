import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057823949) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 3342701) (lf 12013887651) (lf 12013887651)) (lf 4501284810151336230938) (lf 62127843434569)) (node (node (lf 647215) (lf 141303419347177) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 14630838362) (lf 128105521160359) (lf 128105521160359)) (lf 69823350956091) (lf 14564270233)) (node (node (lf 14429642899) (lf 140203773386943) (lf 14429642899) (lf 14429642899)) (node (lf 11745452199) (lf 119858042454056) (lf 11745452199) (lf 11745452199)) (lf 13356277955) (lf 140752388227232)) (node (node (lf 6241361941) (lf 3211553) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447573) (lf 139652607492186) (lf 103916265447573) (lf 103916265447573)) (lf 128107668971721) (lf 1071984270166769830))) (node (node (node (lf 172037) (lf 69826572574799) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 10201636888) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844155546) (lf 6107619411)) (node (node (lf 663569) (lf 1007667) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 10201735192) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117039) (lf 14899962058)) (node (node (lf 252219172996677640) (lf 141304224751857) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 91882494582086001678942224) (lf 131953475846196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13758931139) (lf 15504007331)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 12819161239) (lf 136355548954736) (lf 12819161239) (lf 12819161239)) (lf 129206375243971) (lf 136904835899561))) (node (node (node (lf 1122313) (lf 140203773485287) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 15301910628) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311917) (lf 52232641372183)) (node (node (lf 10403094675) (lf 1153058409375531192) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 15302008932) (lf 4094042157) (lf 4094042157)) (lf 292768064666533920) (lf 69825364418639)) (node (node (lf 7969822190145161576584) (lf 3260675) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497287824) (lf 117660629778496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 56630687948871) (lf 130307497681093)) (node (node (lf 1318945) (lf 3309887) (lf 1318945) (lf 1318945)) (lf 66524816023577) (lf 6241755205) (lf 130307900137643))) (node (node (node (lf 630829) (lf 62129856716849) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 1187975) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 14564384969)) (node (node (lf 12147925139) (lf 17181941996) (lf 12147925139) (lf 12147925139)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (lf 106115288670369) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3260687) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824099) (lf 138551887888456) (lf 12550824099) (lf 12550824099)) (lf 1646665) (lf 56631426072614)) (node (node (lf 2617548835) (lf 3178845) (lf 2617548835) (lf 2617548835)) (lf 136902151184565) (lf 6375989319) (lf 68726792429645)))) (node (node (node (node (lf 548883) (lf 139104127590605) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559987) (lf 12396716465226540187664)) (node (node (lf 1695889) (lf 132507057660081) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 15436144742) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705567) (lf 52233044189267)) (node (node (lf 18143619768341) (lf 1153061708313116862) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (lf 15235342531) (lf 6913040483)) (node (node (lf 12684861595) (lf 3195173) (lf 12684861595) (lf 12684861595)) (node (lf 828761849185206420) (lf 136354743648356) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560262138234951729288) (lf 128108608659657))) (node (node (node (lf 1220741) (lf 13503521126143398363182) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 12080685108) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026805) (lf 6107586579)) (node (node (lf 1712273) (lf 67076786634802) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 12080783412) (lf 129204361715875) (lf 129204361715875)) (lf 17114325179) (lf 122060489179290)) (node (node (lf 101715631349911) (lf 17249050817) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 105565599039546) (lf 106114751783085) (lf 106114751783085)) (lf 125907840344261) (lf 1876069)) (node (node (lf 3468267126628559306774) (lf 3162419) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 101167016493206) (lf 139654620758136) (lf 101167016493206) (lf 101167016493206)) (lf 129207314800843) (lf 132506789159081))) (node (node (node (lf 110512261243017) (lf 140203773485231) (lf 110512261243017) (lf 110512261243017)) (node (lf 10847144907794593103878) (lf 1917061) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 95507501207548606221221916) (lf 51682885550102)) (node (node (lf 12013756563) (lf 8389615675) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 1917073) (lf 7315365933) (lf 7315365933)) (lf 106115691421881) (lf 14967070927)) (node (node (lf 50029859659795) (lf 3350935) (lf 50029859659795) (lf 50029859659795)) (node (lf 3557187619) (lf 15705047104) (lf 3557187619) (lf 3557187619)) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 10625612834976808796176) (lf 3227973) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12953526453) (lf 14027432139) (lf 129207851638955))) (node (node (node (lf 1679505) (lf 508967238280806448) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 11275395112) (lf 26940786647049) (lf 26940786647049)) (lf 139101174472861) (lf 16711885015)) (node (node (lf 12147990677) (lf 16980476092) (lf 12147990677) (lf 12147990677)) (node (lf 7449485359) (lf 125354526933016) (lf 7449485359) (lf 7449485359)) (lf 9445602264933595545760) (lf 14967054545)) (node (node (lf 981871590655615122) (lf 3195157) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 43985364631620) (lf 128108608643239)) (node (node (lf 2886000675) (lf 3293533) (lf 2886000675) (lf 2886000675)) (lf 106115288604825) (lf 14027448523) (lf 13429788193594314162220)))) (node (node (node (node (lf 1335431) (lf 8855504637150434525356) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 57349) (lf 55528357437477) (lf 55528357437477)) (lf 103916399648923) (lf 14027448521)) (node (node (lf 1433759) (lf 9445818464107210014928) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 16107233392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11732696719070832476190) (lf 51133398212635)) (node (node (lf 31338296188951) (lf 17249067261) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416622121) (lf 102266661453876) (lf 35737416622121) (lf 35737416622121)) (lf 55530236715075) (lf 6913024035)) (node (node (lf 846764701413228692) (lf 3211559) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12416606375) (lf 131956831289446) (lf 12416606375) (lf 12416606375)) (lf 50033081278531) (lf 132506789404841))) (node (node (node (lf 73735) (lf 140203907735787) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 12885991488) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504365) (lf 1769620)) (node (node (lf 3422724115) (lf 141303956185305) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 12886089792) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 17114325151) (lf 1567320846287716380)) (node (node (lf 88520954912905) (lf 17248952513) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 125356808634426) (lf 132504104607919) (lf 132504104607919)) (lf 1630279) (lf 59380406698052)) (node (node (lf 14966595743) (lf 3211577) (lf 14966595743) (lf 14966595743)) (lf 35737953542185) (lf 1679437) (lf 8855486620552901755048))) (node (node (node (lf 237585) (lf 9372026984762366017710) (lf 237585) (lf 237585)) (node (lf 11745435815) (lf 16644087928) (lf 11745435815) (lf 11745435815)) (lf 106115557187757) (lf 119311441649815)) (node (node (lf 29139004497941) (lf 2072701) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 16644186232) (lf 15906218155) (lf 15906218155)) (lf 106115691323553) (lf 17114587351)) (node (node (lf 10404368998033204142098) (lf 3195149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11289668610479358230546) (lf 139650862661696) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 118211393151171) (lf 1044961022799544484)) (node (node (lf 10805829785) (lf 3162443) (lf 10805829785) (lf 10805829785)) (lf 12953526441) (lf 15906513101) (lf 1062978719843958954))) (node (node (node (lf 918828892453732484) (lf 132507192107217) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252224121671548936) (lf 12483354682) (lf 252224121671548936) (lf 252224121671548936)) (lf 9298023808194401697964) (lf 136903762043033)) (node (node (lf 47830836387863) (lf 69826438225983) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 136349643374616) (lf 4228243495) (lf 4228243495)) (lf 1597507) (lf 14966988961)) (node (node (lf 1286173) (lf 3211543) (lf 1286173) (lf 1286173)) (node (lf 2213861519564692815892) (lf 138552827412566) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 43985364615176) (lf 131407143526599)) (node (node (lf 3615787041520735256611) (lf 3342687) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9150449853405299277976) (lf 13893198023) (lf 132507057873101)))) (node (node (node (node (lf 1597603) (lf 1957999) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1187845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911211163) (lf 132505178579145)) (node (node (lf 1187857) (lf 9445818464106941382832) (lf 1187857) (lf 1187857)) (node (lf 1342104577746755618) (lf 16912539772) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 140200686117051) (lf 4501428942933745877018)) (node (node (lf 144128933447761928) (lf 141304358969537) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 62125695672361) (lf 119858847760436) (lf 62125695672361) (lf 62125695672361)) (lf 11953940559313576148996) (lf 15369789635)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 12416508055) (lf 16108044400) (lf 12416508055) (lf 12416508055)) (lf 113813212455107) (lf 136905372803301))) (node (node (node (lf 1122439) (lf 132507192058063) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 14362386518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570860061) (lf 1761367)) (node (node (lf 5570224147) (lf 140754200363224) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 14362484822) (lf 3288703019) (lf 3288703019)) (lf 35738356260897) (lf 69825364451415)) (node (node (lf 6789122479188201341064) (lf 3195139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607913) (lf 136351925076026) (lf 132504104607913) (lf 132504104607913)) (lf 56630151028807) (lf 59380406452260)) (node (node (lf 12819095703) (lf 3162431) (lf 12819095703) (lf 12819095703)) (lf 66524279119913) (lf 7315497035) (lf 131407546245323))) (node (node (node (lf 368645) (lf 9372022478413690945710) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665309) (lf 118761685827734)) (node (node (lf 99516071190675) (lf 68727664902204) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 17046839422) (lf 12684992677) (lf 12684992677)) (lf 106115557171361) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 3326221) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170899) (lf 126457259802696) (lf 12148170899) (lf 12148170899)) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 12953329821) (lf 3178833) (lf 12953329821) (lf 12953329821)) (lf 16711622825) (lf 5436465223) (lf 62129722662989))) (node (node (node (lf 253959) (lf 132507192074417) (lf 253959) (lf 253959)) (node (lf 101716168335525) (lf 13422878792) (lf 101716168335525) (lf 101716168335525)) (lf 9298023808193998979228) (lf 16711885001)) (node (node (lf 10268893331) (lf 69826371108926) (lf 10268893331) (lf 10268893331)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 6644342851) (lf 17248755873)) (node (node (lf 2214830101) (lf 3195163) (lf 2214830101) (lf 2214830101)) (node (lf 270245118056103956) (lf 15705260122) (lf 270245118056103956) (lf 270245118056103956)) (lf 119310502125705) (lf 1071984270166999238)) (node (node (lf 15235063971) (lf 3178861) (lf 15235063971) (lf 15235063971)) (lf 67624059232283) (lf 16040714439) (lf 130307900350637))))) (node (node (node (node (node (lf 286725) (lf 132507057823917) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 3162479) (lf 15235113123) (lf 15235113123)) (lf 4501284810151336165402) (lf 62127843418185)) (node (node (lf 9961593105864873607174) (lf 132507057856721) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 15301640199) (lf 128104447402121) (lf 128104447402121)) (lf 69823350956079) (lf 16711884953)) (node (node (lf 14429708439) (lf 140754603065566) (lf 14429708439) (lf 14429708439)) (node (lf 12819226795) (lf 125355600674856) (lf 12819226795) (lf 12819226795)) (lf 13624713411) (lf 1153043564894748832)) (node (node (lf 6241624093) (lf 3277089) (lf 6241624093) (lf 6241624093)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443769540) (lf 1071983720075411622))) (node (node (node (lf 303109) (lf 69826572574767) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 11274616837) (lf 99517413499043) (lf 99517413499043)) (lf 846779546229620890) (lf 5839151171)) (node (node (lf 1187977) (lf 811091) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 11274616849) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117023) (lf 14899962010)) (node (node (lf 88520954929301) (lf 17249050873) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494649641645491191824) (lf 136351522422836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 125907840311491) (lf 15772442819)) (node (node (lf 4228112407) (lf 3178801) (lf 4228112407) (lf 4228112407)) (node (lf 855785096216887446) (lf 138554572243056) (lf 855785096216887446) (lf 855785096216887446)) (lf 129207314784459) (lf 128108474212521))) (node (node (node (lf 40134926082057) (lf 131407411994831) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 15435874309) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311901) (lf 51682885648454)) (node (node (lf 12013707411) (lf 1153058409375531192) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 292768064666468384) (lf 69825364418591)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827363070096) (lf 119859653066816) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 35736342749209) (lf 3350935) (lf 35736342749209) (lf 35736342749209)) (lf 66524279021593) (lf 7315497029) (lf 131407411962059))) (node (node (node (lf 9887797121271134814212) (lf 62129722499121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 10200743943) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138589) (lf 16711885015)) (node (node (lf 99516339658901) (lf 140754468831420) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 141300197695665) (lf 140202699579599)) (node (node (lf 120409073901723) (lf 3293455) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824083) (lf 139651399532616) (lf 12550824083) (lf 12550824083)) (lf 44535120453701) (lf 60480052314150)) (node (node (lf 2885984291) (lf 3195229) (lf 2885984291) (lf 2885984291)) (lf 101716973658265) (lf 7449731143) (lf 68726792429613)))) (node (node (node (node (lf 548899) (lf 139104127590573) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559979) (lf 114912858317001)) (node (node (lf 1302663) (lf 141303419314385) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 1916935) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11732417495893935505438) (lf 52233044189211)) (node (node (lf 13745439023113) (lf 140203706269886) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 15235375299) (lf 6778806339)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (node (lf 846776247694688404) (lf 138553766936676) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262142083443769480) (lf 128108608659625))) (node (node (node (lf 1351813) (lf 13503584177088541343790) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 12482723845) (lf 125905692598437) (lf 125905692598437)) (lf 35738222026797) (lf 14564237461)) (node (node (lf 1204243) (lf 1859763) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 140200551866543) (lf 68725718605901)) (node (node (lf 119307817394327) (lf 17249018097) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849709) (lf 109963645616186) (lf 132503030849709) (lf 132503030849709)) (lf 15369576645) (lf 59930162520101)) (node (node (lf 10805829787) (lf 3277107) (lf 10805829787) (lf 10805829787)) (node (lf 104465954029718) (lf 139654889193596) (lf 104465954029718) (lf 104465954029718)) (lf 129207314768067) (lf 136904835670185))) (node (node (node (lf 6198790635083801870468) (lf 140203773452495) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 16107044869) (lf 96218610196643) (lf 96218610196643)) (lf 95509714830349899919622172) (lf 423386199232135190)) (node (node (lf 801725406134829203) (lf 8523833435) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686315) (lf 16107044881) (lf 11879686315) (lf 11879686315)) (lf 106115691421873) (lf 17114587355)) (node (node (lf 50031738740763) (lf 3178761) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 131954281152576) (lf 3557187603) (lf 3557187603)) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 106113677910173) (lf 3293509) (lf 106113677910173) (lf 106113677910173)) (lf 12416622761) (lf 13758980293) (lf 1071986469458690250))) (node (node (node (lf 1417373) (lf 62129789599792) (lf 1417373) (lf 1417373)) (node (lf 2066251531580122365960) (lf 12080021511) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 139100905971885) (lf 14564384921)) (node (node (lf 6641530511650192507012) (lf 140754468831420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (lf 9445602264933595480224) (lf 17248805081)) (node (node (lf 981886983952629915) (lf 3227925) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 29140480991253) (lf 15705227350) (lf 29140480991253) (lf 29140480991253)) (lf 360328107062231048) (lf 131407277777095)) (node (node (lf 3422871587) (lf 3342685) (lf 3422871587) (lf 3422871587)) (lf 136902151184553) (lf 14027448519) (lf 13429788191944442740780)))) (node (node (node (node (lf 1597575) (lf 9298240007368015970476) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 1105925) (lf 55528894308389) (lf 55528894308389)) (lf 103916399583387) (lf 132505178595529)) (node (node (lf 1695903) (lf 9445818464107210014896) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 16643981319) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953575611) (lf 52232909905947)) (node (node (lf 31337759301641) (lf 141304359002305) (lf 31337759301641) (lf 31337759301641)) (node (lf 62125695688745) (lf 105565196386356) (lf 62125695688745) (lf 62125695688745)) (lf 55530505150531) (lf 13060754226330580041762)) (node (node (lf 1302559) (lf 3227943) (lf 1302559) (lf 1302559)) (node (lf 12416606359) (lf 136354877866086) (lf 12416606359) (lf 12416606359)) (lf 1486230763086635074) (lf 136904835915977))) (node (node (node (lf 188423) (lf 132507192090831) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 13422362629) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 33539064504349) (lf 14497120404)) (node (node (lf 5570207763) (lf 141303956185273) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 13422362641) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588751483038) (lf 1567320846287601692)) (node (node (lf 101715631349909) (lf 9482770506747171700928) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 126456320278586) (lf 106114751766697) (lf 106114751766697)) (lf 47833655337027) (lf 59380406698020)) (node (node (lf 10671579287) (lf 3277113) (lf 10671579287) (lf 10671579287)) (lf 35737953542169) (lf 5436448843) (lf 9150634525732254580904))) (node (node (node (lf 368657) (lf 8855513644349823500462) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 16912449541) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187741) (lf 122609976533143)) (node (node (lf 10182728842672787832836) (lf 68727732019293) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686309) (lf 16912449553) (lf 11879686309) (lf 11879686309)) (lf 141300197744817) (lf 14967038111)) (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482931) (lf 117661166649416) (lf 1482931) (lf 1482931)) (lf 127007486173379) (lf 1062975421309026468)) (node (node (lf 12953329823) (lf 3195211) (lf 12953329823) (lf 12953329823)) (lf 12953526425) (lf 15906480325) (lf 1071985919098699946))) (node (node (node (lf 253969) (lf 132507192107185) (lf 253969) (lf 253969)) (node (lf 252227970163589128) (lf 12885426183) (lf 252227970163589128) (lf 252227970163589128)) (lf 9298023808194401697948) (lf 1777865)) (node (node (lf 47830836371475) (lf 69827176546398) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 4765294659) (lf 17248805025)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (node (lf 270246767524986916) (lf 139652339056726) (lf 270246767524986916) (lf 270246767524986916)) (lf 114912455614661) (lf 131407143526567)) (node (node (lf 11208532131) (lf 3195235) (lf 11208532131) (lf 11208532131)) (lf 1531963) (lf 14966972619) (lf 132507057873069)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574823) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 1089553) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 102816351084699) (lf 16174948557)) (node (node (lf 139273) (lf 9445818463007429755056) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 17046683655) (lf 96218878664867) (lf 96218878664867)) (lf 12953575599) (lf 4501419935184131276826)) (node (node (lf 252219172996694036) (lf 17249067249) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 62126769446957) (lf 125356405981236) (lf 62126769446957) (lf 62126769446957)) (lf 11953940561512599404548) (lf 15369789603)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 12819259559) (lf 16644915320) (lf 12819259559) (lf 12819259559)) (lf 120410416455883) (lf 132506789388489))) (node (node (node (lf 1237127) (lf 132507192058031) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 14630469637) (lf 1368103) (lf 1368103)) (lf 35738221977645) (lf 52232641470535)) (node (node (lf 3422773267) (lf 140754200363192) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 35738356162593) (lf 52232909938719)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7084346957107568115856) (lf 138550948364346) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687899719) (lf 130307766132963)) (node (node (lf 14966579351) (lf 3211583) (lf 14966579351) (lf 14966579351)) (lf 66524279119897) (lf 5436448837) (lf 131407546245291))) (node (node (node (lf 630789) (lf 1974385) (lf 630789) (lf 630789)) (node (lf 15503515811) (lf 139271) (lf 15503515811) (lf 15503515811)) (lf 139100906021045) (lf 999917878962077846)) (node (node (lf 10268876947) (lf 68727664771132) (lf 10268876947) (lf 10268876947)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 141300197728441) (lf 140202699612375)) (node (node (lf 120407060603027) (lf 3162383) (lf 120407060603027) (lf 120407060603027)) (node (lf 1532083) (lf 15705112648) (lf 1532083) (lf 1532083)) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 12953329817) (lf 3211601) (lf 12953329817) (lf 12953329817)) (lf 16711622809) (lf 6376005711) (lf 62129722662957))) (node (node (node (lf 647175) (lf 141303419363537) (lf 647175) (lf 647175)) (node (lf 128104447402149) (lf 14362001415) (lf 128104447402149) (lf 128104447402149)) (lf 1564735) (lf 14564270233)) (node (node (lf 10671562903) (lf 141304358887647) (lf 10671562903) (lf 10671562903)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 5033746499) (lf 140752388292816)) (node (node (lf 4093911069) (lf 3244315) (lf 4093911069) (lf 4093911069)) (node (lf 270246767524872212) (lf 131956025983066) (lf 270246767524872212) (lf 270246767524872212)) (lf 128107132035269) (lf 1071984270166999206)) (node (node (lf 11476983971) (lf 3195245) (lf 11476983971) (lf 11476983971)) (lf 34638576115739) (lf 16040845519) (lf 139104127639757))))) (node (node (node (node (node (lf 286727) (lf 139104396091597) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4501275802401721630746) (lf 12396576851988690042896)) (node (node (lf 1302673) (lf 141303419347153) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 15301927012) (lf 128104984289445) (lf 128104984289445)) (lf 69823350956063) (lf 136903761928345)) (node (node (lf 7895918115861830975622) (lf 140754603065534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 15235326147) (lf 140751985574048)) (node (node (lf 10805813403) (lf 3326241) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571364) (lf 15705342052) (lf 846777897163571364) (lf 846777897163571364)) (lf 7969930299079227113608) (lf 132506789404901))) (node (node (node (lf 565253) (lf 69826438291535) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 855786745484361882) (lf 5839151123)) (node (node (lf 1319057) (lf 811059) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 11275477032) (lf 129205167038635) (lf 129205167038635)) (lf 12819325103) (lf 122060489179290)) (node (node (lf 84122774184073) (lf 17249050865) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645356941328) (lf 138550545711156) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 15369543875) (lf 15772442787)) (node (node (lf 6375596055) (lf 3211569) (lf 6375596055) (lf 6375596055)) (node (lf 104465954128038) (lf 139654083887216) (lf 104465954128038) (lf 104465954128038)) (lf 120410416439491) (lf 136905372803273))) (node (node (node (lf 79790579942186610048679940) (lf 131407411994799) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846892702916925472774) (lf 15436128358) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 68723570810925) (lf 51682885648406)) (node (node (lf 10403111059) (lf 8523849851) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 15436226662) (lf 4094009381) (lf 4094009381)) (lf 292768064398032928) (lf 12913148743045081579550)) (node (node (lf 1269787) (lf 3293443) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 125357211287616) (lf 1466419) (lf 1466419)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 35736342732825) (lf 3178821) (lf 35736342732825) (lf 35736342732825)) (lf 11511308765289616048152) (lf 7315628109) (lf 131407411962027))) (node (node (node (lf 1286289) (lf 62129789829200) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 10201653272) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472885) (lf 14564384921)) (node (node (lf 10537345173) (lf 17181941948) (lf 10537345173) (lf 10537345173)) (node (lf 3288719399) (lf 117657945423896) (lf 3288719399) (lf 3288719399)) (lf 7121298999747529801888) (lf 140202699579551)) (node (node (lf 120409073868947) (lf 3326223) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 44535120453641) (lf 131407277777123)) (node (node (lf 3422855203) (lf 3244381) (lf 3422855203) (lf 3422855203)) (lf 136901614280873) (lf 7449862223) (lf 13429788193594314358828)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298240007368016167116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3187075) (lf 55528894275619) (lf 55528894275619)) (lf 105016045559963) (lf 14027448525)) (node (node (lf 1433735) (lf 141303419314353) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 1917063) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11732696719620923932702) (lf 51133398278219)) (node (node (lf 31337759301653) (lf 141304359002361) (lf 31337759301653) (lf 31337759301653)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1017924579749298371) (lf 6778806307)) (node (node (lf 12684894365) (lf 3309861) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 139653278580836) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 136905372803303))) (node (node (node (lf 1613957) (lf 13503584176538181550126) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 12483338298) (lf 125906229469349) (lf 125906229469349)) (lf 35738222026781) (lf 1769668)) (node (node (lf 1543675923) (lf 1851570) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 12483436602) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866527) (lf 68725718605853)) (node (node (lf 119307280507017) (lf 141303956250817) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783081) (lf 117660227125306) (lf 106114751783081) (lf 106114751783081)) (lf 15369609413) (lf 55531981545509)) (node (node (lf 10805829783) (lf 3309875) (lf 10805829783) (lf 10805829783)) (lf 104465551376534) (lf 981897982156300482) (lf 9150666052579048063176))) (node (node (node (lf 7379382255801213173892) (lf 140203773452463) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766243) (lf 16107217008) (lf 11342766243) (lf 11342766243)) (lf 95509714816837451367415836) (lf 122610110881991)) (node (node (lf 1220629) (lf 8523833403) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 16107315312) (lf 11611234469) (lf 11611234469)) (lf 106115691421857) (lf 14967070879)) (node (node (lf 50031738707987) (lf 3227913) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 136352327729216) (lf 3959840803) (lf 3959840803)) (lf 127007486189767) (lf 1062977070778040516)) (node (node (lf 10805829789) (lf 3342661) (lf 10805829789) (lf 10805829789)) (lf 12416622745) (lf 15906480331) (lf 1071986469458690218))) (node (node (node (lf 1679517) (lf 62129655382064) (lf 1679517) (lf 1679517)) (node (lf 252227970163589156) (lf 12080701492) (lf 252227970163589156) (lf 252227970163589156)) (lf 139100905971869) (lf 136903762043081)) (node (node (lf 1237015) (lf 2089087) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 15704719384) (lf 4228243499) (lf 4228243499)) (lf 9445602264933327044768) (lf 14967054497)) (node (node (lf 981886983818403986) (lf 3277077) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538930286629) (lf 131955757547606) (lf 33538930286629) (lf 33538930286629)) (lf 40136872591368) (lf 131407277777063)) (node (node (lf 6644097059) (lf 3277151) (lf 6644097059) (lf 6644097059)) (lf 136902151184537) (lf 14966989007) (lf 132507057873125)))) (node (node (node (node (lf 1335443) (lf 9298226494919463764140) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 105015911276715) (lf 16174948559)) (node (node (lf 1695919) (lf 8892402629997261095088) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 106115691405487) (lf 4501428942933745877066)) (node (node (lf 18143619751945) (lf 141304358969585) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446959) (lf 109963242962996) (lf 62126769446959) (lf 62126769446959)) (lf 55530505183301) (lf 15504023779)) (node (node (lf 2214846491) (lf 3260711) (lf 2214846491) (lf 2214846491)) (node (lf 12819308711) (lf 138553901154406) (lf 12819308711) (lf 12819308711)) (lf 1486237360290627659) (lf 136904835915945))) (node (node (node (lf 319495) (lf 132507192090799) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 13422862408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860085) (lf 1605780)) (node (node (lf 1812127763) (lf 141303956054201) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 13422960712) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1581121) (lf 1826911)) (node (node (lf 119309428007061) (lf 3162371) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030833321) (lf 15704997946) (lf 132503030833321) (lf 132503030833321)) (lf 56629748359235) (lf 55531914428452)) (node (node (lf 12819095707) (lf 3277117) (lf 12819095707) (lf 12819095707)) (lf 66524816023605) (lf 5167996997) (lf 9150666052579047833768))) (node (node (node (lf 630801) (lf 9372026984762365821102) (lf 630801) (lf 630801)) (node (lf 15503532199) (lf 16912523388) (lf 15503532199) (lf 15503532199)) (lf 139101174472891) (lf 122060287959238)) (node (node (lf 10182836931262867980292) (lf 68726792364093) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685025453) (lf 16912621692) (lf 12685025453) (lf 12685025453)) (lf 141300197744801) (lf 17114587343)) (node (node (lf 102815008792731) (lf 3260685) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550840499) (lf 119860189937736) (lf 12550840499) (lf 12550840499)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 106113677893785) (lf 3244363) (lf 106113677893785) (lf 106113677893785)) (lf 16711688377) (lf 1062963875027697860) (lf 1941613))) (node (node (node (lf 385041) (lf 141303419363561) (lf 385041) (lf 385041)) (node (lf 252227970163572744) (lf 12886007872) (lf 252227970163572744) (lf 252227970163572744)) (lf 9298023808194401632412) (lf 2040025)) (node (node (lf 10256524826167014998022) (lf 69827176546366) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449600047) (lf 139648178307096) (lf 7449600047) (lf 7449600047)) (lf 5033730115) (lf 17248755921)) (node (node (lf 4093878299) (lf 3277079) (lf 4093878299) (lf 4093878299)) (node (lf 270246767524986900) (lf 125358956118106) (lf 270246767524986900) (lf 270246767524986900)) (lf 128106595147973) (lf 127008828350631)) (node (node (lf 11476967587) (lf 3228003) (lf 11476967587) (lf 11476967587)) (lf 34638710399019) (lf 16040714443) (lf 139104127639781)))) (node (node (node (node (lf 1089541) (lf 62129856897103) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221098) (lf 16174948553)) (node (node (lf 270353) (lf 1007715) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 17046757502) (lf 102816082665643) (lf 102816082665643)) (lf 12953575583) (lf 4501428942383386017818)) (node (node (lf 252215324504653832) (lf 141304358904001) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 62126769446953) (lf 126455917625396) (lf 62126769446953) (lf 62126769446953)) (lf 13490495683) (lf 15772475619)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (node (lf 12819259543) (lf 16913350780) (lf 12819259543) (lf 12819259543)) (lf 129206509478091) (lf 132506789388457))) (node (node (node (lf 1368199) (lf 140203907735759) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 14630821978) (lf 25841275035683) (lf 25841275035683)) (lf 35738221977629) (lf 52232641470487)) (node (node (lf 5570256915) (lf 140754200232120) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 14630920282) (lf 7315234859) (lf 7315234859)) (lf 35738221944865) (lf 69825364451407)) (node (node (lf 7969822190145161576596) (lf 3227907) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630151012419) (lf 128108474425541)) (node (node (lf 14966841503) (lf 3244351) (lf 14966841503) (lf 14966841503)) (lf 35737953443865) (lf 6241787981) (lf 130307900334283))) (node (node (node (lf 368669) (lf 62129856946257) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 1187847) (lf 15503581351) (lf 15503581351)) (lf 139100906021037) (lf 122060220711062)) (node (node (lf 99516339626131) (lf 563017030879117372) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 120409073885339) (lf 3211535) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466531) (lf 131954818023496) (lf 1466531) (lf 1466531)) (lf 8486466157489772093574) (lf 60480052543558)) (node (node (lf 7084274890716363292816) (lf 3293521) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288703145) (lf 7449747535) (lf 68727060930637))) (node (node (node (lf 385055) (lf 141303419363505) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 14362402902) (lf 101716705222823) (lf 101716705222823)) (lf 35738356244527) (lf 16711884953)) (node (node (lf 14429659287) (lf 141304358887615) (lf 14429659287) (lf 14429659287)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 6644359235) (lf 122060287901856)) (node (node (lf 6241394717) (lf 3277083) (lf 6241394717) (lf 6241394717)) (node (lf 103915996995733) (lf 136354072559706) (lf 103915996995733) (lf 103915996995733)) (lf 128107668906181) (lf 8781695141208057757862)) (node (node (lf 12013854883) (lf 3244397) (lf 12013854883) (lf 12013854883)) (lf 2287666513556575436826) (lf 8781650092566125297862) (lf 139104127639725))))) (node (node (node (node (node (lf 286739) (lf 139104396091565) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (lf 4501284809600976371738) (lf 12396716465226540220432)) (node (node (lf 1433745) (lf 141303419347121) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 15435874311) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705583) (lf 1794139)) (node (node (lf 1253401) (lf 140754602934462) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 15704850472) (lf 12819226791) (lf 12819226791)) (lf 13624729795) (lf 1859683)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571348) (lf 131956697071716) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560226109437932765320) (lf 136904835916005))) (node (node (node (lf 1122437) (lf 69826438291503) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 12080021509) (lf 125906229436579) (lf 125906229436579)) (lf 1548349) (lf 6107586627)) (node (node (lf 1450129) (lf 679987) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 12080021521) (lf 102816082649251) (lf 102816082649251)) (lf 12819325087) (lf 14698496154)) (node (node (lf 101715094462613) (lf 141304224686273) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 139650057355316) (lf 97318524526761) (lf 97318524526761)) (lf 13758963909) (lf 8634112179769926238370)) (node (node (lf 6375858207) (lf 3309873) (lf 6375858207) (lf 6375858207)) (node (lf 104465954128022) (lf 138555109113976) (lf 104465954128022) (lf 104465954128022)) (lf 129206509461699) (lf 136905372803241))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485263) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144904496058220550) (lf 1916933) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 68723570810909) (lf 47834259308566)) (node (node (lf 12013723795) (lf 8389615707) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 1916945) (lf 7315234853) (lf 7315234853)) (lf 292766964886405152) (lf 14967070935)) (node (node (lf 50031738724379) (lf 3326211) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 126456722931776) (lf 3959857203) (lf 3959857203)) (lf 118210990497987) (lf 130307766132901)) (node (node (lf 10625473221738958618640) (lf 3195205) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11511308769138242289688) (lf 3984911095072614334532) (lf 131407411765419))) (node (node (node (lf 1417361) (lf 62129789829168) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 11274616839) (lf 26940786663433) (lf 26940786663433)) (lf 139101174472877) (lf 14564384969)) (node (node (lf 12147957909) (lf 140754468831420) (lf 12147957909) (lf 12147957909)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595545776) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3178773) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638579237) (lf 125358687682646) (lf 31339638579237) (lf 31339638579237)) (lf 44535120437257) (lf 128108608643271)) (node (node (lf 6644080675) (lf 3277149) (lf 6644080675) (lf 6644080675)) (lf 136901614280857) (lf 4058707078566841499718) (lf 13429734148748914294828)))) (node (node (node (node (lf 1204359) (lf 9298240007368016167084) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3219847) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648939) (lf 132505178595533)) (node (node (lf 1695879) (lf 132506789224625) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 16107044871) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11732696719620923834398) (lf 51133398278171)) (node (node (lf 18143619768329) (lf 141304359002353) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 139649252048936) (lf 1450033) (lf 1450033)) (lf 1613893) (lf 6913024067)) (node (node (lf 12684861589) (lf 3162407) (lf 12684861589) (lf 12684861589)) (node (lf 12819308723) (lf 15705358438) (lf 12819308723) (lf 12819308723)) (lf 1663051) (lf 132506789404873))) (node (node (node (lf 1105927) (lf 132507192090855) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 12885426181) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311931) (lf 14497120404)) (node (node (lf 1812111379) (lf 2039929) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 12885426193) (lf 837765199746654370) (lf 837765199746654370)) (lf 17114325167) (lf 1567303803656044572)) (node (node (lf 119309428007063) (lf 17249018049) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849705) (lf 119859250413626) (lf 132503030849705) (lf 132503030849705)) (lf 8412634141899923931268) (lf 59930162274341)) (node (node (lf 12819112095) (lf 3178809) (lf 12819112095) (lf 12819112095)) (lf 1515577) (lf 1053955576194228418) (lf 9150666052579048063144))) (node (node (node (lf 7379454313395251101828) (lf 9372026984762366017742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 16643981317) (lf 127004935774371) (lf 127004935774371)) (lf 106115557187765) (lf 122610110881943)) (node (node (lf 29138736029715) (lf 8255135803) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 16643981329) (lf 12684992683) (lf 12684992683)) (lf 141300197744829) (lf 14967038159)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 138551351017536) (lf 3959840787) (lf 3959840787)) (lf 127008023060679) (lf 1062977070778040484)) (node (node (lf 106113677910169) (lf 3211591) (lf 106113677910169) (lf 106113677910169)) (lf 16711622837) (lf 14027432133) (lf 1071986469458493610))) (node (node (node (lf 1679533) (lf 141303419363565) (lf 1679533) (lf 1679533)) (node (lf 216195324652584968) (lf 12482723847) (lf 216195324652584968) (lf 216195324652584968)) (lf 7084401006900703232156) (lf 119311441666201)) (node (node (lf 47830433718291) (lf 69827243663455) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468971) (lf 131951596797976) (lf 7449468971) (lf 7449468971)) (lf 9445602263833815416992) (lf 17248805073)) (node (node (lf 981886983952621714) (lf 3162391) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661720085) (lf 136353804124246) (lf 33538661720085) (lf 33538661720085)) (lf 43985364631560) (lf 128108608413863)) (node (node (lf 3422904355) (lf 3318163) (lf 3422904355) (lf 3422904355)) (lf 136901614182553) (lf 16040730831) (lf 139104396091627)))) (node (node (node (node (lf 1597587) (lf 9298240007367613317292) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 139269) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911276699) (lf 14027432137)) (node (node (lf 927837191354318982) (lf 9445818464107209818288) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342097980676988962) (lf 16912449543) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691405471) (lf 3468402267056396386330)) (node (node (lf 2066179465188917542920) (lf 17249067257) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 35737416605737) (lf 117659824472116) (lf 35737416605737) (lf 35737416605737)) (lf 11953832472922519257092) (lf 15772459235)) (node (node (lf 2214846487) (lf 3309863) (lf 2214846487) (lf 2214846487)) (node (lf 12819308695) (lf 139653412798566) (lf 12819308695) (lf 12819308695)) (lf 1486237360290619458) (lf 128108608430249))) (node (node (node (lf 581639) (lf 140203907735783) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 14362001413) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570860077) (lf 14497120404)) (node (node (lf 3422740499) (lf 136904835801273) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 14362001425) (lf 1417261) (lf 1417261)) (lf 35738356260913) (lf 52232909938767)) (node (node (lf 119309428072601) (lf 3187075) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607917) (lf 131953878499386) (lf 132504104607917) (lf 132504104607917)) (lf 47834058006599) (lf 486444291670442020)) (node (node (lf 14966579355) (lf 3309885) (lf 14966579355) (lf 14966579355)) (lf 31339638497305) (lf 6241755211) (lf 9150666052578913616040))) (node (node (node (lf 237573) (lf 9372026984762097385646) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 17046683653) (lf 11745419427) (lf 11745419427)) (lf 103916399665325) (lf 122060287959190)) (node (node (lf 86321931657363) (lf 68727664902236) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 17046683665) (lf 15906250925) (lf 15906250925)) (lf 106115557171377) (lf 17114587295)) (node (node (lf 120407194837147) (lf 3293453) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170915) (lf 125357748158536) (lf 12148170915) (lf 12148170915)) (lf 127008023109831) (lf 1892455)) (node (node (lf 10805813401) (lf 3342667) (lf 10805813401) (lf 10805813401)) (lf 12416524441) (lf 1695823) (lf 68727060930661))) (node (node (node (lf 647185) (lf 132507192074449) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 13422362631) (lf 97318121824421) (lf 97318121824421)) (lf 9298010295745849426076) (lf 1777817)) (node (node (lf 10256777031044682629126) (lf 69827176415294) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4058562945784431853606) (lf 98967321215016) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 5570601027) (lf 14564335777)) (node (node (lf 6241361947) (lf 3162395) (lf 6241361947) (lf 6241361947)) (node (lf 252230719546621972) (lf 126458467762266) (lf 252230719546621972) (lf 252230719546621972)) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 12013838499) (lf 3309923) (lf 12013838499) (lf 12013838499)) (lf 34638710399003) (lf 14966972615) (lf 130307900350669)))) (node (node (node (node (lf 73733) (lf 62129856897071) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 10200743941) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844221082) (lf 8855378520966094717072)) (node (node (lf 401425) (lf 1007699) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 10200743953) (lf 129204361732267) (lf 129204361732267)) (lf 17114341567) (lf 122610245001371)) (node (node (lf 252219172996694024) (lf 17249067201) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 91880723694654925561987088) (lf 15704948788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 125907571876035) (lf 15504007363)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (node (lf 12013854871) (lf 17047568510) (lf 12013854871) (lf 12013854871)) (lf 120410282221763) (lf 136904835899593))) (node (node (node (lf 1630343) (lf 140203907735727) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 15301640197) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311925) (lf 47834326425623)) (node (node (lf 10134659219) (lf 136904768684216) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 15301640209) (lf 3288703013) (lf 3288703013)) (lf 292768064666533936) (lf 69825364451359)) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 56630687883331) (lf 128108474425509)) (node (node (lf 8191210140627843104918) (lf 3277119) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023593) (lf 7315529805) (lf 130307900334251))) (node (node (node (lf 630813) (lf 62129856946225) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 1105937) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100906021021) (lf 1777879)) (node (node (lf 10537312403) (lf 141304224653501) (lf 10537312403) (lf 10537312403)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197728417) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3244303) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466515) (lf 136352864600136) (lf 1466515) (lf 1466515)) (lf 8486466157489704943750) (lf 60480052543526)) (node (node (lf 1335331) (lf 3342673) (lf 1335331) (lf 1335331)) (lf 106115288703129) (lf 7449731147) (lf 68727060930605))) (node (node (node (lf 647199) (lf 132507191877809) (lf 647199) (lf 647199)) (node (lf 128104984289447) (lf 14630469639) (lf 128104984289447) (lf 128104984289447)) (lf 35738356244511) (lf 16711885001)) (node (node (lf 10671546515) (lf 141304358756543) (lf 10671546515) (lf 10671546515)) (node (lf 16040468655) (lf 117659019165736) (lf 16040468655) (lf 16040468655)) (lf 3615931174303144902723) (lf 140752388292768)) (node (node (lf 4093878293) (lf 3178785) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447589) (lf 138553095848026) (lf 103916265447589) (lf 103916265447589)) (lf 128106595131529) (lf 1044962122311188646)) (node (node (lf 15235080355) (lf 3309933) (lf 15235080355) (lf 15235080355)) (lf 4501284810151336230954) (lf 1712209) (lf 139104396091621))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c451f8717146608b43d1874e99631b544888903108e291a657c023003e0c741354c7581da0514088824718ea31f452b4cad887e0dea64fc353079e0e9a63ec3fb028a31f264dc42f11b531d664d8a191426241c48286d50dae025c18483ad18f60d1463a8a229937008c010891b1222292c5298c9b14560d6c1d3841f084e0dec25f8a27063a0f2c5114c9b804610bc61084bf144e0c7464d43fb993e0fea655c45517e1327e51b819d028a015c0008a111956295c64f80f7095225c4515893b119e25e40a84cab919628ec36386a2993f327c3688a3b120e231c4888a52995314843164ca3901601c2640c79507d622ea1fdcc8108f604440ce80ed00ae008c01080011422328c51780f7190e25c4513893b12f2053c1fd8376994f1ad44794ca5906e2412651c247022203b464e4ca18aaa197264fc6db0d45327623d80230042007c25d84b906f609ac5138c9b94460d4c1e583a6993324bc45c4c978cc622f2641c669190530ae6158a26992b24ac47a881b1495324e33483d906a630a41d38251096632463698656991f1ad447b4c8d89322f0a640c0ed1901322e47b865f19131ad432b4c8786a60f241d34c858cbe320e3688656990331ac51b4c7f944631ee011801f04e131e650b8a1111ee23d42f28c7898ef08b41c24c6b8cbe195c35a86d118d5315619c84ee87f320643bd42478222067407683f9048e31521b8c42907fd091e511823b004600841b88247114231da1b8ca230476015c0018001142211ec1788245132224ec4bc814f07f60fdc1b88a2707470d4c1e583a2848f288c11d8057000600045088c7518f6091c4c8893b18d225e45138347029d31ee63a88a7114a30d463d4c7d91ee1ad435c86a3147531ee1a28057142e00045088c69075a289c1a38a2b029e12a44bc8a57127623d44ae8c79904e020a63bcc6918dd31d66288c69144d31ce3348c2498e31c745234c6f86ee289a636c46700e131561fc8a23047604440ce80ed00ae000450880f712e224ec4bc814f18d23152635c8f714ad31a61a983cb0751319e1f288be98cb197c32b86d10d8e295c4658a3a98c71f5c51f4c61804a008c39a499f933e054262fc5390eb93176384873498b7245c4918a57118a294a62cca2b1192294a62bca13003a31361af835d0035264e5058992988b0f5445d4c2b868e0dda4a1c14f119e05421fcc1110046007c13a8943038206740a280ed1432284c02b8a170006000450882e507f228ac0a7835b12f224ec4ae8991010609242eb8c371476291c4c784250556025c36681be931f286450984a7094a025a1fcc2e5047604440ce80ed1432284c02b8a17000228444c788a1119a0fe44678a5706e20544513897906a624ec1d6895d096212bc04185d7012d263e17289431856041c5098a19003a0984025819d00b6285c0128023003e28444c7808312b624dc4bf89d9189a12ec25e831d07fe292c30388a50ae21cd45198a3f0c3a19cc624498f833a263c62284bb097a0ffc45288a7186931160ce8057142e000461b815112ee24dc4bf81c8931f0b9411d8057000600045088a430492263c4c88937127625fc4bc81510c421adc3218c230a62178c51988f314ae313418e8a4b0f1e20dc3c04995922623824a1cc2b0222067402b8001142203dc4b7897112e625d449b893b127e250c4bc895f132a053c622815098ab289c629c34718a3008c0108376989f0f5445e4c4b8a9e30ba622ca37142e008c00f8a11188a09040418275119e25fc6118a33189a12ec6254c4d80ae285c0e44c4b820e284c50c801d04c2012c0128023097a0c741ff8a4b114a199c30e8735147e31263cd8c478a561632622c023003e000c508824905ca09d2621c787117131063fa88e2987f19e445c4c3d893e295a61ac5410c8617943ae4c338a9e1dfa615c19d05d6016402b8a17000600045088c2b02a230cc51b8c35186e30c60418c3112b930ee5198c398a7615b261bc6210d6e15043214c2d879230b261ac2eb00b2000c508824918622642619c2eb00b2000c0008a110c7203dc4b88c319276266c14b4c2f8cc219621b8c02300420dc2611c025003e308a616c46509dd30ae17580590006267e4be8943133e0a5a614c353079e0ea2613c78d184b24ac45c4c238ada17642b84c21868e10d41b94c1f8e121cca60ec91718371a0c45e4c1981c218c260bc6630cad30563a8874f0ba6200c0384c0f8bf2303a609c84d0bf2025a608c2ad0fa5303e1858096981b17341688070981717343534c098b9a2382603c4110d45301638d88ac980720f4487890298030dcc5ffc2070ea52ff625686e512152fee20f81bd0d452fe60b286a297ef125c20f4bf58952107a5f9c4a912152fc61ad841e97df10544564bed8dc21b7c04b4beb8e3a22b25f4c75f17cf08ec1d64be588be2f225f1c7cd0fa60b742e6807097c312a420e4bdf86b610725eec3070409254603181c712a22f6e507898097b325745ebc06317ab24ec4a84bd3926a00325e8c7230b561f425e7c7230e4a006a5e6c00d00c624d4506894e9797256c50689d897931ff43fd8070978f16a45e2c6df0d412f0e1aa844f083d2f064558bac977f1f5c5dec43f11b12eee2a78654977316942864bb7801a020c49c8a0f12b92ed64ae80829767141428187ca97630f5c0a04baf81fa19625d6c2550efd) (ReplayFast.packedGroup 6 0x28fc52383fb8e2e22b2000ca37000203b4632400181da30ec5278a3700020fec51783bb00460084635cc5306ee28ac1a28cbb09260f441d68a23047631ea1fdc3bb0046008400f837b024212e463540019876293c1fd8a2f01da289c643849f14ae0d4c1e483a908f600041e18a2304aa322e52188f51a1e206c51f8a4b148e24fe116879d0e2e1fb43a7400187f628bc0768a27190e127c52b847b00ae285c010801f0002284447b8121034a03dc0e4896f141a25fa1fdca3701da0fec6428a5687f730ec52783c1144e0d4c51b80ed0042007c0008a110242065c07b8973127e257c63c83fb148531fe2ed8cd887f7322c32f847b0cae0eb436783fa98f30d4c63c847b18eb0eb41d3823b18fd316e1ee886298ab0f7462a4c59865a13924f8c355089e0e124b2c9f11293020c4a489649877316463a8c5b1922289c65983af07660edc61d8a2e9967324451388a118a1324662d8c7c9877288c61d88ba98eb03b464883af196631d265bc435080132ce65b8c9f185233e423d83bd1966288a65bca27076633e2656cc53145532460768cad0cea33946488cdb144e008c00f88bd07b2288c13a8023004212f41bd4cad925e248c5178a53195a289c011801f193e30a423d823b196d325645587cc98b303b451b8c9518b133860b286a8992b19a46418a571196335451d4c939486343c51f4c59946e03b462c8c930cd20ebc45e4c938cd233e450c8a1307660ef45138a23193e30a412886590cae17dc0de809698b328dc3348c589923313c5174c5981da28dc62c86590a62009400f856d19ee28ca644c5010ab5316651b866919f2339c62c81a308f628dc0768a17000228442408483145603dc1ad8973075a24fc4af8083191224ec52186590eea22b262ccc5919cd32061e788be98b328dc0768c8f182d25e622d88e892872004038493b904a23ca1fdca19142609746488096822303b4010801f028a04441fd893b17da28bc4a18c81149d250e0a28bed145e33941d98cff144e327c4a18a570952243462c4943918a338249dc19d07f6250c4bc893b12e2000450880f687f704440768c9307f6293c64a847b19e23392687c0250046317265fc52b0e9932560a28c95145e33941dd8a271432284c643849b093e127452b809711ee1ad435c8a47197e28ea686c8011135334e4028cd29a0b127c6434c958042007c640c3c102410fee0888c9301da0fec23d8c9f144e325451783d5075624bc45d8ce5076e320264ac3b319c90fee649811101da33941d783fb14ae245c67f8a2f093e327c1d58a27076e22ec640cd0514450fee0768111192633941d78c9519fe28bc1fd8a27076e288c45d8c810f561e9c3d08a431466292c51f8d0b8a76342640d8d078e121d721fdc0ed185208ec45d8d0514460674011801f07f609ba682c23b04aa1eac3d08a43146628fc681c53b1a031c243b04c3b804a007c6408c3a99ff0ebc012801f07660ef45138a231852095445d8c3b94861eac61d4c9599f233941d983bd144e288c64a8c2899fb1c2440d875e9977124c65d4cfb84aa1dea5fac35b17e933e64978a2e87f7015c50b8001142223dc47a86c10d720ba41fd4cf78046007c45e88b907b20f543d28a23145e292c677c31d04e9324e088819d01da000450880f712e624fc4af8c9319de28645098a17142233941e183bb0782288c5138a2f18d209541288c871486127c24e8a57012e175c041882711e933d62fc889899e7212c4814cef88f633bc678c3af07760e9c1a98a2699df04446724ced8a9e1de2675c25518d1324e5278057033a000450880f712e224ec4bc814f146e04440768ce5075e324c64b4ce9860e025a649cce5125e0fcc51783b3077a289c5118c9319cf245c52b4c9391da324a672c021003e0482671c66919b533864918a5299bf1e3445c4cdd8a621d7266dc3cf117933662ee88f299af0f8445e4cd58d8e195a669c80700e1334640d88f4999f153c32d4ccd8a4e18b24bbca0d12ed331e3d58c66995723dc2f288f4931f109c472495d86aa107a1fdc08302a22574123ca0f12f104460ce814501da04441fd8247145e263c5f6cbed093e124c52b88cd14552fb650c8a131956294c46388c9118a28ec5158a5706b610946638907075a0c045f64cab9432284c6558a2b119a233c52b8a471476244c482890710922fb24a1c0570002250a665c7d7183d33262cc850c998f0d6c1d384db083d263e51781c100ae285c00081c912fe24dc4bb814f02a2263c24f8a570d72127c52b8c9d88f623da4c7c98f193a294a662c6430bc623ca64eca2f0046321c6108a2698572084479498f945e008c0108929185611941e484e890c70ce42764247848e04440a280ed10c632744c78a53198723244628a2b0952295a4c7ca191426263c52b84af096232c66588096931f23344658a2b1476291c4c78cc18d9232fe2d486a4993b2284011802118de0d4c1d38c7f879631fa431c247022203b464e886284d709ac5114cbd88b6107a65dc35b074d32b60118021195932e641188f4996f32cc65ac271144532ce48b8a57192b095464a8a4298fb0f3c63ac6751179218e63a8247022228645098023004231f452b84a9095e12c451580971962294c217837b11b212fc51387d5061e218c525891b107a32be30a889690c71f54012801f195e218c3eb8a471446)) (q (ReplayFast.packedGroup 6 0x113c63b4e55847603b41d54e53884a10740c48be292871f54436480f9006250a406c80d00de203a728c7330e721c2c28b4e4f84aa0e92726c25b0759392e036806b102139264728e478d461a8416e8189181201c2722c1b9037a305a721c53b0c91390636188f69a9b1c846a64e3f8ab217ac2fc88949c7b129c6074e3b91420dca71cc5d90c8538de26d84cf074938d6036806f08dd38ce0de84b29c63127407d83a69c5f2cd42178b489c5b1fbc5834e2b84421d3a674c03d19d138a62548dfe9c4f20fc25589049c4b1e9c1ec88ba9c470cbc41f88989c4320fc70fc4af12093876014802d0c65386e33186309c3312c437289069c2f06e432e4e158e122e3a709c1890d4d256e506895a9c23140c2d74e0f8052063c6694e0d805200b431a4a03941a280a705c34706e5382625483ac9c0f23345564e058faa380e18e886c9b5302a405185310a7636a2700c7091b4937fe1ad83ac9b9f19e46e7441b883622b26fec6410add37ee48c88bc9bf30c742624df7918a34825ddc66117752f3e0438067143a29845e74df38152029c3ea8df29beb03841c34df3959220bc44b4df192160e6c3bd4def8f9210926f6cac51bd71c745644bcf84062f3c1584de9810a01946f04da78fea369a6f3cc4d115937961e884ee989b28745308c4c9bc70214032835b1bc30d7c0b34ddf918a235a6eec8411205376e1ad88ac9a6b28745308d351159376610983769baf02a40518a610112162c2c6851d0abd35c640c8d709bab206447a4dd388f60e926e8c7870ef5373e3cf8c4697e311ec2408bf09b9b18846924c478152028c6234dcb924622e26e4c56704e9371e3cd8cbe9b8b197c55c4dc38e2a08b43c587509b83120447a4dbf8a76341a6dec7f51591257e4af80829b771f5446b4db98a76191a6dbc7850e9930b61e083bb156230b45544db581062584502897501e936ce3ce8aa49b6313ec2c94daf86a622b26d6c841159135461e18d51154936ae4898ce69b53161455a4da78b562f4420d86a89b4b1f5c3984da381da19226d0c89f0c89367e1ea84ec9b2723246c94d9d86aa0fea6cdc3551159326e4648c9a9b3312a44824d978fae235a6cac0e70285364e21a88da9b230f6c0a04d8f86ba22b2608c7251821363623d89049ab314c46ac4d8b819a360a6c4c47b10ce20644824d8781fa19940a04d8581fa32ca6c1c50f0c6536061098c1e9aff084c39a47c58f8a109261ec67118792fc65f88aac9afb20644794d7b8faa1cc2336c54f0f2619b42c54d79903623ca6bbc21306e535d607e83d3028135ce3e58ac89ae3206c5628ac91adf1c743e54c2d814e02946164d6d8e2e2b226b5c3531ad31c544564d6782822a826b2c21306f5358e1098c5c9ac30c741394d5f828203b43224d5d863a219a6adc6cb0e01356640c875c9aaf0f6468d4d5587b20ea26a9c42711d1354605380a3075e346a6a7c25b0f05353612d877e9a97243c4704d498e4e22b26a3c3cf06a60e126a2c53b0ec1350e1e484ee9a8320643af4d3f8a2a1cc269ec623126d34ee49288e09a73143c31a4d378faa23a269ac35706b2006a699c1c501a2046a698c00d132224e6507893897b32f640414d2f81a20dd2696c28d103234ae11d875e9a530ed41a3842906e5253e4a7806297a71ad43804937926e2f4a693c47b084e13aa692c53b0c85348e24f84ec9a4310fc46d49d1810620a44b189ef140d11ce50689d088e311cc035847099ff249c67f4d1f900a2382686c61b1a1934761e88d1b84aa0a42636c46918d934662e885cf0e99345e41d82590ef534561e883a49a27344c40488e09a27328c4704cf983b21bfa63dc55718f5202e4708809101633e2688c7150ea133fe4708807100a33e6038846911c933de1db8cf180860482673c49f120d33961f481db028133663408702998711941c34cb58a9a1de2659c6650cb132c636786fa992309341d44c8b86a60e2263dc8390ef131e6280862c98df1bcc0a04c6b8a5618da632c3db117930f61f388bc98771c743bc4bed84760ea25edc671117d1cde1ed8c1a800303b450c801d1876293c00083c307760f045118a27145e341452b873717da233446288cb1456294c51d8a4708b605744dfcbc911d11cde6438c3d18d2321c12a847b191500060768023004200044508c6f0e6e295c50c8a1318ca330c25884af1962294a39bc8a1113a008c01088cd118a28ac5298a4718de0094011845b11d21f543fa8737147d18f6041848b12c228144df426b8bfe1c02088c22d0f3a1d3a000c00101e203b40888a2f04d6295c24f8c87144e008c010801f06ee0d141d383ad07a208ec65a44b997b6278a135ca2f0046008400f812104d631ac513426b945e015c50b8023003e28441a98c87079211ec1d488f711ea08ec36081c912fe24dc4ad8c790106290c174825504d5044608880ed0972295c0118021003e04840e0863d18ca289c1bd8427087e294c63ac91111c918f650c8a13096212a42578a2b012e1b5431e890318e317bc3804c618a761d7231ec47b1222246c47e8a53149610bc46c87d708061f5451f8295148e1c5c3e644b98046008400f81210c7a0ddc1bd8345084e12e421f88f514a623944928a4b1036290c63888ac8c7b0004513835301da3184632847b11ee18f44548707115931961a98c7498c3289c1a988a518c2) (ReplayFast.packedGroup 6 0x2af4009800f002227a279bc70916ee3cd64208b789e67210458f4f318d0a3192797c34711513cb61f688bc9e433c840a74f2b919a233c5c04f2991c223942348bc89e4f0d7412f4f258faa2382791c70911513c861238bb49e3f3c7c1df83b515ed3c7e57d83b9162529d62148a749e3b23344658b2e9e370a7c3e74f198dc61b940094f178bda17dc2c54f15855a394a789c0e908c60e1a788c3c3008609d2787c80f00e23c3629687529e170c1418482049e1309643c14f07855a3a6c3e64f059d361f2a781c0950be63c063e98a61055d3bfe3c787789dfb232459a4efb8bee17cc2864ef9807e00ec32c4ef78bee157a77ac8c716f13bce0db81669db73b6c5cc4ef18e4a3bbe1ab88ac9ddb23244628b3c9dd71c8c4564ee983760412773c5270b093b9628e85849dc71c7c3bc4ee186ae22b40fc83849dbf0e1c1c6835704653b76051804e9db71f5c5c24ed9803208042d687d29daf1c8c392801a9dab00b42928d129da70d644564ed182020e9a767c8c711922cba766c33d05ae3b1616587cc9cf7140c2908a98950b00541ac8a849aef23246c988d70fae2c6a689c03b007a0eaa54ec03f007a1e0a54cc7cb14c2205a54aca1303f60e92548c7cd151b1d4c52fc1f514bd2a261098c20950b0384540c389070e0b641194a7d8b56168c297862c94f319e43c988be94eb0d1c1d88d7694db16ac2864a698cf229963cf88be94c31f2c16887d294bf0b341184a3597661c5c29685ad0f9528b61088c1e945324a4689401b949a006a510ca3914d928765188a68942b29545324a1394a22982507ca5914bd28365248a12941728d45074a05945228324fdca21141527de5228a0493eb29044fd49f3944a27da4f7ca2d13e927a651e89f2938728744f74039943627a2013c027007100be50a802e803b00744e14a71805639ea04bc2f91d89013e013804e8097009c025404d804e0132023c09b008d011604d8044808f00c4023404580620112009c013012d00460088096801f003c04b401b9522006a536ca7d003529a653a801a94cb2a6400d4a61952a006a52fca9d0035284e546801a941f29e400d4a0d94da006a505ca6500352816544801a93f72a1400d49f794d2006a4faca71003527ce540801a93df298400d49e994be006a046c08d0035022e045801a807f00fc00d403d807a006a01cc039003500be017801a9387284c00d408f811e006a01dc03b0035018e4e18062801b270c006498593862612041c9ef010525164f7894493c727bc4f449dd93de27724aaca0512a9251e5028946928328144a049a9941626a249eca0b1279262e505898a92e7282c4b9496b941625aa4a6ca0b12991c4e507871293a7283c4fd49b9941e278a4d6ca0f13a5266e507899a9313283c4c44969941e25a24b0ca0d12c126ae50689b8933328344cc496f941a25ba389c9f30e2526a64fa871292c727dc389435193560d424b0c9a906a125664d683508107258c041495592c2020a031c95900c5254e4a98062928f2554031400d928e00324a2c945001925064a0800c927b24f40064e3f807e38fa49ac023126934ce1d98d329c7b00fc71e4e4d86ba3932718c3d31c6132f61aa8cbc9a2f1c8468b4cf9925233e2609c03f18250c8e04f83228643027c1904325813e0c920e4c09d0391071e04e81c681a7008406940d58042035218fc09f063d086e011821a842f008c10b42198046086207bc03301ed03d601980f4848b00d41224249806a09222a1c0370a85145e01285168a37009428d4519804a1462302c0a10c09011e00f8046808b007c02246078142181a304c0a10c113b2e4628bbc9d93231447a4e7b859a39ea1f0c3e113e13b160538ec4991300fc644455f807e157a2acc03f0ab1157601f855c8ab700fc2ad404f8072013a30fc0a90c3d03ae01480ea867b029c19e433b814e0cea1a0c0a706810d0e053834283bb02940ee404b8072012a026c0390099303e01f8c0e820b00ec082433f814e0cfa11cc02b0471097e01e825e8a5f00b42974237805608da119c02b046508d60158234846300ac1184e118b963842763c7a1117d24d6384870f0e22003410c8935141a261a762c2cb067d3b0e1ad8e4e9d8301bc23c4ebf8092050275ec5a90d413aee2d487d09d73155c3c14eb783b213ba75ac7ef11c53ace2fd85ed11313ac644985ef11353abe2d4871d10861f2a756c0490b153aae35a86fc9d5301240a14ea7847614c43bf4ea58f761d3a751c18509d13a8629487549d3f06dc20f4e9d8c361c0274dc7f10fe601c274ccbc911c53a5e152841c9d2b060446d495b92b6020a749c59d0f953a4616882b09cb714ec72d4e8f8da2241a746c56f0ae213cc28d4e8b888e236a744c0d1088e0dd2743c18106e9255e03189ef12ad3a1635c8e838c42190a740c7d50ea539fe0ec84ea9cfb231446c4939927200324e5c9ef13952f5618f806317aa269264acc950839272650589c8938f283c4e34e67840e399a73dc1f5046d39e60fe81fb083939de29887789ceb21044854e739032242a738c6f309c939be30b86fc97972f2c0414e6d855a1072735c20706e539a636d890a9ccf08ec1444e5b9cb61d72732c7a11175398e21388d89cc31f5c4334e5f8f5622fa72ec5a70a19396e45186469cb30ce43d48e579262187444c4da19b4223ca63bc3d106b6))) (q (q (ReplayFast.packedGroup 6 0xdd45c580cd0f1204f43bd877901f2096c2a48a1499db0ee45298ad3152e0d1c83e90c517161e243bd8779047614c48638ced16e1431e1dc83470c8619244519055041207c41fa8372a18b084c3ec83770e66033c7f250c38eba228c321505386ba414a860c437217f1f7c46c50bd85d20bcc13950bb858e236285cc27304e20afc19150b7890e12244e850b5941220a2859c711047e1d7a837c71d0fea1e2483787cca16318b4857c503215b172c29750ab938e2f5c1088e50a1531a8c853d0510c69409e3c49026a14b3f6c456508f8a66423a851c52b213d42860668634a13f1984316448f81062704247509d8e2a1ed284dd07d176934e63848b969a6f34e469b50998cca18c284bc347212b1a2c2004a658d0a29927f9c957134210d41a38ff29dab1c5c318862d115a036c1ae8ed4a12732ac47a820903420bbc61850918b961a9a801c31f10d93fce6108ff32005423e3118642a11b0c643ef8866a11700840118378a113027c4354fc9852a206441182971342255c5638fc91585421e4ab8213210b27fc3f350838f0e22fa6c8c0fd0ce23642840c3db117d41fe1af835d143941f61db8d2f1eea2f5a83dc4811ec710a47b150798a62143283bcc5d171541d62f885aea0b7416c35050738fda1d32838c939206d41be52f874ea0db0d7c456506b86ba41a639288aca0cf010c67b811f019e03da832c35d180934de1dc8fad1f52109c69b50638d3216dc34e50618b261a7282fc50f0a624176021856ca0b706dc3535059808640d282bc25d0f05415607789390c4622a427e8642a0a7095c1d24c3b970630ec5c25051830e030407549bf9c1a18b431886a30d4203340c380c102ce140c2e583750126021421389bf0b5d413e10480d306ed412e1a3904aa007400c2024ced8f1233b2824d037209216f45eb504d8fea23a2825c4331d0d4126478903710ca411e2e28bd6a08b14c4821c56f156541061048376a07f1fd43a9503d852e07a41384d2f868e10cc697503b852a1f3281cc43711b20af41ff4f5590463d5281bc489090e2ed281acc7f0bc615ba819c7e3145940c606f8190a05f0ffc201834f02a140b633d8ffaa0572aa4007801300222812814c4010d1623da813c715197d40960ce80b502a1408e1738272a043068c0cc811e9fe7067c7f9501f85da0a5a80ec24702a1406e1a384351b2623642e28f75202a05dc2005019868e10d46c988d90b8a3dd480bce89202b1abc4a389e6a027171435789eb1f36018a808c01113e5403e0088a129e7b3cf4069500d83c60aec14b4cb38cca32ca805c6490c8602e407a5009815a189432250078e2e1d4a802c0cd0c6132ce07e83a719660eac1ae835f0c5a140401e500384120a5a00fc021003e000408e50018a561d527ffc09b01420dd406686350a1e14ac7fec57115653fee295862c9ff3382c7ba8ff784122f327fac5250c593fce1a38f7506ea251c057897d02a123063d288c0998b1b046624ff18bc6190a7f7c6c112753fb614b84049f4b23844728fa51c8d3fae38e87829fd32c8440d8b1c9fcf1e3c6764fe58e1a1c2c49c4fe38e1a09227f0c30f09d93f7e38b874e9fbb07ec1574fdb86ba0d7c507466f81fa19ba7eccfd704b6197436c8fb88cdf19bc2a786589faf096c2ab8fb89fab00c401a82709fa7026c04f82749fa305143514fcf85d20bcc1364fcd89f222a27e5c14508013f2638e87cc9f8f206c5a34fc58f3e22e27e1ca410fea29227e0c6851e753efe5188bc916913ef63928fbb85461f327dcc013001e00f27dbc04304e53ed63bd8f7f8ea21d340f98f7e9f571c543f68faa9f671c5c3fc87529f63010c2b84faf8e2a3eae3c2874e9e873d0c472842711c238341f988f709023eac7d68f531b7a202a7d6c2131c153eae47288e105ba1f547068ab108de391c0c4818f0d4e18d42f9850f1c221fd45a28fa984261ce27d2c46918da30242e986a71f4a18d27a1ce0d154a391c35a8f429c932e8c40d8b949c8f239472388e09c27239447082dd1c1a392470987f5101201c40c4818f0d4e18d47d3c5f31c21384e47288e105ba38347248e13031e01c460486a71f4b03047794e1385ba383431886350cf2174c29780710a06384a7d1c2d904613e8640c8ca69f3f20bc3bc4f9d8fea2e7a7cdc3b91eeb0d1c7ba4f2d8ce23cb27cccb450f0e2d1a7cbc0fd027931963388c649f2b18a449e4f93890223da7c8c2130e12360449d8735176a170c5eb4f8f8fd2018c5004f8d8cc622e27c5cac3150e2f626c5c7351b160dda7c4c6651f0f03f432b4f858c4e22a27c1c241047e2eda7c0c7510e9a3dfe16d82309efb0c7425f4f699ed218c27bdc62d11d614b46364f7987a63dde07e83a69eeb10c47b9c20f06e53dc613a827303c209227b7c7f511c13db6314862702962eda7b5c31d10d53da631680cd0e8a0dd421388ea9ecf143c1038d109ecb2e8c6bc8b949ec70c741d884be9ec317e42ac4f5f97322d2c5668a4d1e513d765228ac5168e3ca45c74f5b81ca18da7acc62111513d5e38a874c9ea729045608f529eab0c4c4354f539e522e127a8c489090e2f627a7c8ab074d3d365288ad11e973ca45cd4f499e522de27a3c8bd07aa0f6c5704f45829a2f327a1c8f709022bec7a0cf29160d3cfe33e8f2c9e7b25ac4a94a5994b22b645cf8f2916a13cee3c988b89e73) (ReplayFast.packedGroup 6 0x206c52281ed005a28e405280a915722b14380864d21c128e6016865f14723ca2016ca4d1c3a3ca2015cc410e2e1fd4015802d0ea507b646683b911e6208447b848709120d1c62884b516b62dac5458ac7147a2ed44ad895f15da25fc4b981ec948b23341dc88f31042206c40c88f7090e122425a8e5d148a424a72ec3b9068e31441f9809914ba2ad45648ac5176a256c4af90e112fe25cc29881ed2015291646688f310361ca4405802b005a29245228fc30e3a1d4a526c0a501521c12514cba1174628a472e8b6d149a2e1c32f83b91e970d1c6bac21319db40141bb4a2997420ee45ae8acb151e12d476e88cd11ee23cc244848714522db451e8aef1a5e41644ad895f12fe25cc0e49066947b076c6ba4a29919a23cc40c8b5d07e63f8c32185310a762e448708b988cb728c451490c50cb6263e5d190dd169d196e862865b218a233486b90dd11e6206440d8b49168e41bc4c78b44945328c46768f5d145229445688f4b174d28a635a88cd207a28f41dc898f1ea61ad433990a319f228e455c8a28947b1ad435c8a3c9fc300dc0198646947b0ee41a383f314792af62dd8f50947b19cc86786fb147a2af430b8c6d11c93d7635a8ba31cba3d745b64f5f84ea09c41728322949b29345668c4117313d76851909f17762e1c2878d63172139765268acd07e61ae472e4ced8ac228c44668f5f1eba2a5c5698ba7077223dc479847b0912121c40c881b10422e744af8bb5172a25344c9871d19da2bcc02381db07a63f847b84f5d919a426c7ae8af103b62b4452888f711e611ec40c881b17360f4c2748b930e3a13b42348be305f23b32863c60500c6277a7aec8cd07723d72620cc4108d228a284dc3b7119a3d764798819103612d47ae8fb521273d4c4c7c98f1f593ed629587150f123ed27afcba3096a3d7a7f1ca4d159a188472ecfa516f528c67f190d3126626fe8628a312126397435a909b21be2b844df90c6a1371ad42408ae12136431e7c48b40a137120457089bf868e1ad41f986b9168619dc4df4e5da126431472e4c31834230c272ec8cd068e3dd46288d2f1cba32ac47a90df10462abc5398b3f218e426c5a04e5d919a12045578a73167e010c8668e5ca1274314466834717422a3c5658b4b090210a47ba90931a5128c686288cd07e6435c86e8b4d14622ac45578a7321b62b8447b88f308f612242438819103620845a48b4712aa25d4870853120162d0433580fd0aaa41fc1d6825d0cae1b4c7eb50e18e3a1e0c3bc825d04b61edc3fa87cd055e0b3c82650dd8902437a86dc8cd1f2628bc5578a73167e23dc4798489090e208481b895512ea260c0f650d7919a3e4c5a550d39dba12d44948ba7174629565b08a5521a62bcc0ed90d716e235d63358d74a1af2bcc0ed86b50d722dfc5ce90d58cee1a8437e85a90b46187a869c3b91eea294c5698a97119a010c69790c716e2433472e88f51046426a868c9830391426e02186b50cbe195432b853101da15bc08f86030336426a866cc7f0bc215ba863cd2f00863dd446686c30d82397447a882312aa2ed44c1907d0392180c6fecdfd023d39764788f510c0621946c3c5c31f6129565b08ba3174e294c5698a97096a3b7446688f711e612242438819103620844aa8bb512ea260c0f68af303b60f4c52a8d8716e129565798b9515a6121c54b848912aa25d45ce871d1dba402c29887830ef2097412d87b715aa295433b81430282036c07d8a151f72149472e41ed87720d1c0218d2f20fa0724301811f20ce15bc82a863f041222a40f682709fc73f8c86389330cb643161dc83b11699196e86690c521a21ad446690d311ea206c86f8ae1168e2d04340865aa1a7431486888cd11ea1ae486686b5068e0fcc40c881b219e435486d50d18d6a12045a68ae107721a048688f871681431686690d32189424e200909307fd43161db86b5119a0d1c6288cab11ea206440d882321ae1afc35c90dd21be2abc5398b45176a431483e50df88523df286ed0a316d641bc5b450d7876e0d1c1f990d7219e436e5a190d994ea2dd286bc3b7068e0fcc86790d596f241bc5bb50d3876e1ad424090d11682199c5dd8655168e3fec2988d091689434624086b5068e0fcc35c8b43219f19cc4df50cd97420ee45a584291f5a2e1c1a3837521930334635c67318d5431e35a88cd12522e9c5d1903da19232ac47a881b10462e548638af30d0240f45b8865b8a9e03f432d503d95e61a047cd83b915a62a5c35a8561119a0d1c36186b912be2ed45bf894d1336011c7fd86a317160514109903d080d431e35a90c70772294c5698a97068e1b0c5da90cd20f943268648af307a61a040ed88f108f60ee435a8ffb0dfa2e2c2ff8fad10d6109c18784e4a1933e6c1dc8a5315a62a5c1a38d2f21922e5486786c10bc22dc468486671ff62e2a864c3b91a5e3e6c5298ad3152e0d1c86490cfa06e3d44866d0c51716432e3398ffaa1931ad436090c797762dc27f1c8cd11ee120424384890ac223341a388f31032431c5a78b4d1e3e2d2c5178aaf14e6206c4108b49168e40dc4af906f129a264c5a28f9b04263eb42198f51218a1f6402387331fc609c2863c8cd11e62064243848908f615841a38929152e2b4c5d38ba30772206c4108b9d172a40dc4af871d129a264c6768af3008e076c34083d31ee20c3c27284271f5a)) (q (ReplayFast.packedGroup 6 0x27f428c90088e270d1c1bb8213041210cc76a87131e8d41261a38377042610c4219862d0a1e3d1c05c811b039226044dc89d320fa402635890089e8f0d1c1bb8213086210cc7a386b11daa274c83e90098fca171a76ac97113023b527a3c9e113d625bc4c28ed581ee072408d4ced919a23cc218843307721204243848910b60d1c6769037129225540418a091306269c0e483231daa40241b78f471051406e49288e49e8f09b43ac8f830c4622a276ac3770236082482a4ced91e6216c2ee85df0bc64164324864301de188c1dc8ed519da0824109893d126e27f44a989c50fca14642e34ed58d62278449b820919d900a60148c5316123b547a34ff3a01a0ffa7e4c8cd11ed3d1e5118aa3119a406c47b4ed589022bec5148b0916163b547a38a6714462a8c46683470cbe19dc57f8adb0d820eec6c990c11d1241227a3c6b509022bec5848435119a3d1c1dd8adb1f0e2bfc35c8b0103b6236458487d716062c1c7fd90d49e8f299c5118aa31fe53b565858b091daa19dc7a383bb15b53efe0f382189dab2c2c5848f4707762b6c1d78435119a23643eb8b03160e11ec76a4f4794ce288c5518435119a364c46c90c111e61f74410904b1ea1314e0148fbf20f63f247a3867518a60ec41db909521ca406a84aca2f21be287a80dc435119a0d1c6c988d92182425420087dd02ee4052629cc5320362a2455f90d31586310c49790dd155d434e40d8a489e8f19d47e4907b1e8e434a872caaf21be2a7a7a3c435119a3d1c871c7d711b13d1e24083b7075e3d1c35a90e3125e419a871c48108f62d1476a8b48a1a741ec8698fc8a1b7180c2e350d38902438c86990db1fe710d44668d9311b243047f94f4795c224bc7a350979c36305c05f8f8901d53f2683d8fc9212e0ec41db8b4b15de437e4978736a12f2b2c525901b886a23346c9909720353f2633a8fc8a0f719d4466907b11ed433e3eb886ca0f7433c466843511b21f5c86f907b119a35e41db83af1e8e22fc4978f98a1bf41ec86f90e394622aba86fc8cd086a23643ee8d93218241ec86d90d3209630ac7a850db946228ba869ca3114e5433e46688f71f9312045188b4a9f7f00a47df90cf21b63f2487190d321bd438e35c865f16dd437e4668acf149e19dc80c8af0a1b7433c7e486b521be0edc57890db0d723e1c5b750dba19e3f2435a8b7d218a10d446688d90fae2e2486d8b9aa1bf437c8719095886a23341a390951b25438e8678fc9159e293c466901aa1bf433c7e490dea1c31f5c43250df959e2a4c5278435119a364c46c90c10fae2e6c86f8b8909022d3435a90daa1bf2df435e8fe2a1b718c43518ffb20a2076c86a50d78c0621927f9d04b0fba3fb64a38f5113ce1af43574fc9886a23341a383b91b262364860908b06e633e482587d50fba08247f683ff11ea206c7e44feda0960d1c21a908b119a23c4524894f1fe626643458fec9f87364c466843511b217141dc904b1ea21af48094fbf805223347e190cf1f7e23da869c3b720df19dc5784fbf9f7e23346158acf1526233481b8acf149e10d433b906e9f7f10d4466834707723eb447b88f31f7e3ffc55f50cf886a23345d08a4b15960ee485bcfad1f36364c46c904b21371714849c957210941be578907d0fba23627dfc82110363dd41a38c51090e10d44668d9311b2412c3ee885f12a63d444c98fbe9f8700a44668fc311ed1c4e27c87129f8711ec7a08435068e3f0a7f1c6ab0d5a3d427e1c3b9076e2bc41d78631019a0de41098b891daa2e6a7dfc0311ee13e5e0ed83d31f2d3d761dc8f41886a29561a38fe2944b1884466864311e614ec29b90b680530fcc0148a55161a2a9451289231f861ad47ae86690cfe2bfc35c8b011e8241ba7aec6b512460fcc7ae8fbea1130c5425f506783b61bfa7e1c8cd1eba3e4c57d4f69924618dc38286ff0bda173c45c857b0c3d3d764918a25154a3d0252ac02914aa28a47ae86b507e6248c7b490670cd219fc8378fc320f62d02837c8e111ca38d416e846f0312063435287010bd2187a833c9230d6a0fcc7df503d876e3d1a7f1d00506e93f0e35c907b16853da633a8b4b124622e41d8834714ea3da45c34fbf8dfe2384472818d1ef70b742374ca38aea1404297496592ca1b1252ac02914aa328c7aecba320f62d3a651c6751945397628385f10ab1328e86b907b119a0fcc49188f310362d1c79d8a4d11ca238471a8fbf031a30c637f87050bda187a52aca29005128c64978c4e945324bc4dfc675189d263e3348b6a8cb724bc33f8c4e805b23cc40d8b8e805323341a38029161a2a8c5338b0b161200b457d8481085223dc67c88f51956206440d8b07160a1c7432d8b030fea1f3414a83fe8cb710a41a38d2907fe10041068215186100b60148b0d160e24a45128aa51e5100ae36986cf1f7100a632d8029218a26fc4c740298cb63b7451884b5145200a452a8ba6805300b47a680290056328a69bc031006a2a0c109827099470ee48494a4981424222015c6b5148a00ac5b58a49194533e646684871971328e32f8f7b19f231064048ca28053310472e80291a6e290272ec6b50d7229141f98e5c9ea73f4c1098abe9e93076c1e984e89cbb3e947a44c418d6a202c522c0a501521c02405c02b1492202a51cc18b0e0900b60168f4c83db14c4321402d9dba23341f988f31032) (ReplayFast.packedGroup 6 0x43de18e90f59036219a458c70111621bf2879c7090e6143c61cd8782a1df1d840788f82a1db1f5c00d50eb8be61a9a874c1dd0dda06bc48350e78cbe18c2872c7f90fee01c286fc0e7070d437629f8541176d4356235846d00e143362e988e0a18f384c47290b791c2117422f85d300e141ee16c907aa1570574353509583ae1c12845c61d0b1541f6280855ea0f7062423c507185a2108a837c41f059e1092831c1ab0df941564ae842306063a42827c22d0e9d41263838a1b0e61406630290ab13b5404e22181c5098d402646c88d7088611042de90c69fff1ccc7b4c8a506e529f6318905114fa1a9a26cc8e111ca0b747b480710ba21bec38284d91ffb06c40ee4f69831a063c7b44fed845a1fe43fb83850712063c0384f9f8e3a3e7a7e1c4450fc623627dac70d069222a22b1c7091036158c3ae4f97879e0e922b1c8c5103623cc2f08563006e23d47cb81a70e121f5c524886512b6276439885e10b7618127d6c65f0c59158e40d87090fae21942b187309f2f0bc467e4f91886a0dd27aec6e31096242a7a5c91f1d1d3d2638f872114193d1e0d38bb49e83188c29986469e0309541ec828e9b6f033c1a5837499db1e8c024858893bb1d1c3a485d4937f22ac78047e58a4e427a027c7e5086a00a402789bf1e82216c6db49bf937e27748374a258022004c01d49dd8cbe27724e5c5330a6e41c24dfc85b137e19dc3398d93119a10d446c85c50772412c1a3908b1f36298c54f8ae30cbe3fb48098a2515c926fe33989ca809f00a41f987e511a233b42388931149a11ec4df8f47009e2bc27a3cf5d0fc93d0e0ed81429c3b1af449d4ced8fca10d4014885b1c3a33b46db8f418cee2bc45748f2587723eb26dbc435119a0d1c1db86730cbe2a248458f7517122a0c55f8b5716ce3f0c512901899db12046768b4d0cee19cc4e58ae099db10d423d885b119a24c47928ced1b6e19dc339865f1f36298c50f8a9f15c62b947e18d9311b2412c51290129e4b19cc32f89cb13bb27745b74ed5905e1dea4eec3b71a5e364c21a8c21040e233446c8f75159e2a4c52788cd0faa17147d78f511fde2e4a4e5c3b70e5210d442d88cd068e3e6c6c988d9211634bc61087d50b8a081c7d78ed50086272c47990cd068e10d41ba80cd1b26233446c85c521163e6c31a8fff0a1e3d4401b856c9397010c82c87e713fe272c4ee86071d193b564668ab314ee2d647a88fed127538763f28435090200a442d88cd1c3a43145578b4d145e42da70ec02912621f9423d89bf19da3d026dbcf4915e133b61d783b909d2076c5784cb18c2a32c266fc659157b17dc64449bf876e3d043f2c481005207c449587e5137e2d3a3f2c675090224ac70e8cdf0fca2d1c45c8799168a3c946c04a1b8a1e18b23f2c92b149a33fa1fbc92b189d07c6014885b03e21f941fb8ba71f360ee433b8abd15e50fde24083f7143531262968db694ab15b453b4a418142026c7fe43f7884e0ee41a38373041231447d68925090223341f98519168a2a0c5208abf1582197c33b8fa516ce2ba45ba8a5507ee23ca3f2c48108f6216c80d8ba70fca0ee47cd8abd9a5e294c5698a970902121c24486730cbe2d845b88043157a14ec29b895f0106264c4d383231ee12af6466856f0ada31fc55e4a5596ea197c528c6b916cd286e5a689251e99013e0ed83d309da0b5423b818f0e0a050c30e804e93fb186c382460983b60f4c0a145198ffe34ea0f8c481005207c45288ad1174e33fc5a643f5817e03aa0f8c02903e218241dc8481090e122423d88cd086610c47a5842707ea0ee442d901b15a62b545c587e5020e012c28c8b61008643344aa80831306269c0e4832302420dbc78841f1890200a40f88a1b01322b4c67f8aae83e300a40f8860892c7039431847e5969e2bcc4988f488c130ee452a45b7866e225a28cc61d18910fde46686210c8a190c82a85e3206d07c61a3842707ea07c41dc8c5087eb406c54b41f18902109c0f888cd11e60fdc218843307720d1c1fa8519206e3d444b490630c52189c06990411271146640c83b9104a177c34e86211aea1f9428c43f583e216dc30484870912252450488cd11e610c421984270772216c4148f9107e918262188487091210cc466842712aa25d44a48a0911e6216c414901b1f22182429d900a8b6f233447984270772120424483470bc616dc1fa821306ee033480d8b4f16e23e5c57943f589020fd43f2c56120363b745a7871396e228f457945b788660ee41a3900b0c8625c44ba86250c4625a482789408a33406c4b143f5919a1f920f8c8cd11e60fd41fb84310866121c244885b068e14642db8713206e3d444a48a0920c6228c3148627127208240f88f8310511c4e46688f307ee120424485df0d3a18a4313900508660ee41a38377041224e476a45b7919a1884321869d0d32178c2db8f508a332334479843108661204243848919da1c4c81b8f51129225544e389ad1372274c4ef897513061ac40e4900508620ee4244885b068e14623f2c609124a23ac7a187ff16e918265c58ffb16c114661bb821319ee046c30480f7001214643f285970b8d1c4e802871293c70924191826c8e27216c3894963972a2e2c7da8b608e27177c2ee88250772120424488cd068e416482488a9068e0ddc1098209086210cc389800912c626a44e589e312ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8469f51f1886a111424589ab129d47be2518906a3d721348efc4a11209477647a8cab22e20ba45da513b8f22205a891c61d12621c1288dc02500461ce2875ca1f153e255a872c72b1ed1435687586a293f72a840088013001e27ea863c18f01d5138e48884e2a16f0c6c5ec4fed9dd6270a706ce0d218d3f6670690b69faf383486a402b9c1a00aa512ce0d144931067068c409f7338348724e999c1a3a627d2ce0d1fd9136670684d89c8f38347234cb39c1a32ca794ce0d1fad3c567068fb89e1f38347ec4f079c1a3e92782ce0d1e1d3be67068f069d37383478a408d9c1a0232729ce0d1e09022e706808a8077383401d4d139c1a344a047ce0d011d00f6706803c9ab7383477c403f9c1a00fa54ece0d1539203e706880e99ff38347294cd39c1a3a6a636ce0d19a530567068c6c981b383467f4be59c1a30325f1ce0d182901c67068070979338345f148879c1a2f222c3ce0d17c9138e05480a51ab50df6706803f004e270c88d87d523be27d48f8912306fa138c00d913b0c6a161c707888511c9138e70691df13ea00fc89191f106fa19e4509911b0faa009c794913b23de161a1bece0d06fa239488d91df23ee18d401e803f1156448c3bf89f713ea1f540468027183e081c8ee806b01d228146c089f3051a0a3c44384e3067d4776706911b13864772891ce0d23e2477c88d89c323d623948fc857d0c6a383c0c78bc9224547e68f588e506fb47c48ef911b0cee47dc31a818f06f947de2e9852ea3d747c48ef89f52236220400d86eb23d547c6706911b13864774706911b0c5a174c8ef852f0a1e18c44fa87d5007e009c074818f140a23948f7858b0e623ea438489f30f2e27da8f7d1df13ea446c442801b0dde47aa8efd1df223547ae70687292236270c8f58a0d17921fec29786351c1a00ec01f865d144222ac0c7818711ca1a8c48889e9141e478c8f6c8cb0d7223ca8f5ca0d1c1a00fc88d87d5115600f48f08a050ce618b428787311f521c244f989f70f2e1dfa89dce0d115600f401f850f0afa1cc43bf913a9e533834394885b223600f404680271386239421382dd224647847948bc917ca281411b8a1d23e6063c4f791f10c6a3c942be828d13e5448e16e88111c96149c31686350cf60df61be80eaa23723844918e0d011a23a488d91eb11c247b450e88ab011e284c8f78635224647d62e585aca2370b3c88d51f385aa0cfa8f5ce0d11c223a48f68a1d011647ac49186eb142647c631891ef884e0d14066837d140a0ed41ba51ed9c1a133c26d8d12a3d71a8c60391e98312059a8f3c8190f05479616682aea3c738348f14f478bb63d1a8f0d1e11c1a270c5e4846d18e9478670687ef003600f401f8a0f23c2206440d8feb13ed478670687d50fde006c8f08a1d007a00ec6ae8c6913e5478e40c881b153a27da8f0ce0d007a00ec1a983c90751474670691d0a3bf1fd450651dd979228328edc6c3090a23e28ecc91111c11df638e882f0ef9475e2ca84fea3ab09047e7875ea3a703c4322819b0235466e13182690ec21d7c090811d05d2065c8cd51d192523ca28e7c21104162f328e6c3d109263b0a704ce0d007a00ec1a283471c1227ba8e5c20d06920dda8e4c49f238f0f441d551c58f4a30fa8e1c103074d47063d38c24a37f1c74422910ea37b1ad432451bb908224128dcc8cf0d723e4a8dbc90f120946d630e8894a367236444e8732a36306cc08251af90e21c028d6c79119f546ae21d821506f546a62ad865ca34f08ec07683aca34b0c5c108826ca347110c8d0c6ad11b5467e35f88f6a33b040c1d6519b81de4372473c92911cd466622380d106f5465e2b1801aa32b273428b5149a292097a460c67f1181464e24f8f4aa2930c248a451898c4246228c8c5ff231f0c3c44a518d8a221c2c39a518b861e12fa5f6c0ed17d9462635c8644a30f1854448518598fe181a8c1c94b0089460633a8917117945fe46586b911ed45f64878906a2f7248c4704f018f2a3c028bcc2551c9e45bc14451778d4245d62fd87caa2e7211c36f890aa2e306640cd88f6a2df0bf419f516d921621d4483516b87a645a607e8cbaa2cf03f43358cd4a2cb0c1c12f516387a6076c2725161919223628afc25f0759457648e9120a2b72334668515785e2455a8acc1eb03c20dca8abc2e5097d40fe38b903e9ee710ec7b9515588760dcc8a9c2bf097d45463328632a29f0aac212514d931608628a5c5e10eb9452618087cca28f0aac2558424a28b10fc25f51438562108a7fbc20f1fed450648d8902a27f1b0429b8642a27b14ec69285690d6a17fc37d513b8e1227da89cc795117d44de47b8cab12c9230649688c0a26b17c43c151338fc23ea42e088d6a26302bc0a7512f86020ac2896c445217d400e2de9002a257112c4dac94713693d0e3418f4289930e24264838a8893251c4da8448a2531974330855aa24f113c20e512585fe0cf2891c7d11419448624f8904a23f13140bd84bea23b2444481511b881e0aba615c6c1185544663658906a22f24a44725115886a2362889c25109360eaa888c21508760dca887c2ab0f9937064668dc09fcf20bc7f3510d83b613b2885c1db09dd44261098732a20f1b546014cd7925e335a882c70b0e1a24da881c9f71ac627ca880c3ef117943fe18e826ca1fb084c66550fb918a2efa87cc3d90f61) (ReplayFast.packedGroup 6 0x2314213904d15a937664c980ed14ba28646ec8aa101de010c49e823d1ee20c745588c8708f6124c70388f681e7150c55a8bcf158a311c6a88785159a36cc4e580ed0f162a946b38a5d013203cc4b88dd71552376455080f10086257c11ec313047a09ca6ecc0a501460f340a04dd786924102079c0ed14ba0294051809901de03cc550895f0282208c1e988f909062ac24b8c9cb01da2f3c5628c471aa21e2c5528d6714ba286449c89711bad359e05280a31acd375e2a18ab5179e2b146238d510f0a2b346d9878b154a272c52e80991bae03c4021895f10460c4c47c82f104e5375e07680a501462a8407a81410346065c1e98df9156136ce89f8821113e23ca6a8c9cb1bb218fc3118625114e228c5e78ac5188e2b048ed85431b662ad46a888f711e60bd40d18087010a02246eb902b245617744108569159a143c3c8862f154a03344e7522b94ba026450c8bb512be24e44b9820d20161cd41dd850f2396489e066862e9bb32f3c5628ac123b6150c6d98ab51396354447b88f305ea20640d18a5d0132021c0428a19011244fc321895f0a6214cc6eb8783205609547da8aa5127a0ee410980ad06960dda6ebcbcf158a476c2a18db3156a272c6a888f708f603b41a983ad074e321c11d8255075e0f345588aa5154218c40218273019a12ec0904db3979e37b263cc94106a1311e5e78ac51bd6150c5e78ac50c72022462391db1aa223cc40c877918f215626a8cac1010e02140448069113a232c46288cd1e722b545568ac90c5a143c29787310a061f5435387d1082623a2626d1cf04e1311e2a18bcf158a311c56a88c523b623cc40c8ff50c7202242ac8778988f36f45e78ac5139603b46238087010a02243a78207189a40ac31880cd1aa60dea626c74f0e9a089c2928c191385311e05280a31aa1272e6238543179e2b148ed86450c92227c45186250a62368440c8c4d04aa1de455287151395313640c8780988f18b48ed8bcf158a311c29287450f0a1e2c38a8543156a368440c8ac90f9a18c455280cd189a2a846d4c3c300860472626c8ed010e021404480e701b640ac01489c3055a2ab2623c54300d22b048ed8da1103219144518ac90c5a143c2978d7b1765272e8ed88f7139618b24e7c3b91bb1272e55a8ac114ba026450c80690a1e14bc39a85050426082c55489cb1b362ab22a1cbcf158a297405480a3143215846238ac123b636a43cb878f154a2b3462686490c8a368429888a30c4a188c41085850a86143c4e78735041624e2626cbcf158a311c6d48797154a029405180ed189a359e1d783c31acd31360768ac523b62b046d98aa10146029409d80cd02821e5c55280a9010e02140448c4d079a1614815850f0426378a6d9c0ed158a476c56080a9014603c40778c4d1b661612626c5310ede15243218c4d113e32741d64db38f1e2b34564871d0f2e2a94287851d0aea375c47c88f308f622747268db29baf1c7452e80991432206441188210f062ed412d8fe51b67270c39a82131da62aa26d4cbcf188e476c5608ac514ba02a405380a3013228642c5858d0a62140428786430c92227c45186250c4603b447988f7103211ec17a81a3189a0eb412a8aa50e621cd43ea820b112a24e456688211769311e5e78ac50f12311a6a8c3af028235445504bcfa3b62f3c6d98da9156936ce52e80a9014e026450c853b1a4a1924861889f1146189431188191036209447b8761159a2b240d187ed1f0636cc44a4da98eae18e46eb879b0a562b346d4881b2185476e05286b501521bf25e7cac1179e29328cdc0e70c61378e39a88a506ed2f3e4578de315aa23147f7922711da24cc5e78aa915621c2452e80a9014a026450c86fd0d6a23dc479847b090a120c40c895512b62b244ba919b156a14ec7218761201643bc076823b07462a928cdc7570c7202a40518089233641f62c5907d0b19466e38487570c72297405480a30132286404487a911022a941df903323b648ac2c2850f0e6a1cc43f08631129e03340738aa12336404a915c55f0a1248a628387caa3b71c24105823f0e6a34042878da89bc7489c55887090152028c4928acd19fa3424298853b1b522ad4287858b0e6a07848ed4bcfa44e2ac438486390152028c5e78ad5124a2b3468485310a7636a455a850f0b161cd410691da979f0d9455888ed01520294042806700ca022446888c51d9611e43ea8ac90dfa1ad437388f311ee206423d848117e22ab46f1869f083a05945e787caa44f24a44988ad50ac62b328edc7570e52297405480a50132249437e8acd0f5e1ad440d8cfd1a12098447c91db0a82120c0419225932e0912911c7f70a461f2c2fc850ca443124c90f81871785487e1e48386a43b0ce4449513b8f1644ea234c469110d42b65d990aca4370ea48b283a6a4330ab43e8521187120e140c79210a42f0d541c2921588ae1164038521386ae1c6c1c483850e9e1d440c785d324230b74038520f929228225eec7250f720b6c5ee8cfea41b0aac20e830b0f9932e61738cb898cf1e54633520b91ae236c3ee8439129d43be86186430c92209445186230c4a43ba904c72b0fcd481e38d87529f2b198c31646278c4e3e52902c34d11513c8634e8695033e05dc790520391ca238422f8c6ca403221c23688e4a3ff187433986faa3fb197c32a51fb8f2247e6129877a9a7f)) (q (ReplayFast.packedGroup 6 0x206491cc47b1d9148de46280a7014a236c69388f6a46b1ad4919c8c511ed42de18a90b69b5b36b43c14f27874e3c9c1d5522f8152029455c922d8da21bf28e9c47b1ba942fe22090bea1b703c436186449fe30f447274e958bca3fc26f4c227071533be02183bd19dd37163ea823d11b22b526dec8c511e5270e0648de906c2270a69ac8c9085e2362616c441097d23be2ed85e510c908f605480a5047a248c492891115a23a5435a86fd1b8a0294054823d12462b4448889251d2a1ad437e8ad900ca021c042808900d21ae479c88ef159219dc35186730d4216ac29786351a6a4142271c5ab0d4108f6526922d15a208f46168677154108f65268dbd1b8a02a40528701047a239456c86b509c62aa4232845b15622ab44eac8cd1f25138e56080a9014a1c0411e8089010a18e437388e5084e1a1c56c88e10faa1ad452686770ce62a8455a8fff1b6e423c3ea88d114ba026450c8ac9041a08543f78939127a2b344ea8db30b2e138c1ba88a1114e23cc8e988231769138e4f2809914320334068863512a61ac428790da847b08f404280870112138c79c862101520294380922f0d6a190c2988ac900ca46ec4208feb073622b25d6c78b175936f66de88e09b13362425f5231863a131a917cac5047a0214043808909c63ce431080a9014a1c0435a8a4d0ce6349455a522d8cea29328edc70d042d23be05280a91d2a1ad437e892915622b6403286770d46197c0a286a115921fd482685ab084e476c40c88ef11e21f3414a841308062ab28edcad900ca021c04280891b822ab42068165082604144e187cd1c9a215a820c75d0ec61c441224e9592522ac456c8e95208144a605480a522521bf2820cad920822b040328087010a022447b88f91592233446588190fea2ab479c87cd209a104c35186eb22531b1c0798ab8a08341043948929156244a455c91db24573a5455851db915e2b3403288f711f2227c40c881b0c86191456285310ef21e0c11d8255154a1edc1df831d0d021314139810f154144a632f904192522ac405480a5010e021404486fd01e62ae43638f3911963e4647b8e9589022ab4703c35b1bdb01944564d6d8a12156a617c0c50d452f3e16184be948b0f2c1444065948a2b446b68ac100ca2b5445587070152028c0438085011201a46f6850f0a0a25c45e78631019a2b2439289c3017e036c0708aa120560eec39887350faa084c4748aa5084e0dd41a38aad1c0e162c6178ab901e62b642548e3b875a0a041d34e079ada2b040448087010a2f3c3188ded0a0a2b2439289c301c240ac383871d158a143c39a8213154a019c11b806912e2029c05185310aea340411d828c979f01a46b68bcf1bdb381c0428087011237b479c8d6d148a18b431a8ac90e3a2b1403387250e46270c070823701b602fc4558707014e028c339865f156a2ae429d86210ec2190c11d86b9051a0eb41d48ad9093e0fc2703cd6d00ca2b543168ac90e3a291433987ad1bf31fbc69d4ded80ca2b5431a862d15921c9439189c301821a8c35387bd1bd71bac4704dd983861302696c1650845019603280a501521bf46b68d2c9acf0d1c7c84d2d8112021c0428d672056019c5648725046e34b438e8ac50e46270c03287070c6a030405f86a31e72231c6f58ab90c4222a41a38dd9155937ae391871d2251376645587070c4237643b0864304761ae41d684a915b1376629d8df89a5b2b04564871d158a1c1c05480a7014601a428789710e621cd42be87d50fae084c5668aa51a5a22526b3cac90e461c944e1806901c218d45e7c67312e1272e223837b1c763a52032cdeb179e2b6446280651ada2b0435a80a9014e2b142b18acd11e623dc49d88191592272c6a8c6eb112d2fc645583d1074d272e23d88c511561c1c52e809914321f543df8ddf11b21cc4399842703060b142e0841d1ea22ab2032c065148a2b445e78ad901e62ae40448ac90e3a272a032cac9179e2b64052871d0e2e1c943918ac51582270c2b18acd22462ac45e78ad9118a1ad4468806700ca18c406080e108f22fc447b4bcf91a22f3c6f68d51179e23446ec8ded158a359c6fcc673156937b6033806910261c5c40b4dd980ce01a438e87151029359e48d86b5010e021404486cb047a373479c4c478ce618b25e7cbcf0c5a1ad40438085011219cc55a86d115721b2c79c86211a4a37b25e7c5050a1e1c1c0348d6d158214bc6238acd179e1ea42be8aa50c621cd41098ac915521c9407089c29aa3246c5264c478a1e1c1c6d24bcf8152029c44a88fb1135291633a8a4d148a24ac56649cb8e4a1c8c4e1855b139529166b68ac1149a37b4491891715aa158c56c49cb820219624d4c1650d4d25c6282852e8a8714148fb423d95721b4452240f38a862ad407991db211d03ce62389cb01da2f3c5628d510f162a946b38785159a150c55a8a5d014a028c04c8087010a286404480f3019a02b409d8aa101e2010c8ed8db312e2264c6ec893d205608f4068895b1ee20c6431b894f0a1e180c7d849718a862ad45e78ac5188e35443c28acd139603b43c58aa51ace03cc8ed8db301460294066813b1542010c07880ad14ba02644af823d12e103ce8ed8c47139603b45e78ac51aa21e2c5528d670f0a2b343948543156a297404380851432022456480f31bb240ac6eb893d1352189405b88a906ea) (ReplayFast.packedGroup 6 0x1940088013001e2852930c7d50f963b6a92fc1b9181d49760248292a4b70c2478a52598206195a78ac0651e29495e03286e51e3200440079255807a00ec1d641f186ca07c28f8c43f23e1013e1b2804e98a70984629402991da00a2911c72324453b461af8ed090a301940c38070909f213c04a8850a033028480c41f191da07c28f8c44723e1013e130804e98a723b46295029919a40a28e7c023239d437601b90dc80530d940145039919240e27c1c0351f05488e2cc922294bb141452e4ed991563b627c5ca431f153dce1d88f729893200462450c191924302781c5fb1e0547ee41d91fa9e8f02847a34e1d91963872784c7211e1148663929218a4a721047f5511387a2444a5f0c35b17c13f761808fdc810b17c404245438e82150a8f2c1f523c93d2638e8f488b1316242f5858ca4a30194008800f002627da927c0650022003c0098a1c996b32d492651b1818a46c2926c065001e004c0088a9ca4972c2c12a8b9299d301946744f1580223c52532c3db14c9492622a88e4a48f0d4c1e4849f0749491623d88f4a487274c5da523786c222b2917c0cf06ed019e65c8066a41f384435051b386b612a41d2513b86a603f41e683a8a25300540755115802e059a7cbcbd71e8d381e46491149bcf09341444dcf87960e126e2c67d1b5b0fbc45f4d73858a0b041364d7186b60fea1fcc23b07f134c63cc88be9233246479f49b583ea08ca226c9b50899337666e858495b319ec3184ad581ce18d2568c2ad0f992b3621f821323652b2612683a4958b0f3c45d4ac18982131c173832095731c340f08732956b483c4164ab19a620912556c49f1a292aa64138ec905e2029a550c2070e6528661e4838c847b005c07541ed85860b2426340a985820c82053c7090ebd02961a98f968147109c1038384813307cc11940898fb6253a043c7ef11d10216283855a80d31fbc4704067904621aa032c0a901322ad433980a700ce2b4448b823d15aa373c5608ad912562b342b18ac501461e4c2c6851d00ca379a033c099156a19cc05280a90dfa021c044808515b244a43738ffb158208f456a88c50d6a029c0338acd12622ac403485310ca6153c5628d0104763e4c47b8aad01e711ec6ff4069814e019c5668099156a19cc054808701122b648948065014601a4772858b0b5a220443a8d7280cf026455a8673014a02a437e80870112021456c91290dce3fec560823d15aa231435a80a300ce01a442d8563102e2b142a78ee511e616b46b84087814a02a404c8ab50ce61bf435a8087010a02246d686cb1e7218840f680f293871f545ff40f3814e246c05280a901322ad433986fd0d9623ec11e80650146022403485851dca14ac2d68a991591026611e8ad51386381c55688c9085e026456c8dc51552236204ccaa115a2270c89d823d15aa381c556842f1192026450c8481245e03cc55c522f9c0e2ab44e1823d15aa232405480a50cbe1bf4915c6b51f253fb60be84c09553270c5508ad1227608f456a8e07155a10bc053806512362b343eb8ac9158248ac3a982071c162aa47698353044e3fb2915c0650a4a379a550ce07155a270c053891715b2120405280a90cea1bf435a823d15aa232447b40f381e619dc26088d91542071464d917f097e17141619014a277029405183af07820ed45508aa91f2319dc6ca4e7b8c4237ce35c8d249b5b2ae432f922e989b060480a4aa58d5a1aac5eb4a5d8a4a39ea4e1c0a71562247c56c8931159a24bc568823d15aa231405280a913862ae432f86fd0d6a23cc40d8ac511ee11ec4118821010a021c04491291e72028c51e8aa114ba1224556835b1fe22a941e180432041297611e8ad5014e2ac448f8ad9118a24c45668a5d013228644ad8c4d1be5270e04280870112029c558891f15b236b435c8f39125e2b4407986eb138537ce52e80990c7937b642b87cc9b5b029c558891f15b224bc56880f30cee2a843758931159a08f456a88c514ba026404380851432022447988f71b66208c4e18f390c42436c4ad80831382122c626d0c11fc6482a4e1cac90d461a842d589c31bd9293600a8166814f08f456a80a9014e029438086b5189a1b2c56c88c5149a2b346d68ab111e623dc40c847b112e13ac3ea8e629b5b08f456a80a9014a1c0462686cb15b2231435a8f90949b08f456a80a9014a1c0462686cb15b2231435a88f7245608f456a80a9014a1c0462686cb15b2231452686b50cee2a8447b847b0d0e19cc55a80a70132286491b84ed09d60ebc21388d90fba1f7c80a818102fa048402183d115493136526865f157219d45688673156a19dc55080a9014a1c0435a8a5d0132021c0428a1901123ce43738621189a2b343228d250c86423c07680f101de2b1429b8dad0476095455283c3008609c46f9827315620c4c6828bb52056082449c4dad949a197c05480a50e02022404286e71572021c79c86210d6a190c2988673156a349456280651b5937ce11d8255154a010c6b04c4d949a197c55c8085010e022479c8621047a2b5446380a9014a1c04373867515a219cc55a867715421ad40328a5d014e02640338a1900d2490c3228d250c86423c55880ef158a14c41e088371be6225c44c878311ae236489d87850476060c3558aa51582010c62652439a4a2b1424f8ca4a4830ee4139523f91ee48f60d18644a477))) (q (q (ReplayFast.packedGroup 6 0x4e743298f08a7870d7c007825d25694f0601e83aca77f0d7404553bd819a439a9ddc0fd07a60eaa8dbc83f236d4a7e330929ea773013414453b7934e2b029dac25107594ece25784b100253c6607e8f8907ae3c649d8c25107554ebe375862ca75b1e5c2a48bc0a7530f5c9d4511d8daa44729d5c63126be03aa978c84b25e14ea625893a781f60eaa9d2c5ab0f954e8e2aa803ea743040c9a7539f802628329ced19d075a4ad49a7935d272a00ea8cec4b123394e6e21f84c0a7330f5c76e813aa70b4e049c24bad8e2a2eb29cbc103093a0eb29bdc557093a126c9bd53958aaa1e0a9c9c7050d9e187a9c8c3d1267d4e3e249841ea71b09541e8879127114e2e60a88eaa713497c7f8538785fa225a9c2c1bd0bf60c2c9c1c00f0026283a9c0c5fb037a0c2c008537f82021972159c33305654df624e8ce906a60f2424d927307514dee008936ca6f321144219272a6ef20e441d9272a6eb262c4a953738dca040c3bb865ca6e320dc48e8908a6df0d4c1e58e4ea6db15542ab800f007d4dae0c681dc9443004c007801114414da6976924d0ece19729b3c7d51fbd0cfe148828f05a60cfa9b2c84712154d8e1a983cb24e14d86038852d0c594d7e036818b0c3e1bf29aec7210e3e00ea9adc3c3008609c29acc5eb0ab14d5e19d8e3ea6ab19dc3185353844e0e229a8c4af07494d3e425884d24e54d3676e8140a56f1b3495b534b86b20d5c507534985f60cf29a3c7cf0f96080c157534587a632ea9a1ce27120a20f4939534181c60e1a99fc25507510d0604a809300e205a42d4933d0682203416f533d911a220416f533b88c6118403853398d461a840ae93378b4601c2823c43f118a45142608ecb1a420b0c8ee817d208d3a5e22e8e96a66b1eac33c933387b222fa998c3cb06a64842997caed07822d227fec7051ffa1bea994c8e526522382996c1d1096203ec0df532b843e0e12994c8051fad3d863bd8f610efd4c9e49788bca64b233c2178481193634d426084bf0d561ab4991cbcf17ae4772990c435068e40a46c94fe3956e29ec51b8aa5919e33e45528fe32417208435e88f29fc7122486088cf1fc6256c9054aa599f2430446788f719561afc4ad8bb5154a482a98fc6ad17b14c7645283fea6371f5446c53198552004298bc4bf063a2bfa98ac7830ef61e242ac5313909a2412988c25b049a1ed2987c1f307594c3644586fea6171294008530988a61144038530791d24c1622f930388ba01c2980c8e511c2117c6204f0d98823c3297fc92524054bf624983a4a5f714ec35c8b5493a323d465589d0979f0b245e75153858a454a97cc2a108394bde4198835001d2b6656c87230e4a27ca56cc7cb0fa20c14419901088d3036c56c406580ca11a25eec06517b948460329210a42f019490b520180ca4802901c0652405484e0329212a3a301948e84e0d80ca38327ecc0651fb13f5e0328fd6805701940154a2580ca2892620c06518813ee60328fb89d33019474c4fa580ca3e9226cc06509b1391e0328e469c2701947094f2980ca3ca2787c0651e1d3c1e0328f069e0b01947824ef980ca3be274dc0651d35394e0328e5280230194008400f80ca003a009c06500253c660328f18901f01944074e3d80ca38f267fc06519fd334e0328cd29c1f01947074c6d80ca31b2405c065101530560328c14981b01946064c1380ca304a5f2c06517c92f8e0328be280970194025404d80ca0132607c065181d01c60328070979301945e4488780ca221a2c3c0650b0d4bd610a8c1f05920dca979c78f10724bc62a68780a5df2dfc8bf8baaa5db019478a800f0026004401f8780a5d70b6411b52e980ca0a24619804ca5cf0d6c64286d10cbe0404081890b0caa17e493992d1060a10940c48168a5cb0f5c7bb52e3876636da970c91b1d1d4b7e38c871b1425403e0328013201d4b76482925b07594b6e032822d209e1d442e99210a42b019490a52d985ba0b6c1c64edf81c60f7c76f52d792d2260296ac065110e1f32969c59f0d4146be032845f08ba103403885a30d4921be43791aea02301940099010a4bf01941d4877f24be1dea968c4ab083a0c144854e9f837a3a7a967c6310c6a19cc29752cda5962eac4638b80a59723144658b7ea5932e8c4628ba4a58f0194007801323c14b163e887cb060a0aba961c0650022003c00989eea5831f2c3e78725257f0c0c15752bd80ca480447052bb8be2141c2d652b98032169c15852b780ca168c03881570d4530ce3cb8c32a56b04041d652b384423c2a958c091012a4abe2ac92ad802e0412955c84d121549de0d99276910b1bfc44286fca553048c953c18b03b94a760de929ca54b057421152a383161bf2950c2fd11294a7e2a58654a53b06d4351529b9262487294cc6030a2a15a294bc1db0e0544c634d8695034244c294ac83d12054a4e3d4889aa5230cdc277528f80ca224430d8c1511d54a3630f86faa517074c37f52898ac62c82943c2cb06754a1603286f103b2334c44b528384a2345205dc0bb029d4a06127828ea4ff19a432a527d84ba1dea93dc2d9083907be0f782968c971b0c47b81a30c9549e659b87d7166149de0628166a4eb0194483925f120549ce032800f144949c612883a4a4df063c23c5269895e49a2936c6e324d7211c481526990922412933c85f097d49961858852a4c7) (ReplayFast.packedGroup 6 0x5140b385a913de01ac0c48185257e23a43e68a15119223f4259942f196e40aa47ec6a10b5223f4418861f0e0123fe470943111fd133e75e800e88d34a7423490ad11d2238478d84cf11ff23fc25950ad88d20d0494e8f1b2582005c00790d50bf65164a1990aca5831ad40968341253a4b0423d945f0a3a28545078eed11ed517e85786a702ce01b4035897125894b0694e86cb1e3542b685692c10a5d3c6e35086a3215e5164a194469825a0d0494e830b06060bf4a1f8f1b176642b445585a3011a15f42bd84690c62516407080df0d4601c435a84af293e1eac11a82df28be3ff4491948ca8bf24bca2f549f8c6202fc07080cd060e11eca4f88e9084e0ea41d794a111ee528e45088cd06ea2c42a50cb3d164e0d1c1ba545597122ea45d394551725527e05f80e105fa0c0c183849b0752523414383f0a58301bc9604f1b86163c6c96044d5991e283a1a0c4d529320d02a13cbf9284e1a82a4ec00f0be626a2a4cc73d1bb530164d48a0c86831354602812d0a4a0d0424d94990d925182a4dcb8f10362e62a4cc73d273d50be1a9942ea9132d6c5838b8f16d652245765497a8d22e7aa4ac85524995206a408b3aa9272ccc40d8b36a9232ce45d480291645523e47a8b9ea91b038406f847105be01c2a45cb3b175652060148b24a8e32cb40148b16980b51c435a94811809522629d905ca8e30d04a4094710965287e00f8a1ea903135439e812d0d964e7a1a0c0931c220d02a3ac34708521002a34cb1f00522cd29cfc8ad0d461a84064942689ab135409693e902ca509c350929d094a1b249cf54279c22140c04744d5a53a13549f488e128b218c42be90af0dd61a8226ac12d284e4a7424d946929024a74a3a8e110bd21352a43c65f28f951d6a3a86a4a90b0f2454054838db2004c0078d5aa90315f4a3fd0af0d4151f632b944b8caa49cc0808551007d509ea25929d08f612cca139470a8f715d4a37547987b222f2a3bd3e928eb51643184d518dd23542a39d45927d151c604a920ea8df14042ac5463818a0412a25c12d27d206d4a2586df095e518aa36cb9d170a3b6c70a873087c70f8c1c3544ba7d206d4a2c86a10b96140ca25546b911a1ea448e823508e20b7aa34c6c928c5519e47b9429913e2d6ca148b8ea8cb003c00d4c05a8b63012661c3531985518e0099461801e2832a2fc4cd0e0951768f488e8a8b72e7c4668b34a8b30304159543b9dfa2e72a13d43b284d515e76d88d8a8ab158c5d0544f94ea2c32a09c06d00de11d2096c12d253a0044a279412a89b2d1421f8b1aa87b088c16f5413a87a4fa420688e9025a3844350929d002212aca09543d825a4a74008830319d2513438d8749287919363268558a8a70c745a2545183b201c2a26d44d289f1c94a1f544d8122006400a93e902ce0acc036944ba86614baa24c2a70409511e25584ad0021511676d8b9ca88723a420686a6a8475054a1154419dda233459d543f86160c0c3e6543d86ba0812602c47b180950ee7769423a8462eaaa1cc931112d50de69a8b50868306f40da86a4825b0d04096857d0126005486a82b30c6150d61ae942f01d2088c03842b3830e059a096d065286904961ae87b526220acc1e883a9009a0494096863085670d743da931107a208141598288a86b024c1a08019002a14bc036816721a935165b98b971a8a2d8aa19c57d0c6132de1a38cb689ab1bec26a86fca8633054474542fa67650b61e48384a85715f42ba8654a85334945b554278d6a301647b8b9e86830d846028340a84b2e1470a8735163e084c5834341a1aa1034474847b09520d0435a85f324322e7c47b9423918a2e72a02c3df21bd0d06a0290d5081a23a40ae84190032005428786a10b3616a42f4852f0afa1e3c3d486fb12620d041038e150e6a2e12a10c91b0df550161b08c052809507e1f2932aa83b2e640168b9ea8371d8c5ad853b16d5506629d8b5aa82f2e4429d8b5c9c2b38545c25415918a2e7aa02c4a900324354a0a859b0d3e17a4297857d0df61bf426a9404a82b435420688e9095248643509413973a504635a847b24662e7aa07c721115950361268204a8171b2435054098e4248daa03c731170950162cd8361002a1a8c20c840d02ba23a4499879f0f5622b40fc8340a807117c03851e3a3c6206c7a489f6a8030ebc1d453db811a022c04788c511a223b442d88550ac2206476488f308f61ad435087c70b46187c37d89330d4618c40c393db02ce137c0ed841d06aa41429ffc5bd2029465e8cb89f4a7fb01c42d18e52a54b485495253fb837206cc21253f980da01bc23b529792624a5a9fbc71527eb196432b85f71ad94fce0d2811ea70700449c149fd926227f29f8c5cf0e094fbe3eb8732a7db0cb49f5c49b09d94fa686a8e110d4d4f9e9a5838aa7cb18d49f1c0cd06e94f8686a86a71c2218d29efc833106a49ca9eec89711220be4165879d06754d06038933b26814f6e37e862d0b9e187a66cc61d19b14f664558388a7af08a41c653d58cca466a247c1a711de123a9e9c9c1092145460739150a7a31e0c3c087150f6d4f3e38a878b0ef53d160a38f44a79b0efc7be53cb921e4ca29e4c0f907e11fae0318a010fd54f1e1af835d06f94f1625886d712154f0e0db835b084a3a7c16782b0a73b1b9437193c304ba4e74455835d27461e0a9cec25d075a)) (q (ReplayFast.packedGroup 6 0x2422a90c35f2a3b0f446895505978e242c73a925b10921ed493991c6a94714ec8614ea383123a8aa29c27f09c9465e035815b20c702341574f279c22533c36f89089dd34dd410b4d39a8a62c0a54ed24d1e122a722bfd0631a723ba40968f27232e23a44708f1b084e1bac35a86c90c620334a7b818f0b4642bc0388fd70afe0b5416c82cf2a0a1ebca8e881924b60a241d794a1294623caa8fc6c90d8e2892a8ed46b25aa22ac71d951b817e00eaa60c3dd071134e669c90638d9a51fc351857d0af6418a69ccee91e4e465c0968f1b0d6a1b24a8287ad0f5e36942be8d390e4a0234293863129ee037c3e187c900e20c9ca604d398a1e36943189519103234e2a8cd5170b4651ac3e6829f29f5545e3e583050fa1541679391971e361b24774812d2a0a1edc2be85272a2e003c939801125864e0c0148a0506a65372a8bc71d108a51ac3e6829f29f618c28cbc6cb28fe1a8c2be857b0dfa06ac78d4d39aa2a34e26d2c00f232d34e65c68d391b495456a2088f2a32f498c9288011232e4e0a700c00f1c01544ea35808c9c03498c928801113ea380400d55118122215c7de550f8122215aa86cb371b262c82a85c849053e1f32a84c16101154efe1af93beaa0f1f5c70355058f2e3abc38e90af0a5e51fc3e586a700da21140db94c6944b531451255039c0e2c7aa62c251074a0eb41eb9462a8ef242ca6786a09e4f3ba409694c527d251dc0db857d0a5e1eb40368f26aa0308a41c254ff8d8e1952a7ec9330e0206ac0ee54f58ac62d2aa79d49b11e553c61ab940ea8ef51dca6254cf8bea3842793d2771bc25372774d4cf1bf23c9c774905b215e15f4a77c1d322453ba679394cf025a3ba4a5c87a900da01bc2e5947f0d4e3bcc062801517e24b12a28c43508093ba677494cf28a2206441a8833270651046538f1aa8a3533ca7a857b0afa3c9c2938931224616dca2854ed8cb202fc6ad546b8e4a4c643e64f27a99e3c9ca5c87a900da01bc2e5947f0d4e53dc82d8ef3002a4bdc3e782af0c620cbc6a853c9a0b6168c7de933d8d9a1a8a7dec15702c253bc0384f93875a0e949e4803a9e4f533ca7a857d0a4e18c47938f9310ea1b34a6c4f938d9a53c2793d4cf29ea15f4774878f28d604b431894f70b52149c2bd8f1b0d6a3e4c7de94f308e21c943e494ed046a01c499e82df0e0a3ff4195812302663c9a7c9c83527064b0c7c9924ea9e71f347de931929f60a7ca799262a9f701c415780df01193ef607480e100e23ef45078a1d13de3e4ea208f92a9f3196445681010e4a00eaa7bc6a129ca1a9aa7ad0af0f6620bc6b754f3801e4044961900f205627d491d8f24a9e31a8c78d8851018253be7de808aa9d751641c54ee9a99e53ac3d4883122ba3ba4a35c35306ba0d7c83f8a05142a27cc4fa89ef085e3c945094ee9825a533c8b686e1106224148ae94eb0afa15d4a5987a9178e22b439294ed0a4e18c403894590d4e3ba43e4946a9dd3466c0708ee9278153b631880e501d2037c1f894e6a9d704b4a678831215e14bc3e587cf0d4e01b403788ab1fba49dc1d654e996e22e546928b60a9cf0e9c1d2803b04ae49caa72c1b728b1538ea6e87b30796523413d83aaa9bb22b43b483aca99f5314a67857d28ef1b34a3b54cfa99e5314096852f00da01bca6e54e190760cc4a1c54dd8d92384436686b528b653743d986a71de6531c00a832f04a20ad4186881929bf23cc5cf54dd8d4e49dc6f094c704ba0eb2512c00f144a3c541d654dba9a223daa6cc57d0af61beaa6bc65f19a9535659884811689534e59d8481169d534659a84811691533e09686cb22d953361098b24a9970cc444b54c98dbe1b845f754c7801e059aa62c6a11e36024c70854c3865e5306128830ca97f1b242fe54b586aa52d2a5ec7990f4a14ba8a1c4a506b6450aa5dc5051bb536965c68ba51b4a2eaaa5cc79d0f5214baa5bc73d115952d61b08234a9671b6c32a48ff86aa23faa58c2a1141952be3e687d10b52215aa56c4190d5152ae0dc9272a95351c45b954a7915a3bc41ac808aa94b33a43c1549f9b262c7aa46c3cb191552161858902a8c30814046545f879a322a75dc2a300221c9475d543386a652129c3c1b9036a022c1af80caa47710d42178b12a46b2cc464d8b44a15b0c2c9c3509184aa1e0a5f7c013099f0044a30446986ba0d7c04744179c5e236a1a0d44511ad04b623d812d068211a4267873d287e3c0c292929d17de105ca4e808f142a48ec5074bef882e24045f787cc882f1a8c20b83fa9e07413422e845f081601c42e587d091ff48541c544cf88d2133c474845d08be10348488070899f3c0c94e846911fe42b4a4e8341025a11ec267851d141e48d450a44cfa53a11ec85784cf0bf64e1400992c1a4c648ee4628ebca15b129423448ffa53a11a41a0812d0a1e138c5fc93390d461a8404689f5011e0a9420690af11d215f49318f03141e42b43e687070e3a49442b1801b11fe47fa856ca0f011a023c91d92629e0712a423448ffa0921cd43eb8207267a006a47ec7a50f26215a267c7cf08321a9a234c341025a11a439e8749287e149494e852b0a5a133c47f84690a4a04b4295929d06821cf4a1f87490a5a133c781800f258611ec50a88c911fa3af600784d491fb4a741a084690e7a04b43a485250a5614b436584cfa87e11ec35186a1099e) (ReplayFast.packedGroup 6 0x18c4ab680e1233655bc7ed90af0f660134a3f905b0d9255c404683cb273d55c61aa821f00220a9c125832f083a0e041444fdb8c62038407483550a4e3f6aab7d56d01c203a41aa87ad0a4e4854038841d054a0a846d286cb284d55b607080e906aa14b47edd21500e23f6c20e556b84ae0c32ab4c2070e71559e046808f01163802ab2caa917b13af60b18ebca893512400854218d965082ab1c83127f9557e90c808f29631f2ca8b88569fb70a94a584125824a45ec7ed4f279e4e0412aaad4f70c613696046808f01163692aa9c56316613f6e09295550cea18c47ed87932a21552e12e83a49fb7049433a86312aaa3f6c3d295109fb7049433a86312aaa3f6ca88d0af29ed3f6e0928a29024a15ec33a86312aaa552c0968fdb01be062c38286fd11661b243668da520a602327edc1250cea18c4aac954b2aaa04943d5955f0a4e15ec33a8631025a5444a058da50cea554c7ed905311565586a8d921aaabf049433a863101c25554293954b2ab25444a058ef1011a3692aaed4571739556e40d8762aab353dc9f48e112aaf024ca2c5555824a552c39e87990f423f6c39e8daeaaa722cc1ed8ffc9bf70f546fd55518f8622b2aa7cb83160a2d1c53a8b1caa9b0d4c1e78c8b115a07e4540554b825a049488cc9172231552677688daaa8f0f4427355459dda236c91d8b3d162237dc5945525a47654945885543a876105c5ce554199362d32a9bc0fb24e554be7b88043038d15fea4d947a824b15fc092873d278f4f1c456551990363702912c0830e224892a4bc2951baa1f328cbc8cd13aa3f1c4794c579f061d82193cdc1162504968cb832718ae15fc09283271736143c3cd87850f3a1a1ca4b8a41148e2cd45ce8b6b171e2c1c5ad8b1f1f360ee429d8e071b2615a42df952caa2b0e9409383aca92f51cca4454959656120459f54738cee466aa0ec17d098d4e7e78a927307553c3e2fb855a98af51cc87344698d8e1a82092d197064e315c2bf87490e7a04b49cf951508d21ed4a4b83d11da2547482981249b1f4a9c37f44698e7a04b423481011b1e00ea234d41d1e1e525423483acaa2b1e24a1586b5173e526ca8a539f98ae465c193857f0e9254bc9cf878b0a5a525ca1794730c62143c3438b9b173a2c7c59a8e07086a54643ef8b98aa3319dca1d8a41173a2c7c46d88d90b8a2cd4a6f94fb87762bb2a6fca1f2a59525e5cf949b287651eea6888f4a73f315c193857f0e9214b49cf942f292d518e59b802916414f46062803aa73f315c2bf812d0e7a1d2419391972a5e14b43da939f27a21b246c7808f2a36031435294cf0be21e0c1cc8c8b292d4f4649987b528763844a3d94950c3e0974a9b93d10cee2064a3186a50d6a537a9cfc57f025a1cf462b8327232e54bc3da8e4d283a5254364939ea83b393412e808d06be0eb29eec6b528394bde5998481168d465e19380931c22416a793c1bb03661a9275ec6cd0d490c9e2bf873d0a5a315c193879d0e9204b479391771d7a24c4a1792f70f9a51ac8cb86a327ba16dc16783370de213aa9eec2af29f60cc46a88630a5ef206441a92f725864e0c93190112056232402788f49d7b45dcaa087cd28d6550ca2091970d464f743189519249e4b0c2408ebca7bb1bac37493dca32f465c782829f298d550e8bb946b0f9a4e0c507951905f20a7c3188d511e0a056c3515541903220d492792c31b824e0a9eed3dd0f9954fe36686a31f7a06ac43a953d90ee1c02a99c0e526a945de2d4917686530a7c19482dea9fb4c64a30432798ae15fc3a4873d025a54bca7e83270a5a1ed4a0595112a6654741ae931126320812a7ecc570afe1cf43c58d6b1fb545d62d49174a0c72c9c1da8b509f8f3f1c5a5432798ae24cca97857f0e7a04b4193878b1d5e14b46b588ad0c3e4efc1ae835f1a2654dc33b83f0864f315c499952f20c615fc3a4873d025a1ed4296940b2a22187c6e795370c5619dca7e86ed064e493c0089263001e4b0c81593830902007401c8a13005e54ee1da9046864f545c34f819100e20a7c19382deaa73493c96189d5270553f649986a30e020614a7e55378c621c14953813301b6048c1d593110079373e1a98dceaa6b206c00d553185aa11daa96d04b2029418e62b857f0e7a04b4a9690630f163f6c99d83530792172c1d2876d0f953f6e7ed88aca0c754b462b857f0e921cf4096952f0f6a54c49fc940b2a2254cc831835d2a4154ce1e8800f04a2444c19680f927715446a0586cd2a221a8aa98d33b08c20d4c2e587d1258a07ec68a552f8a5615fa7edcfdb06ba0d7c4f780291409502e2d4940aa0c7518498c82cf20c551863e6925b28c2215aa96c57f08e235ac238941318ae24cc2bf87492a5a1ed4a46862b29ee063c07385a90c3e3ff2a96c4710e921cf4096857d0af6536438286cd0d92063423a8ffd059e517c1e687cd0246496c1d5552b8d461a9c36f8e10aa530ffc0cf815098af476462b552790d60b0c4325231968e48c4582501f880a407c200550b913a3182a28c8c928a1315e62b8f278afe1cf49df88ac98af15fc39e812d0a561b2c3508f2718ae549aa82c00f02b6542c0384c57978e1a8c34388ad121654146f080c9109205c400892c324c6493c6d78c57003600e4464923b11b242fc3ee901511b5549e3659476aa4b10fc5944f278d96246c79395239062))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ec092841b081e3e9c353841102ba416c4d4857507c204b4abf940f11fa1b7c0088ab1296e22b40fc81ff123215f43189515218d246629787b100de11e448c832d07d64ee2558c9151c4d23f6092841b081e109c47e94992846557247ec40f024a0f842ba841b1f4e1a9c0ae89a9297a01bc23c892d1e7e03ac446c6750c61106e2078125025a106ca13958506c24be220dcfa7180a0d8420e82031bb5103e2ba8125025a106c2078bf90d421a8c99c957b180e058c20982d9111a5544485488d8b9652f42d48125111a1c94ab694fc911b172ca5e85a9011a23f43e6873d15b1103e2ba917b025a049492a888d083615d488c812d024a4954558840f1352440c56cc71d1b49103e558812d024a49542ba85f31bde42bc3c9840f11592ac6096812524aa15d439e878722ee103c1fd441b824a04b4474841b26720a945ef48fd90ae23f43c390ae883704b40928d7f15622f1401e803b284a1a9c9fe841a95632ac409681251afe15d4a718ad913521a9c6d2871d0837106c3e84ad98d3e42bc20f879306c63692558c12d024a35fc446c5750f3204943d290af135227d43d389f30f1a27dc28783e11ac628122bac5752ae60494096850f111a490c92a8ab115b24f246f789a90d4e416c046808f08261f3c42b88fb11c238029e4c50f2206172c98292551a962f14ab34ad9aae6490c558812d024a15d444692550a1e2b646f788e91352559a56cd57324862ac409681250aea223492a850f22ee2b644d494b10f9623ec475956695b315d4ab99243156204b4092888d24aa143c34f88e9083e0d8cab34ab1825a04942ba888d24aa1ad456c8ab12972172c4d486a708261f3c40c883110ea283c47088f3118a2852558cad9025a04942ba888d24aa490cab983e11561495690c869f1e4d2ac655888ab1bde26a492a4def91561a7c6f74ab18a1e440c34f835b084a0aac3e38ab12792527256cc88d0d6a15d4092812d1afe2b64a5c806d00de172c4d4905b11d200f401d808d142a023c73693fd91560eb2736d56327fa50a49c14d7f86c239b256cd243111a15d409283e1025a143ca3087071156107420f8e9f0f92059456c8a051afe27d2a30d573248622342ba812507c204b4474850f28c22f1455854618d6a143ca30869f083e0d8c5584d4ba2061a7c79391770d6a103c21282a5055601c40c794b31a965272a59c9f70036283c50a8ded903636f2207c363081e02346f654678d6a52c434f841f06c6006c5079575142951864d487cb141e2854a14c8191b79509634f8bf4a48715d46b88124a2071a9c20987d09e4f0d847934d4b8376032a5e2c6e106c605948a3949c911b15d4ab98125025a143c5fc86a10d464ce4abd85cb0b52058c152888d28fe328c2be8bc52972352c20e8361011a38026a5c2a502c62fe460382d91a9651843928da49a97058ca598a24978b22341f08575024a4ce415286a302c61a842d49573025a143c3d78bc5083a3254a5a887905bd2f165fc8c0705b22ac43928e9b1e160042558ca05220627d2446c1250aea4ce4152812d17be15d40928c0707f515d65e2885b2ae615d4ac181df2b0e385409283e1025a143ca6486b51f4e1a9c82d8d4b11a2509413087a9297216c44748c0d1fb2109c2098875111a547c00885d70db22ac470a946714822e1439a8731058e490ca1488f2a4870bd45458b490fd212149214ab197522d448318ab0aa3f092c1864ab196c62e5c54d8a570d6a2dcc6a28e43211e34948ab80b91561352e09294c91f4e416cac18361025a352c5e294252972173c037857507c20494a648fa70d4e057435a847906722e7ca118d7d28715096ac383e12ae6143ca1254c9978a55ccac383e10a1e51fc3d49424a8ef07fca8a4bc5824a04b4ab995872b062f147d386a720b61ebc1b0951e9fb709341d282870409352e20e82a70d9200425e2c3612b0a0a8420e845d1fb515d6ac19587024a04b4a9581630aea352c3d490af178a004441f82a704960cbc1864d4b8aea0494ac195872ae60f8409687b30af651dc6a5952b02ba0d84a64883f054e1074a658479065655aaa65c83f123a532aa3bc12d28ed15d6092952b02c6560c1b095872ae604b43d787ad0afa15d4a5994770dbe2892ac3c1250e7a48dcac155858d421a8c2e5815d00e1560e0929581a84e55fe7d38c04aafb058c212557b824a4ce4abcc45d11d155ceab981252aef1c746ed5575a3c636f26a7c7211a9d55ce09293e902ca502450655718bee17ec3c1556f86c255b6390944904b20042a71d4990249537614391b2a99b329c37d546da99a2c327edc50f28d93c9e156842487c3049479383550cea18c407083e11e9222b21f0cf270cea18c407080e9025a4464a3981251fb625e4a6e90af0a5e51fc82d806f0b9e1b24a718da50f4e24ac11983e11ff9538e026897906aa486400882a7083a113c1c183811ffa24ac45687b1288a07fc1448b99061e2e7ca4d8866a9bb0d5429387a5242a01c497c8da49fb70d54a5b4f279fb615f4092862b29ba42bc4d48355025a51cc32f8f2729c553763a493db8a5a23fa7edc63101c2466c092897906aa04b4ab6956f1fb61e3c85784691e4e53727edc12d024a25e4ab786312ada03847ed90af0f6e51fc82d86cb0d9255c45058a150036283c9ed8a0d1e921f2aab8c3550e42087c1279448aadf) (ReplayFast.packedGroup 6 0xf0c02180f10c924d060cd811ea64715b42b785bb0c0d39565cf8b9d279244bc5cd879d160e1e6c3ce885b171e50ec59a87290d0e2b1c545932316d63fbca3086c32682552473e85c51caa209c4a489eb14021f9c02e86ae9cab2d6c6e08e5507922d229a0cb5b148e2a2c5638353084e10dc21784391c5e0f241c28207045e39544138083176a269c5eb83230b623c449a08aec9cab3b2479f8e5b08f63952991ca4715162b1c1a98daf0e321c6c506810124360ebc1e483cd1c5e2d24a688aed11b2552425f84c1038a171499154438e8a04929e4d12f0f3a4f22a12c5c520294f265ce8b9b163e1a1c59a8d931c0e171458383471f360ee4628904b158e40529e0cb35086a2c7a9c7c4230f821a9a985cb9f25bf526c47a517588a20b4420e512f86861cec6ed5007a61236761ad938e9ac703a447f49dd831e18d234fc6df252913565b0853b16e1133e30788968687049426a83430e2e1d4c4bc88e1099e4ee434f904d08be01c42d189a92abd1a7e16c904c899f1c5c3ce887514be1f321a1cb9f0d3e0d0c38c900709aa23a422f845d00e22774a21929d0b36129426749dd9156526ca3b8bf90d6a1b1c6b18e3a8d3f0d0c80384d5024a1ed438d87191156526c470897911d224a422f845d00e2185c2ea89dd0d6a1a7c47c847b225d27765fc86a3081a36721a1c34317351026253930a868713540928753200e526c1a18221045609ec14388e111d2117c03889dd22ea11ec20492df0d6a23e296fcbf900760ea28bacd1317f21ad436383ab1ac703b46d08b6a93bb36f42cf86ef13b90d0e26a81250ea625e4803884f0f6a297c8ba822503e623844748929084e117c1a180710c2e17542cd8d6308f64b065a48b99279a2c1a8bac75312f208c416c88e8a25f10948978f92a00f4bfc26a4d6386c210941868163002134b61b18d2c9a970d6c21144d5824a13546b187172582401c9dc8a0f17f245d46a5943f037a4e0a960c71706c2486415692df0b4616a43e6822500e2215c0ae943f1e4d401e6b1871709aa401c8ba94b10b56352c23d943f037a00449604d4ba2ea52c42d5869f0b463c9c6a59466a00f049426a8d63200e1c5c5fc93c1044a4ce29e0c1252772023c04688570f9a0a9499c53b98b5614343e585f929614b7e90c82ad040a16a43e6830910ad358e6b18b9e9cdb1a8c350815d2849358e26a8ddb1ac62fe4a3b4dbd8d461a840ae859f00e1367638d871911564ee49e04d638d6a358a670c1250ea5137e37d84df0df9160638085810dfd1356092879d25be13546ce8717296e443c9c18163094e3c9c3a98a8d94be4f2411844d599c24b7c38b910f0f3a049454683550ea608bc113825f09aa06f40dd8e9f06fe0eaa26ac6b50e2e443ca5b92630026003c46284d508f639b40ae845912b92a3638b910f296e2a343e687d110321a7c6de81bd06b610926dec6b51b7a498a807c00f201d338696f8d9d25be1c5c88794b70f361e740928ce10e2e1d4c52f87cd0fa22064779847b29693bce47a8ec9113a3bcaa5aca5f296a297c008823105b22f7a887c835221d33863cd8ce0a4f749ec11851a9802649cc8d454b78b5220cc3e554b582c64f2495b52dfa5be2e7aa4ed05108494b7e96f879b0f3a5274a5a412d892a04b2a5ad4230d6a2e3ca30c8f712762b1c5238b5b16d62c1c847853b1c865184692549d8d8e4b7aa30c1a31146189462b4ce19bb61c6438d8ce126fe5182a44c95b13460c8a96fc1250d462fe4350862d0c6a19dc32f905125be52245cf52dfa5be1d4c117822710a2167c50954898f361e74394942310b62e3c0668ac71516291c5ad8b6b160e52245768fef0a76010c877856f0b7646144ec89db138e146c1e1811d034a256c27c88270eb952662d28012a8ef1c6438d8a0ca8c34ee432e545d92ba108c18182b0a8a7076c1c854298b6e01c2a13cbcf11b15096038859f141950665638a8b148e411c5ce4ce1810a338401f53c985b210829dcc7190e3600ea986c01302c61aa2981c83f12114be65a6843f16454956a688b9ea487550459c517ba9362e7a881cb9f163e37dc5a44f3fa8321d8a779cb7116c231845ca4e01866e4c2416f4d63a84653ca68ac30506021e0a603c6d90dba004a602c5fb10a92f1636486cd00252b665c2840f963e3ea4583412d866213aa092c125025a103c28186752aa904b60928503025a1a82558c3d128a6345247ecb0316ae3ec45744391a61a1bf2096c1250a06005c207812d0d4e416ca2e42b58b8a2362096c6cb024a140c353840f0a0a07e4a7b905b025a0ad447e839114332e74a22943b1c5e23621c8c0171de6061403591e900320e441198b9f143251a21c8c6c900260cb41c848fd825a0494207850320b614140fc86a7002e47a47798185156224c436484eb0662004a1c8c3d109c90ad600c80170a061a9c779806b056a061482d91e90a3e0e4447e878b173e35aca3448fda8761ad442787b50d92004c47e832d09ca0a0418643918032005c28186a71de601ac15a818520b647a4364801307222ac6a1d89198d6a23f6a6d8b9e87230cc427584e510ea0c341c894b68afb213482b457591d21484981441b84262c2a207d4bb02490f862f685fb112d07e682d91772a2e004a092c12507c204b4207841b03f22fe4a138c07293251fc2be86311bb651dc86341f98aea)) (q (ReplayFast.packedGroup 6 0x4c24aa0c4932a81557609281f1188e1eca30cc7f10b46186429385d4aa830d6ca7e4fbd813a027c26242b38d46138c54a86351f7a0aca808c00f202117662ec875ca80753f474b9402aa573f5c474552199a650a2a8fc8350662125494284eaaa0748541aa94fd883e10740ae94aea9c73f3c76482e705e209b2a64c7e3088239f2a5ec3c906a6152c2a3937d1da2539a536c72314d952ee1208827014d52e62e28730a95f0a94038549f8fe24892a47c4431fda236a9dcc7e121e617046ef5337806e00d43b052258b461752616c317185948460f887b31c2a2e148f4cc471af7143c6bd8124936b0b344da4cd983b633628d4c92511d544be0d5818503b9429630e86670df541fe0768c869cd703b408f4d1392620f2430d888f0c2a4cec9be84e697e34df41d349dd808627021cfd3312826373a1a1c3bf07822b6a0f8c1f110160e7c5d481f128862d445f887170fea0d0c3a98b3d040e27746948b2697e30e7c5cf4a9581c218d24eecbf120990e7ea2181f1152a1fd438b8753225e0e7c110822b258a168c82689dd00e10e7e1cf8ef297e30b643fa8717044e3f5c2d192c4952b07c454a880b9252202a193c32716212a56897839f0aff516c2bf4a9198c22daa1cfc51903e3510c1cf907f03e20d4c1e58fa5173d07c689781f1073e2e7c5938bab0e2e2cf4a218e070faa4ee4852439fa8862fc4548839f06a60f2c7d2439f873e2a445c9944303e22e9c8978b391742206c5f88b231a262a545b78acf1526293ca2088f51fde40dc7358fdb886a39f2735c7170faa1f7c3ee875317ae08841158171266e4b12689c3d11b822d3254aca9117e21c5c1cf8b9303e22e8440d912f1672510447a8dc111e611ec5a686b51da2138c7358a951fb65472548cbf10e2e0e7c0f8912f167200a4591835317262e8440d944111ea370423d8b4d07921d1c5484bf197360e7e689839f06a644bca2081f1288641fc1e58bf11f4b08b438b8fa50ea52fc61168dcf084e5234a21949b25be370423d8b9d169223643ea87530e321c6ca8d8bf0a0ff07c4779d0cb0f69395607c803a9c930d4c3a983890e321c6cab04a9195220e92689d12f073e301e9f98b348e8f1d1c3fb921095631c3c3ae439fa1960e7a548d1492972095ca57439fa25e07c41cf87b51caa098438b94412886301c5488ab1152e2b4c5ca8b6117462dc440d8fef24492a4647a8a91068e3fa2558d443225e07c41cf87b51caa301c38b9441156223cc7f48347086a381c3ea8753040e42841bc4ab188f6098438b86b511e2138c7248e0713861f541d787530d421a8c110822b0b462ac46894e49954e29ac58e8b151c922c5a603c717288222b41a28a9108f6120473585ab0a1a1a8432986b5180e444c8cb4e6b86ba548483f49c39c0e270c6104e558e2e510459b8b33103623cc35a88ad06ba0d7c27189ee9c931b049124ab182b601c2548c8f51fd2392421a8e070faa2a421cfd12f03e251044279469166a39541d7839f0f46526c779847b09022c7c5ce94f316920d1c21a8e070d6a1f54a2186a10d460514202829515621d4ca3b80c517e12ac6110827b050a471c18681b3018a4e7c2d28d12873f44bc0f8944128d22cd472a839f164a0eec8b38af2873f44bc0f8944128d22cd472a83af0f46526c4279443291e11ec240949f29e63b4435a94770d421a8ca818ab1010a05143ea88d5068a0d74689865d080a1d4c2d2839f02060a54142830d23512ac623d8e3b02060404351927723d206145588b489cab526c47a847b1b8223cc35a9443163e2e745a48e0718421f54103875328ee30bc5f841f1a25e510c72a87170fda07c47358753045e52ea735cbab167a1e743f6871728862c9c1a384350ea62ea45878b27077239aa0f8d44303e239543f687170ea608bc89794bb844e4b14a4bc5a3213601c29f9c7171b5d4d060458a1d011a0f249cf509b81d218d20f8d12f288239543f6879d03e2426c5d353239292277c991509b96462ce41a3843516161c5c0278a90a04b060484d4a91a92e0ffa0f8d12f1caa1fb438b94b70f361e74a2181f0938306949a041f1a8821a1c0f889c115222b0c5218b95160a2c746c98e0707723dd42e2952c95231c5c3438a9114ce2a8c5868afd15ee2bfc21a8d93068e3fbc91288190f9a0a54a33840511e240dc0bb8e43048e4092912c53b1de631843b1848709124892548c71715224fcaa5cc1fb2291519e21a834707fd4fce779847b091212040278aa7144e2c545898b170a7631847f78e5b0ec61c3c076823b1f060eac077937f87a62b724e0c717145629bc5558b3b16562ccc57c8b11165a2a441dc8fef0a76318472d8ec911e61d8c452870f034a09047c18083015a27041ba843f091507c6a2086870c724dfc54b8ad3172a2cec5868b61164a07c41dc916715e6010c47a88f71956209c4b2917127e54dfe343937f15862c1458e8b330772459c6c98e071eea51862e294dea6ff18e4a2087170d0e519c36391672972518440c87cb0b5602149bf865d020651ac01d54b995ee2b6c21a834707764ef41ba546191ea013ca308b14a96b0ee41e18adca8c3121c244804f154e29ac56e804328c223caa33c71715222c4457c83b91656510447988f5034e2aac53786390d0e459c56f8043204651864b28c7f0a7215ba811c24120452a4640c8a90a793) (ReplayFast.packedGroup 6 0x8ec23d81a30756471c0418bb5075e0f2c5a489a717ae2c7c881843f146705f4560497591061ea40f894ac8def1f8c39982c51cf9043e1ae8ac88173220c05c888b174e23140878b3911e623dc4ea881908f65672087c8830f5202e45af8b9303e2525c4458b892156426c5918ba7118a1c2449d8acf152623cc47b8819104e11ec31686f7169a12144aa89e7174e23143438d3f1a423b2c35787d502e24e94a8180708173222c0f888830f52216c05c8b8b118a2d5c5c18a83157e28fca568b670a76390c07690c311ee24ec692908f104e11ec0d193231146229c312895512be1d8449e897504760784805810b02260eac1bb83cb163502e605c9441111623dc23d88f3103228cc0f888830f5252b4a9f810f2b36534aa9fc47b2b364bda087d49711ee11ec479881904c2216c34387091a1e4cdca4f8d7b2a7e566c9dc893b11e623dc17a95892af63f0c0878b28ab132c444ea8b12aa7f18b431a80e919a601c41599503866a3542a56c469215e3eb29c7c163296d043e1da94ac817328cc44581f11106525c84d87a921563eb4a4b810f172a02e444f94e881732c945698a9714a6216c47988f712762064413847b0c5a197c33b86f716e22bcc5a7853b1c860eec2428643264602e44af908f0216472c49e410f8f5242aca4b826110b61a1c46288f311ee206423d82f50c5a197c33b86f7021e2b0c5438a43163a2da45758b471f860eec6908ecb0b8a4054a568e89114e3312087c8c511e623dc17a949710b61c2449d93b91a1e527c0878fc3271d527e050809b156e14ec2b7538f88f62314a0594970d0e0d6ca7e84271cfa236c3ea901502e201c4ac4906f2a7e2892087c709266e11ec1308aa7162e2b7429d8e431a0203b40d1823b01064c8c8e3835b134e044c0878b1329fa53242138ac0a157049485790ab19a5426e502909a9467222c44187a916c24e3ca4f8b15165623145ac8ab314ee28cc49d957aa93f1ea4462949ea71f220c445938f0f522c545b088c516b21c24a4b93b91af63f0ca815521a61253f2a81cb1516c223145598a771466098442d8687127623cc47b8819104e11ec316867715c60eeca568b3f0def0ce4498930909d61bdc0ec9520a95b231421f94aca71f2814a4b909baa064a94038841921364e3c092559d969a566e1e883390f52525c49884ed09ce07640e981db00e2548402682d90c2a0a241288f14aaf70d1c21a93b91b26443447b90371ea2266c0c0817706f2083480f54ad9a42121480a93b7810605f49db549f9656525c4ea88f7167e11ec19c83dd12624cec27354978fe20494a4f488b91162e6c4458ba70d6a525c59194ad167255ec35184e30d42168c038815702b6284ca5b87d51c0d55ee0f886b52af552b635a93390fe64e92a4bc6b511061ea40f894ad0d4251fca4b54ad91061ad4a5681f12af71fccac354ad940a4ce2969c8191b8136f60538a9185e223d2502c7f32959222e0f88a05170a28145ce8a0503e2222c4414a4588ae08a41aa83849117508c70a86b50f5235ec4458a45102a17343504a458faa39f43998207148a566c9e04a4580de4cc2445cd7b0f521a1c6de8a91148a1ea45638a8b148e2e3c5ad8b35163e443444583392af62d22522d09b00e218d40738a45061e0ce45a494d1265e38bc25f510d8fc610dc73e4a45952a1ad43d48a45043e4b4c5064a918f5235ec6de8687056e0cd4ace888b971e2d6c59a8b1f1b260d1c21a93b9148e2a2c5638a912af640544458b49209605dc1d783bb08022bb423d910cab3b08a45225599966a34d45a44a4596b62e3ca39804d0c5a197c5b5853b1a0208ec5224dbd8d6a1a1c5c78b5b2b321a8c5fc86a11b7a05740b18a0d00e217242cd8011065e092cace8b1f1f862a465238a8b158e1ad4abd8b49126250e437d88190cbe2a42acec21f0c6a039c0268a44ab335664acdcb8f16b64ee45548b1f148e2a2c563833500d60adc35a82610d0e55ec5fc8b4908a224c488580eb15da18bc1dd865f16d61b04361853b12be256c6808993129e111c8ac8244ab33115cacbc2291b9d28165028cd30d6a07c444187a90d461a84acac1872b2742bc31a4a05940a049435a95918d461a842d188510c69563e7e1894ea96f1c94a5b958d802220d4a35558b92623152502ca050d6a07c4ac355898e4616ac2868d591ca5561e03786a309c654fca2c92cea2170fa488555838e4616ac530557f9666326c5a34e019262074c62a4a058d6a28143f99338940b07c450286b51c0155ce2d192189c03443c5fc86a3281627d40b19572940b07c444186b5221e1ea434386a328162fe499c815d02c60adca56957313ee00bc00e8a05141600e450a8e012af62872700d4ad066a0a94092949f12621144700828709de076c07592ceaaf723143848ecb076a34843f09015291e23c40d384830eba31842f08964aaeb11ec212510f8e4616aca5b910f26194a961aa92a500e150361b0940caae71c948878010a93f186ca4f54ad88ae0cd4152822905bd4e3e1aa9215271d4e96a568bf9274a20cc41a900f2adb058c35153a59d36284c39193a4a95b129c252900f0b5220cca5687ceaad704946234e9b8e4a0d8474d5563a43235fcab0c5a32611557641285410eb950f625384a5201d4846151943c910707c43d992112aba22044418cd30ce61c140c58630aabf))) (q (q (ReplayFast.packedGroup 6 0x2e47cb4cdd967a10a4a5049f7a4923c1a2c0c8e511c2116c7eb85d30b9a12dea7b863480cb27dc0f880b90f5e1eb46f68b89170a2e0c5c3881b19ba2c6c2c084b7168a24a46bd87d5110e019443381d9061e37926bdc929024a4d2c9c544b795d20eec5c18b871036370459890490faa221c3fe85871f96219c0ae93390d6a1bcc47988f90322228425b93e28b032e1c5c1881b00921a042c08b451b822cc482487fb110e1ff42c381d71af54126092934b260d33769d291d1254a2cc4a6a915a93ef27dc66e8b9a9f97161c4724cdd93ee2e4c05c8ba11036478466e8ded03e21eb47e588870ce618c462391d120a2037c28e8b4d0d46284c35a8dc111f22ce423d8f269f9737b44fb8b9301722e840f887ad024a4d2c47491d1260a50345a649f7a8a62e3c8f09453017207c43d68ded2a7e221c3ea86730c62311c8e89049031e062c06f851d1f9648dc4fb557ba0a24fa2aa0cb1107762b7a696c2a51a5933760f880b90f5e1eb46f6858119b953f64668f2e8b030fa4024892903b61a0467285810d921b349f6927299bb55045c781f101721eb434094fd0f5e55045cc949b009237b45a48cdd1b82185c9828b34a9fb5504abd8b8f0faa02e4aa094fd1731503640d940caaf723a46f6556b85b20b5414455419bda07c405c87ad0d0254fc4b1c963110d54fe0f880b92ad61eb27e5cb47163a4bdc59983b508520d1c4668375019a3f2c0c854fd83e202e43d686810f5e012440d88650bfe33726bdd3390d921b341eb94fc99bb1c2440d8d7b19b953f60a0927306b61294a7e54b3910e23a2a3dcb47076a2c72a06cdc1167147866f691e1258f119488b51e19bda07c405c87af23c2526c963845b28b651ea963ce15281947860f880b90f5e1eb46f693a500da54ac3ea92a5258e081c10f8733183e227497b88f70d6a138c351815b23c14b1e2368dcea54b01b4a95806b06aa500c952933906060ab436486cd258d503647487d51542373a9d2c887024a23a495e8fd711be4d2e30b922487c70f8c47451e988b625e41f1c3e301c6221a801ca612671380639282ad281937b605c8ded03e22e347008b969f2f47a43d64ded817207c48018b8717062e2c40d88c511e6400c0f880b90f5e1eb46f68b8b118a2e0c5c3881b15062afc51f86b526964e9433986a320a218bc09287d511ae3e5c73e53a59716206c764847b07d21a0402481db0286050435a93a501ca01c419984e50d464c240d99458a697400c0f880b90f5a37b433993a5188e18c4a1a851d01c227d2801cded017207c43d687af28a6400c9a58b1d172a23145c887d714862b0c34388d71cfa3f0c70388f3005a23dc21381831666206423d8e9b0ce640542d894fd0c5a0d8c28e94b2a69707c405c87af1bda0f74a2987ad172a2e443eb8e7d084e311c1a981250a4e540440b5003972a2e4425a82610d0e4d2c5b486c30d8223143eb8a43150e2b0c46b8e7d03063e5c411895b13462784357806120054d2e5ca88c517221f5c5218a871586235c73e84271f2e526c9a58b1d08d2381c2d1954116653e5e0c188c510ce219476482c1197216f47cb534b972a2e443eb88ef0cce18e435a8a8715861a1c411934aa9b31bf42bd8c46a8a702e40f88e019c021eb29d2c527188d4d2e4b2819328a5443e1568204a1f71c941024ded817224cc0f887ad221e1ad49a590fb1c022e1c6f68b8aa69719cca3986310c5a03a42bd8ffca21f536462350fb97222e0c5ca8b1d21f62d1a881c3b515b942ae0c5818d070d35165b6856316e102e605c910f124a4e92441ce0f11c10ace05980d2817302e444182b31a8a1b2436693830f522d8c5cb86c716e614ec35a864901da444a6a2c88301720acc36486cd27060cbc3d48b63172e1b1c5b9853b17522eac35a81f1171a1c245a890c31af6349440c88a71a8a2c9c831843f27c93516a39862d009a35443ea83cb1a89380638491e88567380460682b29ccf19ec8cd4e0181724d2c59e8bab1dda0acc0f88b8d175224c48ff87b316c638045938e6722062bd2733c347086a2e5c3848a9b14ae2b5c1dd88a91af634fc97a8db71a5e30841ba894f041a033449b862f0c46197c5b94e019c0242ac5cf4d45972e1c243998e671a89380649883dd06723804ac584e703b20d4c24d9501070e4e0c03894590b361a929a5c0b905662e7c5fc953f09c64c2450787f12ae50ace05c82b31bf22e7a887c8e5110223a2159c0b903e22e345cb8bab2af6109c5cf910f1dda504c23888d90faa138c350812526960acc31a8a9510321f1c3e18383141e08149c7c23b014d443e5cf93390fe6443c5fc86a3271e283aabdc0b917562d440f8957b167a34d43ea8b9f024a561cac8557b81722e7ca9fcbf909c6283c15683611afe108c0da815d19a652daa81c361084552f6181841ea95b04942ea5497866220d49425453a97a19529f0c8e5274b01a44708c6d1c1e06249f051038cee514a855d4970d464c2499d818908ee334cac34d0fa612125427546f787ba08a414440b99a1e02e437b86b525fe516c60694da8def1bdc05c509b859e23a2687cdf901712b261e8810f1da254724bac429076a12fa445cb2d068e2c5a37bc9251c8d02e60f8885b11061ea444580b912ea2e745c28b8f284638541308b5b12762dac29d8e4301da00cc9dc8d0f0dee527c5548d0111ee) (ReplayFast.packedGroup 6 0x38a678a92731c5158b683782b0ac570f64763562986b60e92558c53f1561589e287856cac4b1c1c6ed56238dc2588625689069aab0d6c6aa515d862a219a6d6d15d06c605948a347ab8d0a1eac6d6530d8b564c328aec8490556457439185ab0fa5587e29f8516ac3b23dc479847b10323a6ab0dcd4516cd58666699438ac2f23244668baaac2b53d45a250738e2e41cab09d3f32b7158461af8104ac1f24c419887ed106a224a9d8c3d727613f1633f8fc49f3b3e745c6560d8faa3b2a48ac4af1229582e3d28c44922b245441f89049417003c0098011141558269348aecac0f0b5444b525d866608ac92e553daa7a21248074ead8d02187475655bb88fe51d2781c7f51e055006939940089b3248c26c473b8e7a1ceaa41c6dd29054e76257939ca78706f49e14edf88c63b7a5eec36117b945ee42d917aa56b0d7c95a522188b24882926c92526514776420891712061b2c38e86d5120a06f46748783249a0c0c3e9943f0b9a4aea80cd11b2031402605090089dfb027c8ee4e51a236394220bcefd082d500678a94009b671b046d9404f91da013a26cc67509b11cee38a873aa98b0f24add5489813e5222a2ec35528b9525e04894c4a73b21349ce5369a4e64da29e1c09127854a163799284a4af1b8c92b4edf80d63b7a5eec2ad17b941561aa905498a70d9462942438e22090a876c01321d951263799496a683023c9a0539986c2512209ed39902794a3e498928ea5cf12a4973515d90924572ad6c6d72b591bde19986f6a2f71d5c8bd5451868e5142b02c65f29fd32de4648cb6a83f0d5ca0f532d8dae4cb29f6c3d127d94ace38d92b29baf0ee46eb522186a64882794c25d1e513be63928ef89e0f24747834cc38792330a326c5f70c994d4e1ab9352a573025495c4c498e2a3122a20c9291edd4e164769440920324049c251f58a0647d2b01cbd7129e2ed41218936a4bb0fa492e5601813a027c26355ff8fea3f7aafec10f049a12bc19f4243903e090c3af55fb903e455c3af55f9903a2ed2afbc0af203d57d62e68810abe70e4c45655f1845a373a69ec6251a79484e1139212abdf24ac56255e98d0657a2af6c43f06e942063419080abd7211c5a455e987de230aaf3d51723ca1f42af2d5a5168d578e48b88b8abc306b40ee55df913622643f98858abb30d1c58f5225a44a54aa05fc0bf2bb25776a2195c6abb713a4277849b0679576605f95d9188e15ec45886a303563c6aaecc0bf2b8e3c6c857905aabaf574468355d5a8c62e92ae9c029163557465d1881b1755573e5c3881b1719543e049950eab9b2d846df8b709ddf2e8c5c58b611756342c5b84e49971651b460f473f8e363bba39dc73f0e763922ae5c80d2b930494ae3c6750c59519600894648bd317a42e4861eab8b546c54055c385a60b541c555c181da191aadfc5a30d41554eaa98b3ca717003c9c55553aaa62cdaaa7d54f166556f61db8e0aab770d4c9be94e6ab730f3c77883532a9a22b490d87232a3556de16982d909d53eceac38908817f02fc7d98b9aab6b1c3c49e553da78a54f448540bf80ca56bc05f55b3988223a43a982d908dd56c6116948cab5f244472354eb88d6565aa6cc4af121552e682686a305b206240385477a056493c69492c2933f12fc26082e3032a267a960c10324e537862e094b88d3f2c6c3848b1c817f3ecc5ce80650d3e4b04a6c8fb3017e56ac6f05265879a04126f0cc2f06a636bc38c86a10bea53aca0985ae817f4b04a6c869f017e3ecca218065166a56ac617915b0faa1a8435185f524ca496ca3b88ad0ea60d746f0806b046151de45587190e363e4a960c69f017e3ecc0328903123e242c23d8e2f258102fe7d980bf17393f462fa8852817f1a7c7d995af185e02fc7d994d900ca510c59a8daf2b562c7c8ad87d50ea6081c6948b48985f024c0488852817f536434f8fb328ee1cfc45595af185e52341e580bf28b20e9c35485f524c930bea6c8fb328ee2cd4455943b1fa211ec6178e3aab5f5364a2180652b0e242a7e8cb1f1fa232daad6c91f23dd56ae48f8ce69f67536434f8fb2ab234adc350550583ae1bf27d9d44321961ed4ac8822b1f6551aea35950501193e961ee8fa4a54b241c18592a4ab5310a41ba55a7a78a12bc93155a58fae34d2ad1cbc9059e11d2ad0d23511ae236c93c87d7085e2d2a876c00f002243b44fa54d98d3e1eb435186731e3606aca6c559f86661392acdd4590c5d4d2e5ca8b1d1c0e2cca783c83f0942242234fc69f0d96019234fcf0700ca1b2c032869f22d93e5e0d58185298d1a7e032934b1f2e510cacd84b1095e1a7c5f7559da05610d4961559b90621fb4a9f54eb8e7e53ac35154679192519aac3c6a30c6a06d4a2c553f8e2e50fc3e691e50ea5400e2d49002aa7b12bc80754a1907e49ca9d2c35b2749514e23d8908a81b0ee454453e39586527c559534b80ca4d2c3658deca74b12a49a192dca717004400989f4a69701943658f970d4647fc35090af0c6a51640da81ab2a7a2422952c4b124c547864e08043064145860ec8700a2bb12ac74d808ca2b748ec8b04f1b9e36412635194590c6907e639185ab03f13e5e48d80649e0f01946f6c4a922d935ee418915c943b27bc64d8a1c9a5b246c41886cb120507c640f80a705ca219a05cc2a51a5a2f44507406580ca07c45c68b970e12)) (q (ReplayFast.packedGroup 6 0x51fc8244fd1836a242a69ecd3d11513ece3fe95789f2f36b47144a25879a0e9a50cc18f1be1049e36580c90d420214b028126895719dc83341278d9656ac2be8b9b0d961a84ad780c90d0e049c25594731432246c51286151c22561c4834e6d97062d5c6308b66943350ec5ce8b8f148e2b1c5b58b5b17322d24717932f15da236485f95430fba36bc80a87072026217c63044ab824e1b2c35086a30956246c51286151c223ecc41f8f970dfe19dc85344ab8d9656bc0938687095619dc59a8b9d28762b1c5cc8b1f16924cbc85f8e072a861f74a6f44ab8c625564316412781921b2c255812706aa1a8450c84571fa1286636586a302ba058c350958500e239b431a859b288e004450c838120a53f465f992d11fa112ae35181630d42246c512861b0c2a16bca4c84ab2605289648d86a328421c0433b912e824f15f436586a30d42058c1ad8bf3095217d4a67925b074a28941d683f1024e18be33b862e9cd714c42b28e6a9ef7058c7144f1b971e2dac5ad8dbf170939a638d82250e9d37c6620807111d20b643a74be588262f944744c13876a57b2562c33505260b6c44a4a1986c20044153944708392836274953109d91b6e7258f7a81d73f6447240c9819203ac50686db143239d438e8bc70d46561c0da94432d15286607580c90db639d4506947f29ae1a8c32f81b92b352836420871d0db65a9c8018bfd26d126a65c58b2522122c32075c0c90db6535c3519605018a06cc2ab8555182600fc4d494471cd1032606486cb0d462f1c2718e75036a1564674925281931b2c06480eb0e2a22b450c95af141a1a8250cc8371be1283638a96831c221d34b19965c81d71b2c56295af0d4242bcac3890712362862064ca0d28861c5445686cb158a1a8c06490490c6a18b40ab86771ad603aa506c6cb158a283441b916d120622040929586941b15f43658ac50d421a8cad78f1b141a286648f8a18a30334d45a24a0d8f6e5abc48189070eca06d40078a0c9e37024478d51739e1244d65de8e0716513c2659d9475169d2ee638f8bb900252836a4c8a0d1e12093c4259134950b1c542929237150a22b2562c6cb2d4e2fcc425956d1c512a161b1803c916f4c2420e457d8afa19e456287932bc515f6562857d0db6305c93f85570aaa22dc4d48beb073a39d24d4c6a10b5e1a8c0369276916f2b1436d927f0aaa198ca048bf91ab5094e12987808dc303847a446df950a3d222becac52d6246041ec83cf0afa1c543c3906d116e00f22bed181158a571c85789a928fe1b7c370946f0afa01b43539555298e22d4b59457d8a5e25c42be9172935342bc56296b11bb61c7ca3f86df0dc226a40468e28ad6712bc98956b186ba503a562c9171589588e5a78b0d17162cec53a8b24aaa346c41d6520f87622b6a8b9c6df0dc2004a4cfc1e3015e267a88cc7f90e9d431e33e919a998f19e46634ac5958a49a48639623095245cc71450c7958a44643658903017e22ec1c795510d41391e85787cf215e150c3e94ac5a18e1b7c48384a9218e1b7c72389030bea1aa40a2890708f602fc5628b35173a32dc58f50c7ab8e1b2c9074e0d9c1a18b245bc5251f0222dc31645818b02239470690c70c695abe36f8cf2a3f321148fc56ad8faa1d34a2256ab908a1f4a784c019002215644268f08ad533c5401f925314195a9e25592aaad4b09743c056a3981226a2622c78d18895a86048808b06c658b268bcd1700215a7e2fb85fb0ef15a7646d87d7289958b6b168424ad370bfc17d877aad331ba437788b8ad2f0c04182877aad2b0a943f987ccad2715cc37e4ec180da3b02b48c5a910863042b47c2a108455a362a9850cad175a146748c0f0ef55a261858854988b24b4622403d807a00fc3bf4bb98aa62ee2b24c01300225922b43c0950126526435056858efe496c3bc56838bea17c43bc56818ef617e43bf567f895a12ac714567da61213a26aad67d24e63552af4c92b0f4e57a2b3ec3d924e14f7e9ef967b99a61f3ab3cc2f9083959deb2d8af2aceb06bc38154f5a9ea2d1a724ce49172959ce30886fc9cff39fc4075671855633fab37d1b1084959b616a82cb084159ae19d82cb05aa1072b34c92b1c49599e16d8236accb2cc45998b3d166e158c59d566383b20642b30c717054a3ee43e8565f8d0644043d888b89aab0d6c1ec8d5519d20e9ab2ed6570e9a1734038561bac362da2b2dcaeb15de158c5745615ac2a2d1ab2cd1710981595e3a882db0e993bbe7778b94a61b4c340b18bf91e4e022a986c09101264c32b2ac3ef1d8d3af649188e511c2492422f93050ba2302438086fb1d7a1a0c0ee56538932241ab28c4a9120d54366bb950cac9f2e943eb8b8ca5132c745938b2525122c6ab26c06d00d6205a5ecca4715162b1c5ec564b947e2a0c55f8bd8ac9300fc01d865cac8f08e4785564581fa0f6cb1b8f76a73f12cc9cf5643865e094414852378e3648daa5ed4bd084541a61b0906897b70f9c5ed5641985233a464f4e5f87b2397a732c3d91cc939ae735865ca9071b6436e8011290549c61ad84a524e158fe47485d5260958f632a80850d4158ee16e8478992303f4648563985b248327e5cfcb11c158de67483a8ac6b00ec01e83a8ac1724b4b054e6d97f239b2605cc0b102d58ce036806b102558c638b8355044e443a507c9a9141d58be3a981250e9d) (ReplayFast.packedGroup 6 0x1e443be4c29941649446148e7b1e7130a6928875911da004c008800f004e3c5403289f724c623146149465067227ca614c81b11ea11eca8e49f387a20a423acd70b14421d649c18a29249e00440078013273e006c9398f1523c637044f7835b075a11ec8bf88f511f227a446286b51d7a28523acc675122e004c008800f0eb251e44f94759ae1628840648f390c42245c514924f0022003c009939f003600e400e92731e2a51ac9288e29185227bc81588cf068e0ec453a938b1f8a1cdc50589fb008635843ac88a8ab77233c0a595ba8eb30ec4214870f0eb25c546db8f830353052c0e1847f0d7603c40d457158a761adc861571391965c4635c8d78ae1f3ecc99c546b802651aab86c49f07555c2e33493a58026003c0088d5aa73f28a49398f15185240ac0088013001e00e400e802f249e4e7c4fd83b3125619d471288b920221e644fa93a527065c2c1ad92ff075a498c23d9046ae17493c0098011001e5c2a9d2c0130022003c9d2970b94ea27bab84c79918e558d60348beea73f0f6c60e80130022003cb1a835b273d04ee07281d702755c1e63a82dd23b15c1630b8ee68b0b18742c25703876a531a75ac9271d695c0650a96ffa3a22fbab7ed2ff13dd30660dd8c190209569e48189050daa569aa74c6b50da253a2667c667199d5bee33b8ff494e329c404b8288adf331b407490e6a5b70d4c96d52b58ca606ecb4252b3914e0eec1ba438f872a0e3c23d8d2908520d1c10383ff06ea0a5406693870e42081201ecbad0aaa09543c587152d0254f495a803d06ba393495992c0adef0f745224a0f83f2283ab7acd7b16f15bce55d80c915ad5bc69799272addf1f5473e55ef8f1a57bab76c6d3182d5bae3159386ac6f1b4437d4e4587b63e2465980fd1b0a0d742fb8e452c6d5a3e1288aaca4df41bc937841eab07232c5bc550186c25a3a6acd50100e1337e3318cdf182d29b65368d592b0502263ec8088add319d46e556e7845e01c2b72c1f31ec15b8e12a8c32adc314d429c8bb6adbf1e5445d56dd8a4e18dab6dc291051e0ccc11b56d98e2a33ec5d6849d181d5b5e0648064adab0254048832d052233a427253d7a6764f5c03856d3ac362dcab68c21f049a0a3a314c62911515b3e1dd834b245d5b3649796cb977a2d42b64c2072bce1c1c39a56c791c2174438256c58bde17ec38156c38cea03a41e78c8119161d2431b56c186760be417e841cad7f0fbc89c56bd86aa0e1c90b80e924eb0b6c038509191564242641cc8324ea49fab5dcb2f1c0e2c620fec1fd11565a043bd88450f72416c0084ed98caa196437186e5018e00ec93988491db15ae642388410ab54896315818720a2221c91256b7924a47fa4fbc92913ed5ad61098b849d8b1fcc7628892ad6708bc3a7546580265192a63d2731e2a531a827c78b209d5abe57d83c315c138e64778e3910c95aa68048e02acbb089c3a75485a90a3a3ab24c84d120558ce28385589f2f1a8c350800f1f2e16baad7d3732339200e4018894ab371c543c28778ab23003cb24558782a2078c202558589624ecc0079634aaf32d241da8b1eaacf1c8454042cd859a0ac2aa1c2072c5d28961a98a24aa7b09549e74a2581f62892a98c721049e5a02a89c5370bcd537e1628732a9b32f8c1158070a9af262410b526586a60e9493283aca62b1c5498a54c7a05631a48085499903e029aa3fcf1524a62fbaa35c00f00225aa2a30c427279936d60198db499c31fd467095fe978f139c276930926760b740c684768db71c1c6d742538f2e094a365c8e50db62382064c0c9178e1b2c48d91fea88f0cdc449503182b640c2695cd2b051950ee08f8a9ea5e313ac09984e6a2db0954978506785622f82801c4af04ae0d741d64dad954e3d4c5514bc78d9603243518673178e03043184bc7a0ce1b2c35180c9219656bc5e384e31b5a400c287916d011641ac833516d9e2a004401f92532acd36b604888491b5a0234392916ca8432124a6c5303809241f2968cb0d0fae2c220b3c0711f66059a903cb8b1a0e2e526d6c0911b5a059a8b6c06d00d62a6440b85ab2a2542a625793b4a0cf032436586730d46432cad786a1101a400c7088125012618442f886fb0dfa162c48f818503ba04c43185003988e03227e8cc2f1fa13afe1f48ebe9f2f01b42cf808b02cd3dee11392069a5b2e8c5908435166d284e2a4850c824f1e5c14540c9824e34b4064457d85f247920b0c4a110922422064c0c90d963dec05f9003024e15f450981611f2d284e09386cb178e15f4801953c82c3138c35086a30b46055c0b080711f7239a450950038d96049c80188312281400e7cb900327e6049a801cf97024e1b2c27186a301923dec05f90032b2205843fc8e690115400e06486cb1ef602fc0938f970e2e1a845e395af0d4651643188677200621243dc9263258640ac4fd874f0776414e1038c20a0071b2c3508f7b0d46516431886771f2e439c06495af024e2f1c2d184e30d0e400c9f19053001e0044961902b13f6006c8608d931c0e0eeca3050538e2e51ac7dc815b20ca0232801c71724c651ac7dc815b20ca28527bdc6cb024e2f1c3518dad1ef53e5e09386cb09c61a8c7cb816101163bc48014d0396c22dc46818b8aa0071b2c0938bc70d42168c30f86a31f2e06ac37e867728fe42a27cbc6cb2006049c5e38f96a007)))) (q (q (q (ReplayFast.packedGroup 6 0x44009800f007e0074a3f92508037007492880110026003c01f92731e2a00bc93188c50036009c40c8feb17dd006e00d8c57249d006e3ac801b2022004c008800f13de019423d804f268240aa032c013001e00440179263118a0074928803f11ea23dc40c86b526d2288435c89e9153a0074928801300221c747cb402f805e5bfc927403986ee0dcc0bf82c9225500be5f7801d24a2003c78a8011002600fc01788191fd500be5f784b524e6004c0088f15001e009c6e08ebd119627bc35a970f13d1009e6e088f501e627ba00ec0130022003c9398f1506fa4e0c3be924f21da004c007801106fa4e0c00e88cd13de232c4f488c5142a2fbc7d98fcb26721ad447c89252a690076009800f00221d641be93830eae00fc0138cd111ee51948f18a2122fe27a4032801d0a76282a00ec75706fa1d64007801100264e0c66888f723c628848bf89e900ca519401f802714160df49c18759201e006c808877d249e0efc47a88271956004c008800f005e00e447b8cd123c628843618bef22fe27a435a8027003a49cc6ad89fb0d4651cc33b86a1205604ec2d1904702ce28526adc04326451df6007801300221df4b804c57a4e63c5462b4c69927620942f08762926b22941a4834b127a3e0c4af88270ebd1df6009800f00221df43ac900f003640441be9383118a00e400e92731e2a531481583b9126a229462b89ef2b3a013c9908cb71eea364c703837502e6509262bc4931bfd24d645494fd068a27bc24983ac8efb228c00d901106fa4e0c46280130022003c01c801d0efa28847f786250c4624d4361863b18ad24d63ab837d0eb2003c00880130efa288431089e900ca188c3129383003640444628fef114600fc01c8027003a35e447b9465126a282e50589f58ce6422a49ac53b1c861d840d18f828efb0044009800f0cbe356a1bed27301923ce41be8621190a28821bec37d00260044007877d13ea1c240648f39274a40ac70488a9119e31a23bec77d06fb498c7148759201e032479c801b2022004c008800f0072007401792731e2a27bc6428a210c4230dc49a86ab0d5a0df492783bf085e46bc932835308f6561425f84c1185a0f34188894f13f6070c4ad51af8026003c00889ef249e10bc3ac900f003640441df80c91e72231c01c801d005e40aca3b8e0923923dd410488a913321c3c50ecf45203d0df60648f39126a1ab43558013001e00444f788c70036404401c801d005e49cc78a837d1a0a5c34815959d07a638247ba8c2106ea27ec45489530412033cada49358026003c00889ef24e6364c50e8d0520551df64888f6f17dd0df61d7970c80370044009800f007e3c5400d938b185249448d7837d28d61df49278fc52706004c008800f1c121d64807915506ca032479c8261005e4e7c3108e2913de51dc467842928ea22a41ba80af12694e7e7e2939f270530a63c58c28a8d71df492782610eb25c0c807401b86fa3f149c180c91e721df492782610eb2403c0098011001e006c93194c7118e00e400e802f076a38248aa8d21087e2ef4a4786ab06e643944a98109841a189c454401b9f8a4e0c63a8fc52706004c008800f2a3a38243be924f0eb2403c1da836528d6006c394837d01923ce401f8039004e00749398f15084e4bac8f98375097e13041b98289062a08341eb89fb1b6e04240e18e29122232143658a2124a6188432390dd24a154768158fc527064e9648893a4a8d73f149c1890f2c694e9695e8bee86fb3f149c1837d273f28849398c8498d338a44f7437d802600440078c69142a11ec9398f1506fa0eb2634cfc52706032479c862108f61df492782610eb2403c0098011001e00bc9398f15118e4e7c4f7842f1a6a0eac63494c7075e0f5ca3b8e0913f60b1c4548db728d624d4928539f9f8a38a49c151c9918e00e400e8d211c1210fc5de86ad0d560dcc163894e9f8b1df492780130022003c9398f1521da3f124f0c9e10b8a1aba6d8c6210d723c846d886429f8b004c008800f005e007401c8759201e1df49278fc524c654ec8d7c261298d3f163be924f24e6004c0088f15001e3f14876c47b090237fc4f74fc58022003c0098fc500361df4927803f1e2a43b45f78feb24a2206c75e88f51b821ad446589ef13d20d6c8d78e97267146be47684b30022004c007803f1e2a3fac928881b1d7a1ad48d788e90ffa4ce2876c011001e004c7e2877d249e23b440c885510ae370438e8ddb13dd3f163be924f0026004400791c91f8a206487651c989025bf27e2c759201e1df492788ed1f8a2fbc3f7924d20560ed48e48f39119645fc47b8a2123c71ad4ac851c9924a01944758893084e462a876d24f002600440078dc12df93f160088013001e00fc78a8fc49d7b23b49398f152a7203cc47c477d8efa288432f877d274a28826d2c61d0f52162a3bed2731e2a1df48e4938298531c543bf477d8026004400797011852158447680110026003c01f8f1511a2231475e8da50f2e1e0440c88f30d6a1b0c360877d10aa2f2e49891fe8efb004c008800f13ea231401f8039005e3c543be801b21da365c43288670b7a181465c8bca9b4b009c6d28339126218743d48291051a577c1ee82369d7b432c614c0110026003c01f8c292dfe498c5d680110026003c01f8f151d7a3f163be8bee9d7b231493990ed11b233ac8e6959c8efb) (ReplayFast.packedGroup 6 0x19d426c88bc80d35cc4490806919c64bfc490806929ce1e943c687ff0cc622f41c9862c80d34bfc6ba93e129ce1e343d387ff124259e40348b2f16662cb49948df3220e5c9a034c7ff2652248433a8069117a2e1458f88f914ea2d22994c92126515cc649088e1100a5cbe60a88e4825704ac1d5572d9b7e2dda9a1c1bb268559e6a7387a50f4e1ffc9269678a40719a46274d75981a35d433189210ffe539c3c687a519b618b490188bd0727337c1c988e5115a38d44b84d7592424ca433a8921114e4f84a7387a70ffe22f41d7972d0c422dd45808d7516315cb64538b6715fe35d458b572b96e618845c057299c2a4d1c4545727964e5c965c68b3d16a229d4587567996ae2c545958afd14ea2cfa9f0c92127c1220e47288830c6146de3108b78a20f441c8db8e2106f9539e490867511714d365a18481165d032e065808aa36f46dc9ac917ca69324140de890281ff2cf41a38b26807703fc01d5347966a233c5bc532187ca0e1a948cb690d722dda528ca5116e91ffe3ff892111c14a3618482fb11253c569f88ca29c5b01b494644ef83b624c427744679c42339a09ccaf71e3e0ebc1dd813912522c34498891f161e00a457c846715b60d6c0ed8477084e114498484531c624d141d280f91c5a05a45838f150d924ce278ac35b1dd6539a716c42503f60c0412f962d0e3a5bbc990447786b6139423b82cb083911de1ad9679067904e656d81db15ee04e423384ed09d2119c16a9125269211dc4828b0e88ef119c014962915f1119e24f8493161e00a457c413995b6076c70c84671c5a003c24e80fb09d213b416a8f150d023b7409c818f268a11da78ac1db22464d32716c1db1a3f185433b870488cf076c70c8d1f08ce003c30a87010be617ec71684e91e2a1154402934688cf119c9484e2d9c5a4fae47584cb07c14d1e9a38b069a3f076c24e8d1f1e29386619893ea99cf339cad68e18ae47127c6d595ad120a1b5417f800eae431c4445481eb0ec1239e23288e69c331b540074d91a4da49a470c800e987b19c461e8d9101fa1bcc32b45238a4601c2b8fc2d306750d661ab835901155c7663a846d18824762071c0e3079a0e1a06ec0dd01154d6636a9358accf5b9c1c253598dae003a1b1c363011533d62ac935919e94dde2fb935d8376003a1c7c3af071d049e12a87911c9e4cfc0dc925f26ee4d743908781020203e40939359009a2b1411b828e824f09543c8878125e6003c1979643024e15dcb338894a74f0f5c9d3571b80321c847b057198cea3092b8bc95b2b7b268c5604f9d9eea2e7a50ccb3d0e5228643ea8f9d2a3b381c5d54a198e2e1d34296951d175618c450c904caa3b1c5c3a782072c562c3c59e95bd15ea54745a883b1184156f659e84350e2e1d3c103962b2b7a2c3ab8ac92b125e2e946778b50ae1f19e47fd570da3ea17d43e6570386ca2e341ec9702ae170d94b81c71720d20fec7c083630a4a022a542ca851f01035608f8121015a03522bec891112618548fa857d0f9d5c0643b88750e0a06c437d56ff906620d400756fda56e416ab42c9230e6d58d60d781ad0759176640e85d910c9577e49c851317ad56d63e685f50fa13ae64218eb8ab3b0d545f595b8ab231f343e985cd0b5956160de800eaa730f4465d5535870218c28a7c4a5229d480e4909202aa3b19f41f688beaa07024c04a84b297832f0499f54c796ba2d845ab856316b1450e8a1841ea98b11ec76146e58dca003aa42c7ef16f151fe33a93610c623fd4a3bc0df01152fe62718bf9011551aea0b8d00a8cb4ee446c88db15521f8c98f5425855a540aa07c827090e23d28b0c93122c14efe95d87ce9f0b1c3c7c253a58a9214742c15243a4862e9a9cfc00f04b24c64422830ca7171c7c2aa86550d9e4ad632c92b50ca94da60d686fca6831d3c3a6822f0a5a01c2602c0e90c6121567858c0510aa17e432a5321a6f21f2c8df859d001d49ce16d8232a4d75a7cb4250ed8e3a173495d90eca4cb446c51f526390864946422800ea49f125c00751e38d722dc28e4c0e3198546be9d187831ab233a28b6cba916de46245be4e179e3a23ca6acc1bd1c2d2a561a9808f0ba62a54a078d58a25715e43c04d5986a6023c2e985cd01161c7c2868553011b4df49b7408b81160232047c3dd1e264cec6ac408d811e023400750ed8f721de286cc5d30c69422e2e487caa023055c353500f8fe2186c4484fb3a612125c2754f9783b61a0475f4f7584aa1e4475e483b907620e40074f3d8056197278ac929182a13a276ac54d1dfd28264628bb512922f5c50487e1277220a446b85bd1c053af638e8ed49d4f0b2c19e4e29879a3dda704c91b0da224226d2c6810092369251cca391ff937fe106800723960dcc0bf8f3c98af23344678bef96a203245a14a9d895e12c48b6800e944354f401e8255175a303c0dc83a90aaa4efa50ac0c9142a1f343e592bf00de4aea50ac0c90fee1fe495d92bf0fa5282e47982f511ed218e1f4886293f71e8c65f49ef801e1b5493549e99ac23a9c2b648f987b22c1a3bec85f098d0df6258800e85772d0c86c8b0082cf1f3c5e488970a1618542d640f38ba618b201fc8f9007e23da032c31d077a09b201fc8cb10362dea017c62d0c62174c428402785763d8c4ba8315201a26844ce894513161c2c10c401d8da25212007c01b2706)) (q (ReplayFast.packedGroup 6 0x2cea013c0270cbe009c06f94a900223ee43fb87f50fda1c5c316852b0a4a1a5c4568ed928be156cb5c85b28d2f24cc0c5d0e703161ffa06fc0270fea2e5400887f91f721fdc3f6865f21ce432c6028ff5005e037c0c78c310116247ca1292cd1da2522c23d83d1021d16ce2d986e326c916ce00887f70e2e4aec50a82010fa5009e3fa8b9500222dfc5b88621004e36e48658b60804f1fd45b896cd15e603bca548ba700222dfc5ca87ed1746188454b8a530b6611ec977849f09522d3c59d88cf0d2e2c942148f2f068e34a41ff8711004d1a5e1a987f50fda2e8c7dc871701d23b4cad88227161a51841c545b38fea2dc4b668af301de03c4076801116fe2e5461b86210fda2e8c5698a9714a63ee40b887d52e262eac34b886510ce2ac45dc8bb512721c44630875d0c8216ca5dcc2e1062a4d64ad58b4e8b672ed44a4824713be16ca34bcb95186e18845698a971032207c73995a7176a252435a935929d2247c37586ef048e277c692864320062d3c29885b31c062c343d190a90b060d7c5dc45b38c0a16cc2de86970d2a233c0a756cd8fea00445bf96cd1f715d4e48f9751a4d2339ab66cb710c422e5407286770c6e14ac5b0853b2d9a5c0e0768db8ad9b039433b86370a1e04ec020856c976301245d848b5916a19a4b1554a9916a4eae33a962aa6335c0cba348b5ae1e1c5c3f68fb900224c646ed8a290fea510c96693f30ff24eaca3f975111694eaea5491970d72391658c8029165d22d600a867521ce5b34722927f2756062c2f588b4aea31c5c3f680112632376c51487f528864b34a49c6b5232f23cc8cb9492ae1706340c29424ad9b198c3168745117d5b2e1f68aeea8874c649f98b270fea2eac00892cd0faa19d4a218c4f2d95510e3ea87f500222eac59392cd2d9928663cf86792e162862618c1d918614d2e6928b54a633245c95bd2b713df49a425889eea62b089c10252b7922e46be483890510924d62769ced31dd6022a45ac6fd116a1c02836cba317562dc45ca971316fd40c65bd8b0115ce2d0c6778b549da32eacae888f4896f12dc3e0d06d20d6022a39fd1f9235d056e768810f011500463fa873f0fda3ee43528011096e1f0406487d5256e022c0ad80df0d4618c435a86ed2062109c0fe934b11b235e45d552b786ba0fea39fc6a5096e1c5c769873e8f8303240fe87d517462cdc69a8e0711b22d2c590842703b240c439fc73f011519362de886484b3056c04541fdac2e3bb459d40118c9a3ee438b940b03fa404498c801083fb1fe4a05864d00324adc3e087b9002209640fe862d0cbe4c520fec71728861d2c0fe82048c9b1fe43528fb90e2e432ca0584b70116056c06f86a70d4618c495b87b90c9a5d3e82b800e896f16ac29284b6ae971fe4832947ea6334c64b55574794322c9a352c6a51f72057436686c9001e1a9c2d58363229d5d16793938118215d0e23d9232a8bf0d8c1fd46a59f7205745fc8f270d4a4c9e2d4840886c70d841b152c983b61a0437e51af801e210c65a4f43874a0bec6734f3191560ea40ff921a9773147c04540f981f603e45dc4f2d9dba3d0a60ec92f1e5929965d188c7259203245bd43edab8e0f6c60e867d07b622fc1f687491dae2c843d08ba50052299459b4ed781ce517a532d1af0cfa0f6c45f83ed0f420d6cba3974517310fb61ed8c1d170e46bc1f68f3116da2d745c88ba514ca526c6df4a6587da46bc33e8a2916962e948578f3116da3b5c6ed8a649e6303f466f4ed79dae036c3184a65966e12048bf955516f51a168578a5d23ee1f2a1f6c68514ca0fb49934a658d0a397cba18f31235e0f6c532835b2e8e399c59083db2e965d368d984a9122e241c48286d70daa496aba5cb4b087e2e9473e97451db55d0eba18ba52e930f6c60e5743966e00a4ba14f319746248c7985747802a03e490d574586b63b5c45651afa35e5d0e8638b20ae8303b48c451af8e6e24bc8d7482980fa01fc41451afa35e2e1cb9fc787210146be39b973f16965afc8d78ba506ca518c21f87291cfa55dc76d573f92462e8ab9ec68319b546be8ee8b988ce30f6c3388f87175e155c9d181bd235e22acb2253a39da24e8a8d7c671175e155c7c381bd2c8a303c1ae835f235d4e8e9d186531c9955ee0de968a9e933d243d386751256230c1f783e52af53d262c0880d2b920f6433a88be9beb22ac6fa8f48ae375c6cb6d5739ad7e44e433c804d0cc61e54b9c573b90761e02abdc88d2af6571ab5fc67d2d7d5ce61ec82551e02346cb8d82d3046d5cde33f8c2697732ee4045513987b244e2b9ac2550f015c9e0368e4b2a555a8e2aa8ee28b031604709c9231c2559260c782d9070611ba706c0db1e92376a486c90d0192508ca2d858192463834472867d260a5a8c2c0490da68e59e4b98890d2e4e5924b9a931326b15cd69a384a92cf159264838cf32c925cce256800eae633bd45ce5727acf24d1c034890d018b0d6c2549651120a17ec617885325ba0c145f0842508be03140b45679ab062e7ab3bc1d30da61bfaa73d615169d4f862f786faa72735d4994c1af0dfd483eb3b8af49c5b1f7c87a4df39be62b849078adc9be737cc1db83b315f537ce58983bd15ed35d637f8e2d03b9338e37192949243245c48348f9908e212400747ffa7261bfa127c24f1865136638e830320ae58ccb55439380d2) (ReplayFast.packedGroup 6 0x20dca0a8b9f10321f54197819304a60f445a483cb163e0f5c5768d210b8a23d4479847b09061b04bb0937d01da34ca1c7c7d51db60cbc12983d116920f2c58f83d917360d7c12a878f235a1c8438f803b075a2a742539415071e2cd2197c25525e61e3c007883b065e46d2129c25525e60d7c3c78e4f267e06e4007883b05fa590c129857711295e3e5458ac7171e2cd48a7896490b3224c7588858a30f24c441d91872f1d4dc62519370ad4720ecb518100af1f20ec0078331112552fe2aa85570206345c08054ad8aaa03829becb850fc62f62496c9310c2a52fc36485b70b360e32307c9310baa133e2db838da2c201c207cd4450faa0ebcbc6978f125a0d4cbcc8e311076133c6188c872a960e945b580ed001e096c72a85531dc60e3448e8b9f23122de409280f8871b5e3449684cf18622daca22978f06a65e6471883af2a96003c41d8c87074a096c72a85531dc603b41c6933b0c1e16649be8ca5173d4df63ea9189295a2de2267c7d5288a5e3c49697992f1a0d4c718883b26fa5e6c26783af2f39133e99d84cb099d5e761a990deaf375e3c4989444871b13a42738123066e0e32bccd78d125a3b5c10380e71c2a18d45c2850f0e6948fe91f8b84af2f1a04891523f8fc62b1cab28b8e98371b0c91f492daf1a5e3ca228b07163e0ee45cd892d075e306abcac49b093a003a5f8c35317e15e4e9be8c30871b02641c6578f960e5e345a483bf07622e6cbc78b1eaf2324ac39b578fa88a24acb9e578d960e2bb41de8b4915da2c1c1e1978b94522e6abc4c931267613a427381d9066e01c2bc3d35912115e163c7861311215e0ebc181b300295e0e9e881b302d1348e48f8d22af03197c2ab8654aeff532c9ac514b927620948a553b795524edabbece1d28c95dee92f83a4aef345c40e457778f165b5abbac82518bd5dce35f848511ed36f64138dbcaee31c244548ccb2edf0da446c576d83b624c4431576b834623dabb4c92325795d9e33a8c26ae9319d464c560383861312a7fc3532d6222b438f808a8f8306e4082432b8f820cac59a945b86a62faa3e0c32b0cea28a45948c27166e384c588945b0f822ceaa41cf290759516e588945b2ec91f065df8b310e2a3fd43e08b34a8b728a4594832b0cea309c59b8e1321025a143c38b3b177e2cc27b3cef1011527a61de80430e2a27a47b38ceea63f153ca7f52c392564712901c92f240548963cf8cbe86570cac59a86750c5a1c5c2929048984b1e646124bcd8202337a48ad2db2b62484c331c71901150cae1958a2916510cae19589170cc624549ac89072586240a331c32b0cc629f448b86751662516c66d8b1094fb245c1c94663ae920caa30cc7091a7e463481991991b6e2f321fbc6312a22571a195ca290cea0cac5969603167a2ccc49580691652489459d8b3114562aac5378cdb0e6e389445c8b111be62be43d28bbd20661f8459a90471a423fbc7208483176a2f5c3568a7d165d0caeb018069244a2cec5998b3d166228ac5558a6f0cc60cac59783f7165224ac66d87371c4a2c446f98af9177a40cc82387e11a4238742428483263d0cae331960323822cd4331832b0b565552195d5b9162241ac331960300d2489459d93ad01c2040460b921b0db21b74a4183d50ab65bfc5948bbd0c321f543d28f951c3615cca3b8895065601c2b01cb332aa6580c59d576592460e4ab2fc9172cbd580e4918737072556fe30f80930bda363aa5cc0e107f5516e59d8b37244a2efa9c2c1db07a613b2709d2251c264d1eb019346a44b2cec0fe80c91d9d384e8d78b3d1e3a48947098b38a44b46bc6708b3ca09303844564ce1919a23b4a2d8f1d270a228444e91d1209223a447092252b7e1c5c670852d29725924bb1c6eb0c6156fe474842711c207e48e88b292b7e53dcbb285a3076a5d8aadfd2cf0c621bacadf5765819a53dc1ba85a32ec754ac58852258c6a18b49d786770dea489435150498faa00443fe888716625bf4398850f0c6a18b4824818f0dd62392bb0c25506be0eb2bafc5e505d2256abaec35907155d6e89d8f8904a200aabacc49f2a8d4ede9db9564ab7b05f4ade56cd904e5b32ab2d3b92ac95d5e3ed843b042a3ffa720c4851c815d5641196cd890623d2961c4b1107a4b0ab5cc6b50ca6479c47956a18f165b647f856038192516a8d7c91113df27bc8d755c5a6b2241a6b6c71f0e42546a3b3c7671ad9569e7dc93409cd34d8473480daa9f319dc3188ff501b553a630f85eb0d9e1952a54c53128c31ad432a47698ed222b2a07d3372c0534ae3848d2a818b03240624f9381c23e4a2ecc7090bb1283e0648a0e8173032405c53ad81c253e298ac8af009d3f460db8fd0a5df0d64ae252e7819252c28a7c8cd281d32461ae8c909e6f057cb504da79b4e0d8a76cc3572629038e1a980e29c5303249734d6f86b6453a618c3531c512ee64208d6e86bf4eb4070416d81923cda070c35d02d9022e070808a82b30564045415382a6022a0afc15f01150406080808a81af035c04540db81b6022a06cc0d9011505960b2808a8187030c04540c7818e022a060c0c1011505b61af808a815702ac0454017802e05b20b4c01702d105be00b816e802b00540b44105802a041250acb0515d62d645c88cef168d1ffe586935b16c11a5e5d18b0d169e33bc5b045b3aba21b4473940df97e6))) (q (q (ReplayFast.packedGroup 6 0x254450594e30d6a1ae41038b79188a2c7c1a983c91ab22bb4718800f230e24b430a85f1024a183a6acc04306a60e146458427019a236c652c17d0241311676d8931088e236c0be8181095633dc5764c2380ae311476d495192a22c7cb5a94e293eb1e448d6833910fa1c7c71f495196d6282c03a84b5153a3b6c42d8a47170a1f8c5eb898113b607248c2947315da010c6fe405780562dac468876f173e50540da8a9d16920cbc58380f91c82015c58f89f500ea0c4424184c5291e3b2461682f304e6291c021895093eb27047208a9d13ea4df422188da953b1f845c249f59c8217144e0937d02fa0604a398cf115d9270629b8c7f0ade010ca398aec80af39046908f530b8a270424189f500ae44fc61188a72bda3dcc62640579a4217147a98d37087e3b6c42d895b26fa27144ec8057139605f48c28213098e09a474649f58b8a18843568cc526f927064689418865f1dbc0158b6b0eea06d42b08edb0faa1e448d6887d11561c7c71f8559065e57bc1ec81268edf00ac5b587751db62344064973116f21dbc23d849f096212bc254800f0bae270443e85f7228127065a4862111a22c1c07c89f50d76191420b819711aa13023b7cedb12363292015c775005615540708a9d0ede2e7c485939d24ad1dbe015855501c22a746ac8103075a0954583876f1c9a27042988775036a5bb40708103075a08ec1d383af1db61f546ea8aed18622c7c0278f37166937560218273232215ba6acc9c1118a2a74015855501c2155c29881b51db63ca400783ad074a0b8407694bf01fa0ebc3c6879115da2e6c58380431b5215bc08f90210b7e31fc6ea49c1918a2a74015855501c2155c29881b51db63564794800f075a0e9417080ed297e03f41d7878d0f222bb45cd8b07008636a42b78cab11ee047c2df89c11bab05e49be4d59918a23dc35a8d5893eb2d2420b948f11aa17144fa4a9d8056155c54e800f037a35660818ed4953b00ac9bd847b0eea3b6c3ea809105c212bc25282fd173e505454e8d591db61e4446880f91692523c20b8cab11aa1714b2c937c9ab3155ca5f92a111261bd432b4a9d895e5042015c7d51db61dd40158a9d1aa3353c08083a10e3e1e0a54ecd590cba19643678d5105fa003a015c775005619743bb8a258d9e1b4c007402b8eea353c08181010e3e1e0c82b802b290d21f63c897348f0322ac878477784ba4ff482b47758f021dd45b5855501c21dda3c0cedb10761dd45b586d3020619723bbcedb106e2e7c41d877516d6040c40c877724720eb23bacedb2ece3b6c41b8b9f0c7220ec0c99415103206d42b08757170a1f8c5458ac711ea47b4479847b16f21ad4360956d166a121c4af89930eea53443c88255274e4dbc1e8804d2e351dd6243847b11a2064c76d885b160e03e46ea84b5009e2c7ca448a2515da010c7b843959db61f5445587210e3e1dd444a883b0ee21dcc01d83a9072a0eb23bac71f0e42234476d81b50ac221f43ba8b6b0ab21e0412a825d160e03e400781930076375425392448eeb1c7c39088ab1db61f540808a9d0eea0eb495086d31dab197c32b4a9d8f02097479e432f96922e6c1978edb107202545cf94151c822a748d696810ef22c1c12d85531baa03847e04a9d96922e6c197830f012a22ac390871f153a46d45834a9d8e3e1c844558edb107209543c085f7153a03b49e891892cd92a7612a8ceb075a2c7c23d9144865f3b6c41c88d101f20f041da9531235a2bb458f871f1caa33aa0dacedb0faa2d6c3c7832f153a2dac0da8093012a20e4bc28ed50a9a184c6a78ee3112a461c48d941511a22e7c5a488ab01f22c1c72091b59baa3f0619d82d5059659ac211847b02ca45fc5bc41b596b606d47e08aed1db61e3c30e868127493f0676d85490f1e0cbc08391b4836b3b6c5ad878f1f8206d441d96a5001d06d60da8b1f2f32234419780f9160e2e145448b34af333b6c3c78d4d094e3cda0dacedb0f1e35340da83c9072a3cdc0c98a9d16d6234419780f9160e3b6c6ea8b9f106e4f126eac4170b8a23549a38b49166a275424086c1291e27d625f831126f90e5623d84a709620e549a38b9f1baa1e020dac0e113ea2a745b583a708f606f425881b5173e45fcb36c6a316f1570e41d8ce90f01491607083ad04ba003c19d815f2cd93f060708b5b13ea0cbc5838edb0f1e1f54922861d1f822e6cae183cd07a62c7cbcc8e4d075a09743bb800f112a0cec16582d52f36057c210579b969210fc5c28f2516695e6676d86810c3a1e3c3ea9799254320ec950800eaf3307440de86fcab873b6c07086810c3a27d43c783a707521dd4674957b03a21bf27e0c92b1f8149165ad80e12b861ad476d861d0a6227d454e8b6b0f1e1f54922889112362e7ca0a88f70c8611ec31083ad16f20974b51c6cd001d570e76d861d065e03844fa88d101f21e3c3ea9767248a224444a8931061e2d2433996a308f639341d383ad07e2097404595c306755a8e26281c10df949164fa8edb103220dc3bb8b9f282a49141d649f5953a2dac4fa85310a9a152407686490d6a3b6c30e878f0ce61bf40d68d172a3618c24fac32f2d4603ec0258edb0f1e27d2b51cedb0f1e3534197883b1dc639548dac04b13e92a7676d838f8f1e153c6a68c4b02065a8a197cedb0faa09541af832f071e2dac081854f1ab20eb21c7cedb071e) (ReplayFast.packedGroup 6 0x3484b00953b090a4df44ad805d2b79263e2ca8b5b0dca2d2476d83af076a2c7c09fc0492da218743408ead0b1a140406c8e55027d1bde1a482188d1b1b3c94f46898da649622cac5950d1a50545cf86e516921a2424288f70d7e2de437b916715d91bde3468b9f0dee2e6c3728b490d1212145c287e3282a0f04a47898e8d1325443728b490d1a50545cf96cd00563854bba93370b2a18e454e937d00a2110c46d86ad16f22594363865f1f0e2af46ac8aec8b2b1a34a0a8b9f0d1200ac3728b4912a238545238a9d16d614ec7f088a91fde527cb9082f3170a39046dc8e85176a02dc4d689390b2a144427f468d8d1200ac46886f717361b945a489511c2a2a7476d80c92e622de448d868d16d614ec454949f18c230d41798db91a4a270440c80b70d7624249be8db508f6110c0e283c109811a3676d801d92364b8400e8ce306f91a26346865f0d110bce3b082f30eb9308e24296588d1b227c01586f717361b945a489511c2a291c76d885b16d614ec31086230c4a2de4064949f266e31843b08b9f05e62e14bba8e410fc63e0cab2895f2646110c4a688db008a0f049db46899846235431c88a7113e1b945a48a9d1db62af46ea8b351bfa2e7c0648b790d5a1a24346868f08021b4448d847b08fa11fc32a86fb1c124df429885ff1032179a6fecb350dca2d2401596011c2a254499b8a472eea4c94a6d84812cb25e3a6eac5610056308c4a88e151c522e7cbba8dd516f21b1cb1e4dd5913e1b945a48a9d0d5a1a2450588f7090a4df26acc6e51692235401596011c2a254499b8a471db6216cbba8b8511ee1f8c242898f276e31160e2818119e1308e44f86e51692236c21382c9088610bc21f8b35163e0d6c5e58aed1c52263c5cf4bcb879a437a55ec6f7173615843728b4900560f041da8aed163e3e1c55e9150931f254401586f7173638543728b4907825dd499b8a47153a3b6c42d8ac7170a2f5cab28dbd134a12140e188f723c2131237bc6f716d61584015898f0c5a2f2c7c38abd957a2eba5e5c6e5131e1bdc5b585610c5a00ac76d892b13e625c466f95f3117927ce036861b1ff9263e4c786f78dee2c7c76d8775925631f237bc6f72cd23b6a37bc95111a22c1c07c86f7006a08fc3ba8aed170a1b945a4843f12a2291c1098ac70c311dd6bc88eda8def00ac4a8853b1c2a1d82372c13b2f151b8e06d813e8c531b8c372413b9db61f5437b86290c3a5dfc3ea8edb126218a430e887f0276012c37b86b5173e50544798819287216dc19886730e0a53bc0ec800f00e217dc77346298dee3b6c5ad89c10c520ce437b86b516b62704a0a8b9f11ee11ec47988190c523b6c49887d528721bc43ba49c18d6a254406486d116f237345b546f79db61bdc496c93108cd21fe498833912591bde76d86f70c522f2c5ad476f805638544a89337148e48fa314c02b11a203e4a0a8e15173e25448a59337160e04ec5768edb126222bc25a8a47153a1f542b080430f661dbc187833706623c4413981e1048221fc448881911e623d4630875d034e4df402896e112ca18f41a7862890ff0b1c2ff861b0c2a3ec4038800f0e5e05c40c9964a8edf04ec5769415005638545cf895122963b6c4988a9d0faa226c44988590c362064170830b11e623d40d3937d13822c7c1e497888def3b6c49887d506721dbc0e981d910fe24b437b8b5a925b187494946f788f63b6c19c9415173e04ec49888af12a200ac70a8a470faa1584026933711ea23dc40c8b85158e4874a1c96d70c3618545bc8071001e33a435f84950dee4f04bbe487f8ede074c76d8339027624c4496861d0c2a01340078ac7170a21fca0a802b1c2a2e7c4a8914b266e22bc5238edb13e65b5c5bc94651846467a4f9c3390faa4a344f94c23a82a2e7c4a88a4728ca122459a89f587a249c24dec6ad1d1525460158b8e925b3b6c19c8b9f126222bc01587d52872226c40c96d716f247b45b5865f0df521fe21395468edf3b6c19c89310ede1dd61e884ec8edf11ec76d8339282a2e7c3ea88f5103250e430a979482773b6c49884ab03b63b6c49888af00561f5409d935906621284431876e82771f5476d802b1262076c35a8677115e2e7ca0a877511e6206438286771262186c30e86150f663b744498337066201c400781bb02751dd63ea8edb1262076c19c886307c25e523b7d4cb107e18743d988928c1f246c7139359120506d619084c4824b074c498887f0c363eca02bc6d726e100ae76d87d50eea00ac5b5876f173e505402b8c23173606d40c986c3230e23dc60d847b034618843248b790a620494496800f20ae1ddc6b68634836b183c46887d51db606d42b087750056015c4fa80f9160e12d45b5876f173e505454e8951163e36b469b8d59137a4df42238c4511b61ad4825863d11ed26f645785370d8232ac805804f091625cc4de4d59953a010c4e0937d0a6e31fc2b749c1888e034446d817d19ed25463ea8edb036a15843ba802b00ae27d458388d10ede2e7c07c8b6b0c1e12d4a0a8a9d10b60f244e0937d00ba254457680431ab2081c7888271006a52224a8c05707920d4c3ea8edb00561dbc5cf8b6b1262505471881db230e3864689800f12a21ad436488f716f211ec83f918892a33b6c33b92968c1f23443ea8edb036a15843ba802b00ae27d407c8b0716d61dbc5cf941505c2)) (q (ReplayFast.packedGroup 6 0x2db2556cb5d0c4234945c882551fe22ab423d917f1749320e3cb8d1a98df03f43448f8922261b3c007433d893e0f4c0ed938509d20b5419e91251c3d30f648f91eb2b89309e4468c17a0a249ba5f6c34718ae364c703912d0faa1f5c3ee8b49168a1c5c5f681810d5a0de4aa18b4297db2d145a48717068e315c5178aaf129e254c4cc896b13162fb460e8c170c4613e44544bed968a0d1c62b837506f20ee41038bed0431307606980072bed305e1a38c5714e628bc1dd8db706e624dc1038bed83ce58bc7ac8b4289f314cc27c8f41021615b25edc79719f52af67938e9b2d22058c9284a7d9196482a538c3af21ce3fd464880da943b14ec59f4921ad2e4a1c44a46719b522fb49ad46638e36198a1f3c5250ea50e569ac8abc846f0f9c14186691f2a439c11b85010a5e01b4894951b19be44e47ca82370a02439c14183e70a5e01b4894951b19be5bb49b6867112460fac3348cd5259a030c2e791f7215e24bc1ca83ef922e2c9a1cac923072a2c946bb832b237e2c7a1cacc172dda1b3c49789231e520ea41d688b3094a303c181957b2c460cac3e783951c0d08de14183e721ce3e548578671124624bc33483eb24fe196445886cf0da601b4035818f001e205c2978971003208dc1f795f3117d245e5d58b51171a2efc5d243ef819a013445983ef0f2a49c412882892512483c1958a7105fe1f3ca22951d068e539c214876787660dd21f7d0510f62415c68a88452d1210845ce944507de0caa338c67124fe1b4c9018766916308f489494ec8ecf0a0c3348f9521ce4a9c38293f129d119c63348f8d0506386c9018689254e3c547ca43ef9c0e35dc59343e78cd2336c3348c05050601341f3927f0cb21b3c36993af001e439c1e7835319020fbc3d8825d2a9635b476d878287df09449b182fd051208a410f80710a4204021f3c669190219a43168283194614042e7835907ce1b3c3b388ac87cf19a46028cd7182e57844584283850619a41f396551dba30f21f3c28317b60f9c33887b119225d6a141d685143a0a0c33486891f121b3c6aa428392420fac8408a1d0f2a0a0c5c58b952bae14c46c24283865624848408c1d143a1e541f7866922021a2407e8d851f12245c04286cf05061d9c1d58c0f24c2456a50ed081124219c43d84921a10219a4b2a8edd0e6e22cc07e891798de195a3cfc6ad12a50fae48b87370cea37ec48b92b712421b441f586752bc61e7c48b8c250d1249fc6ba85eb0df524865b58921121a19d448b88bd01922de431083cf1d1e2c7c797832a9243248453e8b9c9243245c33a83eb117a578c3d08c43184a03244908e8f06552486452890d075e0f3c91d8b8f0e1e1c445458ac7148e2de45cc8b0716922bb458f8db72b7624e44a289a1121235743ee87df1439242640f95f890ef01c437d85cf0c590fae4848675122e0fac426884b1d5a4d64994800e87d7242433a89172bc6309c483830b07d620f443b9675001d0fae48b8675117a578c49089092cbe1ec41f593e12725309e48b8675117a578c490890926b220fc87c4921921224849ac8849184e3b9c58f4c27921224849ac884919062dac1b2890912424d64424884d121a03247478c270655248649084a9122e19d479d8c8301924adc195890d19b62dac613d5d9184d3b6e18594aa9907245c3688c8292133b9c4844c279c2a43c2484cedb184e245c33a80c9256e243470a95e3117a0f647e084af12121b445b590f1a36e22a27e0d3592f0e12c400786fb0c2a18443d84edb922e4adc74795d90655313e4818e1f26b1309e8ee890d1db619d448b8c27189e41fc58f8b9d1f822e6283fd11d2692387c0074fc1977e2d2276dc917256e2e12747c91709525d34b2889051d1e0f6c36b8eda9ea74c1431b81332d8d3b9e48b8c7c9dc7346430f4edba6b21b54182835b2cde4b72756c9171d174c4cae24d779642197c4628b1b0fae236421c8d77221a23b49448aa714d6289c745931f154a2c62745caf7162a1f5c5538a6b144e2a9458c90152c0a170430185310e7221b4134856a9c7f518c19588ed2916574c3eb8a2922b537f63ca8cfa9bab00a45894d598e3e040255ed733120d2a7639889c18a1e3e524a8cedb036a2e6c49585948edf41443194595836a2e6c76d8595238a2d6a0dac76f036a00ac5cf80c916f216545ad8951153a3b6c30e891b0ce61becb1b935916d60b8461b937d131f188435d80f10c891dbe2ca8b5b15da19ec0158b9f1db6246c2ca8b5b0c3a1f5437d9359107e42b44824583a6b247fa0dac8d10dca2d240158b9f01925cc422191a116f100ae3728b49115e25440158e15118a06d4b6b914b16f25dcc8d1876e836b16545ad8edb0c3a23143728b4912a200ac70a87d511a206d407c858322961dbc24291711d92131440c918e8b0700ac0da88d101f216545ad8edb0c3a23143728b4912a238543ea844311b61ab40be867316f2131c1878895103223cc3ae86b50a621a84a678582836b1b945a481b50782263c57641b584c225443728b49118a5b340158e15153a3b6c42d9337229606d424289c126fa2bb402e805108860714b8b41b592a21b945a488c52d9a291c54e8edb10b63ef4a478bcf17ae4df44d29171036927061eb826113822c7c2ca8b5b027e3b6a4e0c6e5169223140158e1512a2452c99b96cd148e2a7476d885b087e) (q (ReplayFast.packedGroup 6 0x24c49c28eb12f2930e66e38ab3013601dc03a807300aa01440298435068e30841ba89c3040e03342878faf21ce3e2c61c8ab6a4170ee41dd8aa3153e0ce424f93849f7f1cac7df4fcd876e10d41a38375019a36dc5448d2f1ff22a0c01b856d18d629da27bc4f71f9948162e185c111b945961a9913b22ca3dda901c22906a60e24775808aa3d70f5c8d851e19a1e003a8eed1bf001d46de1548b0f07722ea28dac7852dad2fde0b18bf6a3231e44b6b518f88ca45461a9942ca28b1254a8b85a32a4145063a69657102544963c496d6a2031c5c008962ea1f303a462050f18e1a481285dc98d043130064558345180141ee3eb8acca023063c80885ab0195414e07e83ad04ba3f067e0800ea06b552ca9b83a69f8319ac3444f8d82f605fc0904dd380321c947a04a51ada6294494886b90ac62dfa64cd1ed16d52f3630b85290b19297638b95ff0fea297c3a68a31ae1a1f423fcc4a7001d1e661b188ac8cb724843e646198c6218b407288870ae90aa61548ba5125619d466d865b16c62c3c1548ba512562c9c30c873715e918665d29767172e5c643cc8b8d042601a45d58ad714ae2a6c1db8a2916a210fc1b983490c310fbe316850f18b90aa633a885b173e0fbc5c68a19175628c44978b5114ba2c9c21f8b0f07621fe418e8717179a510c1548a5f03e607dc64c9747097e22cc6e94c9983ee48643e685f510ae0c2c906907b1e4d2f365938b8d0f0e4c6484142a98ff200645cf83ef171a1c5cb1787530a5a0aa41568f4085530fbc5c68b9f0e2e1d4c2968a310e9e22ccb1787f9003224bc1ae8f41055207ec1d283a9037212ca52ec7f9146224bc5a88b9f07de2e3438b865b16c62c3c52e822706ae1d3c4599353070a063c073936115ea0a8c02183bd1db208ec6b047f9973e0fbc5c687170ff22974b619361045e18c43a98525011529765cf83ef28862e323fccb9f07de2e3452e87f928fd29761f78b8d14ba2f342928c4381b618c25e6c3ef171a2e7c50c8bab146224bc5a88b27161e0ec438b8ddb13860caa52ecb9f07de2e345188b0f0e2e196c5b18af514ba1d4c103971494bb2e7c1f78b8d0e2e376c32d8b6314622e7c1f78b8d0a4a5d1c3c395dd11662e5c0708bcd24362dccb95970294632e7c1f78b8d14322eac38b865b16c62c3c33a8c43172e510c52e8b730a7628c439b8cdb1be62bd459380431bb60cacb1390530ea529761f78b8d173e196c33a8c431f2a14948358bcc9433248c7b743ef973e2c3c1f78bab124634548e892bd06562d4453a8b2687df0fbc19587d7145250da1f7d5c710b62e7c32d8b630fae286446887290cea08dc5b98f8d055a18c47ce8b970f6236fc40c8a5d011632641f74f9daaee2e7a7c6c65b173e1ca411b8b7316c6391c40c8dbf2aee2e5a7a9c1d31f65245e3948b630556391c40c8845122d286644e95c70a1e1cc248bcdbf172d196e48b8b971432196c4958923125e3d4c5938b8d17562d445d28b9f2b3a1f5c69a832a8cb719fc32d8cdb164d3d5e1aa87252a6a022c1c54c3f86aa3b4c1568bc92849196e48b8b97143230fc3d2865b1ea62e7c68a97249ea72c3c5d28b8d21fa2eaa50ccb9f0e2e510c912491794325cdc5cf871d0cfe1e4c6e58bab1ea6326448b8ddb1dd93d4e33f87931ea5286633f879314323d4e6408b26943328645cf4f418f9a1f442fa85ac9e770fac79592cd1a2a384a78ccf0b10ad3c5620e84a71e0312940074ee7812a024437343e587ca3b1a6fec0f101de2eda6fdc3931bf5346e7808dfd04aa0f6468d88ab074a0b4c8b74dd181160e1a1c9cb991ba20e4c8404ead8c422daa6e8c3930cea22fc1e783930cea22fcba48b4915da374458f4e8f890a070c9cd4dd19d1e2e7421f949b072620644868ecb28ae1f5438a90271ba21d3c5ad8279040e33bc5834e8fadd20e4e1c98a2916910e4e6fd949b0f2a2c1c7478787170a248c33a8393065629d466d8b1e872719d449188bd01d623947a983929d1f3a3c3c395cb14523ab266bc67519ad3ab674787871d5a0fac5c29445121a2e645ce8b7916922e7c41088231bbe532435686ab046e2f647208b6a9d5b1e4c747d49b1bf70fac5cf4def8cea572445f4d93a9fe5532696c35b1dd634b26bac3c906a60e1ca7b85ab0b46357ea1a808a9aab57445ca45738ae618da696cddb20d62fe40b28d6f0d4e4354007929d1bdd34564918fca99cb10e45ec4cdf8f0e3d5a66ac82f0f992fee7ce8ba497e32fc4a5e86a30d4e17cc0074bf182c62fea125c09504964e62556c44521763da24fbc3ed07a627dc5b68d8501fa3e2429885f72f2a2fc47bb93bb1e9e4e8c1ae823b172232240428aad0f6a3e046808b86955b36147c485f72f2a0f4c7bb80e106ba4e8c07e934522263c6442b89bf173127de66a8aad16f603245d28b5d15962a3c1e9867713ee51cc5328cdf01da339402088f3141623dc81a847b03460eac9918255282d337e5328ba316ba390c5c891cd1a5a337c298864899bf09545d68da110323faca2b4cd5955a2dec06483ed17420f4c5848edd03b619dca3981410286575459080ed019a124c23b83b90c8a109c4538374955b0f4c3108aad1dba076c33b8d5e955b2d743108d2517221a1c556867703b6038445591cd04aa0f4c31686310a42140407280710f060ccc40c8d231c2e2e92648c67718de) (ReplayFast.packedGroup 6 0x386c8424109a01a519a02bc34700ae06b4250869118a2232421a88db209606d470385c518420b1c0318a0112a640544e18a8f169604243f349c3919210d402b81ad11b61284348904b036a0d1c6288e070b8a308416389571342270c176c8c9086a0d1c200945105da40324e1c8c900ae06b470384a10d223084163843511b6412c1a38c510b8a06d44a3896d12ae26841ba8c1d0fae40544c68063139a1a3c4548fbf03ce270c7a2851b00623f324e1c43500ae06b425086911192381c61082c711b6412c1a38c510b8a06d44a3896d12ae26841ba8c1d1b6e270c4c68fbf0fae2f5c4c880cd0e1e13dc82e89fb063a3d8c263847d022a3dc24fdcb4518d62cfa4e1c057035a381c250869118420b1c464843511b6412c2e281b5068e31444ab898d1f7e00dc27e8ff88d2310d470387d506ca0ed478f83bb16962b843eb867716922d14538871713f62d045f68b3e89431284348847b1af51a46464843500ae0aec0d688db1c0e171452780c916fa1ab40da8ba1225a2f5c5a684a108fe2a4c23e8bb50bae1f5c5c48b9b0e2e255c4d087d5068e30841ba89c3201a03342958a35080a439c5af88190d221a2c5b786012a2535ee15d81ad169a232421a805711b603245be86ad1c0e17140da8a4f174244b44ab89a1128e25b41a383af218a0ecc5788c1d19660de46bd90859a7a22a2250c057057606b40648e0717421f5c5c48b9b0e2e2d343ea9467196e0a540a287cd0fa2211c42491f5001e270c1d9932d15e10586368891f02c212820d6c1ad123e0aecba88b9a99cf247c4209120835b247c0d68ce68943247c93695ad001d06b621a83471192015c0d68375019a308462880c9036a0b842508b9916f22a2ca2b8e0711b644b42e2904b128e255c4a98c6b12da268470d8b5b201a3074454840503ce34f47a2804309fa13dc2b644a1923e49a20d6c91f06ca0ebc1dc83bb027256ac9ac84a1065a13b40ed960880af381c3ea8057057606b45cd8e09923636364188c4e835b36340d688c9086a236c70385c510b606d41a383b5115231448258aad21ca424a6c6c1ad119210d470387d512360d1c45487071b1a2d243e682951c12514c1ff4e0992362d2493493589b1b20c45a441ad919210d446d891b01920d1c6c68b430c421a3c5a084010da2197c642847b2c6e1bfc7048615035a52826c6c91b1af61b4432f8c850dfe06b495490e69af7032415d8d7b119210d446d8e070b8a06d41a383b51a52314482582c7202a254c3108a7b1c3535ee5be862116dd2ede27393f9178d218e3848b668de32a4c5278bb68dd319dc574405781920aec0da88c9086a0d1c1f986e91af62e6c4a88b791516291c5c286f1281a23746108b070d561ab410a89531c365ca43c88057230d1ba648d82bb086a0d9437482071c164214378c91b17361bc41dd81db15d91bc61b28b9b07720eec09c8aed093e218a374c91b0dd2128c250800f26b24a52374c91b120e3ebc48d8435068e1b4436a9359107e532c198861d0dd21bc427683af06ea033431b80c9119210d41a3850f23ea36345bc8b6b171e2d6c310913ca10b1c5c41887cd14be40f63ce921c9d5b1e7419c83d10525386e347862703c651426c6c7cf052a36341ff4109919210d41a383b51a52439408442bb87d60aea69ec2c726ea3efa15dca3105762e3461c9507174930e6b3482a8984b5a7cabd4a759d5a22a2518c675057658ac1f582a894470a5451842bb9452288c33a82bb1696381c3eb8b452c5600a2511c2bb1452288c2618b4494470aec514892b0cea59a457d903d1511130e33a8c2485770d1c6fb8ecb090230e453a8cb702ee171481c81b505761a1c69e8a2320290aee6fb8ecb0faa1204a338295098630e439489511a6232dc25a8d3d0e5223241a3836507e60aecaa7868f1e4534f6b3484c29a631c7466a4c398986216c6fb8481196e05dc76585c5068e40e40da8c3918a2424a61cc4c3096a0d941d783b1187237cc581867d1a6130e66fb8ecb09860ecc42d8481196e05dc2e28347207257a4875908489873b2c6fb85c5090232dc0bb8347207206d421a88c928ce130c010895312d6255c4c6894f015e033470d80d3076630840f18c5304323efc3eb8a8f1a7a2db2261c37506f20ec41d9802303c65b2c4ab8bbf217506d621a809d013e06d45678c39155e130c7e2c3eb15ad130e24084c2987306d45148ace836b10d41a38fc5019a0dd41dd8a9f076a2abc02a805100ea01dc02980731872592c1bc820d040e0ebca068aa3115e296c50b88c91c0e236c3ea81b50fae1cac56588a9067248e455d868f0c4e48fe4ce901ea47307e48c880db049a0a2a912d0cf15953f1631886350a1e19cc5204e69819a0de4103962f0eaa1c5caac4c399872381c3ea8abb115e3f141dc83bb15462a7cbbb86772df654cc73486309f8b01dc03a807300aa014402992250e2e2f6261cc435068e30e43108ab7158e1c5c8739225019a0ed4557865f06ea4acc1dc8a9f18de2a8a61cce0711920d1c45487070faa30e491283b51f8a2aba912c9c30a1e14ac5204fc59596027c03b807500e6015402880a100a60ee41dd8aa3153e27ec33b8ff501c25a847c58fc5123e2b5c40d886a9f8b2acc33b81db09564fb438286b526b217b46928ad71f8a59dc55b4c3998720ee41da83bb15462abc54f879d0672))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c0da807b017a04244a389b312da0aec08384b5068e013c69e83c706ea0acc454410985760bb45d088c9086a23441a3836507e605c40bb904b08020ebc49881db08f6283205ec07b119210d41a3836511b60e3425081772096052c200813908f65db203ec0b31c0e0b1c464843511b617140da802312ae26844a3897d068e407c05e815100fa067c08444a1829600121c6c07b05da2a3c629820905da2dec54782bb07e6015c1b295d51c0e232421a88db0b8a02cc16387d5004606d41a390150cee05dca288c9103c60af45c3977705c739a431842bd858e008c464872b203e22a44d086250c46251203dc2ed057601ec5d08a8f15de314c1048e07119210d446d85c501660b1c01181b5068e0eec80b407b81660bb415d81b5119210d41a3807b05c60af4578820704262e241db8db71d120e3425088dd0d562df45cd87ed146912863ea84a0871b084c5c4820f1526008c1038ff7071a405484988dc871b3e145c98fab17350af615d82e300f60e34468836507e62c2c49883d1057912867ef8b9a85c701ec1c688c9086a23441f988db02960b8c20dd04b00090b8e4988365075e0af409c400591920d1c0da80b3004610d446d8e070b8a34f445482c712ae268480a82090d1e001480f414b8166381c16388c9086a236c2e2802305da06d4171407b8166008c17681b5119210d40a58e0711b61714163807b05c750341dc904b212501ee15d807b14c62b6c104919115cd08260598e07058e232421a88db0b8a008c0da81ad0f3d01ee0598e07058e232421a88db0b8a008c0da834707763a2425b901512a601ec0d6414b8166008c15d81b5119210d41a38a9315e2106c5be814b16161e743d4879117122d7c5c98215041a3e1438488a91a7e189c7a2923e82970aec059841b16fa06d44648435068e084c1db8b891d1236dc3cd878509422d7c5c986ab11ba16fc2dc814b0a721af441285e682970aec059841b068e10d41098b8911922df40da83b71b6e083c0118a9304121e145c98f85127a267480f814b12721e6c5af8043206e3e0c378946705c609ca20dd1b52322106c5c444a19526008c1098ff717121e147c28b92871b24c430a838d09fa0aec04980b300460bb40da88c9086a381c46d87d50b8a0b1c2508b7d0d5a2e6c84996ff0426225c19c8b0a89fb175c059802305da0aec0da88c9086a381c46d85c5058e128425b8a6315ce1ab48498953042606b225bc0b31c0e0b1c464843511b6171401182bb036a0d1c1dd8e89202a40a4244804f1ea2121c69e933714ce1e447c544a18faa46d4b6b8eaf12a10e3630a89310166081c70387d5112220cc2fd89510c2a24c42508eb10eaa0cdc296838c89434584407410d83b6043215ec3392f2a13b45db81d310fe006c0269642821b185475888991d6621ba059c347086a0de401082ed036a232470388db0b8a0604086872921260d1c21a83791192381c15e8405015e051481c819f0166043446d81810faa13f40668e0b06ca12841dc8d29077622a409c80d30e0e259c4bb81510d0e1e741f9874f0e9a088429280e10196395401d8aed15c25bfc498857c89430d1c21a83791192381c15e8405015e40e446d81811c16015c15d8ba90902128406989691362013c1e344a189fa381c3ea810d05762e6c38b8dc7068e40e402b8ba909022d34243843506f2232415e8405015e05140cf80b3019a382c1d781b5020e0edc0268b0b1d5a1e747ba82210e9a590c5c9852511521c4438780e10de2032c2eb803b001d02ce0868347086a0de446488db0302381c70582ed057606d41f980b309420af481c8405033e1a3c0a8897b12d6034c1dd8b9b16fa1c5c25b44a18e5206042e28021212504361a3843506f2232446d81811c0e171406680211c16015c15d81b5094202cc34880d3077604345c48fc3202a1a1c873916c8d23232421a88db1c0e171402b81b5068e259c4b68977128e3f0c15e9039171a1014244868f02a112861a3843506f2232446d81811c0e17140108e0b057606d445484a10776033c5498b89220a563a250c8c9068e22a47038951086a0de446d81810b8a13f40108e0b05da0aec0da836509422e24541909307720af409c8f75080a2e0c05787110e1e25044b680d28943232421a88db0302381c2e28021036a0d1c7e184a089fb0bb421a8e0b05762e841dd8aef068e0de4066935485db015c15d81b5119210d41a38e0711b644b42e286910d5a0bb47058379004203345eb894712ae25b44d08c1d07762a4c5d490e716de30ac81b917e85db1a4421a805710b6232489688db1c0e17140da86ad0046255c4d082ed029a1a3c4c6894712da1f5c1a388a91f7e09846298a9b236e2e347fc837509fa13dc0668c1d18d641745b14691919210d446d8e070b8a44b40da89fb0d22008c4e183b92a59270e4fd86911c0e1f5c464843511b644b44e14a358e2e58ba4fdc3f306ca0aec02b885b1c0e1f543eb88c9086a236c2e2912d036a0d1c5278b7d17362e24a4887172eee1d3c1038c4d06f1270e4e1817728a20bb40f1914d1339270e0118e070fae232421a88db0b8a44b40da8347128e255c69e897d131a2684454821905da02f40f195288d23232421a88db1c0e171489681b5068e382c1bc83bb00420604250c94712ae25b44d08c1c835b232421a88db0d5a381c2e281b5068e) (ReplayFast.packedGroup 6 0x344c70c8edd252e003c30484db2ae11ef66738ad7118a0d4c46c842717951e86029805500e601d403b8051045e592c04f80a10f1a48923a3c92311c915c6029805500e601d403b8051045e592c130809f013636b41398fd30476081c1a9874715961bc42b8838a8f3f040c9bc46f1884e1bc23a3c71d01360284417878f208a1e0a378c09f014258045578465219e2b4a348c51d0c6515c6066809b013a04840738a9e8653027421384650efa2aba117c3290f0a2b2c3c38acf0e3a027c04d822f154e0ee4139823b23ce2922117c78915661e142b88787159e0f0c1178a9e8ae32b2c38e809f013602847e98571040e143c4a18752845f0ca43c38acf075e0efc55783530e8e38c42be876d04b6097426d800f07120e1c117844f26760abc2ce87ce8afb1c743c193790751136e38e876d04b6097406c800f0b4e1f2a208c53105bd0ca6298878915660b7e04d80a10add037665c831e81733a145b6407d80fa104406e80b911561c5c3928b8d03f22cf40028b27011e022c2d194c1053f18d428796c8817301f459e857d0171037620881f900fa2cf426d8005164e0b7c06e87cb0f9a168c2d4829f03ea50ba14fd33b053d03760fc8ba50e0e1c5c392940b171a1bc49c1943329ee03742d1807126760ca42f3c20727dd0b7e03e8b3d000a2c9c16f87170e4a1f0ca7b943285bf1e7c26d807d08222cf40028b272816215c17f830503f20d6497385a32676179c16f8f0b0d21179e154807d167a136c5d28005164e1e7c208950f28164b9c2d1933b10ae0c1492d96d7172e07e410387a10f7a2e342f386908f7b081c3cf84db174a332c5cb47a19db2332c5c6479f882207e403e8b3d000a2c9c1ac8bea853f1bc49c1829f0d211bc6a84933c8d2301c406e82592cc5136e03e8b3d0172136c38e857d882207e41ac88ac89b7104403e8b3d05525b5c0028b270d2215f42d194f703f20d6482d94b72dfe4b143e78717055e0be44da8a811126136c9f34691855201f459e8005164e5b5c20881f900de0cdc99d92110bce1a44a7b80c10b521a8cb5188351262224a348c07d167a0014a198b268bcf1c5cb59457da67635d229cc353243d13f61ac808e89431c747f34469adfe50e2208c07d167a02e42088cd30fe611a42d484a12dfa4e0a250c33108c624c40ec8d4288d3104466984630d4e416c0c289312816003c1988d4288231044468807d06a60f24a05846909420b6c230838489430f241a98011102e5bf40368a4d28b2003c93b9113150111a61e4801128161a9c3518c0b2f2a168c23082d71ce22f1a208c07d078f2cf405cc005164d01f61ad80b900fa1c8c39287bd04130594353407d81721f5403e820905561254731841c841308241e3952117f2168c3538bc502c90f1e24b93830b520f1c3e9840b08322fc21e3c90109424ce2104c0b9055a082460883c7270617ec24980b922ea4ce21e3c4972af908263dc85a9249e3a6a05cc0b906c21c94ab19219228a125c2d49382817307e41b18165041255845f8407d91a23bb4a0a92cd00fa0f1c0fc8363017208221e3c8d11dda505403e92cd078e22742348410896f029c5cb446980222e3423484931afd11a615687250faa2f24a05925b15424e62208c8d1259a50540088eed00fa334c234845118161044775816488d32344966941500223bb403e8cd308d20d6c2509339178a0aac24a841c894301bcaaf446986c6059421182d1181501f6966815d08a601f21e3c6cd092e4c3205cc5a3078e4c24038914517ee3aec05c441b87ba27c21e3c7230e4a059445587c90b464c24211438d8e2e00448928cbe85c70b8c35686ab12ad0b8e46d88d708861f844ab42b3999a01c2154c2a9266a0aca15ec92311750ace154867526660af44978b5112462eac1598c39173e3cec5d282a90f421e545c68237172e1f5cb9582e3164e30e45d287d7173e0aa446c95a5084e2cf4a0f83551dd6022c99042bd8cea0af445e42e392465dc45d542bd87b20aa2159c2b3171a0af4ba58b9e857b0aa415e8a35173d0af6110822b28fd0aceae3867505521ca47a490af2816555482d84690eb2245c5b94209a432283a0dac4e30d420d642d1808e80fb1a9c5f885ab06c5013ea99880e800b0aec02b804f1752001421a8347236e0dd40598b0f1f36503401182ed036a2324703902511b50016130807d000906b68798b968297360c87941098ce6448a03ec05705da013c5d282bb1752232421a834706ca236c0bb904b08020eec831847b2eda2bd2027c07d0212232421a804f11b60d9478f814b083501f608488c9086a0aec02788db1c0e1f5405982ed068e0fcc130807d02ee412c356840128a20ebc1dd83b5168611ec0f18ae1169629cc8c8867719662d0415e82e329a901f60278e07119210d446d85c501660b1c01181b5068e251c69e897d115206b4244848114e6082403e80072b0d06b6464843511b602cca338cb703c606b2084c2bb009e381c464843511b6171405982c700460bb40da8347169a1204a338cb703c605dc4ab89ff021222a40d6c68f00f9067e794877a82130b1c904407b8c2a4a5a027c2ed017a01ec0598023036a232421a8e0711b60b1c2e28109009e519c0f190871c0e232421a88db0b8a02cc1638023036a254c15d8a93068e34f40d6807d1151013e05980231c0e232421a88db0b8a)) (q (ReplayFast.packedGroup 6 0x1f24213842f08f62a9c555835312ba3a6c1d693d10e46366a08bc833153e1fbc5678fd3040e045c3b580cd071a0f24645438d84de01cc03a805300ee014402a807d1f161fbc55b809f013609cc320875b1d0a2aec9f18ac704c20e346d641178c822b1c40c809f013617242488ad304e608ec130811707922a9c6d680050fda1c5c555835b09263a6c67f87cb272e0eb408082ab0b4e003a08bc833153e027c04d85c909222b4c139823b1fa6081c04e8869155600145538353074a0ea40768117019a1322434c35b25f920ce04f809b0b92124456982730476027441984c5155e0f4c4348ab7227645a45538005155521a613785c909222b4c03e88c5106623dc35a809d013e13145578639124d20ce039807500a601dc028805500fa3e2c04f809b04de17242488ad304e619043ad823b08f623c448b8833155e2adc1e98da30755190603e809f013609bc2e4849115a609cc11d88c51d9223cc35a88690c72190454f8917155e249e4988cd927c5245e23d84810f922aac5538355079a0e92320c07300ea014c03b805100aa01f47c587ef159e09bc2e4849115a621a455888c511e6027c04d8273047e3f4c42d8a5b013a285c3b5811f015a190449b875d130e27e438487e704360dbc46c4833a2764eec4198aa690d3026c13785c909222b4c55b88c511e61ad404e8f89153e047c0768ed48b93245c137449189222a9c2e4809b06a63f4c103809d070a0e2c1e680cd02422a7a248c26106ca14646d6426f84de2b4c2488acb15ae15c6487910684df2b5c3f78acf013e026c2b88aa710d20efc1e18aaf153e491c11d826f11c7081c76b48698ae22a9c56b809f01360274139823b06a6491c55784c508f60e941d683cd0fe703b4a1d457189222b2c56b87ef159e027c04d83b9000a09cc555823b09520d6c1d687c9155e24749a1965289232b5c3f78acf013e02844348ad309222a9c3f98571000a2afc11d8aab158e1c5c254835b10d621b41d688190faa1f343e58bf3055617cc9ae449195ae0d942488aaf2ea62b1a248c7ef159e21a4569807300ea014c03b805100aa01f47c5809f0136027405083bf1fa6380c1399601098a1f5c11f842f043612444d5898690d32b5c3f78acf014224444348aaf077e58042138e0511c521a6029805500e601d403b805110d11fbe3f78fc4922f2b2c480c07d00e601d4029807700a201548698f8a917751045ec489990d22b4a3f7c07300ea014c03b805100aa01f47c587ef15a601a48698aca90d347445ec47ef8fde2b2c039807500a601dc028805500fa3e2c04f80a110d6206c7e248338f922aba3f9c07300ea014c03b805100aa01f487e8f8a8fdf1fbc557807d2c1629044e093e28fdf1fbc1de9791153d1fbe3f78aa700fa0984b008fbd084e10bc23d8aab06aa351c05281f304be02541808f148fdf0ec43e4c43f2c0101f603b807500e60154028805300fa2f623dec51d0c591e861dc8353154d1dae04d809d078604822e4c42708ca148eb008aae89b70ebc1df838508ca2aba03ed45b00f90af61ef81db1b2908d638e938b0a9e2eeca53926a845f027c05090ce80fb0af4569809f00ee01d4039805500a202840298235159601f4867964a80fb01f415e8ad3045e1c7426d84270e9e1f540088abb118e236226dc4db046a2b2c03e822f0e3a027c05085230e9e20643ea88688ae3027c04d92408a4701f4117871d0e9e004487687d289b72a9c15e8ad3045e1c7404f809d0ae21dec29184da8ae301f4117871d1d49148e38e822f2d2e01f40fd8571054a36742e488430f76496c3aa815f02aa148a2e4c71d0ef217247dc815902aa154c00745c98eaa1f2c28085cb02ca4aea2b8c1fb22320aba1fccea32f0508d603e8aa700ee01d4039805500a2014c7d5964b046a08ec109809f013609ba11ac22f1d7901f638e826100ee01d4039805500a2014c52f807d2c9608d411c81f305b60fe466a8aca87f30af4569822f0e3a027c05087d707f101f615e8ad3154e027c04e807d09b72abc21f83b1098d0ca63f68d3080fb098452f8aa7045e01f4194907315950ca6553826114be01f4103822f0e3a027c0508329159e337c7bf87d507f31dec40c886880fb1d2c15e8ad31a621c7413084db019201f45e8879907f1136e38e87cd0fa2210c8fa43f980522aaa194c3b91fa50af615e8abf0e3a08bc3fa832912f257fc3fa874d2bce172ca95432984c208bc15e8abf0e3a1fd43a695ff154e297452f86871d5e1f343e896f3105e21142e58c53001e2aac3668da71e06500a15ec22f06522b3c1fc83af05790fe61948acf2ed21ca41308dac8653136c565872904c2027c05083f9155e15c42e4886d149236b43ea832911c517261e183b9153e2a9c8e484651d3115c61fc8929155d0fe626d8acb045e1c7404f809b077e29241fc827289b708bc1308069159e136c4938aaf077e08bc04f809b04e608ec75e44db8e3a20bc3f787cd0f96224c4488ec505f2172419d8c151d6908be13085710f4208bc56791d112465da439b8df2845f1e842b883af045e1c7413083bf07860ee45578a9f154e11946618edf06a60e144438e31136a136c2be876b25a91e865698571075e014c02a807300ea01dc028822f2c9609843d08acf077e0f0c1dc8aaf153e2a9c33b83531c62076c38e87bd0faa1f5c565878f1262) (ReplayFast.packedGroup 6 0x4cdc383870915162a0c45a876310321b6c54d881b09dd1b6e4828903287e18a2320ce210c5111a6549846915360bfc53d80571b222a2a234c64105fe29ec23486938d9e3e22234c6db14ce11a434983b906a629aa36dc2ff14f6190407e866b22ce3e243448a7f0d6a003c4658c9d27611a4e32082ff14f611a41d783bf1eee5e54539464194c6190453383c308d3015c01a8031006e09cc2348d010ec60c3c5478a8b150620643f68893112e1e6c53b86838bfe15ba320c035006200dc6808a8308d22a3c545879d0e2e1fb46e38a772c4e41ca294c22d1b9e0f743ce822d06720a4c909933b08c620045f187550e324f6429480d9009917ae4008ea08b931c646d7405780ae29ac36d933688cb033408e8a6280af172454d846515261d5c01a80370bd629cc1da8d0115064cdc3b1870710322a2c456835b01c229bc02b8429004e2ecc60045eb8b92247c54d45c988d22a3c4928a8b006e00d46808a830e2e2a5c0028ddb14dd148e29280e089df5c24547446588ca0fac54d4465806a00dc495846489b3474454542ff89b20bfc53b44d9806a00cc01b8761114636e217fc035006e432c17f4469806a00dcaad4465aab62a3a17fcd01150501ee1f582a880ef540c259830b09b101d61a9825526de0f2c675925f1ada0e1a039ce131d9e233c5bf4069855a0a940af81550b4201c202ac0931e29014e5bd806916f90146b4e8dde805700ac567867500562b3c1f58ad700a200ac567807b15461e9c234405180562b3c1f58ad709de2b4c039807500a601dc028805505fe3e2c03d8aa307b258ac461964b12561192277c02b159e13bc2c08aba89df00ac5678069159613bc55b807300ea014c03b805100aa0bfc7c5802b159e0facb898ad689df00ac567807b15460f64277802b159e01cc03a805300ee014402a82ff1f1601ec55183eb124624ac3348ad715a62b2c76385632c9513be0158c97159d11962b18aca85ff01ec551802b159e1e541ec913904aa5b7c341892f0cfe24ac0268d57067e0bfc68d44119cfa349c76444018c2a003a1cac6350a5a14947eb975c85bf1ea430e8e2326b2396441e800f03a61c02086c91b0c1e389c41e8394817b198c31a40a1883e027e0ac8070805700ac04f8aca805700ac5578401154e0284b00842915561f2497f8ad2813f00ac5578401154e02843e48ad3021a027a04ec3a523d60eb204dc2d1005d00ae01580a1013602742088a9f017a432409040bd817a2adc015807b05be2a8a208c0bd156e00ac03d8aa3045e0b7e55982df158610445d642df8a760b7a117c1db07a21a043d18f9700923aa492e80fb179a01c40c796d5001e184478b92c8817b01cc03a805300ee014402a802b00f62a8c1e88a211f161004553822f15a61194277835b23262aac05e8ad689df01ec55180a1013602741d392e50fe51196015807b154611ec249849f2f2a3bb456b8cd115961e7419c89311d621fb4563422f80e601d4029807700a2015445d802b88022a9c03b807500e60154028805300560d6c5558005113100ae2328ad708022a9c050807b1546026c04e802b09265e54555800515a624a41178ac3272203b408f8a9f01fa076c55b918915761b24b4387011caa17bc2f58d4e845f10045538493155600145698929119a11ec03d8aa307a21d5c6688acb067208bc4028c6d182a3ada117d7950c2a01ec5518339093a21fca1c83e127c6303c8fe402b80a60154039807500ee0144b25807b15460f442008aa709de2b4c117802b12622b2a277cc0d08d30434565402b80a60154039807500ee0144b25807b154608bc05e88c515962aac19c84e709da109c98481d311b2186c3ea84690055119603d8aa308022a9c48f968f26b2594c6d58aab000a2b4a200d473153e01ec55180a1013602742008abf2b6203340904401953e0d4c03d8aa30796028404d809d024203341c380a100f62a8c1e584270de22b2c2008522871b0f2c3d18914821b0e3452440a1875e043454f83bb07822a9c55780a1080229245654401814201ec551893108ce119456b8ad30992100226dc839011913264628931067223d423d8c5b2f12139c0e984272dfe39f437284918f3a3432200c93100f62a8c2338ad708ca2b4c4628339014223d423d978909ce186c21396ef112d028603d8aa308022b2c40c8e591566026c0508a410ade143c298887d1f5a4f8a232c931067211946a181d918da239a200c07b15460d4c40c8401071a2b5a200c91f093e5a3cbc3410d80f62a8ca398aa7076a2abc0ed810d1596292440c838d15ae247c24f93ed2f0d0e3640c807b1546026c050881b158e2b0c12a871d0f0633ec2988797208509be1af96a0821b0ebca398aa7076a2abc457807b154601dc03a807300aa0144029833912625db4277920b08f6124cbca842715ae2aac08688cd068e1e743c891912c963e2c55d870929fa100434988f6822f1e8c96d409f95ae46bc563407d8f7a038203dc7ef159e027c1e18a9f00fa01ec1df8aaf27c61a040ed811722462b2a08bc90104dd01ee3f78acf013e0f0c54f83bf155e0ee455387a1075e09bc476807300ea014c03b805100aa01f47c58261227630c4bc9916522d211ec0f98aab09b6585c47b88f50d6a206c565866b00f5027e04f809b013a17242488ad304e608ec3208819158e045c5579601098a))) (q (q (ReplayFast.packedGroup 6 0x5b4c35c8a5116f500ae01582e2936300ac69e496d8056424a4b4c02b27fd00c6018802b1bf9259e018802b226d2426018802b1211259601580312ebd18f6018802b0c79257e01580312ac90226015808892b700ac01895de92af00ac6ff4955805600c47fb4953806200acb70494f806200ac5044935805600c449a4949805600c455a4947805600c4a9d4945805600c46d84039805600e24a1c0310056356a4a0c02b1dd124f60158db4927300aca07493780562f52493c02b1f1d1fae01587ea922f00c401590b6889300ac2244905805600c44b24903805600c4991448f806200ac2474901805600c44e848e3805600c482348c38062441245dc02b00622a92226c02b089922d6018802b1e41189e0188626913300ac8f84833805600c487747f380623bf23f7c0310056473a3e4c0311e8d1f0601590dc8f4300c47f2477f806200ac81b476b805600c47a8473f80564052006c03100191a4601889388c9300c40158f6c8ae700c449e44ef806224da26cc03100562ed2232c0310056257a19dc02b0062256a17fc0310056252217cc03100562552041c0310056020a15fc02b128d0af6015895680c700ac03142738056254a138c02b17ad08d6015894e842300ac7c141d5960a2c0c2b18b08836b17ec3734153806231e209dc897215a0cea091c3a90f820e9208fc62d13e614ba08cc7970e3a1cfa059c91d19c6054a03cc2f91d4d015e76788da806f19eca02835901ce1a4201ac1db2f2d00c601a8031075e01e417f8a930ae629cc02b8a8706a600dc53183c314ce023412a80930a9a15f45454037806a0d4c03c857314e619ec0738bcb2dba4cea01ac031075e01e42b98a7305fe2a4c02b8a8714d60ee41dd8a6714c61e5c024835f04de09547f8876b2db500ce1039150806301e43398ffb006e299c01a803104e60c3c0198a8300f2136454b857314e60bfc5498057150e04ec3eb8a8f0f1e20bc72b4033806e299c69b8a6b00f200cc7338a62806700dc5338a83006200d41388211040e34dc53580790ce615cc5398057150e041c025803314f6153cb82942e806700ac26c8a97006200cc5088fe1023e047444f88a30c4205e446b8de1202900de03c86730ae629cc02b8a87006200cc01b8797023229ac73383dd14c630140598a7b0c92047c08e86b50382033473793d6816701e43398057150e08d45454079816615cc539812314d601e454781b5075e0d4c7898cd3151506d602b8a87016615cc539812314d62a545338035006209c4103812314d615cc539803100660f2476b84651915048e26c8a970ae629cc02b8a870f92048c53182ff15260ee403c8a8f0166136454b857314e6015c54380350062001453782731a6e0c3c624880f09260f4c98481d509c9048e17f8a9314ee01e45478057150e00d401b935b040e084c541905d0e2a1e8203cca77036a29ac15e8a6700f2048c53142bd89b22a5c2b98a7300ae2a1c8e682ed14dd046626c8a970ae629cc02b8119150d048e26c8a970ae629cc0028a6f02464d120daca77016615cc5398057150e2a545338edd00f2298c33b82bc80f300ac17f8a930ae600d401880790066284401b83c31b524d6c139856f023e0afc301817909dd02ce53b82ff152615cc5398031006600dc059877f14f615b42b786470c92143c301889f114e188435a8a7f0c5a19dc53187ef14d618d40668da914ce06d454547ef8056136454b82ff152615cc01880790066284489683bb1d1213bc08f477f94ee197c01880370efd1f265338119800a473453740b3951e15cc5398a77126200c40198037016629ec2b7856d0c9217fc28786b50c6a12ac38080cd14c6070408c40b38ae629cc498865f2cee1f24059800e8f93015c54387958d9e5e02059c057150e02cc2b98a73230e20ec32f94e10c3618b44b88ca320ad054e783800e8167015c54387850e2a1d342928faf040e312426c8a970ae629cc8c381d30f9201c43ca815326764c2453580b314dd1e561038221044e299c3ca8a6a82a751dc0a981908f2b0bfc3ca8a928f9315cc53981d3012624c4bca95b68f2b0ee47ea44d98ae6136453946db88b631d22b9c2ff152615cc53383bf006200cc01b87950db6298c08e80cd0c6218d4339850f14a91e563ca8a630f92432c53b47c980ae2a1c38a82ff15260efc01a8031006e4d6c1038d610ada2a3c3d0c50f0f0a1d423cac031006e19dc8168a770eff286c2b646db806a00c469b827111c629aa2b9c57314ee00c401b856d0a1e1b6c53186770c591b6e01b857314ee0bfc549803300621b6a378c42927c91b6e1e0856d023a143c8504123806200cc01b80fd14f615b42b786490a1e17fc35a86770dfa048c31b457380ae2a1c12a879706be1bc42a685490ae61b6c53183d7206a39543b5c72124bd1b6e17f8a93006200cc1e08673200a04722b9c6db14f6015c543835f006200cc01b933f075e0f5c53186730c92047408f86b5019a07042b986fc8de3015c543879704aa1dfc38e8a8a8db7015c543879704aa312c2a786db18651b962a7879707a25b8c5e086db9a9a356233fc3d1144113be4a390d088d3127c61e42ff80ae2a1c2348a770f260fac33f8dcb15362a5c46297672e922a3c53982ff08d25c3c53b4469806200dcb1395c685ff2a0c5df8c8114d5015e17f8a7b08d2015c3ab8035006e) (ReplayFast.packedGroup 6 0x2eac4f494c70cf21e9c9668d55181f14c46538654981718145fbc06313bd2f8e99a87a713d20fac3d5c23720d91e9e5ce83eb175627a43d394c7266a571c28e888d1ece34b4a4547a793d22e2c5ca83eb1aaa158411b95cc8cfb0fac33e96bf1b8a1e9c3d589e905063bba3c6cdef2b8e150e2a188ac8cfb27a41ed87370f1a431c5f1835b0cfa39243ea8dee97c70fac495948a8cfb1e3439b83db210219f45f18f87175e03f47bb85f707522fb60de8ce897c70fac0298b9513d22dc45f1892b0f612f8e1f58bab0f4a5c4c5d1478da10219f43c6919b176f27a41f58bab1c7e55dc5ce49e9976e1e1c8408bb71452130c5d18787169e5c3c5b08af313d22edc33a83d921052ede1f58bb7173a130c33a962b2c26522a5ead5c70a4a34b48329580976f0d6c1fd8b9c93d327a458641f383e6097a5dac4a91d35140e38c85030e990d5e1ab8de8950b502438a878715092ec60c49782924735bc007490d9e563c7459e48c187a20d7c12a938890f33fa48f6400d914a0d241a58735001a465241ac3d71caa0ea23a3c2bd134d1b8e4b984648c271534309858a8c1710fc1bd8f69019a360c39a458981f62ec2238c04907ae11c403885890a3a0b4c1268e550dc50b4e14782d3052111c6293860b0b190fe61eb8ea8827f1ea409f43799b324b3216acd930f61059e4da8be082770fac029c13b0552248c58088af1476059c0298b7f14522d0c9a682d516320ec447142d582ce1dd45bd416790b60b5466b816685ab04ec15489231c89059e1bc8ae702ce04ec19582a912462c045a1934d077a1d1c16a437990b604ec1548923218e391216acb7f085e3df20b3c16719ae2c6416a8b7f07f22dec09d832b068e248c580807b16ea084c0b3842718420de41d783b7019a23047968ae687f304ec19582a91246216c01442d59166059e213813b02ce04ec154934d1686248c58088af00a65a1418e8ae7077a12fa0b3c47116860aa409d934d12462c043ba8b7b1efa0ef45db8ae682772434491807b16ea2ed45bf8b7917aa2c641fc887916862efc5bd892b177a1f540b384a7094a5bfc00786152c0e04ea0b3c879168624345da8b7f00f62dd45ea8b1912462efc5bd8bbd0faa24ac1ad83f91d822de416a8be317da01c4152906f02ce374cbc1883522bd2fb65da8b7f055221e45a1807b16ea24345ea8b19177a1f843f18a3b02e21cfc6fb42d586b60b54b358479031235ba43cc3f9084e01ec5ba8bb516fe0aa443c8b7b125f1f5c73e487987f2114c984892f16f2248c5f68bf709ae21e48078ef90f1a0cc412f886890f321e4ba44bf78fe2186c49794392dfe074c6cf4beda6121fc424b849509965bfc5ebd4390c2a186c7a9800e87f32f5c495892316022f5458c8b79176a2dfc48683f916860ec421f8bbd0faa2fb423d84a7094a5bfc00786152316225a5f6c35b125635fc20e841f054a0aacb608be304be0eb40d996ff195e003a5f1c78d105e224a5ebcbd516322ed45bf890d00f62dd45bd8bbf168624bc1fcc3d51976124c1fc8d9c97ab0f3c03d8b7916ea2ed45bf82a90cea22f44958b7b0ac62ddc38e8d9a976f01ec5ba8b7f121a5cf449590e316f52ed668a8b78921b0aa448692cd1a2a3c7250cc82109b1248e03d8b7507d619d41548a191256248c5bd8b7f0ac644e45bb4a198cea51e2459d1d116f101ee5da807b125e2d0a03dc07b176a22cc4958b7a91672864459881b176d286650c8b78976f5cfc5bb4a199b8235c419548b395ce4eac5808bb511da2edcb878b55008624ac5bd8b771036286496688f508f6370419583bd19de3584103823b2c5222cc6ae936716f12ede3c38715176a24ac9d584b517aa1d3c8138bb697ab1f5433a908314322dfc1e78ecb16312f4638a8dda9783297c93d4a1994322de25dacc7d17692ede1039030976b39941f584c30552391456bcd7116f12b4e1aa9126959f11944c9824495971c54b72874e958f3e94296808e958706046524abf9ffa0774916893295775be48d44ab783e6048a34bc69715e5048e1ae8122956b0384080921a9567263c19d4aafa6b2242a555c7172b4d2a9e10f948c954b0d4c5e54aa3895255445fa4aa1811618c254fc52506c5284e38f8a1295372f3c4b648018a5a200254bc8192a792a4e04189a706412a3e32b935f07e90e6607083990195200e035880305a62f8a545c79d122b0f2c48a4a87adce50ba541c5310ca929fe6c68b9c94f703bc108437d895e0df253bc65f2c6d29ce126956a94e3186c2ea4a6f8ea642743aa4a6bac921d4a533cc7b1076298e93e800e94bb56245934a5b8cf618da52ac65f16e1294640d8a499972219a520cdfb173528d604a83d12f2a31622f5c22d079617ac90b480190021d52510c21f0835286e0c1873e826b286c09a85ab20b5286e09a801902c6285e048835b094e58b2508c95111ad04d60b181350d4512de25b8b8c826b04d41b181bd0376284482d413586c6024cab681bd20b616bc0368163084a3cdc0fd8e9f02c64fa431a81bb037a04d41c083aa826b058c9f4862d0c6a06ec0de9129026a0eaa508c163083e41bc2d18f27202201c2507d23728be3cda506c81f22b9282615690fa93ff15cc23249fba6962dda4fccb170c422c62431c86316d1274619d823493872c5c58c8e7b162927065828563160526ce98484e685c7)) (q (ReplayFast.packedGroup 6 0x27b65c0891b19a9267ea398ae6933b378450d484d8e121b167fd8b748a271074212845f2f050ffe1ad8305061235bc20e8bb107590fe640c885b06b61ad42fd88f32cf20fe442b83051ade4ed41fecbb108390fe62fd8255108a4d741d64195922246bc6cc80c5120e21349ac4151896a0fcc0028b7f02a24d345c091af16f1054609d8b7d1a52081c0028b7f076a0d1c21483750d8a0fcc8aa84c1097e3d8c58083ff062a22749a383f916ea1c5caff87f5207e1e2c3d18b7716aa054451183fc82a305e40ca80af02a225f412382f91212317a1fcc1c102f210a41a38a3b041a0fe480683fd032a02bc0a8897b12fa25dc2b982bf0112144c39843f9819a28ec4d0899d13320af404487310a2614542b98b55019e2b9c33d83f887ff10a409d8b7d076a13041a3837502f2455469483ff133e51d2362c42907e604ec5be83b5096a2dec6ac8b81121a4d346e089d51956130425f917105d20be44f68d5b0d8935665bd83f31af61ad46ac4d7b96f600146018b7e9ab72cbc0028b7f1ab21ad46018d5a9aeb268c1904d5b82762df41da8b2f068e10a41ba84b5170224349a686c3097e1304a3a81790fe602bc80e4d59965e00145bf89d50ae22e02601d17d18060df21bcc3791d9d355e4688ef51aa75d4c9664d478e2215ca6a1ce951c7134f606488ed000a569458c8b7927e61e2269bcb9701922dda3c4cb7501922e321b0c361221d0d7638a835d06be22b21aec7890e2a14ac6b4835306ba3e02698d69705610e861d0925e9a4f1f443e6950f0bea496a110c2210f164a020c5c06d0cbe062a68dc02915ed34560dd93689a2718b4318852728ee01c262ac3950c56198c3a941af8672139c62a921d035e20ea20ac08327a508060898902818f22b448587cd082a1f343e5953f0402021429280c70cb930064889200953f2a7c6004ce38e1234041798ace99bf143c82e4cd98a221cc266bcff50c6218b406d80e50a5a1c6c6f84ad58a5a2b5266acce31c4e003c314962086870d0cb574cc390be24240ccc4bf0332131a135c26b10c90de646892cd1dea246c4188378997f46c42104cb7888650724f1c1c7098d26461e18fb691a70bb445d8b18810f021c65f8b92810f098404389e310b62e0c1b284b52a9e234c97f8b9491a717141d88213148610fc46987e306e63da41bd834906961cd40c0827312d615cc069851113222d62043c9e31706021c10983b11ed24422043cb83084e10fc5ca9109010e38524f1cb8304260ec41308a4317220c7465b85bd2eae43fc13a89e30306018c4e68cc322123ea438585670a2d330e13083b1042616f4bab90ff13c641ec66149e3896a278a661c7d51aa62e5265fc4b500f532de5c8831d170621b43eb8cb71729278e8ab89e2996f0c7410983b104c212d44358e030faa17143ed90ff1f9e354c4f1ca4324620dec8ac81790492264c139407b80f6014a2c1c61d2996160a4c8c67321962e0c10985610776290c7e191330c164664b678b8f04e2018c11a8b47118626444d289cd0e6a145c00589e32ea6538c5cb4cb38792186c30a97952f1132be8848b06993b0ce488547a7979e454c60f459592621e7419c8e7f24390f6611590008727282c31e42bb8f4e1f3a08fc8d107d60aa433a807b023e539cb158029065635c45a4411f80f62d1c08f892b2586130c15d8594823f24ac7128afb098636045a2407b80f60f645c183eb0552231408f8bbf25862e4208fcc9d00f60e4c1ec8b8307d60aa44628bbf023e2e421ecc39300f60f6496182bb85760cac08fc35b1dd624ac39b8675023d327615d832a87b30e4c1f582a907b200a41958caf07d619d403d82a907b200a41958393193a0d6c7759069194e2344b0d8cb30d46531c73d813a99670d6c1b288d11ade18c406d947724de129c00781dd2ce532be834835b1dd60fac154867506ca234435a8ca70c625d0c9374ca7818218c264ec3eb055200a4195867506ca08dc346835b0d12003cb228d6f20a2439a1ecc6751cbe19d48e083eb05520e4c03d88d1298e08dcb0d853b07b222fc5ea813b05c6188464e835b22fe11ecae08e3a993b23148cb4bd5ab8e22346969510872701ec1f582a912a23b2a03dc6752c56130c1f582a9118a0d9464e802906562f5403d8d710726329c583831d18b643d43ee97731c3a47b4baa88f317b22dac35a8171212d329e1f582a9098600a41958ca59ae22e6264eca310656325e6b88b8e99235dcc70e833a98fb463449a4c7bad0658ca63cc7210e3e0364ab34c5b863638b262cc2ab2ae931360e880fb028121e643c8b16987b1ae466287ab0d32091c0a74c39865600a41544c33962e2d9c5df8b4098434e743144c1d984230744854c21909621349d0800f26e64674a56865c983b0df42abc5571aa2197255ac37d120d17262e48ab4828b05146ce4be3815e05cc0a74bb7847a47da51cca390b9e56fa504d17f162d014e02996852eca014a4f4c15f083d1eaebb98a0b09b11e4e1268a0880a7014c4958e2513d22e2c3c9877528da19d41f78b948f4f16a40074793aece014a336cbbb0cda1e4cb4c405393d21e9c0298d93176d1e9e33a913900a519f628b873480a71e9c4f483eb00a615843d5405397c62c341f589e917162eac5ca87a72976014c3848d550cfa2bcc5298d07216630745b8955d156200c48c44c1d87d6) (ReplayFast.packedGroup 6 0x134c275830f04da13843ea8fff1436235a270c23b1afe32541ad8d9d00d21f2c39193d10759134e04f8b7b1cb21874498819703b2074c669800f112e16dcbc284e100e2097c2ce8e5311560e920e0c931066204b40e0943889930a145bf809f16f6047458c84c90c364c2451144c9884e13243ea809f16f60a145bf837911b11326213809f16f60a145bf83790b1224c40cb811d163228ec4488897067213741988b012f0e2e0446d8005165e1c0498486b5144a16c45b284c916ea084c7e189cb0e7d132647b8a3b0f361e145aa8b7713f6390c847893b0a76228c31281a304221d82142c28510162dd2142c285013e2dec49884c8850b027c5bd893102762df408e8b19084e115460a8b2f0c36201444b83391e4a2c0204fcb79013e47445bf409f823a2c6451d88d116f212e45c092cd11a62cbc142912d013d0a162c4844711b21f543eb8b75153e0fea04fcb7911a2065c08e8a3b2596234c5978e9b09a61f543eb8b750e2e1f2c3e682ab0c9a236c2138069083e0d8c28185a71766003c3a981d3151a0a1c14284e480d30aac1528069001e167495c809e8c9b28ec3ee873e89a7234496588d70946133640d957716ed128e46892cb147623cc764864d149209c43e4886488cf174484542fb80e2003c0aa8d9c832f047458c846716fe0bec0cb8b7b0c2a125c5114197893e2e04233819685f7127c2338b8105f62dec0cbcb7f023a28ec469819685f7119c5bf82fb023a50e43ea8c8a88cf119c24f8b810946445a265c88716f1128e494847b08aa13344868c8f0e01119e2339794892f1254927446792521834b9742fb823a2c6426982fd09960bec233849909462cbc007861516f623941768b7e88cf22244058b8105f6125c5bd888905fa11ec233449785fa047424b8b1891130bec2ff84cb05fa134c08e8b19156e125e30a888f1112003c947849714462dfa55bcb75061e2dec43687d50fae23ac5bf42fb8996134c08e82fb16f62adc5ba88e516fe1f5c645c4932d752ade55b880b16fd2ade17d8b7b023a2c6455b849905da2cba55bc2fb16f6234417e847b1702119e9668cd116ee1c542338cd12a7a2dda233cecd16f10bee26582fd09a611ec17d86b526b22e042338b7f09935214475446786f223da17dc4d109a61c020cbc493165d04760cb8b7b126204742338b80823b065c5bd82fb06f232cc08e8339099250e455b958b03b2213208ec11d05f5321e8398b7898d3010c29d8943104e408c47a4bc386720f7427344c987ba1322563c2c505823c4255bc4272676236430d87d5287127763f08270909b334c5bc46e597ae07060ec8cd2832f07045978493032d070617d84b9170216243728b7711a24b344268ec911ee20645bc8ab70d862d940e08b55158e4dbc6188b0113ba2b9a563c71d09365e549bd8eb91a9e354479e4ab789722e0417d88d1259a1b945bb884d1d922de440c8cf907e60d4c4b38639023a4dbc0468a9519d6023ca39849d0b3a041403792bf0f9d213623d936f02391b9617d84b91702158c5ba8353158e047225cd75316f10bee4598b7e838318e44628353079207045bb86e5032e0bec5978b7b19a2121c25c46e58d1a5e5217dccb307920d4c1d28c87032e5e24081806f1fba2de403696ff0fe24f7ca1c859d05f6003a25cc3f3118a334440d847b0912385c1d28905047631a20e0c6e50239065e64392212f062f0a08ec3c906a63c4c58081c121be14e41c28ae7019a081c0cb9435150e022c93989b5097204743de8b54823b04ec5be83c90b12047225cc13b16fa0f242c4867316aa04765bc804326b61c8c11d811d01da0eacbca85a70fa1065e1038ae7096a162409d8b7d147616c4426867309722d540218f11023a3e3409082c1032e072415f8982909b081c57383c906a604ec5be8671199a2d520e0c3c91602109c99d844f0b622cbc4268ae7156e033425c862d0a4e2d542d884b91aae162451d8043024207044fe8b7b2182236c561c17d0e7d12e66ab84b50b12197c3398b6516aa010c090811d01e2236c0be86af0972072255bcae70b62355c1e4858902762df451d8c8b21ce081c55b867316aa010c9ad823b1e22491c5c08e7d11b60b0c561873e956f322c55b8ca8909b4cec0ed80e70cee365431b85271db9162609d8b7d0b12213458083c3133d21366cf8b7b0b1235ec5a183af147621341a9808f0b62356446b88d9084e286c1628385086e08b45978b75183e47345bb4d599b3e2dec2c48d7b16861f5c6ac4d9f8b1235ec5a183af02762df4498892d1702360c57383c316020d4c6598339011e132444b87f116f10f861a9808f196624c44fe86fb07c213340878ca999522a826c8c3830c610f861a9808f0672139cbca80f307c1360e0ed867713fa365499d958b006e3b726bdc13b16fa0f044cf4d5b9dba28f2264c819099135665ba8ac7958e2de24f8c7092296257a426cecf113a16241d78c7713e2179c5ba4589909a2c620e7c1cf0b11213609d8b7d07762b9c1dc8b01076a2d0c1d78d5718de2d940028b2f09263b0cbb68b7716f621345aa853b16f25d4c5c08c2b103635e47648c610ec61b0c38882f1159d213609d8b7d076a2d0c1d783b916020eec5738005165e124c7618b772eda2dec33b8d57045e21345ba87d706db1ccc1b688d898df19dc6374c5f85e21d8a511c005165d)))) (q (q (q (ReplayFast.packedGroup 6 0xf8c00d81b10a262c047ba953d065d06c62578b810d6a027c5a183e307fe0de41358b65099a2754597835b11e6282c72088d11dce00fc57386770b06175c00781b1036e06ec937813c8b071d5c42d8502899b12bc5c086b5013e2d0c1f183ff06f209ac5b28b5513aa2cbc1ad88f31416390442d803f099a1d5c9b78b010a262b9c1e690350bae140a289c4af17021ad404f8b4307c60ffc1bc826b16ca1d5c4798a0b1c82216c82c850385fe42d2266cb55211e28ec5bb89fb1c8614ec49d88a30c4a03b43b0823b04220eac1e58b0087ff2dfc04f8b43095e2e041f186b513aa0ffa257c3e3123636345bc43e387c62e049ac8b7b007e006c25786eb12222dfc25c8b2f06b62de45da8d6f055633fc3918ca689970aac38b8cfe8973027c69e8b42895f2e049348b7887c712bc5bb826b16ca1ad45bd881b29462d541f18b7f007e006c35a867300fa18b428e8b790972385a264cd7b163112e674d8e971a2512be04f8b430d6a2754248cb2f07f355dc5bc43e3918a027c5a18b7b0d6a27544798b2f099a2de21c0cbeb16ed0bee44986ef112909ae1f186d11702027c3678a25007e1ad4135934d07020fe417d845586b63c54226cbb108490fe63688b8107c64b2c09d8b7f013e2d0c58c8bbd0faa00fc51286b504d64d341ad86cf00364ed41d683a707e20c043358f150cb23b049df8b78870300fc51286d11702027c1f186b504d64d341ad86cf07f20eb41d383011e2a0e0487343f98da22e0404f83e30d6a09ac9a686530c9e2de46cd872327590f8e1f1809f16860fe458c815107ff4bfc59743f9a49a0f8e04f8b430da22e0435a83e316f61b445c08a25007e1ad41ad83f9075a0bec28943f9847609745bb881b11e622743af42fb85562de201fc03f095e1ad404f8b4317020bec1f1c9d5165d0bee252803e84d74b2c47b403f837a11ec04f93591e7238cc2f985f7007e2dec5c086b511ee4bfc966403f86b6027c5a183f300361ad401f809f168604ec5be8589077e0ed41e08b7f16022c64573845b07c62de201fc85b02762df45c08a3b11ee00fc5bc889d259a23145bb8feb0e3a08ec12a87cb16021f5444387f51c064f340b88b751ae61cc488485bb0899006e2fd8455003609ac5c040a196320544597401b90321ad470b88190d6a124400d8fcb16f1006e04f8b4302762df447d8b8101422434966958300360efc1da83c116022c64573835b23d1006e47d80a1259a24945bd8b812b06243445085fb06b60ffc1fc885700362c0438e81b703763a7c65e8f27151a0eb421388df16321db41b9874f04262dd2050c8fb1f422e0204fc09f1032028435a84b917020bec4948491a59623ca22ac30b2b090bee25c8b81013e028435a881911e6243492492cc84d74d644248b78832f189445440a1814256ac5c0411daca22cba050c19716f6027c08e826b11662dfc96582fb0fae1f745ba8b7908aa124405084c909964c24281819716f6027c40c8cd111e6236c0cb811d1632069c0ed809f103228ec1e9916908ee22645b2822f05e24bec3b144cb84d622cc5bf92cb05f602840cb8b7b0fae132c5ba450396ee210c270c3d306b640d2265c06f00da19dc9b044c984d622cc5bf92cb05f6028408e819716f61f5c5ba8b790e2e11543ee87df147619dc39f8ff502e2128c0379360894752bc7a040a1823a2c640cb8b7b0b122de43eb8b750e2e11543ee87df14762b9c05084272612236c296873f0ea6081c8cc40a1823a027c0cb8b7b0b122de43eb8b7508aa124408e80a11631124623d849719a2210c5bb40a18e2e35fc24884a30a4a3d041b182a50141128e3a98635040e03348288377068a107a248c06d0a5a18d411e90510186107a22acb7b1476234c597426b8faa0bec5bf826b03b2132a135c7d505f62dfc494819716f6027c40c826a85f7065c5bd809f1032047458c88c511ae44b446c84470945065e04f819710e20bec8b0884c85f7027c35a82fb170220fc9ac42fb813e065c17d8b7f06f235f217dc87110e624c44028c6d182a07642758701036b0c2c0de85fb001d065e0cb8b55126230345bf809f023a2c640028b2f05f6160c08491ff03a606d217dcc0d16fe0de40cb8b550c3a24c404f88190cce53344f64197832e12445bf84c916ea0bec5bb87091262027c40c811d163223ac2138455165e0d1c1ba8c61019a439c5b244c99262047458c813b16fa0ee41dd8b0115ce5db40ed979527d6132217dc2fb013d13264988e9d286112465ba809f10320de4b7a8b8111e60a145bb82fb905e2de2142cec9034e1c246df8aa9229624120cbc19716f1070619c8490832f24c404f8819023a2c64a2088312dfe2dfc5c092cd03a623cc35a8005165e0494380409f823a2c640cb809f16f60a145bf84c9038216545bc87ed0e2e00145978d7f192a1f2c52f8069083e0d8c5d9875283832de408e8b19050a2dfc0cb809f16f62dd40e08005165e13242c4893109c2325428182ab054a185430d82fa8a0732546bf8b750276224444b830f06722c043d9821304da1c7411d87cb00d2107c1b185070f05138608e8b19032e027c5bd828516fe0de42648fc3126228ec3ea8cd311b2235c0ec84eb06722c04269d13314350706264809f16f60a145bf83790b1224c40cb811d163228ec30e8e591602084c0028b2f16f235fc8998fc30382) (ReplayFast.packedGroup 6 0x17142418485050a278439f86af067607b416389e518fe0dec4e4832f822a3a32142c43f00ba07148cc8e8915820d244d289890431098e5bd809f168602845aa8263163251cc57383ff16fe0a142218c4511b50a160508b5516f6098c58c83530362027c5a18a3b050a236c6ef842708822f2c5738043056a09cc03189c913be461474642b58b7e361a142c13b16fa02845aa8353013e2d0c51d828511b2109c2208a1b179625a42e08fb115cd0a1646a85c5027e1cfc357848503da0c5c163828484c704ec5be80a116aa06c45ba809f168628ec0a88b2f25fe2dfc6fb8ecb11c61f542e28483090a098c39f86af041e07b418b828593d63c444c281c684c710fc09d8b7d147632dc0c095ed06f6375c452834b040e098c7d78b7712a61d820d8c381056a027c5a1858901422d54a6488c516f206c45978a3b16ee1c249dc97751552158c1f1842711b604fc39f84850302136419d89b913460cbc6b28b1908ae0fe4b0e88f105090fe604f8b43056a2ddc2b18589118a02845aa8aa90e125dd451d83e3084e236c09f84850676268c26c89b9065e53249dc873f02e223440388479195251cc32f8ae718d22d921f1c2b516ee158c5bd813b0b1202845aa8aa90e125dd49dc809f168653240d88b2f118a1ca45bc835b14760f8c46d88d9027e1cfc3ea847b090a05c465b8d7f083e107426c833b061e0a9403489b9134601c4197861b04c217543d98521112a057cb7f43e38ac6162455487092eea4ee4a6488c51476110c21f895f04e60af458c848522e225ac4d38bcb098a2b9c190804301a90e060d88490856b06c459782b507f22dda15acb7f03622cbc1c0845f01422d5415a92ff16f6006c384881b1a1231842988b650cbe3e2445890e6870306c45978b7f06b623a43ea83e321e60e045bc43e383622cbc5bf80a116aa4bfc5bd835b0a1e2de43168beb0cbe2ddc6858b6485f70c747d482131b92380a15ac1b1165e2dfc97f8b7b06b602845aa813b16fa027c5a1845b12f22f2c57382b516020c747888b79040e52cc3fd8d62856b116c1e596bd0ff62de20d8c0a116aa027c5a18a3b119a054458c8d7b06a627540d882b5084e10bc2158bcb16fe2b9c1f182fb130e08d428a83ff16f6022430187310e72380c8ed43ff9bf22de21f1c09f168639048b881a516ca4ef408d42fb813e2d0c24088cd19560cec67c8b791bf22dea15ac481119a32ac4ea8dc1098212fc0cd87f305d20cec4b389ad137225fc4d181c7056a0bec11a9153179e0ae498e873285f70ba4030851506425694430885f25321ac42e385330b2d0ad6655831d18d224020d8c09f1686054458c8d7b090210b426081c5133d052e1b9852d17fd04fea13948f056a1cfa050c13f0362432c5bc8b7516ee2dec04f8b43003602845bf87d70ac607c45c085d909722cbc5f9881911f23574053819315722b3a050c67316ee2dec5ba814b014201f48ec8399170223a439282fb165e25e4982845f055a48642938bc91a4e17d431b82050812215c894823908aa4ec217dc09f2a322d0a050c09f168601bc03582fb16fe52cca95845d01410bee00d8563170212e4597835b17e612a41528819108e11540d5cbe7014d052e5ba8b7b16f2052c3fe82dd05a22dfc2b182fa82972de45ba8b7b0ce6006c03e814b16fe205c2b18e6f170212e45978bf3095223e43dd81ab0849052e3ea809f168619cc3fd888702960e663de8d1282970e640a543d98a1e43ca1ccc851031e03a4a1280a085f72e0425c8be1165d09ae3d183d8836306c45ba879b0a56321a0d8c01b2d6e2dfc1bc8589013e216c09f8b770ce615845a18a3b0e122de40d888d911b61f8c3f0873f23fe523c0be8cb712360b9c5c0914b090a4d342408465010627244d38ac104d6084c1318b19014e1334478961c84d7182c39a85170012002c4ac84f68363027c00d96b716fe0de409f8b770e122de42b08b431476109c2178443088210fc5978b19133a235c3ea87e1046a018c4e681b10e6a145c004800b12c213da0d8c35b17962b9c00d96b716fe027c2c4870906f218743398b431476081c1c28dcf07162c0402580e9036216342c28ded0a622e04683876105e6452c131894f090a580a0d8c51d0a4e3d5c251413f8ce601f45f58b78807f006c5c0803f16fe12e45978f3517e500fe4888cf31569006e04f8b430d6a09ac1f184af170206c400d8b770f1e187409d8ee7007e2754597835b0ce64e9409f85f726ee003c72683ad074e5d840db839901b6022c1f8413f8f1e3e7c5bc401b83620f8c1ff8379013e2d0c2578b8104d63b9c5b2803f00361ad44ea8e4112762cbc5058b7906b604fc130966b0a262dd43cd87ed05f5144e35a83e307fe0de404f8b43095e2e04135893b16ca3904505813f13aa2cbc00d803f16f23a6c0d885890ce6133458c82130c1513363de8aa0827f0bfc4f58083134e133458c81b107c62c043d483ff0b12027c5a184af1702216c35a8a3b079604fc57389d5165e17ac5ba94c90642404c4af44cd83620f8c1ff83790b12027c5a184af1702216c21f86730d8a0cbe46d93b929921abc1908cb683630f8c1ff83790b12027c5a184af170209ac5b286b514762d547208a0b211e133458c843f03622ddc4fd853b1276228c31287610422456456741b1813e2d0c2578b8107fe2d542668b191d96)) (q (ReplayFast.packedGroup 6 0x6c8dc93168a3700b405f867507ed0b5605f867507d60aa4016946305aa3202171c51b05c62d2a28dc0bf0cea0ebc45f87b1005a0cac1f582a90a36364c6ea4583a2fe006a28dc0bf0cea0ebc45f87b107d60aa4016832b0a36364c68d451b805a0cac02983eb0552120411b88d1115e0ef418e8e3f218e2ba45728e612466290435c8bd500350b8eb6583bd161102feb878675005a0cac02988c911a20fac154851b14f222fca73848111ee1ad405f82e328563e5228dc3cf2e1e014c1f582a9005a0caca9294630b0229e41d78c3915ee146c589458180a623441f5811f2511144e289823727e600b419583eb0552014c014952515ee2c4c590851b863a120425f4513805a0cac02988c907d60aa4334976718e6130c495811f1f2a319466d89f319462c4c9158654859b07d416644af915612ba1edc5fb0bde1bf21eac3630f8a1e6209ac5cb0c6900b60168d2d005a16041ad851307aa0f6c1e78c270a260f3c01683db026a129400790d520a22232289c02d0b02144c5348679117e1e94ae54513805a0d6c3c644f780d60624833402d87d600b2264c1fb089a39e2016c02d00a50d863928360897b5874a79440d86b63bac8348100814b17f4007407b881a032a016c02d00f60294abb8b84814b19d43c38c8122722a1203dca29023e01ec05283ed9ae22c7a052c6752c560f3c640873b1bb501ee514811f005a2344154801b16362d145c18775170e01ec58190f72b72254203dcb1b0eea2e1c5c182a9266a08dcb89961a805b1ca4468801b0552232c25e802d07da01ecbb38d9316422ef4abb895080f7234425e80a505521ca4514807b09924a2458e92c31385132646884bd005a0fb43ba8b990e5256e21f6c729145219d489c91c100f64a242648b98805b029415484bd0e5228a433a88d10036232c42d856307da44e403d9291251200b4264c35b1dd62a8410f879287db1f5c154885b014a12f43948a2911a222bc1f689c100f6357494495b914810fb63948a291b26216c00d88cb115e30cc8f695771481029625e872911a2376c38383ed099202921f6ca290cea24ac96187370c5a27cc4b840a58cea1a2451483ed046e4cd4346804b0eb219b4252807b25120294b20830108a913263eb8a9c897b28a415484c9125653d451484bc899328a433a8cdb1626047c25ec35b17d62d2225cce9300e112be39187bf02b2108a251ce1d0f551246010802306f511661958b38885b0aa45d4442b8fa21f342fa8f1488130ed488843ff842644244e7837302fe02221cac635072a14b43a5952a87f32fcc96643e78e4a2b420cbc7c10696065a15cc5c3124d03de21e8d3325c603da123c4810fe612f41238271057240ba071c3cd06a63f5c071966686f3198c3a193da850b14b405e42638e320f9a119c34b0ae506c638e82551d725e547f891c701c2040c9bc939482db113c1aa838b070e0f7411940b3923a02cc314883f23bd02ce48e91ef016505461e483530749052e0c48014827f206c45088a506920d2cbaa89530eb904ee11687151b86413c2e99330823b0d3c2b940a19036542c142409fa3ca3eba01fc9511a69006e04f8b43007e2c6409d80a116aa2de40a88b2f02962e0400d835b1c522fcc2548b65103221045bb853b1cb6469c3b1403f8276052c5c0811d16f600fc59784b916fe47646008b78807f04fc5ba813b023a2dec01f814b1702006c04f8b4314761b6c5bf87d71b2e23642208bf302da267209fc13f16ee04ec0a58b81023a2dec0508b552e3a2dfc25c8b2f06aa006c7148bf316ca20645bc853b0ec61c5c769823b2c6104fe08e8b7b0276052c5c0971d16fe12e459783551ad1047609d814b1702246c00d811d007e04ec0a58b81249a2dfc48d801b013e2d0c51d842f193604fc5bc847b2a4500fe09d814b170206c45ba826316fe00fc1bc8b7a84c7476463a8c0108b64d1a01fc0a116aa04ec0a58b81003601cc7148bf3007e2d9440c972c836304ec0a58b812e3a2dfc039973106f20d545bd82631f72116407481b10715098e38b8355033606c43a9838b0a5a149407484a2836302845aa809f1686081c1168b0119de267a0cdd2150a5a1d4c1c186348277027c5a1813b16fa0ed4264414b83622dd4476819b1142243496695830e2e1fd48268979084e4c140a58b1883370ffc3ab809f1686098c1fc831d01422d540d88b752eaa066c56b934c8337447c47b8cab098a066c19d846512fe264ca9743ff84c62ddc40d88f311ea098c5bb881b07f204ec0508b552166027c5a184850906216c13087b503622dd451d8f6b1aba180430187c90faa24144e38c610a762ac438388a3114a1a4428d874f1b7202b482e820715ce0ddca398b1887f302845aa826303622dd404f8b4316020fe458c89152b620f2c3c580e916ee33442418485269a0a145228b650cbe4d821fcc26303622dd404f8b4306ca05445978bd116ee3344242809f16865d540508b5510b6006c40d88f3050a2d94482865f1f12439c2eb8a8e850b206c615853b18c21d8c3888ace84c72dec0d88b75013e2d0c1318b0115162c640a88b2f25fe2dfc0508b55003628ec1428ae71f120f5c5b28e4111c611ec2418ec316ee3fbc1f1c53b07030cec8c18902850b027c5a18b7b03622dd41318b0115162c640a88b2f25fe2dfc21f80a116aa28ec69088d9027e) (ReplayFast.packedGroup 6 0x62404b83a7075a08ec0fa90a904aa0f2ca9c8fd108f22abc00788190bf617e432e826b03f3506c5c741f5821a0d6c25484250312025c1d680c903ea07e47e8807302d2496c96e80c12ec62fca0fcc35b0952025c1d38e4d0e2a057c3a741f589520d6c0648093012a01cc12f884b0e2a5a7c5f9415f86fe2f020a5c25f106e566c3c28bf30bee4f0c976409789520d6c0648097089a107204bc35b019212a404b8129060a3664180814b083e38dc8d98bf30dd61b440af9363033749bc318415f82be3fd472a415f805a02449568aa107e1052e04b80c927a20d6c2548129060a36645f986eb1fe904a6b1682b100d65e0a04bc4a906b6032405382a7012d029e9fd8072812f0d6c254871b173a004c04b80a70366107c213931b0335029e1ad80c9095213248d98097079a052a04bd35917e60d6c06484a9099246cc04b80fb025204bc1ed800e812f04349ac95ab012e2fcc0fa80a7185e052e7148104814f00b41ad80c9095213248d983f100324d3c42595af18521e2c2ac828d0aee15e468a4073883a052c212401380265cc4064942280272274009801b259a01cc46381f9103223e442084ad172a0d6c5f480130036231c966807303f223e442084ad014e2e2c0af835b172a227c07681b30206107c5b881fd1b72147c5b041fd8026006c46392cd00e607e447c8841095a07f40538b8b004e1d4c009801b118e4b3403981f911f2210425681fd014e2e2c013815f1b5e006416c82310e9a09eca6e415f8026006c46392cd03f2210403988f9095a07f40538b8b004e21240af8f2705aa0d8c1d683a704be0a0413c874e85ab004c03992cd03f223e4256815f1e4e00ea0afc01300e60d8c96681f911f206cc0af8013259a07e442380730036231c42088f9095a07f40538b8b004e48648fa930f0ea507f6392872302be0f520d5c36313d1029e0fe82d505c6004c00d88c7259a07e44208b9500e623e425681ab005a004c966801b118e109c0fc8841172a2e9c4188a6511f2064c423881914a6233c965889f113a06ec07d8103254a2bcc5b880a7047638dc61a8b4f2bf60cec0418415132e13049e68245038a022455c42e38026006c46392cd03f221045ca807310320ebc9c791b285ab004c00d88c7259a07e44208b9500e623e4256841f036606ae40c81aa83fb004c1ad807283f30b5400992cd00e607f40fc87230f9a0aac9ac41f980264b3403982d503f20d8c8a3935883f3004c03981f903fa0cac39182e286571f3403487ca85c70b540fc801300e64b3406097631b310b5600983f900e507f600992cd03fa01cc15dc35b0952132c55741fd83f2004c03992cd03fa59342548bf31b320aec5578091055635bc3758be102d20b7455084788577004c6a94209a6b239d20fec01300e6183c96641f9802601cc5da92cc802703240fe820900260d8c0b282ad0e4a07e43e9932719fd07e606481fd0412058cb7f8a6505aa1a1c009836302ca07e415d8725113a502c00785e71e1507e60b1815d03f10b5610480c903fa004c0b2836302c6057416a81f98d4a07e216ac209019207f40b196ff00260594392836302ba1a1c15d81f90faa1ee435093810bf62af478c8b95040e307a0fcc7252ae645dc038800f2c723c2a009c5ab0d420324009868703fa082417182bb0b561c8c0ae81f9178a0aacb5587d3172e20643ea85ab0e46227419580710eba174c83c40138d0e03240fe820905c60aec2d587230032058c0ae889d118a2fe40fc87d519a62994398850f0a1a3bec29880131a120aacb558b9485772e2c462878884130f3c06481fd06c62fc406482d503fa082490a85a30d4d082610480c903fa0d8c6b783eb07ee032c0c7926f2c76102c25382ba87ef03240fe820907d635bc01d8cc1001d0fae60893271e4d082606481fd06c608242d487c30f8e1ee4212943f0ff1082635480c903fa5d1410443e587822bd21e7c5ab0d4d0cae44e87310a1e29b2171c16302ba16ac39186a52cc2545c0389223001d0b5606481fd19821a9c24b85a30b560d8ca9042a985561294a614283923629fa11bc02d173507de12a835f0e2a5dea08fc02d126628e2019c427006500b6514802c8187308460e40bf8192006a029c8ab18f100b605f8775017e014cbb3811f005a0cac5898d35005a0cac1f582a900a602fcbb3811f1626120449591c5098659a433a88bd075e22e43ea89512b92144c504801a817f19d405f962b017e030c0fb867500a623441f58c67198e0f9411b96d2818702fc33a802d0186331c1f283f7005a0cac02988d107d60aa433a80bf01860f94633828329cd030e05f80c303ef5ce42c040c3a75602fe33a83eb055200b419582d505c602fc01483cf163e1c5c28d863122023fd445681f70185146e1f582a9005a0cac141c4810b0502fe1e7802d0656014c16a80bf14622c5c1418df30a262c7a1e7c3cf05a90b8e5a5851b05c6006a28dc2d50cea0fac154802d065618c4aee80291626301433195a716910b8e16a867507d60aa41718b410cea014c1e78b13023e1e1c38a938b20910f3e33a835319020f3c39d88ac85c71ca4016832b1baa5c4c7cc8c8085ab02fc1f582a9005a0cac11b82d516823754171851b08f65d0464f451b87d645fc15442e38cea00b41fb801a85ab0b5417180bf046e00b4195805307d60aa4240842f0a36))) (q (q (ReplayFast.packedGroup 6 0x1a1e34386e6802b1a1c00a41698d0e05a20b7c68702dd16b634385ac82d71a1c0b5401b8d4e006a351c6a3003505960b2801a84b3096400d45a58b4a006a0abc157003505760ae801a82c7058c00d459f8b3e006a36ec6dd00351b36366801a8d931b2400d46c78d8e006a2d4c5a900351b6636c801a8b37166c00d45ab8b56006a2d1c5a300351ef64688013177d1ede468801311b51ed646880131b2d1ece46880131a411ec646589448f5f1c8442a47ad86a63d0a001c00312ad0d0646883408177228405d47ab91961eaa0d7c3dd035d1e9600c8aca8f272274556447787a611da3c6c01322e51e1e9a394da8947232c2514781919632421f0c3dd07c111c633d84708eeb0d6c551477387e654323b6c3b31d1d1d663ff83d48e9f0ed4bab412781c2049a3a5c92511051d0e0098f088e770df496e42b38ce60aca1d0c79d29b10e761ce83a08e6f0f0c678403181c220d2000c00100611bbe4659772867b247c19e46e39036528a36fc02512b51b6e01189548d8b008c4a046b1944a521a354c49b25051386bca84e0832b4bfc0ca46a587be360a309c78f0c251a863cb88c0822f0f2c08b46798e3e4e5233ac02313610b7e48e82de8cdb0d6c78a424b8122092a335c7150dbd19a61e596d08cbb2444b9146598ce65c12327c78b2db1193638e91f88c1f1c74b5541b587ae06d2034c2ad00d117f6488907e849f1c8412745fbaa8211622c1d0630859147e9978236827304e41fc451b8a3e33b2148cb1307762b84340807d1e3e2c4c1dd8ae1169217ac5a08251009201dc1d7935120c60e9423d82fd0522146c2c1407796260eec5708f1f075e06f403b8b3e837b01243408c4d0bf501de1d78f1f16260eec57085fd20c606d45a0825500ee03ec9d381bd267e038423d917f1692138e271801a80ef0ebc78f8b130bfa418c03b8b488c0320ec2844077875e0eec57081b50ac217f412a807716520d6c7619271267e15f4a008e3d1cba154c6088e5480ef2d0412a83f300ee393c1d580e101da4de48c48feb003614c48de84e28bfb09548d98b29000a2d248d78b4e8bf709540248016836b03f40da45c7a5ca2fb42e345ef9c12029a2f6c6a1003512c67048b48802f0d7c3cb933f002e590cb7841b584aa4cfc1d588ab01c215549ca81b50cb9032631c8f1f075e032432186450a6203b41d5933f06b603843c08a5d10964eca064cf1f075e227c4fc80c920c62974a6288f685a71aa400d40578a76430c8058825104e1b8a00bc25506be320c169916f1c9d00460088f1f16260f0456e8b1f0bd62c5c2f3801328f6032400d8e0926b22fcc4fc8b21121611ec02b8681002d015ea928b1116422c4c58a8d2500ae56948ad868b16361f5420187172075005e58895a51ff62c6a008c011163e2c4c1e08add075e032447c84b101f64cb41d3835b01c2005c0c393548023206478f8b1307822b7458f85eb162e004c83188f511e637048f6847b0d6a2c4400d930d20565bfc2d49289002248645fc45eb81fa3e246c28a2504a24ec42e38303061622ac07085070fa514263c8825510fa4f3c67d85091156049a2f3cb2507aa0ed45a745c781fa0f5c1d4458991561c8412e871f0b11165e38c871b020116560098f648b1304041d6402d805a29ba2c0c02d157d15e601692428aef00b4a1e451b805a5b5a289c02d25f113de0169454899300b47c944c3805a524223cc02d26211156016924a889b00b48624425805a3d321f8c02d07e10ff6016893287f300b458543f7805a293a1f5c02d16990f660168ba087ab00b45d343cf805a2d7a1bfc02d16dd0b8e0168b2285ab00b457842cb805a1ed2158c02d17250a9e01687ac850300b45c44279805a1eda135c02d0f5d080e01687b283ff2ccc6808b3083430f6431640bb8d2a1a6c0d080ba83f314fc0fc8ab083fb2ceca278b8a83f731ec3bc41f985e620aa0fac0c90e3a37740de935919d20c0c92996ab0a0e56420cdc7a92605057e3d480490d0241f20a5d3592b5504a61ad9515182d029e03984a906b60324053809102520eb4801830104ba10742128d49031205a2094c0a7012a12a40648455060a2fcc36880a7019202542548455060a2fcc09486eb060246cc0a583cd1831052e05380c9012a12a422a830517e604a448f86eb06b6052ca4b819a829700b41ad80a7115a01cc06480950952115408694450252247c18082a71f261c7c0af412981220254254835b0192366496e830508a9029e1ad80c90952052c09480a7040622b20afce15160e2e148848b1e825358b409483fc829701cc254835b01920eb40a58255049a58b40868fd11a9213dc0b4414b86b612a41d688ad03fe097c3b98097a6b22fca039c4a906b6025c1d680731cf22f84180814b1ad2097a0a5c09706b612a41d680731cf22f841808e91056201bc03582cb02960b345fa823b04aa38ec7e88755155e003c40c85fb0bf2197429581f882970d6c25483ad029638eca6c8719141e003c41e8bf30bda2252039c35b0952025c1d6807303f60c04209962c80e70d6c2548097074e0eb408681f505ba204c2e980731c9a0954135815f1a2101ce064835b095204342128fd100e606240b480c103ea0b7486c881283eb025c0fa81fd04d70d6c25483ad0eda097455741fd805a025c086835b095207d471d8ef283eb04341ad84a9084a) (ReplayFast.packedGroup 6 0x1bec9b581370255204e38a878514cd20162c585f920f917d612a91c6899f24c430a85f5099d1ffe2cd800e838324c40e047f986620c2444b430586620c1444b47c78c2a1b2438047c58d921bf23aac79d12620ce40e98d0d1f65141e283907482231e74088428d926232743ce8339207a013442c830905191c6e6c28f0f1f11123e2a2848e86171e7444d885911260c2c1828421083a05744558d1907411c6638d8e2a86f31c64292874c822308b408883790ea9038e56a80e28f7f098c04545c99ad61722166c091059a015236ec35b23f6129412e83f107491b6636e86d9001d1d661db82d48d1717b4a72801a8c9b3e9c70895570d451916390871f01b5190633d8ccc8b4f0d6c22d8bca8aaf189c139430785c60ebc226850907f107d60fa87d5060e4764a2286d128410c1e0fa8557288a169c9e283068b4f155ca2288f9020632122abc7d523b10c1e83586b083eb382418381f48a8b0df44258c210aad12c64888e8a80a71c8438f8353079a395499f8052891f30847ae890b255656bc00741f592a22e7204bc75915e500b6008802d0e3e025c58f93c503ea1f545dc85070b4e5d3a0fac54500262c7c2588b250022456c46c81f51622109c10482ab17c1025e7998010805b123c0088097163600b458f88412a790aee3268208805b025c58d801106ba19043ea91d905c612c45898af70c821f54008809716361c5442d80bf164a2c7c4208bb90f9a297c15d85ad0b9600b215dc8410daa4d9423d93cd05765492320c097163612c45898af7063a0b8c78f80110c82004c59288d92a4a0d8c6b44641922223942138d888c530d7458a41f5802212c458984a906fa2c44425911d1a6a2c9204bcb1f09622c4c008884103ea2c94ad28b11033a025c58b419d8da21e545fe96a7001d025e58f80bf0c4212c458980110eae289c476884103ea004c59287b5217e56943eb802b0d561ab45888d43140e018c13889d7012e20b426c90e10d764024322908f033a418204bc2e1012d07d64208911223a07d48dd40118a8a004458d8b1f1c122c8459287d7002612c45898b1d0d3e289c05f87b50e661aac356873111b21764a928441046a09cc31485110c82189c27788a9016e36e47148b168c83004458e8b1b163e38245908013164a1f5c34f8733017e2ae40f28d011eb214c458b86d123f918a613989c92d52145c00586c4860f243c3208c02802311c458f8011162212a41ad82bb11f23bac5074011963e18a4a108011162e197c6429065060d00465138545164a02fc2588b13164248ec64d86ad0d562c7486082bd1342004c008862121962c546e6853b18c21a2cb9088a5203d18a658f89ef163a02fc35a86d10dd62c5c6e68ffb162915168d78b1e80232c7c00887f523b1004659285450d6a2c7c590881905c612c4589890b08f60aeca108b112a4a0044933915a8a8b15143398ffb0a8b2c7c40c8b1d017e2c5431485450e2e1b4406346298c522c5458f8b1d017e3ee43fb8dcd162e1b4487394e9254518a63148b1c8f1b263c56e4629962a02fc32f85459b9a2c5a258d753163d123e59084719c122c7a183c6290206512a129c365077617ec0028af280a71c5402941a58f1e0d4c17283a9074a4bcc1ce81b90e2a1c7c6b6800f25de0e1c2528253034a2014a0942e58e42096cbbd41f790ce16fc43541a587963dd40fb825325b201c440a846d00e902d689d8307186101de5898f1f07762b841728f1f00ee2c4c1dd8ae1016a18e40d28b3f05231ea40248da50d02187483e85451dee541423841a596260eec57080b5089a01dc5a38f1f052206921b3c6770e95069642d84b116a2069444f88a322960bcc1c082eb8d865dac72141a59a4a36e489f81a505d622741c0882715221d8a175c76105e62b3c003893c852314c46c28da5143a2d0205acb1307762b8403b8b4705222cfc05a85310a7636145a040b596260eec5708f1f016a0b965a085eb169102d61d78b131e3e11341dd8077168e0a4459f80b505c22d2c5a483671a4a36e435a81a5284202845a840b596962b843e18b4116920d9c6928db905ca003c05a86c1186e2fba05ac1a515c20bac4a580450ade02d46308763113a1c4411d8acf27520bc447a8b5085cb03b40d285d705d6252c022856f0ada143c05a8c611a0e1d8c44e8711168a08ec56783ab05ca0bc443388f50faa2d4442391b32a7d02d60d286b51032206c40f885d16a2123c49e8bf30bfa02d43c642eb81da25bc19d80f5103e0bcc1a580b50ec6227411d82eb05e20eac20388f5165212a45a84367914618843ae80bf10362d42148cb1307762b8478f8077075e0d9c14887bf16821f0e5128f888f7f1a040248c4d001e18b43e2852b0f7e1f0c5a847bfa6b257ac3df47c58c421b242f685a916911efe5a38b450e121f0c5a88bf30f7e2ca23e1cb47168a34245a5436796260eec570868100ee2d1c5a585311b0a2d043e183670c591f0e44f86210c7635e45f743678a562d142878b1307762b8478f80490a6219641b38b4a8f7f315c797436780ee2d1c3848b1321e61cd43ea87d706ce179c4548c5711d24c145944325855619b206ec0dd06491ebe3d7884e8f5b0f2c901402b918e00aa373c0131da11a9e1e487ac80070d2400140bb914e02ea0d7c791035d11de249847686570f9c195439d872e0e720cac4a90329)) (q (ReplayFast.packedGroup 6 0xb36166904d11d252cc074806d06a60e2c1c383cb24e6006496742cd98ea0b32285c6fd0d6a1e1c5cf44b38b9e53a21cac455173d0b361a988e9059a150c7d642cd973e0b341ca845596d653448bf439591d20e54926972706a611548fb8635011653c4247d49b1931115600c905502d202447488054859b23a41ca924d2e4e23941a982cd08aa47dc31a93af0d16022c35185cd149a024c2d7445588aa17b400d81b72229115628588ac859b23a41ca924d2e4e2394166827908aa47dc31a93af011617b472e8d4d29363c6a22ac8e9072a4934b9388e5003241541e2866d17ca0b442f686eb005d0f162d28872872b43e41ca41ad835a2e32071c0e701c50ef61a98eeb1ece439a142cfd708b62024296828514d618d2166c353079653ac6e7821f070e2344a2e82cd02d2251219fcca900e107ee5dc884103f50bf67758f6707150b661a9821f05110a4e1a983a726c6040c007810f051f32a4045862b0ca233220c3cae307822cfa0b5c06d06a62a9c31a85210202056c065938702d503d61a98e4f267e1b843cb839c81c7149c52d4099a8e603d422d80e301320d0c14782072c9208b40c386350782143c2e585d3168a1cd428f87072bcd0a3e071806d00de0ebc04c83430566013407a924d06a645e4147880918aa4d82147c04d054e0a4c147825123e5061e04c834301ea116c1039649045a18d4574850f0e6a1c2428f945b15d503d6071806d154a52cc28f40e381320d4c1d78fd7154a0e1c1c280e900e208a41a1409987d6038c1a983af030e03b417e8ed7154a0b6407a8099075103d617e80e7154a3b5c2368fd70b4e041c1f580e3030e03b41a9836504c2399c10f83c50c6a26bc290896f0156032c07a819302d6250217ec3eb06a60ebc16a83bd07f253ac17e8fd700e203a41c342fd875e0b541a982fd070e0cfc31a845b0ba611648ec845485270134153829285fb0fac16a83bd07f20ebc071818701da0d4c1d4824d05f911561f583bd07f2038c216848108aa0dfc259895488ab10b41f580e322fe2502071c0e305aa0ef41fc95b1045a57c433180e91e1a3f5a0c3c3eb030e11541fc83bd05aa039c552867b2dba3f5a22ac3af030e53ac1a9833f01d201c43f28353067e399c09182fc867f0e1c31a85271fad061ea3981870cd60fe49e580bf07d60d4c1d7804d067e123c4ab82a72bfa0bf219fc66b07f202fc1e7837f0c420cfc6dc8454867f0ebc0268353115a4f2c9a8833f054e1d942fe4123849a048a335c3eb077a0b540738aa51fae18bc2e991d8830f0fac1a983af030e0dfc25988ad12aa0fe43358f31077a03f416a495586a60ebc9ea804d12aa116c7eb895b0c6a2a9c8578521020217b41d482510db1256e1a996490d160a244acc59f011525561a988ad075e0e1c46885051f5912ce1f58353075e255c07480e705aa01341de83f90966116c4bc8ee1070a52cc4689055059a05a2259c3eb12ae03a44aa83eb12ae039c16a83bd07f20d4c1d7964905120bf60458eeb046d0a26126810f07520a240dc82fd0965255e1a983af070e116c7eb846d213218c431a82d50a420ef41fc8aa702b60404b75816b0195061e21683eb075e25041a9917f08f6120422c845b12ba0e1c0c38955a96608da4a0c3eb075e250407480e705aa0ef41fc89450d1608dca5985a31fad2516074845b148a25e447288d100e2173429093af0bd925061a983af070e18c431a8fd7215e174c6f585ec90a3076c33b89fc866f124c0ed93850cee18244fe833710a2401a49dc36506ea0dec6b280ff040e38045874937834e48f2499c25b024524ae0e28916923b243c828801b0d46172c9d7490f8c6218d437585cb0bd9243640880710c62063c474490bad125292483c6930aee414a42bc6771252076c42b85d111c123eea59904d2b2923ae15f89e691a716a42f647a980323be4608806d0b5913460ec84d12c310a2e144828b0f520132468c3592656022a464c8ab0e4a1c8c6e848c782ba231477c8164918b16ac39187ca91831f8c10a8732917f168ca5848bd91561c8c0b28422917316a424b4849855621243e644518e2e076c441849711721144acf48b983b622cc2d1930901ae01c2459d517115f003c36685ec835746fc38e83e70f9616a42d585a3092e003c98481aa913f208c50c485d8e3a210c42e489d8d6a17b2110c1db0d02088244dc7cb2d2a168c038480d9c1208da18fc823063d0cce0ed880d12520ccc40885d110ad035e0ae94250322035c44cc5ab0035146e160893701ba34fc28a89a50e1a535c39c422180923aa475f82212a36152428d415782ae1a8a199c33305ba442a3d1c0490f46184434088959e2e1bf2447c59b0bd92236038815d0d4522263ee8270910716a4439c6c90bd921c69b080e521cd2186228845326c1217e2d185ec90bb16a43e5485792521c1242ac15d0035213e1b283b902710bb65cc82ed166921361bf83bb15c9211e38a93c71ad641947d18262807b54f4b44803c8e9b1c545d6878b28de1d3241fd54b25820e9a41ecf892196197c87386891fea1954953855b0c2a1bf241bc6cf2196197c873862d1fea322420cd06529d9027620c809c906b05943514831920e313c41e837c905b20ec8d6927d001e1854b8f8894902b1e1438a883b235a566c93e8cb528de154c9ab4137801e20ec82b412b8e02) (ReplayFast.packedGroup 6 0xe5444394b31c6a11bc16786d6812b00bc33b862d215e4d5404a8e0d0136258c30c86608137123c5cf4095805e19dc316835b215e4d54335801b0d9a1b2400784a501224c1429080db04ae5452048c8e9013619b2017c02f01d602640a3816f084e38d40d68635259e13c4048881907b62c9c52b8b510b062e945b18b8d15ea03fc59e837308124b8c1068d2f0ae613bc04490d704e5024600c8971215e391c5d98a611fba4afc15788df012a024430f8687025506b604c802f02de38d4066818f047a14bc0d6416f81d600bc0a388e5296623a4036817100d61f54932827d019a18d431892cf0df200640c8816f0122064c1578e4710320f6c5a88ba516c614dc43288670c06245a1edcce123da23d45a08481165909f6075802f028e02640d690af23ee140400c827d077b2c9c5a8858319b909f60df8ce104fa0b4635c9196837f222c0df427d97d60d140df917f23da462423d881901da1ddc4df41bf962e21345a095a9165906b60178099035a2c9c5a8858301fe1bc459e41ad813200bc0d680eb028e33848bf8e85037e525429d92f6835b222c0d641bf81322fac38e93c7068a13c40d6862122fe3a1435c91ed2312331445494d50a62297450588190e1a273c000909115b506b658b884d16821bc45964147813206b40df8e3508de221c16788e10dae18d49d78146837f063c0c48635215e006a0d6c8e5027e42bc47d83bc827f1a2cbb185ec805f0264075845b07e655dc64984bb005e23a4213930508be16c40df88cb0a6611ec0d680cd20a208f41fa91291ade02ac052862d215e173c13e92a7001e1bf42eb83db0d6a1f2c4798a0b1e9e3f1c1d786ef0f560dd44d687b1027e2d4a13ec47b0126064ca588f4f075e0dd4453827d16a62d0409fcb6d027e2da213ec8cb1d0a1ae48f68cc5282e282c44f89ad0f6102967e586f90dea1bac05241ad81320fcc075845b2aee00bc4748427260a16c40df845f0c6a15d40d641bf99262d442c18ba516e62e3457a8b970a6e263c38495fb082a0b420d6d0af243202ac25d8c93054e0d6c465853308f606b46b780cb01da00ec8c4800f16a62d045b68b6715ca2da443185d70dde1d3c699813f1f0a24e20d6d0af24324bac1ad804d2362104c72387d110321c1c7a791ed1cda0eb41f88b6904fa34aa052c8e908be4c14828862b07ea35bcb1f859d001e129c0df402f81d655dc04c845b1f960d6c3ea87fd110e161c3fd84af20a2055431a92cf0a1e42bc28081ad1196169c01787bb05561bd437580a48b4f391c8e9841c8a6714cc2d244af86b6509425788ac8a6745fc4658cd116d112ee43c8b2688b73f2c142845b296503ae04c80eb08460c32075c0eb072a11ae04c86cb0dd611ac14d40eb813203ac47482850847108c58f43b5876a01da211cb9f16d6232c35c91ed23123a143108a0b170a2d6c74a85331f6a000457640eb8faa4994725835b01320154213828511be4c1407585b10ba218d48289129142e4a9c3808687012a175cb16847b0b960b441e0807685a316942e584bb0b4e2d4202ac35b00aa01bc2e9863520a244a48a1405586b601c416884230cda015482892cf02d20f1239dd099213e147406d80e50fca01c433b8641110e1c9415187d10f9a56d42d686c717761a8ca8794588c8319044b193068daf42bc4b887d08cf71b1c335d0b10bd9198690c80da8ca318b466b852d0e8a4c1a326c61d1ffa1c140c6901a8b9b4c141b1890d20e223a2285d0510a16063c22e91290731142ea59942500d60e62186c62d0c62414418644bb9196172c8bf85a51956169c5a0446d9c962eda235c5ed20a2564a22dc85502ba42bc1ded3af0d450e5e0c7818906370c3431a429b8d460c349d74285a60a24746048fd9214e006a111d0e70d8e051e82886a2813351cc1118147013107960f286c4828f0d4c7eb846d122247642e985d114ee3ff487487010daa1b5c39d92ad020a546c31a4099844611b423582b3249a088c7eb82850b62116c213809906ca0ef414d8397028e2d1459f8b5115c22d2c5948c57168236cc67c862123123a1487885330001051e50f850b042e14dc0a3421795ca2b7c8dc8af4828f17345c68b3d16c62dcc467847f08fa188419d808308ca43c44c389a10976131c18d831d122e085c14b8147231a047420244bb867612ec0e282350112219c4a4853b145a338a2e6c4850906120426c8b2d135a462407787b08a172e942408b36872f088c22d839724a90ef61118fd708da116c32f83bd0c5a1a242e781dd0a150a6e1118fd70b62109c04c8a1f053616942e585370b4e2d448bf8b408b4f12fc2d384c08b972b948bf8af48b4f070c495453794fa2d8c5b985370d6e3a0a2d2cba522fe2db214dcfd708b60a6c1cb868b268e167c04594f126150e5e7eb845b0b461a2c14d42cd8b9618c214dc635121e4332111c223296603a414d82cc86b35c2c33686111129088e63a8aa5059a088c14d430d80363e9c351429b8ce618c2111c0e9059a169c3f280710cc22aec84f84cd0a3a088c5cf8359070a1ebc2d288cb05421a24346800f04ae0a6c47482d7061a0e5c48c865685430a84a808055002916963f280710cc216942e545a7859a19cc2d383950b971a2c326862c8b4f0b3433984cd00320d6407482b30b4b0a84a8080550cda44bc00a86110f89150e45088a70d35))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b6a7d8b1e88d706c41e8812305421c748e6825511e623dc40c847b0f063fc42fa8e5d256226fa22fc68b0c69117636c842288b7263c31e442391a61a8c0b1800e883302142f64415a96a04e21edcb172e222c72110c3e904410cce178899085bb230c11a403d805e202c01791d1125249249a382dd21ce197c01e833307b601f43f2868d28625e547258f7907ea4f7432b43db8cbe18b40c584b30df61c1436781db191222c2199c65f21ce00bc473918f01d203cc93a403d8cbe1a24873802f23a21e54bca800f04ba05449dd803d0fca312ca188e4b07e900f601787952f2a197c344800f04ba4eec0a8862d21ce24a401e42dd85ba00bc8e88929096a0ccc2478a5886670f6c01791d11252492425a83330ce61054a348a58882b01f435093911ada18c2199c02f125212d452c83db05ba00bc494924923a251a4199943110ae108a199c4230cee0cca209c7950cbe2eec54743dba58e00ba16ec02f125249248e888e11016239416e95f5182a1a2c86c43bd9f0a351c454437d8daa4d641be9362804b17f4258884b06f9008601280210046378c51343b1918a0ea60708bea874b0d6c48340a5926e105417a80a4872f0d1c2148ff31a510e5638f8cf486cf1a4c829435f875e01b478f933f01f6180218ac1630d9a1a8a186c6c70607376c2cb865684fb0fac1d9844d04f90c0657c85eb15bd0b6e03685eb1e3d0b5e363865485a30b4416b884514490b5e168879f199d0b4638e854f20ae28945dd42cf838e07b2054c4c501521302166c31522ae10f40fb42a18e3a1e5c12a835f2ef50876391803083ef07dc10e429b8762084c7da824921fd0a2660d863c83d707ac122412b86760ffc5678ab90256456207fc63b01fd0a161a48ace84fb0fe42f582d484af2264070424f8c0617144364233832a0dca044c08921e508960ae807084471b34007421d981621aa0fdc90503f6259a10bcb8318763fac12a8278840b1b0c72081fb93aa384a0f3c2551fd506fe38b88410f9a2ee40fd8e5d0f16494c52f826301c21da20d6cb6b1b9a2d6a0cac3490465063e29e816f8b2213fa0a3c47d211104ce12a92528263083439a412b887a022207fcfb5032d002600484fb1169029617884b68137168c00d8099918e058cb7f405587ae043a01ec8e108da221c0c788e4805f0264017857118ea0654b8391d9235e38d40388811031e18d42928741209100be01e865f0e9600ba01ec02f06ce00bc02a85190079015649286730c9900f60178df9007a42bc02a8b9f005e4bfc6fc8454812b2c5c35c8a5c80ab4bfc04c801b203634ec0c4880708dd00f601786352036383c69d402f805e439c32f86890c5a00f45d7869301fa140400780e101b6095ca8a830300aa432c43893f7044a081202ac02f007a03f432f862d175e140407086890d26003c87380db04ae54542528f870b8e033404c80550e764d1c04d83bc80ab322413c86452d1500f601790e70cbe18b43448099254e01548658ff50966038437e83fb144a1b3c01e855b083100f638a825d007a0fc41d483a50ca6242a02ac02f21ce197c34492a70132088c3168055012a1a3403e851d001e03ac35a80cd077a232c04d83f5020201ac052919681d75a4c32a40a58a9e093c39096471a9d026e62594930cad025604c802f21ce197c34492a700aa088c31680cd09661bf435a8a2501320ef4465878711e62064723919706022fac33c80e080db01dc1e0910280ab439c828865f0c5a1a241ad80551bb612cc28289710dfa01b4512912907ea22c42528d6f29061c9a048c21715c100be017867300fa0264318862d0a3a0154048845909860fac17183470852025407280db00920f5c159821d0511025617180cd0ece0b52048c099005e0154339862d0a3a18c4066807d077a024407280db056602545f594b3110e1c9415196491a4e081204ac02f0ce618c404c8055019a0ef422a82cc812318c4066809919c2024422a8beb05a206fa048cce10c620264828830d0d462faca4940558ce618b428e85270c62432c03e930511d2015432080e501b638342e6890d01220a8416d82d70c221b242f686fd0a0e04cc098858b1bce09aa02ac62d0a3a149c28590510b9900be04c802f085a0fac02a809508b212041bf917f08b2120446683d91b8223dc520881b0d6a1fd482682b111a61d34423409587d61164240837f012a19dc9aa862d215e45fc345409587d61164240837f22fe02640a3846b061901561bf83d9085a01545e882b1014a5c4c04a405586fe0f6421683cf050201549aa8e0d1a160ac202ac37f07b210b402a9713056255dc11b4055850a116c4748e4b00a900be017809b0cee5bec9aa8cd70c5a038406d80e50e8a1d2439e847926c2426c102409b81360264075812b164e295c5a88583174a2dcc5b18af501fe2cf4310898f0852233c6948537115236dc1ba81e709f21a4426c831508fa25d2095c02f19c211541ed87f5209a1c5c40c87cb0f9a39741678fdd1fd6465c478853281d700bc075871701363dbc09f85ab278d03ae04d802f01d615fc5cf40eb81321c549e385252b6618d41cb90510536239204dc02f0136029633b8650813700bc5e88099012a026c3fa904d08ba4c1422f852d26c2029431a4095a6020a1482688e905360574620402f805e19dc04c93550c5a039485780950d16) (ReplayFast.packedGroup 6 0x2b041ad81c7020e36dc1f8814f107e1a743108afe82f3004c1098d6506e62f8c453869c82e7004c3f187e1137a09cc4e482bd134e265c0058afa816300940ba806114a62e8c586946d169e07f41f9817902e602c20bcc01300be170c2e285b90e6a378c451870d0e1644c434d897b015e15ca0b9c025169e2c343ea82b7179e469411c8b9d08f608ec1b0871d105e3fac91484c88163009400986ef14a615ac33e843d21ca35941b98735016205cc0bc88a70692150c260869909ea120c35e89fe8cfb009452989268ad70094529865d0ad5135e00987e3137a1f8415e89a704e627244cb800a82eb004c25a87d500c21d5c0108175137a25443f187e1000a0af41398997134e27240058b090dea135a005c21329c60c8c13682490016000c3868f110cf9135e498882f0e3a1d5c57c8afd06b6124c19591bf05ea1f2c6ce900717ae2bfc2ce84d7107d05d6012802128da1a0c0128b0d17461d5c34986f516c23b740ba892705860bd4788871282eb004c01286b306f60ddc0ba817b114e1a6439b86b90e251ace01280cd01a22bcc33b86088d27004c0128931161a1f542e185bf0b722e7439a882f11461b5434a8b611dba1ae47d8871289631e3c30e84b08d070094a368ba30042009432e85c50dea2d848c686b30ad6279416482328cbb06040c1837a8ad723ac35941578d9a055a1c7c1d90189093e02186d680c300940098b2716362c941c787d70f6a23640c18061049e146c32e95248a3700940098b250fae23640128013239a2c4467c8b25086e12d413081830fae289c39e89690e0e21b4350851b1629093e0128013144e2c9445d86ab1622473458994c92eaa1bbc138869280c32c9c1c78013004a2c945138b1b15ee1a0c3da87d711b2060c42d873d0e0e2c7c39d8b1504f2093c030908d1042159a127c7b503061f5c50d89690b82093c870873904d2206473b856a8e7719cc03e8bea8d07004c3da87d711b2060c53e88bb0d56159c22482350cb75d54377833a8acf0b1418c873910da09d42b39018871f2c841c78f75163d0e3e01280130d062c9c58d8a27164a196c46b88d92a4a0e3cb12873c871f00940c18b252a4a2c4ca648b21144e1d5c3558271071e2c5417a8b170cbe1e54344883b001e0974252867909921ea458f438f80260e3c58b86210d7233143d5465b804a2c943418b210faa2544417865b07611cb630e878f1241196e0098b1316422c9c3ab86ef0cb62c5417a8b170cbe1e54344800f05c246fc48084811621196e417871d0c3a1e3c32d468396421a0c093c12700791a0e593802500262bdc5908b1b144e2c943ab868311ae23640c186f5162a3b7439d873d0e822b7439687391e221454160873e8e8324c41e981db0cee38643e38c4d001d1cb60c182c50e5a25a47d8473d83061ccc6f082c50e7d1cee0128b15030612d45138b250d560bd458b8a3d15ba010c56386d68deb1e3c339803529de012c41d86131cae1bc6198800e8d070094590893115ee2c943ab87d512a21c7441786d5162a3b7434182f507611a0e58a8b170cbe1e5451e8689026e2b74007853100861a0ca7046d784e209cc4c0896b0c8a035217ac0130c4245fc8f68c1b227e0bd428146d58c3a1e3c44846cb8026308a349c01309b2227c63f90e08cd7273c2c98661815e1afc34e465daaee2c7a329cc7110a505860b08b9c8ca3247c4f784ba8103004c0408cb903ed193600989f08c8b004cbbc4031875e213c1dd86a104aa0a84390871f00622bb2300d1cd166d00f61e8803c824f0f44093403d807a013412a8601093a4e9a320cf750975049e350871f024d09f613e82368c3f24c40ed8e190f85186600988a88bfb004c79145d3888a39f22e8c0131b79173e00988a91f6a0d2c2d345cd802605c44de8cd30b971b1c04c86a28b4f018c11a89df09de181c28885350ad101160098aa922963f0c29d85870c46189468088a705d6257c19d8903042216344a583bb00890bae00982ea89f7004c7da8aa91f864ee400286b9137a45fc11a895f116a13bc27d864a8263188c31281308b1b004c2238e8711b504c60318235139a13bc28b81308b0f004c554914b1f8622a47da8c1b06961f044af864719c624f410983b9233115fe012802d068e029c59845759c122e3a2b8c6a30a7b057466980988a3b1b1c333861d214a1bf43518931225d1046333861d214a1c14a248a24880324c419c83d102960a2cb7f8251080250e20e5c93110fe0ce472c87d519a62064b7f81cb0821079639a90f3058e079228cc02d021a3824285c0051669141e3638f88875320bc38e8eff0a920ea2282c6c70cad06f61eb802f037913fe2f685ab106913ae3638bba818b114c06244c592a23b2c5a444bb804a2e7225bc02500262d145c5895117791096498833907a2052c300403d86721e4468e402f8f1e24c419c82550d420f4472c814b0ee25cea009c013004b00bc4948025257a08dc01e924d004b00bc4948425005e3034012414b83a6127427640c5892e13aa01ec02f258e009601e802d096e00bc4898025018a2cd41a3814b109e26544728427182a174c9f244b7805e5d4c01e4025804a00f2258c6730b1912be70a8cae829700bc01e8913093e052c32e91932b5a5a3c88993852c2109662928258891f5e5441f447d816a07cc89d4479af2a40d2237d1cd1669)) (q (ReplayFast.packedGroup 6 0x67e95a871d0d12498c0cf429b8026188435c917f126e0e4a023c09700c2158433980470f2e0a6c057840708621c7418f944d168a28fc04b806116ce10f600986b9137a44b446c8c2b11121eaa218c561015e2e12203c061012e158414d80af008e2e141ffc71d0d410a6e01280470f2e19cc5ce871d05362dc418fc7950a9e4ad214dd1ed10322f6a096c6271151011e0098561012e216c030802914fa011c4de912d015e2c0c0968d3900a22d14a2681990d565d54b25412d80262cc451f912d137a29f42b08b85025a235c355827113b61814432889f0d7e23dc16881a323122d9a096c71d147e216c3ea87dd237e08d413889db0c0a3d5419d819324c6003c930832b0b3a401a057c013225a26f453e8bbf0fae1ed488d86ab057a09c413989a713b627243028e5121c221b4109831e808f0094009809714fa1584030875714a62e2c586946d015e5d5418e86ef08ca09d419d84d9129a264c02396cf0f420ffc453829a815f00945c5809700c22c345ce946d10b600a433980af024f26a47d488a50a1e489c4e740af8026009452985610fb21f6c01c856b114a229c006873509ea0b448f18694812f0094009809714ae2e345d28bab015e01840028fc3167a2e7c0938f750faa2c3c46c84d311ad025e096802500262e8c0308097169610fc057800511b2515c59b87d5062a0c8642e91dc84730c5408c412d825a025c03084310c8204b20d5c025169e2ceca698347085237044ea89750d960ba44b289a322aa0c82096c0250026025c0578061025a2e2c5c3944d11b200945c589510faa049c0028b30825b00940098097015e01840968ba314962c245a58213087e2b3446d87e30fc206aa096c097015e04b20fec02503fa2d3a096c061025a08e40bac01311ae446c7658fc311b2134c57d412d804a0184586946d169e07f409689a91ffe1ce44528b9d084e143c4e78127019a334c31b815d03221bb4351412d804a2d3c03081fd0faa12ec093c82f10ba23148df83e7044620d204bc09700c205d4093812c82eb00940ba8096825b00143004097815e018404b812d170d0fd60098c1b198a592a096c02500262c0c5c58a3f12621bd45ab800516620fd446b88d9084e11142238a1b12d217047d88ae903b612ac3e3812d04450fd63ea80b912a10ad600988d91bbe3f0c50d4097815e018404b82b485871bec25586ff0aaa186c0ec852f07ea18da15ac025002602bc0308ba31496575458482131f8644cc5cc80b90faa377c0d5c65d0e7d02e60d591bf24c61b3421140978dea025c11c8ddf00263f0c00280210172236439e842714361c1c2d885152266103c57c882f2d2a01c40ae8d9c84731f544a8882f076102e60098fc3000a2bf45ad8b2b042644cc41789cb03561cfc6dd4097804a008437a8edd161a51b45b0918d01721d0457980971e225b3c11c8ab91f523ffc2b98515058209ca11ccf1105860ad449340b9804a1d043598af31aca010c7c640af80c202bc05c8407170e3dd425b40b9815e2fec11c80af00c20014203843100263f0c4de8a4b166e2d2c21f8ecb11c61bbca2b87d50fc211ec24191bf04e2136412a835b0bae1af41d6800f11e6040c2f180b888633dd426244078472018400280af024e18021b7cb6d06c3004c31086b923da331460d8a0b0a050bbe3c887d512a220bc94d4239815e00945d18f75173905d60938ba2815f00940098061015e2e2c5c6817504720a5ea2688d8841f017410783171ee60dec263834b038e4b5c0694239804a004c25a8b03170e2e2c51f8757000a235c59886ab0d5a236437a8427088a2d5c15e8271134e260432282f516ce1e5411c8ae900861cdc1b78f5e847324c40ed812d1f8105d60098025170e2e2c4a8882f0e3a1f545818a3f000a2cc419589bd0f9a1f2c0ba8b45289a1ecc47186ab08f625b41ad81ed041e0c5c396926f04ea0dec8578637022a1ba20bac025171625443ea8005166246fc5c387570dea24c45ab82f516ce197c3ca8a252516003a057c025002601840578bab14ae2c3c10989bd1f8644cc15e8273134e27240ba8bbd22121ce47288f5f114a143c02189cf02f32bd4066862e82eb004c0128bab161e3f0c52b9133137a09cc109817516a210fc30590e506e61cd40ca85110ce62d8a0bac013004a2eac5878b9f0e3a2e9441787d50f96163c8998fc314ae26f415e89a7042612d47af80b10dea2d8a058c01322663f0c4de82bf12fa09cc0028213231a010c0ca8003139e0dcc31388d5226102be03080b1015e004c3ab8005177a2364213800b15f22bec5848b07105e1d5c49886f515fa0bd457f865f0f2a1ea40b986550cae1bec2aa951b0c3614bc31b41739262547c512400b8026235c356911b0d563f0c13989c9057a269c4cb8bbd001502be01280b100c2294c5d18b0d28da26a439c88a3114a2e74386870b0a1e273c7ff80cd02fe05e40578b4f081209cc4e48e510ac23b740b940af804a2c3425a8175015d05e600980250b8216d428a869516c21ae42508b7082eb00942189577167505ce0128ba30eae12c431b8b6105ea2952057c025002605fc52982bd046a26844db84ef089602bc98a840711ea0bbc14b40b180c205d405880130fc21f8c3ab8005137a008415e8271046a269c4c0897702e610fc47186ef08f6120c26c85d70d7a23cc2ef817915f2) (ReplayFast.packedGroup 6 0x24c42084047804a0fcc0108003163a2bdc593903327721a7c5139289162e011c58995452a4a02542408fed0e7d011e0098af722962aa442d804718ba143c04b8edd162a14ec73d809d85d6250c3a08adc812f24c457b8a270ce600d456e804b0b0a14c441986b523fd011e009914b155240cc42d820b008e2c5429d8d0105d609944814047802624c455493b9144e025c454803515ba436c023895f0e5e10e473e40978026188c312869123fe1dfc64740478026229c1a78c1b0f820bfc26c8e8513ae475c34840398042000c58f8951095d00363848c6115620032010c0250026000c5ca8709175651b45868b2514a626a462e85d1229612ec0108ba318a635546838cd119fa23cc27981a7126a04ac31e4021802600945ca8b0d28da31742e18709229617443ea8b2510b6008459d8039169e011c72086ef0b962dc2023c2ff14021fa421d831703da46ac107811504e900e60128b25161a2e54a368c5d0b86216c0108b3b0a1e1f5452984b50072011c32f916b0d125bfc1f386b10ede35ba023c0250026229c5ca870922962c3462e8a5316e2011c26a8b610c9631f2023c02516e2143c52985610ce600d4006804b09e213cc2c28e850abe3bdc4694021804a294c04b8f9b124d000e01280211716000c016804719ce513404e8013004a2e2c673944d10821c74704802d0eae001446c8b3124c204640ce8e5d042d02760098025168a38245c38b8b1606001459888d9279a1f5423d91bf0411011e5c280218026000c01680bf013a00840238bbf0fae0e4c002912d137a236421382350172339c4208b29033a049c57d825523660f5c3ba41198f2e046425682ba824f084c8848fa9114a230c28789cf2d9e03343178ae0817311a45a44047804a027400180b90976339c5a78133008e030c06fc0250a62210438e802d017e2dc472e87d31d060a5435a8e7508f6037c086c013068e0dc2023c841008d02e6012885b005a2c34a368b9d19ce1c744208b4f03fa43fc11d92530ef609e42a4854d06c659fcb388208813b004c04e8003005a001405c8bbd021a2e646738b4a821b38240868b3481731f544a88e090e3a210459b88490f9a0cac104840b17e90276012800305062e8a04bc4331e49000e012801300c2025c0018bab171a2efc3eb8b51000a236459e8447013a44cc05c409d802600945d58005167a44b452b8bbf16a21f5c11a809d01734734587409d94ae084c7d491090a1e229446189cf2d9e05e2033c01300cd000e0098175024e000c05c809d00c20014598831506421f545de91cd168905d601280130006049c38e80b904c2027404b885b00c22efc3eb87b524ca44b446c873d088e286c4b485b10b82438443687391032208c410830f01ba081c54c89a30b5616a419d88c3032602ac007956f273e126ca92412780c2025c04e80b9170a004c5df800508de2d2205cc025013a000c04b885b00c2049c38e80b90b560f142f6801b0d9a498c00787cb0fa6593415591148173004c012871d225a216c01480b9147e2cc418a836324c60c843ea8bbd11ae23645a28a1b0b6208e205cc013004a1c74896885b00521f5c3da911b02ea236450d85b10b7a44cc4328af9103202e41b182399532205c2d4849722e9049e0128013225a216ca2294571422499450d85c115b1027600980970006018409382390ac20b74615809c85bb00945b88a550cf5027600980250ac212ec38e863905ba2d3cbaa8e41010626840cf831524c609541ad8feb1cba1f4c04e801a85bb18e42b084bb04aa06cc16e86b50bda1ee472e8fea85bb004c012871d10b623cc23588190cee1a1431641b390ba5e547f885f504ae0ec40d992628473004c01281270006025c0308b6109d62dc461584bb07fe2d3cbaa8e410106268411c819f804a004c5a78b3b29a60e5a093c013004a000c04b8b8b10b6294c0308b0d28da520418a8b9d06421f544d48fa91ffe049c45188a514aa19dc33989cf198a2bcc5b0817f019e14542b382dc824f009458681271715011e38e8bda8007004c04b806114fa000c00289bd225a0e4c023819f147e2cc411a91cd0cb62d120cfc013008e098404b80030726018489689bd000a29f45df87d72236236414d8271084e269406e88671032227c0c986bf11ee11ec0cf8b2916922d0474d87950cda0aac358419f88de06c407bd1cd1659011e0098003012e216c023806104f2067c5df80f6833f004c04b885b008e09e4001839300c244b44de8b850e3a0fd40cf8b6687eb004c31086b914160fd21c9c0130fba1aac46b40f7802644b44de800514fa1f5c3da80af22361aac11a80f70e3a0a6c0f38aff033f1e5432f819e83cf004c239911b04264424a71918d11462294461866b067503de00989bd223608d42398b07081e084c884851129c6228c45288c30b262f6433089ce800700940098097008e29f40308b8b16c2000c25d8393169e1d3cbaa86ef08ca13644b981e714aa00945b8871d14a609540da868915e6498c3c180f70a624a6413841e78c421ae48f68643103214c40f34393804a12ec001824903622dc217dca250ca909268bf918908f603b42fa4003804a004c0238b611716025c42d8a7d00c21d5c13c8029161a51b45ce83930d2e2d3c083874f2eaa1bbc17d90ff08ca1f644c9800304910e4e012871d096a0a6c5b88a550f2a))) (q (q (ReplayFast.packedGroup 6 0x2c5c29d8dbf1a020bac40c823b0c9a240c0b8804119a650e430d861500e20f44bca956b09cd021e009870902f6452c19c8931031205cc4de80d312be064c8b886bf2dfe23dc23d81a302fe021c0968197a8722f5c30d82ab26123252043c65f2eda24c456f811b07a2021c066815b0a0218ca0bfc33912622cb41e882a90dca13b20b9c01303121c248a581cb162a2c4473d80b1162e2b740968173032e257a0bdc0130fc6537c46c41738026197c35688db084e05fc0bd8173023603b432b4197867224c40c996ff05522f5a0c4c01302f210e48d0417980264434384914b2772257c3b5919e822b02bc0058339126200840018b1d000a04545998175862a14f4b7f81318d46006c94286c90b46478208ac02100062e5c58e80af0016004c0028b3301622bac4de8fc31486216c0e58b5905ea2da432f812d022a04c46ef86ab046a230c07f96ce82631f8439582352d9e230a08ac0051666290c69f811504e504b632f8cd303b2114c0b98884822b004c0588a43022a22a4095c627041a362a08aca43032a463407fc207080102c649880b08177197c1ad86a905f502c664e8851261102be01089510162197c0d080ae8163004c01089510006385405788d71926307c6f088d9058a286c5cf801322962c7c0698b6a815f000c5c740978d8e106402340878cbe1954512944927d9011e32f82d6804300940098003172a1c245d58b2514a6002c13085d1229612ec0108b4f008e2e8c6aa8cd119fa23cc0d382850255011e0128b4f164a294c42d8047010e2dc404b86c70ae206aa04bc013004a2d3c384914b0ba22c9452986ef08ca020c31389a11152067c1a58ce312a6049c5b0408780261c248a585d11c8200e2023c0250e12294c1a4820d239610241b98c1f0e6a05fc15c403980261c240cb8ce2804300940098b95175612ec01c865f00422e8c6aa8c0f1a110086012865f012a2d8433d8013004a216c5ca8709229617440238c1f0e6a46343ea85c30042064c35f8087013223dc143827b091221a459d4021804a294c17f8465140206540104047804a004c42d8b950e12294c103820d010e0be4232804712fa189c02f85151bc222a4a7e80bb0b721cc2043c013004a0ce449886bf11ee17ac1e8840108f61fc45e34047804a004c10a820d172a1c2452982ff08ca280431387e9115233640ca4039804a004c5ca87091756174425d8a5316e200e45d18d551a12334447981a701fd00e6009802516e22e54384914b0ba2098442d800d1a062d8417582ff08ca28044c98acf03d6083455c87350b86008697a87e8801b19cc72c94ef2dfd002e0098047007200840018c931f86002c5cb8b0f0e12084c8998ccb001a2d4421f87b30c160dcc32e865f0ce6229c39f8b7316c630dc2e7400d972e2c3c1098ccb174a36043ea8005167a324c4988087001a2dcc32f841104061a2404c4087822a0c541018098801b004c1098ccb0e1247548998fc30c4226f44548235001a280c61b882a8017009400180210072011c649800b010e158c584821318ba143c04b8fad2da5025e00982132772158c7e18c9313960112043c0131f862e4458287d70f6a084c899865d0e7e08d453e81e7015d002e00980031f86324c002800b010e025c0588af915f6173421f86cb0c9902c600980250cbe4ee42e8885b1f8600141098d8118ba182c3ea850f16521734326827103262694b7f832307ce09b4358823b094a04a4319409780264ee4384914b0ba2216c7e180b10426025c33b89cb0c9a01145a0876d15c9011638480450262161a058c0131f862bfc57d8e411bee257c19d8d75196d025e10983ee810f2d1c58280871bed002e0098fc3192624c404b800b0e124ee40588095040602643ea8cd311ae307c73e81710e7e08341b4812d04e502c632f9676813324c4b7f889111261854378400b812e197c49884b510b6324c5828411001619ea04bc01310b6324c00280970e12452c04c8af915fe034c08a804515f902660098c93012e4ee4384914b126212d442d8005042636043ea8175165a05e41018b53231a026400982131f8626f411a827108e626942c980b11ebd05e61098c5d0a1e311a0bac21318ba143c6c087d51262216c649800501a6311c101817501330c5404c96ff0d46224c36486f082eb1c2408cc0451655034e00987090c4222a41a584fa812f004c25a885b1f8600145828b33042644cca71800b062a0454b7f8b59231a272c15a827104e61f544d2896b032a0f9c4628323139e02ac78880d28017135c0054047804a00e401080032512289c593869f163a2bdc9dc90331552011c5888119162e197c04b8b13024e19ec099c0130f02468c11a4127804a197c1ad86890d1a5bfc0078d6f094a0aac20e840d1dd63b040c485050b5a59ea08cc01316222c9c8a58aa915ee40cc5138119162639044af81710886523c66988db08f61ab41ad8099013641bc038411980262c448a5885b15ee24c408c8edd162a14ec175833712862b7208ccb11022a45fc25a80350f1a18f208ac931062a47fc08486c92892003a05cc45b22fd011e012801300422c9c001869f163a452c5548af720664ee4513928900720fcc02380971626549419384810d96523c4a740978cbe1a24b7f8af7144e000c25a8931012a080c76e8b15201e28f456e824f02e2334ca238070812b) (ReplayFast.packedGroup 6 0xc740cc89e2826300940058b8b163601440028e29166104a6012805100162e2c58d800516625d4c0534051804a004c0058b8b1636000c5c18087170e0014598912d147e2e34ae788f3170a1ad40948b4500a25d5476587dd026617b439f84230d4616ac65b865d02ca34e4103812f8e4a092a094c013004a2e0c5c38b8d2b9e2e2c47986b5170a334423d8005166204a45b3971301a504a6009802517062e1c5c695cf19a22e2c47981a70d6a2e1423d8005166244b432f80d3072626f453e964b05e22a0c3b140d38bda108c2d585a30556034a043c0250026002c5c580871c12254414b800b010e38240018e150afe04a400980bf1eb22d9a043c025001604bc5b38087168a2e2c5c6885b00062e0c58d8a3f00bb004c3d98ecb0b8a00144a38fef1c825b3426c833b135a26e44e9897f0fce01740f682c70d5e071cb6787b0825f002c5c2802500162e2c58d80051662021c5a287b3171a3b2c2e2865f289a216c51f85cd12da0b1c802837a810f0094009800b17162c6c002808702522d9c3108b8d0d72000c5c188f3104a209c8bf801316ce12d4144412980162e14012800b1716000c58d8005166202c6096865f0d125bfc1f380b0823324c40cb40b192621044096865f0d121ac404c82a90405021e0058b1b004a2e2c0028b31170a006e29e80871172006a04dc9310cbe011c36386ff0df612ac8ff81d90c2a32242ad823d0c6d021e010853d2612107c44c8362808b004c4548c3503f2065201cd16b15e900863f8809a8017004c001800b017e00b40108045010e324c01c89bd023204c47e18b4b00562ef44cb87e104e604a40588e2916d904a621f821318ba182c1b98673032a14445ae4039804a004c001800b005a0084022808719261c2405f8ba3025200e4368865f190a19542988b9d1a0e0bcc2d9881d08f606e4714942128fa2cec3a181df0c923cba01cc013004a09845a78ba30e9e324c38480bf16e2188479788a909763ed459d8345095204ac9ac8aaf1ce623e46df875f240e064c2a082cd007104ae2549497228d04a60128ba3169e00b4586946d03fa43fc83b823b0a1e12a41ad91b302520eb41f8812f0c6d021e0228003001600b4010891f010e04ac3689653026300146498119166d04ae043800b123e0114001802d004202fc649811916da18844f78013004a1c24a228733005a22a41b49456810f002c001802d00420094016891f010e02fc2fe862102c22dc2043c025068e2cec4f780a6808b000c005802d0042382448d8087008a25440988cd5025504c6704802d017e004c3848c1f14ea004cbb7412baa4a025e00988d8810f002c001802d008a02cc009808705be38244a880210e1202fc0028c93183e43cc53a8013004a083410a8e0912a202fc1a5836911ba4814356823509de33642f78b2a810f38244a88021004a00146c085ef15f101160128283001500860128013172a15d45c88bbf168e247c4f78b8e80170094001800b04c2008404392891926025c08c8ba501520114b0a411980261c247e187d70f6a5dc466588d91bc208340c18557143501160128097000a59942b18b99012a011408ac6c708ba17b415584950b56168c069c363116d01160128c930e125b4c022858d114e161a022c0130ac64ee47e18044812b004c012870922960014b328fc31926034c4de8d45012a193204bc013004a324c00296651f8609845c88b97171e2efc3eb87b52c2a23640c180970e7e1cf44b485b10e0e4384436881901ba2a644d185ab0b52230c24b8e9b0155025e009802517221ed43eb88d903062e5c5df9615000a59947e18c9304c229f41c9829b057a09c45b489a701ba219c44f809583261afc25e89f50d61021e010800b0006021c04a8c93012e2c9c5a88005173e2cf408a853d062a1a8cb7f86c90552003a08ac013177a1f840028b3d087e1c240bd8261137a00ac139899701622dcc32f860b041a189c454836b12761a2435880ffadfe0aa2058c0130e1218847da88a9032a14fc68082f30489025e009885b04c2025c0548b13000a2ca45a483150a7a1a8c00d86b50d9216ac47b800f06c63162054c0130ba24ee4384817b015e45c4242948f0e8e02a2057c0130e12452c2e8864d0106110c4d38a3311b5025e0098709229617449dc817b031204cc5898b2901a626f45a48b4112be064c35f96ff2c3a0aa43584095810e00840018b970026000c58e8b47148600147e18ecb1bee2ccc5c787d50fc2025439f83150a7a026c0b896ff0d46226c03886c911563c04837409580062c745a3885b06c22da432f80131f86290c76587e1137a0afc4be802b140e09cc138843f21ca0014305820d128e189c365848311523e2c1a581950d7a004c4798829029e1eac2c8869c810f0084005800312620ce40578115010e2c9c04a800d16c6025c5b98005167a36fc18a853d103204c204ac087164e0454057800b0042295c3848005167a02c457a811916e6197c04a812d16c634fc07f88c1025503fe57a80ff233104ae009870910b609cc0958fb511520d2c0ca85a70a2214d40b7412b914e04aa08cc0130e120ce449882610c423ed461a898f19c60f4429d814b16c65bfc72c4087822a02bc00583391262216c01080030396324c043809702e600140ba870902322cb20b9c0130e1205ec8a585d103960ce4498885b162a)) (q (ReplayFast.packedGroup 6 0x1b248b085ed101e166c26742c39262432c42d801b0fda220c161867709565bec31886cd2b1a036a161c00516662cac5968af915be093c29d82eb0086250c41390231d9108c607f81570462031619c81c112624c24185880f03b21f1c06241578f3a070438b824b02ae0e8212bc9310f8e5e54276424b8fda026201ec35d007908c62858b1e843b0d6c109c3fb046d06363f68717042e06340f541b79ae22e7a0c6c39708f62064b4a832b0462098c782836308a6107a093c79d0e2e1fb4839871906f214b41d08159200d03fe005880d00d3002c216806901fe002c14081e70a2624bc1ec40ff81fe1d5c00581e705c610b4034885b000a1164093837f046e0d84106412786b6197c3ca83a50d1215dc41f800f0b1247ec1f840ff801610b403483f703ce0a0417183eb0a260014109812706fe0ac422c820d0d7209943db86ad00a2128a07dc3d706b603fc25380fb03a23d3c09e8409036e0cac43d86fc81ff5bfc07f83e7001e066c3e5818d215e3d6a0cdc72318850636b4a84b8830b0dfc1068621085a1ae415881850ce613aa0c2c37f041a188435c835b0562079c0cd84eb0c3a3ff43828185031a5d0c20f419b8336092c07f800f043a185484a8cd284970d6c25380fb03a204f437f81b708110876b7f800f07ce185438288970df622440eb827f0be60874729419b8c3a36948ff85f70335084e0058236841b0c5429e88831245049e00581e705c601a400284590cbe08dc0938ddb081a4fd20aac65f0d125bfc07f8a2528fa003c32a85f11821021632f86c705ae3e242f6851d0109051624981db10a20f4cb3e40bb8176124c1ed855115910426339861d021253bc01a91ff03b2012c34385f719a63b942a6412d825a026a058c33907a25e549c2828b0756139c0a5810525d501a60058069046d01e62498bde80d3002c058842d05c60514190820d03ce0a041ec87d7239a0fe41098e7d084e1c741fb849306b6367420e82a500f201a48b182d504ae16c4125807102aa498a12bc7d71cfa111c2e9823504ae1ccc91788c284af1f5c452873284671c7418a88830a6a003a106c00b03ce0a04171842d016205141ec950708b106ce4419795036613dc7f885f524ee095a0a2c00b028a08343ab885b06c20dfa106c00b05c6079c00d8459086a39f414081e705de2a241fc414580160a0417182b1028a08346c083f8841b002c1bf82e312620ac4106845900361ae419c850519a607642298de4841b00140f3414580160a04158837f05c6079c3ea87e30fc20b0c35c862109ba08cc28283f904260f3c1b98427028a08321e7c3f90426079c1fb83cf032a094c139450580160dfc31085048467079c3f087e30faa0ac41fb88d50d5a09cc2a483f9042608cc1e7c4f10a9a46341e7454d926219cc8ff861d021253bc01a8ef703b25bfc0258659285115261bf86210d72141643f84eb9a4a0f3a26ec6210e120b8ca7e84588587002c0f382e3003606c600284588163002c0588236825b24c432f86c709d60b5c16185048163002c21680b1064255dc0d884c28163152432f800b05c624c42a68459025a02c438e882f09b902c6058854d9fb6079a2a4c65f00160b8c14081e70faa1f5c1ec89310a921c74417800508b213768df832b144a2f5c6ce84dd0dfd152600582e30502079c3eb83d9000a02c605884588a871afc7e445419032085229ac2ab0c1e16ac3cc43db86b654e435492c08027004c1ed43bd80260ef2004c01300110db6009836c84a7004c4de4025804a094a297c0250bcd145601285948a230094b3240a7804a029a039c02500e5047e012811e897b004c25e42478026091a281c013187913ee0098a5089ef0094b2644f5804a2952279c0131421135e012858089ab004c87844d3804a135206ec01301b913260129140898f004cb5440f9804a03e2262c013229512de0098c1a8963004cb6644af80263d62250c0251aed126e0128d54890b004c720447580265d52237c013232d11ae012920e88b7004cb5c444b804a1b9a222c02529cd10ee0098f84886700942bc443180265c8220cc025298d103e00991348817004c5054409804a49ba203c0252da51016012907688070094903434180260d021ffc02525a10ff6012961a87eb00943a143ef80264b7a1eac02525110ec601296ac873f0094a404397802658721b8c0132b410da601295a28697004ca474337804a0e7a191c01329e50c8601284f685f70094a2242f58026407a16fc01328ad0b7601294d2859b0094a0942bf804a522a15dc02527f10ae60098900856b004c89842a9802622d214bc013217d0a560098d788513004c6624287802632e2142c0130fe50a0e009912c84db004c615426580262ef2127c0131fdd092e0128a98848b004c63f423d8026334211cc02514a5085e00988f2842b004c47a420f804a0ff2106c0130d3107f6009869c83d7004c47b41e7804a0f520e5c025169d071e0128b24833f0094579419d804a2e8a0ccc0251729065e0128baa82ff00945b04175804a2dc20b9c013080505be009840482c3009423a414f804a2e2a098c01311ad04a60128b0c810f009459d40518fc62772005c0250026000c0058a3f17162c6c5c18087170e44b402880bf072626f413982bf04e2260c0948b45289a2ef4661813116ce1884558819511520dcc1de867525c6) (ReplayFast.packedGroup 6 0x213c1da80ff15d6006c42783b501fe0ebc096814582ae11b209ec493136504b600d83bb109e0ed407f8ae90e120eec0cf83af1262213c19c814b004a0db42498aed0faa5bfc08c40ff92625db40ed8d1f2f29015e17580568197006c06582e304fa006c1d7861f05c60b541db83f903ce006c1d7861f017600142fd40cb80360ebc065861f082a03fc58e812d02ae2c7a096cb27038e289c00d83af0c3e10540968b1b017617ec092c179021b10e4356954881ff006c06583af0c3e105405d802481970b6cabc404f909e31bc1da403d8a8e152cbca8ac8803f14ec0ae401b8036382425d8519003700f407f810d003e1e1438a804f024a0d6c00d84a701960fc417283a71f02149401d40cb81260d7462487850e2a0e8467d82550e9a07341d681bb10dd006e01e80ff003e1c54086804f024a1b743c2957706b6312400d883b001e1deca9e959b0c2a096c2a988031f0234c4038881502b251dc3ea80cb01da0e742108427027a025c0cb413d812e46240ba412581fe007c1ae810d007a1e146248715024a0e8467d8819107220ec3a681cd0faa21bc35a8a5d042e103c0cb404f8f0a0d7438a8677009e0de47d787a51caa20b406d81d1027900f601e80ff003e04963c2871520ca22b42918f80807b03fc01e801e821b03fc161801e813f129c8e1401f81fe043410e801b01fe04940a2809f008a007c18840458652065a00fc72910b6007c5cb8a5716a22dcc5b1843f0c4214ec3db80970d561ab461b8d250d76057c23284d9010609c450387930089057e179879312d9007e42d801f024f0d845b4401f829a1ca442d843f0f66025c0af86ab0d5a007c70e84b10f0227144ec823500ba181c16381ed024e2d4a0afc43f04a61ecc13284910dde12c43c086ab12fe0b3c11a414d968e2d0473d8b3e80931e6c30e868102be369402483d70bf22f34562807103ae1e8a0a2c12505dd049e197837a824b043400d80ff10b624c40928b97029a2dcc09381930eaa2c3c8658b630a7630dc0ae814515e9049e5b98621172e092c5b18c371a4a1aec5cb8b7316c614ec42d8231024e2bd4587815d9286010c12090bd0ec50496086801b013e05340ae80ff035a1d540e989310e2e1fb40c6812517a5057600d809f029a043407f812701fe05740d6cb8f16d61ae40d6415d8e2e1fb4b7f818d02ba1f2c35a859d099d049e49881c1024e0ce4984822b03b2343c14e422b8382203c038822b05190a7619c879d038224c400783a50c2a3acc8b04231926205120a6c2310299049630d81250656401a118c6d303a624c415c414d813e0534086415dadfe24c4007849706620e3c4078118829b03fc32f8861126232c47fa8631001e125c2ad833125e20e3c458410d813a08c41b1815d0326006c14e83050472071c0cc81cb05ba0d1c21d8d29021a0fd48a78e1d03c605344ff4305853a0d8c00d80ff0e52216c1d48a2706090ea6002829d82ba006c04f829d06150d8e118815d00360d8c58e80ff21962c5473d829d162d0d8e0ae801b01fe0d8c8658005033205fc73d817509ea1a221d2c80f0f3a0e8438b885886c7074c49880ff21960c2c36982b98cbe1bfa125c79b04962e7a0aec01b013e0ae40ae8311964e2c7458a8e7b162d05760ae8311065306640ba8e7b02fd0c46002830b96662cb473d8b2a860b2c4c2408c9b06961aac54d8d3485730ae4177c0ff05af20dc41e42b9803603fc49882d70cbe18b47fa8cb10a5a16b415c8b1e85af006c07f82d71262197c3168ff5196214b42d682b909750b5e00d893101fe197c873862d1fea32c4066852d0b5a0ae46b38b348573003c38b87ed2a2d06ae0ba82dd22fd05760628196813f432c07f401b81fe006c5e8809d01fe006c04f8315107606ac3c287150c2a1b243518c4902ba200c03841ab90761c543c28a62813f08c400d81ab144e071c588809f162654942408097069655145e782478b8a1cfa04fc0ff013e2c7a0d5c01b0eae216c12382d705de072c0ba808705ba06ac242897506220ae2177c2d70036091c07f952505de025c3ea80052a8a32b45968b291656251c7d784850906081c4e5837313c2229c89f833a85df00141d48b3485af006c07f82c390260a7632f8688848f03fc04f84bb01fe142c04fc78506521fb4b07809e82bf18740af4231878e065a0abc9310f3a0ce40a5824a8037006c04e8085841a08da00dc01b032e2c9c0028b3d041a2e7a00dc01b01fe055c10684bb163e0834042872910b6091c50f8230848f48dca7c423196d62e3c02e8b4882af006c07f90cb0e52216c0ab8231144e071c5898b11162e5494aa28097090a120426085c50696091c25f4231846206640e5817f02ea021c16e81ab09a6453c2428975049e34a41348902846332b40028b29166601745964157803603fc363883c81371e7438c401b81fe006c04d809d88b2079c00282e2813703fc00d809b2196216c04e8239032e071c0cc817f02ea021c26984bb02ae04a476e8f9b0e82067c02188331a5e41742b786c10b762fdc30340c5800a2cf200dc01b018a0a7204ec09b01fe432c42d82311dba0a741618b27163a2c4458b8b1515ee453c127853b01390b0e0028b3d0586142a14ed0cb1dba24c416b8315001e0cc41c7874109260d6c498880f053a186c2968305293a18d214ed30900e20a7433642d78c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x4545764007817e031405f8001012a003440d800700e6020414a86c30d82213c25a8005004a08bc7648b2b006a18f2040c005165901ce0029552800f1b1c7c4802480030004003807280ff1f7c43382c1012d01ce58f80679ae2002a00dc71708f60fcc25a835b01fe18f427d87d500cd001e000800b000e006c0398b968037006c040800716d21ae410b8007012a020400d800107e6208441188ed16d2188425a800d0a6612dc31e401b800e34dc00080bf01022da41f9800b012a12d4006835b0926006c10b826d1d921b0c31e82e705c2219c3ea8b8f0e2e019e44194b1001e168c0b1900680372064a4d84cb0259001e0408001012a006c25a800b0e520fcc033825307260a0c1ad849300e62dcc52b8271046a09cc4dd899908e6001c58780b1156242cc2b9829900fe123406986b709b20c4c12082f681a7295c6e68c3709b20c4c0fb407f8c4201fc35d81490b2607f2058c81922f6242474d87170d7633fc6e682a516c619cc1cc400784a60a0c1c9800b00e6295c15e898d04e609c4310872904c2034c5588195077a001c10c80b106ee2bd4056822f1b722d8a069c9090d7637348658b6280cf094c1c98283103608f4b898a7d042e069c51b8271046a0af413989bb09b225dc239898d09f6090c17880670c4e1d7c10c88a50e1e0dcc1bb859311aa0ad200dc0d30102000400d800a81a7050c04a80810002002c006823d1036085c0d386b508f6039407d80d32196291c5b58b5b15da3cfc1278ab114f6396a0a1c0950016000404081390037124c05f8b7321962e7c5b180d3003614ec35a8819218504e611e826101f7206c10b81a70d6a11ec06990cb16d62d6c79f82f10141038624c8f4a810300040058c97000245ac005807307e61ca404a84b5050602ec0408253072606dc40d823d1c3a085c35f863d04860bc43af88a50e1e314411a89ab00ce02c456d4081800203ec005400180160254006808100222c745938b111fd208f410b847b090e038458b86c11562432c58a853b18c2396c3b1871101da000411d937f075503860058081012a2c740088b27163e1c5c0068fe9042e289c58888bb047a121c2448639120a175c47787d5296216ac8244081827a020404a84b501c25d4c28540e1800a0a0c6568b2d167a09b440d823d042e1b0c31e828705e21d7c3b188a50a7616340fb4081812a04e40028283195a2ccc57c80e104a60e4c13889bb096a00340a28067903608f410b86bf0916019c1208081204615943b140e180161b1c2858717115a138c07041398272025409e800d072600141298143028b2cf4ba982ec828732b41418271134a0014130800b0e5212d4006881b047a0374176821708f621ac1808ac90f9213c412180b0827304e409ec005166504e636380bf012a00340028b3d047a0bb423d84e3159104b618a81079106003a07fc3f305c2132c31e8540812b00345908095109e002c652804881f7197c18640e58cee076c4308476812b00345908b9101fe0eec5778095045e2d740028b3700e645ac5d28b6d1cf6041a04ac00d164203fc1dd8aef17222e1c33b800517322cdcba9835b09262e9404a80fb039e034c35a80e481ff00345908005166e002c07f8ba500e75d4c03940ff801a03fc5778b21000a002c5c884b5025a2db412781390172209c8f64139801a2cdc5c884b521960c545ae82eb1732220c24b800f01a60b8435a863d03d504b60068b21000a02ec59b40ff801a2c840028b3703b60fa407f8ba5123e1264276832d02334d6425541079732035e1f481db08a23ee422980d681ff0034590800500162e4486580fb96ba2cdc8b5849313ee2db435a8e7b01a62e62072c323097a085c441819b103259c400740db8d8612247e440b1857a09cc4c680b0819735c405340b184325b3c2b94077aa7246c45fa4049800a2cda01ac53b18bd006e38b849306b633fc152801b0fee14b42d184670ba9006e1129006801b006c0068049006a006c024800d075e0ed403b835f1e3e00b41ad85090b064b4c5884049801a006c21281390092026ea5a875905c5012600d800d084a24c41d781db1c321bd433b8edd189a003c30a8704806b0c1c4178236801b006c0068e0908e200d41da8236806b24b4006c00d05c6006c01a82d507660fac1db83f9046e006c1d789310672052c17181e72dfe001422c8493027a1fc408c4035801a0b8c00d8035089a0fe402482370f3a1fb41bc809b01b64d52024c00d046e0034065801b05c600d422683f9052219dc0f383eb085a001422c81852c1a03ea01ac01b075e00d407f80491dba24c40ed8e190cee21446268143001e039430a96c5101e50a2024d0cb006b076c07f800d00360ebc33b80351dba080c11b8c4d028602640728cd2801b006c1d78049082a01b40a2801b075e01240368931082a0ce40a580cb025a2c5c56e8b27038e2c745138b1b0d3e05ec554955d001a1ae4361895f02e22c7c66988830132100413d80b0801b006c42d8b1f001a2c5429d82eb0402390a024c12d164e032c58b8b1d0036216c083815700ee3c7c1df815900922c5429d82eb00ae1b04258838082b3006c0ab8077077e3c7c083812d164e071c0658b17163a216c58d8291162a14ec17580570d822aa41c041579262055c35a84aa82af04b458e8107164e032c58b8057006a2c52096c01b0776) (ReplayFast.packedGroup 6 0x1f600081e7004a0b8c034d1cd0361009600080252ea608da024c00d05963e0201ec49f1fe1000e00082372ea6000c0348bd1004900e638b87f70b46220c45940318d8e217c446402580020034190821d00070274000c00308d2000200dc00d0091000e000800d0036071c0cb8003075e213c8e68081004a05d412481b30975000e000800d003600c415f8035000500c600080030036065c012c67f2a7a193c5d6826f02ea20642fa8e5d01da462444e8da08037000401e801b164e034c427401b807a006c0128b170062105405084150cee003459081db00020ebc58d87d700723b7413c8c4d0c1205046b680ed073a025c8c4842722c62c7cb4d810680732c6c20a81db001a289c00083af00722c4465d886909c211dc12d93091caa149c2cc8a12807300041d780390cee003488687730d5a1aac03e84790bae1dac8bf40398cee01f423c86c90c224b22018c00104aa473458b80310e2a1e2c3278bad04de5a042fa8e5d28de03b48c4845e806300048e68b11001a2c845138b1b1176146c3da4025807a006c0068001096a00c442791cd004a076c01c80950a1606cc3108289000a0a6a04ac001000a03da039c4890a8500f60068073174a2c9c00d8b7301622bd41418095161e001459e8a570002000c25a835d16c600f405d853704a6263c138898109b207241898cf71e22033c1b586db09f212ba039c0b1012a0004001801b001a03445138b21162e2b7457b8629009f013c02180731f1a1edc0be81810e6d035e5b68aef0b4a188435c898f0512035a039c26d008600f4039827101b9034605880950002000c00d835d17a2287c006802928c651c457c8adf16560a0c136804300e600f406e8271088e03443db817d0e6d037644f84d91d920a1c19940738d8601ca058c0010006028683294f8812b006c00684b5012a02c45138b21164e2c5c56e826d014245fc35c88bb131e035e205863c8163000405880d3800a473459e40bb84662e7a058c0950002000c00d80a104aa193c8e380ed000a462407b40a18002000c3c5871504aa09bc3278bad1ec2471c72e91b1255a1b3416940958002000c00d81db044200e63c58715001a473412a953d0c9e2eb49d38f612d021404931800f09920aec51a401b801a000400d83af0102213c20a8b2722d600e42508b108103000433f8c6f04aa197c3ca86892f2a20fc007815b021e22ac196855525d219549758a350de6139a027c7df0632025c1628f10807b1f7430181310b823ec200dc0010006006c01c804f144e2c9c01e88bb07da2c42039d02103d5013e0278001000600e400d865f0f2a1a2400782e1000a0a0c1298081143e025400986bf00e502560db8b3c80e70e4c13884b5277a01ca040cadf1ae22bb2039c9810c8a085c0f5811b0346227a027c001000600e401ec6c7001a104c87340398cfe19bc6ad401b8002000c33f8715001a57545d28b0922d6124c1ad8aef06ba197c3ca8b5d0d12003c12e83ad08b6104c32a905f0c65004e53e839313a1000600081c70026067c1dd801b001600d66b884ba8037000400d800d0ca20afa00dc03501ae0004009819f007205d401a800d033a06640e383bb0016126c0cb844b042e5c4c13681a7032e067400d8198807302ec01ac0010ca200040e38013033e0eec006819d0332021c697826100161ca424d8197042e453c01a81750072432c0bf4035842a069c35a8261096a00d40bf803d0676020c4bf89a3132e19140698e6b208100f611c824511de17842b495270b861faa01ac667007a1952009c03501ae00d40068001033a071c009884f0016066424d8197042e08540d3916b02ea1ae4136801a806b00340008013067a0afa009c01301ae00046378175032e00d4009800d033a0664117817f05d65c4c2258db30037006c25d4035800200340ce81c70016013c0ba801307d2066406b819709765c4c04040138002004c328819680270004043801318de05d4006819d03320984117803902fd004e0008c6f02ea076c009891f27da0462009c199029e1c240e38347001a126c0cb8619000f100c31d8216800300340008007163a213c1dd8aeb03b6004c5cb891f2ea6127c9f693590ca65e1a009c00700022c7442783bb15d631bc5b483af012a12d400983f3006a09b414d403581022e3a009c007027a2c72003c007002200341ea8b1f1ae2001c008800d07aa02545938b1f00022c4401a8b1700e610540ed80130cee004400683d50e2e2c9c8168883162a0b2c7718eab0dc501ce58b82610072432c58a403985d6453c0504035800e02540088b27144e22ec31c8007002200341ea8095164e2c7c38b8fe90002141c20a82951d92453c23d8489159224142d585d711de1f54a584007812a000442783bb000e00d4039803901ae2bd45b9862101622e341178b631b7203b4a9c40d7aea6029a01cc0e1007101ce0008035000e213c04a80bb00e60d6cb8980c587f62daa039c0950002213c00380350176206c00691ed07f900d601a8005167a5d4c59a4035800e00041dd83b9006a01cc06240d3aa4e037443540c5909e0014012822f061501ce0028301166900d6476800d00e5001e00083bb109e02fc003803515ea031406b8b9e818b00d400080950f1202c638487d706d900d600080070776213c04a83af0ac600d409c8b85010349c40964035a2d6)) (q (ReplayFast.packedGroup 6 0x1bc07988770ff22892013c0010022324c32f8c050d12003400d8055172e2cf45c68b0f15ea00b43849033174a009c5a88c9b1a6a00fc35686ab0faa5bfc318862d04e6018c28789df18ba082c3138619069e1fbc278808b031e181c7d88b630566149c34682a30b5a1f3a013c0010cbe1a246028931004e2e7a02ac01b0022324c036807d00aa018203ecc9316662be45988b2927722aa4819813280db000400d865f0d1200446498c0500da22ec03e8b911262009c5c7407d800201cc64988bb001a197c6028189229e38745818b8715d20cec4988cb3134601f423d97951d921b3c40c8b8509a21c0a03ec001170e0f2425a81512f1208ec03790b90566010c5ab406d8002197c602851112622cd4013ccd301321044101401b8cbe009c3184011803606640cb8001029e1c242628087229e197c602806704c2373c213801103960b740b086cb047a12fc15b8a92802300041a9865f180a019c354805d285e004425d4067800208a410f833e80c328bc5a38189168900b63eb81a08037197c016801b00ba000c1308c93008e2e5c5c6870902f62d442178c9b0d5a1aac316850f0e6a1b141a684d503c61a3c0b7405d80020f2c32f868906a61aa40478a25001e05ac32a860d0aa2137c46840479176011c02ac42f193634d424084bf09821ab43558bcf04e20a12023c001008e06245a283e1170d011e0008b4707c22e42016c00104c214445998a2b167a2cc442d80a907c22ca200dc2610036000432f862d0a1e51cc363802d172e1e2487987d70bda2e9428e90ae805b197c316850f0c72011c016842f13aa1b2c6e08481097e17941748904808f254470a9406805b000432f862d28e61b1c2f6885f215e16ac27e851d2c29009e363868928b21a8a00dc65f0c5a1b1c2888005165224c4658804723fe3222008c6d910bd0036000847d1dad002e000835320d63bac0459432800b14445998a2b167a2cc442d80a880070d94000c00d0002000c0f382e307d60f6402e80550007000c0068001000a071c0168b1316422c9c00883af1e3e01b412a81b5162e032400586b50d722c6cad28b11163e49c42114011800a000c016806100362bdc0088005005a2c9c0068b2100022c4c0e38a5d064e549447893cc80370014016800300c2002e0008005005a2c9c001953d10322f441934005800a12ec0028001076a002c001835d004e006c0cb81cb0e2a210406f90571fd61de4104839b0ed1009e001801b0186065a00dc0350002072c001800d010e0e7c54b8dc0800b000c00083b50016009c00280cb1f390016013806700020ed4005800306ba006c21f8005012e2cf43ea81bf1669009e013807d00ce009c0018757001a0dba033c001076a002c03380050102032c0db408180062cf459a8c210a8a39d2033c02700ce01f600d843f00020ed43db86ad05061244365806988ea004a033c00d14960004476820f076a002c001835d003600144718b3708f6197c873835b06ce28e43164027800600041da800b17a202fc00d843f001a1edc002809709222cdc59e87dd0fbe238ca688beb0e7e0d142c6401b80020ed40028b29001600465e880038006006c00683d903ce00041f58011004e032c02ec7bd0501009e001801b03ce06c4008401b80ba00040018011076a002c05f800d0196019c00d8199033a021c0ba8429068e18841ba84bb0c321c5c0138f692b76051c10387530a1e14ac0bf84d31b7215b461b80ad021624f200dc0670006000400883b50016032c02e801b027a000c008843f00020ed400580bf07261edc3568005012e0a0c2488b2d005209cc3108ab1032a304c1de80cd015a31ac6dc8b2a80cf000c0008011076a002c065805d00ce021c214834706ea033432f86330a4a52e425d40678006004402e843f00020ed400580cb001a025c85186d1190a197c3ea868905da165c47c80c68037000c0008011076a002c065801a80bb00040018011076a002c0e5800501962ca2001c003001a0c8402ac2e303ce001410e84588007000c0008583164e065c5cf800500ce2cf2014c77d198605f41384003801a0004001852f03320674005823d006a0b72001c00d00060f545908b1d163e0004589823d090235c4588400380020ed40018055005210fc02e82830f66099424885c500d22da4918843d158501a621f86cb08ea206c09980810e7e0c7465b405d80020ed40058729001a0172014c00d000201540148003076a002c865806880ab000c00083b500161ca4006826121960014034843f0f66099436584910b8a238c23d848300aa0174141807d01022d645b48db309b23e2c4c4858d0dee272a040c1330e7e163445283490ebe1314567407d9036227c3be8aeb038a09c202ec43f09222e4402e8b6c80ab0154a7c4069801a00040058b4716962d04594814d167e2d2411e826d06b60bac23d802581fe04b2001c001076a002c006820f0cbe000c01290a303164d8403794e91ff9000e32f8001076a002c006820f2196062c9b0806f29d2000c7fe4049809e404c0fb4025801600947c48d850bee199407e871b27ee322400c8048804b428c0054003801a00047c48d850d6a17dc237835b0b8d000601284690002009400182e303ce01f404d806907f101f60068003004a0ebc00081db00fa130c23b84e110d232ec984825b1caa14842cc871f2d19) (ReplayFast.packedGroup 6 0x1ab469a90c1028e51cc3ea823515ea026419d805b00fe30dc5b9405b800251cc11681172b621d4c315811e808f00cc00d804714862ccc45d8b90808f00cc00d800d000a1ca402d8073090208f4525804680e728ac59b823d0726316c241813280b72ca451788bb169500ce00d800d000a00cc59e8b510002295c42d872915162c3c64d86ab0d5a34d4a3990cb15ea2d8c02cc04312da0c5c16382748067006c006800500662ccc5a391b905ae2da2019c0590036016c59a8481006634d464d8e1d00e6453c5e785c517b1016e02c800d169101660008005127e1fb438b885b003600343948dc71c3a020c37784b105fe280405880471a6a016402d87e681631fb438b8dc705ae0c2a041c0010036003470e8b29029a2bec59f8073229e4f540418ae1134e010c0ae90b90a621d6c32f9461042d006e002801b00c22e7a00dc001000a003400d820f08de1ad486594730bda1a8c2f480ada25e1c0204cc47f1bb1006e000885b000a432ca39801b01322e5c5b18af516e614ec5458b0f00864f242b7815d0bba176c8614099800251cc00290cb0036216c545800d143e0014394809916662d1c97b8b052afe34d40198c2d048d026650f8099229e011c5a08afb15c22cfc12780db0a76250a023c481008d02665948af915be2cac59682050962010c29d807d849e240a006c005001a065c03e809903320674056971302e902b600083c900ba41942e4407d801a01f4002803f09750036002800d013200fc5cf407f8002197c6028aab21460b2a01fc00106a60f2478980a1150d003603f8099007e0034002800107920d4c7898a870142526c10b8b990d723f8a050c52d00de1c5c3fb82b3013501fe04c800d00fe001204ec427012d01fe00090cb28e601fc54385b10a5a18d43318a1f01361f540988097086e286a04dc00126821d4c11682ca8133001404ac00112620d4c1e48cb31e26203c543852d1ef618d42ea8663011616643a99795070613a427381d30de101fe00081d908c603a40c8863506ae096203ec005000232cc1e483531e26203c543852d1ef617544ac863480d700041e4835300d6118c85595f12bb500fe000803f0009018638b80419b5e0002006c00d000900fe32f8c0526c201bc543400d980e0002003c81b00fd00160068007000a021c0cb81cb13aa06ac35a84bb002300042f685ab0b463d9c9674005800a2e340038b970e1205ec59e8b51007e569464d8de1001a2dcc52b80110056188461b86ad140e186426a81f9046a0d3c277401180022cf45a88d350faa56945d28b970e1205ec6f08b7314ae1cfca39888302e20d2c0c0817d196e2bd423d812102360c3c02080ed00222d8c29d80431a022c3c11d83a280230004a39801f0c3a19cc159872524223ff483e887506d1001600380051706535411e94d5147e2cc45a28033002248d2023c23d193600cc008cd35179e17144b64005800e00145218b33168e4bdc21784c1012e00cc0288285097d001600080070e121314554817b1926003400281890022036c26c864d133610e43db818102ee05f4a39803315c2046c0778047114e18fc17a816f03d23402023c7090c3213540f787c102e61d744788642806712041a54011968210bc24086cb03f5001600080070e121314554817b19264ee40068b2d1652001424284650c9a272422187b7030232dc0be947315be048439b826904ce1cd4b0f81fe800f0004008800d02ea065c003832923da19cc25d849b07c200ca003c00d0022053c0cc81970e121314043914f02ea036c2328239008e126c55880070c32135408e4047810212ea00fc0010ce61332008c00d00222cc400f8b8d17062d9c73d8b570ce61ae451f8217008e2e14ae780339262042200fc00d00222d9c5988b8d1706453c12780db05fe27ac0198061003e2e1a030c001052a2e1435a85ed0b56168c6af92ce806702545c2401f80020f2404c97890262025c2d884390d5d0046006807d00222e5c00f8b691486009e45d8360803f0004521910d171e02045c887b50fae025c2138a1b22a21704ab44011800200340138c930e122e7c008801f174a1f5c6658033012d007e00083c906a63c4c5b9893119661a946698af5131e30dc00f814b00c1007e00086a515ea24c442d8b7306722c3c084801f16c500465cf817b01022e943da87d71bc20042040c00111065e541e483531e26334cbc480010b461a2c14f8388804f01f40068001192606249dc870902f6009c4a887d5098a2aa41e4835328e6220c04a8099080e11ac06d895f08721edc0c0817d023603b407783ab1e9e0204a5885a3011d0266000895111060f2403197890662168c457409588f65e540f586b511a5020611d91491a02077c3e0407d801a14445998b2d167a1c2459a8aa92aba000465983c906a612d47898cd30d4a2b7c05c88832f2a5e242d185d50d16143cb64838880db0ce4031c001196624c41e4814b0faa2544030d6ff112d009e384817b0262004650d8096801b0044013814f0252021c006801b0002067c32f81990e12065c11c8c050ba21314039846500c2216c02a81cb13aa370435a88190976195432b8cd30a621d8411f86270c320d3c10884f10202018c4a1817e80c71c947dd82b280c3065c0cc849b1a0e52a410b40559262197c02a8cb12f2901560008cb30792197c60281512f12))) (q (q (ReplayFast.packedGroup 6 0x23c25d96ff0fe2225a031c00106a6023c1f08055067224c40a582570dda018c889888f001d018e08291b1255a546c09a82d280b7031402d80c900aa0014023808110b602540638063024d032602d80c50096015400cc001126247fc00f80191dee196499d94350a71031635280008103016c00283af018a025406383af018a0204bc640c796060f0c57440c5800232cc49881db1c321c04061c6c90445018e1858c930249016e02a800500b6018c5b98001172e14a45c68cb306a60ebc1f08f130ce62d8c6df8339103250e46698b9e80c70004294833900c632cc4988097084e562c5e1847b1d9245fc40c84d116d5016e00085290672018c0618b97171a000400283af00b60ce4498814b06a60f8404782570dda00141d790f3183e143c10386350516516412887ff05a5030e00085290672018c1a9808f0b62324c6ef8097143610dc1628b33183e2cc202dc33903b6095a023cb0f07862bd200dc0010796095467581b50cf2013416c8100800b001402d84ba80271bbc00940058036001438a80408037016c02382df1c5e000400d804700b60b7c2138005018651cc1a983c9018a048c29c936f2722022c24e92ac8187016c023801b05be109c00280c500020f746fa8353272202348a88539011e087c14740478186016c02340c38036030c02d8951012e109c062c001154a02f2061c0050f22016c4a88097084e003205ec0010792454429c8207019a00041a98b5b15da19c458340bb8002197c9ea90e7023e18b204ccc6324c902260008a9506a60234354808f108601bc2ce87cf23ca0abc76b80b0810f00041e483531e2620bc49886a5196624cca7085b728660abc038808b0b421f3a03ac001186244ec12d8ce901b24e1a02dc0830009006e002835d0035005e000835307961e5c07a8e4f291a33ac12a82a100ea540cb4481b9002e44ac6c8401b8036016c00280831c5e0b7a041d45b0001016e02d800506ba25440008353079222b404e8df480d719cc18f405b80b6000400283c905a224cc00f405b9cce0002016c00101c601c200dc02d000a00bc339801b0096184c000867306a618743c7801f0e42096c68b96351a2a1bf46128e4c805f000412a83cb0349006e000835d06a61e3c0de801a805b001400ec02f0de9006e07383cd05ca2a02006c07500010016016801d0332006c269817f00fe067c0ba8005017e1884006819d0ca2072c6dc80ef01e212ec61b8061086206640a7805b19c5006e00e807f005a05d4002800d010e067c32881cb017e06a405f8199033a30dc310801b000219cc0cc8239029e1c2426a8619069e016c0948ce30f8230141598147084e565a02dc0010332053c384835304720c7402d86470806340417980ed121208ec19d83ad08f61e9c88f86df0111016e29f87c104225262019c0010ce60f2c09187ad180a0aca016c01d000a0004368865f097650843448ef10d6100a600081db07be247c24f86a71a4500760008003001a00cc02d802d0e52001405f835328e6020c1c9806b143e02ec86080bd003a1ab40148273168e2bac5ac8a15160a262c10d804303c2358200ec00d0066016c01681310f6e105c3ea8427003900a68608a1f017e1ab411a827104e626044b580c31a6a10bc0148147018e026419d8c370189031e5718adb15ca4f347b587c91b99030e0018ae1167e2bec5a08043131e072406a40bd800208b4ad880b1066e1efa035c00128e601aa05dc00116562b7c5998353165a2cd429d87171da6089c05882cb15f2337c3a84083800200b4a398005001a00cc02d80bf17222cdc5a58aef16ba10bc69a80990faa01ac5b6853b186e0574584822d2b6202c43df406b8002197c64281030c5a301425984d680b7432c016c06b000a02fc006803306e21ab43558c9300fe016c04190c1046a030c05d80bf005a02f45a28b67085e026461b8147067502f63eb95a50bb207c45598b40805b197c0fa802d2301020e000835319262ccc5988b2915be2cac93c87090bb2332c506809702f6081c21382351b9e0e2c19d8af9019a070c39b405b801a001405f8b8717222cdc5a5805b0e1234d41a684af03ea2db2035c00d00660dc400f81df0ce6158400280bf0d5a1aac649807f00b601ac8608271010602c405d80bd018757945c140bd817a00b45b340bd93b6263c61b89090c0a21ac8708d3881772b84ad28ae8816300041e58122810719cc3688c850206427c87392a701d501ae0018c9316662cc459492790e121764665817b098e1b1202dc0bf06e21ab43558c9311da2e1c5c88b3716961c240bd8d35005608d413981f5140e189c5b68619186e0d3c0fc84ee80b3000448f806b150e01bc1594033806600340028001123e0f2424f806b0d4e2a1c273806f0a5a109c15980970faa02f404d4033800a0034000891f0792127c4f786a709ce109c16f401d80021c5c1a995f11da60b2cb2e400d800a382425d8005006601fc00e8083000a3824006805b0e52216c05f80b1143e2d2464d8d350d561ab45838aed00b22d6a058cb3315be2cb45958af900e714ec61b80728107432c02d401d803a001203fd473000101ce4c7815c80b70014704800d008f2544acc403380020df448d8830801b24b4002c00d000a006e03084ba801b00040068005003600cc0238b9714ae2cf45a88ba5173e10bc38b8c9b0726) (ReplayFast.packedGroup 6 0x22b405f804d005a03d4059808d01ba042c3938fd102d1009e03d80051c2a000c02c801d805200745c2400392a2000c3eb8b8301f62d9c0138033800a01640148041236612a409587070476350455740278fae2e0c42d8951000a593cb8982950d6a04b427f8037025d000e4a880031c122e1c0fa8e0916da2e44002807f005246cc019823b28d5000e4a8826100fe00141f9802700062bbc5258b91170e593c03d80d7078202a2001c02712a201fc00183af00f601b406780cd01720f0457286b900ae03240c34003804e03ec00180a596d20d845cb4003804e03ec03680b919260014130807f07e603fc5b98b8d15ea18843f187e10e1200ac61b898f0c32281c05281f906960144139800309b2272428b853b05e503fe014826101522d9c73d80c916ad02e603f800507e62d445708b4516822d1c70e85d1017103ee4a8807b800a016401480171bb61034391810b074e03fc03d40d5800a0134016810b1bb5009e4a887d504c201fc002811317222e1cb2780d5004e292c0548b4a81ab0164026802d01ea023c06a80fb0216041c45f920d0846148477d4113841a0012088c0590e3a21041f3810480d31bbc034410f8e4a22f2001c00303c900060888000821b0bf4000410b91920002084d5f10001041e4688000820b3b4c000410399520002080c4cd000103fe7b3800081fb2a8400040fb82da000207cc1af000103de659800081eb288400040f38dc20002078ca87000103b6569800081d7565c00040e98a720002073c00302a5039620d800081c7454400040e18cc6000206fcc3f0001037664680008117022c00040db980a000206cca950001023e047800081ab5bdc00040d3ab620002068c0030891032e5028000817b23fc00040b599d60002051d36f0001028690a8000813748840004099a42e0002048c00306a102367898000811331dc00040878792000203ac0e9000101be1a9800080bb000c10d405b870e000202cc3550001014e22b8000809b113c0004047844e000201ec22d000100de10f8000805b0f7400040298796000200dc6c70bd9005e000821f1c01003604c8a4a800b0004002800d00fe0d4c00b83fb0a3d005e000800d000a01fc1a983af0a3e010477588c91ece0b34967400d8002003400283af0036491c00b891f125a11a402c82cb2426097c1848e1e802f0004006801b000a005c24f8091075e247cba986a701f20274273401d8002025c0518732803700040068017000a0ebc24f810f06a6491c682808f003656c448a8663011609fc14992ad123e052a00dc00106a6023c0378005075e3c4c0068d0501da00f405f801b003a06640ba86210c8e0acc269401d801a0004496849f123e5d4c35382fb013a5d6200dc00d00ba02fa00bc029001b001400e80cb0002001400e807f075e003411695b1071a57c419b826301d201340458a7302c100360008005003a01fc1d78353019e0034013825526de33ac00b847b2a063b6c0dc801b02464ab4045855903d60e1c2be86b5059a16bc22a85ec804f033c22283c108d50076000801d000a0ebc0138047009602441a98f13005a2a1c01b8d6b0002003429685b10596028459a83ef06462e6424484870c6a430433183b1012e23bc6724037800219cc1ae90a30c2e196400f8ff51dee089c26f9150805b00740028027008e00341d7802d006e24cc00f8083017900de3ca80d0805b0244b2d83c303a9009e00e8005075e009c76e800103b63e42013c001205a00dc76f846100590076000801d26de12740468353272204ec0068005075e1e5403f808902464ab417d951b070e109c013402f88322d8a00ec001003a57c499d8463084e56c400690cb007e198c296809b0faa009e04b84ba803b0004002800d00fe0d4c1d78f13011e01bc15982a7009a19a4654865f003a00040068353011e00141d78f1300de0acc153851100fe01343348ca91926197c20385b108d6009c5cb8b9f171a2d8c5d2802f1b7e430440f881d021a263c4e84027800200341a9808f000a0ebc789806f05660a9c288807f009a19a46548c930cbe101c20c80272936385417d8b8506820b7c8f6873c804f00bc73d8026805f00041a9808f0b4617b409f80c30dda4fb200ec1990936134c201400d800a00341d7805b003a032c00083530f2200bc12a936f19d6540c92f81b92b86014c957401d800200341a9805b000a0ebc00e83431eee02d4a818e3301fa328403a401d800200bc9b78ceb0036540c76d400d8002016c00283af00aa00341a9801d012a1a9478980bd19a6021a05ec09101f2027405e400d80020d4c3c88255271a0ce404684db10fa00349798e37072903460008353091d024609483c3033d016e02d80050122032e03f83428123000402d80050122072c1e09473033d0246000800500b651cc06780cd075e020454580cb192602441e08b29024a2d12065c001000a0ebc0408a8b28e6098406480cb030d033e1f28b50819b2bac1e08b468197216c00280cb078212c456f8ae501b6093c1f140cb90b600145948b4115c2453c06d824f0a76240c28f811300221ad472140c9800251cc33984cd180a093410f82b3066a0a2a040c00106a651cc32f8689180a019c1c28161066a0a2c12682510d61016e00283af00b603140cf83c3010204a2063d6ff19a6225a040c001067224c40a58cb306a6)) (q (ReplayFast.packedGroup 6 0x17a40114009809a026c07480e301e2367402380c10b3e17b2003c00d0002000c03f8005001e001c5a88a57172e2bd45b98ba50036188461b898f052e00ac1c98917046a09c4139833b1212090c55881f70ae603bc6dc400780060034007800100fe001400a800715d62da4004801a800f00040068003001e005403f80050962287c00d802b003a001c009401d80fe2bbc0048b6c803700e4050801a802b000c0028059168e2d045a58fc7047a5c4c136821708f6069c012400d800600345cf80010006003419186b50cbe000c18180048003000400b8b9e800300140018001003a005c00a885b00fe432c5a48aed171e12c45838b5b16d6010c29d82eb00f9000601e879d0002200440780750179007600a82d70005005e0308002802b0254001400f800a02240028017009a01fc0718087092636740f991b1075500366b880048007000c25d802f000612ec001814f001a003c00a8005003a00c4006801f04d601fc0258003025206640ce800f0396100c7b5853109a617fc339858a8063016477589ef095220647398e9b0dd603f200fc0030976000c0a7800d001e00540cc8033003b38a400240158332067400281970936083c11e8d0919fa085c23d823b0d6a12ec00a817509a619cc35c807f000a0c546c78630802b016420683ac801f000c007802f0975003e002800f00760014026807f006e01da007c003001e00340028197002a00ec02c80f50206023a00ac4f50d721452007c003000a00ec0268031062a03d40b283c50976005c007400d800612ec0178113000638240cb814f000a0fcc0cc8709001a072c2e884c50dde136417c89ad002a04a403c81750c421ae48bf91890c3202dc04887b10552082c2da8404802b38240898197000a00540ba80450d720e5c00f401582aa0012006c0d500cd000e002800d0006007405380bf00b21c740888841020a13dc74d80df095a005200ec01d001900c602c94bd01861a8a011c20f0159006e4418325025900360208049009e0124018802312a2006c001875702620b7c356800d169211045cf806906dd013e03f8005009a021c0718493197626d465f40498082001401d801b000601fc107865f21ce02ec31680db1ffa03cc2bd806a8083000c0118951008201fc0028059005202d405180b1094e4ab4045809d00b50106001800500b200a4938809f0f2a003a017d5770009006e011885b00061d5c018801b005e2e7a00dc0230036000c5cf90e701e6197c06d879500fe0014344813714ce003c0ee85551e520e4425280fd08b63932018c0230006001402096b101e61c7c0b2831a805f0d845b5402b8d5a0122011c0052aee000a00dc00300ce001402680d9126203e2001c01b000a029c002801b0006008c04b842702ce009e02c810c8047000c03f806d0686324c011801b017e07d40138ae916062e0c5a28b8716ce34e414b8393131e30dc809964b04e6090c120898b00ba0192013c003003601b40fa807f0686324c0118005017e23b4025805907e61f5c1ff87e317222d2c384802b140e2db42548621186e3bac30c81f9004e039c05b80ab0c8e35fc29894170cb20282013d0b304163f3c4154023803600767048056803700bc00d8e1512a200745c280270262025c39986ad0882008c5cf8093171d007601784b5003638544a8800507e6025c64984f30d561ab400e402f803638544a88131012e324c39e8b84804f2d146498e1512a200141f98131012e05ec6f0818301a1008628e867a8037006c03f802108d6000c0368343004e324c03c8407131e00245878b8d172e593c5d2831d206635741c98909202609c2004c98f0c4200141f9853323121ae47428289090603bc3d58009055226b42c9805f0d56140a00dc0211926006c5c68b972c9e1c2404b873d0261006e01080050006006c01d807f08d6101c6498343004e00bc5c88b0517061f5c136804f098d00be010800300fe11ac00d8407000a00ec013848519260d0c09682ab05c2093c19d80312772532401782350093110c3db4031849e2c0c5c395cf063a316c024402f80fe11ac0028059277253242b1873f015e05c40e2834b030211ec39b841d005e014c159401b800a016401886c700a60a94087842b08ba006c5ee84fe8043001403680790006008442d807f0686029405c8c93009602cc09887b70faa0b24221807b00fe01cc05480930b8616fc47e40b3800a01b403c80030042216c03f8343014a02e4649804b0d5602a4339861d020201ec15687f119a60284b85835911021c12054c073096204cca648b671cf62d5a039c07f161e2bd45b9807316c5024e377864c80f719cc30e810107ce5bfcb80880480430164010853d0142352c4da810c80f3197c002807180b241ac77580fc80db000c033c0050077013403c89b501c5009e2228b50803b03440bd8b84802f125415580ec8007000c00280a70006009c00280590052005c02084a902561c8c1d38aaf007623e2001c003000a01640338e150039019e0338027000601b41078097084e01fc00280590052005c075805b0216007c03a810700e214842d0850d0aba024c77d860d254e1c02036c0050196000c02c8029012e109c02d8075020e334c03885210b4229c2033c027000a0164016808d01ca013403f84931b3a46c48e3827709ce139437c806680af029c002403780b2) (q (ReplayFast.packedGroup 4 0xe001800900020ac414087d70e1208dc3998207000a116404e8026800b000c0048001000a56941f54005800208dcba98001046e00140008321000a00fa004c00500020f62002c0050106001a002c001101a000411b80610002002c0068009056200041bf842d23da0004140842d07d6000ca648825104e001409887b708860042002c003000a1ab435582710002003c1bf40118002000c002837f00a2003e24284d88017002c32f800100e208da006c00b00020212005c00100120fac21684590902002c1bf917f0019002e000807f0562002400783f900020fac140842d001610cc0028003297640cc35686ab0f0208d2007c00100120fac22c842d09020034007917f06fd003e004802901010036000800907d61164003842d13aa1ad4008400b8cbe0082004c001001210b402a837f0c421ae4005800105620314025837f003213aa005c001067200b4498806f01ee052c04680c7046d00260008237010e0314031800a800f000411b400580020fda001c1e7000300040028017014d00060028003006a00040018007075e000c03f8005068600f4069810901320384213852d1d02025a003c005075e0164026805b01c2376a000c00100062f440024001800e2e7c000800d000e2dac001807f000a0c8ca4d86b523da002486586a30bda) (ReplayFast.packedGroup 0 0x701060004001806f0425))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h52 h53 h58 h59 h64 h91 h105 h106 h110 h112 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2791,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3817,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1451 u157 157),Z2017⟩,⟨⟨(R u7 Z297 7),Z2896,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z3962,Z986,Z986⟩,Z1538,(R u112 Z2267 112)⟩,⟨⟨(R u91 Z516 91),Z3257,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u71 Z1148 71),Z4039,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1670 65),(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨(R u6 Z651 6),Z3470,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1307,Z4139,Z1307,Z1307⟩,Z1842,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2814,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3904,Z875,Z875⟩,(R Z1478 u125 125),(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2925 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3980,Z1035,Z1035⟩,Z1569,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3301,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1186,Z4059,Z1186,Z1186⟩,(R u106 Z1724 106),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1365 91),Z4162,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z1884,Z2688⟩⟩,⟨⟨⟨Z141,Z2843,Z141,Z141⟩,⟨Z905,Z3926,Z905,Z905⟩,Z1496,Z2188⟩,⟨⟨(R u65 Z399 65),(R Z3103 u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4002,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1610 u64 64) u160 160),Z2399⟩,⟨⟨Z578,Z3323,Z578,Z578⟩,⟨Z1214,Z4092,Z1214,Z1214⟩,Z1763,Z2573⟩,⟨⟨Z739,Z3611,Z739,Z739⟩,Z1394,(R u6 Z1923 6),Z2736⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2869,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3942,Z951,Z951⟩,Z1518,(R u106 Z2251 106)⟩,⟨⟨(R u106 Z457 106),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1110,Z4019,Z1110,Z1110⟩,Z1630,Z2424⟩,⟨⟨Z619,Z3386,Z619,Z619⟩,⟨(R u121 Z1260 121),Z4111,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1799,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3742,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1414,(R u7 Z1976 7),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2796,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3825,Z847,Z847⟩,Z1455,(R Z2036 u48 48)⟩,⟨⟨(R u71 Z303 71),Z2901,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3968,Z998,Z998⟩,Z1550,Z2277⟩,⟨⟨Z528,(R Z3261 u125 125),Z528,Z528⟩,⟨(R u71 Z1155 71),Z4044,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1682 65),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3489,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1319 u122 122),Z4150,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1849,Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2829 u53 53),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3908,Z882,Z882⟩,Z1482,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z3984,Z1043,Z1043⟩,(R u91 Z1573 91),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z559,(R u112 Z3306 112),Z559,Z559⟩,⟨Z1191,Z4077,Z1191,Z1191⟩,Z1731,Z2541⟩,⟨⟨(R Z709 u143 143),Z3553,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4166,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z1892,Z2692⟩⟩,⟨⟨⟨Z187,Z2847,Z187,Z187⟩,⟨(R Z924 u27 27),(R Z3930 u53 53),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1502,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z411 65),(R u57 Z3112 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),(R Z4006 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1614,(R u112 Z2410 112)⟩,⟨⟨Z593,Z3328,Z593,Z593⟩,⟨(R u57 Z1225 57),(R Z4097 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1775,Z2583⟩,⟨⟨(R Z763 u48 48),Z3635,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u91 Z1402 91),(R u70 Z1935 70),Z2745⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2883 u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3946,Z963,Z963⟩,Z1523,(R u112 Z2255 112)⟩,⟨⟨(R u106 Z466 106),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1120 7),Z4025,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1636,(R u112 Z2466 112)⟩,⟨⟨(R Z628 u69 69),Z3413,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2624⟩,⟨⟨(R u1 Z804 1),Z3747,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1418,(R u71 Z1988 71),(R Z2777 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2802,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3895,Z858,Z858⟩,Z1460,(R u112 Z2042 112)⟩,⟨⟨(R u71 Z311 71),Z2906,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3972,Z1002,Z1002⟩,(R Z1560 u27 27),Z2285⟩,⟨⟨Z533,(R u112 Z3293 112),Z533,Z533⟩,⟨Z1168,Z4049,Z1168,Z1168⟩,Z1696,(R u57 Z2503 57)⟩,⟨⟨(R Z682 u110 110),Z3500,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u91 Z1350 91),Z4154,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1863,Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2834,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3914,Z892,Z892⟩,Z1486,(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3095,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z3990,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u91 Z1579 91),(R (R Z2352 u42 42) u48 48)⟩,⟨⟨Z564,(R u112 Z3310 112),Z564,Z564⟩,⟨Z1198,Z4083,Z1198,Z1198⟩,Z1746,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3582,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1386,Z1905,Z2696⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2854,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z929 91),Z3934,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1509,Z2205⟩,⟨⟨Z433,Z3158,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4010,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1621,(R u112 Z2414 112)⟩,⟨⟨(R Z602 u5 5),Z3373,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1237 u27 27),Z4101,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1783,(R Z2591 u122 122)⟩,⟨⟨(R u112 Z772 112),Z3661,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u91 Z1406 91),(R u70 Z1947 70),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2888,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z3952,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1529,Z2259⟩,⟨⟨Z481,Z3231,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4029,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1640,(R u112 Z2470 112)⟩,⟨⟨Z633,Z3424,Z633,Z633⟩,⟨(R Z1290 u154 154),Z4130,(R Z1290 u154 154),(R Z1290 u154 154)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2632⟩,⟨⟨(R Z814 u145 145),Z3757,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1427,(R u71 Z1997 71),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3900,Z868,Z868⟩,Z1468,Z2049⟩,⟨⟨Z315,Z2910,Z315,Z315⟩,⟨(R (R Z1029 u5 5) u53 53),Z3976,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1564,(R Z2299 u173 173)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3297,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,⟨Z1176,Z4054,Z1176,Z1176⟩,(R Z1717 u42 42),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1356 91),(R Z4158 u53 53),(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1879,Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2838,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3920,Z897,Z897⟩,Z1491,Z2170⟩,⟨⟨(R u1 Z383 1),(R (R Z3099 u122 122) u123 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z3996,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1590,Z2394⟩,⟨⟨Z574,Z3319,Z574,Z574⟩,⟨Z1207,Z4087,Z1207,Z1207⟩,Z1752,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3606,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1390,(R u6 Z1915 6),Z2729⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2858,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3938,Z937,Z937⟩,Z1513,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z450,(R (R (R Z3180 u58 58) u64 64) u190 190),Z450,Z450⟩,⟨(R u70 Z1100 70),Z4014,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1625,Z2419⟩,⟨⟨Z612,Z3380,Z612,Z612⟩,⟨(R u121 Z1252 121),Z4107,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1794,Z2607⟩,⟨⟨(R u112 Z781 112),Z3689,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u91 Z1410 91),(R u7 Z1965 7),Z2765⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2892,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z979,Z3956,Z979,Z979⟩,Z1533,(R u106 Z2263 106)⟩,⟨⟨(R u91 Z503 91),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1650 1),(R u112 Z2480 112)⟩,⟨⟨(R u6 Z644 6),Z3443,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1294 u58 58) u154 154),(R Z4135 u53 53),(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1834,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z828 65),Z3810,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1438,(R u71 Z2003 71),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3818,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1452 u157 157),Z2023⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2897,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z3965,Z987,Z987⟩,Z1543,(R u112 Z2268 112)⟩,⟨⟨(R u91 Z519 91),(R (R Z3258 u123 123) u125 125),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u71 Z1150 71),Z4041,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1673 65),(R u112 Z2486 112)⟩,⟨⟨(R u6 Z653 6),Z3472,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1312,Z4147,Z1312,Z1312⟩,Z1846,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2815,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3905,Z876,Z876⟩,(R Z1479 u125 125),(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3981,Z1037,Z1037⟩,Z1570,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z554,(R u112 Z3302 112),Z554,Z554⟩,⟨Z1187,Z4060,Z1187,Z1187⟩,Z1725,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z703 7),Z3545,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1369 91),Z4163,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z1886,Z2689⟩⟩,⟨⟨⟨Z161,Z2844,Z161,Z161⟩,⟨Z911,Z3927,Z911,Z911⟩,Z1497,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z402 65),(R Z3104 u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1611 u64 64) u160 160),Z2401⟩,⟨⟨Z579,Z3324,Z579,Z579⟩,⟨Z1215,Z4093,Z1215,Z1215⟩,Z1769,Z2577⟩,⟨⟨Z745,Z3613,Z745,Z745⟩,Z1395,(R u6 Z1924 6),Z2738⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3943,Z952,Z952⟩,Z1519,(R u106 Z2252 106)⟩,⟨⟨Z459,(R (R Z3206 u122 122) u125 125),Z459,Z459⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1631,Z2425⟩,⟨⟨Z622,Z3388,Z622,Z622⟩,⟨(R u121 Z1261 121),Z4112,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1800,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3743,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1415,(R u7 Z1977 7),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3854,Z849,Z849⟩,Z1456,Z2038⟩,⟨⟨(R u71 Z308 71),Z2902,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,(R Z3969 u53 53),Z999,Z999⟩,(R Z1555 u27 27),Z2280⟩,⟨⟨Z529,(R (R Z3263 u123 123) u125 125),Z529,Z529⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1685 65),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1320 u122 122),Z4151,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1850,Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2830 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3911,Z884,Z884⟩,Z1483,(R u106 Z2158 106)⟩,⟨⟨Z368,(R u121 Z2943 121),Z368,Z368⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,Z1575,Z2337⟩,⟨⟨Z560,(R u112 Z3307 112),Z560,Z560⟩,⟨Z1193,Z4078,Z1193,Z1193⟩,(R u106 Z1733 106),Z2548⟩,⟨⟨(R u71 Z714 71),Z3559,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4167,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z1895,Z2693⟩⟩,⟨⟨⟨Z188,Z2849,Z188,Z188⟩,⟨Z925,Z3931,Z925,Z925⟩,Z1505,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R Z417 u105 105),(R u57 Z3117 57),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1086 70),Z4007,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1615,(R u112 Z2411 112)⟩,⟨⟨Z596,Z3351,Z596,Z596⟩,⟨(R u57 Z1226 57),Z4098,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1777,Z2586⟩,⟨⟨Z768,Z3639,Z768,Z768⟩,(R u91 Z1403 91),(R u70 Z1938 70),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z972 u148 148),Z3947,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1525,(R u112 Z2256 112)⟩,⟨⟨Z468,(R (R Z3210 u110 110) u122 122),Z468,Z468⟩,⟨(R u7 Z1122 7),Z4026,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1637,(R u112 Z2467 112)⟩,⟨⟨(R Z630 u69 69),Z3415,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1277,(R Z4127 u53 53),Z1277,Z1277⟩,(R (R Z1822 u52 52) u164 164),Z2626⟩,⟨⟨(R u1 Z806 1),Z3749,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1419,(R u71 Z1991 71),(R Z2778 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3896,Z860,Z860⟩,Z1462,Z2043⟩,⟨⟨(R u71 Z312 71),Z2907,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3973,Z1003,Z1003⟩,(R u91 Z1561 91),Z2289⟩,⟨⟨Z535,Z3294,Z535,Z535⟩,⟨Z1170,Z4050,Z1170,Z1170⟩,Z1699,(R Z2511 u53 53)⟩,⟨⟨Z686,Z3501,Z686,Z686⟩,⟨(R u91 Z1351 91),Z4155,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R (R Z1875 u5 5) u53 53),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3915,Z894,Z894⟩,Z1487,(R (R u106 (R Z2167 u105 105) 106) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3096,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z3991,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1584,(R (R Z2355 u42 42) u48 48)⟩,⟨⟨Z565,Z3312,Z565,Z565⟩,⟨Z1200,Z4084,Z1200,Z1200⟩,Z1748,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3585,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1387,(R u6 Z1909 6),Z2697⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2855,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3935,Z931,Z931⟩,Z1510,Z2214⟩,⟨⟨(R Z443 u42 42),Z3166,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1095 70),Z4011,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1622,(R u112 Z2415 112)⟩,⟨⟨Z607,Z3375,Z607,Z607⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4103,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1784,(R Z2592 u122 122)⟩,⟨⟨(R u112 Z775 112),Z3663,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u91 Z1407 91),(R u70 Z1950 70),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2889,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z3953,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1530,(R u112 (R u106 Z2260 106) 112)⟩,⟨⟨Z487,(R (R (R Z3232 u59 59) u64 64) u191 191),Z487,Z487⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1644 1),(R u112 Z2471 112)⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4131,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1826,Z2633⟩,⟨⟨(R u65 Z821 65),Z3767,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1428,(R u71 Z1999 71),Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2811,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z3901,Z870,Z870⟩,Z1471,(R u112 Z2051 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2911,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z3977,Z1031,Z1031⟩,(R u91 Z1565 91),(R Z2301 u173 173)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u112 Z3298 112),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1178,Z4056,Z1178,Z1178⟩,(R Z1718 u42 42),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1359 91),(R Z4159 u53 53),(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z1880,Z2685⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3921,Z898,Z898⟩,Z1492,Z2181⟩,⟨⟨(R u1 Z385 1),(R (R Z3100 u122 122) u123 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1595,Z2395⟩,⟨⟨Z575,Z3320,Z575,Z575⟩,⟨Z1210,Z4088,Z1210,Z1210⟩,Z1754,Z2568⟩,⟨⟨(R u71 Z730 71),Z3608,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1391,(R u6 Z1918 6),Z2730⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2859,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z939 91),Z3939,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1514,(R Z2221 u123 123)⟩,⟨⟨(R u106 Z451 106),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1626,Z2420⟩,⟨⟨Z613,Z3382,Z613,Z613⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4108 u53 53),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1795,Z2613⟩,⟨⟨(R u112 Z784 112),Z3690,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u91 Z1411 91),(R u7 Z1967 7),Z2766⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2893,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z981,Z3959,Z981,Z981⟩,Z1534,(R u106 Z2264 106)⟩,⟨⟨(R u91 Z506 91),Z3245,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1653 1),(R u112 (R Z2482 u110 110) 112)⟩,⟨⟨(R u6 Z647 6),Z3445,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4136,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1837,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z830 65),Z3811,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1440,(R u71 Z2004 71),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2793,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z3823,Z840,Z840⟩,(R Z1453 u157 157),(R Z2033 u48 48)⟩,⟨⟨(R u71 Z301 71),Z2899,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3966,Z990,Z990⟩,Z1544,Z2269⟩,⟨⟨Z522,(R (R Z3259 u123 123) u125 125),Z522,Z522⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1676 65),(R u112 (R Z2487 u110 110) 112)⟩,⟨⟨(R u70 Z661 70),Z3475,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1317 u122 122),(R Z4148 u53 53),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1847,Z2674⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3906,Z878,Z878⟩,(R Z1480 u125 125),(R u57 Z2080 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z3982,Z1039,Z1039⟩,(R u91 Z1571 91),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z555,(R u112 Z3304 112),Z555,Z555⟩,⟨Z1189,Z4061,Z1189,Z1189⟩,(R u106 Z1727 106),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z704 7),Z3546,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4164,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z1889,Z2690⟩⟩,⟨⟨⟨Z162,Z2845,Z162,Z162⟩,⟨(R Z919 u27 27),Z3928,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1499,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),(R u57 Z3106 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4004,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1612 u64 64) u160 160),(R Z2404 u48 48)⟩,⟨⟨Z580,Z3325,Z580,Z580⟩,⟨Z1216,Z4095,Z1216,Z1216⟩,Z1773,Z2579⟩,⟨⟨Z751,Z3632,Z751,Z751⟩,(R Z1399 u27 27),(R u6 Z1925 6),Z2739⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z3944,Z954,Z954⟩,Z1520,(R u106 Z2253 106)⟩,⟨⟨(R u106 Z460 106),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1116 7),Z4022,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1634,Z2427⟩,⟨⟨Z625,Z3390,Z625,Z625⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,Z1806,Z2621⟩,⟨⟨(R u1 Z800 1),Z3745,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1416,(R u7 Z1978 7),(R Z2775 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2800,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3866,Z854,Z854⟩,Z1457,(R u112 Z2039 112)⟩,⟨⟨(R u71 Z309 71),Z2903,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,(R Z3970 u53 53),Z1000,Z1000⟩,(R Z1557 u27 27),Z2281⟩,⟨⟨Z530,Z3291,Z530,Z530⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,(R Z1687 u105 105),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3495,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),Z4152,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1851,Z2678⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2832 u53 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3912,Z886,Z886⟩,Z1484,(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122)⟩,⟨⟨(R u1 Z370 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z3988,Z1048,Z1048⟩,Z1576,Z2339⟩,⟨⟨Z562,Z3308,Z562,Z562⟩,⟨Z1194,Z4080,Z1194,Z1194⟩,(R u106 Z1736 106),Z2551⟩,⟨⟨(R u71 Z717 71),Z3560,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R u91 Z1374 91) u123 123),(R Z1900 u69 69),Z2694⟩⟩,⟨⟨⟨Z189,Z2850,Z189,Z189⟩,⟨(R u91 Z926 91),Z3932,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1506,Z2201⟩,⟨⟨Z421,(R u57 Z3118 57),Z421,Z421⟩,⟨(R u70 Z1089 70),Z4008,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1616,(R u112 Z2412 112)⟩,⟨⟨Z599,Z3353,Z599,Z599⟩,⟨(R u57 Z1234 57),Z4099,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1778,(R Z2588 u122 122)⟩,⟨⟨(R u112 Z769 112),Z3641,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u91 Z1404 91),(R u70 Z1941 70),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z3948,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1526,Z2257⟩,⟨⟨Z474,Z3211,Z474,Z474⟩,⟨(R u7 Z1124 7),(R Z4027 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1638,(R u112 Z2468 112)⟩,⟨⟨(R Z631 u69 69),Z3417,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1280,Z4128,Z1280,Z1280⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2627⟩,⟨⟨(R u1 Z808 1),Z3754,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1420,(R u71 Z1993 71),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2804,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3897,Z863,Z863⟩,Z1465,(R u112 Z2045 112)⟩,⟨⟨(R u71 Z313 71),Z2908,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,Z1562,(R Z2297 u173 173)⟩,⟨⟨Z538,Z3295,Z538,Z538⟩,⟨Z1172,Z4051,Z1172,Z1172⟩,Z1705,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z688 7),Z3503,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1353 91),Z4156,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R (R Z1876 u5 5) u53 53),Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2836,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3916,Z895,Z895⟩,Z1488,(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3097,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z3992,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1587,Z2382⟩,⟨⟨Z569,Z3317,Z569,Z569⟩,⟨Z1202,(R Z4085 u53 53),Z1202,Z1202⟩,Z1749,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3602,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1388,(R u6 Z1912 6),Z2698⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2856,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z933 91),Z3936,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1511,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R Z446 u42 42),Z3178,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u70 Z1097 70),Z4012,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1623,(R u112 Z2416 112)⟩,⟨⟨Z609,Z3376,Z609,Z609⟩,⟨(R u121 Z1249 121),Z4104,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨Z777,Z3665,Z777,Z777⟩,(R u91 Z1408 91),(R Z1952 u110 110),Z2753⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2890,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z3954,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1531,(R u112 (R u106 Z2261 106) 112)⟩,⟨⟨(R Z495 u27 27),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u7 Z1130 7),Z4031,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1647 1),(R u112 Z2478 112)⟩,⟨⟨(R u6 Z641 6),Z3427,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4133,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1828,Z2636⟩,⟨⟨(R u65 Z824 65),Z3769,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1430,(R u71 Z2000 71),Z2784⟩⟩⟩,⟨⟨⟨⟨Z35,Z2812,Z35,Z35⟩,⟨Z872,Z3902,Z872,Z872⟩,(R Z1476 u125 125),(R u112 Z2054 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2923 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3978,Z1032,Z1032⟩,(R u91 Z1566 91),(R Z2302 u173 173)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3299,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1181,Z4057,Z1181,Z1181⟩,(R u106 Z1721 106),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1360 91),(R Z4160 u53 53),(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z1881,Z2686⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z3922,Z899,Z899⟩,Z1493,Z2183⟩,⟨⟨(R u1 Z386 1),(R (R Z3101 u122 122) u123 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z3998,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1601,Z2396⟩,⟨⟨Z576,Z3321,Z576,Z576⟩,⟨Z1212,Z4089,Z1212,Z1212⟩,Z1758,Z2570⟩,⟨⟨(R u71 Z732 71),Z3609,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1392,(R u6 Z1920 6),Z2732⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2862,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z3940,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1516,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z453,(R (R Z3183 u58 58) u190 190),Z453,Z453⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1627,Z2421⟩,⟨⟨Z616,Z3384,Z616,Z616⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4109,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1797,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z786,Z3694,Z786,Z786⟩,Z1412,(R u7 Z1968 7),Z2767⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2894,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z3960,Z982,Z982⟩,Z1536,(R u106 Z2265 106)⟩,⟨⟨(R u91 Z510 91),Z3246,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1656 1),(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨(R u6 Z648 6),Z3446,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1301,Z4137,Z1301,Z1301⟩,Z1839,Z2643⟩,⟨⟨(R u65 Z832 65),Z3813,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1449 u157 157),Z2005,Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3824,Z845,Z845⟩,(R Z1454 u157 157),(R Z2035 u48 48)⟩,⟨⟨(R u71 Z302 71),Z2900,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3967,Z992,Z992⟩,Z1549,Z2276⟩,⟨⟨Z527,(R (R Z3260 u123 123) u125 125),Z527,Z527⟩,⟨(R u71 Z1153 71),(R Z4043 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1679 65),Z2488⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1318 u122 122),Z4149,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1848,Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3907,Z880,Z880⟩,Z1481,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3983,Z1041,Z1041⟩,(R u91 Z1572 91),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z556,Z3305,Z556,Z556⟩,⟨Z1190,Z4062,Z1190,Z1190⟩,(R u106 Z1730 106),Z2537⟩,⟨⟨(R u7 Z706 7),Z3550,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4165,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z1890,Z2691⟩⟩,⟨⟨⟨Z163,Z2846,Z163,Z163⟩,⟨(R Z922 u27 27),(R Z3929 u53 53),(R Z922 u27 27),(R Z922 u27 27)⟩,Z1500,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z408 65),(R u57 Z3111 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),(R Z4005 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1613 u64 64) u160 160),(R u112 Z2409 112)⟩,⟨⟨Z590,Z3327,Z590,Z590⟩,⟨(R u57 Z1223 57),Z4096,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1774,Z2580⟩,⟨⟨(R Z761 u48 48),Z3633,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1400 u27 27),(R Z1926 u166 166),Z2742⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3945,Z957,Z957⟩,Z1522,(R u112 Z2254 112)⟩,⟨⟨(R u106 Z463 106),(R (R Z3208 u110 110) u125 125),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1635,Z2434⟩,⟨⟨(R Z627 u69 69),Z3412,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1271,Z4125,Z1271,Z1271⟩,Z1812,Z2623⟩,⟨⟨(R u1 Z802 1),Z3746,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1417,(R Z1979 u167 167),(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3868,Z856,Z856⟩,Z1459,Z2040⟩,⟨⟨(R u71 Z310 71),Z2904,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3971,Z1001,Z1001⟩,(R Z1559 u27 27),Z2283⟩,⟨⟨Z532,Z3292,Z532,Z532⟩,⟨Z1163,Z4047,Z1163,Z1163⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z676 70),Z3498,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1349 91),(R Z4153 u53 53),(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z1852,Z2679⟩⟩,⟨⟨⟨Z88,Z2833,Z88,Z88⟩,⟨Z889,Z3913,Z889,Z889⟩,Z1485,(R (R u106 (R Z2165 u105 105) 106) u110 110)⟩,⟨⟨(R u1 Z373 1),Z3052,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3989,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u91 Z1578 91),(R (R Z2351 u42 42) u48 48)⟩,⟨⟨Z563,(R u112 Z3309 112),Z563,Z563⟩,⟨Z1196,Z4081,Z1196,Z1196⟩,Z1742,Z2560⟩,⟨⟨(R u71 Z720 71),Z3581,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1375,(R Z1901 u69 69),Z2695⟩⟩,⟨⟨⟨Z190,Z2853,Z190,Z190⟩,⟨Z928,Z3933,Z928,Z928⟩,Z1508,Z2203⟩,⟨⟨Z424,(R u57 Z3124 57),Z424,Z424⟩,⟨(R u70 Z1091 70),Z4009,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1617,(R u112 Z2413 112)⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),Z4100,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1780,(R Z2589 u122 122)⟩,⟨⟨Z771,Z3644,Z771,Z771⟩,(R u91 Z1405 91),(R u70 Z1944 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2887,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z974 u52 52) u148 148),Z3951,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1528,Z2258⟩,⟨⟨Z478,Z3225,Z478,Z478⟩,⟨(R u7 Z1126 7),Z4028,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1639,(R u112 Z2469 112)⟩,⟨⟨(R Z632 u69 69),Z3422,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1286,Z4129,Z1286,Z1286⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨(R u1 Z809 1),Z3756,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1421,(R u71 Z1994 71),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3899,Z866,Z866⟩,Z1466,(R u112 Z2048 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2909,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3975,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1563,(R Z2298 u173 173)⟩,⟨⟨(R Z548 u140 140),(R u112 Z3296 112),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1174,Z4053,Z1174,Z1174⟩,(R Z1715 u42 42),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z691 7),Z3505,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1354 91),Z4157,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R (R Z1878 u5 5) u53 53),Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3919,Z896,Z896⟩,Z1490,(R (R (R u106 Z2169 106) u110 110) u122 122)⟩,⟨⟨(R u1 Z382 1),Z3098,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z3995,Z1057,Z1057⟩,Z1589,Z2393⟩,⟨⟨Z572,Z3318,Z572,Z572⟩,⟨Z1204,Z4086,Z1204,Z1204⟩,Z1751,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z727 71),Z3603,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1389,(R u6 Z1914 6),Z2699⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2857,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z935 91),Z3937,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1512,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z448,(R (R (R Z3179 u58 58) u64 64) u190 190),Z448,Z448⟩,⟨(R u70 Z1099 70),Z4013,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1624,(R u112 Z2418 112)⟩,⟨⟨Z610,Z3378,Z610,Z610⟩,⟨(R u121 Z1251 121),Z4106,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1789,Z2594⟩,⟨⟨(R u112 Z778 112),Z3670,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u91 Z1409 91),Z1958,Z2764⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2891,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z978,Z3955,Z978,Z978⟩,Z1532,(R u112 (R u106 Z2262 106) 112)⟩,⟨⟨(R Z500 u27 27),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R Z1132 u151 151),Z4032,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u1 Z1649 1),(R u112 Z2479 112)⟩,⟨⟨(R u6 Z642 6),Z3441,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4134,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1832,Z2639⟩,⟨⟨(R u65 Z826 65),Z3773,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1431,(R u71 Z2002 71),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2813,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3903,Z873,Z873⟩,(R Z1477 u125 125),Z2060⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2924 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z3979,Z1034,Z1034⟩,(R u91 Z1567 91),Z2317⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u112 Z3300 112),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1184,(R Z4058 u53 53),Z1184,Z1184⟩,Z1722,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1362 91),(R Z4161 u53 53),(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z1883,Z2687⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3925,Z902,Z902⟩,Z1494,Z2185⟩,⟨⟨(R u65 Z396 65),(R (R Z3102 u122 122) u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4001,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1609 u64 64) u160 160),Z2398⟩,⟨⟨Z577,Z3322,Z577,Z577⟩,⟨Z1213,Z4090,Z1213,Z1213⟩,Z1760,Z2571⟩,⟨⟨Z735,Z3610,Z735,Z735⟩,Z1393,(R u6 Z1921 6),Z2733⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2863,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3941,Z947,Z947⟩,Z1517,(R u112 (R u106 Z2250 106) 112)⟩,⟨⟨(R u106 Z454 106),Z3199,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,Z1629,Z2422⟩,⟨⟨Z618,Z3385,Z618,Z618⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4110,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1798,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z792,Z3696,Z792,Z792⟩,Z1413,(R u7 Z1974 7),Z2768⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2895,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z984,Z3961,Z984,Z984⟩,Z1537,(R u112 Z2266 112)⟩,⟨⟨(R u91 Z512 91),Z3247,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1146 71),Z4038,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1661 u161 161),(R u112 (R Z2484 u110 110) 112)⟩,⟨⟨(R u6 Z650 6),Z3469,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1306,Z4138,Z1306,Z1306⟩,Z1841,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z834 65),Z3816,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1450 u157 157),Z2011,Z2790⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
